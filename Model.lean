import Mathlib

/-! Mathematical interface for the PC-385 proof.
Physics Commons, https://openrsi.foundation/openrsi-physics/#commons/p/PC-385.
The public submission spells out the channel and protocol in Lean so it can
be checked from this file and Mathlib alone. -/

open scoped ENNReal InnerProductSpace lp
noncomputable section
namespace QuantumIllumination

abbrev SignalMemory := lp (fun _ : ℕ × ℕ => ℂ) 2
abbrev BathHistory (steps : ℕ) := Fin steps → ℕ × ℕ

def thermalWeight (mean : ℝ) (occupation : ℕ) : ℝ :=
  let normalizer := 1 + mean
  (mean / normalizer)^occupation / normalizer

def beamSplitter (eta : ℝ) (signal env returned lost : ℕ) : ℝ :=
  if returned + lost = signal + env then
    let pass := Real.sqrt eta
    let reflect := Real.sqrt (1 - eta)
    let fock := fun k : ℕ => (Nat.factorial k : ℝ)
    let factor := Real.sqrt (fock returned * fock lost / (fock signal * fock env))
    factor * ∑ a ∈ Finset.range (signal+1), ∑ b ∈ Finset.range (env+1),
      if a+b=returned then
        (Nat.choose signal a : ℝ) * Nat.choose env b *
          pass^(a+(env-b)) * (-reflect)^(signal-a) * reflect^b
      else 0
  else 0

def returnAmplitude (eta noise : ℝ) (hidden : ℕ × ℕ)
    (v : SignalMemory) (out reg : ℕ) : ℂ :=
  match hidden with
  | (lost, occupation) =>
    let input := out + lost - occupation
    let amp := beamSplitter eta input occupation out lost
    let mass := thermalWeight (noise / (1-eta)) occupation
    Complex.ofReal (Real.sqrt mass * amp) * v (input,reg)

def signalPhotonMean {k : ℕ} (state : BathHistory k → SignalMemory) : ℝ≥0∞ :=
  ∑' history, ∑' idx : ℕ × ℕ,
    ↑idx.1 * ENNReal.ofReal (‖state history idx‖^2)

def IsEffect (op : SignalMemory →L[ℂ] SignalMemory) :=
  ∀ x, let born := inner ℂ x (op x)
       born.im=0 ∧ 0≤born.re ∧ born.re≤‖x‖^2

structure AdaptiveProtocol (steps : ℕ) where
  initial : SignalMemory
  initial_unit : ‖initial‖=1
  prepare (round : Fin steps) : SignalMemory →ₗᵢ[ℂ] SignalMemory
  accept : SignalMemory →L[ℂ] SignalMemory
  accept_effect : IsEffect accept

structure HypothesisRun {steps : ℕ} (policy : AdaptiveProtocol steps) (eta noise budget : ℝ) where
  sent (i : Fin (steps+1)) : BathHistory i.val → SignalMemory
  returned (i : Fin (steps+1)) : BathHistory (i.val+1) → SignalMemory
  start (history : BathHistory 0) : sent 0 history = policy.initial
  channel (i : Fin (steps+1)) (history : BathHistory (i.val+1)) (out reg : ℕ) :
    returned i history (out,reg) =
      returnAmplitude eta noise (history 0) (sent i (Fin.tail history)) out reg
  next (i : Fin steps) (history : BathHistory (i.val+1)) :
    sent i.succ history = policy.prepare i (returned i.castSucc history)
  energy (i : Fin (steps+1)) : signalPhotonMean (sent i) ≤ ENNReal.ofReal budget

def outcomeProbability {k : ℕ} (op : SignalMemory →L[ℂ] SignalMemory)
    (branches : BathHistory k → SignalMemory) : ℝ≥0∞ :=
  ∑' h, let state := branches h
        ENNReal.ofReal (inner ℂ state (op state)).re

def equalPriorError {steps : ℕ} {policy : AdaptiveProtocol steps} {eta noise budget : ℝ}
    (nullRun : HypothesisRun policy 0 noise budget)
    (altRun : HypothesisRun policy eta noise budget) : ℝ≥0∞ :=
  let i := Fin.last steps
  let reject := ContinuousLinearMap.id ℂ SignalMemory - policy.accept
  let fp := outcomeProbability policy.accept (nullRun.returned i)
  let fn := outcomeProbability reject (altRun.returned i)
  (fp+fn)/2

end QuantumIllumination
end
