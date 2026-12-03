import Mathlib

/-! Mathematical interface for the PC-385 proof.
Physics Commons, https://openrsi.foundation/openrsi-physics/#commons/p/PC-385.
The public submission spells out the channel and protocol in Lean so it can
be checked from this file and Mathlib alone. -/

open scoped ENNReal InnerProductSpace lp
noncomputable section
namespace QuantumIllumination

abbrev SignalMemory := ℓ²(ℕ × ℕ, ℂ)
abbrev BathHistory (steps : ℕ) := Fin steps → ℕ × ℕ

def thermalWeight (mean : ℝ) (occupation : ℕ) : ℝ :=
  (mean/(1+mean))^occupation/(1+mean)

def beamSplitter (eta : ℝ) (signal env returned lost : ℕ) : ℝ :=
  if returned + lost = signal + env then
    √((returned.factorial : ℝ)*lost.factorial / ((signal.factorial : ℝ)*env.factorial)) *
      ∑ a ∈ Finset.range (signal+1), ∑ b ∈ Finset.range (env+1),
      if a+b=returned then
        (Nat.choose signal a : ℝ) * Nat.choose env b *
          (√eta)^(a+(env-b)) * (-(√(1-eta)))^(signal-a) * (√(1-eta))^b
      else 0
  else 0

def returnAmplitude (eta noise : ℝ) (hidden : ℕ × ℕ)
    (v : SignalMemory) (out reg : ℕ) : ℂ :=
  let (lost,occupation) := hidden
  let input := out + lost - occupation
  ((√(thermalWeight (noise/(1-eta)) occupation) * beamSplitter eta input occupation out lost : ℝ) : ℂ) *
    v (input,reg)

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
  ∑' h, ENNReal.ofReal (inner ℂ (branches h) (op (branches h))).re

def equalPriorError {steps : ℕ} {policy : AdaptiveProtocol steps} {eta noise budget : ℝ}
    (nullRun : HypothesisRun policy 0 noise budget)
    (altRun : HypothesisRun policy eta noise budget) : ℝ≥0∞ :=
  (outcomeProbability policy.accept (nullRun.returned (Fin.last steps)) +
    outcomeProbability (ContinuousLinearMap.id ℂ SignalMemory - policy.accept)
      (altRun.returned (Fin.last steps))) / 2

end QuantumIllumination
end
