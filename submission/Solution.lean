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

section
open QuantumIllumination
open scoped InnerProductSpace lp

noncomputable section
namespace PC385

abbrev Label := ℕ × ℕ

def slot (n : ℕ) (j : Label) : Label := (n, Nat.pair j.1 j.2)

theorem slot_inj {n m : ℕ} {i j : Label} (h : slot n i = slot m j) :
    n = m ∧ i = j := by
  obtain ⟨hn, hmem⟩ := Prod.mk.inj h
  exact ⟨hn, by simpa using congrArg Nat.unpair hmem⟩

def probe (u : ℝ) (j : Label) : SignalMemory :=
  lp.single 2 (slot 0 j) (Real.sqrt (1-u) : ℂ) +
  lp.single 2 (slot 1 j) (Real.sqrt u : ℂ)

private theorem single_inner (i j : Label) (a b : ℂ) :
    ⟪(lp.single 2 i a : SignalMemory), lp.single 2 j b⟫_ℂ =
      if i=j then star a * b else 0 := by
  by_cases h : i=j
  · subst j
    simp [lp.inner_single_left, RCLike.inner_apply, mul_comm]
  · simp [lp.inner_single_left, lp.single_apply, h]

theorem probe_orthonormal (u : Label → ℝ) (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) 1) :
    Orthonormal ℂ (fun j => probe (u j) j) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst j
    have h01 : slot 0 i ≠ slot 1 i := by intro h; exact Nat.zero_ne_one (slot_inj h).1
    simp only [probe, inner_add_left, inner_add_right, single_inner, ite_true, h01, Ne.symm h01, ite_false, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal]
    have h0 := Real.mul_self_sqrt (show 0 ≤ 1-u i by linarith [(hu i).2])
    have h1 := Real.mul_self_sqrt (hu i).1
    norm_cast
    linarith
  · have hh (a b : ℕ) : slot a i ≠ slot b j := fun h => hij (slot_inj h).2
    simp [probe, inner_add_left, inner_add_right, single_inner, hh, hij]

/-- Store the resolved return and previous memory, then send the next probe. -/
def prepareProbe (u : Label → ℝ) (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) 1) :
    SignalMemory →ₗᵢ[ℂ] SignalMemory :=
  (probe_orthonormal u hu).orthogonalFamily.linearIsometry

theorem prepareProbe_single (u : Label → ℝ) (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) 1)
    (j : Label) (a : ℂ) :
    prepareProbe u hu (lp.single 2 j a) = a • probe (u j) j := by
  rw [prepareProbe, OrthogonalFamily.linearIsometry_apply_single]
  rfl

theorem prepare_coordinate (u : Label → ℝ) (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) 1)
    (f : SignalMemory) (j : Label) (r : ℕ) :
    prepareProbe u hu f (slot r j) = f j * probe (u j) j (slot r j) := by
  let ev : SignalMemory →L[ℂ] ℂ  := lp.evalCLM ℂ (fun _ : Label => ℂ) 2 (slot r j)
  have h := (probe_orthonormal u hu).orthogonalFamily.hasSum_linearIsometry f
  have hev := h.mapL ev
  change HasSum (fun i => (f i : ℂ) * probe (u i) i (slot r j))
    (prepareProbe u hu f (slot r j)) at hev
  rw [← hev.tsum_eq, tsum_eq_single j]
  intro i hij
  have h0 : slot r j ≠ slot 0 i := fun h => hij (slot_inj h).2.symm
  have h1 : slot r j ≠ slot 1 i := fun h => hij (slot_inj h).2.symm
  simp [probe, lp.single_apply, h0, h1]

def firstTag (r : ℕ) := if r < 2 then 0 else 2*r
def secondSign (r : ℕ) : ℂ := if r = 1 then -1 else 1
noncomputable def halfAmp : ℂ := (Real.sqrt (1/2) : ℝ)

def readColumn (j : Label) : SignalMemory :=
  lp.single 2 (firstTag j.1, j.2) halfAmp +
  lp.single 2 (firstTag j.1 + 1, j.2) (secondSign j.1 * halfAmp)

private theorem half_id : star halfAmp = halfAmp ∧ halfAmp * halfAmp = 1/2 := by
  constructor
  · simp [halfAmp]
  · unfold halfAmp
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : 0 ≤ (1/2 : ℝ))]
    norm_num

theorem read_orthonormal : Orthonormal ℂ readColumn := by
  rw [orthonormal_iff_ite]
  rintro ⟨r,a⟩ ⟨s,b⟩
  have evenTags (i j : ℕ) : firstTag i ≠ firstTag j + 1 := by
    unfold firstTag
    split <;> split <;> omega
  simp only [readColumn, inner_add_left, inner_add_right, single_inner, Prod.mk.injEq,
    Nat.add_right_cancel_iff, evenTags, (evenTags s r).symm, false_and, ite_false, add_zero,
    zero_add, star_mul, half_id.1]
  by_cases hab : a = b
  · subst b
    simp only [and_true]
    by_cases hrs : firstTag r = firstTag s
    · simp only [hrs, ite_true]
      unfold firstTag at hrs
      by_cases hr : r < 2 <;> by_cases hs : s < 2
      · interval_cases r <;> interval_cases s <;> norm_num [secondSign, half_id.2]
      · simp [hr,hs] at hrs; omega
      · simp [hr,hs] at hrs; omega
      · have he : r=s := by simpa [hr,hs] using hrs
        subst s
        have h1 : r ≠ 1 := by omega
        norm_num [secondSign,h1,half_id.2]
    · have hne : r ≠ s := fun e => hrs (congrArg _ e)
      simp [hrs,hne]
  · simp [hab]

def readReturn : SignalMemory →ₗᵢ[ℂ] SignalMemory :=
  read_orthonormal.orthogonalFamily.linearIsometry

theorem readReturn_single (j : Label) (a : ℂ) :
    readReturn (lp.single 2 j a) = a • readColumn j := by
  rw [readReturn, OrthogonalFamily.linearIsometry_apply_single]
  rfl

def feedbackStep (u : Label → ℝ) (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) 1) :
    SignalMemory →ₗᵢ[ℂ] SignalMemory := (prepareProbe u hu).comp readReturn

def tagBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, code =>
    let j := Nat.unpair code
    tagBits k j.2 ++ [decide (j.1 % 2 = 0)]

def frequency (s : List Bool) : ℝ := (s.count true : ℝ) / s.length

def bias (u : ℝ) : ℝ := (5000/10201) * Real.sqrt (u*(1-u))

def firstDecision (sample : List Bool) : Option Bool :=
  if frequency sample ≤ 1/2 + bias (1/256)/10 then some false
  else if 1/2 + 9*bias (1/256)/10 ≤ frequency sample then some true else none

def nextEnergy (M k : ℕ) (j : Label) : ℝ :=
  if k < 9*M/10 then 1/256
  else if (firstDecision ((tagBits k (Nat.pair j.1 j.2)).take (9*M/10))).isNone
    then 1/2 else 0

theorem nextEnergy_bounds (M k : ℕ) (j : Label) :
    nextEnergy M k j ∈ Set.Icc (0:ℝ) 1 := by
  unfold nextEnergy
  split
  · norm_num [Set.mem_Icc]
  · split <;> norm_num [Set.mem_Icc]

def accepts (M : ℕ) (j : Label) : Bool :=
  let sample := tagBits M (Nat.pair j.1 j.2)
  (firstDecision (sample.take (9*M/10))).getD
    (decide (1/2 + bias (1/2)/2 ≤ frequency (sample.drop (9*M/10))))

def acceptedSpace (M : ℕ) : Submodule ℂ SignalMemory :=
  (Submodule.span ℂ {v | ∃ j : Label, accepts M j = true ∧ v = lp.single 2 j (1:ℂ)}).topologicalClosure

instance (M : ℕ) : CompleteSpace (acceptedSpace M) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def acceptPart (M : ℕ) : SignalMemory →L[ℂ] SignalMemory :=
  (acceptedSpace M).starProjection.comp readReturn.toContinuousLinearMap

def decisionEffect (M : ℕ) : SignalMemory →L[ℂ] SignalMemory :=
  (acceptPart M).adjoint.comp (acceptPart M)

theorem decisionEffect_valid (M : ℕ) : IsEffect (decisionEffect M) := by
  intro v
  change (⟪v, (acceptPart M).adjoint (acceptPart M v)⟫_ℂ).im = 0 ∧ _
  simp only [decisionEffect, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have h : ‖acceptPart M v‖ ≤ ‖v‖ :=
    (acceptedSpace M).norm_starProjection_apply_le (readReturn v) |>.trans_eq (readReturn.norm_map v)
  have hv : ⟪acceptPart M v, acceptPart M v⟫_ℂ = ((‖acceptPart M v‖^2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  rw [hv]
  simp only [Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨True.intro, sq_nonneg _, by nlinarith [norm_nonneg (acceptPart M v)]⟩

def protocol (n : ℕ) : AdaptiveProtocol n where
  initial := probe (1/256) (0,0)
  initial_unit := (probe_orthonormal (fun _ => (1/256:ℝ)) (by intro; norm_num [Set.mem_Icc])).1 (0,0)
  prepare k := feedbackStep (nextEnergy (n+1) (k.val+1)) (nextEnergy_bounds _ _)
  accept := decisionEffect (n+1)
  accept_effect := decisionEffect_valid _


end PC385
end
end

section
namespace PC385
open QuantumIllumination
open scoped BigOperators

private theorem sqrt_quarter : Real.sqrt (1/4 : ℝ) = 1/2 := by
  rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num

private theorem vacuum_amp (b : ℕ) :
    beamSplitter (1/4) 0 b 0 b = (1/2 : ℝ)^b := by
  have fac : (b.factorial : ℝ) ≠ 0 := by positivity
  norm_num [beamSplitter, fac]

private theorem one_amp (b : ℕ) :
    beamSplitter (1/4) 1 b 1 b = (1/2 : ℝ)^(b+1) * (1-3*b) := by
  have fac : (b.factorial : ℝ) ≠ 0 := by positivity
  cases b with
  | zero => norm_num [beamSplitter, sqrt_quarter]
  | succ n =>
    unfold beamSplitter
    dsimp only
    rw [ite_eq_left rfl, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0]
    simp [fac, Finset.sum_ite_eq', Nat.add_comm 1, pow_succ]
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1-1/4)
    norm_num at hs ⊢
    linear_combination -((n:ℝ)+1) * ((2:ℝ)^n)⁻¹ * hs


theorem detector_coherence :
    (∑' b : ℕ, thermalWeight ((1/100)/(1-1/4)) b *
      beamSplitter (1/4) 0 b 0 b * beamSplitter (1/4) 1 b 1 b) = 5000/10201 := by
  have hr : ‖(1/304 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have h := ((hasSum_geometric_of_norm_lt_one hr).sub
    ((hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left 3)).mul_left (75/152 : ℝ)
  convert h.tsum_eq using 1
  · apply tsum_congr
    intro b
    rw [vacuum_amp, one_amp]
    norm_num [thermalWeight, pow_succ]
    rw [show (1/304 : ℝ) = 1/76 * (1/2 * (1/2)) by norm_num, mul_pow, mul_pow]
    ring
  · norm_num

theorem replacer_coherence :
    (∑' b : ℕ, thermalWeight (1/100) b *
      beamSplitter 0 0 b 0 b * beamSplitter 0 1 b 1 b) = 0 := by
  have h (b : ℕ) : thermalWeight (1/100) b *
      beamSplitter 0 0 b 0 b * beamSplitter 0 1 b 1 b = 0 := by
    cases b with
    | zero => norm_num [beamSplitter]
    | succ b =>
      have h0 : beamSplitter 0 0 (b+1) 0 (b+1) = 0 := by
        simp [beamSplitter]
      rw [h0, mul_zero, zero_mul]
  simp_rw [h]
  simp


end PC385
end

section
open QuantumIllumination Finset
noncomputable section
namespace PC385

private def avg (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ antidiagonal n, (n.choose j.1 : ℝ) *
    ((3/4:ℝ)^j.1 * (1/4:ℝ)^j.2 * f j.1 j.2)

private theorem avg_succ (n : ℕ) (f : ℕ → ℕ → ℝ) :
    avg (n+1) f = avg n (fun r l => f r (l+1)/4 + 3*f (r+1) l/4) := by
  unfold avg
  rw [sum_antidiagonal_choose_succ_mul (fun r l => (3/4:ℝ)^r * (1/4:ℝ)^l * f r l) n, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨r,l⟩ h
  obtain rfl : r+l=n := by simpa using h
  have eq : (r+l).choose l = (r+l).choose r := by
    simpa using Nat.choose_symm (Nat.le_add_right r l)
  simp only [eq,pow_succ]
  ring

private theorem avg_one (n : ℕ) : avg n (fun _ _ => 1) = 1 := by
  induction n with
  | zero => simp [avg]
  | succ n h => rw [avg_succ]; convert h using 2; norm_num

private theorem avg_variance (n : ℕ) :
    avg n (fun r l => ((r:ℝ)-3*l)^2) = 3*n := by
  induction n with
  | zero => simp [avg]
  | succ n h =>
    rw [avg_succ]
    have split : avg n (fun r l => ((r:ℝ)-3*(l+1:ℕ))^2/4 + 3*((r+1:ℕ)-3*(l:ℝ))^2/4) =
        avg n (fun r l => ((r:ℝ)-3*l)^2) + 3 * avg n (fun _ _ => 1) := by
      unfold avg
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    rw [split,h,avg_one]
    push_cast
    ring

private theorem choose_fac (r l : ℕ) :
    ((r+l).choose r : ℝ) * (r.factorial : ℝ) * (l.factorial : ℝ) = (r+l).factorial := by
  exact_mod_cast (by simpa [Nat.add_comm l r, Nat.mul_right_comm] using
    Nat.add_choose_mul_factorial_mul_factorial l r :
    (r+l).choose r * r.factorial * l.factorial = (r+l).factorial)

private theorem pow_sqrt_sq (x : ℝ) (h : 0 ≤ x) (n : ℕ) :
    (Real.sqrt x ^ n)^2 = x^n := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt h]

private theorem vacuum_sq (r l : ℕ) :
    beamSplitter (1/4) 0 (r+l) r l ^ 2 =
    ((r+l).choose r : ℝ) * (3/4:ℝ)^r * (1/4:ℝ)^l := by
  have hmem : r ∈ range (r+l+1) := by simp
  have A : 0 ≤ (r.factorial:ℝ)*l.factorial/(r+l).factorial := by positivity
  have F : ((r+l).factorial:ℝ) ≠ 0 := by positivity
  have ha : beamSplitter (1/4) 0 (r+l) r l =
      Real.sqrt ((r.factorial:ℝ)*l.factorial/(r+l).factorial) *
      (((r+l).choose r:ℝ) * Real.sqrt (1/4)^l * Real.sqrt (1-1/4)^r) := by
    simp [beamSplitter, Finset.sum_ite_eq']
  rw [ha]
  simp only [mul_pow, Real.sq_sqrt A, pow_sqrt_sq _ (by norm_num : (0:ℝ) ≤ 1/4),
    pow_sqrt_sq _ (by norm_num : (0:ℝ) ≤ 1-1/4)]
  rw [show (1-1/4:ℝ)=3/4 by norm_num]
  field_simp
  linear_combination ((r+l).choose r : ℝ) * (choose_fac r l)

private theorem one_interior_amp (r l : ℕ) :
    beamSplitter (1/4) 1 (r+l+1) (r+1) (l+1) =
      Real.sqrt (((r+1).factorial:ℝ)*(l+1).factorial/(r+l+1).factorial) *
      ((1/2:ℝ)^l * Real.sqrt (3/4)^r *
      (((r+l+1).choose r:ℝ)/4 - 3*((r+l+1).choose (r+1):ℝ)/4)) := by
  unfold beamSplitter
  dsimp only
  rw [ite_eq_left (by omega), Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0]
  have hq : Real.sqrt (1/4:ℝ) = 1/2 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  have hd := Real.sq_sqrt (by norm_num : 0 ≤ (3/4:ℝ))
  have hrl : r+l+1-(r+1) = l := by omega
  have hrl' : r+l+1-r = l+1 := by omega
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, Finset.sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.add_comm 1,
    Nat.add_right_cancel_iff, Nat.sub_self, pow_zero, Finset.sum_ite_eq',
    Finset.mem_range, show r+1 < r+l+1+1 by omega, show r < r+l+1+1 by omega,
    ite_true, hrl, hrl', hq, show (1-1/4:ℝ)=3/4 by norm_num, pow_succ]
  congr 1
  linear_combination -(((r+l+1).choose (r+1):ℝ)*(1/2:ℝ)^l*Real.sqrt (3/4)^r) * hd

private theorem scaled_square {F C D T x y n : ℝ}
    (hC : F*C=x) (hD : F*D=y) (hT : F*T=n) :
    16*n*F*(C/4-3*D/4)^2 = T*(x-3*y)^2 := by
  rw [← hC, ← hD, ← hT]
  ring

private theorem one_interior_sq (r l : ℕ) :
    3*((r:ℝ)+l+2) * beamSplitter (1/4) 1 (r+l+1) (r+1) (l+1)^2 =
    (((r+l+2).choose (r+1):ℝ) * (3/4:ℝ)^(r+1) * (1/4:ℝ)^(l+1)) *
      (((r:ℝ)+1)-3*((l:ℝ)+1))^2 := by
  let F : ℝ := ((r+1).factorial:ℝ)*(l+1).factorial/(r+l+1).factorial
  have hF : 0 < F := by dsimp [F]; positivity
  have hn : ((r+l+1).factorial:ℝ) ≠ 0 := by positivity
  have hC : F*((r+l+1).choose r:ℝ) = r+1 := by
    have h := choose_fac r (l+1)
    rw [show r+(l+1)=r+l+1 by omega] at h
    dsimp [F]
    rw [Nat.factorial_succ r, Nat.cast_mul, Nat.cast_add_one]
    field_simp
    linear_combination h
  have hD : F*((r+l+1).choose (r+1):ℝ) = l+1 := by
    have h := choose_fac (r+1) l
    rw [show r+1+l=r+l+1 by omega] at h
    dsimp [F]
    rw [Nat.factorial_succ l, Nat.cast_mul, Nat.cast_add_one]
    field_simp
    linear_combination h
  have hT : F*((r+l+2).choose (r+1):ℝ) = (r:ℝ)+l+2 := by
    have h := choose_fac (r+1) (l+1)
    rw [show r+1+(l+1)=r+l+2 by omega, Nat.factorial_succ (r+l+1)] at h
    push_cast at h
    dsimp [F]
    field_simp
    linear_combination h
  have hscaled := scaled_square hC hD hT
  rw [one_interior_amp]
  change 3*((r:ℝ)+l+2)*(Real.sqrt F * _)^2 = _
  simp only [mul_pow, Real.sq_sqrt hF.le, pow_sqrt_sq _ (by norm_num : 0 ≤ (3/4:ℝ)),
    pow_succ (3/4:ℝ),pow_succ (1/4:ℝ)]
  rw [← pow_mul, Nat.mul_comm l 2, pow_mul, show (1/2:ℝ)^2 = 1/4 by norm_num]
  linear_combination (3/16:ℝ) * ((1/4:ℝ)^l*(3/4:ℝ)^r) * hscaled

private theorem one_left_sq (b : ℕ) : beamSplitter (1/4) 1 b 0 (b+1)^2 =
    ((b:ℝ)+1) * (3/4:ℝ) * (1/4:ℝ)^b := by
  have fac : (b.factorial:ℝ) ≠ 0 := by positivity
  have ha : beamSplitter (1/4) 1 b 0 (b+1) =
      Real.sqrt ((b:ℝ)+1) * (Real.sqrt (1/4)^b * -Real.sqrt (3/4)) := by
    unfold beamSplitter
    dsimp only
    rw [ite_eq_left (by omega),sum_range_succ _ 1,sum_range_succ _ 0]
    simp [Nat.factorial_succ, fac, Finset.sum_ite_eq', Nat.add_comm 1]
    norm_num
  rw [ha]
  simp only [mul_pow, even_two.neg_pow, Real.sq_sqrt (by positivity : 0 ≤ (b:ℝ)+1),
    Real.sq_sqrt (by norm_num : 0 ≤ (3/4:ℝ)), pow_sqrt_sq _ (by norm_num : 0 ≤ (1/4:ℝ))]
  ring

private theorem one_right_sq (b : ℕ) : beamSplitter (1/4) 1 b (b+1) 0^2 =
    ((b:ℝ)+1) * (1/4:ℝ) * (3/4:ℝ)^b := by
  have fac : (b.factorial:ℝ) ≠ 0 := by positivity
  have ha : beamSplitter (1/4) 1 b (b+1) 0 =
      Real.sqrt ((b:ℝ)+1) * (Real.sqrt (1/4) * Real.sqrt (3/4)^b) := by
    unfold beamSplitter
    dsimp only
    rw [ite_eq_left (by omega),sum_range_succ _ 1,sum_range_succ _ 0]
    simp [Nat.factorial_succ, fac, Finset.sum_ite_eq', Nat.add_comm 1]
    norm_num
  rw [ha]
  simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (b:ℝ)+1),
    Real.sq_sqrt (by norm_num : 0 ≤ (1/4:ℝ)), pow_sqrt_sq _ (by norm_num : 0 ≤ (3/4:ℝ))]
  ring

theorem present_sector_unit (m b : ℕ) (hm : m ≤ 1) :
    (∑ j ∈ antidiagonal (m+b), beamSplitter (1/4) m b j.1 j.2 ^ 2) = 1 := by
  interval_cases m
  · simp only [zero_add]
    conv_rhs => rw [← avg_one b]
    apply sum_congr rfl
    rintro ⟨r,l⟩ h
    obtain rfl : r+l=b := by simpa using h
    simpa [mul_assoc] using vacuum_sq r l
  · rw [Nat.add_comm 1 b]
    suffices hs : (3*((b:ℝ)+1)) * (∑ j ∈ antidiagonal (b+1),
        beamSplitter (1/4) 1 b j.1 j.2 ^ 2) = 3*((b:ℝ)+1) by
      exact (mul_eq_left₀ (by positivity : 3*((b:ℝ)+1) ≠ 0)).mp hs
    rw [mul_sum]
    conv_rhs => rw [show 3*((b:ℝ)+1) = 3*((b+1:ℕ):ℝ) by push_cast; ring,
      ← avg_variance (b+1)]
    apply sum_congr rfl
    rintro ⟨r,l⟩ h
    have he : r+l=b+1 := by simpa using h
    cases r with
    | zero =>
      have hl : l=b+1 := by omega
      subst l
      dsimp only
      rw [one_left_sq]
      simp [pow_succ]
      ring
    | succ r =>
      cases l with
      | zero =>
        have hr : b=r := by omega
        subst b
        dsimp only
        rw [one_right_sq]
        simp [pow_succ]
        ring
      | succ l =>
        have hb : b=r+l+1 := by omega
        subst b
        push_cast
        convert one_interior_sq r l using 1 <;> ring

theorem absent_amp (m b r l : ℕ) :
    beamSplitter 0 m b r l = if (r,l)=(b,m) then (-1:ℝ)^m else 0 := by
  unfold beamSplitter
  dsimp only
  by_cases hc : r+l=m+b
  · rw [ite_eq_left hc, Finset.sum_eq_single_of_mem 0 (by simp)]
    · rw [Finset.sum_eq_single_of_mem b (by simp)]
      · by_cases eq : r=b
        · subst r
          have hl : l=m := by omega
          subst l
          have hn : ((m.factorial:ℝ)*b.factorial) ≠ 0 := by positivity
          simp [mul_comm (b.factorial:ℝ) (m.factorial:ℝ),hn]
        · simp [eq, Ne.symm eq]
      · intro q hq hne
        have he : b-q ≠ 0 := by simp at hq; omega
        simp [he]
    · intro j _ hne
      apply Finset.sum_eq_zero
      intro q _
      have he : j+(b-q) ≠ 0 := by omega
      simp only [Real.sqrt_zero, zero_pow he, mul_zero, zero_mul, ite_self]
  · have he : (r,l) ≠ (b,m) := by
      rintro h; cases h; exact hc (by omega)
    simp [hc,he]

theorem absent_sector_unit (m b : ℕ) :
    (∑ j ∈ antidiagonal (m+b), beamSplitter 0 m b j.1 j.2 ^ 2) = 1 := by
  rw [Finset.sum_eq_single_of_mem (b,m) (by simp [Nat.add_comm])]
  · rw [absent_amp, ite_eq_left rfl, ← pow_mul, Nat.mul_comm m 2, pow_mul]; norm_num
  · intro j _ h
    simp [absent_amp,h]

theorem thermal_sum (B : ℝ) (hB : 0 ≤ B) :
    HasSum (thermalWeight B) 1 := by
  have hpos : 0 < 1+B := by linarith
  have h : ‖B/(1+B)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hB hpos.le), div_lt_iff₀ hpos]
    linarith
  have he := (hasSum_geometric_of_norm_lt_one h).mul_right ((1+B)⁻¹)
  convert he using 1
  · ext b; simp [thermalWeight,div_eq_mul_inv]
  · field_simp
    ring

end PC385
end
end

section
open QuantumIllumination Finset
noncomputable section
namespace PC385

def theta (target : Bool) : ℝ := if target then 1/4 else 0
def bathMass (target : Bool) (b : ℕ) := thermalWeight ((1/100)/(1-theta target)) b

private def grid (b : ℕ) := (range (b+2)) ×ˢ (range (b+2))

private theorem off_sector (t : ℝ) (m b r l : ℕ) (h : r+l ≠ m+b) :
    beamSplitter t m b r l = 0 := by simp [beamSplitter,h]

private theorem grid_unit (target : Bool) (b m : ℕ) (hm : m ≤ 1) :
    ∑ j ∈ grid b, beamSplitter (theta target) m b j.1 j.2^2 = 1 := by
  have hsub : antidiagonal (m+b) ⊆ grid b := by
    rintro ⟨r,l⟩ h
    have he : r+l=m+b := by simpa using h
    simp [grid]; omega
  rw [← sum_subset hsub]
  · cases target
    · exact absent_sector_unit m b
    · exact present_sector_unit m b hm
  · intro j _ hj
    rw [off_sector _ _ _ _ _ (by simpa using hj)]
    norm_num

def signalOut (target : Bool) (u : ℝ) (b r l : ℕ) : ℝ :=
  Real.sqrt (1-u) * beamSplitter (theta target) 0 b r l +
    Real.sqrt u * beamSplitter (theta target) 1 b r l

theorem signalOut_unit (target : Bool) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (b : ℕ) :
    ∑ j ∈ grid b, signalOut target u b j.1 j.2 ^ 2 = 1 := by
  have split (r l : ℕ) : signalOut target u b r l ^ 2 =
      (1-u)*beamSplitter (theta target) 0 b r l^2 + u*beamSplitter (theta target) 1 b r l^2 := by
    unfold signalOut
    by_cases h : r+l=0+b
    · rw [off_sector _ 1 b r l (by omega)]
      simp [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hu.2)]
    · rw [off_sector _ 0 b r l h]
      simp [mul_pow,Real.sq_sqrt hu.1]
  simp_rw [split]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, grid_unit _ _ 0 (by decide),
    grid_unit _ _ 1 (by decide)]
  ring

private theorem zero_one_product (target : Bool) (u : ℝ) (b l : ℕ) :
    signalOut target u b 0 l * signalOut target u b 1 l =
      if l=b then Real.sqrt (1-u)*Real.sqrt u *
        (beamSplitter (theta target) 0 b 0 b * beamSplitter (theta target) 1 b 1 b)
      else 0 := by
  unfold signalOut
  by_cases he : l=b
  · subst l
    simp [off_sector _ 1 b 0 b (by omega), off_sector _ 0 b 1 b (by omega)]
    ring
  · by_cases h : l=b+1
    · subst l
      simp [off_sector _ 0 b 1 (b+1) (by omega), off_sector _ 1 b 1 (b+1) (by omega)]
    · simp [he, off_sector _ 0 b 0 l (by omega), off_sector _ 1 b 0 l (by omega)]

def signOf (bit : Bool) : ℝ := if bit then 1 else -1

/-- The square of the detector output amplitude summed by bit. Index 0 groups
    the two low return levels. Each higher level has one output per bit. -/
def observedMass (target bit : Bool) (u : ℝ) (b r l : ℕ) : ℝ :=
  if r = 0 then (signalOut target u b 0 l + signOf bit * signalOut target u b 1 l)^2/2
  else if r = 1 then 0 else (signalOut target u b r l)^2 / 2

theorem bit_sector (target bit : Bool) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (b : ℕ) :
    (∑ j ∈ grid b, observedMass target bit u b j.1 j.2) =
    1/2 + signOf bit * (Real.sqrt (1-u)*Real.sqrt u) *
      (beamSplitter (theta target) 0 b 0 b * beamSplitter (theta target) 1 b 1 b) := by
  have row (l : ℕ) :
      (∑ r ∈ range (b+2), observedMass target bit u b r l) =
      (∑ r ∈ range (b+2), signalOut target u b r l^2)/2 +
        signOf bit * (signalOut target u b 0 l * signalOut target u b 1 l) := by
    rw [sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ']
    simp [observedMass, ← Finset.sum_div, signOf]
    split <;> ring
  have he (f : ℕ → ℕ → ℝ) :
      (∑ j ∈ grid b, f j.1 j.2) = ∑ l ∈ range (b+2), ∑ r ∈ range (b+2), f r l := by
    rw [grid, sum_product, sum_comm]
  rw [he, show (fun l => ∑ r ∈ range (b+2), observedMass target bit u b r l) = _ from funext row,
    sum_add_distrib, ← sum_div, ← he, signalOut_unit _ _ hu, ← mul_sum]
  simp_rw [zero_one_product]
  simp [Finset.sum_ite_eq']
  ring

private theorem bath_nonneg (target : Bool) (b : ℕ) : 0 ≤ bathMass target b := by
  cases target <;> unfold bathMass thermalWeight theta <;> norm_num <;> positivity

theorem bath_unit (target : Bool) : HasSum (bathMass target) 1 := by
  apply thermal_sum
  cases target <;> norm_num [theta]

private theorem amp_bound (target : Bool) (m b : ℕ) (hm : m ≤ 1) :
    |beamSplitter (theta target) m b m b| ≤ 1 := by
  have h := Finset.single_le_sum (s := grid b)
    (f := fun j : ℕ × ℕ => beamSplitter (theta target) m b j.1 j.2^2)
    (fun j _ => sq_nonneg _) (show (m,b) ∈ grid b by simp [grid]; omega)
  rw [grid_unit _ _ _ hm] at h
  rw [abs_le]; constructor <;> nlinarith

private def crossTerm (target : Bool) (b : ℕ) : ℝ :=
  bathMass target b * beamSplitter (theta target) 0 b 0 b * beamSplitter (theta target) 1 b 1 b

theorem cross_sum (target : Bool) :
    HasSum (crossTerm target) (if target then 5000/10201 else 0) := by
  have hs : Summable (crossTerm target) := by
    apply Summable.of_norm_bounded (bath_unit target).summable
    intro b
    rw [Real.norm_eq_abs,crossTerm,abs_mul,abs_mul,abs_of_nonneg (bath_nonneg _ _)]
    calc
      _ ≤ bathMass target b * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (amp_bound _ 0 _ (by decide)) (bath_nonneg _ _))
          (amp_bound _ 1 _ (by decide)) (abs_nonneg _) (by positivity [bath_nonneg target b])
      _ = _ := by ring
  convert hs.hasSum using 1
  cases target
  · simpa [crossTerm,bathMass,theta] using replacer_coherence.symm
  · exact detector_coherence.symm

def bitProb (target bit : Bool) (u : ℝ) : ℝ :=
  1/2 + signOf bit * (Real.sqrt (1-u)*Real.sqrt u) * (if target then 5000/10201 else 0)

/-- Exact binary detector probability, including the entire thermal distribution. -/
theorem thermal_bit_probability (target bit : Bool) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun b => bathMass target b *
      ∑ j ∈ grid b, observedMass target bit u b j.1 j.2) (bitProb target bit u) := by
  have h := ((bath_unit target).mul_left (1/2:ℝ)).add
    ((cross_sum target).mul_left (signOf bit * (Real.sqrt (1-u)*Real.sqrt u)))
  convert h using 1
  · ext b
    rw [bit_sector _ _ _ hu]
    unfold crossTerm
    ring
  · simp [bitProb]

end PC385
end
end

section
open QuantumIllumination
open scoped lp

noncomputable section
namespace PC385

abbrev FiniteKet (f : SignalMemory) := (Function.support (fun j => f j)).Finite

theorem return_support (θ B : ℝ) (bath : ℕ × ℕ) (f : SignalMemory) (hf : FiniteKet f) :
    (Function.support (fun j : Label => returnAmplitude θ B bath f j.1 j.2)).Finite := by
  rcases bath with ⟨lost,b⟩
  apply (hf.image (fun j : Label => (j.1+b-lost, j.2))).subset
  rintro ⟨r,m⟩ h
  change returnAmplitude θ B (lost,b) f r m ≠ 0 at h
  unfold returnAmplitude at h
  have hf' : f (r+lost-b,m) ≠ 0 := by intro h0; exact h (by simp [h0])
  have hcons : r+lost = (r+lost-b)+b := by
    by_contra he
    exact h (by simp [beamSplitter, he])
  exact ⟨(r+lost-b,m),hf',Prod.ext (by dsimp; omega) rfl⟩

/-- A bath branch of a finitely supported signal is a genuine Hilbert-space vector. -/
def returnKet (θ B : ℝ) (bath : ℕ × ℕ) (f : SignalMemory) (hf : FiniteKet f) :
    SignalMemory :=
  ⟨fun j => returnAmplitude θ B bath f j.1 j.2,
    (memℓp_zero (return_support θ B bath f hf)).of_exponent_ge (by norm_num)⟩

theorem returnKet_finite (θ B : ℝ) (bath : ℕ × ℕ) (f : SignalMemory) (hf : FiniteKet f) :
    FiniteKet (returnKet θ B bath f hf) := return_support θ B bath f hf

theorem ket_single (j : Label) (a : ℂ) : FiniteKet (lp.single 2 j a) := by
  apply (Set.finite_singleton j).subset
  intro i hi
  by_contra hn
  exact hi (by simp [lp.single_apply, show i ≠ j from hn])

theorem ket_add {f g : SignalMemory} (hf : FiniteKet f) (hg : FiniteKet g) :
    FiniteKet (f+g) := (hf.union hg).subset (Function.support_add _ _)

theorem ket_smul {f : SignalMemory} (hf : FiniteKet f) (a : ℂ) :
    FiniteKet (a • f) := by
  apply hf.subset
  intro i hi
  contrapose! hi
  have h : f i = 0 := by simpa using hi
  simp [lp.coeFn_smul, h]

theorem finite_map {U : SignalMemory →ₗᵢ[ℂ] SignalMemory}
    (hcol : ∀ i a, FiniteKet (U (lp.single 2 i a))) {f : SignalMemory} (hf : FiniteKet f) :
    FiniteKet (U f) := by
  classical
  let s := hf.toFinset
  have heq : f = ∑ i ∈ s, lp.single 2 i (f i) := by
    ext j
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
    by_cases h : j ∈ s
    · simp [h]
    · have hv : f j = 0 := by simpa [s, Function.support] using h
      simp [h,hv]
  rw [heq, map_sum]
  induction s using Finset.induction with
  | empty => simp [FiniteKet]
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact ket_add (hcol _ _) ih

theorem feedback_finite (u : Label → ℝ) (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) 1)
    {f : SignalMemory} (hf : FiniteKet f) : FiniteKet (feedbackStep u hu f) := by
  apply finite_map (U := prepareProbe u hu) (f := readReturn f)
  · intro i a
    rw [prepareProbe_single]
    exact ket_smul (ket_add (ket_single _ _) (ket_single _ _)) _
  · apply finite_map (U := readReturn) _ hf
    intro i a
    rw [readReturn_single]
    exact ket_smul (ket_add (ket_single _ _) (ket_single _ _)) _

abbrev BranchVector := {f : SignalMemory // FiniteKet f}

/-- Signal after k observations, with hidden bath labels used only for tracing. -/
def sentBranch (M : ℕ) (θ B : ℝ) : (k : ℕ) → BathHistory k → BranchVector
  | 0, _ => ⟨probe (1/256) (0,0), ket_add (ket_single _ _) (ket_single _ _)⟩
  | k+1, h =>
    let old := sentBranch M θ B k (Fin.tail h)
    let ret := returnKet θ B (h 0) old.1 old.2
    ⟨feedbackStep (nextEnergy M (k+1)) (nextEnergy_bounds _ _) ret,
      feedback_finite _ _ (returnKet_finite _ _ _ _ old.2)⟩

def returnedBranch (M k : ℕ) (θ B : ℝ) (h : BathHistory (k+1)) : SignalMemory :=
  let s := sentBranch M θ B k (Fin.tail h)
  returnKet θ B (h 0) s.1 s.2

/-- The only remaining run obligation is the unconditional input-energy estimate. -/
def hypothesisRun (n : ℕ) (θ B N : ℝ)
    (energy : ∀ k : Fin (n+1),
      signalPhotonMean (fun h => (sentBranch (n+1) θ B k.val h).1) ≤ ENNReal.ofReal N) :
    HypothesisRun (protocol n) θ B N where
  sent k h := (sentBranch (n+1) θ B k.val h).1
  returned k h := returnedBranch (n+1) k.val θ B h
  start _ := rfl
  channel _ _ _ _ := rfl
  next _ _ := rfl
  energy := energy

end PC385
end
end

section
open QuantumIllumination
open scoped lp
noncomputable section
namespace PC385

def tag (r : ℕ) (bit : Bool) := 2*r + if bit then 0 else 1

private theorem column_entry (j : Label) (r k : ℕ) (bit : Bool) :
    readColumn j (tag r bit,k) =
      (if r ≠ 1 ∧ j=(r,k) then halfAmp else 0) +
      (if r=0 ∧ j=(1,k) then (signOf bit : ℂ)*halfAmp else 0) := by
  rcases j with ⟨s,m⟩
  by_cases hmk : m=k
  · subst m
    cases bit <;> simp only [readColumn, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply, tag,
      firstTag, secondSign, signOf, Bool.false_eq_true, ite_false, ite_true,
      Nat.add_zero, Prod.mk.injEq, and_true, Complex.ofReal_one, Complex.ofReal_neg]
    all_goals split_ifs <;> first | omega | simp_all
  · simp [readColumn, lp.single_apply, Prod.mk.injEq, hmk, Ne.symm hmk]

theorem read_coordinate (f : SignalMemory) (r k : ℕ) (bit : Bool) :
    readReturn f (tag r bit,k) =
      (if r ≠ 1 then f (r,k)*halfAmp else 0) +
      (if r=0 then f (1,k)*((signOf bit:ℂ)*halfAmp) else 0) := by
  let ev : SignalMemory →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : Label => ℂ) 2 (tag r bit,k)
  have h := (read_orthonormal.orthogonalFamily.hasSum_linearIsometry f).mapL ev
  change HasSum (fun j => f j * readColumn j (tag r bit,k)) (readReturn f (tag r bit,k)) at h
  have ha := hasSum_ite_eq (r,k) (if r≠1 then f (r,k)*halfAmp else 0)
  have hb := hasSum_ite_eq (1,k) (if r=0 then f (1,k)*((signOf bit:ℂ)*halfAmp) else 0)
  apply h.unique
  convert ha.add hb using 1
  ext j
  rw [column_entry]
  simp only [mul_add]
  split_ifs <;> simp_all

def localProbe (u : ℝ) (m : ℕ) : ℝ :=
  if m=0 then Real.sqrt (1-u) else if m=1 then Real.sqrt u else 0

theorem prepared_local (u : Label → ℝ) (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) 1)
    (v : SignalMemory) (j : Label) (m : ℕ) :
    prepareProbe u hu v (slot m j) = v j * (localProbe (u j) m : ℂ) := by
  rw [prepare_coordinate]
  congr 1
  simp [probe, slot, localProbe, lp.single_apply]
  split_ifs <;> simp_all

private theorem return_local (target : Bool) (f : SignalMemory) (hf : FiniteKet f)
    (u : ℝ) (c : ℂ) (k : ℕ) (hloc : ∀ m, f (m,k) = c*(localProbe u m : ℂ))
    (b r l : ℕ) :
    returnKet (theta target) (1/100) (l,b) f hf (r,k) =
      c * ((Real.sqrt (bathMass target b)*signalOut target u b r l : ℝ):ℂ) := by
  change returnAmplitude (theta target) (1/100) (l,b) f r k = _
  unfold returnAmplitude signalOut
  dsimp only
  rw [hloc]
  by_cases h0 : r+l=b
  · have h1 : r+l≠1+b := by omega
    simp [h0, localProbe, show beamSplitter (theta target) 1 b r l = 0 by simp [beamSplitter,h1],
      bathMass]
    ring
  · by_cases h1 : r+l=1+b
    · have h2 : r+l-b=1 := by omega
      simp [h2,localProbe,show beamSplitter (theta target) 0 b r l = 0 by simp [beamSplitter,h0],
        bathMass]
      ring
    · rw [show beamSplitter (theta target) 0 b r l = 0 by simp [beamSplitter,h0],
        show beamSplitter (theta target) 1 b r l = 0 by simp [beamSplitter,h1]]
      by_cases hr : r+l<b
      · have hd : r+l-b=0 := by omega
        simp [hd,beamSplitter,h0]
      · have hd : r+l-b≠0 := by omega
        have ho : r+l-b≠1 := by omega
        simp [localProbe,hd,ho]

private def signedSignal (target bit : Bool) (u : ℝ) (b r l : ℕ) : ℝ :=
  if r=0 then signalOut target u b 0 l + signOf bit * signalOut target u b 1 l
  else if r=1 then 0 else signalOut target u b r l

theorem branch_weight (target bit : Bool) (f : SignalMemory) (hf : FiniteKet f)
    (u : ℝ) (c : ℂ) (k : ℕ) (hloc : ∀ m, f (m,k) = c*(localProbe u m : ℂ))
    (b r l : ℕ) :
    ‖readReturn (returnKet (theta target) (1/100) (l,b) f hf) (tag r bit,k)‖^2 =
      ‖c‖^2 * bathMass target b * observedMass target bit u b r l := by
  have ha : readReturn (returnKet (theta target) (1/100) (l,b) f hf) (tag r bit,k) =
      c * ((Real.sqrt (bathMass target b)*Real.sqrt (1/2)*signedSignal target bit u b r l : ℝ):ℂ) := by
    rw [read_coordinate]
    simp_rw [return_local target f hf u c k hloc]
    by_cases h0 : r=0
    · subst r
      simp [signedSignal,halfAmp]; ring
    · by_cases h1 : r=1
      · subst r; simp [signedSignal]
      · simp [signedSignal,h1,h0,halfAmp]; ring
  have hn : 0 ≤ bathMass target b := by
    cases target <;> unfold bathMass thermalWeight theta <;> norm_num <;> positivity
  rw [ha,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow, sq_abs]
  simp only [mul_pow,Real.sq_sqrt hn,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  unfold signedSignal observedMass
  split_ifs <;> ring

/-- Actual readout weights at one stored memory record after tracing its bath. -/
theorem readout_bath_sum (target bit : Bool) (f : SignalMemory) (hf : FiniteKet f)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (c : ℂ) (k : ℕ)
    (hloc : ∀ m, f (m,k) = c*(localProbe u m : ℂ)) :
    HasSum (fun b : ℕ => ∑ j ∈ (Finset.range (b+2)) ×ˢ (Finset.range (b+2)),
      ‖readReturn (returnKet (theta target) (1/100) (j.2,b) f hf) (tag j.1 bit,k)‖^2)
      (‖c‖^2 * bitProb target bit u) := by
  convert (thermal_bit_probability target bit u hu).mul_left (‖c‖^2) using 1
  ext b
  simp_rw [branch_weight target bit f hf u c k hloc]
  rw [← Finset.mul_sum, mul_assoc]
  rfl

end PC385
end
end

section
open QuantumIllumination
open scoped ENNReal lp

noncomputable section
namespace PC385

private theorem signal_cutoff (t : Bool) (u : ℝ) (b r l : ℕ) (h : b+1 < r+l) :
    signalOut t u b r l = 0 := by
  simp [signalOut,beamSplitter,show r+l ≠ b by omega,show r+l ≠ 1+b by omega]

private theorem mass_cutoff (t bit : Bool) (u : ℝ) (b r l : ℕ)
    (h : b+2 ≤ r ∨ b+2 ≤ l) : observedMass t bit u b r l = 0 := by
  unfold observedMass
  split_ifs with h0 h1
  · subst r
    rw [signal_cutoff _ _ _ _ _ (by omega),signal_cutoff _ _ _ _ _ (by omega)]
    simp
  · rfl
  · rw [signal_cutoff _ _ _ _ _ (by omega)]
    simp

/-- Sum over every hidden label and readout port for one bit at a fixed record. -/
theorem readout_total (t bit : Bool) (f : SignalMemory) (hf : FiniteKet f)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (c : ℂ) (k : ℕ)
    (hloc : ∀ m, f (m,k) = c*(localProbe u m : ℂ)) :
    (∑' bath : ℕ × ℕ, ∑' r : ℕ, ENNReal.ofReal
      (‖readReturn (returnKet (theta t) (1/100) bath f hf) (tag r bit,k)‖^2)) =
      ENNReal.ofReal (‖c‖^2 * bitProb t bit u) := by
  let w := fun (b : ℕ) (j : ℕ × ℕ) =>
    ‖readReturn (returnKet (theta t) (1/100) (j.2,b) f hf) (tag j.1 bit,k)‖^2
  let s := fun b => Finset.range (b+2) ×ˢ Finset.range (b+2)
  have hs : HasSum (fun b => ∑ j ∈ s b, w b j) _ := readout_bath_sum t bit f hf u hu c k hloc
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => Finset.sum_nonneg
    (fun _ _ => sq_nonneg _)) hs.summable]
  change (∑' p : ℕ × ℕ, ∑' r, ENNReal.ofReal (w p.2 (r,p.1))) = _
  rw [ENNReal.tsum_prod (f := fun l b => ∑' r, ENNReal.ofReal (w b (r,l))), ENNReal.tsum_comm]
  apply tsum_congr
  intro b
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_prod, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => sq_nonneg _)]
  apply tsum_eq_sum
  rintro ⟨r,l⟩ hj
  have he : b+2 ≤ r ∨ b+2 ≤ l := by
    simp [s] at hj
    omega
  change ENNReal.ofReal (‖readReturn (returnKet (theta t) (1/100) (l,b) f hf) (tag r bit,k)‖^2) = 0
  rw [branch_weight t bit f hf u c k hloc,mass_cutoff _ _ _ _ _ _ he,mul_zero,ENNReal.ofReal_zero]

def recordAmp (M : ℕ) (t : Bool) : (k : ℕ) → BathHistory k → ℕ → ℂ
  | 0, _, a => if a=0 then 1 else 0
  | k+1, h, a => readReturn (returnedBranch M k (theta t) (1/100) h) (Nat.unpair a)

def recordEnergy (M : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1/256
  | k+1, a => nextEnergy M (k+1) (Nat.unpair a)

theorem recordEnergy_bounds (M k a : ℕ) : recordEnergy M k a ∈ Set.Icc (0:ℝ) 1 := by
  cases k with
  | zero => norm_num [recordEnergy,Set.mem_Icc]
  | succ k => exact nextEnergy_bounds _ _ _

/-- Factorization of the signal amplitude at an arbitrary adaptive memory record. -/
theorem sent_at_record (M : ℕ) (t : Bool) (k : ℕ) (h : BathHistory k) (a m : ℕ) :
    (sentBranch M (theta t) (1/100) k h).1 (m,a) =
      recordAmp M t k h a * (localProbe (recordEnergy M k a) m : ℂ) := by
  cases k with
  | zero =>
    have hp : Nat.pair 0 0 = 0 := rfl
    simp [sentBranch,probe,slot,recordAmp,recordEnergy,localProbe,lp.single_apply,hp,
      Pi.single_apply]
    split_ifs <;> simp_all
  | succ k =>
    have he := prepared_local (nextEnergy M (k+1)) (nextEnergy_bounds _ _)
      (readReturn (returnedBranch M k (theta t) (1/100) h)) (Nat.unpair a) m
    change prepareProbe (nextEnergy M (k+1)) (nextEnergy_bounds _ _)
      (readReturn (returnedBranch M k (theta t) (1/100) h)) (m,a) = _
    simpa only [slot,Nat.pair_unpair,recordAmp,recordEnergy] using he

def recordWeight (M : ℕ) (t : Bool) (k : ℕ) (h : BathHistory k) (a : ℕ) :=
  ENNReal.ofReal (‖recordAmp M t k h a‖^2)

/-- The true conditional transition law of the protocol at every adaptive history. -/
theorem next_record_weight (M : ℕ) (t bit : Bool) (k : ℕ) (h : BathHistory k) (a : ℕ) :
    (∑' bath : ℕ × ℕ, ∑' r : ℕ,
      recordWeight M t (k+1) (Fin.cons bath h) (Nat.pair (tag r bit) a)) =
      recordWeight M t k h a * ENNReal.ofReal (bitProb t bit (recordEnergy M k a)) := by
  have he := readout_total t bit _ (sentBranch M (theta t) (1/100) k h).2
    _ (recordEnergy_bounds M k a) _ a (sent_at_record M t k h a)
  simpa [recordWeight,recordAmp,returnedBranch,ENNReal.ofReal_mul (sq_nonneg _)] using he


private def extendRecord (k : ℕ) :
    (BathHistory k × ℕ × Bool × (ℕ × ℕ) × ℕ) ≃ (BathHistory (k+1) × ℕ) where
  toFun := fun ⟨h,a,bit,bath,r⟩ => (Fin.cons bath h,Nat.pair (tag r bit) a)
  invFun := fun ⟨h,a⟩ =>
    let j := Nat.unpair a
    (Fin.tail h,j.2,decide (j.1%2=0),h 0,j.1/2)
  left_inv := by
    rintro ⟨h,a,bit,bath,r⟩
    cases bit <;> simp [tag,Nat.mul_comm]
    omega
  right_inv := by
    rintro ⟨h,a⟩
    simp only [Fin.cons_self_tail,Prod.mk.injEq,true_and]
    conv_rhs => rw [← Nat.pair_unpair a]
    congr 1
    unfold tag
    split <;> simp_all <;> omega

private theorem sum_extensions (k : ℕ) (g : BathHistory (k+1) → ℕ → ℝ≥0∞) :
    (∑' (h : BathHistory (k+1)) (a : ℕ), g h a) =
    ∑' (h : BathHistory k) (a : ℕ) (bit : Bool) (bath : ℕ × ℕ) (r : ℕ),
      g (Fin.cons bath h) (Nat.pair (tag r bit) a) := by
  rw [← ENNReal.tsum_prod, ← (extendRecord k).tsum_eq]
  change (∑' x : BathHistory k × ℕ × Bool × (ℕ × ℕ) × ℕ,
    g (Fin.cons x.2.2.2.1 x.1) (Nat.pair (tag x.2.2.2.2 x.2.2.1) x.2.1)) = _
  rw [ENNReal.tsum_prod (f := fun (h : BathHistory k) (x : ℕ × Bool × (ℕ × ℕ) × ℕ) =>
    g (Fin.cons x.2.2.1 h) (Nat.pair (tag x.2.2.2 x.2.1) x.1))]
  apply tsum_congr
  intro h
  rw [ENNReal.tsum_prod (f := fun a (x : Bool × (ℕ × ℕ) × ℕ) =>
    g (Fin.cons x.2.1 h) (Nat.pair (tag x.2.2 x.1) a))]
  apply tsum_congr
  intro a
  rw [ENNReal.tsum_prod (f := fun bit (x : (ℕ × ℕ) × ℕ) => g (Fin.cons x.1 h) (Nat.pair (tag x.2 bit) a))]
  apply tsum_congr
  intro bit
  exact ENNReal.tsum_prod (f := fun bath r => g (Fin.cons bath h) (Nat.pair (tag r bit) a))

def energyFor (M k : ℕ) (s : List Bool) : ℝ :=
  if k=0 ∨ k<9*M/10 then 1/256 else
    if (firstDecision (s.take (9*M/10))).isNone then 1/2 else 0

theorem energyFor_record (M k a : ℕ) : energyFor M k (tagBits k a) = recordEnergy M k a := by
  cases k <;> simp [energyFor,recordEnergy,nextEnergy]

def expectation (M : ℕ) (t : Bool) (k : ℕ) (g : List Bool → ℝ≥0∞) :=
  ∑' (h : BathHistory k) (a : ℕ), recordWeight M t k h a * g (tagBits k a)

theorem expectation_zero (M : ℕ) (t : Bool) (g : List Bool → ℝ≥0∞) :
    expectation M t 0 g = g [] := by
  simp [expectation,recordWeight,recordAmp,tagBits,apply_ite]

/-- The distribution of the actual quantum records obeys the classical binary recursion. -/
theorem expectation_succ (M : ℕ) (t : Bool) (k : ℕ) (g : List Bool → ℝ≥0∞) :
    expectation M t (k+1) g =
      expectation M t k (fun s => ∑' bit : Bool,
        ENNReal.ofReal (bitProb t bit (energyFor M k s)) * g (s++[bit])) := by
  unfold expectation
  rw [sum_extensions]
  apply tsum_congr
  intro h
  apply tsum_congr
  intro a
  rw [← ENNReal.tsum_mul_left,energyFor_record]
  apply tsum_congr
  intro bit
  have hb (r : ℕ) : tagBits (k+1) (Nat.pair (tag r bit) a) = tagBits k a ++ [bit] := by
    cases bit <;> simp [tagBits,Nat.unpair_pair,tag]
  simp_rw [hb,ENNReal.tsum_mul_right]
  rw [next_record_weight,mul_assoc]


theorem mean_as_expectation (M : ℕ) (t : Bool) (k : ℕ) :
    signalPhotonMean (fun h => (sentBranch M (theta t) (1/100) k h).1) =
    expectation M t k (fun s => ENNReal.ofReal (energyFor M k s)) := by
  unfold signalPhotonMean expectation
  apply tsum_congr
  intro h
  rw [ENNReal.tsum_prod (f := fun (m a : ℕ) => (m:ℝ≥0∞) *
    ENNReal.ofReal (‖(sentBranch M (theta t) (1/100) k h).1 (m,a)‖^2)),
    ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  rw [tsum_eq_single 1, sent_at_record]
  · simp only [energyFor_record,Nat.cast_one,one_mul,localProbe,one_ne_zero,ite_false,ite_true,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
      Real.sq_sqrt (recordEnergy_bounds M k a).1,recordWeight,ENNReal.ofReal_mul (sq_nonneg _)]
  · intro m hm
    by_cases h0 : m=0
    · simp [h0]
    · rw [sent_at_record]
      simp [localProbe,h0,hm]

theorem bitProb_bounds (t bit : Bool) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    bitProb t bit u ∈ Set.Icc (0:ℝ) 1 := by
  have h0 := Real.sq_sqrt hu.1
  have h1 := Real.sq_sqrt (sub_nonneg.mpr hu.2)
  have hp := mul_nonneg (Real.sqrt_nonneg (1-u)) (Real.sqrt_nonneg u)
  have hle : Real.sqrt (1-u)*Real.sqrt u ≤ 1/2 := by
    nlinarith [sq_nonneg (Real.sqrt (1-u)-Real.sqrt u)]
  cases t <;> cases bit <;> norm_num [bitProb,signOf,Set.mem_Icc] <;>
    constructor <;> linarith

theorem bitProb_total (t : Bool) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (∑' bit : Bool, ENNReal.ofReal (bitProb t bit u)) = 1 := by
  rw [tsum_bool,← ENNReal.ofReal_add (bitProb_bounds t false hu).1 (bitProb_bounds t true hu).1]
  have h : bitProb t false u + bitProb t true u = 1 := by
    cases t <;> norm_num [bitProb,signOf]
    ring
  simp [h]

theorem energyFor_bounds (M k : ℕ) (s : List Bool) : energyFor M k s ∈ Set.Icc (0:ℝ) 1 := by
  unfold energyFor
  split
  · norm_num [Set.mem_Icc]
  · split <;> norm_num [Set.mem_Icc]

theorem expectation_const (M : ℕ) (t : Bool) (k : ℕ) (c : ℝ≥0∞) :
    expectation M t k (fun _ => c) = c := by
  induction k with
  | zero => exact expectation_zero _ _ _
  | succ k ih =>
    rw [expectation_succ]
    simpa only [ENNReal.tsum_mul_right,bitProb_total t (energyFor_bounds _ _ _),one_mul] using ih

end PC385
end
end

section
open QuantumIllumination
open scoped ENNReal lp InnerProductSpace

noncomputable section
namespace PC385

theorem projected_coordinate (M : ℕ) (v : SignalMemory) (j : Label) :
    (acceptedSpace M).starProjection v j = if accepts M j then v j else 0 := by
  cases hj : accepts M j with
  | true =>
    have hm : (lp.single 2 j (1:ℂ) : SignalMemory) ∈ acceptedSpace M :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j,hj,rfl⟩)
    have he := (acceptedSpace M).inner_starProjection_left_eq_right (lp.single 2 j (1:ℂ)) v
    rw [(acceptedSpace M).starProjection_eq_self_iff.mpr hm] at he
    simpa [lp.inner_single_left,RCLike.inner_apply] using he.symm
  | false =>
    let ev : SignalMemory →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : Label => ℂ) 2 j
    have hsub : acceptedSpace M ≤ ev.ker := by
      apply Submodule.topologicalClosure_minimal _ _ ev.isClosed_ker
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      have hn : j ≠ i := by rintro rfl; simp [hj] at hi
      change (lp.single 2 i (1:ℂ) : SignalMemory) j = 0
      simp [lp.single_apply,hn]
    exact hsub ((acceptedSpace M).starProjection_apply_mem v)

def eventEffect (M : ℕ) (yes : Bool) : SignalMemory →L[ℂ] SignalMemory :=
  if yes then decisionEffect M else ContinuousLinearMap.id ℂ SignalMemory - decisionEffect M

theorem event_weight (M : ℕ) (yes : Bool) (v : SignalMemory) :
    HasSum (fun j : Label => if accepts M j = yes then ‖readReturn v j‖^2 else 0)
      (⟪v,eventEffect M yes v⟫_ℂ).re := by
  let p := acceptPart M v
  have hc (j : Label) : p j = if accepts M j then readReturn v j else 0 :=
    projected_coordinate _ _ _
  have ha : HasSum (fun j : Label => (⟪p j,p j⟫_ℂ).re) (⟪p,p⟫_ℂ).re :=
    (lp.hasSum_inner (𝕜 := ℂ) p p).mapL Complex.reCLM
  have hr : HasSum (fun j : Label => (⟪readReturn v j,readReturn v j⟫_ℂ).re)
      (⟪readReturn v,readReturn v⟫_ℂ).re :=
    (lp.hasSum_inner (𝕜 := ℂ) (readReturn v) (readReturn v)).mapL Complex.reCLM
  have had : ⟪v,decisionEffect M v⟫_ℂ = ⟪p,p⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right (acceptPart M) v (acceptPart M v)
  have hloc (z : ℂ) : (⟪z,z⟫_ℂ).re = ‖z‖^2 := by
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
  cases yes with
  | true =>
    simp only [eventEffect,ite_true,had]
    apply ha.congr_fun
    intro j
    rw [hloc,hc]
    cases accepts M j <;> simp
  | false =>
    have he := hr.sub ha
    simp only [eventEffect,Bool.false_eq_true,ite_false,sub_apply,
      ContinuousLinearMap.id_apply,inner_sub_right,had,Complex.sub_re]
    rw [← readReturn.inner_map_map v v]
    apply he.congr_fun
    intro j
    change _ = (⟪readReturn v j,readReturn v j⟫_ℂ).re - (⟪p j,p j⟫_ℂ).re
    rw [hloc,hloc,hc]
    cases accepts M j <;> simp

def recordDecision (M : ℕ) (s : List Bool) : Bool :=
  (firstDecision (s.take (9*M/10))).getD
    (decide (1/2 + bias (1/2)/2 ≤ frequency (s.drop (9*M/10))))

theorem outcome_as_expectation (M k : ℕ) (t yes : Bool) :
    outcomeProbability (eventEffect (k+1) yes) (returnedBranch M k (theta t) (1/100)) =
      expectation M t (k+1) (fun s => if recordDecision (k+1) s = yes then 1 else 0) := by
  apply tsum_congr
  intro h
  let v := returnedBranch M k (theta t) (1/100) h
  change ENNReal.ofReal (inner ℂ v (eventEffect (k+1) yes v)).re = _
  have hs := event_weight (k+1) yes v
  rw [← hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (by intro j; split <;> positivity) hs.summable,
    ← Nat.pairEquiv.tsum_eq (fun a => recordWeight M t (k+1) h a *
      (if recordDecision (k+1) (tagBits (k+1) a) = yes then 1 else 0))]
  apply tsum_congr
  rintro ⟨r,a⟩
  change ENNReal.ofReal (if recordDecision (k+1) (tagBits (k+1) (Nat.pair r a)) = yes
    then ‖readReturn v (r,a)‖^2 else 0) =
    recordWeight M t (k+1) h (Nat.pair r a) *
      (if recordDecision (k+1) (tagBits (k+1) (Nat.pair r a)) = yes then 1 else 0)
  by_cases he : recordDecision (k+1) (tagBits (k+1) (Nat.pair r a)) = yes <;>
    simp [recordWeight,recordAmp,he,v]

end PC385
end
end

section
open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace PC385

noncomputable def shiftSq (u : ℝ) : ℝ := (1/4) * u * (1-u) / (1+1/100)^4

theorem rate_margin :
    -(1/256 : ℝ) * Real.log (1 - (1/4)/(1+1/100)) < 1/768 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (101/76 : ℝ))
  rw [show (101/76 : ℝ) = (1 - (1/4)/(1+1/100))⁻¹ by norm_num, Real.log_inv] at h
  linarith

theorem budget_and_error (M m l : ℕ) (hM : 1000000 ≤ M)
    (hm : 89*M ≤ 100*m) (hl : M ≤ 10*l) :
    (1/2:ℝ) * Real.exp (-2*m*(1/10)^2*shiftSq (1/256)) ≤ 1/256 ∧
    Real.exp (-2*m*(9/10)^2*shiftSq (1/256)) +
      Real.exp (-(l:ℝ)*shiftSq (1/2)/2) ≤ Real.exp (-(M:ℝ)/768) := by
  have hbig : (1000000:ℝ) ≤ M := by exact_mod_cast hM
  have hm' : 89*(M:ℝ) ≤ 100*m := by exact_mod_cast hm
  have hl' : (M:ℝ) ≤ 10*l := by exact_mod_cast hl
  have seven : (128:ℝ) ≤ Real.exp 7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.exp_one_gt_two.le 7
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h
  constructor
  · have hweak : 7 ≤ 2*(m:ℝ)*(1/10)^2*shiftSq (1/256) := by
      norm_num [shiftSq]; linarith
    have h := le_trans seven (Real.exp_le_exp.mpr hweak)
    rw [show -2*(m:ℝ)*(1/10)^2*shiftSq (1/256) = -(2*m*(1/10)^2*shiftSq (1/256)) by ring,
      Real.exp_neg]
    have he := Real.exp_pos (2*m*(1/10)^2*shiftSq (1/256))
    rw [← div_eq_mul_inv, div_le_iff₀ he]
    linarith
  · have h1 : -2*(m:ℝ)*(9/10)^2*shiftSq (1/256) ≤ -(M:ℝ)/755 := by
      norm_num [shiftSq]; linarith
    have h2 : -(l:ℝ)*shiftSq (1/2)/2 ≤ -(M:ℝ)/755 := by
      norm_num [shiftSq]; linarith
    calc
      _ ≤ 2 * Real.exp (-(M:ℝ)/755) := by
        linarith only [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
      _ ≤ Real.exp 1 * Real.exp (-(M:ℝ)/755) :=
        mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith

theorem stage_sizes (M : ℕ) (h : 100 ≤ M) :
    89*M ≤ 100*(9*M/10) ∧ M ≤ 10*(M-9*M/10) := by omega

/-- Tail bound for the centered sum of independent [0,1]-valued observations. -/
theorem bounded_sample_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : n ≠ 0)
    (X : Fin n → Ω → ℝ) (meas : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0:ℝ) 1)
    (indep : iIndepFun (fun i ω => X i ω - μ[X i]) μ)
    (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | n*t ≤ ∑ i, (X i ω - μ[X i])} ≤ Real.exp (-2*n*t^2) := by
  have hsub (i : Fin n) :
      HasSubgaussianMGF (fun ω => X i ω - μ[X i]) (1/4 : ℝ≥0) μ := by
    convert hasSubgaussianMGF_of_mem_Icc (meas i) (bounded i) using 1; norm_num
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun indep
    (s := Finset.univ) (c := fun _ => (1/4 : ℝ≥0)) (fun i _ => hsub i)
    (ε := n*t) (mul_nonneg (Nat.cast_nonneg n) ht)
  convert h using 2; simp; field_simp; ring


end PC385
end

section
open MeasureTheory ProbabilityTheory

noncomputable section
namespace PC385

def trials (n : ℕ) (p : unitInterval) : Measure (Fin n → Bool) :=
  Measure.pi (fun _ => bernoulliMeasure true false p)

def score (b : Bool) : ℝ := if b then 1 else 0

def scoreMean {n : ℕ} (x : Fin n → Bool) : ℝ := (∑ i, score (x i))/n

theorem trial_tail (n : ℕ) (hn : 0 < n) (p : unitInterval) (t : ℝ) (ht : 0 ≤ t)
    (upper : Bool) :
    (trials n p).real {x | if upper then (p:ℝ)+t ≤ scoreMean x
                            else scoreMean x ≤ (p:ℝ)-t} ≤ Real.exp (-2*n*t^2) := by
  classical
  let μ := trials n p
  let ν := bernoulliMeasure true false p
  let g (b : Bool) : ℝ := if upper then score b else 1-score b
  let q : ℝ := if upper then p else 1-(p:ℝ)
  have hg : Measurable g := .of_discrete
  have hq (i : Fin n) : (∫ x, g (x i) ∂μ) = q := by
    have mp : MeasurePreserving (Function.eval i) μ ν := measurePreserving_eval _ _
    calc
      _ = ∫ b, g b ∂(Measure.map (Function.eval i) μ) :=
        (integral_map mp.measurable.aemeasurable hg.aestronglyMeasurable).symm
      _ = _ := by
        rw [mp.map_eq, show ν = bernoulliMeasure true false p from rfl,
          integral_bernoulliMeasure]
        cases upper <;> simp [g,q,score]
  let _ : IsProbabilityMeasure μ := by dsimp [μ,trials]; infer_instance
  have hind : iIndepFun (fun (i : Fin n) (x : Fin n → Bool) => g (x i) - ∫ w, g (w i) ∂μ) μ := by
    simp only [hq]
    change iIndepFun _ (Measure.pi (fun _ : Fin n => ν))
    exact iIndepFun_pi (μ := fun _ : Fin n => ν)
      (X := fun _ : Fin n => fun b => g b-q) (fun _ => (hg.sub_const q).aemeasurable)
  have hb := bounded_sample_tail μ (Nat.ne_of_gt hn) (fun i x => g (x i))
    (fun i => (hg.comp (measurable_pi_apply i)).aemeasurable)
    (fun i => ae_of_all _ (fun x => by cases upper <;> cases h : x i <;> norm_num [g,score,h]))
    hind t ht
  convert hb using 2
  congr 1
  ext x
  simp only [hq,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  cases upper <;> simp [q,g,scoreMean,Finset.sum_sub_distrib, div_le_iff₀ hn', le_div_iff₀ hn'] <;>
    constructor <;> intro h <;> linarith

end PC385
end
end

section
open QuantumIllumination MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace PC385

def sample (n : ℕ) (t : Bool) (u : ℝ) (g : List Bool → ℝ≥0∞) :=
  ∑' x : Fin n → Bool, (∏ i, ENNReal.ofReal (bitProb t (x i) u)) * g (List.ofFn x)

theorem sample_zero (t : Bool) (u : ℝ) (g : List Bool → ℝ≥0∞) :
    sample 0 t u g = g [] := by simp [sample]

theorem sample_succ (n : ℕ) (t : Bool) (u : ℝ) (g : List Bool → ℝ≥0∞) :
    sample (n+1) t u g = sample n t u (fun s => ∑' bit : Bool,
      ENNReal.ofReal (bitProb t bit u) * g (s++[bit])) := by
  unfold sample
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).tsum_eq]
  let F := fun (bit : Bool) (x : Fin n → Bool) =>
    let y : Fin (n+1) → Bool := (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)) (bit,x)
    (∏ i, ENNReal.ofReal (bitProb t (y i) u)) * g (List.ofFn y)
  change (∑' j : Bool × (Fin n → Bool), F j.1 j.2) = _
  rw [ENNReal.tsum_prod,ENNReal.tsum_comm]
  apply tsum_congr
  intro x
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro bit
  simp [F,Fin.prod_univ_castSucc,-List.ofFn_succ,List.ofFn_succ',Fin.snocEquiv,mul_assoc]

theorem sample_congr {n : ℕ} {t : Bool} {u : ℝ} {f g : List Bool → ℝ≥0∞}
    (he : ∀ s : List Bool, s.length=n → f s=g s) : sample n t u f = sample n t u g := by
  unfold sample
  apply tsum_congr
  intro x
  rw [he _ List.length_ofFn]

theorem sample_const (n : ℕ) (t : Bool) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (c : ℝ≥0∞) :
    sample n t u (fun _ => c) = c := by
  induction n with
  | zero => exact sample_zero _ _ _
  | succ n ih =>
    rw [sample_succ]
    simpa only [ENNReal.tsum_mul_right,bitProb_total t hu,one_mul] using ih

theorem weak_block (M k : ℕ) (hk : k ≤ 9*M/10) (t : Bool) (g : List Bool → ℝ≥0∞) :
    expectation M t k g = sample k t (1/256) g := by
  induction k generalizing g with
  | zero => rw [expectation_zero,sample_zero]
  | succ k ih =>
    rw [expectation_succ,ih (by omega),sample_succ]
    simp [energyFor,show k<9*M/10 by omega]

def lateEnergy (s : List Bool) : ℝ := if (firstDecision s).isNone then 1/2 else 0

theorem two_blocks (M d : ℕ) (hm : 0 < 9*M/10) (t : Bool) (g : List Bool → ℝ≥0∞) :
    expectation M t (9*M/10+d) g =
    sample (9*M/10) t (1/256) (fun s => sample d t (lateEnergy s) (fun y => g (s++y))) := by
  induction d generalizing g with
  | zero => simp [sample_zero,weak_block]
  | succ d ih =>
    rw [Nat.add_succ,expectation_succ,ih]
    apply sample_congr
    intro s hs
    rw [sample_succ]
    apply sample_congr
    intro y _
    have htake : (s++y).take (9*M/10) = s := by
      rw [List.take_append_of_le_length (by omega),← hs,List.take_length]
    have hu : energyFor M (9*M/10+d) (s++y) = lateEnergy s := by
      unfold energyFor lateEnergy
      split
      · omega
      · rw [htake]
    simp [hu,List.append_assoc]


def successChance (t : Bool) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : unitInterval :=
  ⟨bitProb t true u,bitProb_bounds _ _ hu⟩

private theorem one_minus_success (t : Bool) (u : ℝ) :
    1-bitProb t true u = bitProb t false u := by
  cases t <;> norm_num [bitProb,signOf]
  ring

private theorem bernoulli_atom (t b : Bool) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    bernoulliMeasure true false (successChance t u hu) {b} = ENNReal.ofReal (bitProb t b u) := by
  classical
  rw [bernoulliMeasure_apply _ (measurableSet_singleton b)]
  cases b
  · simp only [Set.mem_singleton_iff,Bool.true_eq_false,ite_false,ite_true]
    rw [← one_minus_success]
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  · simp only [Set.mem_singleton_iff,Bool.false_eq_true,ite_false,ite_true]
    rw [← ENNReal.ofReal_coe_nnreal]; rfl

def indicator (P : Prop) [Decidable P] : ℝ≥0∞ := if P then 1 else 0

theorem sample_event (n : ℕ) (t : Bool) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (P : List Bool → Prop) [DecidablePred P] :
    sample n t u (fun s => indicator (P s)) =
      trials n (successChance t u hu) {x | P (List.ofFn x)} := by
  classical
  rw [← Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet]
  apply tsum_congr
  intro x
  simp only [Set.indicator_apply,Set.mem_ofPred_eq,trials,Measure.pi_singleton,bernoulli_atom]
  by_cases h : P (List.ofFn x) <;> simp [indicator,h]

theorem frequency_ofFn {n : ℕ} (x : Fin n → Bool) : frequency (List.ofFn x) = scoreMean x := by
  have he : ((List.ofFn x).count true : ℝ) = ∑ i, score (x i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ,Fin.sum_univ_succ,List.count_cons]
      cases x 0 <;> simp [score,ih,add_comm]
  simp [frequency,scoreMean,he]

theorem sample_tail (n : ℕ) (hn : 0<n) (t : Bool) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (d : ℝ) (hd : 0≤d) (upper : Bool) :
    sample n t u (fun s => indicator (if upper then bitProb t true u+d ≤ frequency s
      else frequency s ≤ bitProb t true u-d)) ≤ ENNReal.ofReal (Real.exp (-2*n*d^2)) := by
  rw [sample_event n t u hu]
  simp_rw [frequency_ofFn]
  have h := trial_tail n hn (successChance t u hu) d hd upper
  have hf : IsProbabilityMeasure (trials n (successChance t u hu)) := by unfold trials; infer_instance
  have he := ENNReal.ofReal_le_ofReal h
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  exact he

end PC385
end
end

section
open QuantumIllumination
open scoped ENNReal

noncomputable section
namespace PC385

private theorem mono_sample {n : ℕ} {t : Bool} {u : ℝ} {f g : List Bool → ℝ≥0∞}
    (h : ∀ s, s.length=n → f s ≤ g s) : sample n t u f ≤ sample n t u g := by
  apply ENNReal.tsum_le_tsum
  intro x
  exact mul_le_mul_of_nonneg_left (h _ List.length_ofFn) zero_le

private theorem sample_add (n : ℕ) (t : Bool) (u : ℝ) (f g : List Bool → ℝ≥0∞) :
    sample n t u (fun s => f s + g s) = sample n t u f + sample n t u g := by
  simp only [sample,mul_add,ENNReal.tsum_add]

private theorem sample_scale (n : ℕ) (t : Bool) (u : ℝ) (c : ℝ≥0∞) (f : List Bool → ℝ≥0∞) :
    sample n t u (fun s => f s*c) = sample n t u f * c := by
  simp only [sample,← mul_assoc,ENNReal.tsum_mul_right]

private theorem huWeak : (1/256:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num [Set.mem_Icc]
private theorem huStrong : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num [Set.mem_Icc]

private def tailEvent (t : Bool) (u d : ℝ) (s : List Bool) : ℝ≥0∞ :=
  indicator (if !t then bitProb t true u + d ≤ frequency s else frequency s ≤ bitProb t true u-d)

private theorem tail_bound (n : ℕ) (hn : 0<n) (t : Bool) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (d : ℝ) (hd : 0≤d) : sample n t u (tailEvent t u d) ≤ ENNReal.ofReal (Real.exp (-2*n*d^2)) :=
  sample_tail n hn t u hu d hd (!t)

private theorem chance_eq (t : Bool) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    bitProb t true u = 1/2 + if t then bias u else 0 := by
  cases t <;> simp [bitProb,bias,signOf,Real.sqrt_mul hu.1]
  ring

private theorem bias_nonneg (u : ℝ) : 0 ≤ bias u := by unfold bias; positivity

private theorem bias_sq {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : (bias u)^2 = shiftSq u := by
  unfold bias shiftSq
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))]
  ring

private theorem late_le (t : Bool) (s : List Bool) : ENNReal.ofReal (lateEnergy s) ≤
    tailEvent t (1/256) (bias (1/256)/10) s * ENNReal.ofReal (1/2) := by
  unfold lateEnergy firstDecision tailEvent indicator
  rw [chance_eq t huWeak]
  cases t <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,add_zero]
    <;> split_ifs <;> simp_all <;> linarith

private theorem energy_late (M d : ℕ) (hm : 0<9*M/10) (t : Bool) :
    expectation M t (9*M/10+d) (fun s => ENNReal.ofReal (energyFor M (9*M/10+d) s)) ≤
      ENNReal.ofReal ((1/2)*Real.exp (-2*(9*M/10 : ℕ)*(1/10)^2*shiftSq (1/256))) := by
  let m := 9*M/10
  have red : expectation M t (m+d) (fun s => ENNReal.ofReal (energyFor M (m+d) s)) =
      sample m t (1/256) (fun s => ENNReal.ofReal (lateEnergy s)) := by
    rw [two_blocks _ _ hm]
    apply sample_congr
    intro s hs
    have he (y : List Bool) : energyFor M (m+d) (s++y) = lateEnergy s := by
      unfold energyFor lateEnergy
      split
      · dsimp [m] at *; omega
      · rw [List.take_append_of_le_length (by omega),← hs,List.take_length]
    simp_rw [he]
    apply sample_const
    unfold lateEnergy
    split <;> norm_num [Set.mem_Icc]
  rw [red]
  refine le_trans (mono_sample (fun s _ => late_le t s)) ?_
  rw [sample_scale]
  have h := tail_bound m hm t (1/256) huWeak (bias (1/256)/10)
    (div_nonneg (bias_nonneg _) (by norm_num))
  refine (mul_le_mul_of_nonneg_right h zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [mul_comm (Real.exp _)]
  congr 2
  rw [div_pow,bias_sq huWeak]
  dsimp [m]
  ring

theorem energy_budget (M : ℕ) (hM : 1000000 ≤ M) (t : Bool) (k : ℕ) :
    signalPhotonMean (fun h => (sentBranch M (theta t) (1/100) k h).1) ≤ ENNReal.ofReal (1/256) := by
  rw [mean_as_expectation]
  by_cases hk : k < 9*M/10
  · simp [energyFor,hk,expectation_const]
  · have he : k=9*M/10+(k-9*M/10) := by omega
    conv_lhs => rw [he]
    refine (energy_late _ _ (by omega) t).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (budget_and_error M _ _ hM (stage_sizes M (by omega)).1 (stage_sizes M (by omega)).2).1


private theorem early_wrong_le (t b : Bool) (s : List Bool) (hb : firstDecision s=some b) :
    indicator (b= !t) ≤ tailEvent t (1/256) (9*bias (1/256)/10) s := by
  unfold firstDecision at hb
  unfold indicator tailEvent
  rw [chance_eq t huWeak]
  cases t <;> cases b <;> simp_all [indicator]
  all_goals split_ifs at * <;> simp_all
  all_goals linarith

private theorem strong_wrong_le (t : Bool) (s : List Bool) :
    indicator (decide (1/2+bias (1/2)/2 ≤ frequency s) = !t) ≤
    tailEvent t (1/2) (bias (1/2)/2) s := by
  unfold tailEvent indicator
  rw [chance_eq t huStrong]
  cases t <;> simp
  split_ifs <;> simp_all
  linarith

private theorem error_given_prefix (M m l : ℕ) (hm : m=9*M/10) (hl : 0<l) (t : Bool)
    (s : List Bool) (hs : s.length=m) :
    sample l t (lateEnergy s) (fun y => indicator (recordDecision M (s++y) = !t)) ≤
      tailEvent t (1/256) (9*bias (1/256)/10) s +
        ENNReal.ofReal (Real.exp (-2*l*(bias (1/2)/2)^2)) := by
  have cut (y : List Bool) : recordDecision M (s++y) =
      (firstDecision s).getD (decide (1/2+bias (1/2)/2 ≤ frequency y)) := by
    simp [recordDecision,← hm,← hs]
  cases he : firstDecision s with
  | none =>
    simp_rw [cut,he,Option.getD_none]
    rw [show lateEnergy s=1/2 by simp [lateEnergy,he]]
    exact (mono_sample (fun y _ => strong_wrong_le t y)).trans
      ((tail_bound l hl t _ huStrong _ (div_nonneg (bias_nonneg _) (by norm_num))).trans
        (le_add_left le_rfl))
  | some b =>
    simp_rw [cut,he,Option.getD_some]
    rw [show lateEnergy s=0 by simp [lateEnergy,he]]
    have hconst := sample_const l t (u := 0) (by norm_num [Set.mem_Icc]) (indicator (b = !t))
    exact hconst.le.trans ((early_wrong_le t b s he).trans (le_add_right le_rfl))

theorem decision_error (M : ℕ) (hM : 1000000 ≤ M) (t : Bool) :
    expectation M t M (fun s => indicator (recordDecision M s = !t)) ≤
      ENNReal.ofReal (Real.exp (-(M:ℝ)/768)) := by
  let m := 9*M/10
  let l := M-m
  have hml : M=m+l := by dsimp [m,l]; omega
  have hm : 0 < m := by dsimp [m]; omega
  have hl : 0 < l := by dsimp [m,l]; omega
  have hb := two_blocks M l hm t (fun s => indicator (recordDecision M s = !t))
  change expectation M t (m+l) _ = _ at hb
  rw [← hml] at hb
  rw [hb]
  refine (mono_sample (fun s hs => error_given_prefix M m l rfl hl t s hs)).trans ?_
  rw [sample_add,sample_const _ _ huWeak]
  have hw := tail_bound m hm t _ huWeak (9*bias (1/256)/10)
    (div_nonneg (mul_nonneg (by norm_num) (bias_nonneg _)) (by norm_num))
  refine (add_le_add_left hw _).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have he := (budget_and_error M m l hM (stage_sizes M (by omega)).1 (stage_sizes M (by omega)).2).2
  rw [show -2*(m:ℝ)*(9*bias (1/256)/10)^2 = -2*m*(9/10)^2*shiftSq (1/256) by
    rw [div_pow,mul_pow,bias_sq huWeak]; ring,
    show -2*(l:ℝ)*(bias (1/2)/2)^2 = -(l:ℝ)*shiftSq (1/2)/2 by
      rw [div_pow,bias_sq huStrong]; ring]
  exact he

end PC385
end
end

section
open QuantumIllumination
open scoped ENNReal

noncomputable section
namespace PC385

theorem verified_protocol (n : ℕ) (hn : 1000000 ≤ n+1) :
    ∃ (P : AdaptiveProtocol n) (absent : HypothesisRun P 0 (1/100) (1/256))
      (present : HypothesisRun P (1/4) (1/100) (1/256)),
      equalPriorError absent present ≤ ENNReal.ofReal (Real.exp (-((n+1:ℕ):ℝ)*(1/768))) := by
  let run (t : Bool) := hypothesisRun n (theta t) (1/100) (1/256)
    (fun k => energy_budget (n+1) hn t k.val)
  refine ⟨protocol n,run false,run true,?_⟩
  let B := ENNReal.ofReal (Real.exp (-((n+1:ℕ):ℝ)/768))
  have h (t : Bool) : outcomeProbability (eventEffect (n+1) (!t))
      (returnedBranch (n+1) n (theta t) (1/100)) ≤ B := by
    rw [outcome_as_expectation]
    exact decision_error (n+1) hn t
  change (_+_)/2 ≤ _
  have havg : (B+B)/2 = B := by
    rw [← mul_two,ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  calc
    _ ≤ (B+B)/2 := by
      gcongr
      · exact h false
      · exact h true
    _ = B := havg
    _ = _ := by simp [B,div_eq_mul_inv]

end PC385
end
end

open QuantumIllumination in
theorem adaptive_beats_parallel_bound :
    ∃ (r b u e : ℝ), 0 < r ∧ r < 1 ∧ 0 < b ∧ 0 < u ∧
      -u * Real.log (1-r/(b+1)) < e ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (p : AdaptiveProtocol n)
        (h₀ : HypothesisRun p 0 b u) (h₁ : HypothesisRun p r b u),
        equalPriorError h₀ h₁ ≤ ENNReal.ofReal (Real.exp (-((n+1 : ℕ) : ℝ)*e)) := by
  refine ⟨1/4,1/100,1/256,1/768,by norm_num,by norm_num,by norm_num,by norm_num,
    (by simpa only [add_comm (1/100 : ℝ) 1] using PC385.rate_margin),999999,?_⟩
  intro n hn
  exact PC385.verified_protocol n (by omega)
