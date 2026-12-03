import Challenge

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

#print axioms protocol

end PC385
