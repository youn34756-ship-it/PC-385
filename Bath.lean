import Memory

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

#print axioms hypothesisRun
end PC385
