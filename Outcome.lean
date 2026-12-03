import Records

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

#print axioms outcome_as_expectation
end PC385
