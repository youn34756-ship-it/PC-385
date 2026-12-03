import Mathlib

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

#print axioms bounded_sample_tail
#print axioms budget_and_error
#print axioms rate_margin

end PC385
