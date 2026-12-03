import Model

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

#print axioms detector_coherence
#print axioms replacer_coherence

end PC385
