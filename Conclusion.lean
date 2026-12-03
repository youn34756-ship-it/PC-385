import Bounds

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

#print axioms verified_protocol
end PC385
