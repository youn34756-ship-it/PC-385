import Blocks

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

#print axioms energy_budget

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

#print axioms decision_error
end PC385
