import Outcome
import Trials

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

#print axioms two_blocks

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

#print axioms sample_tail
end PC385
