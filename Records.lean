import Readout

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

#print axioms next_record_weight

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

#print axioms expectation_succ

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

#print axioms mean_as_expectation
end PC385
