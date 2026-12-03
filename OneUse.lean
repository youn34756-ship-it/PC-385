import Sectors
import Detector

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

#print axioms thermal_bit_probability
end PC385
