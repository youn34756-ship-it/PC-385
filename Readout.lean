import OneUse
import Bath

open QuantumIllumination
open scoped lp
noncomputable section
namespace PC385

def tag (r : ℕ) (bit : Bool) := 2*r + if bit then 0 else 1

private theorem column_entry (j : Label) (r k : ℕ) (bit : Bool) :
    readColumn j (tag r bit,k) =
      (if r ≠ 1 ∧ j=(r,k) then halfAmp else 0) +
      (if r=0 ∧ j=(1,k) then (signOf bit : ℂ)*halfAmp else 0) := by
  rcases j with ⟨s,m⟩
  by_cases hmk : m=k
  · subst m
    cases bit <;> simp only [readColumn, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply, tag,
      firstTag, secondSign, signOf, Bool.false_eq_true, ite_false, ite_true,
      Nat.add_zero, Prod.mk.injEq, and_true, Complex.ofReal_one, Complex.ofReal_neg]
    all_goals split_ifs <;> first | omega | simp_all
  · simp [readColumn, lp.single_apply, Prod.mk.injEq, hmk, Ne.symm hmk]

theorem read_coordinate (f : SignalMemory) (r k : ℕ) (bit : Bool) :
    readReturn f (tag r bit,k) =
      (if r ≠ 1 then f (r,k)*halfAmp else 0) +
      (if r=0 then f (1,k)*((signOf bit:ℂ)*halfAmp) else 0) := by
  let ev : SignalMemory →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : Label => ℂ) 2 (tag r bit,k)
  have h := (read_orthonormal.orthogonalFamily.hasSum_linearIsometry f).mapL ev
  change HasSum (fun j => f j * readColumn j (tag r bit,k)) (readReturn f (tag r bit,k)) at h
  have ha := hasSum_ite_eq (r,k) (if r≠1 then f (r,k)*halfAmp else 0)
  have hb := hasSum_ite_eq (1,k) (if r=0 then f (1,k)*((signOf bit:ℂ)*halfAmp) else 0)
  apply h.unique
  convert ha.add hb using 1
  ext j
  rw [column_entry]
  simp only [mul_add]
  split_ifs <;> simp_all

def localProbe (u : ℝ) (m : ℕ) : ℝ :=
  if m=0 then Real.sqrt (1-u) else if m=1 then Real.sqrt u else 0

theorem prepared_local (u : Label → ℝ) (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) 1)
    (v : SignalMemory) (j : Label) (m : ℕ) :
    prepareProbe u hu v (slot m j) = v j * (localProbe (u j) m : ℂ) := by
  rw [prepare_coordinate]
  congr 1
  simp [probe, slot, localProbe, lp.single_apply]
  split_ifs <;> simp_all

private theorem return_local (target : Bool) (f : SignalMemory) (hf : FiniteKet f)
    (u : ℝ) (c : ℂ) (k : ℕ) (hloc : ∀ m, f (m,k) = c*(localProbe u m : ℂ))
    (b r l : ℕ) :
    returnKet (theta target) (1/100) (l,b) f hf (r,k) =
      c * ((Real.sqrt (bathMass target b)*signalOut target u b r l : ℝ):ℂ) := by
  change returnAmplitude (theta target) (1/100) (l,b) f r k = _
  unfold returnAmplitude signalOut
  dsimp only
  rw [hloc]
  by_cases h0 : r+l=b
  · have h1 : r+l≠1+b := by omega
    simp [h0, localProbe, show beamSplitter (theta target) 1 b r l = 0 by simp [beamSplitter,h1],
      bathMass]
    ring
  · by_cases h1 : r+l=1+b
    · have h2 : r+l-b=1 := by omega
      simp [h2,localProbe,show beamSplitter (theta target) 0 b r l = 0 by simp [beamSplitter,h0],
        bathMass]
      ring
    · rw [show beamSplitter (theta target) 0 b r l = 0 by simp [beamSplitter,h0],
        show beamSplitter (theta target) 1 b r l = 0 by simp [beamSplitter,h1]]
      by_cases hr : r+l<b
      · have hd : r+l-b=0 := by omega
        simp [hd,beamSplitter,h0]
      · have hd : r+l-b≠0 := by omega
        have ho : r+l-b≠1 := by omega
        simp [localProbe,hd,ho]

private def signedSignal (target bit : Bool) (u : ℝ) (b r l : ℕ) : ℝ :=
  if r=0 then signalOut target u b 0 l + signOf bit * signalOut target u b 1 l
  else if r=1 then 0 else signalOut target u b r l

theorem branch_weight (target bit : Bool) (f : SignalMemory) (hf : FiniteKet f)
    (u : ℝ) (c : ℂ) (k : ℕ) (hloc : ∀ m, f (m,k) = c*(localProbe u m : ℂ))
    (b r l : ℕ) :
    ‖readReturn (returnKet (theta target) (1/100) (l,b) f hf) (tag r bit,k)‖^2 =
      ‖c‖^2 * bathMass target b * observedMass target bit u b r l := by
  have ha : readReturn (returnKet (theta target) (1/100) (l,b) f hf) (tag r bit,k) =
      c * ((Real.sqrt (bathMass target b)*Real.sqrt (1/2)*signedSignal target bit u b r l : ℝ):ℂ) := by
    rw [read_coordinate]
    simp_rw [return_local target f hf u c k hloc]
    by_cases h0 : r=0
    · subst r
      simp [signedSignal,halfAmp]; ring
    · by_cases h1 : r=1
      · subst r; simp [signedSignal]
      · simp [signedSignal,h1,h0,halfAmp]; ring
  have hn : 0 ≤ bathMass target b := by
    cases target <;> unfold bathMass thermalWeight theta <;> norm_num <;> positivity
  rw [ha,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow, sq_abs]
  simp only [mul_pow,Real.sq_sqrt hn,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  unfold signedSignal observedMass
  split_ifs <;> ring

/-- Actual readout weights at one stored memory record after tracing its bath. -/
theorem readout_bath_sum (target bit : Bool) (f : SignalMemory) (hf : FiniteKet f)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (c : ℂ) (k : ℕ)
    (hloc : ∀ m, f (m,k) = c*(localProbe u m : ℂ)) :
    HasSum (fun b : ℕ => ∑ j ∈ (Finset.range (b+2)) ×ˢ (Finset.range (b+2)),
      ‖readReturn (returnKet (theta target) (1/100) (j.2,b) f hf) (tag j.1 bit,k)‖^2)
      (‖c‖^2 * bitProb target bit u) := by
  convert (thermal_bit_probability target bit u hu).mul_left (‖c‖^2) using 1
  ext b
  simp_rw [branch_weight target bit f hf u c k hloc]
  rw [← Finset.mul_sum, mul_assoc]
  rfl

#print axioms readout_bath_sum
end PC385
