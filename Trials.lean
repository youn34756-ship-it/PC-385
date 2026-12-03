import Rate

open MeasureTheory ProbabilityTheory

noncomputable section
namespace PC385

def trials (n : ℕ) (p : unitInterval) : Measure (Fin n → Bool) :=
  Measure.pi (fun _ => bernoulliMeasure true false p)

def score (b : Bool) : ℝ := if b then 1 else 0

def scoreMean {n : ℕ} (x : Fin n → Bool) : ℝ := (∑ i, score (x i))/n

theorem trial_tail (n : ℕ) (hn : 0 < n) (p : unitInterval) (t : ℝ) (ht : 0 ≤ t)
    (upper : Bool) :
    (trials n p).real {x | if upper then (p:ℝ)+t ≤ scoreMean x
                            else scoreMean x ≤ (p:ℝ)-t} ≤ Real.exp (-2*n*t^2) := by
  classical
  let μ := trials n p
  let ν := bernoulliMeasure true false p
  let g (b : Bool) : ℝ := if upper then score b else 1-score b
  let q : ℝ := if upper then p else 1-(p:ℝ)
  have hg : Measurable g := .of_discrete
  have hq (i : Fin n) : (∫ x, g (x i) ∂μ) = q := by
    have mp : MeasurePreserving (Function.eval i) μ ν := measurePreserving_eval _ _
    calc
      _ = ∫ b, g b ∂(Measure.map (Function.eval i) μ) :=
        (integral_map mp.measurable.aemeasurable hg.aestronglyMeasurable).symm
      _ = _ := by
        rw [mp.map_eq, show ν = bernoulliMeasure true false p from rfl,
          integral_bernoulliMeasure]
        cases upper <;> simp [g,q,score]
  let _ : IsProbabilityMeasure μ := by dsimp [μ,trials]; infer_instance
  have hind : iIndepFun (fun (i : Fin n) (x : Fin n → Bool) => g (x i) - ∫ w, g (w i) ∂μ) μ := by
    simp only [hq]
    change iIndepFun _ (Measure.pi (fun _ : Fin n => ν))
    exact iIndepFun_pi (μ := fun _ : Fin n => ν)
      (X := fun _ : Fin n => fun b => g b-q) (fun _ => (hg.sub_const q).aemeasurable)
  have hb := bounded_sample_tail μ (Nat.ne_of_gt hn) (fun i x => g (x i))
    (fun i => (hg.comp (measurable_pi_apply i)).aemeasurable)
    (fun i => ae_of_all _ (fun x => by cases upper <;> cases h : x i <;> norm_num [g,score,h]))
    hind t ht
  convert hb using 2
  congr 1
  ext x
  simp only [hq,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  cases upper <;> simp [q,g,scoreMean,Finset.sum_sub_distrib, div_le_iff₀ hn', le_div_iff₀ hn'] <;>
    constructor <;> intro h <;> linarith

#print axioms trial_tail
end PC385
