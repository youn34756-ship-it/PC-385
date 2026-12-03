import Model

open QuantumIllumination Finset
noncomputable section
namespace PC385

private def avg (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ antidiagonal n, (n.choose j.1 : ℝ) *
    ((3/4:ℝ)^j.1 * (1/4:ℝ)^j.2 * f j.1 j.2)

private theorem avg_succ (n : ℕ) (f : ℕ → ℕ → ℝ) :
    avg (n+1) f = avg n (fun r l => f r (l+1)/4 + 3*f (r+1) l/4) := by
  unfold avg
  rw [sum_antidiagonal_choose_succ_mul (fun r l => (3/4:ℝ)^r * (1/4:ℝ)^l * f r l) n, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨r,l⟩ h
  obtain rfl : r+l=n := by simpa using h
  have eq : (r+l).choose l = (r+l).choose r := by
    simpa using Nat.choose_symm (Nat.le_add_right r l)
  simp only [eq,pow_succ]
  ring

private theorem avg_one (n : ℕ) : avg n (fun _ _ => 1) = 1 := by
  induction n with
  | zero => simp [avg]
  | succ n h => rw [avg_succ]; convert h using 2; norm_num

private theorem avg_variance (n : ℕ) :
    avg n (fun r l => ((r:ℝ)-3*l)^2) = 3*n := by
  induction n with
  | zero => simp [avg]
  | succ n h =>
    rw [avg_succ]
    have split : avg n (fun r l => ((r:ℝ)-3*(l+1:ℕ))^2/4 + 3*((r+1:ℕ)-3*(l:ℝ))^2/4) =
        avg n (fun r l => ((r:ℝ)-3*l)^2) + 3 * avg n (fun _ _ => 1) := by
      unfold avg
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    rw [split,h,avg_one]
    push_cast
    ring

private theorem choose_fac (r l : ℕ) :
    ((r+l).choose r : ℝ) * (r.factorial : ℝ) * (l.factorial : ℝ) = (r+l).factorial := by
  exact_mod_cast (by simpa [Nat.add_comm l r, Nat.mul_right_comm] using
    Nat.add_choose_mul_factorial_mul_factorial l r :
    (r+l).choose r * r.factorial * l.factorial = (r+l).factorial)

private theorem pow_sqrt_sq (x : ℝ) (h : 0 ≤ x) (n : ℕ) :
    (Real.sqrt x ^ n)^2 = x^n := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt h]

private theorem vacuum_sq (r l : ℕ) :
    beamSplitter (1/4) 0 (r+l) r l ^ 2 =
    ((r+l).choose r : ℝ) * (3/4:ℝ)^r * (1/4:ℝ)^l := by
  have hmem : r ∈ range (r+l+1) := by simp
  have A : 0 ≤ (r.factorial:ℝ)*l.factorial/(r+l).factorial := by positivity
  have F : ((r+l).factorial:ℝ) ≠ 0 := by positivity
  have ha : beamSplitter (1/4) 0 (r+l) r l =
      Real.sqrt ((r.factorial:ℝ)*l.factorial/(r+l).factorial) *
      (((r+l).choose r:ℝ) * Real.sqrt (1/4)^l * Real.sqrt (1-1/4)^r) := by
    simp [beamSplitter, Finset.sum_ite_eq']
  rw [ha]
  simp only [mul_pow, Real.sq_sqrt A, pow_sqrt_sq _ (by norm_num : (0:ℝ) ≤ 1/4),
    pow_sqrt_sq _ (by norm_num : (0:ℝ) ≤ 1-1/4)]
  rw [show (1-1/4:ℝ)=3/4 by norm_num]
  field_simp
  linear_combination ((r+l).choose r : ℝ) * (choose_fac r l)

private theorem one_interior_amp (r l : ℕ) :
    beamSplitter (1/4) 1 (r+l+1) (r+1) (l+1) =
      Real.sqrt (((r+1).factorial:ℝ)*(l+1).factorial/(r+l+1).factorial) *
      ((1/2:ℝ)^l * Real.sqrt (3/4)^r *
      (((r+l+1).choose r:ℝ)/4 - 3*((r+l+1).choose (r+1):ℝ)/4)) := by
  unfold beamSplitter
  dsimp only
  rw [ite_eq_left (by omega), Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0]
  have hq : Real.sqrt (1/4:ℝ) = 1/2 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  have hd := Real.sq_sqrt (by norm_num : 0 ≤ (3/4:ℝ))
  have hrl : r+l+1-(r+1) = l := by omega
  have hrl' : r+l+1-r = l+1 := by omega
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, Finset.sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.add_comm 1,
    Nat.add_right_cancel_iff, Nat.sub_self, pow_zero, Finset.sum_ite_eq',
    Finset.mem_range, show r+1 < r+l+1+1 by omega, show r < r+l+1+1 by omega,
    ite_true, hrl, hrl', hq, show (1-1/4:ℝ)=3/4 by norm_num, pow_succ]
  congr 1
  linear_combination -(((r+l+1).choose (r+1):ℝ)*(1/2:ℝ)^l*Real.sqrt (3/4)^r) * hd

private theorem scaled_square {F C D T x y n : ℝ}
    (hC : F*C=x) (hD : F*D=y) (hT : F*T=n) :
    16*n*F*(C/4-3*D/4)^2 = T*(x-3*y)^2 := by
  rw [← hC, ← hD, ← hT]
  ring

private theorem one_interior_sq (r l : ℕ) :
    3*((r:ℝ)+l+2) * beamSplitter (1/4) 1 (r+l+1) (r+1) (l+1)^2 =
    (((r+l+2).choose (r+1):ℝ) * (3/4:ℝ)^(r+1) * (1/4:ℝ)^(l+1)) *
      (((r:ℝ)+1)-3*((l:ℝ)+1))^2 := by
  let F : ℝ := ((r+1).factorial:ℝ)*(l+1).factorial/(r+l+1).factorial
  have hF : 0 < F := by dsimp [F]; positivity
  have hn : ((r+l+1).factorial:ℝ) ≠ 0 := by positivity
  have hC : F*((r+l+1).choose r:ℝ) = r+1 := by
    have h := choose_fac r (l+1)
    rw [show r+(l+1)=r+l+1 by omega] at h
    dsimp [F]
    rw [Nat.factorial_succ r, Nat.cast_mul, Nat.cast_add_one]
    field_simp
    linear_combination h
  have hD : F*((r+l+1).choose (r+1):ℝ) = l+1 := by
    have h := choose_fac (r+1) l
    rw [show r+1+l=r+l+1 by omega] at h
    dsimp [F]
    rw [Nat.factorial_succ l, Nat.cast_mul, Nat.cast_add_one]
    field_simp
    linear_combination h
  have hT : F*((r+l+2).choose (r+1):ℝ) = (r:ℝ)+l+2 := by
    have h := choose_fac (r+1) (l+1)
    rw [show r+1+(l+1)=r+l+2 by omega, Nat.factorial_succ (r+l+1)] at h
    push_cast at h
    dsimp [F]
    field_simp
    linear_combination h
  have hscaled := scaled_square hC hD hT
  rw [one_interior_amp]
  change 3*((r:ℝ)+l+2)*(Real.sqrt F * _)^2 = _
  simp only [mul_pow, Real.sq_sqrt hF.le, pow_sqrt_sq _ (by norm_num : 0 ≤ (3/4:ℝ)),
    pow_succ (3/4:ℝ),pow_succ (1/4:ℝ)]
  rw [← pow_mul, Nat.mul_comm l 2, pow_mul, show (1/2:ℝ)^2 = 1/4 by norm_num]
  linear_combination (3/16:ℝ) * ((1/4:ℝ)^l*(3/4:ℝ)^r) * hscaled

private theorem one_left_sq (b : ℕ) : beamSplitter (1/4) 1 b 0 (b+1)^2 =
    ((b:ℝ)+1) * (3/4:ℝ) * (1/4:ℝ)^b := by
  have fac : (b.factorial:ℝ) ≠ 0 := by positivity
  have ha : beamSplitter (1/4) 1 b 0 (b+1) =
      Real.sqrt ((b:ℝ)+1) * (Real.sqrt (1/4)^b * -Real.sqrt (3/4)) := by
    unfold beamSplitter
    dsimp only
    rw [ite_eq_left (by omega),sum_range_succ _ 1,sum_range_succ _ 0]
    simp [Nat.factorial_succ, fac, Finset.sum_ite_eq', Nat.add_comm 1]
    norm_num
  rw [ha]
  simp only [mul_pow, even_two.neg_pow, Real.sq_sqrt (by positivity : 0 ≤ (b:ℝ)+1),
    Real.sq_sqrt (by norm_num : 0 ≤ (3/4:ℝ)), pow_sqrt_sq _ (by norm_num : 0 ≤ (1/4:ℝ))]
  ring

private theorem one_right_sq (b : ℕ) : beamSplitter (1/4) 1 b (b+1) 0^2 =
    ((b:ℝ)+1) * (1/4:ℝ) * (3/4:ℝ)^b := by
  have fac : (b.factorial:ℝ) ≠ 0 := by positivity
  have ha : beamSplitter (1/4) 1 b (b+1) 0 =
      Real.sqrt ((b:ℝ)+1) * (Real.sqrt (1/4) * Real.sqrt (3/4)^b) := by
    unfold beamSplitter
    dsimp only
    rw [ite_eq_left (by omega),sum_range_succ _ 1,sum_range_succ _ 0]
    simp [Nat.factorial_succ, fac, Finset.sum_ite_eq', Nat.add_comm 1]
    norm_num
  rw [ha]
  simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (b:ℝ)+1),
    Real.sq_sqrt (by norm_num : 0 ≤ (1/4:ℝ)), pow_sqrt_sq _ (by norm_num : 0 ≤ (3/4:ℝ))]
  ring

theorem present_sector_unit (m b : ℕ) (hm : m ≤ 1) :
    (∑ j ∈ antidiagonal (m+b), beamSplitter (1/4) m b j.1 j.2 ^ 2) = 1 := by
  interval_cases m
  · simp only [zero_add]
    conv_rhs => rw [← avg_one b]
    apply sum_congr rfl
    rintro ⟨r,l⟩ h
    obtain rfl : r+l=b := by simpa using h
    simpa [mul_assoc] using vacuum_sq r l
  · rw [Nat.add_comm 1 b]
    suffices hs : (3*((b:ℝ)+1)) * (∑ j ∈ antidiagonal (b+1),
        beamSplitter (1/4) 1 b j.1 j.2 ^ 2) = 3*((b:ℝ)+1) by
      exact (mul_eq_left₀ (by positivity : 3*((b:ℝ)+1) ≠ 0)).mp hs
    rw [mul_sum]
    conv_rhs => rw [show 3*((b:ℝ)+1) = 3*((b+1:ℕ):ℝ) by push_cast; ring,
      ← avg_variance (b+1)]
    apply sum_congr rfl
    rintro ⟨r,l⟩ h
    have he : r+l=b+1 := by simpa using h
    cases r with
    | zero =>
      have hl : l=b+1 := by omega
      subst l
      dsimp only
      rw [one_left_sq]
      simp [pow_succ]
      ring
    | succ r =>
      cases l with
      | zero =>
        have hr : b=r := by omega
        subst b
        dsimp only
        rw [one_right_sq]
        simp [pow_succ]
        ring
      | succ l =>
        have hb : b=r+l+1 := by omega
        subst b
        push_cast
        convert one_interior_sq r l using 1 <;> ring

theorem absent_amp (m b r l : ℕ) :
    beamSplitter 0 m b r l = if (r,l)=(b,m) then (-1:ℝ)^m else 0 := by
  unfold beamSplitter
  dsimp only
  by_cases hc : r+l=m+b
  · rw [ite_eq_left hc, Finset.sum_eq_single_of_mem 0 (by simp)]
    · rw [Finset.sum_eq_single_of_mem b (by simp)]
      · by_cases eq : r=b
        · subst r
          have hl : l=m := by omega
          subst l
          have hn : ((m.factorial:ℝ)*b.factorial) ≠ 0 := by positivity
          simp [mul_comm (b.factorial:ℝ) (m.factorial:ℝ),hn]
        · simp [eq, Ne.symm eq]
      · intro q hq hne
        have he : b-q ≠ 0 := by simp at hq; omega
        simp [he]
    · intro j _ hne
      apply Finset.sum_eq_zero
      intro q _
      have he : j+(b-q) ≠ 0 := by omega
      simp only [Real.sqrt_zero, zero_pow he, mul_zero, zero_mul, ite_self]
  · have he : (r,l) ≠ (b,m) := by
      rintro h; cases h; exact hc (by omega)
    simp [hc,he]

theorem absent_sector_unit (m b : ℕ) :
    (∑ j ∈ antidiagonal (m+b), beamSplitter 0 m b j.1 j.2 ^ 2) = 1 := by
  rw [Finset.sum_eq_single_of_mem (b,m) (by simp [Nat.add_comm])]
  · rw [absent_amp, ite_eq_left rfl, ← pow_mul, Nat.mul_comm m 2, pow_mul]; norm_num
  · intro j _ h
    simp [absent_amp,h]

theorem thermal_sum (B : ℝ) (hB : 0 ≤ B) :
    HasSum (thermalWeight B) 1 := by
  have hpos : 0 < 1+B := by linarith
  have h : ‖B/(1+B)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hB hpos.le), div_lt_iff₀ hpos]
    linarith
  have he := (hasSum_geometric_of_norm_lt_one h).mul_right ((1+B)⁻¹)
  convert he using 1
  · ext b; simp [thermalWeight,div_eq_mul_inv]
  · field_simp
    ring

#print axioms present_sector_unit
#print axioms absent_sector_unit
end PC385
