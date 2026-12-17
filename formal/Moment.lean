/-
The exponential moment of a uniform variable on `{0, …, h-1}`.

For every natural number `h ≥ 1` and every real `λ ≥ 0`,

  `∑_{i<h} e^(λ i) ≤ h · exp(λ (h-1)/2 + λ² (h²-1)/24)`.

So the uniform distribution on `h` consecutive integers is sub-Gaussian with its own variance
`(h²-1)/12` as the variance proxy. This is the estimate behind the tail bound for the number
of reduced monomials of large weight, with the constant `6 δ² / (h²-1)` in the exponent.

The proof uses no calculus. Three inequalities for the hyperbolic functions are proved by
doubling the argument, starting from the Taylor bound of `Real.exp_bound` on `[-1, 1]`:

  `cosh x ≤ exp(x²/2)`,   `sinh x ≤ x cosh x` for `x ≥ 0`,
  `cosh v ≤ cosh u · exp((v² - u²)/2)` for `0 ≤ u ≤ v`.

The geometric sum `F(u) = ∑_{i<h} e^(2ui)` satisfies `F(2u)(1 + e^(2u)) = F(u)(1 + e^(2hu))`,
that is `F(2u) = F(u) e^((h-1)u) cosh(hu)/cosh(u)`. Iterating this identity `n` times and
letting `n` tend to infinity gives the bound.

This file imports only Mathlib.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace FullOrder

/-! ### Three hyperbolic inequalities, by doubling -/

section Hyperbolic

theorem sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.2 (by linarith)
  linarith

/-- The Taylor polynomial of degree three and the remainder constant of `Real.exp_bound`. -/
private theorem exp_bound_four {y : ℝ} (hy : |y| ≤ 1) :
    |Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6)| ≤ y ^ 4 * (5 / 96) := by
  have h := Real.exp_bound hy (n := 4) (by norm_num)
  have e : ∑ m ∈ Finset.range 4, y ^ m / (m.factorial : ℝ) = 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hy4 : |y| ^ 4 = y ^ 4 := by
    rw [← abs_pow]
    exact abs_of_nonneg (by positivity)
  rw [e, hy4] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]

private theorem exp_bound_three {y : ℝ} (hy : |y| ≤ 1) :
    |Real.exp y - (1 + y + y ^ 2 / 2)| ≤ |y| ^ 3 * (2 / 9) := by
  have h := Real.exp_bound hy (n := 3) (by norm_num)
  have e : ∑ m ∈ Finset.range 3, y ^ m / (m.factorial : ℝ) = 1 + y + y ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]

private theorem cosh_le_exp_half_sq_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have h1 := (abs_le.1 (exp_bound_four hx)).2
  have h2 := (abs_le.1 (exp_bound_four (y := -x) (by rwa [abs_neg]))).2
  have h3 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x ^ 2 / 2 by positivity)
  have h4 : 0 ≤ x ^ 4 := by positivity
  have e : (-x) ^ 4 = x ^ 4 := by ring
  rw [e] at h2
  rw [Real.cosh_eq]
  nlinarith

/-- `cosh x ≤ exp(x²/2)` for every real `x`. -/
theorem cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have key : ∀ n : ℕ, ∀ y : ℝ, |y| ≤ 2 ^ n → Real.cosh y ≤ Real.exp (y ^ 2 / 2) := by
    intro n
    induction n with
    | zero =>
      intro y hy
      exact cosh_le_exp_half_sq_of_abs_le_one (by simpa using hy)
    | succ n ih =>
      intro y hy
      have hy2 : |y / 2| ≤ 2 ^ n := by
        rw [abs_div, abs_two, div_le_iff₀ (by norm_num)]
        calc |y| ≤ 2 ^ (n + 1) := hy
          _ = 2 ^ n * 2 := pow_succ 2 n
      have h := ih (y / 2) hy2
      have hc := Real.cosh_pos (y / 2)
      have e1 : Real.cosh y = 2 * Real.cosh (y / 2) ^ 2 - 1 := by
        have h2 := Real.cosh_two_mul (y / 2)
        have h3 := Real.cosh_sq (y / 2)
        rw [show 2 * (y / 2) = y by ring] at h2
        linarith
      have e2 : Real.exp (y ^ 2 / 2) = Real.exp ((y / 2) ^ 2 / 2) ^ 4 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have h3 : Real.cosh (y / 2) ^ 2 ≤ Real.exp ((y / 2) ^ 2 / 2) ^ 2 :=
        pow_le_pow_left₀ hc.le h 2
      rw [e1, e2]
      nlinarith [sq_nonneg (Real.exp ((y / 2) ^ 2 / 2) ^ 2 - 1)]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |x| one_lt_two
  exact key n x hn.le

private theorem sinh_le_mul_cosh_of_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.sinh x ≤ x * Real.cosh x := by
  have hx : |x| ≤ 1 := by rwa [abs_of_nonneg h0]
  have b1 := abs_le.1 (exp_bound_three hx)
  have b2 := abs_le.1 (exp_bound_three (y := -x) (by rwa [abs_neg]))
  rw [abs_neg] at b2
  rw [abs_of_nonneg h0] at b1 b2
  have e : (-x) ^ 2 = x ^ 2 := by ring
  rw [e] at b2
  have h3 : 0 ≤ x ^ 3 := by positivity
  have h4 : x ^ 4 ≤ x ^ 3 := by
    have : x ^ 4 = x ^ 3 * x := by ring
    rw [this]
    exact mul_le_of_le_one_right h3 h1
  have hc : 2 * (1 + x ^ 2 / 2 - x ^ 3 * (2 / 9)) ≤ Real.exp x + Real.exp (-x) := by linarith
  have hm := mul_le_mul_of_nonneg_left hc h0
  rw [Real.sinh_eq, Real.cosh_eq]
  nlinarith

/-- `sinh x ≤ x cosh x` for `x ≥ 0`, that is `tanh x ≤ x`. -/
theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have key : ∀ n : ℕ, ∀ y : ℝ, 0 ≤ y → y ≤ 2 ^ n → Real.sinh y ≤ y * Real.cosh y := by
    intro n
    induction n with
    | zero =>
      intro y h0 h1
      exact sinh_le_mul_cosh_of_le_one h0 (by simpa using h1)
    | succ n ih =>
      intro y h0 h1
      have hy2 : y / 2 ≤ 2 ^ n := by
        rw [div_le_iff₀ (by norm_num)]
        calc y ≤ 2 ^ (n + 1) := h1
          _ = 2 ^ n * 2 := pow_succ 2 n
      have h := ih (y / 2) (by positivity) hy2
      have hc := Real.cosh_pos (y / 2)
      have e1 : Real.sinh y = 2 * Real.sinh (y / 2) * Real.cosh (y / 2) := by
        have h2 := Real.sinh_two_mul (y / 2)
        rwa [show 2 * (y / 2) = y by ring] at h2
      have e2 : Real.cosh y = Real.cosh (y / 2) ^ 2 + Real.sinh (y / 2) ^ 2 := by
        have h2 := Real.cosh_two_mul (y / 2)
        rwa [show 2 * (y / 2) = y by ring] at h2
      rw [e1, e2]
      nlinarith [mul_le_mul_of_nonneg_right h hc.le,
        mul_nonneg h0 (sq_nonneg (Real.sinh (y / 2)))]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x one_lt_two
  exact key n x hx hn.le

/-- For `0 ≤ u ≤ v`, `cosh v ≤ cosh u · exp((v² - u²)/2)`. In other words
`cosh(u) exp(-u²/2)` decreases on the positive half line. -/
theorem cosh_le_cosh_mul_exp {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.cosh v ≤ Real.cosh u * Real.exp ((v ^ 2 - u ^ 2) / 2) := by
  have hd0 : 0 ≤ v - u := sub_nonneg.2 huv
  have e : Real.cosh v =
      Real.cosh u * Real.cosh (v - u) + Real.sinh u * Real.sinh (v - u) := by
    rw [← Real.cosh_add]
    congr 1
    ring
  have h1 := sinh_le_mul_cosh hu
  have h2 := sinh_le_mul_cosh hd0
  have h3 := cosh_le_exp_half_sq (v - u)
  have h4 := Real.add_one_le_exp (u * (v - u))
  have hcu := Real.cosh_pos u
  have hcd := Real.cosh_pos (v - u)
  have hsd := sinh_nonneg_of_nonneg hd0
  have e2 : Real.exp ((v ^ 2 - u ^ 2) / 2) =
      Real.exp ((v - u) ^ 2 / 2) * Real.exp (u * (v - u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h5 : Real.sinh u * Real.sinh (v - u) ≤
      (u * Real.cosh u) * ((v - u) * Real.cosh (v - u)) :=
    mul_le_mul h1 h2 hsd (mul_nonneg hu hcu.le)
  have h6 : Real.cosh (v - u) * (1 + u * (v - u)) ≤
      Real.exp ((v - u) ^ 2 / 2) * Real.exp (u * (v - u)) :=
    mul_le_mul h3 (by linarith) (by nlinarith [mul_nonneg hu hd0]) (Real.exp_pos _).le
  rw [e, e2]
  calc Real.cosh u * Real.cosh (v - u) + Real.sinh u * Real.sinh (v - u)
      ≤ Real.cosh u * Real.cosh (v - u) +
          (u * Real.cosh u) * ((v - u) * Real.cosh (v - u)) := by linarith
    _ = Real.cosh u * (Real.cosh (v - u) * (1 + u * (v - u))) := by ring
    _ ≤ Real.cosh u * (Real.exp ((v - u) ^ 2 / 2) * Real.exp (u * (v - u))) :=
        mul_le_mul_of_nonneg_left h6 hcu.le

/-- For a natural number `h ≥ 1`, `cosh(hu) ≤ cosh(u) · exp((h² - 1) u² / 2)`. -/
theorem cosh_nat_mul_le (h : ℕ) (hh : 1 ≤ h) (u : ℝ) :
    Real.cosh (h * u) ≤ Real.cosh u * Real.exp (((h : ℝ) ^ 2 - 1) * u ^ 2 / 2) := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h1 := cosh_le_cosh_mul_exp (abs_nonneg u)
    (show |u| ≤ h * |u| by nlinarith [mul_nonneg (sub_nonneg.2 hh') (abs_nonneg u)])
  have e1 : (h : ℝ) * |u| = |h * u| := by
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ h by linarith)]
  have e2 : (((h : ℝ) * |u|) ^ 2 - |u| ^ 2) / 2 = ((h : ℝ) ^ 2 - 1) * u ^ 2 / 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [e2, e1, Real.cosh_abs, Real.cosh_abs] at h1
  exact h1

end Hyperbolic

/-! ### The geometric sum -/

section Moment

/-- Both sides equal `∑_{i<2h} x^i`. -/
theorem geom_sum_double (x : ℝ) (h : ℕ) :
    (∑ i ∈ Finset.range h, (x ^ 2) ^ i) * (1 + x) =
      (∑ i ∈ Finset.range h, x ^ i) * (1 + x ^ h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, ih]
    have hg := geom_sum_mul x h
    linear_combination (-x ^ h) * hg

theorem one_add_exp_two_mul (w : ℝ) :
    1 + Real.exp (2 * w) = 2 * Real.exp w * Real.cosh w := by
  have h1 : Real.exp w * Real.exp (-w) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp (2 * w) = Real.exp w * Real.exp w := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.cosh_eq, h2]
  linear_combination -h1

/-- The bound after `n` doublings, with an error factor that tends to one. -/
private theorem sum_exp_pow_le_aux (h : ℕ) (hh : 1 ≤ h) (n : ℕ) : ∀ u : ℝ, 0 ≤ u →
    ∑ i ∈ Finset.range h, Real.exp (2 * u) ^ i ≤
      h * Real.exp (((h : ℝ) - 1) * u + ((h : ℝ) - 1) * u * (1 / 2) ^ n +
        ((h : ℝ) ^ 2 - 1) * u ^ 2 / 6) := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  induction n with
  | zero =>
    intro u hu
    have hx : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by positivity)
    calc ∑ i ∈ Finset.range h, Real.exp (2 * u) ^ i
        ≤ ∑ _i ∈ Finset.range h, Real.exp (2 * u) ^ (h - 1) :=
          Finset.sum_le_sum fun i hi =>
            pow_le_pow_right₀ hx (by have := Finset.mem_range.1 hi; omega)
      _ = h * Real.exp (2 * u) ^ (h - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := by
          rw [← Real.exp_nat_mul, Nat.cast_sub hh, Nat.cast_one]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg h)
          have h0 : 0 ≤ ((h : ℝ) ^ 2 - 1) * u ^ 2 / 6 := by
            have : 0 ≤ (h : ℝ) ^ 2 - 1 := by nlinarith
            positivity
          rw [pow_zero, mul_one]
          linarith
  | succ n ih =>
    intro u hu
    obtain ⟨v, rfl⟩ : ∃ v, u = 2 * v := ⟨u / 2, by ring⟩
    have hv : 0 ≤ v := by linarith
    have h1 := ih v hv
    have hc := cosh_nat_mul_le h hh v
    have hd := geom_sum_double (Real.exp (2 * v)) h
    have ex : Real.exp (2 * v) ^ 2 = Real.exp (2 * (2 * v)) := by
      rw [← Real.exp_nat_mul]
      congr 1
    have eh : Real.exp (2 * v) ^ h = Real.exp (2 * (h * v)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [ex, eh, one_add_exp_two_mul, one_add_exp_two_mul] at hd
    have hpos : 0 < 2 * Real.exp v * Real.cosh v :=
      mul_pos (mul_pos two_pos (Real.exp_pos v)) (Real.cosh_pos v)
    refine le_of_mul_le_mul_right ?_ hpos
    rw [hd]
    have hexp : Real.exp (((h : ℝ) - 1) * (2 * v) + ((h : ℝ) - 1) * (2 * v) * (1 / 2) ^ (n + 1) +
          ((h : ℝ) ^ 2 - 1) * (2 * v) ^ 2 / 6) * Real.exp v =
        Real.exp (((h : ℝ) - 1) * v + ((h : ℝ) - 1) * v * (1 / 2) ^ n +
          ((h : ℝ) ^ 2 - 1) * v ^ 2 / 6) * Real.exp (h * v) *
          Real.exp (((h : ℝ) ^ 2 - 1) * v ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [pow_succ]
      ring
    have hsplit : (h : ℝ) * Real.exp (((h : ℝ) - 1) * (2 * v) +
          ((h : ℝ) - 1) * (2 * v) * (1 / 2) ^ (n + 1) + ((h : ℝ) ^ 2 - 1) * (2 * v) ^ 2 / 6) *
          (2 * Real.exp v * Real.cosh v) =
        ((h : ℝ) * Real.exp (((h : ℝ) - 1) * v + ((h : ℝ) - 1) * v * (1 / 2) ^ n +
          ((h : ℝ) ^ 2 - 1) * v ^ 2 / 6)) * (2 * Real.exp (h * v)) *
          (Real.cosh v * Real.exp (((h : ℝ) ^ 2 - 1) * v ^ 2 / 2)) := by
      linear_combination ((h : ℝ) * 2 * Real.cosh v) * hexp
    rw [hsplit]
    have h2pos : 0 ≤ 2 * Real.exp (h * v) := (mul_pos two_pos (Real.exp_pos _)).le
    calc (∑ i ∈ Finset.range h, Real.exp (2 * v) ^ i) *
          (2 * Real.exp (h * v) * Real.cosh (h * v))
        = (∑ i ∈ Finset.range h, Real.exp (2 * v) ^ i) * (2 * Real.exp (h * v)) *
            Real.cosh (h * v) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right h1 h2pos) hc (Real.cosh_pos _).le
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg h) (Real.exp_pos _).le) h2pos)

/-- For `u ≥ 0` and `h ≥ 1`, `∑_{i<h} e^(2ui) ≤ h · exp((h-1) u + (h²-1) u²/6)`. -/
theorem sum_exp_two_mul_pow_le (h : ℕ) (hh : 1 ≤ h) {u : ℝ} (hu : 0 ≤ u) :
    ∑ i ∈ Finset.range h, Real.exp (2 * u) ^ i ≤
      h * Real.exp (((h : ℝ) - 1) * u + ((h : ℝ) ^ 2 - 1) * u ^ 2 / 6) := by
  have h0 : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Filter.Tendsto (fun n : ℕ => ((h : ℝ) - 1) * u + ((h : ℝ) - 1) * u * (1 / 2) ^ n +
      ((h : ℝ) ^ 2 - 1) * u ^ 2 / 6) Filter.atTop
      (nhds (((h : ℝ) - 1) * u + ((h : ℝ) - 1) * u * 0 + ((h : ℝ) ^ 2 - 1) * u ^ 2 / 6)) :=
    ((h0.const_mul _).const_add _).add_const _
  have h2 := ((Real.continuous_exp.tendsto _).comp h1).const_mul (h : ℝ)
  have h3 := ge_of_tendsto' h2 fun n => sum_exp_pow_le_aux h hh n u hu
  rw [mul_zero, add_zero] at h3
  exact h3

/-- **The exponential moment of a uniform variable on `{0, …, h-1}`.** For `λ ≥ 0`,
`∑_{i<h} e^(λ i) ≤ h · exp(λ (h-1)/2 + λ² (h²-1)/24)`. -/
theorem sum_exp_pow_le (h : ℕ) (hh : 1 ≤ h) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ i ∈ Finset.range h, Real.exp lam ^ i ≤
      h * Real.exp (lam * ((h : ℝ) - 1) / 2 + lam ^ 2 * ((h : ℝ) ^ 2 - 1) / 24) := by
  have h1 := sum_exp_two_mul_pow_le h hh (show 0 ≤ lam / 2 by positivity)
  have e1 : 2 * (lam / 2) = lam := by ring
  have e2 : ((h : ℝ) - 1) * (lam / 2) + ((h : ℝ) ^ 2 - 1) * (lam / 2) ^ 2 / 6 =
      lam * ((h : ℝ) - 1) / 2 + lam ^ 2 * ((h : ℝ) ^ 2 - 1) / 24 := by ring
  rw [e1, e2] at h1
  exact h1

end Moment

end FullOrder

#print axioms FullOrder.cosh_le_exp_half_sq
#print axioms FullOrder.sinh_le_mul_cosh
#print axioms FullOrder.cosh_le_cosh_mul_exp
#print axioms FullOrder.cosh_nat_mul_le
#print axioms FullOrder.geom_sum_double
#print axioms FullOrder.sum_exp_two_mul_pow_le
#print axioms FullOrder.sum_exp_pow_le
