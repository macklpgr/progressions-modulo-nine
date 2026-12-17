/-
The first bound of Theorem 2.

Let `p` be prime, `q = p^(k+2)` and `h = p^(k+1)`. If `A ⊆ Z_q^n` contains no four points
`x + i₀ d`, `x + i₁ d`, `x + i₂ d`, `x + i₃ d` with `d` of additive order `q`, for indices with
`i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo `p`, then

  `|A| ≤ exp(-κ_p / (h² - 1))^n · q^n`,   `κ_2 = 1/100`,   `κ_p = (√p - 1)²/10` for odd `p`.

By `Levels.lean` it suffices to find, for each prime, numbers `δ` and `0 < t < 1` with
`6δ² ≥ κ_p` that are admissible for every `k`. Since `φ(t) = (1 - t^p)/(1 - t)` and
`ψ(t) ≤ 1/(1 - t^(p-1))`, this holds when

  `(1 - t^p)² t^(-4δ) ≤ p ((1 - t)(1 - t^(p-1)))²`   and   `t + 3δ/(p²-1) ≤ 1`.

For `p = 2` and the thirteen odd primes up to `43` the parameters are rational and the
conditions are checked in exact arithmetic.

| `p` | `δ` | `t` | `r` with `t^(-4δ) ≤ r` |
|---|---|---|---|
| `2` | `409/10000` | `41/1000` | `22/13` |
| `3` | `19/200` | `7/50` | `15/7` |
| `5` | `4/25` | `6/25` | `5/2` |
| `7` | `11/50` | `3/10` | `3` |
| `11` | `3/10` | `37/100` | `4` |
| `13` | `17/50` | `2/5` | `4` |
| `17` | `41/100` | `9/20` | `4` |
| `19` | `11/25` | `47/100` | `4` |
| `23` | `1/2` | `1/2` | `5` |
| `29` | `57/100` | `53/100` | `5` |
| `31` | `59/100` | `27/50` | `5` |
| `37` | `33/50` | `57/100` | `5` |
| `41` | `7/10` | `29/50` | `5` |
| `43` | `18/25` | `59/100` | `5` |

For `p ≥ 47` the parameters are `x = (1291/2500)(√p - 1)`, `δ = x/4` and `t = x/(x + 2)`. Then
`t^(-x) = (1 + 2/x)^x ≤ e²`, `1 - t = 2/(x + 2)` and `t^(p-1) ≤ 1/480`, and the condition
reduces to `e (x + 2) · 480 ≤ 958 √p`, which is linear in `√p`.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Table

namespace FullOrder

/-! ### The criterion that is uniform in `k` -/

section Criterion

/-- Parameters that make `δ` admissible for `q = p^m` for every `m ≥ 2`. -/
def FirstBoundParams (p : ℕ) (δ t : ℝ) : Prop :=
  0 ≤ δ ∧ 0 < t ∧ t < 1 ∧
    (1 - t ^ p) ^ 2 * t ^ (-(4 * δ)) ≤ (p : ℝ) * ((1 - t) * (1 - t ^ (p - 1))) ^ 2 ∧
    t + 3 * δ / ((p : ℝ) ^ 2 - 1) ≤ 1

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

/-- **The bound from parameters that are uniform in `k`.** If `FirstBoundParams p δ t` holds,
then for `q = p^(k+2)` and `h = p^(k+1)` a set `A ⊆ Z_q^n` without the four-point pattern has
`|A| ≤ exp(-6δ²/(h²-1))^n · q^n`. -/
theorem card_le_of_params {δ t : ℝ} (hpar : FirstBoundParams p δ t)
    (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1 + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1 + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1 + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1))) ^ Fintype.card C *
      ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C := by
  obtain ⟨hδ, ht0, ht1, hcond, hζ⟩ := hpar
  have hp := (Fact.out : p.Prime)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpk : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hph : (p : ℝ) ≤ (p : ℝ) ^ (k + 1) := le_self_pow₀ hp1.le (Nat.succ_ne_zero k)
  have hs0 : 0 ≤ t ^ (p - 1) := pow_nonneg ht0.le _
  have hs1 : t ^ (p - 1) ≤ t := (pow_le_pow_of_le_one ht0.le ht1.le hpk).trans_eq (pow_one t)
  have hG : 0 < (1 - t) * (1 - t ^ (p - 1)) := mul_pos (by linarith) (by linarith)
  have g1 : (∑ i ∈ Finset.range p, t ^ i) * (1 - t) = 1 - t ^ p := geom_sum_mul_neg t p
  have g2 := geom_bound (t ^ (p - 1)) hs0 (p ^ k)
  have hψ : 0 ≤ ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i :=
    Finset.sum_nonneg fun i _ => pow_nonneg hs0 i
  have hT : 0 ≤ t ^ (-(4 * δ)) := Real.rpow_nonneg ht0.le _
  have htp : 0 ≤ 1 - t ^ p := by
    have : t ^ p ≤ 1 := pow_le_one₀ ht0.le ht1.le
    linarith
  -- the parameters are admissible
  have hadm : ((∑ i ∈ Finset.range p, t ^ i) *
      ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 * t ^ (-(4 * δ)) ≤ (p : ℝ) := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hG 2)
    have h3 : (1 - t ^ p) * ((1 - t ^ (p - 1)) *
        ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ≤ (1 - t ^ p) * 1 :=
      mul_le_mul_of_nonneg_left g2 htp
    have h4 := pow_le_pow_left₀ (mul_nonneg htp (mul_nonneg (by linarith) hψ)) h3 2
    calc ((∑ i ∈ Finset.range p, t ^ i) *
          ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 * t ^ (-(4 * δ)) *
          ((1 - t) * (1 - t ^ (p - 1))) ^ 2
        = (((∑ i ∈ Finset.range p, t ^ i) * (1 - t)) * ((1 - t ^ (p - 1)) *
            ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i)) ^ 2 * t ^ (-(4 * δ)) := by ring
      _ = ((1 - t ^ p) * ((1 - t ^ (p - 1)) *
            ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i)) ^ 2 * t ^ (-(4 * δ)) := by rw [g1]
      _ ≤ ((1 - t ^ p) * 1) ^ 2 * t ^ (-(4 * δ)) := mul_le_mul_of_nonneg_right h4 hT
      _ = (1 - t ^ p) ^ 2 * t ^ (-(4 * δ)) := by rw [mul_one]
      _ ≤ _ := hcond
  -- `t` is not close to one
  have hζ' : t ≤ Real.exp (-(3 * δ / (((p : ℝ) ^ (k + 1)) ^ 2 - 1))) := by
    have h1 : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
    have h2 : (p : ℝ) ^ 2 - 1 ≤ ((p : ℝ) ^ (k + 1)) ^ 2 - 1 := by nlinarith
    have h3 : 3 * δ / (((p : ℝ) ^ (k + 1)) ^ 2 - 1) ≤ 3 * δ / ((p : ℝ) ^ 2 - 1) :=
      div_le_div_of_nonneg_left (by positivity) h1 h2
    have h4 := Real.add_one_le_exp (-(3 * δ / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)))
    linarith
  exact card_le_of_admissible i₀ i₁ i₂ i₃ h01 h02 h13 A hA δ t hδ ht0 ht1.le hadm hζ'

end Criterion

/-! ### Rational parameters -/

section Rational

/-- Parameters from a rational certificate, with `δ = a/(4b)` and `t^(-a/b) ≤ r`. -/
theorem params_of_certificate (p a b : ℕ) (hb : 0 < b) (t r : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hr : 0 < r) (hpow : (1 / t) ^ a ≤ r ^ b)
    (hnum : (1 - t ^ p) ^ 2 * r ≤ (p : ℝ) * ((1 - t) * (1 - t ^ (p - 1))) ^ 2)
    (hζ : t + 3 * ((a : ℝ) / (4 * b)) / ((p : ℝ) ^ 2 - 1) ≤ 1) :
    FirstBoundParams p ((a : ℝ) / (4 * b)) t := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have he : -(4 * ((a : ℝ) / (4 * b))) = -((a : ℝ) / b) := by
    field_simp
  have h1 := rpow_neg_le_of_pow_le ht0 hr a b hb hpow
  refine ⟨by positivity, ht0, ht1, ?_, hζ⟩
  rw [he]
  exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans hnum

/-- If `p ≤ c²` and `(c - 1)² ≤ 60δ²`, then `(√p - 1)²/10 ≤ 6δ²`. -/
theorem sqrt_sub_one_sq_le {p : ℕ} {c δ : ℝ} (hp : 1 ≤ p) (hc : (p : ℝ) ≤ c ^ 2)
    (hc0 : 0 ≤ c) (h : (c - 1) ^ 2 ≤ 60 * δ ^ 2) :
    (Real.sqrt (p : ℝ) - 1) ^ 2 / 10 ≤ 6 * δ ^ 2 := by
  have h1 : 1 ≤ Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hp)
  have h2 : Real.sqrt (p : ℝ) ≤ c := by
    rw [← Real.sqrt_sq hc0]
    exact Real.sqrt_le_sqrt hc
  have h3 : (Real.sqrt (p : ℝ) - 1) ^ 2 ≤ (c - 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

set_option exponentiation.threshold 2550 in
theorem params_two : FirstBoundParams 2 (409 / 10000) (41 / 1000) := by
  have h := params_of_certificate 2 409 2500 (by norm_num)
    (41 / 1000) (22 / 13) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : (((409 : ℕ) : ℝ) / (4 * ((2500 : ℕ) : ℝ))) = 409 / 10000 := by norm_num
  rwa [e] at h

theorem params_three : ∃ δ t : ℝ, FirstBoundParams 3 δ t ∧
    (Real.sqrt ((3 : ℕ) : ℝ) - 1) ^ 2 / 10 ≤ 6 * δ ^ 2 :=
  ⟨_, _, params_of_certificate 3 19 50 (by norm_num) (7 / 50) (15 / 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_sub_one_sq_le (c := 26 / 15) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

theorem params_five : ∃ δ t : ℝ, FirstBoundParams 5 δ t ∧
    (Real.sqrt ((5 : ℕ) : ℝ) - 1) ^ 2 / 10 ≤ 6 * δ ^ 2 :=
  ⟨_, _, params_of_certificate 5 16 25 (by norm_num) (6 / 25) (5 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_sub_one_sq_le (c := 47 / 21) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

theorem params_seven : ∃ δ t : ℝ, FirstBoundParams 7 δ t ∧
    (Real.sqrt ((7 : ℕ) : ℝ) - 1) ^ 2 / 10 ≤ 6 * δ ^ 2 :=
  ⟨_, _, params_of_certificate 7 22 25 (by norm_num) (3 / 10) (3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_sub_one_sq_le (c := 8 / 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

theorem params_eleven : ∃ δ t : ℝ, FirstBoundParams 11 δ t ∧
    (Real.sqrt ((11 : ℕ) : ℝ) - 1) ^ 2 / 10 ≤ 6 * δ ^ 2 :=
  ⟨_, _, params_of_certificate 11 6 5 (by norm_num) (37 / 100) (4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_sub_one_sq_le (c := 73 / 22) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

theorem params_thirteen : ∃ δ t : ℝ, FirstBoundParams 13 δ t ∧
    (Real.sqrt ((13 : ℕ) : ℝ) - 1) ^ 2 / 10 ≤ 6 * δ ^ 2 :=
  ⟨_, _, params_of_certificate 13 34 25 (by norm_num) (2 / 5) (4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_sub_one_sq_le (c := 29 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

theorem params_seventeen : ∃ δ t : ℝ, FirstBoundParams 17 δ t ∧
    (Real.sqrt ((17 : ℕ) : ℝ) - 1) ^ 2 / 10 ≤ 6 * δ ^ 2 :=
  ⟨_, _, params_of_certificate 17 41 25 (by norm_num) (9 / 20) (4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_sub_one_sq_le (c := 25 / 6) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

theorem params_nineteen : ∃ δ t : ℝ, FirstBoundParams 19 δ t ∧
    (Real.sqrt ((19 : ℕ) : ℝ) - 1) ^ 2 / 10 ≤ 6 * δ ^ 2 :=
  ⟨_, _, params_of_certificate 19 44 25 (by norm_num) (47 / 100) (4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_sub_one_sq_le (c := 22 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

theorem params_twenty_three : ∃ δ t : ℝ, FirstBoundParams 23 δ t ∧
    (Real.sqrt ((23 : ℕ) : ℝ) - 1) ^ 2 / 10 ≤ 6 * δ ^ 2 :=
  ⟨_, _, params_of_certificate 23 2 1 (by norm_num) (1 / 2) (5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_sub_one_sq_le (c := 24 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

theorem params_twenty_nine : ∃ δ t : ℝ, FirstBoundParams 29 δ t ∧
    (Real.sqrt ((29 : ℕ) : ℝ) - 1) ^ 2 / 10 ≤ 6 * δ ^ 2 :=
  ⟨_, _, params_of_certificate 29 57 25 (by norm_num) (53 / 100) (5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_sub_one_sq_le (c := 27 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

theorem params_thirty_one : ∃ δ t : ℝ, FirstBoundParams 31 δ t ∧
    (Real.sqrt ((31 : ℕ) : ℝ) - 1) ^ 2 / 10 ≤ 6 * δ ^ 2 :=
  ⟨_, _, params_of_certificate 31 59 25 (by norm_num) (27 / 50) (5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_sub_one_sq_le (c := 245 / 44) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

theorem params_thirty_seven : ∃ δ t : ℝ, FirstBoundParams 37 δ t ∧
    (Real.sqrt ((37 : ℕ) : ℝ) - 1) ^ 2 / 10 ≤ 6 * δ ^ 2 :=
  ⟨_, _, params_of_certificate 37 66 25 (by norm_num) (57 / 100) (5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_sub_one_sq_le (c := 55 / 9) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

theorem params_forty_one : ∃ δ t : ℝ, FirstBoundParams 41 δ t ∧
    (Real.sqrt ((41 : ℕ) : ℝ) - 1) ^ 2 / 10 ≤ 6 * δ ^ 2 :=
  ⟨_, _, params_of_certificate 41 14 5 (by norm_num) (29 / 50) (5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_sub_one_sq_le (c := 77 / 12) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

theorem params_forty_three : ∃ δ t : ℝ, FirstBoundParams 43 δ t ∧
    (Real.sqrt ((43 : ℕ) : ℝ) - 1) ^ 2 / 10 ≤ 6 * δ ^ 2 :=
  ⟨_, _, params_of_certificate 43 72 25 (by norm_num) (59 / 100) (5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_sub_one_sq_le (c := 46 / 7) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

end Rational

/-! ### Large primes -/

section Large

/-- Bernoulli's inequality to second order. -/
theorem one_add_mul_add_le_pow {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    1 + n * y + n * ((n : ℝ) - 1) / 2 * y ^ 2 ≤ (1 + y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        exact mul_nonneg h0 (by linarith)
    have h2 := mul_le_mul_of_nonneg_right ih (show (0 : ℝ) ≤ 1 + y by linarith)
    have h3 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * y ^ 3 := by positivity
    rw [pow_succ (1 + y) n]
    push_cast
    nlinarith [h2, h3]

theorem exp_one_le : Real.exp 1 ≤ 27183 / 10000 := by
  have h := Real.exp_bound' (x := 1) zero_le_one le_rfl (n := 9) (by norm_num)
  have e : (∑ m ∈ Finset.range 9, (1 : ℝ) ^ m / (m.factorial : ℝ)) +
      (1 : ℝ) ^ 9 * ((9 : ℕ) + 1) / ((Nat.factorial 9 : ℕ) * (9 : ℕ)) ≤ 27183 / 10000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact h.trans e

/-- The parameters for `p ≥ 47`. Here `s` stands for `√p` and `x = 4δ`. -/
theorem params_large {p : ℕ} (hp47 : 47 ≤ p) {s x : ℝ} (hs0 : 0 ≤ s) (hs : s ^ 2 = p)
    (hxdef : x = 1291 / 2500 * (s - 1)) :
    FirstBoundParams p (x / 4) (x / (x + 2)) := by
  have hp47' : (47 : ℝ) ≤ p := by exact_mod_cast hp47
  have hs2 : 6855 / 1000 ≤ s := by
    by_contra hlt
    push_neg at hlt
    nlinarith
  have hx3 : 3 ≤ x := by
    rw [hxdef]
    linarith
  have hx : 0 < x := by linarith
  have hx2 : 0 < x + 2 := by linarith
  have hxs : x ≤ s := by
    rw [hxdef]
    linarith
  have ht0 : 0 < x / (x + 2) := div_pos hx hx2
  have ht1 : x / (x + 2) < 1 := by
    rw [div_lt_one hx2]
    linarith
  have hinv : (x / (x + 2))⁻¹ = 1 + 2 / x := by
    rw [inv_div, add_div, div_self hx.ne']
  -- the power of t
  have h1 : (x / (x + 2)) ^ (-(4 * (x / 4))) ≤ (27183 / 10000) ^ 2 := by
    have e4 : 4 * (x / 4) = x := by ring
    have e2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [e4, Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le, hinv]
    have hle : 1 + 2 / x ≤ Real.exp (2 / x) := by
      have := Real.add_one_le_exp (2 / x)
      linarith
    have h0 : (0 : ℝ) ≤ 1 + 2 / x := by positivity
    calc (1 + 2 / x) ^ x ≤ Real.exp (2 / x) ^ x := Real.rpow_le_rpow h0 hle hx.le
      _ = Real.exp 1 ^ 2 := by rw [← Real.exp_mul, div_mul_cancel₀ _ hx.ne', e2]
      _ ≤ (27183 / 10000) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le exp_one_le 2
  -- the factor from the foreign suffix
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h2 : (x / (x + 2)) ^ (p - 1) ≤ 1 / 480 := by
    have hy : (0 : ℝ) ≤ 2 / x := by positivity
    have hb := one_add_mul_add_le_pow hy (p - 1)
    have hY : ((p - 1 : ℕ) : ℝ) * (2 / x) = 5000 * (s + 1) / 1291 := by
      rw [hcast, ← hs, mul_div_assoc', div_eq_div_iff hx.ne' (by norm_num), hxdef]
      ring
    have hy1 : 2 / x ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx3
    have hY30 : (304 : ℝ) / 10 ≤ 5000 * (s + 1) / 1291 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith
    have e : ((p - 1 : ℕ) : ℝ) * (((p - 1 : ℕ) : ℝ) - 1) / 2 * (2 / x) ^ 2 =
        (((p - 1 : ℕ) : ℝ) * (2 / x)) * (((p - 1 : ℕ) : ℝ) * (2 / x) - 2 / x) / 2 := by ring
    rw [e, hY] at hb
    have h480 : (480 : ℝ) ≤ (1 + 2 / x) ^ (p - 1) := by
      refine le_trans ?_ hb
      nlinarith [mul_nonneg (sub_nonneg.2 hY30) (sub_nonneg.2 hY30),
        mul_nonneg (le_trans (by norm_num) hY30 : (0 : ℝ) ≤ 5000 * (s + 1) / 1291)
          (sub_nonneg.2 hy1)]
    have e2 : x / (x + 2) = (1 + 2 / x)⁻¹ := by rw [← hinv, inv_inv]
    rw [e2, inv_pow, one_div]
    exact inv_anti₀ (by norm_num) h480
  have h3 : 1 - x / (x + 2) = 2 / (x + 2) := by
    rw [eq_div_iff hx2.ne', sub_mul, div_mul_cancel₀ _ hx2.ne']
    ring
  have htp : (1 - (x / (x + 2)) ^ p) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ (x / (x + 2)) ^ p := pow_nonneg ht0.le _
    have h1' : (x / (x + 2)) ^ p ≤ 1 := pow_le_one₀ ht0.le ht1.le
    exact pow_le_one₀ (by linarith) (by linarith)
  have hlin : (27183 : ℝ) / 10000 * (x + 2) ≤ s * (958 / 480) := by
    rw [hxdef]
    linarith
  have hfin : (27183 : ℝ) / 10000 ≤ s * (2 / (x + 2) * (479 / 480)) := by
    have e1 : s * (2 / (x + 2) * (479 / 480)) = s * (958 / 480) / (x + 2) := by
      rw [div_mul_eq_mul_div, mul_div_assoc']
      norm_num
    rw [e1, le_div_iff₀ hx2]
    exact hlin
  have hG : 2 / (x + 2) * (479 / 480) ≤
      (1 - x / (x + 2)) * (1 - (x / (x + 2)) ^ (p - 1)) := by
    rw [h3]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hG0 : (0 : ℝ) ≤ 2 / (x + 2) * (479 / 480) := by positivity
  refine ⟨by positivity, ht0, ht1, ?_, ?_⟩
  · have hT : 0 ≤ (x / (x + 2)) ^ (-(4 * (x / 4))) := Real.rpow_nonneg ht0.le _
    calc (1 - (x / (x + 2)) ^ p) ^ 2 * (x / (x + 2)) ^ (-(4 * (x / 4)))
        ≤ 1 * (27183 / 10000) ^ 2 := mul_le_mul htp h1 hT zero_le_one
      _ = (27183 / 10000) ^ 2 := one_mul _
      _ ≤ (s * (2 / (x + 2) * (479 / 480))) ^ 2 := pow_le_pow_left₀ (by norm_num) hfin 2
      _ = (p : ℝ) * (2 / (x + 2) * (479 / 480)) ^ 2 := by rw [mul_pow, hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0 hG 2) (Nat.cast_nonneg p)
  · have hp2 : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
    have h16 : 16 * s ^ 2 ≤ (p : ℝ) ^ 2 := by
      rw [← hs]
      nlinarith [sq_nonneg (s ^ 2 - 16)]
    have hprod : x * (x + 2) ≤ s * (s + 2) :=
      mul_le_mul hxs (by linarith) (by linarith) hs0
    have h4 : 3 * (x / 4) / ((p : ℝ) ^ 2 - 1) ≤ 2 / (x + 2) := by
      rw [div_le_div_iff₀ hp2 hx2]
      nlinarith [mul_le_mul_of_nonneg_left hs2 hs0]
    linarith [h3]

end Large

/-! ### The first bound -/

section FirstBound

/-- The constant `κ_p` of Theorem 2. -/
noncomputable def kappa (p : ℕ) : ℝ :=
  if p = 2 then 1 / 100 else (Real.sqrt (p : ℝ) - 1) ^ 2 / 10

/-- For every odd prime there are parameters, uniform in `k`, with `6δ² ≥ (√p - 1)²/10`. -/
theorem exists_params_odd (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    ∃ δ t : ℝ, FirstBoundParams p δ t ∧ (Real.sqrt (p : ℝ) - 1) ^ 2 / 10 ≤ 6 * δ ^ 2 := by
  rcases Nat.lt_or_ge p 47 with hlt | hge
  · interval_cases p <;>
    first
    | exact absurd hp (by decide)
    | exact absurd rfl hodd
    | exact params_three
    | exact params_five
    | exact params_seven
    | exact params_eleven
    | exact params_thirteen
    | exact params_seventeen
    | exact params_nineteen
    | exact params_twenty_three
    | exact params_twenty_nine
    | exact params_thirty_one
    | exact params_thirty_seven
    | exact params_forty_one
    | exact params_forty_three
  · have hs0 : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
    have hs : Real.sqrt (p : ℝ) ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
    refine ⟨_, _, params_large hge hs0 hs rfl, ?_⟩
    nlinarith [sq_nonneg (Real.sqrt (p : ℝ) - 1)]

/-- For every prime there are parameters, uniform in `k`, with `6δ² ≥ κ_p`. -/
theorem exists_params (p : ℕ) (hp : p.Prime) :
    ∃ δ t : ℝ, FirstBoundParams p δ t ∧ kappa p ≤ 6 * δ ^ 2 := by
  by_cases h2 : p = 2
  · subst h2
    exact ⟨_, _, params_two, by norm_num [kappa]⟩
  · obtain ⟨δ, t, hpar, hκ⟩ := exists_params_odd p hp h2
    exact ⟨δ, t, hpar, by rwa [kappa, if_neg h2]⟩

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

/-- **The first bound of Theorem 2.** Let `p` be prime, `q = p^(k+2)` and `h = p^(k+1)`, and
let `i₀, i₁, i₂, i₃ ∈ Z_q` with `i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo `p`. If `A ⊆ Z_q^n`
contains no four points `x + i₀ d`, `x + i₁ d`, `x + i₂ d`, `x + i₃ d` whose step `d` has
additive order `q`, then

  `|A| ≤ exp(-κ_p / (h² - 1))^n · q^n`,

with `κ_2 = 1/100` and `κ_p = (√p - 1)²/10` for odd `p`. -/
theorem card_le_first_bound (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1 + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1 + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1 + 1)), addOrderOf d = p ^ (k + 1 + 1) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(kappa p / (((p : ℝ) ^ (k + 1)) ^ 2 - 1))) ^ Fintype.card C *
      ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨δ, t, hpar, hκ⟩ := exists_params p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hh2 : (2 : ℝ) ≤ (p : ℝ) ^ (k + 1) :=
    le_trans hp2 (le_self_pow₀ (by linarith) (Nat.succ_ne_zero k))
  have hH : 0 < ((p : ℝ) ^ (k + 1)) ^ 2 - 1 := by nlinarith
  have hq0 : (0 : ℝ) ≤ ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C :=
    pow_nonneg (pow_nonneg (Nat.cast_nonneg p) _) _
  have h := card_le_of_params hpar i₀ i₁ i₂ i₃ h01 h02 h13 A
    (fun x d hd => hA x d ((addOrderOf_eq_prime_pow_iff d).2 hd))
  refine h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) _) hq0)
  exact neg_le_neg (div_le_div_of_nonneg_right hκ hH.le)

/-- **Density form of the first bound.** Under the hypotheses of `card_le_first_bound`,
`|A| / q^n ≤ exp(-κ_p n / (h² - 1))`. -/
theorem density_le_first_bound (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1 + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1 + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1 + 1)), addOrderOf d = p ^ (k + 1 + 1) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) / ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C ≤
      Real.exp (-(Fintype.card C * (kappa p / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)))) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := card_le_first_bound i₀ i₁ i₂ i₃ h01 h02 h13 A hA
  rw [div_le_iff₀ (pow_pos (pow_pos hp0 _) _), ← mul_neg, Real.exp_nat_mul]
  exact h

end FirstBound

/-! ### Four consecutive terms modulo a power of two -/

section PowersOfTwo

variable {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

/-- **Four consecutive terms with a step of full order modulo `2^m`, `m ≥ 2`.** Let
`q = 2^(k+2)`. If `A ⊆ Z_q^n` contains no four points `x, x + d, x + 2d, x + 3d` with `d` of
additive order `q`, then `|A| ≤ exp(-1 / (25 (q² - 4)))^n · q^n`. -/
theorem card_le_four_term_two_pow (A : Finset (C → ZMod (2 ^ (k + 1 + 1))))
    (hA : ∀ x d : C → ZMod (2 ^ (k + 1 + 1)), addOrderOf d = 2 ^ (k + 1 + 1) →
      x ∈ A → x + d ∈ A → x + (2 : ZMod (2 ^ (k + 1 + 1))) • d ∈ A →
      x + (3 : ZMod (2 ^ (k + 1 + 1))) • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(1 / (25 * (((2 : ℝ) ^ (k + 1 + 1)) ^ 2 - 4)))) ^
        Fintype.card C * ((2 : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : ∀ m : ℕ, 2 ∣ m → 2 ∣ ((m : ℕ) : ZMod (2 ^ (k + 1 + 1))).val := by
    intro m hm
    rw [ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (dvd_pow_self 2 (Nat.succ_ne_zero (k + 1)))).2 hm
  have h01 : ¬ 2 ∣ ((1 : ZMod (2 ^ (k + 1 + 1))) - 0).val := by
    rw [dvd_val_iff, sub_zero, map_one]
    exact one_ne_zero
  have h02 : 2 ∣ ((2 : ZMod (2 ^ (k + 1 + 1))) - 0).val := by
    have e : (2 : ZMod (2 ^ (k + 1 + 1))) - 0 = ((2 : ℕ) : ZMod (2 ^ (k + 1 + 1))) := by
      norm_num
    rw [e]
    exact hdvd 2 (dvd_refl 2)
  have h13 : 2 ∣ ((3 : ZMod (2 ^ (k + 1 + 1))) - 1).val := by
    have e : (3 : ZMod (2 ^ (k + 1 + 1))) - 1 = ((2 : ℕ) : ZMod (2 ^ (k + 1 + 1))) := by
      norm_num
    rw [e]
    exact hdvd 2 (dvd_refl 2)
  have h := card_le_first_bound (p := 2) (k := k) (C := C) 0 1 2 3 h01 h02 h13 A
    (fun x d hd h0 h1 h2 h3 => hA x d hd (by simpa using h0) (by simpa using h1) h2 h3)
  have e : kappa 2 / ((((2 : ℕ) : ℝ) ^ (k + 1)) ^ 2 - 1) =
      1 / (25 * (((2 : ℝ) ^ (k + 1 + 1)) ^ 2 - 4)) := by
    have e2 : ((2 : ℝ) ^ (k + 1 + 1)) ^ 2 - 4 = 4 * (((2 : ℝ) ^ (k + 1)) ^ 2 - 1) := by
      rw [pow_succ (2 : ℝ) (k + 1)]
      ring
    have hk : kappa 2 = 1 / 100 := by simp [kappa]
    rw [Nat.cast_ofNat, e2, hk, div_div]
    congr 1
    ring
  rw [e] at h
  exact_mod_cast h

end PowersOfTwo


end FullOrder

#print axioms FullOrder.card_le_of_params
#print axioms FullOrder.params_of_certificate
#print axioms FullOrder.params_two
#print axioms FullOrder.params_forty_three
#print axioms FullOrder.one_add_mul_add_le_pow
#print axioms FullOrder.exp_one_le
#print axioms FullOrder.params_large
#print axioms FullOrder.exists_params
#print axioms FullOrder.card_le_first_bound
#print axioms FullOrder.density_le_first_bound
#print axioms FullOrder.card_le_four_term_two_pow
