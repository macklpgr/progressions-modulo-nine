/-
Exponents for small moduli.

For a prime power `q = p^(k+2)` with `h = q/p`, a rational `δ = a/(4b)` and rationals `t, r`
with

  `(1/t)^a ≤ r^b`,   `(φ(t) ψ(t))² r ≤ p`,   `t + 3δ/(h²-1) ≤ 1`,

the number `δ` is admissible in the sense of `Levels.lean`, and a set `A ⊆ Z_q^n` without the
four-point pattern with a step of order `q` has `|A| ≤ exp(-c)^n q^n` with `c = 6δ²/(h²-1)`.
Here `ψ(t) = ∑_{i<h/p} t^((p-1)i)`. Each theorem below supplies such parameters and checks the
three inequalities with `norm_num` in exact rational arithmetic.

| `q` | `δ` | `t` | `r` | exponent `c` |
|---|---|---|---|---|
| `4` | `11/200` | `3/25` | `169/106` | `121/20000` |
| `8` | `26/625` | `1/25` | `94/55` | `1352/1953125` |
| `16` | `207/5000` | `1/25` | `288/169` | `14283/87500000` |
| `32` | `41/1000` | `41/1000` | `22/13` | `1681/42500000` |
| `9` | `13/125` | `19/100` | `439/220` | `507/62500` |
| `27` | `97/1000` | `7/50` | `193/90` | `28227/40000000` |
| `25` | `3/16` | `7/25` | `13/5` | `9/1024` |
| `125` | `37/200` | `13/50` | `19/7` | `1369/4160000` |
| `49` | `129/500` | `17/50` | `61/20` | `16641/2000000` |
| `121` | `47/125` | `43/100` | `25/7` | `2209/312500` |
| `169` | `17/40` | `23/50` | `15/4` | `289/44800` |

The rows for `q = 4, 8, 16, 9, 27, 25, 49, 121` have the values of `δ` and `t` of Table 2 of
the paper.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Levels

namespace FullOrder

/-- If `(1/t)^a ≤ r^b` then `t^(-a/b) ≤ r`. This reduces a bound on a real power to a
comparison of rationals. -/
theorem rpow_neg_le_of_pow_le {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (a b : ℕ) (hb : 0 < b)
    (h : (1 / t) ^ a ≤ r ^ b) : t ^ (-((a : ℝ) / b)) ≤ r := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : t ^ (-((a : ℝ) / b)) = ((1 / t) ^ a) ^ ((b : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_neg ht.le, ← Real.inv_rpow ht.le,
      Real.rpow_mul (inv_nonneg.2 ht.le), Real.rpow_natCast, one_div]
  have h2 : (r ^ b) ^ ((b : ℝ)⁻¹) = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_inv_cancel₀ hb'.ne', Real.rpow_one]
  calc t ^ (-((a : ℝ) / b)) = ((1 / t) ^ a) ^ ((b : ℝ)⁻¹) := h1
    _ ≤ (r ^ b) ^ ((b : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg (by positivity) _) h (inv_nonneg.2 hb'.le)
    _ = r := h2

section Certificate

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

/-- **Exponent from a rational certificate.** Let `q = p^(k+2)`, `h = p^(k+1)` and
`δ = a/(4b)`. If `0 < t`, `(1/t)^a ≤ r^b`, `(φ(t) ψ(t))² r ≤ p` with
`ψ(t) = ∑_{i<h/p} t^((p-1)i)`, and `t + 3δ/(h²-1) ≤ 1`, then a set `A ⊆ Z_q^n` without the
four-point pattern with a step of additive order `q` has `|A| ≤ exp(-6δ²/(h²-1))^n · q^n`. -/
theorem card_le_of_certificate (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1 + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1 + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1 + 1)), addOrderOf d = p ^ (k + 1 + 1) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False)
    (a b : ℕ) (hb : 0 < b) (t r : ℝ) (ht0 : 0 < t) (hr : 0 < r)
    (hpow : (1 / t) ^ a ≤ r ^ b)
    (hnum : ((∑ i ∈ Finset.range p, t ^ i) *
        ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 * r ≤ (p : ℝ))
    (hζ : t + 3 * ((a : ℝ) / (4 * b)) / (((p : ℝ) ^ (k + 1)) ^ 2 - 1) ≤ 1) :
    (A.card : ℝ) ≤
      Real.exp (-(6 * ((a : ℝ) / (4 * b)) ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1))) ^
        Fintype.card C * ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hh1 : (1 : ℝ) ≤ (p : ℝ) ^ (k + 1) := one_le_prime_pow_real
  have hden : 0 ≤ ((p : ℝ) ^ (k + 1)) ^ 2 - 1 := by nlinarith
  have hx0 : 0 ≤ 3 * ((a : ℝ) / (4 * b)) / (((p : ℝ) ^ (k + 1)) ^ 2 - 1) :=
    div_nonneg (by positivity) hden
  have he : -(4 * ((a : ℝ) / (4 * b))) = -((a : ℝ) / b) := by
    field_simp
  have h1 := rpow_neg_le_of_pow_le ht0 hr a b hb hpow
  have h2 := Real.add_one_le_exp (-(3 * ((a : ℝ) / (4 * b)) / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)))
  refine card_le_of_admissible i₀ i₁ i₂ i₃ h01 h02 h13 A
    (fun x d hd => hA x d ((addOrderOf_eq_prime_pow_iff d).2 hd))
    ((a : ℝ) / (4 * b)) t (by positivity) ht0 (by linarith) ?_ (by linarith)
  rw [he]
  exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans hnum

end Certificate

/-! ### The instances -/

section Instances

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- **Modulus 4.** If `A ⊆ Z_4^n` contains no four points `x + i₀ d`, `x + i₁ d`,
`x + i₂ d`, `x + i₃ d` with `d` of order 4, where `i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo
two, then `|A| ≤ exp(-121/20000)^n · 4^n`. For the indices `0, 1, 2, 3` these are
the four-term progressions with four distinct terms. -/
theorem card_le_mod_four (i₀ i₁ i₂ i₃ : ZMod 4)
    (h01 : ¬ 2 ∣ (i₁ - i₀).val) (h02 : 2 ∣ (i₂ - i₀).val) (h13 : 2 ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod 4))
    (hA : ∀ x d : C → ZMod 4, addOrderOf d = 4 →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(121 / 20000)) ^ Fintype.card C * (4 : ℝ) ^ Fintype.card C := by
  have h := card_le_of_certificate (p := 2) (k := 0) (C := C) i₀ i₁ i₂ i₃ h01 h02 h13 A hA
    11 50 (by norm_num) (3 / 25) (169 / 106) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num)
  norm_num at h ⊢
  exact h

set_option exponentiation.threshold 675 in
/-- **Modulus 8.** If `A ⊆ Z_8^n` contains no four points `x + i₀ d`, `x + i₁ d`,
`x + i₂ d`, `x + i₃ d` with `d` of order 8, where `i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo
two, then `|A| ≤ exp(-1352/1953125)^n · 8^n`. -/
theorem card_le_mod_eight_sharp (i₀ i₁ i₂ i₃ : ZMod 8)
    (h01 : ¬ 2 ∣ (i₁ - i₀).val) (h02 : 2 ∣ (i₂ - i₀).val) (h13 : 2 ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod 8))
    (hA : ∀ x d : C → ZMod 8, addOrderOf d = 8 →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(1352 / 1953125)) ^ Fintype.card C * (8 : ℝ) ^ Fintype.card C := by
  have h := card_le_of_certificate (p := 2) (k := 1) (C := C) i₀ i₁ i₂ i₃ h01 h02 h13 A hA
    104 625 (by norm_num) (1 / 25) (94 / 55) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num)
  norm_num at h ⊢
  exact h

set_option exponentiation.threshold 1300 in
/-- **Modulus 16.** If `A ⊆ Z_16^n` contains no four points `x + i₀ d`, `x + i₁ d`,
`x + i₂ d`, `x + i₃ d` with `d` of order 16, where `i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo
two, then `|A| ≤ exp(-14283/87500000)^n · 16^n`. -/
theorem card_le_mod_sixteen_sharp (i₀ i₁ i₂ i₃ : ZMod 16)
    (h01 : ¬ 2 ∣ (i₁ - i₀).val) (h02 : 2 ∣ (i₂ - i₀).val) (h13 : 2 ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod 16))
    (hA : ∀ x d : C → ZMod 16, addOrderOf d = 16 →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(14283 / 87500000)) ^ Fintype.card C * (16 : ℝ) ^ Fintype.card C := by
  have h := card_le_of_certificate (p := 2) (k := 2) (C := C) i₀ i₁ i₂ i₃ h01 h02 h13 A hA
    207 1250 (by norm_num) (1 / 25) (288 / 169) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num)
  norm_num at h ⊢
  exact h

/-- **Modulus 32.** If `A ⊆ Z_32^n` contains no four points `x + i₀ d`, `x + i₁ d`,
`x + i₂ d`, `x + i₃ d` with `d` of order 32, where `i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo
two, then `|A| ≤ exp(-1681/42500000)^n · 32^n`. -/
theorem card_le_mod_thirty_two_sharp (i₀ i₁ i₂ i₃ : ZMod 32)
    (h01 : ¬ 2 ∣ (i₁ - i₀).val) (h02 : 2 ∣ (i₂ - i₀).val) (h13 : 2 ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod 32))
    (hA : ∀ x d : C → ZMod 32, addOrderOf d = 32 →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(1681 / 42500000)) ^ Fintype.card C * (32 : ℝ) ^ Fintype.card C := by
  have h := card_le_of_certificate (p := 2) (k := 3) (C := C) i₀ i₁ i₂ i₃ h01 h02 h13 A hA
    41 250 (by norm_num) (41 / 1000) (22 / 13) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num)
  norm_num at h ⊢
  exact h

/-- **Modulus 9.** If `A ⊆ Z_9^n` contains no four points `x + i₀ d`, `x + i₁ d`,
`x + i₂ d`, `x + i₃ d` with `d` of order 9, where `i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo
three, then `|A| ≤ exp(-507/62500)^n · 9^n`. -/
theorem card_le_mod_nine (i₀ i₁ i₂ i₃ : ZMod 9)
    (h01 : ¬ 3 ∣ (i₁ - i₀).val) (h02 : 3 ∣ (i₂ - i₀).val) (h13 : 3 ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod 9))
    (hA : ∀ x d : C → ZMod 9, addOrderOf d = 9 →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(507 / 62500)) ^ Fintype.card C * (9 : ℝ) ^ Fintype.card C := by
  have h := card_le_of_certificate (p := 3) (k := 0) (C := C) i₀ i₁ i₂ i₃ h01 h02 h13 A hA
    52 125 (by norm_num) (19 / 100) (439 / 220) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num)
  norm_num at h ⊢
  exact h

/-- **Modulus 27.** If `A ⊆ Z_27^n` contains no four points `x + i₀ d`, `x + i₁ d`,
`x + i₂ d`, `x + i₃ d` with `d` of order 27, where `i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo
three, then `|A| ≤ exp(-28227/40000000)^n · 27^n`. -/
theorem card_le_mod_twenty_seven (i₀ i₁ i₂ i₃ : ZMod 27)
    (h01 : ¬ 3 ∣ (i₁ - i₀).val) (h02 : 3 ∣ (i₂ - i₀).val) (h13 : 3 ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod 27))
    (hA : ∀ x d : C → ZMod 27, addOrderOf d = 27 →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(28227 / 40000000)) ^ Fintype.card C * (27 : ℝ) ^ Fintype.card C := by
  have h := card_le_of_certificate (p := 3) (k := 1) (C := C) i₀ i₁ i₂ i₃ h01 h02 h13 A hA
    97 250 (by norm_num) (7 / 50) (193 / 90) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num)
  norm_num at h ⊢
  exact h

/-- **Modulus 25.** If `A ⊆ Z_25^n` contains no four points `x + i₀ d`, `x + i₁ d`,
`x + i₂ d`, `x + i₃ d` with `d` of order 25, where `i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo
five, then `|A| ≤ exp(-9/1024)^n · 25^n`. -/
theorem card_le_mod_twenty_five (i₀ i₁ i₂ i₃ : ZMod 25)
    (h01 : ¬ 5 ∣ (i₁ - i₀).val) (h02 : 5 ∣ (i₂ - i₀).val) (h13 : 5 ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod 25))
    (hA : ∀ x d : C → ZMod 25, addOrderOf d = 25 →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(9 / 1024)) ^ Fintype.card C * (25 : ℝ) ^ Fintype.card C := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := card_le_of_certificate (p := 5) (k := 0) (C := C) i₀ i₁ i₂ i₃ h01 h02 h13 A hA
    3 4 (by norm_num) (7 / 25) (13 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num)
  norm_num at h ⊢
  exact h

/-- **Modulus 125.** If `A ⊆ Z_125^n` contains no four points `x + i₀ d`, `x + i₁ d`,
`x + i₂ d`, `x + i₃ d` with `d` of order 125, where `i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo
five, then `|A| ≤ exp(-1369/4160000)^n · 125^n`. -/
theorem card_le_mod_one_hundred_twenty_five (i₀ i₁ i₂ i₃ : ZMod 125)
    (h01 : ¬ 5 ∣ (i₁ - i₀).val) (h02 : 5 ∣ (i₂ - i₀).val) (h13 : 5 ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod 125))
    (hA : ∀ x d : C → ZMod 125, addOrderOf d = 125 →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(1369 / 4160000)) ^ Fintype.card C * (125 : ℝ) ^ Fintype.card C := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := card_le_of_certificate (p := 5) (k := 1) (C := C) i₀ i₁ i₂ i₃ h01 h02 h13 A hA
    37 50 (by norm_num) (13 / 50) (19 / 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num)
  norm_num at h ⊢
  exact h

/-- **Modulus 49.** If `A ⊆ Z_49^n` contains no four points `x + i₀ d`, `x + i₁ d`,
`x + i₂ d`, `x + i₃ d` with `d` of order 49, where `i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo
seven, then `|A| ≤ exp(-16641/2000000)^n · 49^n`. -/
theorem card_le_mod_forty_nine (i₀ i₁ i₂ i₃ : ZMod 49)
    (h01 : ¬ 7 ∣ (i₁ - i₀).val) (h02 : 7 ∣ (i₂ - i₀).val) (h13 : 7 ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod 49))
    (hA : ∀ x d : C → ZMod 49, addOrderOf d = 49 →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(16641 / 2000000)) ^ Fintype.card C * (49 : ℝ) ^ Fintype.card C := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := card_le_of_certificate (p := 7) (k := 0) (C := C) i₀ i₁ i₂ i₃ h01 h02 h13 A hA
    129 125 (by norm_num) (17 / 50) (61 / 20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num)
  norm_num at h ⊢
  exact h

/-- **Modulus 121.** If `A ⊆ Z_121^n` contains no four points `x + i₀ d`, `x + i₁ d`,
`x + i₂ d`, `x + i₃ d` with `d` of order 121, where `i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo
eleven, then `|A| ≤ exp(-2209/312500)^n · 121^n`. -/
theorem card_le_mod_one_hundred_twenty_one (i₀ i₁ i₂ i₃ : ZMod 121)
    (h01 : ¬ 11 ∣ (i₁ - i₀).val) (h02 : 11 ∣ (i₂ - i₀).val) (h13 : 11 ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod 121))
    (hA : ∀ x d : C → ZMod 121, addOrderOf d = 121 →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(2209 / 312500)) ^ Fintype.card C * (121 : ℝ) ^ Fintype.card C := by
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h := card_le_of_certificate (p := 11) (k := 0) (C := C) i₀ i₁ i₂ i₃ h01 h02 h13 A hA
    188 125 (by norm_num) (43 / 100) (25 / 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num)
  norm_num at h ⊢
  exact h

/-- **Modulus 169.** If `A ⊆ Z_169^n` contains no four points `x + i₀ d`, `x + i₁ d`,
`x + i₂ d`, `x + i₃ d` with `d` of order 169, where `i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo
thirteen, then `|A| ≤ exp(-289/44800)^n · 169^n`. -/
theorem card_le_mod_one_hundred_sixty_nine (i₀ i₁ i₂ i₃ : ZMod 169)
    (h01 : ¬ 13 ∣ (i₁ - i₀).val) (h02 : 13 ∣ (i₂ - i₀).val) (h13 : 13 ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod 169))
    (hA : ∀ x d : C → ZMod 169, addOrderOf d = 169 →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(289 / 44800)) ^ Fintype.card C * (169 : ℝ) ^ Fintype.card C := by
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h := card_le_of_certificate (p := 13) (k := 0) (C := C) i₀ i₁ i₂ i₃ h01 h02 h13 A hA
    17 10 (by norm_num) (23 / 50) (15 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num)
  norm_num at h ⊢
  exact h

end Instances

end FullOrder

#print axioms FullOrder.rpow_neg_le_of_pow_le
#print axioms FullOrder.card_le_of_certificate
#print axioms FullOrder.card_le_mod_four
#print axioms FullOrder.card_le_mod_eight_sharp
#print axioms FullOrder.card_le_mod_sixteen_sharp
#print axioms FullOrder.card_le_mod_thirty_two_sharp
#print axioms FullOrder.card_le_mod_nine
#print axioms FullOrder.card_le_mod_twenty_seven
#print axioms FullOrder.card_le_mod_twenty_five
#print axioms FullOrder.card_le_mod_one_hundred_twenty_five
#print axioms FullOrder.card_le_mod_forty_nine
#print axioms FullOrder.card_le_mod_one_hundred_twenty_one
#print axioms FullOrder.card_le_mod_one_hundred_sixty_nine
