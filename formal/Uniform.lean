/-
The analytic step with real parameters, and a first exponential bound for every prime power.

Let `q = p^(k+1)` and `h = p^k`, and let `i₀, i₁, i₂, i₃ ∈ Z_q` with `i₂ ≡ i₀`, `i₃ ≡ i₁` and
`i₁ ≢ i₀` modulo `p`. If `A ⊆ Z_q^n` contains no four points `x + i₀ d`, `x + i₁ d`,
`x + i₂ d`, `x + i₃ d` with `d` of additive order `q`, then

  `|A| ≤ exp(-3p / (625 (h² - 1)))^n · q^n`

for every prime `p`, every `k` and every `n`. For `k = 0` the exponent is read as zero and the
statement is the trivial bound. This is the bound that one degree `D` gives. The larger
exponents of Theorem 2 need several degrees and are proved in `Levels.lean` and
`FirstBound.lean`, which build on the first two parts of this file.

The file has four parts.

1. The analytic step with real parameters. The degree is `D = ⌊((h-1)/2 + δ) n⌋` for a real
   `δ ≥ 0`. The number of monomials above `D` is bounded with the exponential moment of
   `Moment.lean`, which gives the tail `exp(-6 δ² n / (h² - 1))`. The step takes the rank
   inequality as a hypothesis, so it applies to the count of `Count.lean` and to the count
   without the top foreign layer of `Trimmed.lean`.
2. Criteria for one degree. If `0 < t ≤ 1` and `(φ(t) ψ(t))² t^(-4δ) ≤ p · exp(-6δ²/(h²-1))`,
   then `|A| ≤ exp(-6δ²/(h²-1))^n · q^n`, with no constant in front. A weaker sufficient
   condition is `t^(-4δ) ≤ p · exp(-6δ²/(h²-1)) · ((1 - t)(1 - t^(p-1)))²` with `t < 1`.
3. Parameters for every prime. `δ = 1/25` and `t = (22/25)^25` for `p = 2`, `δ = 1/20` and
   `t = 1/32` for `p = 3`, and `δ = √p/35`, `t = √p/(√p + 6)` for `p ≥ 5`.
4. The resulting theorems for every prime power.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Explicit
import Trimmed
import Moment
import Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace FullOrder

/-! ### The rank bound with real parameters -/

section RealParameters

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
theorem one_le_prime_pow_real : (1 : ℝ) ≤ (p : ℝ) ^ k :=
  one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)

/-- **Tail bound with the variance of the weight.** With `D = ⌊((h-1)/2 + δ) n⌋`, the number
of reduced suffix monomials of weight above `D` is at most
`(h · exp(λ² (h²-1)/24 - λ δ))^n` for every `λ ≥ 0`. -/
theorem highMonomials_card_le_exp (δ lam : ℝ) (hlam : 0 ≤ lam) :
    ((highMonomials p k C ⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊).card : ℝ) ≤
      ((p : ℝ) ^ k * Real.exp (lam ^ 2 * (((p : ℝ) ^ k) ^ 2 - 1) / 24 - lam * δ)) ^
        Fintype.card C := by
  have hh : 1 ≤ p ^ k := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hp0 : (0 : ℝ) < (p : ℝ) ^ k := lt_of_lt_of_le one_pos one_le_prime_pow_real
  have hDlt : (((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C <
      (⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hE := highMonomials_card_mul_pow_le (p := p) (k := k) (C := C)
    ⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊ (Real.exp lam) (Real.one_le_exp hlam)
  have hM := sum_exp_pow_le (p ^ k) hh hlam
  push_cast at hM
  have hpos : 0 < Real.exp lam ^ (⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊ + 1) :=
    pow_pos (Real.exp_pos _) _
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (p ^ k), Real.exp lam ^ i :=
    Finset.sum_nonneg fun i _ => pow_nonneg (Real.exp_pos _).le _
  have h2 := pow_le_pow_left₀ hS0 hM (Fintype.card C)
  have e1 : ((p : ℝ) ^ k * Real.exp (lam * ((p : ℝ) ^ k - 1) / 2 +
        lam ^ 2 * (((p : ℝ) ^ k) ^ 2 - 1) / 24)) ^ Fintype.card C =
      ((p : ℝ) ^ k) ^ Fintype.card C * Real.exp ((Fintype.card C : ℝ) *
        (lam * ((p : ℝ) ^ k - 1) / 2 + lam ^ 2 * (((p : ℝ) ^ k) ^ 2 - 1) / 24)) := by
    rw [mul_pow, ← Real.exp_nat_mul]
  have e2 : ((p : ℝ) ^ k * Real.exp (lam ^ 2 * (((p : ℝ) ^ k) ^ 2 - 1) / 24 - lam * δ)) ^
        Fintype.card C =
      ((p : ℝ) ^ k) ^ Fintype.card C * Real.exp ((Fintype.card C : ℝ) *
        (lam ^ 2 * (((p : ℝ) ^ k) ^ 2 - 1) / 24 - lam * δ)) := by
    rw [mul_pow, ← Real.exp_nat_mul]
  have e3 : Real.exp lam ^ (⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊ + 1) =
      Real.exp (((⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊ : ℝ) + 1) * lam) := by
    rw [← Real.exp_nat_mul]
    push_cast
    rfl
  calc ((highMonomials p k C ⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊).card : ℝ)
      ≤ (∑ i ∈ Finset.range (p ^ k), Real.exp lam ^ i) ^ Fintype.card C /
          Real.exp lam ^ (⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊ + 1) :=
        (le_div_iff₀ hpos).2 hE
    _ ≤ ((p : ℝ) ^ k * Real.exp (lam * ((p : ℝ) ^ k - 1) / 2 +
          lam ^ 2 * (((p : ℝ) ^ k) ^ 2 - 1) / 24)) ^ Fintype.card C /
          Real.exp lam ^ (⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊ + 1) :=
        div_le_div_of_nonneg_right h2 hpos.le
    _ ≤ _ := by
        rw [div_le_iff₀ hpos, e1, e2, e3, mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg hp0.le _)
        nlinarith [mul_le_mul_of_nonneg_left hDlt.le hlam]

omit [DecidableEq C] in
/-- **The power of `t` in the rank term.** With `D = ⌊((h-1)/2 + δ) n⌋` the exponent
`4D - 2W` is at most `4δn`, so `X^(2n) / t^(4D - 2W) ≤ (X² t^(-4δ))^n` for `0 < t ≤ 1`. -/
theorem rank_term_le (δ t X : ℝ) (hδ : 0 ≤ δ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (X ^ Fintype.card C) ^ 2 /
        t ^ (4 * ⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊ -
          2 * (Fintype.card C * (p ^ k - 1))) ≤
      (X ^ 2 * t ^ (-(4 * δ))) ^ Fintype.card C := by
  have hh : 1 ≤ p ^ k := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hh' : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_prime_pow_real
  have hμ0 : 0 ≤ (((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C :=
    mul_nonneg (add_nonneg (div_nonneg (sub_nonneg.2 hh') zero_le_two) hδ) (Nat.cast_nonneg _)
  have hDle : (⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊ : ℝ) ≤
      (((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C := Nat.floor_le hμ0
  have hN : ((4 * ⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊ -
      2 * (Fintype.card C * (p ^ k - 1)) : ℕ) : ℝ) ≤ 4 * δ * Fintype.card C := by
    rcases le_total (2 * (Fintype.card C * (p ^ k - 1)))
      (4 * ⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊) with hle | hle
    · rw [Nat.cast_sub hle]
      push_cast [Nat.cast_sub hh]
      linarith
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]
      positivity
  have h1 : t ^ (4 * δ * Fintype.card C : ℝ) ≤
      t ^ (4 * ⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊ -
        2 * (Fintype.card C * (p ^ k - 1))) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hN
  have h2 : 0 < t ^ (4 * δ * Fintype.card C : ℝ) := Real.rpow_pos_of_pos ht0 _
  have eX : (X ^ 2) ^ Fintype.card C = (X ^ Fintype.card C) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have et : (t ^ (-(4 * δ))) ^ Fintype.card C = (t ^ (4 * δ * Fintype.card C : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_neg ht0.le]
    congr 1
    ring
  rw [mul_pow, eX, et, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (sq_nonneg _) h2 h1

/-- **From the rank inequality to real parameters.** Suppose `A ⊆ Z_q^n` satisfies the rank
inequality (6) with the count (8) for the degree `D = ⌊((h-1)/2 + δ) n⌋` and some base `X`,

  `|A| ≤ 2E · p^n + X^(2n) / t^(4D - 2W) · h^n`.

Then for every `λ ≥ 0`

  `|A| ≤ 2 (h · exp(λ²(h²-1)/24 - λδ))^n · p^n + (X² t^(-4δ))^n · h^n`. -/
theorem card_le_of_rank_inequality (A : Finset (C → ZMod (p ^ (k + 1)))) (X δ lam t : ℝ)
    (hδ : 0 ≤ δ) (hlam : 0 ≤ lam) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hmain : (A.card : ℝ) ≤
      2 * (highMonomials p k C ⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊).card *
          (p : ℝ) ^ Fintype.card C +
        (X ^ Fintype.card C) ^ 2 /
          t ^ (4 * ⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊ -
            2 * (Fintype.card C * (p ^ k - 1))) * ((p : ℝ) ^ k) ^ Fintype.card C) :
    (A.card : ℝ) ≤
      2 * ((p : ℝ) ^ k * Real.exp (lam ^ 2 * (((p : ℝ) ^ k) ^ 2 - 1) / 24 - lam * δ)) ^
          Fintype.card C * (p : ℝ) ^ Fintype.card C +
        (X ^ 2 * t ^ (-(4 * δ))) ^ Fintype.card C * ((p : ℝ) ^ k) ^ Fintype.card C := by
  have hE := highMonomials_card_le_exp (p := p) (k := k) (C := C) δ lam hlam
  have hR := rank_term_le (p := p) (k := k) (C := C) δ t X hδ ht0 ht1
  have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ Fintype.card C := pow_nonneg (Nat.cast_nonneg p) _
  have hpk0 : (0 : ℝ) ≤ ((p : ℝ) ^ k) ^ Fintype.card C :=
    pow_nonneg (pow_nonneg (Nat.cast_nonneg p) _) _
  exact hmain.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE zero_le_two) hp0)
    (mul_le_mul_of_nonneg_right hR hpk0))

/-- **From rank inequalities to an exponential bound.** Suppose every Cartesian power `A^m`
satisfies the rank inequality of `card_le_of_rank_inequality` with the same base `X`. If the
tail factor `exp(λ²(h²-1)/24 - λδ)` is at most `θ` and `X² t^(-4δ) ≤ p θ`, then
`|A| ≤ θ^n q^n`. Each power satisfies the bound with the constant `3`, and the powers remove
the constant as at the end of Section 6. -/
theorem card_le_of_rank_inequalities (A : Finset (C → ZMod (p ^ (k + 1)))) (X δ lam t θ : ℝ)
    (hδ : 0 ≤ δ) (hlam : 0 ≤ lam) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hmain : ∀ m : ℕ, ((blockPower m A).card : ℝ) ≤
      2 * (highMonomials p k (Fin m × C)
            ⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card (Fin m × C)⌋₊).card *
          (p : ℝ) ^ Fintype.card (Fin m × C) +
        (X ^ Fintype.card (Fin m × C)) ^ 2 /
          t ^ (4 * ⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card (Fin m × C)⌋₊ -
            2 * (Fintype.card (Fin m × C) * (p ^ k - 1))) *
          ((p : ℝ) ^ k) ^ Fintype.card (Fin m × C))
    (htail : Real.exp (lam ^ 2 * (((p : ℝ) ^ k) ^ 2 - 1) / 24 - lam * δ) ≤ θ)
    (hrank : X ^ 2 * t ^ (-(4 * δ)) ≤ (p : ℝ) * θ) :
    (A.card : ℝ) ≤ θ ^ Fintype.card C * ((p : ℝ) ^ (k + 1)) ^ Fintype.card C := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hθ : 0 ≤ θ := le_trans (Real.exp_pos _).le htail
  have hpk : (0 : ℝ) ≤ (p : ℝ) ^ k := pow_nonneg hp0.le _
  have hT0 : 0 ≤ (p : ℝ) ^ k *
      Real.exp (lam ^ 2 * (((p : ℝ) ^ k) ^ 2 - 1) / 24 - lam * δ) :=
    mul_nonneg hpk (Real.exp_pos _).le
  have hR0 : 0 ≤ X ^ 2 * t ^ (-(4 * δ)) := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht0.le _)
  refine le_of_forall_pow_le_mul (K := 3)
    (mul_nonneg (pow_nonneg hθ _) (pow_nonneg (pow_nonneg hp0.le _) _)) fun m => ?_
  have h := card_le_of_rank_inequality (blockPower m A) X δ lam t hδ hlam ht0 ht1 (hmain m)
  have h1 := pow_le_pow_left₀ hT0 (mul_le_mul_of_nonneg_left htail hpk)
    (Fintype.card (Fin m × C))
  have h2 := pow_le_pow_left₀ hR0 hrank (Fintype.card (Fin m × C))
  have hpN : (0 : ℝ) ≤ (p : ℝ) ^ Fintype.card (Fin m × C) := pow_nonneg hp0.le _
  have hpkN : (0 : ℝ) ≤ ((p : ℝ) ^ k) ^ Fintype.card (Fin m × C) := pow_nonneg hpk _
  have hB : ((blockPower m A).card : ℝ) ≤
      3 * θ ^ Fintype.card (Fin m × C) * ((p : ℝ) ^ (k + 1)) ^ Fintype.card (Fin m × C) := by
    calc ((blockPower m A).card : ℝ) ≤ _ := h
      _ ≤ 2 * ((p : ℝ) ^ k * θ) ^ Fintype.card (Fin m × C) *
            (p : ℝ) ^ Fintype.card (Fin m × C) +
          ((p : ℝ) * θ) ^ Fintype.card (Fin m × C) *
            ((p : ℝ) ^ k) ^ Fintype.card (Fin m × C) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) hpN)
          (mul_le_mul_of_nonneg_right h2 hpkN)
      _ = _ := by
        rw [mul_pow, mul_pow, pow_succ, mul_pow]
        ring
  rw [card_blockPower, Fintype.card_prod, Fintype.card_fin] at hB
  push_cast at hB
  calc (A.card : ℝ) ^ m ≤ 3 * θ ^ (m * Fintype.card C) *
        ((p : ℝ) ^ (k + 1)) ^ (m * Fintype.card C) := hB
    _ = 3 * (θ ^ Fintype.card C * ((p : ℝ) ^ (k + 1)) ^ Fintype.card C) ^ m := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (Fintype.card C) m]
      ring

omit [Fact p.Prime] [Fintype C] [DecidableEq C] in
/-- A Cartesian power of a set without the pattern has no pattern either, because a step
that is nonzero modulo `p` in some coordinate is nonzero modulo `p` in some block. -/
theorem blockPower_no_pattern (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1)))
    (A : Finset (C → ZMod (p ^ (k + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) (m : ℕ) :
    ∀ x d : Fin m × C → ZMod (p ^ (k + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ blockPower m A → x + i₁ • d ∈ blockPower m A →
      x + i₂ • d ∈ blockPower m A → x + i₃ • d ∈ blockPower m A → False := by
  intro x d hd h0 h1 h2 h3
  obtain ⟨⟨j, c⟩, hc⟩ := hd
  rw [mem_blockPower] at h0 h1 h2 h3
  exact hA (fun c => x (j, c)) (fun c => d (j, c)) ⟨c, hc⟩ (h0 j) (h1 j) (h2 j) (h3 j)

/-- The choice `λ = 12δ/(h²-1)` in the tail gives the exponent `-6δ²/(h²-1)`. For `h = 1`
both sides are zero. -/
theorem tail_exponent_eq {h : ℝ} (hh : 1 ≤ h) (δ : ℝ) :
    (12 * δ / (h ^ 2 - 1)) ^ 2 * (h ^ 2 - 1) / 24 - 12 * δ / (h ^ 2 - 1) * δ =
      -(6 * δ ^ 2 / (h ^ 2 - 1)) := by
  have hden : 0 ≤ h ^ 2 - 1 := by nlinarith
  rcases eq_or_lt_of_le hden with h0 | h0
  · rw [← h0]
    simp
  · have hne : h ^ 2 - 1 ≠ 0 := h0.ne'
    field_simp
    ring

/-- **The rank bound with real parameters.** Let `q = p^(k+1)`, `h = p^k`, and let the indices
and `A ⊆ Z_q^n` be as in `card_le_four_indices`. For reals `δ ≥ 0`, `λ ≥ 0` and `0 < t ≤ 1`,

  `|A| ≤ 2 (h · exp(λ²(h²-1)/24 - λδ))^n · p^n + ((φ(t) ψ(t))² t^(-4δ))^n · h^n`,

with `φ(t) = ∑_{i<p} t^i` and `ψ(t) = ∑_{i<h} t^((p-1)i)`. The proof takes
`D = ⌊((h-1)/2 + δ) n⌋`. -/
theorem card_le_real_param (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False)
    (δ lam t : ℝ) (hδ : 0 ≤ δ) (hlam : 0 ≤ lam) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (A.card : ℝ) ≤
      2 * ((p : ℝ) ^ k * Real.exp (lam ^ 2 * (((p : ℝ) ^ k) ^ 2 - 1) / 24 - lam * δ)) ^
          Fintype.card C * (p : ℝ) ^ Fintype.card C +
        (((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 *
          t ^ (-(4 * δ))) ^ Fintype.card C * ((p : ℝ) ^ k) ^ Fintype.card C :=
  card_le_of_rank_inequality A _ δ lam t hδ hlam ht0 ht1
    (card_le_four_indices_real i₀ i₁ i₂ i₃ h01 h02 h13 A hA _ t ht0 ht1)

/-- **Criterion with the rate `6δ²/(h²-1)`.** If `δ ≥ 0`, `0 < t ≤ 1` and

  `(φ(t) ψ(t))² t^(-4δ) ≤ p · exp(-6δ²/(h²-1))`,

then `|A| ≤ exp(-6δ²/(h²-1))^n · q^n`. This is the condition under which Section 6 of the
paper gives the rate of the tail, now with the variance `(h²-1)/12` in the tail. -/
theorem card_le_of_rank_condition (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False)
    (δ t : ℝ) (hδ : 0 ≤ δ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hrank : ((∑ i ∈ Finset.range p, t ^ i) *
        ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 * t ^ (-(4 * δ)) ≤
      (p : ℝ) * Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ k) ^ 2 - 1)))) :
    (A.card : ℝ) ≤ Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ k) ^ 2 - 1))) ^ Fintype.card C *
      ((p : ℝ) ^ (k + 1)) ^ Fintype.card C := by
  have hh1 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_prime_pow_real
  have hden : 0 ≤ ((p : ℝ) ^ k) ^ 2 - 1 := by nlinarith
  exact card_le_of_rank_inequalities A _ δ (12 * δ / (((p : ℝ) ^ k) ^ 2 - 1)) t _ hδ
    (div_nonneg (by positivity) hden) ht0 ht1
    (fun m => card_le_four_indices_real i₀ i₁ i₂ i₃ h01 h02 h13 (blockPower m A)
      (blockPower_no_pattern i₀ i₁ i₂ i₃ A hA m) _ t ht0 ht1)
    (le_of_eq (congrArg Real.exp (tail_exponent_eq hh1 δ))) hrank

/-- **Criterion without the top foreign layer.** Let `q = p^(k+2)` and `h = p^(k+1)`. If
`δ ≥ 0`, `0 < t ≤ 1` and

  `(φ(t) ψ(t))² t^(-4δ) ≤ p · exp(-6δ²/(h²-1))`   with   `ψ(t) = ∑_{i<h/p} t^((p-1)i)`,

then `|A| ≤ exp(-6δ²/(h²-1))^n · q^n`. For `q = p²` the factor `ψ` is one. -/
theorem card_le_of_rank_condition_trim (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1 + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1 + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1 + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False)
    (δ t : ℝ) (hδ : 0 ≤ δ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hrank : ((∑ i ∈ Finset.range p, t ^ i) *
        ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 * t ^ (-(4 * δ)) ≤
      (p : ℝ) * Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)))) :
    (A.card : ℝ) ≤ Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1))) ^ Fintype.card C *
      ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C := by
  have hh1 : (1 : ℝ) ≤ (p : ℝ) ^ (k + 1) := one_le_prime_pow_real
  have hden : 0 ≤ ((p : ℝ) ^ (k + 1)) ^ 2 - 1 := by nlinarith
  exact card_le_of_rank_inequalities A _ δ (12 * δ / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)) t _ hδ
    (div_nonneg (by positivity) hden) ht0 ht1
    (fun m => card_le_four_indices_trim_real i₀ i₁ i₂ i₃ h01 h02 h13 (blockPower m A)
      (blockPower_no_pattern i₀ i₁ i₂ i₃ A hA m) _ t ht0 ht1)
    (le_of_eq (congrArg Real.exp (tail_exponent_eq hh1 δ))) hrank

/-- **Criterion with geometric series.** If `δ ≥ 0`, `0 < t < 1` and

  `t^(-4δ) ≤ p · exp(-6δ²/(h²-1)) · ((1 - t)(1 - t^(p-1)))²`,

then `|A| ≤ exp(-6δ²/(h²-1))^n · q^n`. -/
theorem card_le_of_geom_condition (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False)
    (δ t : ℝ) (hδ : 0 ≤ δ) (ht0 : 0 < t) (ht1 : t < 1)
    (hcond : t ^ (-(4 * δ)) ≤ (p : ℝ) * Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ k) ^ 2 - 1))) *
      ((1 - t) * (1 - t ^ (p - 1))) ^ 2) :
    (A.card : ℝ) ≤ Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ k) ^ 2 - 1))) ^ Fintype.card C *
      ((p : ℝ) ^ (k + 1)) ^ Fintype.card C := by
  have hp := (Fact.out : p.Prime)
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hs0 : 0 ≤ t ^ (p - 1) := pow_nonneg ht0.le _
  have hs1 : t ^ (p - 1) ≤ t := (pow_le_pow_of_le_one ht0.le ht1.le hp1).trans_eq (pow_one t)
  have g1 := geom_bound t ht0.le p
  have g2 := geom_bound (t ^ (p - 1)) hs0 (p ^ k)
  have hφ : 0 ≤ ∑ i ∈ Finset.range p, t ^ i := Finset.sum_nonneg fun i _ => pow_nonneg ht0.le i
  have hψ : 0 ≤ ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i :=
    Finset.sum_nonneg fun i _ => pow_nonneg hs0 i
  have ha : 0 ≤ 1 - t := by linarith
  have hb : 0 ≤ 1 - t ^ (p - 1) := by linarith
  have g3 : ((1 - t) * (1 - t ^ (p - 1))) *
      ((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ≤ 1 := by
    calc ((1 - t) * (1 - t ^ (p - 1))) *
          ((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i)
        = ((1 - t) * ∑ i ∈ Finset.range p, t ^ i) *
            ((1 - t ^ (p - 1)) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) := by ring
      _ ≤ 1 * 1 := mul_le_mul g1 g2 (mul_nonneg hb hψ) zero_le_one
      _ = 1 := one_mul 1
  have g4 : ((1 - t) * (1 - t ^ (p - 1))) ^ 2 *
      ((∑ i ∈ Finset.range p, t ^ i) *
        ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (mul_nonneg ha hb) (mul_nonneg hφ hψ)) g3
  have hθ0 : 0 ≤ (p : ℝ) * Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ k) ^ 2 - 1))) :=
    mul_nonneg (Nat.cast_nonneg p) (Real.exp_pos _).le
  refine card_le_of_rank_condition i₀ i₁ i₂ i₃ h01 h02 h13 A hA δ t hδ ht0 ht1.le ?_
  calc ((∑ i ∈ Finset.range p, t ^ i) *
        ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 * t ^ (-(4 * δ))
      ≤ ((∑ i ∈ Finset.range p, t ^ i) *
          ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 *
          ((p : ℝ) * Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ k) ^ 2 - 1))) *
            ((1 - t) * (1 - t ^ (p - 1))) ^ 2) :=
        mul_le_mul_of_nonneg_left hcond (sq_nonneg _)
    _ = (p : ℝ) * Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ k) ^ 2 - 1))) *
          (((1 - t) * (1 - t ^ (p - 1))) ^ 2 *
            ((∑ i ∈ Finset.range p, t ^ i) *
              ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2) := by ring
    _ ≤ (p : ℝ) * Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ k) ^ 2 - 1))) * 1 :=
        mul_le_mul_of_nonneg_left g4 hθ0
    _ = _ := mul_one _

end RealParameters

/-! ### Parameters for every prime -/

section Parameters

/-- For `h ≥ P > 1` and `6δ² ≤ ε (P² - 1)`, `exp(-6δ²/(h²-1)) ≥ 1 - ε`. -/
theorem one_sub_le_exp_rate {h P δ ε : ℝ} (hP : 1 < P) (hPh : P ≤ h)
    (hε : 6 * δ ^ 2 ≤ ε * (P ^ 2 - 1)) :
    1 - ε ≤ Real.exp (-(6 * δ ^ 2 / (h ^ 2 - 1))) := by
  have h1 : 0 < P ^ 2 - 1 := by nlinarith
  have h2 : P ^ 2 - 1 ≤ h ^ 2 - 1 := by nlinarith
  have h3 : 0 < h ^ 2 - 1 := lt_of_lt_of_le h1 h2
  have hδ : 0 ≤ 6 * δ ^ 2 := by positivity
  have hε0 : 0 ≤ ε := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have h4 : 6 * δ ^ 2 / (h ^ 2 - 1) ≤ ε := by
    rw [div_le_iff₀ h3]
    nlinarith
  have h5 := Real.add_one_le_exp (-(6 * δ ^ 2 / (h ^ 2 - 1)))
  linarith

/-- The geometric condition for `p = 2` with `δ = 1/25` and `t = (22/25)^25`. -/
theorem geom_condition_two {h : ℝ} (hh : 2 ≤ h) :
    (((22 : ℝ) / 25) ^ 25) ^ (-(4 * (1 / 25 : ℝ))) ≤
      2 * Real.exp (-(6 * (1 / 25 : ℝ) ^ 2 / (h ^ 2 - 1))) *
        ((1 - ((22 : ℝ) / 25) ^ 25) * (1 - (((22 : ℝ) / 25) ^ 25) ^ (2 - 1))) ^ 2 := by
  have e : (((22 : ℝ) / 25) ^ 25) ^ (-(4 * (1 / 25 : ℝ))) = (25 / 22) ^ 4 := by
    have h1 : ((22 : ℝ) / 25) ^ 25 = ((22 : ℝ) / 25) ^ ((25 : ℕ) : ℝ) :=
      (Real.rpow_natCast _ _).symm
    have h2 : ((25 : ℕ) : ℝ) * (-(4 * (1 / 25 : ℝ))) = -((4 : ℕ) : ℝ) := by norm_num
    rw [h1, ← Real.rpow_mul (by norm_num), h2, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hθ := one_sub_le_exp_rate (h := h) (P := 2) (δ := 1 / 25) (ε := 2 / 625)
    (by norm_num) hh (by norm_num)
  rw [e]
  have hnum : ((25 : ℝ) / 22) ^ 4 ≤ 2 * (1 - 2 / 625) *
      ((1 - ((22 : ℝ) / 25) ^ 25) * (1 - (((22 : ℝ) / 25) ^ 25) ^ (2 - 1))) ^ 2 := by
    norm_num
  refine hnum.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hθ zero_le_two) (sq_nonneg _))

/-- The geometric condition for `p = 3` with `δ = 1/20` and `t = 1/32`. -/
theorem geom_condition_three {h : ℝ} (hh : 3 ≤ h) :
    (((1 : ℝ) / 2) ^ 5) ^ (-(4 * (1 / 20 : ℝ))) ≤
      3 * Real.exp (-(6 * (1 / 20 : ℝ) ^ 2 / (h ^ 2 - 1))) *
        ((1 - ((1 : ℝ) / 2) ^ 5) * (1 - (((1 : ℝ) / 2) ^ 5) ^ (3 - 1))) ^ 2 := by
  have e : (((1 : ℝ) / 2) ^ 5) ^ (-(4 * (1 / 20 : ℝ))) = 2 := by
    have h1 : ((1 : ℝ) / 2) ^ 5 = ((1 : ℝ) / 2) ^ ((5 : ℕ) : ℝ) :=
      (Real.rpow_natCast _ _).symm
    have h2 : ((5 : ℕ) : ℝ) * (-(4 * (1 / 20 : ℝ))) = -1 := by norm_num
    rw [h1, ← Real.rpow_mul (by norm_num), h2, Real.rpow_neg_one]
    norm_num
  have hθ := one_sub_le_exp_rate (h := h) (P := 3) (δ := 1 / 20) (ε := 3 / 1600)
    (by norm_num) hh (by norm_num)
  rw [e]
  have hnum : (2 : ℝ) ≤ 3 * (1 - 3 / 1600) *
      ((1 - ((1 : ℝ) / 2) ^ 5) * (1 - (((1 : ℝ) / 2) ^ 5) ^ (3 - 1))) ^ 2 := by
    norm_num
  refine hnum.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hθ zero_le_three) (sq_nonneg _))

theorem exp_le_of_eighth : Real.exp (24 / 35) ≤ 41 / 20 := by
  have h1 : Real.exp (24 / 35) = Real.exp (3 / 35) ^ 8 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have h2 : Real.exp (3 / 35) ≤ 35 / 32 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 3 / 35) (by norm_num) (by norm_num)
    norm_num at this
    exact this
  rw [h1]
  calc Real.exp (3 / 35) ^ 8 ≤ (35 / 32) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le h2 8
    _ ≤ 41 / 20 := by norm_num

/-- The geometric condition for `p ≥ 5` with `δ = √p/35` and `t = √p/(√p + 6)`. Here `s`
stands for `√p`. -/
theorem geom_condition_large {p : ℕ} (hp5 : 5 ≤ p) {s h : ℝ} (hs0 : 0 ≤ s)
    (hs : s ^ 2 = p) (hh : (p : ℝ) ≤ h) :
    (s / (s + 6)) ^ (-(4 * (s / 35))) ≤
      (p : ℝ) * Real.exp (-(6 * (s / 35) ^ 2 / (h ^ 2 - 1))) *
        ((1 - s / (s + 6)) * (1 - (s / (s + 6)) ^ (p - 1))) ^ 2 := by
  have hp5' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hs2 : 11 / 5 ≤ s := by
    by_contra hlt
    push_neg at hlt
    nlinarith
  have hspos : 0 < s := by linarith
  have ht0 : 0 < s / (s + 6) := div_pos hspos (by linarith)
  -- the power of t
  have hinv : (s / (s + 6))⁻¹ = 1 + 6 / s := by
    field_simp
  have h1 : (s / (s + 6)) ^ (-(4 * (s / 35))) ≤ Real.exp (24 / 35) := by
    rw [Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le, hinv]
    have hle : 1 + 6 / s ≤ Real.exp (6 / s) := by
      have := Real.add_one_le_exp (6 / s)
      linarith
    have h0 : (0 : ℝ) ≤ 1 + 6 / s := by positivity
    calc (1 + 6 / s) ^ (4 * (s / 35)) ≤ Real.exp (6 / s) ^ (4 * (s / 35)) :=
          Real.rpow_le_rpow h0 hle (by positivity)
      _ = Real.exp (24 / 35) := by
          rw [← Real.exp_mul]
          congr 1
          field_simp
          norm_num
  -- the factor from the foreign suffix
  have h2 : (s / (s + 6)) ^ (p - 1) ≤ 1 / 11 := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 6 / s by
      have : (0 : ℝ) ≤ 6 / s := by positivity
      linarith) (p - 1)
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h11 : (11 : ℝ) ≤ (1 + 6 / s) ^ (p - 1) := by
      refine le_trans ?_ hb
      rw [hcast, ← hs]
      have : 10 ≤ (s ^ 2 - 1) * (6 / s) := by
        rw [mul_div_assoc', le_div_iff₀ hspos]
        nlinarith
      linarith
    have e : s / (s + 6) = (1 + 6 / s)⁻¹ := by rw [← hinv, inv_inv]
    rw [e, inv_pow, one_div]
    exact inv_anti₀ (by norm_num) h11
  have h3 : 1 - s / (s + 6) = 6 / (s + 6) := by
    field_simp
    ring
  have hθ := one_sub_le_exp_rate (h := h) (P := p) (δ := s / 35) (ε := 1 / 980)
    (by linarith) hh (by
      rw [div_pow, hs]
      nlinarith)
  have hfin : (41 : ℝ) / 20 ≤ (p : ℝ) * (1 - 1 / 980) * (6 / (s + 6) * (10 / 11)) ^ 2 := by
    rw [← hs, div_mul_div_comm, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (s - 11 / 5)]
  have hG : 6 / (s + 6) * (10 / 11) ≤ (1 - s / (s + 6)) * (1 - (s / (s + 6)) ^ (p - 1)) := by
    rw [h3]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hG0 : (0 : ℝ) ≤ 6 / (s + 6) * (10 / 11) := by positivity
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  calc (s / (s + 6)) ^ (-(4 * (s / 35))) ≤ Real.exp (24 / 35) := h1
    _ ≤ 41 / 20 := exp_le_of_eighth
    _ ≤ (p : ℝ) * (1 - 1 / 980) * (6 / (s + 6) * (10 / 11)) ^ 2 := hfin
    _ ≤ (p : ℝ) * Real.exp (-(6 * (s / 35) ^ 2 / (h ^ 2 - 1))) *
          ((1 - s / (s + 6)) * (1 - (s / (s + 6)) ^ (p - 1))) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hθ hp0) (pow_le_pow_left₀ hG0 hG 2)
          (sq_nonneg _) (mul_nonneg hp0 (Real.exp_pos _).le)

end Parameters

/-! ### The bound for every prime power -/

section Uniform

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

/-- **Exponential bound for every prime power.** Let `p` be prime, `q = p^(k+1)` and
`h = p^k`. Let `i₀, i₁, i₂, i₃ ∈ Z_q` with `i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo `p`. If
`A ⊆ Z_q^n` contains no four points `x + i₀ d`, `x + i₁ d`, `x + i₂ d`, `x + i₃ d` with `d`
nonzero modulo `p` in some coordinate, then

  `|A| ≤ exp(-3p / (625 (h² - 1)))^n · q^n`.

For `k = 0` the quotient is zero in Lean and the bound is `|A| ≤ q^n`. -/
theorem card_le_uniform (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(3 * p / (625 * (((p : ℝ) ^ k) ^ 2 - 1)))) ^ Fintype.card C *
      ((p : ℝ) ^ (k + 1)) ^ Fintype.card C := by
  have hp := (Fact.out : p.Prime)
  have hq0 : (0 : ℝ) ≤ ((p : ℝ) ^ (k + 1)) ^ Fintype.card C :=
    pow_nonneg (pow_nonneg (Nat.cast_nonneg p) _) _
  rcases Nat.eq_zero_or_pos k with hk | hk
  · -- the trivial bound
    subst hk
    have hc : A.card ≤ (p ^ (0 + 1)) ^ Fintype.card C := by
      have h := Finset.card_le_univ A
      rwa [Fintype.card_fun, ZMod.card] at h
    have hc' : (A.card : ℝ) ≤ ((p : ℝ) ^ (0 + 1)) ^ Fintype.card C := by exact_mod_cast hc
    simpa using hc'
  · have hph : (p : ℝ) ≤ (p : ℝ) ^ k :=
      le_self_pow₀ (by exact_mod_cast hp.one_le) (by omega)
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hden : 0 < ((p : ℝ) ^ k) ^ 2 - 1 := by nlinarith
    -- it suffices to reach a rate `6δ²/(h²-1)` with `6δ² ≥ 3p/625`
    have hmono : ∀ δ : ℝ, 3 * (p : ℝ) / 625 ≤ 6 * δ ^ 2 →
        (A.card : ℝ) ≤ Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ k) ^ 2 - 1))) ^ Fintype.card C *
          ((p : ℝ) ^ (k + 1)) ^ Fintype.card C →
        (A.card : ℝ) ≤ Real.exp (-(3 * p / (625 * (((p : ℝ) ^ k) ^ 2 - 1)))) ^
          Fintype.card C * ((p : ℝ) ^ (k + 1)) ^ Fintype.card C := by
      intro δ hδ hcard
      refine hcard.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) _) hq0)
      rw [neg_le_neg_iff, ← div_div]
      exact div_le_div_of_nonneg_right hδ hden.le
    by_cases hp2 : p = 2
    · subst hp2
      refine hmono (1 / 25) (by norm_num) ?_
      refine card_le_of_geom_condition i₀ i₁ i₂ i₃ h01 h02 h13 A hA (1 / 25)
        (((22 : ℝ) / 25) ^ 25) (by norm_num) (by norm_num) (by norm_num) ?_
      have := geom_condition_two (h := ((2 : ℕ) : ℝ) ^ k) hph
      simpa using this
    by_cases hp3 : p = 3
    · subst hp3
      refine hmono (1 / 20) (by norm_num) ?_
      refine card_le_of_geom_condition i₀ i₁ i₂ i₃ h01 h02 h13 A hA (1 / 20)
        (((1 : ℝ) / 2) ^ 5) (by norm_num) (by norm_num) (by norm_num) ?_
      have := geom_condition_three (h := ((3 : ℕ) : ℝ) ^ k) hph
      simpa using this
    · have hp5 : 5 ≤ p := hp.five_le_of_ne_two_of_ne_three hp2 hp3
      have hs0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
      have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
      have hspos : 0 < Real.sqrt p := Real.sqrt_pos.2 (by linarith)
      refine hmono (Real.sqrt p / 35) (by rw [div_pow, hs]; linarith) ?_
      refine card_le_of_geom_condition i₀ i₁ i₂ i₃ h01 h02 h13 A hA (Real.sqrt p / 35)
        (Real.sqrt p / (Real.sqrt p + 6)) (by positivity) (by positivity) ?_ ?_
      · rw [div_lt_one (by linarith)]
        linarith
      · exact geom_condition_large hp5 hs0 hs hph

/-- **The bound for steps of full order.** Let `p` be prime, `q = p^(k+1)`, `h = p^k`, and let
`i₀, i₁, i₂, i₃ ∈ Z_q` with `i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo `p`. If `A ⊆ Z_q^n`
contains no four points `x + i₀ d`, `x + i₁ d`, `x + i₂ d`, `x + i₃ d` whose step `d` has
additive order `q`, then `|A| ≤ exp(-3p / (625 (h² - 1)))^n · q^n`. -/
theorem card_le_full_order (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1)), addOrderOf d = p ^ (k + 1) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(3 * p / (625 * (((p : ℝ) ^ k) ^ 2 - 1)))) ^ Fintype.card C *
      ((p : ℝ) ^ (k + 1)) ^ Fintype.card C :=
  card_le_uniform i₀ i₁ i₂ i₃ h01 h02 h13 A fun x d hd =>
    hA x d ((addOrderOf_eq_prime_pow_iff d).2 hd)

/-- **Density form.** Under the hypotheses of `card_le_full_order`,
`|A| / q^n ≤ exp(-3pn / (625 (h² - 1)))`. -/
theorem density_le_full_order (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1)), addOrderOf d = p ^ (k + 1) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    (A.card : ℝ) / ((p : ℝ) ^ (k + 1)) ^ Fintype.card C ≤
      Real.exp (-(Fintype.card C * (3 * p / (625 * (((p : ℝ) ^ k) ^ 2 - 1))))) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := card_le_full_order i₀ i₁ i₂ i₃ h01 h02 h13 A hA
  rw [div_le_iff₀ (pow_pos (pow_pos hp0 _) _), ← mul_neg, Real.exp_nat_mul]
  exact h

end Uniform

end FullOrder

#print axioms FullOrder.highMonomials_card_le_exp
#print axioms FullOrder.rank_term_le
#print axioms FullOrder.card_le_real_param
#print axioms FullOrder.card_le_of_rank_inequalities
#print axioms FullOrder.card_le_of_rank_condition
#print axioms FullOrder.card_le_of_rank_condition_trim
#print axioms FullOrder.card_le_of_geom_condition
#print axioms FullOrder.geom_condition_two
#print axioms FullOrder.geom_condition_three
#print axioms FullOrder.geom_condition_large
#print axioms FullOrder.card_le_uniform
#print axioms FullOrder.card_le_full_order
#print axioms FullOrder.density_le_full_order
