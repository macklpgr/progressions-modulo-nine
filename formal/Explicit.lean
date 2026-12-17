/-
Explicit exponential bounds.

The number `E` of reduced suffix monomials of weight above `D` is bounded by a generating
function, in the same way as the count of Section 6. This replaces the quadratic tail estimate in
(1) of the paper by the exponential-moment bound it is derived from. With `D = ⌊a n / b⌋` the
two bounds combine into

  `|A| ≤ 2 (S(y) / y^a)^n p^n + ((φ ψ)^2 / s^c)^n h^n`

for any real `y ≥ 1` and `0 < s ≤ 1`. Cartesian powers remove the constant. Evaluating at
rational parameters gives the first bound of Theorem 2 of the paper for four consecutive terms
modulo 8, 16 and 32, with the exponents stated there.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Count
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace FullOrder

section Tail

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

omit [Fact p.Prime] in
/-- The generating function of the weights of the reduced suffix monomials. In one coordinate
the weight takes each value `0, …, h-1` once. -/
theorem sum_pow_wtOwn (x : ℝ) :
    ∑ e : Fin k × C → Fin p, x ^ wdeg (wtOwn p k C) (fun i => (e i : ℕ)) =
      (∑ i ∈ Finset.range (p ^ k), x ^ i) ^ Fintype.card C := by
  have h1 : ∀ e : Fin k × C → Fin p, x ^ wdeg (wtOwn p k C) (fun i => (e i : ℕ)) =
      ∏ i, x ^ (wtOwn p k C i * (e i : ℕ)) := by
    intro e
    unfold wdeg
    rw [Finset.prod_pow_eq_pow_sum]
  have h2 := Finset.prod_univ_sum (fun _ : Fin k × C => (Finset.univ : Finset (Fin p)))
    (fun i e => x ^ (wtOwn p k C i * (e : ℕ)))
  rw [Fintype.piFinset_univ] at h2
  have h3 : ∀ v : Fin k × C, ∑ e : Fin p, x ^ (wtOwn p k C v * (e : ℕ)) =
      ∑ e ∈ Finset.range p, (x ^ p ^ (v.1 : ℕ)) ^ e := by
    intro v
    rw [Fin.sum_univ_eq_sum_range (fun e => x ^ (wtOwn p k C v * e)) p]
    exact Finset.sum_congr rfl fun e _ => pow_mul x _ e
  rw [Finset.sum_congr rfl fun e _ => h1 e, ← h2, Finset.prod_congr rfl fun v _ => h3 v,
    Fintype.prod_prod_type]
  simp only [Finset.prod_const, Finset.card_univ]
  rw [Finset.prod_pow,
    Fin.prod_univ_eq_prod_range (fun j => ∑ e ∈ Finset.range p, (x ^ p ^ j) ^ e) k,
    prod_digit_geom]

omit [Fact p.Prime] in
/-- **Tail bound for `E`.** For `x ≥ 1`, the number of reduced suffix monomials of weight
above `D`, times `x^(D+1)`, is at most `(∑_{i<h} x^i)^n`. -/
theorem highMonomials_card_mul_pow_le (D : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    ((highMonomials p k C D).card : ℝ) * x ^ (D + 1) ≤
      (∑ i ∈ Finset.range (p ^ k), x ^ i) ^ Fintype.card C := by
  have hx0 : (0 : ℝ) ≤ x := le_trans zero_le_one hx
  rw [← sum_pow_wtOwn]
  calc ((highMonomials p k C D).card : ℝ) * x ^ (D + 1)
      = ∑ _e ∈ highMonomials p k C D, x ^ (D + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ highMonomials p k C D, x ^ wdeg (wtOwn p k C) (fun i => (e i : ℕ)) :=
        Finset.sum_le_sum fun e he => pow_le_pow_right₀ hx (Finset.mem_filter.1 he).2
    _ ≤ ∑ e : Fin k × C → Fin p, x ^ wdeg (wtOwn p k C) (fun i => (e i : ℕ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun e _ _ => pow_nonneg hx0 _

/-- **Parametric exponential bound.** Let `q = p^(k+1)`, `h = p^k`, and let the indices and
`A ⊆ Z_q^n` be as in `card_le_four_indices`. For natural numbers `a`, `b > 0` and reals
`y ≥ 1`, `0 < s ≤ 1`,

  `|A| ≤ 2 (S / y^a)^n p^n + ((φ ψ)^2 / s^c)^n h^n`,

where `S = ∑_{i<h} y^(b i)`, `c = 4a - 2b(h - 1)`, and `φ`, `ψ` are evaluated at `t = s^b`.
The proof takes `D = ⌊a n / b⌋`. -/
theorem card_le_param (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False)
    (a b : ℕ) (hb : 0 < b) (y s : ℝ) (hy : 1 ≤ y) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (A.card : ℝ) ≤
      2 * ((∑ i ∈ Finset.range (p ^ k), (y ^ b) ^ i) / y ^ a) ^ Fintype.card C *
          (p : ℝ) ^ Fintype.card C +
        (((∑ i ∈ Finset.range p, (s ^ b) ^ i) *
            ∑ i ∈ Finset.range (p ^ k), ((s ^ b) ^ (p - 1)) ^ i) ^ 2 /
          s ^ (4 * a - 2 * b * (p ^ k - 1))) ^ Fintype.card C *
          ((p : ℝ) ^ k) ^ Fintype.card C := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have hmain := card_le_four_indices_real i₀ i₁ i₂ i₃ h01 h02 h13 A hA
    (a * Fintype.card C / b) (s ^ b) (pow_pos hs0 b) (pow_le_one₀ hs0.le hs1)
  have hE := highMonomials_card_mul_pow_le (p := p) (k := k) (C := C)
    (a * Fintype.card C / b) (y ^ b) (one_le_pow₀ hy)
  -- the tail term
  have hexp : a * Fintype.card C ≤ b * (a * Fintype.card C / b + 1) :=
    (Nat.lt_mul_div_succ (a * Fintype.card C) hb).le
  have h1 : y ^ (a * Fintype.card C) ≤ (y ^ b) ^ (a * Fintype.card C / b + 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hy hexp
  have hE' : ((highMonomials p k C (a * Fintype.card C / b)).card : ℝ) ≤
      ((∑ i ∈ Finset.range (p ^ k), (y ^ b) ^ i) / y ^ a) ^ Fintype.card C := by
    rw [div_pow, ← pow_mul, le_div_iff₀ (pow_pos hy0 _)]
    exact le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) hE
  -- the rank term
  have hT : b * (4 * (a * Fintype.card C / b) - 2 * (Fintype.card C * (p ^ k - 1))) ≤
      (4 * a - 2 * b * (p ^ k - 1)) * Fintype.card C := by
    have hbD : b * (a * Fintype.card C / b) ≤ a * Fintype.card C := Nat.mul_div_le _ _
    have e1 : b * (4 * (a * Fintype.card C / b) - 2 * (Fintype.card C * (p ^ k - 1))) =
        4 * (b * (a * Fintype.card C / b)) - 2 * (b * (Fintype.card C * (p ^ k - 1))) := by
      rw [Nat.mul_sub]
      congr 1 <;> ring
    have e2 : (4 * a - 2 * b * (p ^ k - 1)) * Fintype.card C =
        4 * (a * Fintype.card C) - 2 * (b * (Fintype.card C * (p ^ k - 1))) := by
      rw [Nat.sub_mul]
      congr 1 <;> ring
    rw [e1, e2]
    omega
  have h2 : s ^ ((4 * a - 2 * b * (p ^ k - 1)) * Fintype.card C) ≤
      (s ^ b) ^ (4 * (a * Fintype.card C / b) - 2 * (Fintype.card C * (p ^ k - 1))) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hs0.le hs1 hT
  have hR : (((∑ i ∈ Finset.range p, (s ^ b) ^ i) *
        ∑ i ∈ Finset.range (p ^ k), ((s ^ b) ^ (p - 1)) ^ i) ^ Fintype.card C) ^ 2 /
        (s ^ b) ^ (4 * (a * Fintype.card C / b) - 2 * (Fintype.card C * (p ^ k - 1))) ≤
      (((∑ i ∈ Finset.range p, (s ^ b) ^ i) *
        ∑ i ∈ Finset.range (p ^ k), ((s ^ b) ^ (p - 1)) ^ i) ^ 2 /
        s ^ (4 * a - 2 * b * (p ^ k - 1))) ^ Fintype.card C := by
    have e : (((∑ i ∈ Finset.range p, (s ^ b) ^ i) *
        ∑ i ∈ Finset.range (p ^ k), ((s ^ b) ^ (p - 1)) ^ i) ^ 2 /
        s ^ (4 * a - 2 * b * (p ^ k - 1))) ^ Fintype.card C =
        (((∑ i ∈ Finset.range p, (s ^ b) ^ i) *
          ∑ i ∈ Finset.range (p ^ k), ((s ^ b) ^ (p - 1)) ^ i) ^ Fintype.card C) ^ 2 /
          s ^ ((4 * a - 2 * b * (p ^ k - 1)) * Fintype.card C) := by
      rw [div_pow, pow_mul s, pow_right_comm]
    rw [e]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hs0 _) h2
  have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ Fintype.card C := pow_nonneg (Nat.cast_nonneg p) _
  have hpk0 : (0 : ℝ) ≤ ((p : ℝ) ^ k) ^ Fintype.card C :=
    pow_nonneg (pow_nonneg (Nat.cast_nonneg p) _) _
  exact hmain.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE' zero_le_two) hp0)
    (mul_le_mul_of_nonneg_right hR hpk0))

/-- If the two bases of `card_le_param` are at most `h θ` and `p θ`, then
`|A| ≤ 3 θ^n q^n`. -/
theorem card_le_of_bases (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False)
    (a b : ℕ) (hb : 0 < b) (y s θ : ℝ) (hy : 1 ≤ y) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (htail : (∑ i ∈ Finset.range (p ^ k), (y ^ b) ^ i) / y ^ a ≤ (p : ℝ) ^ k * θ)
    (hrank : ((∑ i ∈ Finset.range p, (s ^ b) ^ i) *
        ∑ i ∈ Finset.range (p ^ k), ((s ^ b) ^ (p - 1)) ^ i) ^ 2 /
        s ^ (4 * a - 2 * b * (p ^ k - 1)) ≤ (p : ℝ) * θ) :
    (A.card : ℝ) ≤ 3 * θ ^ Fintype.card C * ((p : ℝ) ^ (k + 1)) ^ Fintype.card C := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have h := card_le_param i₀ i₁ i₂ i₃ h01 h02 h13 A hA a b hb y s hy hs0 hs1
  have hS0 : 0 ≤ (∑ i ∈ Finset.range (p ^ k), (y ^ b) ^ i) / y ^ a :=
    div_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (pow_nonneg hy0.le _) _)
      (pow_nonneg hy0.le _)
  have hR0 : 0 ≤ ((∑ i ∈ Finset.range p, (s ^ b) ^ i) *
      ∑ i ∈ Finset.range (p ^ k), ((s ^ b) ^ (p - 1)) ^ i) ^ 2 /
      s ^ (4 * a - 2 * b * (p ^ k - 1)) :=
    div_nonneg (sq_nonneg _) (pow_nonneg hs0.le _)
  have h1 := pow_le_pow_left₀ hS0 htail (Fintype.card C)
  have h2 := pow_le_pow_left₀ hR0 hrank (Fintype.card C)
  have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ Fintype.card C := pow_nonneg (Nat.cast_nonneg p) _
  have hpk0 : (0 : ℝ) ≤ ((p : ℝ) ^ k) ^ Fintype.card C :=
    pow_nonneg (pow_nonneg (Nat.cast_nonneg p) _) _
  calc (A.card : ℝ) ≤ _ := h
    _ ≤ 2 * ((p : ℝ) ^ k * θ) ^ Fintype.card C * (p : ℝ) ^ Fintype.card C +
        ((p : ℝ) * θ) ^ Fintype.card C * ((p : ℝ) ^ k) ^ Fintype.card C :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) hp0)
        (mul_le_mul_of_nonneg_right h2 hpk0)
    _ = 3 * θ ^ Fintype.card C * ((p : ℝ) ^ (k + 1)) ^ Fintype.card C := by
      rw [mul_pow, mul_pow, pow_succ, mul_pow]
      ring

end Tail

/-! ### Removing the constant by Cartesian powers (Section 6) -/

section PowerTrick

/-- If `x^m ≤ K y^m` for every `m`, then `x ≤ y`. -/
theorem le_of_forall_pow_le_mul {x y K : ℝ} (hy : 0 ≤ y)
    (h : ∀ m : ℕ, x ^ m ≤ K * y ^ m) : x ≤ y := by
  by_contra hlt
  push_neg at hlt
  rcases eq_or_lt_of_le hy with hy0 | hy0
  · have h1 := h 1
    rw [← hy0] at h1
    simp at h1
    linarith
  · have hr : 0 < x / y - 1 := by
      rw [sub_pos, one_lt_div hy0]
      exact hlt
    obtain ⟨m, hm⟩ := exists_nat_gt (K / (x / y - 1))
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ x / y - 1 by linarith) m
    rw [add_sub_cancel] at h1
    have h2 : (x / y) ^ m ≤ K := by
      rw [div_pow, div_le_iff₀ (pow_pos hy0 m)]
      exact h m
    have h3 : K < m * (x / y - 1) := by rwa [div_lt_iff₀ hr] at hm
    linarith

variable {C : Type*} {Z : Type*}

/-- The Cartesian power `A^m`, as a set of vectors with coordinates in `m` blocks. -/
def blockPower (m : ℕ) (A : Finset (C → Z)) : Finset (Fin m × C → Z) :=
  (Fintype.piFinset fun _ : Fin m => A).map (Equiv.curry (Fin m) C Z).symm.toEmbedding

theorem card_blockPower (m : ℕ) (A : Finset (C → Z)) : (blockPower m A).card = A.card ^ m := by
  unfold blockPower
  rw [Finset.card_map, Fintype.card_piFinset]
  simp

theorem mem_blockPower {m : ℕ} {A : Finset (C → Z)} {f : Fin m × C → Z} :
    f ∈ blockPower m A ↔ ∀ j, (fun c => f (j, c)) ∈ A := by
  unfold blockPower
  rw [Finset.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩ j
    exact Fintype.mem_piFinset.1 hg j
  · intro h
    exact ⟨fun j c => f (j, c), Fintype.mem_piFinset.2 h, by funext ⟨j, c⟩; rfl⟩

variable {p : ℕ} [Fact p.Prime] {k : ℕ} [Fintype C] [DecidableEq C]

/-- **Exponential bound without a constant.** Under the hypotheses of `card_le_of_bases`,
`|A| ≤ θ^n q^n`. A Cartesian power of `A` has no forbidden four points either, because a
primitive step is nonzero modulo `p` in some block. -/
theorem card_le_of_bases_sharp (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False)
    (a b : ℕ) (hb : 0 < b) (y s θ : ℝ) (hy : 1 ≤ y) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (htail : (∑ i ∈ Finset.range (p ^ k), (y ^ b) ^ i) / y ^ a ≤ (p : ℝ) ^ k * θ)
    (hrank : ((∑ i ∈ Finset.range p, (s ^ b) ^ i) *
        ∑ i ∈ Finset.range (p ^ k), ((s ^ b) ^ (p - 1)) ^ i) ^ 2 /
        s ^ (4 * a - 2 * b * (p ^ k - 1)) ≤ (p : ℝ) * θ) :
    (A.card : ℝ) ≤ θ ^ Fintype.card C * ((p : ℝ) ^ (k + 1)) ^ Fintype.card C := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hθ : 0 ≤ θ := by
    have h0 : 0 ≤ ((∑ i ∈ Finset.range p, (s ^ b) ^ i) *
        ∑ i ∈ Finset.range (p ^ k), ((s ^ b) ^ (p - 1)) ^ i) ^ 2 /
        s ^ (4 * a - 2 * b * (p ^ k - 1)) :=
      div_nonneg (sq_nonneg _) (pow_nonneg hs0.le _)
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg hp0 hneg
    linarith
  refine le_of_forall_pow_le_mul (K := 3)
    (mul_nonneg (pow_nonneg hθ _) (pow_nonneg (pow_nonneg hp0.le _) _)) fun m => ?_
  have hB := card_le_of_bases (C := Fin m × C) i₀ i₁ i₂ i₃ h01 h02 h13 (blockPower m A)
    (by
      intro x d hd h0 h1 h2 h3
      obtain ⟨⟨j, c⟩, hc⟩ := hd
      rw [mem_blockPower] at h0 h1 h2 h3
      exact hA (fun c => x (j, c)) (fun c => d (j, c)) ⟨c, hc⟩ (h0 j) (h1 j) (h2 j) (h3 j))
    a b hb y s θ hy hs0 hs1 htail hrank
  rw [card_blockPower, Fintype.card_prod, Fintype.card_fin] at hB
  push_cast at hB
  calc (A.card : ℝ) ^ m ≤ 3 * θ ^ (m * Fintype.card C) *
        ((p : ℝ) ^ (k + 1)) ^ (m * Fintype.card C) := hB
    _ = 3 * (θ ^ Fintype.card C * ((p : ℝ) ^ (k + 1)) ^ Fintype.card C) ^ m := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (Fintype.card C) m]
      ring

end PowerTrick

/-! ### Four consecutive terms with an odd step modulo 8, 16 and 32

These are the cases `q = 8, 16, 32` of the first bound of Theorem 2, with the exponent
`24 n / (625 (q^2 - 4))` stated there. -/

section Instances

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- **Theorem 2 for four consecutive terms modulo eight.** If `A ⊆ Z_8^n` contains no four
points `x, x + d, x + 2d, x + 3d` with `d` odd in some coordinate, then
`|A| ≤ exp(-2/3125)^n · 8^n`. -/
theorem card_le_mod_eight (A : Finset (C → ZMod (2 ^ (2 + 1))))
    (hA : ∀ x d : C → ZMod (2 ^ (2 + 1)), (∃ c, ¬ 2 ∣ (d c).val) →
      x ∈ A → x + d ∈ A → x + (2 : ZMod (2 ^ (2 + 1))) • d ∈ A →
      x + (3 : ZMod (2 ^ (2 + 1))) • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(2 / 3125)) ^ Fintype.card C * (8 : ℝ) ^ Fintype.card C := by
  have h := card_le_of_bases_sharp (p := 2) (k := 2) (C := C) 0 1 2 3 (by decide) (by decide)
    (by decide) A
    (fun x d hd h0 h1 h2 h3 => hA x d hd (by simpa using h0) (by simpa using h1) h2 h3)
    151 98 (by norm_num) (3001 / 3000) (30 / 31) (3123 / 3125) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have he : (3123 / 3125 : ℝ) ≤ Real.exp (-(2 / 3125)) := by
    have := Real.add_one_le_exp (-(2 / 3125 : ℝ))
    linarith
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3123 / 3125) he (Fintype.card C)
  norm_num at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right hpow (by positivity))

set_option exponentiation.threshold 400 in
/-- **Theorem 2 for four consecutive terms modulo sixteen**, with the exponent
`24 n / (625 · 252) = 2n / 13125`. -/
theorem card_le_mod_sixteen (A : Finset (C → ZMod (2 ^ (3 + 1))))
    (hA : ∀ x d : C → ZMod (2 ^ (3 + 1)), (∃ c, ¬ 2 ∣ (d c).val) →
      x ∈ A → x + d ∈ A → x + (2 : ZMod (2 ^ (3 + 1))) • d ∈ A →
      x + (3 : ZMod (2 ^ (3 + 1))) • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(2 / 13125)) ^ Fintype.card C * (16 : ℝ) ^ Fintype.card C := by
  have h := card_le_of_bases_sharp (p := 2) (k := 3) (C := C) 0 1 2 3 (by decide) (by decide)
    (by decide) A
    (fun x d hd h0 h1 h2 h3 => hA x d hd (by simpa using h0) (by simpa using h1) h2 h3)
    347 98 (by norm_num) (12601 / 12600) (30 / 31) (13123 / 13125) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have he : (13123 / 13125 : ℝ) ≤ Real.exp (-(2 / 13125)) := by
    have := Real.add_one_le_exp (-(2 / 13125 : ℝ))
    linarith
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13123 / 13125) he (Fintype.card C)
  norm_num at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right hpow (by positivity))

set_option exponentiation.threshold 800 in
/-- **Theorem 2 for four consecutive terms modulo thirty-two**, with the exponent
`24 n / (625 · 1020) = 2n / 53125`. -/
theorem card_le_mod_thirty_two (A : Finset (C → ZMod (2 ^ (4 + 1))))
    (hA : ∀ x d : C → ZMod (2 ^ (4 + 1)), (∃ c, ¬ 2 ∣ (d c).val) →
      x ∈ A → x + d ∈ A → x + (2 : ZMod (2 ^ (4 + 1))) • d ∈ A →
      x + (3 : ZMod (2 ^ (4 + 1))) • d ∈ A → False) :
    (A.card : ℝ) ≤ Real.exp (-(2 / 53125)) ^ Fintype.card C * (32 : ℝ) ^ Fintype.card C := by
  have h := card_le_of_bases_sharp (p := 2) (k := 4) (C := C) 0 1 2 3 (by decide) (by decide)
    (by decide) A
    (fun x d hd h0 h1 h2 h3 => hA x d hd (by simpa using h0) (by simpa using h1) h2 h3)
    739 98 (by norm_num) (50001 / 50000) (30 / 31) (53123 / 53125) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have he : (53123 / 53125 : ℝ) ≤ Real.exp (-(2 / 53125)) := by
    have := Real.add_one_le_exp (-(2 / 53125 : ℝ))
    linarith
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 53123 / 53125) he (Fintype.card C)
  norm_num at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right hpow (by positivity))

end Instances

end FullOrder

#print axioms FullOrder.highMonomials_card_mul_pow_le
#print axioms FullOrder.card_le_param
#print axioms FullOrder.card_le_of_bases
#print axioms FullOrder.le_of_forall_pow_le_mul
#print axioms FullOrder.card_blockPower
#print axioms FullOrder.card_le_of_bases_sharp
#print axioms FullOrder.card_le_mod_eight
#print axioms FullOrder.card_le_mod_sixteen
#print axioms FullOrder.card_le_mod_thirty_two
