/-
Weight and cost identities used in Sections 4, 5, 6 and 8 of the paper.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace FullOrder

/-! ### Section 5 -/

/-- The slack inequality (7). Adding the two weight bounds of Section 5 with `2D = W + 2δn`. -/
theorem slack_bound (W twoD S T U V p δn : ℝ) (hD : twoD = W + 2 * δn)
    (h1 : W ≤ twoD - S - p * V + U) (h2 : W ≤ twoD - T - p * U + V) :
    S + T + (p - 1) * (U + V) ≤ 4 * δn := by
  linarith

/-- Digits in layers below `j`, each at most `p - 1` and weighted `p^i`, supply at most
`p^j - 1` in total. Here `p = q + 1`. -/
theorem lower_layers_weight (q j : ℕ) :
    (∑ i ∈ Finset.range j, q * (q + 1) ^ i) + 1 = (q + 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, pow_succ, ← ih]; ring

/-- Hence a digit of weight `p^j` cannot be paid for by lower layers alone. -/
theorem lower_layers_weight_lt (q j : ℕ) :
    ∑ i ∈ Finset.range j, q * (q + 1) ^ i < (q + 1) ^ j := by
  have := lower_layers_weight q j
  omega

/-! ### Section 4 -/

/-- The variance sum in the tail bound (1). With `k = m - 1` layers and `h = p^k`,
`(p+1)(p-1) ∑_{j<k} p^{2j} = h^2 - 1`, so `(p-1)^2 ∑ p^{2j} = (p-1)(h^2-1)/(p+1)`. -/
theorem variance_sum (p : ℤ) (k : ℕ) :
    (p + 1) * (p - 1) * ∑ j ∈ Finset.range k, p ^ (2 * j) = (p ^ k) ^ 2 - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- For `p = 2`, `q = 8` and `h = 4` the rate `2(p+1)/(625(p-1)(h^2-1))` is `2/3125`. -/
theorem rate_eight : (2 * (2 + 1) : ℝ) / (625 * (2 - 1) * (4 ^ 2 - 1)) = 2 / 3125 := by norm_num

/-! ### Section 6 -/

/-- Counting by a generating function. For `0 < t ≤ 1`, the number of members of `S` of cost
at most `B` is at most `t^{-B} ∑ t^{cost}`. -/
theorem card_filter_mul_pow_le {ι : Type*} (S : Finset ι) (cost : ι → ℕ) (B : ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((S.filter fun x => cost x ≤ B).card : ℝ) * t ^ B ≤ ∑ x ∈ S, t ^ cost x := by
  classical
  calc ((S.filter fun x => cost x ≤ B).card : ℝ) * t ^ B
      = ∑ x ∈ S.filter (fun x => cost x ≤ B), t ^ B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S.filter (fun x => cost x ≤ B), t ^ cost x :=
        Finset.sum_le_sum fun x hx =>
          pow_le_pow_of_le_one ht0 ht1 (Finset.mem_filter.1 hx).2
    _ ≤ ∑ x ∈ S, t ^ cost x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x _ _ => pow_nonneg ht0 _

/-- `(1 - t) ∑_{i<n} t^i ≤ 1` for `0 ≤ t`. -/
theorem geom_bound (t : ℝ) (ht0 : 0 ≤ t) (n : ℕ) :
    (1 - t) * ∑ i ∈ Finset.range n, t ^ i ≤ 1 := by
  have h : (1 - t) * ∑ i ∈ Finset.range n, t ^ i = 1 - t ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [h]
  linarith [pow_nonneg ht0 n]

/-- The two geometric factors in the rank estimate. For `0 ≤ t ≤ 1` and `c ≥ 1`,
`(1-t)^2 (∑_{i<p} t^i)(∑_{i<h} t^{c i}) ≤ 1`. The paper uses `c = p - 1`. -/
theorem geom_factor_bound (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (c p h : ℕ) (hc : 1 ≤ c) :
    (1 - t) ^ 2 * ((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range h, t ^ (c * i)) ≤ 1 := by
  have h1 := geom_bound t ht0 p
  have hs0 : 0 ≤ t ^ c := pow_nonneg ht0 c
  have hs1 : t ^ c ≤ t := by
    calc t ^ c ≤ t ^ 1 := pow_le_pow_of_le_one ht0 ht1 hc
      _ = t := pow_one t
  have h2 := geom_bound (t ^ c) hs0 h
  have hsum : ∑ i ∈ Finset.range h, t ^ (c * i) = ∑ i ∈ Finset.range h, (t ^ c) ^ i :=
    Finset.sum_congr rfl fun i _ => pow_mul t c i
  have hA : 0 ≤ ∑ i ∈ Finset.range p, t ^ i := Finset.sum_nonneg fun i _ => pow_nonneg ht0 i
  have hB : 0 ≤ ∑ i ∈ Finset.range h, (t ^ c) ^ i :=
    Finset.sum_nonneg fun i _ => pow_nonneg hs0 i
  have h3 : (1 - t) * ∑ i ∈ Finset.range h, (t ^ c) ^ i ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hB) h2
  have h10 : 0 ≤ (1 - t) * ∑ i ∈ Finset.range p, t ^ i :=
    mul_nonneg (by linarith) hA
  have h30 : 0 ≤ (1 - t) * ∑ i ∈ Finset.range h, (t ^ c) ^ i :=
    mul_nonneg (by linarith) hB
  rw [hsum]
  calc (1 - t) ^ 2 * ((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range h, (t ^ c) ^ i)
      = ((1 - t) * ∑ i ∈ Finset.range p, t ^ i) *
          ((1 - t) * ∑ i ∈ Finset.range h, (t ^ c) ^ i) := by ring
    _ ≤ 1 * 1 := mul_le_mul h1 h3 h30 zero_le_one
    _ = 1 := one_mul 1

/-! ### Section 8 -/

/-- A looser version of the layer weights of Section 8 with `ℓ = l + 1` and `p = q + 1`, indexed from zero.
`W₁ = ℓ(p-1)` and `W_{j+1} = (1 + (2ℓ-1)(p-1)) W_j`. -/
def layerWeight (l q : ℕ) : ℕ → ℕ
  | 0 => (l + 1) * q
  | j + 1 => (1 + (2 * l + 1) * q) * layerWeight l q j

/-- **Cost of an output layer in Section 8.** The other first-layer variables cost at most
`(ℓ-1)(p-1)` and the lower suffix layers at most `(2ℓ-1)(p-1) ∑_{a<j} W_a`. The total is
exactly `W_j - (p-1)`. -/
theorem layer_cost_eq (l q j : ℕ) :
    l * q + (2 * l + 1) * q * (∑ a ∈ Finset.range j, layerWeight l q a) + q =
      layerWeight l q j := by
  induction j with
  | zero => simp [layerWeight]; ring
  | succ j ih =>
    rw [Finset.sum_range_succ, layerWeight]
    have : l * q + (2 * l + 1) * q * (∑ a ∈ Finset.range j, layerWeight l q a +
        layerWeight l q j) + q =
        (l * q + (2 * l + 1) * q * (∑ a ∈ Finset.range j, layerWeight l q a) + q) +
          (2 * l + 1) * q * layerWeight l q j := by ring
    rw [this, ih]; ring

/-- The degree inequality for these larger weights in Section 8. -/
theorem layer_cost_le (l q j : ℕ) :
    l * q + (2 * l + 1) * q * (∑ a ∈ Finset.range j, layerWeight l q a) ≤
      layerWeight l q j := by
  have := layer_cost_eq l q j
  omega

end FullOrder

#print axioms FullOrder.slack_bound
#print axioms FullOrder.lower_layers_weight_lt
#print axioms FullOrder.variance_sum
#print axioms FullOrder.rate_eight
#print axioms FullOrder.card_filter_mul_pow_le
#print axioms FullOrder.geom_factor_bound
#print axioms FullOrder.layer_cost_eq
#print axioms FullOrder.layer_cost_le
