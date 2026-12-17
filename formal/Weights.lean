/-
The layer weights of Theorem 9 in their present form.

The paper now takes `W₁ = (ℓ-1)(p-1)` and `W_{j+1} = (1 + (2ℓ-1)(p-1)) W_j`, and the cost of a
shift in layer `j` is exactly `W_j`,

  `(ℓ-1)(p-1) + (2ℓ-1)(p-1) ∑_{1≤k<j} W_k = W_j`.

`Costs.lean` has the same recursion with the larger first weight `W₁ = ℓ(p-1)`, for which the
cost is `W_j - (p-1)`. This file proves the identity for the present weights. It is only the
arithmetic of the weights. Theorem 9 itself is not formalised.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Costs

namespace FullOrder

/-- The layer weights of Theorem 9 with `ℓ = l + 1` and `p = q + 1`, indexed from zero, so
that `shiftWeight l q j` is `W_{j+1}`. `W₁ = (ℓ-1)(p-1)` and
`W_{j+1} = (1 + (2ℓ-1)(p-1)) W_j`. -/
def shiftWeight (l q : ℕ) : ℕ → ℕ
  | 0 => l * q
  | j + 1 => (1 + (2 * l + 1) * q) * shiftWeight l q j

/-- **Cost of a shift (proof of Theorem 9).** The other residues cost `(ℓ-1)(p-1)` and the
lower suffix layers `(2ℓ-1)(p-1) ∑_{k<j} W_k`. The total is exactly `W_j`. -/
theorem shift_cost_eq (l q j : ℕ) :
    l * q + (2 * l + 1) * q * (∑ a ∈ Finset.range j, shiftWeight l q a) =
      shiftWeight l q j := by
  induction j with
  | zero => simp [shiftWeight]
  | succ j ih =>
    rw [Finset.sum_range_succ, shiftWeight, mul_add, ← add_assoc, ih]
    ring

/-- The weights in closed form, `W_{j+1} = (ℓ-1)(p-1) (1 + (2ℓ-1)(p-1))^j`. -/
theorem shiftWeight_eq (l q j : ℕ) :
    shiftWeight l q j = l * q * (1 + (2 * l + 1) * q) ^ j := by
  induction j with
  | zero => simp [shiftWeight]
  | succ j ih =>
    rw [shiftWeight, ih, pow_succ]
    ring

/-- The present weights are at most the larger ones of `Costs.lean`. -/
theorem shiftWeight_le_layerWeight (l q j : ℕ) : shiftWeight l q j ≤ layerWeight l q j := by
  induction j with
  | zero =>
    show l * q ≤ (l + 1) * q
    exact Nat.mul_le_mul_right q (Nat.le_succ l)
  | succ j ih =>
    show (1 + (2 * l + 1) * q) * shiftWeight l q j ≤
      (1 + (2 * l + 1) * q) * layerWeight l q j
    exact Nat.mul_le_mul_left _ ih

end FullOrder

#print axioms FullOrder.shift_cost_eq
#print axioms FullOrder.shiftWeight_eq
#print axioms FullOrder.shiftWeight_le_layerWeight
