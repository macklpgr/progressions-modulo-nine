/-
Steps of full order.

A vector `d ∈ Z_q^n` with `q = p^(k+1)` has additive order `q` exactly when some coordinate
of `d` is nonzero modulo `p`. The other files state their hypotheses in the second form. This
file proves the equivalence, so that the final theorems can be stated for steps of order `q`.

This file imports only Mathlib.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

namespace FullOrder

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {C : Type*}

/-- In `Z_q` with `q = p^(k+1)`, `p^k z = 0` exactly when `p` divides `z`. -/
theorem prime_pow_nsmul_eq_zero_iff (z : ZMod (p ^ (k + 1))) :
    p ^ k • z = 0 ↔ p ∣ z.val := by
  have h1 : ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * z =
      ((p ^ k * z.val : ℕ) : ZMod (p ^ (k + 1))) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  have h2 : ∀ m : ℕ, p ^ (k + 1) ∣ p ^ k * m ↔ p ∣ m := by
    intro m
    rw [pow_succ]
    exact Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : p.Prime).pos k)
  rw [nsmul_eq_mul, h1, ZMod.natCast_eq_zero_iff]
  exact h2 z.val

/-- **Primitive steps.** A vector in `Z_q^C`, `q = p^(k+1)`, has additive order `q` if and
only if one of its coordinates is not divisible by `p`. -/
theorem addOrderOf_eq_prime_pow_iff (d : C → ZMod (p ^ (k + 1))) :
    addOrderOf d = p ^ (k + 1) ↔ ∃ c, ¬ p ∣ (d c).val := by
  have hp := (Fact.out : p.Prime)
  have hfin : p ^ (k + 1) • d = 0 := by
    funext c
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  have hk : p ^ k • d = 0 ↔ ∀ c, p ∣ (d c).val := by
    rw [funext_iff]
    exact forall_congr' fun c => prime_pow_nsmul_eq_zero_iff (d c)
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero (hk.2 hne)
    rw [h] at hdvd
    have h1 := Nat.le_of_dvd (pow_pos hp.pos k) hdvd
    have h2 : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
    omega
  · rintro ⟨c, hc⟩
    exact addOrderOf_eq_prime_pow (fun h0 => hc (hk.1 h0 c)) hfin

end FullOrder

#print axioms FullOrder.prime_pow_nsmul_eq_zero_iff
#print axioms FullOrder.addOrderOf_eq_prime_pow_iff
