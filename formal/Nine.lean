import ThreeClasses
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Positivity

/-!
# Proposition 3 for the consecutive pattern modulo nine

This file specialises the matching argument to an actual fibre in (Z/3)^n.
It also checks the passage from the three dimension budgets to the factor
five and the power argument removing that factor. The expansion, filtration
budgets, tensorisation identities and induction remain in the paper.
-/

namespace FullOrder.ThreeClasses.Nine

open Module
abbrev Word (n : ℕ) := Fin n → ZMod 3
variable {n : ℕ} (B : Finset (Word n))

/-- The three pairwise gaps are nonzero precisely when the step
has a nonzero residue. -/
theorem distinct_gaps (d : Fin n → ZMod 9) :
    (d ≠ 0 ∧ (2:ℕ) • d ≠ 0 ∧ (3:ℕ) • d ≠ 0) ↔
    ∃ i, (d i).val % 3 ≠ 0 := by
  have one : ∀ t : ZMod 9, (3:ℕ) • t ≠ 0 ↔ t.val % 3 ≠ 0 := by decide
  have two : ∀ t : ZMod 9, t.val % 3 ≠ 0 → t ≠ 0 ∧ (2:ℕ) • t ≠ 0 := by decide
  constructor
  · rintro ⟨_,_,h⟩
    by_contra! hz
    apply h
    funext i
    change (3:ℕ) • d i = 0
    by_contra h3
    exact (one _ |>.mp h3) (hz i)
  · rintro ⟨i,h⟩
    exact ⟨fun eq => (two _ h).1 (congrFun eq i),
      fun eq => (two _ h).2 (congrFun eq i),
      fun eq => (one _).mpr h (congrFun eq i)⟩

def lift (r w : Word n) : Fin n → ZMod 9 :=
  fun i => ((r i).val : ZMod 9) + 3 * ((w i).val : ZMod 9)

/-- Addition in the suffix is taken modulo three even across the wrap. -/
theorem same_fibre (r w z : Word n) :
    let x := lift r w
    let d := lift r z - x
    x + (2:ℕ) • d = lift r ((2:ZMod 3) • z - w) ∧
    x + (3:ℕ) • d = lift r w := by
  let L (a b : ZMod 3) : ZMod 9 := (a.val : ZMod 9) + 3 * b.val
  have h : ∀ a b c, L a b + (2:ℕ) • (L a c - L a b) = L a (2*c-b) ∧
    L a b + (3:ℕ) • (L a c - L a b) = L a b := by unfold L; decide
  constructor
  · funext i
    exact (h (r i) (w i) (z i)).1
  · funext i
    exact (h (r i) (w i) (z i)).2

/-- The second suffix z determines the third, and the last suffix equals w.
Keep zero steps in this count. -/
abbrev Hits := {p : B × B // (2 : ZMod 3) • (p.2 : Word n) - (p.1 : Word n) ∈ B}

def output (p : Hits B) : B × B := (⟨_,p.property⟩,p.val.1)

theorem output_injective : Function.Injective (output B) := by
  intro p q he
  have h1 : p.val.1 = q.val.1 := congrArg Prod.snd he
  have h2 : (2 : ZMod 3) • (p.val.2 : Word n) - (p.val.1 : Word n) =
      (2 : ZMod 3) • (q.val.2 : Word n) - (q.val.1 : Word n) :=
    congrArg (fun t : B × B => (t.1 : Word n)) he
  rw [h1] at h2
  apply Subtype.ext
  apply Prod.ext h1
  apply Subtype.ext
  exact (smul_right_injective (Word n) (show (2 : ZMod 3) ≠ 0 by decide))
    (sub_left_inj.mp h2)

/-- In an undetectable fibre the actual number of hits is bounded by the
size of the fibre times the sum of the four codimensions. -/
theorem count_hits (U V W : Submodule (ZMod 3) (B → ZMod 3))
    (hz : ∀ f ∈ U, ∀ F ∈ V, ∀ J ∈ W, ∀ g ∈ U,
      ∑ t : Hits B, f t.val.1 * F t.val.2 * (J (output B t).1 * g t.val.1) = 0) :
    Fintype.card (Hits B) ≤ B.card *
      (2*(B.card - finrank (ZMod 3) U) + (B.card - finrank (ZMod 3) V) +
         (B.card - finrank (ZMod 3) W)) := by
  have h := four_space_loss (fun t : Hits B => t.val) (output B)
    Subtype.val_injective (output_injective B) U V W hz
  rw [Fintype.card_coe] at h
  have dim (L : Submodule (ZMod 3) (B → ZMod 3)) :
      finrank (ZMod 3) L ≤ B.card := by
    simpa using L.finrank_le
  have hu := dim U
  have hv := dim V
  have hw := dim W
  set u := finrank (ZMod 3) U
  set v := finrank (ZMod 3) V
  set w := finrank (ZMod 3) W
  set b := B.card
  suffices Fintype.card (Hits B) + b*(2*u+v+w) ≤ 4*b^2 by
    have eq : b*(2*(b-u)+(b-v)+(b-w)) + b*(2*u+v+w) = 4*b^2 := by
      rw [← mul_add, show 2*(b-u)+(b-v)+(b-w)+(2*u+v+w) = 4*b by omega]
      ring
    exact Nat.le_of_add_le_add_right (this.trans_eq eq.symm)
  nlinarith only [h, Nat.mul_le_mul_right (b-u) hv, Nat.mul_le_mul_right (b-u) hw,
    Nat.sub_add_cancel hu, congrArg (fun t => t * (v+w+2*b)) (Nat.sub_add_cancel hu)]

/-- Normalise the two global losses by the suffix-space size. A detectable
residue costs at most one, and each of the two local losses costs at most e. -/
theorem average_bound {R : Type*} [Fintype R] (mu plus minus : R → ℝ)
    (S : Finset R) (e : ℝ) (he : 0 ≤ e)
    (hp : ∀ r, 0 ≤ plus r) (hm : ∀ r, 0 ≤ minus r)
    (hd : ∀ r ∈ S, mu r ≤ 1)
    (hu : ∀ r ∉ S, mu r ≤ 2*e + plus r + minus r)
    (hs : (S.card : ℝ) ≤ Fintype.card R * e)
    (hv : ∑ r, plus r ≤ Fintype.card R * e)
    (hw : ∑ r, minus r ≤ Fintype.card R * e) :
    ∑ r, mu r ≤ 5 * Fintype.card R * e := by
  classical
  have h : ∑ r, mu r ≤ ∑ r, ((if r ∈ S then (1:ℝ) else 0) +
      2*e + plus r + minus r) := by
    apply Finset.sum_le_sum
    intro r _
    by_cases hr : r ∈ S
    · rw [if_pos hr]
      linarith [hd r hr, hp r, hm r]
    · rw [if_neg hr, zero_add]
      exact hu r hr
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  linarith

/-- Apply the previous bound on all Cartesian powers once their normalised
counts and the exponential error have been identified as powers. -/
theorem remove_five {m e : ℝ} (he : 0 < e)
    (h : ∀ j : ℕ, 0 < j → m^j ≤ 5 * e^j) : m ≤ e := by
  by_contra! hlt
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (5:ℝ) ((one_lt_div he).mpr hlt)
  have hj' : j ≠ 0 := by intro h0; rw [h0,pow_zero] at hj; norm_num at hj
  rw [div_pow, lt_div_iff₀ (pow_pos he _)] at hj
  exact (h j (Nat.pos_of_ne_zero hj')).not_gt hj

end FullOrder.ThreeClasses.Nine

#print axioms FullOrder.ThreeClasses.Nine.distinct_gaps
#print axioms FullOrder.ThreeClasses.Nine.same_fibre
#print axioms FullOrder.ThreeClasses.Nine.output_injective
#print axioms FullOrder.ThreeClasses.Nine.count_hits
#print axioms FullOrder.ThreeClasses.Nine.average_bound
#print axioms FullOrder.ThreeClasses.Nine.remove_five
