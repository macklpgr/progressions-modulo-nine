/-
The rank and support arguments of Sections 4 and 5 of the paper.

* A matrix that is an identity and a sum of `|T|` rank-one terms has at most `|T|` rows.
* Separation of the contracted matrix into rank-one terms indexed by pairs of expansion
  indices, with the pairs whose suffix sums vanish discarded.
* The density split (6) of the paper.
* A polynomial of weighted degree below the full weight sums to zero over a finite field.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.Units
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Module

namespace FullOrder

variable {K : Type*} [Field K]

/-! ### Rank of an identity matrix written as a sum of rank-one terms -/

section RankOne

variable {R T : Type*} [Fintype R] [Fintype T]

/-- If the identity matrix on `R` is a sum of rank-one matrices `u τ ⊗ v τ` over `τ ∈ T`,
then `|R| ≤ |T|`. This is the inequality `rank M ≤ |T|` for `M` an identity matrix, proved
directly through an injective linear map. -/
theorem card_le_of_rank_one_sum (Mx : R → R → K) (u v : T → R → K)
    (hM : ∀ r s, Mx r s = ∑ τ, u τ r * v τ s)
    (hdiag : ∀ r, Mx r r = 1) (hoff : ∀ r s, r ≠ s → Mx r s = 0) :
    Fintype.card R ≤ Fintype.card T := by
  classical
  let ψ : (R → K) →ₗ[K] (T → K) :=
    { toFun := fun x τ => ∑ s, v τ s * x s
      map_add' := fun x y => by funext τ; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by funext τ; simp [Finset.mul_sum, mul_left_comm] }
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    funext r
    show x r = 0
    have h0 : ∀ τ, ∑ s, v τ s * x s = 0 := fun τ => congrFun hx τ
    have h1 : x r = ∑ s, Mx r s * x s := by
      rw [Finset.sum_eq_single r]
      · rw [hdiag, one_mul]
      · intro s _ hs; rw [hoff r s (Ne.symm hs), zero_mul]
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [h1]
    calc ∑ s, Mx r s * x s = ∑ s, ∑ τ, u τ r * (v τ s * x s) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hM, Finset.sum_mul]
          exact Finset.sum_congr rfl fun τ _ => by ring
      _ = ∑ τ, ∑ s, u τ r * (v τ s * x s) := Finset.sum_comm
      _ = 0 := by
          refine Finset.sum_eq_zero fun τ _ => ?_
          rw [← Finset.mul_sum, h0, mul_zero]
  have := LinearMap.finrank_le_finrank_of_injective hψ
  simpa using this

end RankOne

/-! ### Separating the two factors of the contracted matrix (Section 5) -/

section Separation

variable {R Ω I J : Type*} [Fintype R] [Fintype Ω] [Fintype I] [Fintype J]

/-- **Rank bound by surviving index pairs.** Write `F r s w z` for the first factor
`f_r(w) g_r(w')` and `G r s w z` for the second factor `f_s(z) g_s(z')`. Expand `F` in
functions `a σ s · b σ z` of the opposite input with coefficients `P σ r w`, and `G` in
functions `c τ r · d τ w` with coefficients `Q τ s z`. Each pair `(σ, τ)` contributes
`(c τ r · ∑_w P σ r w · d τ w) (a σ s · ∑_z Q τ s z · b σ z)`, of rank at most one. If the
contracted matrix is an identity, then `|R|` is at most the number of pairs for which neither
suffix sum vanishes identically. -/
theorem card_le_surviving_pairs
    (F G : R → R → Ω → Ω → K)
    (P : I → R → Ω → K) (a : I → R → K) (b : I → Ω → K)
    (hF : ∀ r s w z, F r s w z = ∑ σ, P σ r w * a σ s * b σ z)
    (Q : J → R → Ω → K) (c : J → R → K) (d : J → Ω → K)
    (hG : ∀ r s w z, G r s w z = ∑ τ, Q τ s z * c τ r * d τ w)
    (hdiag : ∀ r, ∑ w, ∑ z, F r r w z * G r r w z = 1)
    (hoff : ∀ r s, r ≠ s → ∑ w, ∑ z, F r s w z * G r s w z = 0)
    (Sv : Finset (I × J))
    (hSv : ∀ σ τ, (σ, τ) ∉ Sv →
      (∀ r, ∑ w, P σ r w * d τ w = 0) ∨ (∀ s, ∑ z, Q τ s z * b σ z = 0)) :
    Fintype.card R ≤ Sv.card := by
  classical
  -- the two one-residue functions attached to a pair
  let u : I × J → R → K := fun x r => c x.2 r * ∑ w, P x.1 r w * d x.2 w
  let v : I × J → R → K := fun x s => a x.1 s * ∑ z, Q x.2 s z * b x.1 z
  have hsep : ∀ r s, ∑ w, ∑ z, F r s w z * G r s w z = ∑ x : I × J, u x r * v x s := by
    intro r s
    have hA : ∑ w, ∑ z, F r s w z * G r s w z =
        ∑ w, ∑ z, ∑ σ, ∑ τ, (P σ r w * a σ s * b σ z) * (Q τ s z * c τ r * d τ w) := by
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
      rw [hF, hG, Finset.sum_mul_sum]
    have hB : ∑ w, ∑ z, ∑ σ, ∑ τ, (P σ r w * a σ s * b σ z) * (Q τ s z * c τ r * d τ w) =
        ∑ σ, ∑ τ, ∑ w, ∑ z, (P σ r w * a σ s * b σ z) * (Q τ s z * c τ r * d τ w) := by
      calc ∑ w, ∑ z, ∑ σ, ∑ τ, (P σ r w * a σ s * b σ z) * (Q τ s z * c τ r * d τ w)
          = ∑ w, ∑ σ, ∑ z, ∑ τ, (P σ r w * a σ s * b σ z) * (Q τ s z * c τ r * d τ w) :=
            Finset.sum_congr rfl fun w _ => Finset.sum_comm
        _ = ∑ σ, ∑ w, ∑ z, ∑ τ, (P σ r w * a σ s * b σ z) * (Q τ s z * c τ r * d τ w) :=
            Finset.sum_comm
        _ = ∑ σ, ∑ w, ∑ τ, ∑ z, (P σ r w * a σ s * b σ z) * (Q τ s z * c τ r * d τ w) :=
            Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun w _ => Finset.sum_comm
        _ = ∑ σ, ∑ τ, ∑ w, ∑ z, (P σ r w * a σ s * b σ z) * (Q τ s z * c τ r * d τ w) :=
            Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    have hC : ∀ σ τ, ∑ w, ∑ z, (P σ r w * a σ s * b σ z) * (Q τ s z * c τ r * d τ w) =
        u (σ, τ) r * v (σ, τ) s := by
      intro σ τ
      show _ = (c τ r * ∑ w, P σ r w * d τ w) * (a σ s * ∑ z, Q τ s z * b σ z)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => by ring
    rw [hA, hB, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => hC σ τ
  have hres : ∀ r s, ∑ x : I × J, u x r * v x s = ∑ x : Sv, u x.1 r * v x.1 s := by
    intro r s
    rw [Finset.sum_coe_sort Sv (fun x => u x r * v x s)]
    symm
    refine Finset.sum_subset (Finset.subset_univ Sv) fun x _ hx => ?_
    rcases hSv x.1 x.2 hx with h | h
    · show (c x.2 r * ∑ w, P x.1 r w * d x.2 w) * _ = 0
      rw [h r, mul_zero, zero_mul]
    · show _ * (a x.1 s * ∑ z, Q x.2 s z * b x.1 z) = 0
      rw [h s, mul_zero, mul_zero]
  have key := card_le_of_rank_one_sum (T := Sv)
    (fun r s => ∑ w, ∑ z, F r s w z * G r s w z) (fun x => u x.1) (fun x => v x.1)
    (fun r s => (hsep r s).trans (hres r s)) hdiag hoff
  simpa using key

end Separation

/-! ### The density split (6) -/

section Split

variable {R Ω : Type*} [Fintype R] [Fintype Ω] [DecidableEq R]

/-- Fibres with more than `2E` points are counted in full and all others contribute at most
`2E`. With `|R| = p^n`, `|Ω| = h^n` and the number of large fibres bounded by the rank this is
`ρ(A) ≤ 2E/h^n + rank(M)/p^n`. -/
theorem card_le_split (A : Finset (R × Ω)) (E : ℕ) :
    A.card ≤ Fintype.card R * (2 * E) +
      (Finset.univ.filter fun r => 2 * E < (A.filter fun x => x.1 = r).card).card *
        Fintype.card Ω := by
  classical
  have hfib : A.card = ∑ r : R, (A.filter fun x => x.1 = r).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have hle : ∀ r : R, (A.filter fun x => x.1 = r).card ≤
      2 * E + if 2 * E < (A.filter fun x => x.1 = r).card then Fintype.card Ω else 0 := by
    intro r
    split_ifs with h
    · have : (A.filter fun x => x.1 = r).card ≤ (Finset.univ : Finset Ω).card := by
        refine Finset.card_le_card_of_injOn Prod.snd (fun x _ => Finset.mem_univ _) ?_
        intro x hx y hy hxy
        have hx1 : x.1 = r := (Finset.mem_filter.1 hx).2
        have hy1 : y.1 = r := (Finset.mem_filter.1 hy).2
        exact Prod.ext (hx1.trans hy1.symm) hxy
      rw [Finset.card_univ] at this
      omega
    · omega
  rw [hfib]
  refine (Finset.sum_le_sum fun r _ => hle r).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

/-- The split combined with the rank bound. If the large fibres index an identity matrix
that is a sum of `|T|` rank-one terms, then `|A| ≤ 2E |R| + |T| |Ω|`. -/
theorem card_le_split_of_rank_one_sum {T : Type*} [Fintype T] (A : Finset (R × Ω)) (E : ℕ)
    (Mx : {r : R // 2 * E < (A.filter fun x => x.1 = r).card} →
      {r : R // 2 * E < (A.filter fun x => x.1 = r).card} → K)
    (u v : T → {r : R // 2 * E < (A.filter fun x => x.1 = r).card} → K)
    (hM : ∀ r s, Mx r s = ∑ τ, u τ r * v τ s)
    (hdiag : ∀ r, Mx r r = 1) (hoff : ∀ r s, r ≠ s → Mx r s = 0) :
    A.card ≤ Fintype.card R * (2 * E) + Fintype.card T * Fintype.card Ω := by
  classical
  have h1 := card_le_split A E
  have h2 := card_le_of_rank_one_sum Mx u v hM hdiag hoff
  rw [Fintype.card_subtype] at h2
  exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h2) _)

end Split

/-! ### Sums of monomials over a finite field -/

section Monomials

variable [Fintype K]

/-- Over a finite field with `q` elements, `∑ x^e = 0` when `e < q - 1`. Here `0^0 = 1`. -/
theorem sum_pow_eq_zero (e : ℕ) (he : e < Fintype.card K - 1) : ∑ x : K, x ^ e = 0 := by
  classical
  by_cases h0 : e = 0
  · subst h0
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact Nat.cast_card_eq_zero K
  · have hcard : e < Nat.card Kˣ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units]; exact he
    obtain ⟨g, hg⟩ := exists_pow_ne_one_of_isCyclic h0 hcard
    have hg0 : (g : K) ≠ 0 := g.ne_zero
    have hre : ∑ x : K, ((g : K) * x) ^ e = ∑ x : K, x ^ e :=
      Fintype.sum_equiv (Equiv.mulLeft₀ (g : K) hg0) (fun x => ((g : K) * x) ^ e)
        (fun x => x ^ e) (fun x => by simp)
    have hmul : ((g : K) ^ e - 1) * ∑ x : K, x ^ e = 0 := by
      rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_zero, ← hre]
      exact Finset.sum_congr rfl fun x _ => (mul_pow _ _ _).symm
    rcases mul_eq_zero.1 hmul with h | h
    · exfalso
      apply hg
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact sub_eq_zero.1 h
    · exact h

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- A monomial with some exponent below `q - 1` sums to zero over all points. -/
theorem sum_monomial_eq_zero (e : N → ℕ) (c : N) (hc : e c < Fintype.card K - 1) :
    ∑ x : N → K, ∏ i, x i ^ e i = 0 := by
  have h := Finset.prod_univ_sum (fun _ : N => (Finset.univ : Finset K)) (fun i x => x ^ e i)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact Finset.prod_eq_zero (Finset.mem_univ c) (sum_pow_eq_zero (e c) hc)

/-- **Full weight is needed for a nonzero sum.** Give variable `i` the weight `wt i`. A
combination of monomials each of weighted degree below `(q-1) ∑ wt`, the weight of the top
reduced monomial, sums to zero over all points. -/
theorem sum_eq_zero_of_weight_lt (wt : N → ℕ) (supp : Finset (N → ℕ)) (coeff : (N → ℕ) → K)
    (h : ∀ e ∈ supp, ∑ i, wt i * e i < (Fintype.card K - 1) * ∑ i, wt i) :
    ∑ x : N → K, ∑ e ∈ supp, coeff e * ∏ i, x i ^ e i = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [← Finset.mul_sum]
  have hex : ∃ c, e c < Fintype.card K - 1 := by
    by_contra hno
    push_neg at hno
    have : (Fintype.card K - 1) * ∑ i, wt i ≤ ∑ i, wt i * e i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hno i)
    exact absurd (h e he) (not_lt.2 this)
  obtain ⟨c, hc⟩ := hex
  rw [sum_monomial_eq_zero e c hc, mul_zero]

end Monomials

end FullOrder

#print axioms FullOrder.card_le_of_rank_one_sum
#print axioms FullOrder.card_le_surviving_pairs
#print axioms FullOrder.card_le_split
#print axioms FullOrder.card_le_split_of_rank_one_sum
#print axioms FullOrder.sum_pow_eq_zero
#print axioms FullOrder.sum_monomial_eq_zero
#print axioms FullOrder.sum_eq_zero_of_weight_lt
