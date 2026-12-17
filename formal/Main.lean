/-
The rank bound of Sections 4 and 5 of the paper, assembled into one statement.

A point of `Z_q^n`, `q = p^(k+1)`, is a residue in `F_p^n` together with a suffix, given by
its base-`p` digits in layers `0, …, k-1`. For a set `A` with no forbidden four points,

  `|A| ≤ 2E · p^n + N · h^n`,   `h = p^k`,

where `E` counts the reduced suffix monomials of weight above `D` and `N` counts the pairs of
reduced monomials in the foreign variables that satisfy the weight inequalities of Section 5.
This is inequality (6) of the paper with the rank bounded as in (7). The proof combines the
opposite pivots, the forcing on the diagonal, Lemma 5 and the expansion of the two factors.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Carry
import Pivots

open Module

namespace FullOrder

/-- Residues modulo `p` of the points of `Z_q^C`. -/
abbrev Residue (p : ℕ) (C : Type*) := C → ZMod p

/-- Suffixes, by their digits in layers `0, …, k-1`. -/
abbrev Suffix (p k : ℕ) (C : Type*) := Fin k × C → ZMod p

/-! ### The lexicographic order on suffixes -/

section Order

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {C : Type*} [Fintype C]

/-- A fixed injection of integer vectors into a totally ordered set. Any total order on the
digit vectors of a layer will do. -/
noncomputable def encVec (C : Type*) [Fintype C] (x : C → ℤ) : Lex (Fin (Fintype.card C) → ℤ) :=
  toLex fun i => x ((Fintype.equivFin C).symm i)

theorem encVec_injective : Function.Injective (encVec C) := by
  intro x y h
  funext c
  have h1 := congrFun (toLex.injective h) (Fintype.equivFin C c)
  simpa using h1

/-- The key of a suffix. Comparing keys compares whole digit vectors lexicographically, the
layer of least significance first. -/
noncomputable def sufKey (w : Suffix p k C) : Lex (Fin k → Lex (Fin (Fintype.card C) → ℤ)) :=
  toLex (layers (p : ℤ) k (encVec C) (sval w))

theorem sufKey_injective :
    Function.Injective (sufKey : Suffix p k C → Lex (Fin k → Lex (Fin (Fintype.card C) → ℤ))) := by
  intro w w' h
  apply sval_injective
  funext c
  have hl : layers (p : ℤ) k (encVec C) (sval w) = layers (p : ℤ) k (encVec C) (sval w') :=
    toLex.injective h
  have hd : ∀ l, l < k →
      sval w c / (p : ℤ) ^ l % (p : ℤ) = sval w' c / (p : ℤ) ^ l % (p : ℤ) := fun l hl' =>
    congrFun (encVec_injective (congrFun hl ⟨l, hl'⟩)) c
  exact eq_of_modEq_of_range (modEq_of_digits k hd) (sval_nonneg w c) (sval_lt w c)
    (sval_nonneg w' c) (sval_lt w' c)

end Order

/-! ### The diagonal entries -/

section Diagonal

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
/-- With equal residues and equal suffixes the map (4) fixes the suffix. -/
theorem out_self (a : ℤ) (r : Residue p C) (t : Suffix p k C) : out a r t r t = t := by
  have h : shift a r t r t = sval t := by
    funext c
    unfold shift
    ring
  unfold out
  rw [h, digitsOf_sval]

/-- **A diagonal entry of the matrix (5) equals one (Section 4).** Let `f` vanish below the
pivot `t` and `g` above it, with `f t = g t = 1`. With both residues equal to `r`, the only
nonzero summand is `w = z = t`. The integers `a`, `a'` are arbitrary. -/
theorem diagonal_eq_one (a a' : ℤ) (r : Residue p C) (t : Suffix p k C)
    (f g : Suffix p k C → ZMod p) (hft : f t = 1) (hgt : g t = 1)
    (hf : ∀ u, sufKey u < sufKey t → f u = 0) (hg : ∀ u, sufKey t < sufKey u → g u = 0) :
    ∑ w, ∑ z, (f w * g (out a r w r z)) * (f z * g (out a' r z r w)) = 1 := by
  have key : ∀ w z, (f w * g (out a r w r z)) * (f z * g (out a' r z r w)) ≠ 0 →
      w = t ∧ z = t := by
    intro w z hne
    have h1 : f w ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have h2 : g (out a r w r z) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have h3 : f z ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
    have h4 : g (out a' r z r w) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hne)
    have hw : sufKey t ≤ sufKey w := not_lt.1 fun h => h1 (hf w h)
    have hz : sufKey t ≤ sufKey z := not_lt.1 fun h => h3 (hf z h)
    have hwt : sufKey (out a r w r z) ≤ sufKey t := not_lt.1 fun h => h2 (hg _ h)
    have hzt : sufKey (out a' r z r w) ≤ sufKey t := not_lt.1 fun h => h4 (hg _ h)
    have hw' : ∀ c, sval (out a r w r z) c ≡
        sval w c + a * (((r c).val : ℤ) - ((r c).val : ℤ)) +
          (p : ℤ) * a * (sval z c - sval w c) [ZMOD (p : ℤ) ^ k] := fun c =>
      sval_digitsOf (shift a r w r z) c
    have hz' : ∀ c, sval (out a' r z r w) c ≡
        sval z c + (-a') * (((r c).val : ℤ) - ((r c).val : ℤ)) +
          (p : ℤ) * (-a') * (sval z c - sval w c) [ZMOD (p : ℤ) ^ k] := by
      intro c
      have h := sval_digitsOf (p := p) (k := k) (shift a' r z r w) c
      have e : shift a' r z r w c = sval z c + (-a') * (((r c).val : ℤ) - ((r c).val : ℤ)) +
          (p : ℤ) * (-a') * (sval z c - sval w c) := by
        unfold shift
        ring
      rw [e] at h
      exact h
    have hforce := cyclic_pair_forcing (p := (p : ℤ)) (int_prime_pos (p := p)) k a (-a') (encVec C)
      encVec_injective (fun c => ((r c).val : ℤ)) (fun c => ((r c).val : ℤ)) (sval w) (sval z)
      (sval (out a r w r z)) (sval (out a' r z r w)) (sval t) rfl hw' hz' hw hz hwt hzt
    constructor
    · apply sval_injective
      funext c
      exact eq_of_modEq_of_range (hforce c).1 (sval_nonneg w c) (sval_lt w c)
        (sval_nonneg t c) (sval_lt t c)
    · apply sval_injective
      funext c
      exact eq_of_modEq_of_range (hforce c).2 (sval_nonneg z c) (sval_lt z c)
        (sval_nonneg t c) (sval_lt t c)
  rw [Finset.sum_eq_single t]
  · rw [Finset.sum_eq_single t]
    · rw [out_self, out_self, hft, hgt]
      ring
    · intro z _ hz
      by_contra hne
      exact hz (key t z hne).2
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro w _ hw
    refine Finset.sum_eq_zero fun z _ => ?_
    by_contra hne
    exact hw (key w z hne).1
  · intro h
    exact absurd (Finset.mem_univ _) h

end Diagonal

/-! ### The rank bound -/

section Main

variable (p : ℕ) [Fact p.Prime] (k : ℕ) (C : Type*) [Fintype C] [DecidableEq C]

/-- The reduced suffix monomials of weight above `D`. Their number is `E` in the paper. -/
def highMonomials (D : ℕ) : Finset (Fin k × C → Fin p) :=
  Finset.univ.filter fun e => D < wdeg (wtOwn p k C) fun i => (e i : ℕ)

/-- The largest weight `W` of a reduced suffix monomial. -/
def fullWeight : ℕ := (p - 1) * ∑ i, wtOwn p k C i

/-- The pairs of reduced monomials in the foreign variables that survive in Section 5. With
`x.1 = s^S z^V` from the first factor and `x.2 = r^T w^U` from the second, the conditions are
`W + |S| + p wt(V) ≤ 2D + wt(U)` and `W + |T| + p wt(U) ≤ 2D + wt(V)`. -/
def survivors (D : ℕ) :
    Finset ((C ⊕ (Fin k × C) → Fin p) × (C ⊕ (Fin k × C) → Fin p)) :=
  Finset.univ.filter fun x =>
    fullWeight p k C + wdeg (wtForeign p k C) (fun i => (x.1 i : ℕ)) ≤
        2 * D + wdeg (wtOwn p k C) (fun v => (x.2 (Sum.inr v) : ℕ)) ∧
      fullWeight p k C + wdeg (wtForeign p k C) (fun i => (x.2 i : ℕ)) ≤
        2 * D + wdeg (wtOwn p k C) (fun v => (x.1 (Sum.inr v) : ℕ))

variable {p k C}

/-- **The rank bound in digits (Sections 4 and 5).** Let `A` be a set of points, each a
residue with a suffix. Suppose `A` contains no four points
`(r, w)`, `(s, z)`, `(r, w')`, `(s, z')` with `r ≠ s`, where
`w' = w + a(s - r) + pa(z - w)` and `z' = z + b(s - r) + pb(z - w)`. Then for every `D`

  `|A| ≤ p^n · 2E + N · p^(kn)`,

with `E` the number of reduced suffix monomials of weight above `D` and `N` the number of
surviving pairs. -/
theorem card_le_of_no_pattern (a b : ℤ) (A : Finset (Residue p C × Suffix p k C))
    (hA : ∀ (r s : Residue p C) (w z : Suffix p k C), r ≠ s → (r, w) ∈ A → (s, z) ∈ A →
      (r, out a r w s z) ∈ A → (s, out (-b) s z r w) ∈ A → False)
    (D : ℕ) :
    A.card ≤ p ^ Fintype.card C * (2 * (highMonomials p k C D).card) +
      (survivors p k C D).card * p ^ (k * Fintype.card C) := by
  classical
  set E := (highMonomials p k C D).card with hE
  -- fibres over a residue
  let fib : Residue p C → Finset (Suffix p k C) := fun r =>
    Finset.univ.filter fun w => (r, w) ∈ A
  have hfib : ∀ r, (A.filter fun x => x.1 = r).card = (fib r).card := by
    intro r
    refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxA, hxr⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      show (r, x.2) ∈ A
      rw [← hxr]
      exact hxA
    · intro x hx y hy hxy
      have hxr := (Finset.mem_filter.1 hx).2
      have hyr := (Finset.mem_filter.1 hy).2
      exact Prod.ext (hxr.trans hyr.symm) hxy
    · intro w hw
      exact ⟨(r, w), Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).2, rfl⟩, rfl⟩
  -- pivots on every large fibre
  have hW : Fintype.card (Suffix p k C) ≤
      finrank (ZMod p) (LowDeg p (wtOwn p k C) D) + E :=
    card_le_finrank_lowDeg_add (wtOwn p k C) D
  have hpiv : ∀ r : {r : Residue p C // 2 * E < (A.filter fun x => x.1 = r).card},
      ∃ t ∈ fib r.1, ∃ f ∈ LowDeg p (wtOwn p k C) D, ∃ g ∈ LowDeg p (wtOwn p k C) D,
        f t = 1 ∧ g t = 1 ∧ (∀ s, s ∉ fib r.1 → f s = 0) ∧ (∀ s, s ∉ fib r.1 → g s = 0) ∧
        (∀ u, sufKey u < sufKey t → f u = 0) ∧ (∀ u, sufKey t < sufKey u → g u = 0) := by
    intro r
    letI : LinearOrder (Suffix p k C) := LinearOrder.lift' sufKey sufKey_injective
    exact exists_opposite_pivots_on_fibre (LowDeg p (wtOwn p k C) D) (fib r.1) E hW
      (by rw [← hfib]; exact r.2)
  choose t ht f hf g hg hft hgt hfA hgA hfl hgl using hpiv
  -- expansions of the two factors in their foreign variables
  have hexpF := fun r : {r : Residue p C // 2 * E < (A.filter fun x => x.1 = r).card} =>
    exists_expansion (wtOwn p k C) (wtForeign p k C) (D + D) _ (factor_mem (hf r) (hg r) a r.1)
  choose P hP1 hP2 using hexpF
  have hexpG := fun s : {r : Residue p C // 2 * E < (A.filter fun x => x.1 = r).card} =>
    exists_expansion (wtOwn p k C) (wtForeign p k C) (D + D) _
      (factor_mem (hf s) (hg s) (-b) s.1)
  choose Q hQ1 hQ2 using hexpG
  have key := card_le_surviving_pairs (K := ZMod p)
    (R := {r : Residue p C // 2 * E < (A.filter fun x => x.1 = r).card})
    (Ω := Suffix p k C) (I := C ⊕ (Fin k × C) → Fin p) (J := C ⊕ (Fin k × C) → Fin p)
    (fun r s w z => f r w * g r (out a r.1 w s.1 z))
    (fun r s w z => f s z * g s (out (-b) s.1 z r.1 w))
    (fun σ r w => P r σ w) (fun σ s => ∏ c, s.1 c ^ (σ (Sum.inl c) : ℕ))
    (fun σ z => ∏ v, z v ^ (σ (Sum.inr v) : ℕ))
    (by
      intro r s w z
      refine (hP1 r w (Sum.elim s.1 z)).trans ?_
      refine Finset.sum_congr rfl fun σ _ => ?_
      unfold mono
      rw [Fintype.prod_sum_type, mul_assoc]
      rfl)
    (fun τ s z => Q s τ z) (fun τ r => ∏ c, r.1 c ^ (τ (Sum.inl c) : ℕ))
    (fun τ w => ∏ v, w v ^ (τ (Sum.inr v) : ℕ))
    (by
      intro r s w z
      refine (hQ1 s z (Sum.elim r.1 w)).trans ?_
      refine Finset.sum_congr rfl fun τ _ => ?_
      unfold mono
      rw [Fintype.prod_sum_type, mul_assoc]
      rfl)
    (fun r => diagonal_eq_one a (-b) r.1 (t r) (f r) (g r) (hft r) (hgt r) (hfl r) (hgl r))
    (by
      intro r s hrs
      refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun z _ => ?_
      by_contra hne
      have h1 : f r w ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
      have h2 : g r (out a r.1 w s.1 z) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
      have h3 : f s z ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
      have h4 : g s (out (-b) s.1 z r.1 w) ≠ 0 :=
        right_ne_zero_of_mul (right_ne_zero_of_mul hne)
      have m1 : w ∈ fib r.1 := by
        by_contra h
        exact h1 (hfA r w h)
      have m2 : out a r.1 w s.1 z ∈ fib r.1 := by
        by_contra h
        exact h2 (hgA r _ h)
      have m3 : z ∈ fib s.1 := by
        by_contra h
        exact h3 (hfA s z h)
      have m4 : out (-b) s.1 z r.1 w ∈ fib s.1 := by
        by_contra h
        exact h4 (hgA s _ h)
      exact hA r.1 s.1 w z (fun h => hrs (Subtype.ext h)) (Finset.mem_filter.1 m1).2
        (Finset.mem_filter.1 m3).2 (Finset.mem_filter.1 m2).2 (Finset.mem_filter.1 m4).2)
    (survivors p k C D)
    (by
      intro σ τ hστ
      have hnot : ¬ (fullWeight p k C + wdeg (wtForeign p k C) (fun i => (σ i : ℕ)) ≤
            2 * D + wdeg (wtOwn p k C) (fun v => (τ (Sum.inr v) : ℕ)) ∧
          fullWeight p k C + wdeg (wtForeign p k C) (fun i => (τ i : ℕ)) ≤
            2 * D + wdeg (wtOwn p k C) (fun v => (σ (Sum.inr v) : ℕ))) := fun h =>
        hστ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      by_cases h1 : fullWeight p k C + wdeg (wtForeign p k C) (fun i => (σ i : ℕ)) ≤
          2 * D + wdeg (wtOwn p k C) (fun v => (τ (Sum.inr v) : ℕ))
      · right
        intro s
        by_contra hne
        have h2 := hQ2 s τ (fun v => (σ (Sum.inr v) : ℕ)) hne
        exact hnot ⟨h1, by unfold fullWeight; omega⟩
      · left
        intro r
        by_contra hne
        have h2 := hP2 r σ (fun v => (τ (Sum.inr v) : ℕ)) hne
        exact h1 (by unfold fullWeight; omega))
  -- the density split
  have hsplit := card_le_split A E
  have hR : Fintype.card {r : Residue p C // 2 * E < (A.filter fun x => x.1 = r).card} =
      (Finset.univ.filter fun r : Residue p C =>
        2 * E < (A.filter fun x => x.1 = r).card).card := Fintype.card_subtype _
  have hres : Fintype.card (Residue p C) = p ^ Fintype.card C := by
    rw [Fintype.card_fun, ZMod.card]
  have hsuf : Fintype.card (Suffix p k C) = p ^ (k * Fintype.card C) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin]
  rw [hres, hsuf] at hsplit
  rw [hR] at key
  exact hsplit.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ key) _)

/-! ### The slack inequality (7) -/

omit [Fact p.Prime] [DecidableEq C] in
/-- The weight of a foreign monomial `s^S z^V` is `|S| + p wt(V)`. -/
theorem wdeg_wtForeign (μ : C ⊕ (Fin k × C) → ℕ) :
    wdeg (wtForeign p k C) μ =
      ∑ c, μ (Sum.inl c) + p * wdeg (wtOwn p k C) fun v => μ (Sum.inr v) := by
  unfold wdeg
  rw [Fintype.sum_sum_type, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun c _ => by simp [wtForeign]
  · refine Finset.sum_congr rfl fun v _ => ?_
    simp only [wtForeign, wtOwn, Sum.elim_inr, pow_succ]
    ring

variable (p k C) in
/-- The tuples allowed by the slack inequality (7),
`2W + |S| + |T| + (p-1)(wt(U) + wt(V)) ≤ 4D`. -/
def slackSet (D : ℕ) :
    Finset ((C ⊕ (Fin k × C) → Fin p) × (C ⊕ (Fin k × C) → Fin p)) :=
  Finset.univ.filter fun x =>
    2 * fullWeight p k C + ∑ c, (x.1 (Sum.inl c) : ℕ) + ∑ c, (x.2 (Sum.inl c) : ℕ) +
      (p - 1) * (wdeg (wtOwn p k C) (fun v => (x.1 (Sum.inr v) : ℕ)) +
        wdeg (wtOwn p k C) (fun v => (x.2 (Sum.inr v) : ℕ))) ≤ 4 * D

/-- Adding the two conditions of Section 5 gives the slack inequality (7). -/
theorem survivors_subset_slackSet (D : ℕ) : survivors p k C D ⊆ slackSet p k C D := by
  intro x hx
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hx).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [wdeg_wtForeign] at h1 h2
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have e : ∀ X : ℕ, p * X = (p - 1) * X + X := fun X => by
    rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left X hp)]
  rw [e] at h1 h2
  rw [mul_add]
  omega

/-- **The rank bound with the tuples of inequality (7).** Under the hypothesis of
`card_le_of_no_pattern`, `|A| ≤ p^n · 2E + N' · p^(kn)` where `N'` counts the tuples
`(S, V, T, U)` with `2W + |S| + |T| + (p-1)(wt(U) + wt(V)) ≤ 4D`. -/
theorem card_le_of_no_pattern_slack (a b : ℤ) (A : Finset (Residue p C × Suffix p k C))
    (hA : ∀ (r s : Residue p C) (w z : Suffix p k C), r ≠ s → (r, w) ∈ A → (s, z) ∈ A →
      (r, out a r w s z) ∈ A → (s, out (-b) s z r w) ∈ A → False)
    (D : ℕ) :
    A.card ≤ p ^ Fintype.card C * (2 * (highMonomials p k C D).card) +
      (slackSet p k C D).card * p ^ (k * Fintype.card C) :=
  (card_le_of_no_pattern a b A hA D).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Finset.card_le_card (survivors_subset_slackSet D))) _)

end Main

end FullOrder

#print axioms FullOrder.sufKey_injective
#print axioms FullOrder.diagonal_eq_one
#print axioms FullOrder.card_le_of_no_pattern
#print axioms FullOrder.survivors_subset_slackSet
#print axioms FullOrder.card_le_of_no_pattern_slack
