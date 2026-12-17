/-
The rank bound without the top layer of the foreign suffix.

Let `q = p^(k+2)`, so that a suffix has the `k + 1` layers `0, …, k`. In the map (4) of the
paper the foreign suffix `z` enters `w' = w + a(s - r) + pa(z - w)` with the factor `p`, and
`w'` is taken modulo `p^(k+1)`. So the digit of `z` in the top layer `k` does not occur. The
expansion of a factor in its foreign variables therefore involves only the foreign residue and
the layers `0, …, k-1` of the foreign suffix, and the count of Section 6 holds with

  `ψ(t) = ∑_{i<h/p} t^((p-1) i)`,   `h = p^(k+1)`,

in place of the sum over `i < h`. For `q = p^2` this is `ψ = 1`, as the paper notes at the
end of Section 5. The same argument applies for every `k`.

The proof of `card_large_fibres_le_trim` follows `card_le_of_no_pattern` in `Main.lean` line
by line. The only change is the expansion, which is applied to the factor with the top
foreign layer set to zero. The bound on the number of large fibres is stated on its own,
because the argument with several degrees in `Levels.lean` uses it for each degree.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Count

open Module

namespace FullOrder

/-! ### The top layer of a suffix -/

section TopLayer

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {C : Type*}

/-- The layers `0, …, k-1` of a suffix with layers `0, …, k`. -/
def dropTop (z : Fin (k + 1) × C → ZMod p) : Fin k × C → ZMod p :=
  fun v => z (v.1.castSucc, v.2)

/-- A family indexed by the layers `0, …, k-1`, extended by zero in layer `k`. -/
def padTop {M : Type*} [Zero M] (z : Fin k × C → M) : Fin (k + 1) × C → M :=
  fun v => if h : (v.1 : ℕ) < k then z (⟨v.1, h⟩, v.2) else 0

omit [Fact p.Prime] in
theorem padTop_castSucc {M : Type*} [Zero M] (z : Fin k × C → M) (j : Fin k) (c : C) :
    padTop z (j.castSucc, c) = z (j, c) := by
  have h : ((j.castSucc : Fin (k + 1)) : ℕ) < k := j.2
  unfold padTop
  rw [dif_pos h]
  rfl

omit [Fact p.Prime] in
theorem padTop_last {M : Type*} [Zero M] (z : Fin k × C → M) (c : C) :
    padTop z (Fin.last k, c) = 0 := by
  unfold padTop
  rw [dif_neg (by simp)]

omit [Fact p.Prime] in
/-- The value of a suffix is the value of its lower layers plus the top digit times `p^k`. -/
theorem sval_padTop_dropTop (z : Fin (k + 1) × C → ZMod p) (c : C) :
    sval z c = sval (padTop (dropTop z)) c + ((z (Fin.last k, c)).val : ℤ) * (p : ℤ) ^ k := by
  unfold sval
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, padTop_last, ZMod.val_zero]
  simp only [padTop_castSucc, dropTop, Fin.coe_castSucc, Fin.val_last, Nat.cast_zero, zero_mul,
    add_zero]

/-- **The top foreign layer does not occur.** The output suffix
`w' = w + a(s - ρ) + pa(z - w)` modulo `p^(k+1)` does not depend on the digit of `z` in
layer `k`. -/
theorem out_padTop_dropTop (a : ℤ) (ρ : C → ZMod p) (w : Fin (k + 1) × C → ZMod p)
    (s : C → ZMod p) (z : Fin (k + 1) × C → ZMod p) :
    out a ρ w s (padTop (dropTop z)) = out a ρ w s z := by
  unfold out
  refine digitsOf_congr fun c => ?_
  rw [Int.modEq_iff_dvd]
  unfold shift
  rw [sval_padTop_dropTop z c]
  exact ⟨a * ((z (Fin.last k, c)).val : ℤ), by ring⟩

variable [Fintype C]

/-- A monomial with no variable in the top layer. -/
theorem mono_padTop (e : Fin k × C → ℕ) (w : Fin (k + 1) × C → ZMod p) :
    mono p (padTop e) w = ∏ v : Fin k × C, w (v.1.castSucc, v.2) ^ e v := by
  unfold mono
  rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc, Fintype.prod_prod_type]
  simp only [padTop_castSucc, padTop_last, pow_zero, Finset.prod_const_one, mul_one]

omit [Fact p.Prime] in
theorem wdeg_padTop (e : Fin k × C → ℕ) :
    wdeg (wtOwn p (k + 1) C) (padTop e) = wdeg (wtOwn p k C) e := by
  unfold wdeg wtOwn
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc, Fintype.sum_prod_type]
  simp only [padTop_castSucc, padTop_last, mul_zero, Finset.sum_const_zero, add_zero,
    Fin.coe_castSucc]

variable [DecidableEq C]

/-- **The cost of a factor without the top foreign layer.** If `f` and `g` have weighted
degree at most `D`, then `f(w) g(w')` has weighted degree at most `2D` as a function of the
digits of `w`, the foreign residue `s` and the layers `0, …, k-1` of the foreign suffix, with
the weights of Table 1. -/
theorem factor_mem_trim {f g : (Fin (k + 1) × C → ZMod p) → ZMod p} {D : ℕ}
    (hf : f ∈ LowDeg p (wtOwn p (k + 1) C) D) (hg : g ∈ LowDeg p (wtOwn p (k + 1) C) D)
    (a : ℤ) (ρ : C → ZMod p) :
    (fun u : (Fin (k + 1) × C) ⊕ (C ⊕ (Fin k × C)) → ZMod p =>
        f (fun x => u (Sum.inl x)) *
          g (out a ρ (fun x => u (Sum.inl x)) (fun c => u (Sum.inr (Sum.inl c)))
            (padTop fun x => u (Sum.inr (Sum.inr x))))) ∈
      LowDeg p (Sum.elim (wtOwn p (k + 1) C) (wtForeign p k C)) (D + D) := by
  let φ : ((Fin (k + 1) × C) ⊕ (C ⊕ (Fin k × C)) → ZMod p) → FVar (k + 1) C → ZMod p :=
    fun u => Sum.elim (fun x => u (Sum.inl x))
      (Sum.elim (fun c => u (Sum.inr (Sum.inl c))) (padTop fun x => u (Sum.inr (Sum.inr x))))
  have hφ : ∀ i, (fun u => φ u i) ∈
      LowDeg p (Sum.elim (wtOwn p (k + 1) C) (wtForeign p k C)) (wtFactor p (k + 1) C i) := by
    rintro (x | c | x)
    · exact var_mem (Sum.inl x) le_rfl
    · exact var_mem (Sum.inr (Sum.inl c)) le_rfl
    · by_cases h : (x.1 : ℕ) < k
      · have e : (fun u : (Fin (k + 1) × C) ⊕ (C ⊕ (Fin k × C)) → ZMod p =>
            φ u (Sum.inr (Sum.inr x))) = fun u => u (Sum.inr (Sum.inr (⟨x.1, h⟩, x.2))) := by
          funext u
          simp only [φ, Sum.elim_inr, padTop, dif_pos h]
        have hw : Sum.elim (wtOwn p (k + 1) C) (wtForeign p k C)
            (Sum.inr (Sum.inr (⟨x.1, h⟩, x.2))) = wtFactor p (k + 1) C (Sum.inr (Sum.inr x)) := by
          simp only [wtFactor, wtForeign, Sum.elim_inr]
        rw [e]
        exact var_mem _ hw.le
      · have e : (fun u : (Fin (k + 1) × C) ⊕ (C ⊕ (Fin k × C)) → ZMod p =>
            φ u (Sum.inr (Sum.inr x))) = fun _ => 0 := by
          funext u
          simp only [φ, Sum.elim_inr, padTop, dif_neg h]
        rw [e]
        exact const_mem 0
  exact comp_mem_lowDeg φ hφ (factor_mem hf hg a ρ)

end TopLayer

/-! ### The rank bound -/

section Main

variable (p : ℕ) [Fact p.Prime] (k : ℕ) (C : Type*) [Fintype C] [DecidableEq C]

/-- The surviving pairs of foreign monomials when a suffix has `k + 1` layers. A foreign
monomial `s^S z^V` has its suffix part `z^V` in the layers `0, …, k-1`. The conditions are
those of `survivors`, `W + |S| + p wt(V) ≤ 2D + wt(U)` and `W + |T| + p wt(U) ≤ 2D + wt(V)`,
with `W = (p^(k+1) - 1) n`. -/
def survivorsTrim (D : ℕ) :
    Finset ((C ⊕ (Fin k × C) → Fin p) × (C ⊕ (Fin k × C) → Fin p)) :=
  Finset.univ.filter fun x =>
    fullWeight p (k + 1) C + wdeg (wtForeign p k C) (fun i => (x.1 i : ℕ)) ≤
        2 * D + wdeg (wtOwn p k C) (fun v => (x.2 (Sum.inr v) : ℕ)) ∧
      fullWeight p (k + 1) C + wdeg (wtForeign p k C) (fun i => (x.2 i : ℕ)) ≤
        2 * D + wdeg (wtOwn p k C) (fun v => (x.1 (Sum.inr v) : ℕ))

variable {p k C}

/-- **The number of large fibres, without the top foreign layer.** Let `A` be a set of
points in digits, with suffixes of `k + 1` layers, that contains no four points
`(r, w)`, `(s, z)`, `(r, w')`, `(s, z')` with `r ≠ s` as in `card_le_of_no_pattern`. Then the
number of residues `r` whose fibre has more than `2E` points is at most the number of pairs
in `survivorsTrim`. This is `|R| = rank M ≤ N` in the notation of the paper. -/
theorem card_large_fibres_le_trim (a b : ℤ) (A : Finset (Residue p C × Suffix p (k + 1) C))
    (hA : ∀ (r s : Residue p C) (w z : Suffix p (k + 1) C), r ≠ s → (r, w) ∈ A →
      (s, z) ∈ A → (r, out a r w s z) ∈ A → (s, out (-b) s z r w) ∈ A → False)
    (D : ℕ) :
    (Finset.univ.filter fun r : Residue p C =>
        2 * (highMonomials p (k + 1) C D).card < (A.filter fun x => x.1 = r).card).card ≤
      (survivorsTrim p k C D).card := by
  classical
  set E := (highMonomials p (k + 1) C D).card with hE
  -- fibres over a residue
  let fib : Residue p C → Finset (Suffix p (k + 1) C) := fun r =>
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
  have hW : Fintype.card (Suffix p (k + 1) C) ≤
      finrank (ZMod p) (LowDeg p (wtOwn p (k + 1) C) D) + E :=
    card_le_finrank_lowDeg_add (wtOwn p (k + 1) C) D
  have hpiv : ∀ r : {r : Residue p C // 2 * E < (A.filter fun x => x.1 = r).card},
      ∃ t ∈ fib r.1, ∃ f ∈ LowDeg p (wtOwn p (k + 1) C) D, ∃ g ∈ LowDeg p (wtOwn p (k + 1) C) D,
        f t = 1 ∧ g t = 1 ∧ (∀ s, s ∉ fib r.1 → f s = 0) ∧ (∀ s, s ∉ fib r.1 → g s = 0) ∧
        (∀ u, sufKey u < sufKey t → f u = 0) ∧ (∀ u, sufKey t < sufKey u → g u = 0) := by
    intro r
    letI : LinearOrder (Suffix p (k + 1) C) := LinearOrder.lift' sufKey sufKey_injective
    exact exists_opposite_pivots_on_fibre (LowDeg p (wtOwn p (k + 1) C) D) (fib r.1) E hW
      (by rw [← hfib]; exact r.2)
  choose t ht f hf g hg hft hgt hfA hgA hfl hgl using hpiv
  -- expansions of the two factors in the foreign residue and the lower foreign layers
  have hexpF := fun r : {r : Residue p C // 2 * E < (A.filter fun x => x.1 = r).card} =>
    exists_expansion (wtOwn p (k + 1) C) (wtForeign p k C) (D + D) _
      (factor_mem_trim (hf r) (hg r) a r.1)
  choose P hP1 hP2 using hexpF
  have hexpG := fun s : {r : Residue p C // 2 * E < (A.filter fun x => x.1 = r).card} =>
    exists_expansion (wtOwn p (k + 1) C) (wtForeign p k C) (D + D) _
      (factor_mem_trim (hf s) (hg s) (-b) s.1)
  choose Q hQ1 hQ2 using hexpG
  have key := card_le_surviving_pairs (K := ZMod p)
    (R := {r : Residue p C // 2 * E < (A.filter fun x => x.1 = r).card})
    (Ω := Suffix p (k + 1) C) (I := C ⊕ (Fin k × C) → Fin p) (J := C ⊕ (Fin k × C) → Fin p)
    (fun r s w z => f r w * g r (out a r.1 w s.1 z))
    (fun r s w z => f s z * g s (out (-b) s.1 z r.1 w))
    (fun σ r w => P r σ w) (fun σ s => ∏ c, s.1 c ^ (σ (Sum.inl c) : ℕ))
    (fun σ z => ∏ v : Fin k × C, z (v.1.castSucc, v.2) ^ (σ (Sum.inr v) : ℕ))
    (by
      intro r s w z
      have e : f r w * g r (out a r.1 w s.1 z) =
          f r w * g r (out a r.1 w s.1 (padTop (dropTop z))) := by rw [out_padTop_dropTop]
      refine (e.trans (hP1 r w (Sum.elim s.1 (dropTop z)))).trans ?_
      refine Finset.sum_congr rfl fun σ _ => ?_
      unfold mono
      rw [Fintype.prod_sum_type, mul_assoc]
      rfl)
    (fun τ s z => Q s τ z) (fun τ r => ∏ c, r.1 c ^ (τ (Sum.inl c) : ℕ))
    (fun τ w => ∏ v : Fin k × C, w (v.1.castSucc, v.2) ^ (τ (Sum.inr v) : ℕ))
    (by
      intro r s w z
      have e : f s z * g s (out (-b) s.1 z r.1 w) =
          f s z * g s (out (-b) s.1 z r.1 (padTop (dropTop w))) := by rw [out_padTop_dropTop]
      refine (e.trans (hQ1 s z (Sum.elim r.1 (dropTop w)))).trans ?_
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
    (survivorsTrim p k C D)
    (by
      intro σ τ hστ
      have hnot : ¬ (fullWeight p (k + 1) C + wdeg (wtForeign p k C) (fun i => (σ i : ℕ)) ≤
            2 * D + wdeg (wtOwn p k C) (fun v => (τ (Sum.inr v) : ℕ)) ∧
          fullWeight p (k + 1) C + wdeg (wtForeign p k C) (fun i => (τ i : ℕ)) ≤
            2 * D + wdeg (wtOwn p k C) (fun v => (σ (Sum.inr v) : ℕ))) := fun h =>
        hστ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      by_cases h1 : fullWeight p (k + 1) C + wdeg (wtForeign p k C) (fun i => (σ i : ℕ)) ≤
          2 * D + wdeg (wtOwn p k C) (fun v => (τ (Sum.inr v) : ℕ))
      · right
        intro s
        by_contra hne
        have hne' : ∑ z, Q s τ z * mono p (padTop fun v => (σ (Sum.inr v) : ℕ)) z ≠ 0 :=
          fun h0 => hne ((Finset.sum_congr rfl fun z _ => by rw [mono_padTop]).trans h0)
        have h2 := hQ2 s τ (padTop fun v => (σ (Sum.inr v) : ℕ)) hne'
        rw [wdeg_padTop] at h2
        exact hnot ⟨h1, by unfold fullWeight; omega⟩
      · left
        intro r
        by_contra hne
        have hne' : ∑ w, P r σ w * mono p (padTop fun v => (τ (Sum.inr v) : ℕ)) w ≠ 0 :=
          fun h0 => hne ((Finset.sum_congr rfl fun w _ => by rw [mono_padTop]).trans h0)
        have h2 := hP2 r σ (padTop fun v => (τ (Sum.inr v) : ℕ)) hne'
        rw [wdeg_padTop] at h2
        exact h1 (by unfold fullWeight; omega))
  rw [Fintype.card_subtype] at key
  exact key

/-- **The rank bound in digits without the top foreign layer.** The statement of
`card_le_of_no_pattern` for suffixes with `k + 1` layers, with the smaller set
`survivorsTrim` of pairs. -/
theorem card_le_of_no_pattern_trim (a b : ℤ) (A : Finset (Residue p C × Suffix p (k + 1) C))
    (hA : ∀ (r s : Residue p C) (w z : Suffix p (k + 1) C), r ≠ s → (r, w) ∈ A →
      (s, z) ∈ A → (r, out a r w s z) ∈ A → (s, out (-b) s z r w) ∈ A → False)
    (D : ℕ) :
    A.card ≤ p ^ Fintype.card C * (2 * (highMonomials p (k + 1) C D).card) +
      (survivorsTrim p k C D).card * p ^ ((k + 1) * Fintype.card C) := by
  have key := card_large_fibres_le_trim a b A hA D
  have hsplit := card_le_split A (highMonomials p (k + 1) C D).card
  have hres : Fintype.card (Residue p C) = p ^ Fintype.card C := by
    rw [Fintype.card_fun, ZMod.card]
  have hsuf : Fintype.card (Suffix p (k + 1) C) = p ^ ((k + 1) * Fintype.card C) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin]
  rw [hres, hsuf] at hsplit
  exact hsplit.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ key) _)

/-- **The count without the top foreign layer.** For `0 ≤ t ≤ 1`, the number of surviving
pairs times `t^(4D - 2W)` is at most `(φ(t) ψ(t))^(2n)` with `ψ(t) = ∑_{i<p^k} t^((p-1) i)`. -/
theorem survivorsTrim_card_mul_pow_le (D : ℕ) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    ((survivorsTrim p k C D).card : ℝ) * t ^ (4 * D - 2 * fullWeight p (k + 1) C) ≤
      (((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^
        Fintype.card C) ^ 2 := by
  classical
  let cost : (C ⊕ (Fin k × C) → Fin p) × (C ⊕ (Fin k × C) → Fin p) → ℕ := fun x =>
    wdeg (costWt p k C) (fun i => (x.1 i : ℕ)) + wdeg (costWt p k C) (fun i => (x.2 i : ℕ))
  have hsub : survivorsTrim p k C D ⊆
      Finset.univ.filter fun x => cost x ≤ 4 * D - 2 * fullWeight p (k + 1) C := by
    intro x hx
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hx).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    show wdeg (costWt p k C) (fun i => (x.1 i : ℕ)) + wdeg (costWt p k C) (fun i => (x.2 i : ℕ)) ≤
      4 * D - 2 * fullWeight p (k + 1) C
    rw [wdeg_costWt, wdeg_costWt]
    rw [wdeg_wtForeign] at h1 h2
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have e : ∀ X : ℕ, p * X = (p - 1) * X + X := fun X => by
      rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left X hp)]
    rw [e] at h1 h2
    omega
  have h1 : ((survivorsTrim p k C D).card : ℝ) ≤
      ((Finset.univ.filter fun x => cost x ≤ 4 * D - 2 * fullWeight p (k + 1) C).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 := card_filter_mul_pow_le Finset.univ cost (4 * D - 2 * fullWeight p (k + 1) C) t
    ht0 ht1
  have h3 : ∑ x : (C ⊕ (Fin k × C) → Fin p) × (C ⊕ (Fin k × C) → Fin p), t ^ cost x =
      (∑ μ : C ⊕ (Fin k × C) → Fin p, t ^ wdeg (costWt p k C) (fun i => (μ i : ℕ))) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => pow_add t _ _
  rw [h3, sum_pow_cost] at h2
  exact le_trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg ht0 _)) h2

end Main

/-! ### Transfer to subsets of `Z_q^n` -/

section Transfer

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
/-- **From digits to `Z_q^n`, for any bound.** Suppose every set of points in digits without
the pattern of `card_le_of_no_pattern`, for any integers `a, b`, has at most `B` elements.
Then every `A ⊆ Z_q^n` without four points `x + i₀ d`, `x + i₁ d`, `x + i₂ d`, `x + i₃ d` with
`d` nonzero modulo `p` in some coordinate has at most `B` elements. The proof repeats the
change of index of `card_le_four_indices` and the identification of `card_le_cyclic`. -/
theorem card_le_of_digit_bound {B : ℕ}
    (hB : ∀ (a b : ℤ) (A' : Finset (Residue p C × Suffix p k C)),
      (∀ (r s : Residue p C) (w z : Suffix p k C), r ≠ s → (r, w) ∈ A' → (s, z) ∈ A' →
        (r, out a r w s z) ∈ A' → (s, out (-b) s z r w) ∈ A' → False) → A'.card ≤ B)
    (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False) :
    A.card ≤ B := by
  classical
  have hp := (Fact.out : p.Prime)
  have hcop : Nat.Coprime (i₁ - i₀).val (p ^ (k + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 h01).symm
  have hU : ((ZMod.unitOfCoprime _ hcop : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) =
      i₁ - i₀ := by
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  obtain ⟨v, huv⟩ : ∃ v : ZMod (p ^ (k + 1)), (i₁ - i₀) * v = 1 :=
    ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ (k + 1)))ˣ), by
      have h := Units.mul_inv (ZMod.unitOfCoprime _ hcop)
      rw [hU] at h
      exact h⟩
  have hv : ¬ p ∣ v.val := by
    intro h
    have h1 := dvd_val_mul_right h (i₁ - i₀)
    rw [mul_comm, huv, dvd_val_iff, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨a, ha⟩ := exists_eq_prime_mul _ (dvd_val_mul_right h02 v)
  obtain ⟨b, hb⟩ := exists_eq_prime_mul _ (dvd_val_mul_right h13 v)
  have hcyc : ∀ x d : C → ZMod (p ^ (k + 1)), (∃ c, ¬ p ∣ (d c).val) → x ∈ A → x + d ∈ A →
      x + ((p : ℤ) * a) • d ∈ A → x + (1 + (p : ℤ) * b) • d ∈ A → False := by
    intro x d hd h1 h2 h3 h4
    refine hA (x - i₀ • (v • d)) (v • d) ?_ ?_ ?_ ?_ ?_
    · obtain ⟨c, hc⟩ := hd
      exact ⟨c, not_dvd_val_mul hv hc⟩
    · rw [sub_add_cancel]
      exact h1
    · have e : x - i₀ • (v • d) + i₁ • (v • d) = x + d := by
        funext c
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (d c) * huv
      rw [e]
      exact h2
    · have e : x - i₀ • (v • d) + i₂ • (v • d) = x + ((p : ℤ) * a) • d := by
        funext c
        have hz : (((p : ℤ) * a) • d) c = ((p : ℤ) * a) • d c := rfl
        rw [Pi.add_apply, Pi.add_apply, hz, zsmul_eq_mul, ← ha]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e]
      exact h3
    · have e : x - i₀ • (v • d) + i₃ • (v • d) = x + (1 + (p : ℤ) * b) • d := by
        funext c
        have hz : ((1 + (p : ℤ) * b) • d) c = (1 + (p : ℤ) * b) • d c := rfl
        rw [Pi.add_apply, Pi.add_apply, hz, zsmul_eq_mul, Int.cast_add, Int.cast_one, ← hb]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (d c) * huv
      rw [e]
      exact h4
  rw [← Finset.card_image_of_injective A (resOf_sufOf_injective (p := p) (k := k) (C := C))]
  refine hB a b _ ?_
  intro r s w z hrs h1 h2 h3 h4
  obtain ⟨x, hxA, hx⟩ := Finset.mem_image.1 h1
  obtain ⟨y, hyA, hy⟩ := Finset.mem_image.1 h2
  obtain ⟨x', hx'A, hx'⟩ := Finset.mem_image.1 h3
  obtain ⟨y', hy'A, hy'⟩ := Finset.mem_image.1 h4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
  have e1 := resOf_sufOf_shift a x y
  have e2 := resOf_sufOf_shift (-b) y x
  have hx'eq : x' = x + ((p : ℤ) * a) • (y - x) :=
    resOf_sufOf_injective (hx'.trans (Prod.ext e1.1 e1.2).symm)
  have hy'eq : y' = y + ((p : ℤ) * (-b)) • (x - y) :=
    resOf_sufOf_injective (hy'.trans (Prod.ext e2.1 e2.2).symm)
  refine hcyc x (y - x) ?_ hxA ?_ ?_ ?_
  · by_contra hall
    push_neg at hall
    apply hrs
    funext c
    have hd : ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) ((y - x) c) = 0 := by
      rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff]
      exact hall c
    rw [Pi.sub_apply, map_sub, sub_eq_zero] at hd
    rw [resOf_eq_castHom, resOf_eq_castHom, hd]
  · rw [add_sub_cancel]
    exact hyA
  · rw [← hx'eq]
    exact hx'A
  · have e : x + (1 + (p : ℤ) * b) • (y - x) = y + ((p : ℤ) * (-b)) • (x - y) := by
      funext c
      rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, Pi.sub_apply,
        zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring
    rw [e, ← hy'eq]
    exact hy'A

/-- **The rank bound for four indices without the top foreign layer.** Let `q = p^(k+2)`.
Under the hypotheses of `card_le_four_indices`, `|A| ≤ p^n · 2E + N · p^((k+1)n)` for every
`D`, where `N` counts the pairs in `survivorsTrim`. -/
theorem card_le_four_indices_trim (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1 + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1 + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1 + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False)
    (D : ℕ) :
    A.card ≤ p ^ Fintype.card C * (2 * (highMonomials p (k + 1) C D).card) +
      (survivorsTrim p k C D).card * p ^ ((k + 1) * Fintype.card C) :=
  card_le_of_digit_bound (fun a b A' h => card_le_of_no_pattern_trim a b A' h D)
    i₀ i₁ i₂ i₃ h01 h02 h13 A hA

/-- **The rank bound in the form of (6) and (8), without the top foreign layer.** Let
`q = p^(k+2)` and `h = p^(k+1)`. Under the hypotheses of `card_le_four_indices`, for every `D`
and every real `0 < t ≤ 1`,

  `|A| ≤ 2E · p^n + (φ(t) ψ(t))^(2n) / t^(4D - 2W) · h^n`,   `W = (h - 1) n`,

with `φ(t) = ∑_{i<p} t^i` and `ψ(t) = ∑_{i<h/p} t^((p-1) i)`. -/
theorem card_le_four_indices_trim_real (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1 + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1 + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1 + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False)
    (D : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (A.card : ℝ) ≤ 2 * (highMonomials p (k + 1) C D).card * (p : ℝ) ^ Fintype.card C +
      (((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^
        Fintype.card C) ^ 2 / t ^ (4 * D - 2 * (Fintype.card C * (p ^ (k + 1) - 1))) *
        ((p : ℝ) ^ (k + 1)) ^ Fintype.card C := by
  have h1 := card_le_four_indices_trim i₀ i₁ i₂ i₃ h01 h02 h13 A hA D
  have h3 := survivorsTrim_card_mul_pow_le (p := p) (k := k) (C := C) D t ht0.le ht1
  rw [fullWeight_eq] at h3
  have htB : 0 < t ^ (4 * D - 2 * (Fintype.card C * (p ^ (k + 1) - 1))) := pow_pos ht0 _
  have h4 : ((survivorsTrim p k C D).card : ℝ) ≤
      (((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^
        Fintype.card C) ^ 2 / t ^ (4 * D - 2 * (Fintype.card C * (p ^ (k + 1) - 1))) :=
    (le_div_iff₀ htB).2 h3
  have h5 : (A.card : ℝ) ≤ (p : ℝ) ^ Fintype.card C * (2 * (highMonomials p (k + 1) C D).card) +
      ((survivorsTrim p k C D).card : ℝ) * (p : ℝ) ^ ((k + 1) * Fintype.card C) := by
    exact_mod_cast h1
  have hpk : (0 : ℝ) ≤ (p : ℝ) ^ ((k + 1) * Fintype.card C) := pow_nonneg (Nat.cast_nonneg p) _
  have h7 : ((survivorsTrim p k C D).card : ℝ) * (p : ℝ) ^ ((k + 1) * Fintype.card C) ≤
      (((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^
        Fintype.card C) ^ 2 / t ^ (4 * D - 2 * (Fintype.card C * (p ^ (k + 1) - 1))) *
        (p : ℝ) ^ ((k + 1) * Fintype.card C) :=
    mul_le_mul_of_nonneg_right h4 hpk
  rw [← pow_mul (p : ℝ) (k + 1) (Fintype.card C)]
  calc (A.card : ℝ) ≤ (p : ℝ) ^ Fintype.card C * (2 * (highMonomials p (k + 1) C D).card) +
        ((survivorsTrim p k C D).card : ℝ) * (p : ℝ) ^ ((k + 1) * Fintype.card C) := h5
    _ = 2 * (highMonomials p (k + 1) C D).card * (p : ℝ) ^ Fintype.card C +
        ((survivorsTrim p k C D).card : ℝ) * (p : ℝ) ^ ((k + 1) * Fintype.card C) := by ring
    _ ≤ _ := add_le_add_left h7 _

end Transfer

end FullOrder

#print axioms FullOrder.out_padTop_dropTop
#print axioms FullOrder.factor_mem_trim
#print axioms FullOrder.card_large_fibres_le_trim
#print axioms FullOrder.card_le_of_no_pattern_trim
#print axioms FullOrder.survivorsTrim_card_mul_pow_le
#print axioms FullOrder.card_le_of_digit_bound
#print axioms FullOrder.card_le_four_indices_trim
#print axioms FullOrder.card_le_four_indices_trim_real
