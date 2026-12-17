/-
Opposite pivots (Lemma 4 of the paper) and the dimension count used with it in Section 4.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

open Module

namespace FullOrder

variable {K : Type*} [Field K] {S : Type*} [Fintype S]

/-- Pivot count for an arbitrary relation `r` in which every nonempty finite set has an
`r`-minimal element. If `P` contains every index `t` at which some member of `U` takes the
value one while vanishing at all `r`-smaller indices, then `dim U ≤ |P|`.
The proof restricts `U` to `P` and shows that the restriction is injective. -/
theorem finrank_le_card_pivots (r : S → S → Prop)
    (hmin : ∀ s : Finset S, s.Nonempty → ∃ t ∈ s, ∀ u ∈ s, ¬ r u t)
    (U : Submodule K (S → K)) (P : Finset S)
    (hP : ∀ t, (∃ f ∈ U, f t = 1 ∧ ∀ u, r u t → f u = 0) → t ∈ P) :
    finrank K U ≤ P.card := by
  classical
  let φ : U →ₗ[K] (P → K) :=
    { toFun := fun f t => f.1 t.1
      map_add' := fun f g => by funext t; simp
      map_smul' := fun c f => by funext t; simp }
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hne
    have hex : ∃ s, f.1 s ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hne (Subtype.ext (funext hall))
    obtain ⟨s, hs⟩ := hex
    obtain ⟨t, ht, htmin⟩ := hmin (Finset.univ.filter fun s => f.1 s ≠ 0)
      ⟨s, by simp [hs]⟩
    have ht0 : f.1 t ≠ 0 := by simpa using ht
    have htP : t ∈ P := by
      refine hP t ⟨(f.1 t)⁻¹ • f.1, U.smul_mem _ f.2, ?_, ?_⟩
      · simp [ht0]
      · intro u hu
        have : f.1 u = 0 := by
          by_contra hu0
          exact htmin u (by simp [hu0]) hu
        simp [this]
    have : φ f ⟨t, htP⟩ = 0 := by rw [hf]; rfl
    exact ht0 this
  calc finrank K U ≤ finrank K (P → K) := LinearMap.finrank_le_finrank_of_injective hφ
    _ = P.card := by simp

variable [LinearOrder S]

/-- **Opposite pivots, supported form.** Let `U` be a space of functions on a finite totally
ordered set, all vanishing outside `A`. If `2 dim U > |A|` there are `t ∈ A` and `f, g ∈ U`
with `f t = g t = 1`, `f` vanishing below `t` and `g` vanishing above `t`. -/
theorem exists_opposite_pivots_of_supported (U : Submodule K (S → K)) (A : Finset S)
    (hA : ∀ f ∈ U, ∀ s, s ∉ A → f s = 0) (h : A.card < 2 * finrank K U) :
    ∃ t ∈ A, ∃ f ∈ U, ∃ g ∈ U, f t = 1 ∧ g t = 1 ∧
      (∀ u, u < t → f u = 0) ∧ (∀ u, t < u → g u = 0) := by
  classical
  let P : Finset S := Finset.univ.filter fun t => ∃ f ∈ U, f t = 1 ∧ ∀ u, u < t → f u = 0
  let P' : Finset S := Finset.univ.filter fun t => ∃ g ∈ U, g t = 1 ∧ ∀ u, t < u → g u = 0
  have h1 : finrank K U ≤ P.card := by
    refine finrank_le_card_pivots (fun u t => u < t) ?_ U P (fun t ht => by simpa [P] using ht)
    intro s hs
    obtain ⟨t, ht⟩ := Finset.exists_minimal hs
    exact ⟨t, ht.1, fun u hu hut => absurd (ht.2 hu hut.le) (not_le.2 hut)⟩
  have h2 : finrank K U ≤ P'.card := by
    refine finrank_le_card_pivots (fun u t => t < u) ?_ U P' (fun t ht => by simpa [P'] using ht)
    intro s hs
    obtain ⟨t, ht⟩ := Finset.exists_maximal hs
    exact ⟨t, ht.1, fun u hu hut => absurd (ht.2 hu hut.le) (not_le.2 hut)⟩
  have hsub : P ∪ P' ⊆ A := by
    intro t ht
    by_contra htA
    rcases Finset.mem_union.1 ht with ht | ht
    · obtain ⟨f, hf, hft, -⟩ := (Finset.mem_filter.1 ht).2
      rw [hA f hf t htA] at hft
      exact zero_ne_one hft
    · obtain ⟨f, hf, hft, -⟩ := (Finset.mem_filter.1 ht).2
      rw [hA f hf t htA] at hft
      exact zero_ne_one hft
  have hcard := Finset.card_union_add_card_inter P P'
  have hle := Finset.card_le_card hsub
  have hpos : 0 < (P ∩ P').card := by omega
  obtain ⟨t, ht⟩ := Finset.card_pos.1 hpos
  obtain ⟨ht1, ht2⟩ := Finset.mem_inter.1 ht
  obtain ⟨f, hf, hft, hfl⟩ := (Finset.mem_filter.1 ht1).2
  obtain ⟨g, hg, hgt, hgl⟩ := (Finset.mem_filter.1 ht2).2
  exact ⟨t, hsub (Finset.mem_union_left _ ht1), f, hf, g, hg, hft, hgt, hfl, hgl⟩

/-- **Lemma 4 (Opposite pivots).** If `2 dim U > |S|`, there are `t` and `f, g ∈ U` with
`f t = g t = 1`, `f u = 0` for `u < t` and `g u = 0` for `u > t`. -/
theorem exists_opposite_pivots (U : Submodule K (S → K))
    (h : Fintype.card S < 2 * finrank K U) :
    ∃ t, ∃ f ∈ U, ∃ g ∈ U, f t = 1 ∧ g t = 1 ∧
      (∀ u, u < t → f u = 0) ∧ (∀ u, t < u → g u = 0) := by
  obtain ⟨t, -, hrest⟩ := exists_opposite_pivots_of_supported U Finset.univ
    (fun f _ s hs => absurd (Finset.mem_univ s) hs) (by simpa using h)
  exact ⟨t, hrest⟩

omit [LinearOrder S] in
/-- The functions vanishing outside `A`. -/
def supportedOn (K : Type*) [Field K] {S : Type*} (A : Finset S) : Submodule K (S → K) where
  carrier := {f | ∀ s, s ∉ A → f s = 0}
  add_mem' := fun {f g} hf hg s hs => by simp [hf s hs, hg s hs]
  zero_mem' := fun s _ => rfl
  smul_mem' := fun c f hf s hs => by simp [hf s hs]

omit [LinearOrder S] in
/-- Dimension count of Section 4. If `W` has codimension at most `E` in the space of all
functions on `S`, then the members of `W` supported on `A` form a space of dimension at least
`|A| - E`. -/
theorem card_le_finrank_inf_supportedOn_add (W : Submodule K (S → K)) (A : Finset S) (E : ℕ)
    (hW : Fintype.card S ≤ finrank K W + E) :
    A.card ≤ finrank K (W ⊓ supportedOn K A : Submodule K (S → K)) + E := by
  classical
  -- restriction of members of `W` to the complement of `A`
  let ρ : W →ₗ[K] ((Aᶜ : Finset S) → K) :=
    { toFun := fun f t => f.1 t.1
      map_add' := fun f g => by funext t; simp
      map_smul' := fun c f => by funext t; simp }
  have hker : ∀ f : LinearMap.ker ρ, f.1.1 ∈ (W ⊓ supportedOn K A : Submodule K (S → K)) := by
    intro f
    refine ⟨f.1.2, fun s hs => ?_⟩
    have h0 : ρ f.1 = 0 := f.2
    have := congrFun h0 ⟨s, Finset.mem_compl.2 hs⟩
    exact this
  let ι : LinearMap.ker ρ →ₗ[K] (W ⊓ supportedOn K A : Submodule K (S → K)) :=
    LinearMap.codRestrict _ (W.subtype.comp (LinearMap.ker ρ).subtype) hker
  have hι : Function.Injective ι := by
    intro f g hfg
    have : (ι f).1 = (ι g).1 := congrArg Subtype.val hfg
    exact Subtype.ext (Subtype.ext this)
  have hk : finrank K (LinearMap.ker ρ) ≤
      finrank K (W ⊓ supportedOn K A : Submodule K (S → K)) :=
    LinearMap.finrank_le_finrank_of_injective hι
  have hrn := LinearMap.finrank_range_add_finrank_ker ρ
  have hr : finrank K (LinearMap.range ρ) ≤ (Aᶜ : Finset S).card := by
    calc finrank K (LinearMap.range ρ) ≤ finrank K ((Aᶜ : Finset S) → K) :=
          Submodule.finrank_le _
      _ = (Aᶜ : Finset S).card := by
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hc : (Aᶜ : Finset S).card + A.card = Fintype.card S := by
    rw [Finset.card_compl]
    have := Finset.card_le_univ A
    omega
  omega

/-- **Pivots on a large fibre (Section 4).** Let `W` be a space of functions of codimension at
most `E`, for instance the functions of weighted degree at most `D`. If `|A| > 2E` then `W`
contains opposite pivot rows supported on `A` with a common pivot in `A`. -/
theorem exists_opposite_pivots_on_fibre (W : Submodule K (S → K)) (A : Finset S) (E : ℕ)
    (hW : Fintype.card S ≤ finrank K W + E) (hA : 2 * E < A.card) :
    ∃ t ∈ A, ∃ f ∈ W, ∃ g ∈ W, f t = 1 ∧ g t = 1 ∧
      (∀ s, s ∉ A → f s = 0) ∧ (∀ s, s ∉ A → g s = 0) ∧
      (∀ u, u < t → f u = 0) ∧ (∀ u, t < u → g u = 0) := by
  have hdim := card_le_finrank_inf_supportedOn_add W A E hW
  obtain ⟨t, htA, f, hf, g, hg, hft, hgt, hfl, hgl⟩ :=
    exists_opposite_pivots_of_supported (W ⊓ supportedOn K A) A
      (fun f hf s hs => hf.2 s hs) (by omega)
  exact ⟨t, htA, f, hf.1, g, hg.1, hft, hgt, hf.2, hg.2, hfl, hgl⟩

end FullOrder

#print axioms FullOrder.finrank_le_card_pivots
#print axioms FullOrder.exists_opposite_pivots_of_supported
#print axioms FullOrder.exists_opposite_pivots
#print axioms FullOrder.card_le_finrank_inf_supportedOn_add
#print axioms FullOrder.exists_opposite_pivots_on_fibre
