/-
Linear algebra and weight inequality for Proposition 3 (three residue classes).

The matching lemma is over an arbitrary field. Entries are counted as an integer, even
when their sum in the field is zero. The variable T indexes the matched row-column pairs.
The two input spaces are spaces of functions on rows and columns, respectively.
-/
import Pivots
import Rank

open Module

namespace FullOrder.ThreeClasses

variable {K : Type*} [Field K]
variable {X Y T : Type*} [Fintype X] [Fintype Y] [Fintype T]

/-- A partial permutation pairing vanishing on L × M has at most as many
entries as the sum of the two codimensions. Only matched entries are ordered. -/
theorem matching_loss (row : T → X) (col : T → Y)
    (hr : Function.Injective row) (hc : Function.Injective col)
    (L : Submodule K (X → K)) (M : Submodule K (Y → K))
    (hz : ∀ f ∈ L, ∀ g ∈ M, ∑ t, f (row t) * g (col t) = 0) :
    Fintype.card T + finrank K L + finrank K M ≤ Fintype.card X + Fintype.card Y := by
  classical
  let score : T → ℕ := fun t => (Fintype.equivFin T t).val
  have inj : Function.Injective score := fun _ _ h =>
    (Fintype.equivFin T).injective (Fin.ext h)
  let a : X → ℕ := Function.extend row score (fun _ => 0)
  let b : Y → ℕ := Function.extend col score (fun _ => 0)
  have ha : ∀ i, a (row i) = score i := hr.extend_apply score _
  have hb : ∀ i, b (col i) = score i := hc.extend_apply score _
  let P := Finset.univ.filter fun x => ∃ f ∈ L, f x = 1 ∧ ∀ y, a y < a x → f y = 0
  let Q := Finset.univ.filter fun x => ∃ g ∈ M, g x = 1 ∧ ∀ y, b x < b y → g y = 0
  have hP : finrank K L ≤ P.card := by
    apply finrank_le_card_pivots (fun y x => a y < a x) _ L P
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    · intro S hS
      obtain ⟨x, hx, h⟩ := S.exists_min_image a hS
      exact ⟨x, hx, fun y hy => not_lt.mpr (h y hy)⟩
  have hQ : finrank K M ≤ Q.card := by
    apply finrank_le_card_pivots (fun y x => b x < b y) _ M Q
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    · intro S hS
      obtain ⟨x, hx, h⟩ := S.exists_max_image b hS
      exact ⟨x, hx, fun y hy => not_lt.mpr (h y hy)⟩
  have hdis : ∀ t, row t ∈ P → col t ∉ Q := by
    intro t h1 h2
    obtain ⟨f, hf, hft, hfa⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨g, hg, hgt, hgb⟩ := (Finset.mem_filter.mp h2).2
    have hzero := hz f hf g hg
    rw [Finset.sum_eq_single t, hft, hgt, one_mul] at hzero
    · exact one_ne_zero hzero
    · intro i _ hne
      rcases lt_or_gt_of_ne (inj.ne hne) with h | h
      · rw [hfa (row i) (by simpa only [ha] using h), zero_mul]
      · rw [hgb (col i) (by simpa only [hb] using h), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  let S := Finset.univ.filter fun t => row t ∈ P
  have h1 : S.card ≤ Qᶜ.card := by
    apply Finset.card_le_card_of_injOn col _ hc.injOn
    intro t ht
    exact Finset.mem_compl.mpr (hdis t (Finset.mem_filter.mp ht).2)
  have h2 : Sᶜ.card ≤ Pᶜ.card := by
    apply Finset.card_le_card_of_injOn row _ hr.injOn
    intro t ht
    exact Finset.mem_compl.mpr fun h => (Finset.mem_compl.mp ht)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [Finset.card_compl] at h1
  rw [Finset.card_compl, Finset.card_compl] at h2
  have := Finset.card_le_univ P
  have := Finset.card_le_univ Q
  omega

/-- A space of pair functions of dimension the product of the dimensions.
An identity linear in one pair function extends from pure products to this space. -/
theorem pair_space (U : Submodule K (X → K)) (V : Submodule K (Y → K))
    (loc : T → X × Y) :
    ∃ L : Submodule K (X × Y → K), finrank K L = finrank K U * finrank K V ∧
      ∀ a : T → K, (∀ f ∈ U, ∀ g ∈ V, ∑ t, f (loc t).1 * g (loc t).2 * a t = 0) →
        ∀ l ∈ L, ∑ t, l (loc t) * a t = 0 := by
  classical
  let I := Fin (finrank K U)
  let J := Fin (finrank K V)
  let f : I → X → K := U.subtype ∘ finBasis K U
  let g : J → Y → K := V.subtype ∘ finBasis K V
  have hf : LinearIndependent K f := (finBasis K U).linearIndependent.map' _ U.ker_subtype
  have hg : LinearIndependent K g := (finBasis K V).linearIndependent.map' _ V.ker_subtype
  let A : (I × J → K) →ₗ[K] (X × Y → K) :=
    { toFun := fun c x => ∑ i, ∑ j, c (i,j) * g j x.2 * f i x.1
      map_add' := fun c d => by
        funext x
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun k c => by
        funext x
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h : ∀ y : Y, ∑ i, (∑ j, c (i,j) * g j y) • f i = 0 := by
      intro y
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact congrFun hc (x,y)
    funext ij
    have k : ∑ j, c (ij.1,j) • g j = 0 := by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Fintype.linearIndependent_iff.mp hf _ (h y) ij.1
    exact Fintype.linearIndependent_iff.mp hg (fun j => c (ij.1,j)) k ij.2
  refine ⟨LinearMap.range A, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj inj, finrank_pi, Fintype.card_prod]
    simp only [I, J, Fintype.card_fin]
  · intro a ha l hl
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hl
    change ∑ t, (∑ i, ∑ j, c (i,j) * g j (loc t).2 * f i (loc t).1) * a t = 0
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    calc
      _ = c (i,j) * ∑ t, f i (loc t).1 * g j (loc t).2 * a t := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring
      _ = 0 := by
            rw [ha (f i) ((finBasis K U) i).property (g j) ((finBasis K V) j).property, mul_zero]

/-- Undetectable block in (3). The rows and columns index pair functions,
and each valid configuration gives one matched row and column. -/
theorem four_space_loss (row col : T → X × X)
    (hr : Function.Injective row) (hc : Function.Injective col)
    (U V W : Submodule K (X → K))
    (hz : ∀ f ∈ U, ∀ F ∈ V, ∀ J ∈ W, ∀ g ∈ U,
      ∑ t, f (row t).1 * F (row t).2 * (J (col t).1 * g (col t).2) = 0) :
    Fintype.card T + finrank K U * finrank K V + finrank K W * finrank K U ≤
      2 * Fintype.card X ^ 2 := by
  obtain ⟨L, hL, HL⟩ := pair_space U V row
  obtain ⟨M, hM, HM⟩ := pair_space W U col
  have orth : ∀ l ∈ L, ∀ m ∈ M, ∑ t, l (row t) * m (col t) = 0 := by
    intro l hl m hm
    apply HL (fun t => m (col t)) _ l hl
    intro f hf F hF
    have h := HM (fun t => f (row t).1 * F (row t).2) (by
      intro J hJ g hg
      simpa only [mul_comm] using hz f hf F hF J hJ g hg) m hm
    simpa only [mul_comm] using h
  have h := matching_loss row col hr hc L M orth
  rw [hL, hM, Fintype.card_prod, ← two_mul, ← pow_two] at h
  exact h

/-- Number of isolated nonzero blocks when the local and global products in (2)
have separated expansions. The two word sets X and Y can have different sizes.
The hypothesis on omitted labels is the summation test of Section 1. -/
theorem detected_le_labels {R I J : Type*} [Fintype R] [Fintype I] [Fintype J]
    (A : R → X → Y → K) (B : R → R → X → Y → K)
    (P : I → R → X → K) (V : I → Y → K)
    (D : J → R → K) (U : J → X → K) (Q : J → R → Y → K)
    (hA : ∀ r x y, A r x y = ∑ i, P i r x * V i y)
    (hB : ∀ r s x y, B r s x y = ∑ j, D j r * U j x * Q j s y)
    (hd : ∀ r, ∑ x, ∑ y, A r x y * B r r x y ≠ 0)
    (ho : ∀ r s, r ≠ s → ∑ x, ∑ y, A r x y * B r s x y = 0)
    (S : Finset (I × J))
    (omitLabel : ∀ i j, (i,j) ∉ S →
       (∀ r, ∑ x, P i r x * U j x = 0) ∨ (∀ s, ∑ y, Q j s y * V i y = 0)) :
    Fintype.card R ≤ S.card := by
  classical
  let M : R → R → K := fun r s => ∑ x, ∑ y, A r x y * B r s x y
  let a : I × J → R → K := fun ij r => D ij.2 r * ∑ x, P ij.1 r x * U ij.2 x
  let b : I × J → R → K := fun ij s => ∑ y, Q ij.2 s y * V ij.1 y
  have sep : ∀ r s, M r s = ∑ ij : I × J, a ij r * b ij s := by
    intro r s
    have per : ∀ x y, A r x y * B r s x y =
        ∑ ij : I × J, (P ij.1 r x * V ij.1 y) * (D ij.2 r * U ij.2 x * Q ij.2 s y) := by
      intro x y
      rw [hA, hB, Fintype.sum_prod_type, Finset.sum_mul_sum]
    unfold M
    simp_rw [per]
    rw [show (∑ x, ∑ y, ∑ ij : I × J, P ij.1 r x * V ij.1 y *
        (D ij.2 r * U ij.2 x * Q ij.2 s y)) =
        ∑ x, ∑ ij : I × J, ∑ y, P ij.1 r x * V ij.1 y *
        (D ij.2 r * U ij.2 x * Q ij.2 s y) from
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ij _ => ?_
    unfold a b
    rw [Finset.mul_sum _ _ (D ij.2 r), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have trunc : ∀ r s, M r s = ∑ ij : S, a ij.val r * b ij.val s := by
    intro r s
    rw [sep, Finset.sum_coe_sort S (fun ij => a ij r * b ij s)]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun ij _ hx => ?_
    rcases omitLabel ij.1 ij.2 hx with h | h
    · unfold a
      rw [h r, mul_zero, zero_mul]
    · unfold b
      rw [h s, mul_zero]
  have bound := card_le_of_rank_one_sum (T := S)
    (fun r s => (M r r)⁻¹ * M r s)
    (fun i r => (M r r)⁻¹ * a i.val r) (fun i => b i.val)
    (fun r s => by
      change (M r r)⁻¹ * M r s = ∑ i : S, (M r r)⁻¹ * a i.val r * b i.val s
      rw [trunc r s, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun r => inv_mul_cancel₀ (hd r))
    (fun r s h => by
      have hz : M r s = 0 := ho r s h
      change (M r r)⁻¹ * M r s = 0
      rw [hz, mul_zero])
  simpa using bound

/-- Integer form of the degree budget at ε = 1/10 and δ = 1/(10p). -/
theorem label_budget (p n d u v : ℕ) (hp : 3 ≤ p)
    (h₁ : 5*p*v ≤ 5*p*u + n) (h₂ : 5*(d+p*u) ≤ 5*v+n) :
    3*(d+u+v) ≤ n := by
  have hz : 15*v ≤ 15*u+n := by
    by_cases hv : v ≤ u
    · omega
    · have h : 15*(v-u) ≤ 5*p*(v-u) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_sub, Nat.mul_sub] at h
      omega
  have hu := Nat.mul_le_mul_right u hp
  omega

end FullOrder.ThreeClasses

#print axioms FullOrder.ThreeClasses.matching_loss
#print axioms FullOrder.ThreeClasses.pair_space
#print axioms FullOrder.ThreeClasses.four_space_loss
#print axioms FullOrder.ThreeClasses.detected_le_labels
#print axioms FullOrder.ThreeClasses.label_budget
