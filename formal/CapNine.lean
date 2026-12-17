import SamplingNine
import Degree
import Moment

/-!
# The prime-field input to sampling

Three low-degree functions supported on a cap give a zero sum over all
progressions. Opposite pivots can isolate a diagonal entry whenever the
cap is larger than three times the codimension. A moment estimate and
Cartesian powers give the constant 1/12 with no prefactor.
-/

namespace FullOrder.ThreeClasses.Nine

open Finset Real Module
noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
private abbrev F := ZMod 3
private abbrev Space (I : Type) := I → F
private abbrev W (I : Type) [Fintype I] (d : ℕ) := LowDeg 3 (fun _ : I => 1) d

private theorem vanishes {f : Space I → F} (hf : f ∈ W I d)
    (hd : d < 2 * Fintype.card I) : ∑ x, f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨e, -, he, rfl⟩ := hf
    by_contra hn
    have h : ∑ _ : I, 2 ≤ ∑ i, e i :=
      sum_le_sum fun i _ => le_of_sum_mono_ne_zero e hn i
    simp only [sum_const,card_univ,smul_eq_mul] at h
    simp only [wdeg,one_mul] at he
    omega
  | zero => simp
  | add f g _ _ a b => simp only [Pi.add_apply,sum_add_distrib,a,b,add_zero]
  | smul c f _ h => simp only [Pi.smul_apply, ← Finset.smul_sum,h,smul_zero]

private theorem triple_sum {f g u : Space I → F} (hf : f ∈ W I d)
    (hg : g ∈ W I d) (hu : u ∈ W I d) (hd : 3*d < 4 * Fintype.card I) :
    ∑ x, ∑ y, f x * g y * u ((2:F) • y - x) = 0 := by
  let L := fun z : Space (I ⊕ I) => fun i : I => z (.inl i)
  let R := fun z : Space (I ⊕ I) => fun i : I => z (.inr i)
  have hL (i : I) : (fun z => L z i) ∈ W (I ⊕ I) 1 := var_mem _ le_rfl
  have hR (i : I) : (fun z => R z i) ∈ W (I ⊕ I) 1 := var_mem _ le_rfl
  have hZ (i : I) : (fun z => ((2:F) • R z - L z) i) ∈ W (I ⊕ I) 1 :=
    Submodule.sub_mem _ (Submodule.smul_mem _ (2:F) (hR i)) (hL i)
  have h := mul_mem_lowDeg (mul_mem_lowDeg (comp_mem_lowDeg L hL hf)
    (comp_mem_lowDeg R hR hg)) (comp_mem_lowDeg (fun z => (2:F) • R z - L z) hZ hu)
  have hz := vanishes h (by rw [Fintype.card_sum]; omega)
  let φ := fun p : Space I × Space I => f p.1 * g p.2 * u ((2:F) • p.2 - p.1)
  rw [← Fintype.sum_prod_type φ, ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow I I F) φ]
  exact hz

private def high (I : Type) [Fintype I] [DecidableEq I] (d : ℕ) :=
  univ.filter fun e : I → Fin 3 => d < wdeg (fun _ => 1) (fun i => (e i : ℕ))

set_option maxHeartbeats 800000 in
private theorem cap_size (S : Finset (Space I))
    (cap : ∀ x ∈ S, ∀ y ∈ S, (2:F) • y - x ∈ S → x = y)
    (hd : 3*d < 4 * Fintype.card I) : S.card ≤ 3 * (high I d).card := by
  let E := (high I d).card
  have hw : Fintype.card (Space I) ≤ finrank F (W I d) + E :=
    card_le_finrank_lowDeg_add (p := 3) (fun _ : I => 1) d
  let U := W I d ⊓ supportedOn F S
  -- Choose two opposite pivots on the places where a third function
  -- supported on S can take value one. This avoids any slice-rank oracle.
  let P := S.filter (fun t => ∃ u ∈ U, u t = 1)
  have hp : finrank F U ≤ P.card := by
    apply finrank_le_card_pivots (fun _ _ => False)
    · rintro _ ⟨a,ha⟩
      exact ⟨a,ha,fun _ _ => id⟩
    · rintro t ⟨f,hf,ht,-⟩
      refine mem_filter.mpr ⟨?_,f,hf,ht⟩
      by_contra he
      exact one_ne_zero (ht.symm.trans (hf.2 t he))
  by_contra! h
  have card : 2 * E < P.card := by
    have hdim : S.card ≤ finrank F U + E := card_le_finrank_inf_supportedOn_add _ _ _ hw
    change 3 * E < S.card at h
    omega
  letI : LinearOrder (Space I) := LinearOrder.lift' (Fintype.equivFin (Space I))
    (Fintype.equivFin _).injective
  obtain ⟨t,ht,f,hf,g,hg,ft,gt,fs,gs,fl,gr⟩ :=
    exists_opposite_pivots_on_fibre (W I d) P E hw card
  obtain ⟨u,hu,ut⟩ := (mem_filter.mp ht).2
  have diag (x : Space I) :
      ∑ y, f x * g y * u ((2:F) • y - x) = f x * g x * u x := by
    rw [sum_eq_single x]
    · rw [two_smul,add_sub_cancel_right]
    · intro y _ hne
      by_contra hn
      have hx := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
      have hy := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
      have hz := right_ne_zero_of_mul hn
      exact hne (cap x (mem_filter.mp (Classical.byContradiction fun hn => hx (fs x hn) : x ∈ P)).1
        y (mem_filter.mp (Classical.byContradiction fun hn => hy (gs y hn) : y ∈ P)).1
        (Classical.byContradiction fun hn => hz (hu.2 _ hn))).symm
    · simp
  have hz := triple_sum hf hg hu.1 hd
  simp_rw [diag] at hz
  rw [sum_eq_single t] at hz
  · simp [ft,gt,ut] at hz
  · intro x _ hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · simp [fl x hlt]
    · simp [gr x hgt]
  · simp

-- The exponential moment at 1/2 costs 7/12 per coordinate. Each
-- excluded monomial contributes at least exp(2n/3), leaving exp(-n/12).
private theorem tail (hd : 4 * Fintype.card I ≤ 3 * (d+1)) :
    ((high I d).card : ℝ) ≤ 3^(Fintype.card I) * exp (-(Fintype.card I : ℝ)/12) := by
  let n := Fintype.card I
  let v := fun t : Fin 3 => exp (1/2) ^ (t : ℕ)
  have moment : ∑ t, v t ≤ 3 * exp (7/12) := by
    unfold v
    rw [Fin.sum_univ_eq_sum_range (fun i => exp (1/2) ^ i)]
    have h := sum_exp_pow_le 3 (by decide) (show (0:ℝ) ≤ 1/2 by norm_num)
    norm_num at h ⊢
    exact h
  have hw (e : I → Fin 3) (he : e ∈ high I d) :
      exp (2*(n:ℝ)/3) ≤ ∏ i, v (e i) := by
    have he' := (mem_filter.mp he).2
    simp only [wdeg,one_mul] at he'
    have hnat : 4 * n ≤ 3 * ∑ i, (e i : ℕ) := by unfold n; omega
    have hr : 4 * (n:ℝ) ≤ 3 * ∑ i, ((e i : ℕ) : ℝ) := by exact_mod_cast hnat
    simp only [v, ← exp_nat_mul, ← exp_sum, ← sum_mul, exp_le_exp]
    linarith
  apply le_of_mul_le_mul_right _ (exp_pos (2*(n:ℝ)/3))
  calc
    _ = ∑ _e ∈ high I d, exp (2*(n:ℝ)/3) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ e ∈ high I d, ∏ i, v (e i) := sum_le_sum hw
    _ ≤ ∑ e : I → Fin 3, ∏ i, v (e i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        prod_nonneg (fun _ _ => pow_nonneg (exp_pos _).le _))
    _ = (∑ t, v t)^n := by
      rw [← Fintype.prod_sum (κ := fun _ : I => Fin 3) (fun _ t => v t)]
      simp [n]
    _ ≤ (3 * exp (7/12))^n :=
      pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg (exp_pos _).le _) moment _
    _ = _ := by
      rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]
      unfold n
      congr 2
      ring

private theorem cap_estimate (S : Finset (Space I))
    (cap : ∀ x ∈ S, ∀ y ∈ S, (2:F) • y - x ∈ S → x = y) :
    (S.card : ℝ) ≤ 3 * (3^(Fintype.card I) * exp (-(Fintype.card I : ℝ)/12)) := by
  by_cases hn : Fintype.card I = 0
  · have hi : S.card ≤ 1 := by
      apply (card_le_univ S).trans
      simp [Space, hn]
    rw [hn]
    norm_num
    exact_mod_cast hi.trans (by decide : 1 ≤ 3)
  let d := (4 * Fintype.card I - 1) / 3
  have h := cap_size (d := d) S cap (by unfold d; omega)
  have h' : (S.card : ℝ) ≤ 3 * (high I d).card := by exact_mod_cast h
  exact h'.trans (mul_le_mul_of_nonneg_left (tail (by unfold d; omega)) (by norm_num))

/-- The base case over F₃ with the constant in the paper. -/
theorem cap_three : CapBound := by
  intro k S hS
  apply remove_five (by positivity)
  intro j _
  -- A nonconstant progression on the product would project to one in S.
  let P := Fintype.piFinset (fun _ : Fin j => S)
  let e := (Equiv.curry (Fin j) (Fin k) F).symm
  let A := P.map e.toEmbedding
  have mem (x : Space (Fin j × Fin k)) :
      x ∈ A ↔ ∀ i : Fin j, (fun a => x (i,a)) ∈ S := by
    unfold A
    rw [mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact Fintype.mem_piFinset.mp hy
    · intro hx
      exact ⟨e.symm x,Fintype.mem_piFinset.mpr hx,e.apply_symm_apply _⟩
  have hA : ∀ x ∈ A, ∀ y ∈ A, (2:F) • y - x ∈ A → x = y := by
    intro x hx y hy hz
    funext a
    exact congrFun (hS _ ((mem x).mp hx a.1) _ ((mem y).mp hy a.1)
      ((mem _).mp hz a.1)) a.2
  have h := cap_estimate A hA
  simp only [A,P, card_map, Fintype.card_piFinset, prod_const, card_univ,
    Fintype.card_fin, Nat.cast_pow, Fintype.card_prod,Nat.cast_mul] at h
  have he : (3:ℝ)^(j*k) * exp (-((j:ℝ)*k)/12) =
      (3^k * exp (-(k:ℝ)/12))^j := by
    rw [mul_pow, ← exp_nat_mul, Nat.mul_comm j k, pow_mul]
    congr 2
    ring
  rw [he] at h
  linarith only [h, show 0 ≤ ((3:ℝ)^k * exp (-(k:ℝ)/12))^j by positivity]

/-- Only Proposition 3's mean-count bound on these actual fibres is required.
Deriving it from four-term avoidance remains a separate argument. -/
theorem density_of_mean {n : ℕ} (A : Finset (Fin n → ZMod 9))
    (count : ∑ r, meanHits (fibre A r) ≤ Fintype.card (Word n) * exp (-3*(n:ℝ)/4000)) :
    (A.card : ℝ) / (9:ℝ)^n ≤ exp (-(n:ℝ)/(16000 * log 3)) :=
  density_of_cap_and_mean cap_three A count

end
end FullOrder.ThreeClasses.Nine

#print axioms FullOrder.ThreeClasses.Nine.cap_three
#print axioms FullOrder.ThreeClasses.Nine.density_of_mean
