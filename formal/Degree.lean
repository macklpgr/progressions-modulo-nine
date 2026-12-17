/-
Weighted degree of functions on `F_p^N` (Sections 4 and 5 of the paper).

A function of digits is a reduced polynomial over `F_p`. This file works with the functions
themselves. `LowDeg p wt d` is the space of functions spanned by the reduced monomials of
weighted degree at most `d`. It is closed under products and substitution with the expected
degrees, it has codimension at most the number of reduced monomials of larger weight, and a
function of low degree in two groups of variables expands in reduced monomials of the second
group with coefficients whose sums over the first group vanish unless the weights allow it.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Module

namespace FullOrder

/-! ### Reduction of exponents -/

section Fermat

variable {p : ℕ} [Fact p.Prime]

/-- Fermat's little theorem in the form used here. -/
theorem zmod_pow_card_sub_one {x : ZMod p} (hx : x ≠ 0) : x ^ (p - 1) = 1 := by
  have h := pow_card_eq_one (x := Units.mk0 x hx)
  rw [Fintype.card_units, ZMod.card] at h
  have h' := congrArg Units.val h
  simpa using h'

/-- The exponent in `{0, …, p-1}` with `x ^ e = x ^ redExp p e` for all `x ∈ F_p`. -/
def redExp (p e : ℕ) : ℕ := if e = 0 then 0 else (e - 1) % (p - 1) + 1

theorem redExp_le (p e : ℕ) : redExp p e ≤ e := by
  unfold redExp
  split_ifs with h
  · exact Nat.zero_le _
  · have := Nat.mod_le (e - 1) (p - 1)
    omega

theorem redExp_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : redExp p e < p := by
  unfold redExp
  split_ifs with h
  · omega
  · have := Nat.mod_lt (e - 1) (show 0 < p - 1 by omega)
    omega

theorem zmod_pow_redExp (x : ZMod p) (e : ℕ) : x ^ redExp p e = x ^ e := by
  unfold redExp
  split_ifs with h
  · rw [h]
  · by_cases hx : x = 0
    · rw [hx, zero_pow (Nat.succ_ne_zero _), zero_pow h]
    · have he : e = (p - 1) * ((e - 1) / (p - 1)) + ((e - 1) % (p - 1) + 1) := by
        have := Nat.div_add_mod (e - 1) (p - 1)
        omega
      calc x ^ ((e - 1) % (p - 1) + 1)
          = (x ^ (p - 1)) ^ ((e - 1) / (p - 1)) * x ^ ((e - 1) % (p - 1) + 1) := by
            rw [zmod_pow_card_sub_one hx, one_pow, one_mul]
        _ = x ^ ((p - 1) * ((e - 1) / (p - 1)) + ((e - 1) % (p - 1) + 1)) := by
            rw [pow_add x ((p - 1) * ((e - 1) / (p - 1))), pow_mul]
        _ = x ^ e := by rw [← he]

end Fermat

/-! ### Monomials and the spaces of low weighted degree -/

section Degree

variable {p : ℕ} [Fact p.Prime] {N : Type*} [Fintype N]

/-- The monomial function with exponent vector `e`. -/
def mono (p : ℕ) (e : N → ℕ) : (N → ZMod p) → ZMod p := fun x => ∏ i, x i ^ e i

/-- The weighted degree of the exponent vector `e`. -/
def wdeg (wt e : N → ℕ) : ℕ := ∑ i, wt i * e i

theorem wdeg_add (wt e e' : N → ℕ) : wdeg wt (e + e') = wdeg wt e + wdeg wt e' := by
  unfold wdeg
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, mul_add]

omit [Fact p.Prime] in
theorem mono_mul (e e' : N → ℕ) : mono p e * mono p e' = mono p (e + e') := by
  funext x
  simp only [mono, Pi.mul_apply, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- The functions on `F_p^N` of weighted degree at most `d`, that is, the span of the reduced
monomials of weight at most `d`. -/
def LowDeg (p : ℕ) [Fact p.Prime] (wt : N → ℕ) (d : ℕ) :
    Submodule (ZMod p) ((N → ZMod p) → ZMod p) :=
  Submodule.span (ZMod p) {f | ∃ e : N → ℕ, (∀ i, e i < p) ∧ wdeg wt e ≤ d ∧ f = mono p e}

variable {wt : N → ℕ} {d d₁ d₂ : ℕ}

theorem lowDeg_mono (h : d₁ ≤ d₂) : LowDeg p wt d₁ ≤ LowDeg p wt d₂ :=
  Submodule.span_mono fun _ ⟨e, he, hd, hf⟩ => ⟨e, he, hd.trans h, hf⟩

/-- Reduction by `x^p = x` does not raise the weighted degree. Every monomial, reduced or
not, lies in the space attached to its weight. -/
theorem mono_mem (e : N → ℕ) (h : wdeg wt e ≤ d) : mono p e ∈ LowDeg p wt d := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine Submodule.subset_span ⟨fun i => redExp p (e i), fun i => redExp_lt hp _, ?_, ?_⟩
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
    exact Nat.mul_le_mul_left _ (redExp_le p _)
  · funext x
    exact Finset.prod_congr rfl fun i _ => (zmod_pow_redExp _ _).symm

theorem const_mem (c : ZMod p) : (fun _ => c) ∈ LowDeg p wt d := by
  have h : (fun _ : N → ZMod p => c) = c • mono p (0 : N → ℕ) := by
    funext x
    simp [mono]
  rw [h]
  exact Submodule.smul_mem _ _ (mono_mem _ (by simp [wdeg]))

theorem one_mem_lowDeg : (1 : (N → ZMod p) → ZMod p) ∈ LowDeg p wt d :=
  const_mem (wt := wt) (d := d) (1 : ZMod p)

theorem var_mem [DecidableEq N] (i : N) (h : wt i ≤ d) :
    (fun x : N → ZMod p => x i) ∈ LowDeg p wt d := by
  have h1 : (fun x : N → ZMod p => x i) = mono p (Pi.single i 1) := by
    funext x
    unfold mono
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [h1]
  refine mono_mem _ ?_
  have : wdeg wt (Pi.single i 1) = wt i := by
    unfold wdeg
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [this]
  exact h

/-- Weighted degrees add under products. -/
theorem mul_mem_lowDeg {f g : (N → ZMod p) → ZMod p} (hf : f ∈ LowDeg p wt d₁)
    (hg : g ∈ LowDeg p wt d₂) : f * g ∈ LowDeg p wt (d₁ + d₂) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨e, -, he, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨e', -, he', rfl⟩ := hg
      rw [mono_mul]
      exact mono_mem _ (by rw [wdeg_add]; omega)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add g g' _ _ ih ih' => rw [mul_add]; exact Submodule.add_mem _ ih ih'
    | smul c g _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add f f' _ _ ih ih' => rw [add_mul]; exact Submodule.add_mem _ ih ih'
  | smul c f _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

theorem pow_mem_lowDeg {f : (N → ZMod p) → ZMod p} (hf : f ∈ LowDeg p wt d) (n : ℕ) :
    f ^ n ∈ LowDeg p wt (n * d) := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_lowDeg
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_lowDeg ih hf

theorem prod_mem_lowDeg {ι : Type*} (s : Finset ι) (f : ι → (N → ZMod p) → ZMod p)
    (deg : ι → ℕ) (h : ∀ i ∈ s, f i ∈ LowDeg p wt (deg i)) :
    ∏ i ∈ s, f i ∈ LowDeg p wt (∑ i ∈ s, deg i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one_mem_lowDeg
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_lowDeg (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **Substitution.** If the `i`-th coordinate of `φ` has weighted degree at most `wt i` in
new variables with weights `wt'`, then substituting `φ` into a function of weighted degree at
most `d` gives a function of weighted degree at most `d` in the new variables. -/
theorem comp_mem_lowDeg {M : Type*} [Fintype M] {wt' : M → ℕ}
    (φ : (M → ZMod p) → N → ZMod p) (hφ : ∀ i, (fun u => φ u i) ∈ LowDeg p wt' (wt i))
    {g : (N → ZMod p) → ZMod p} (hg : g ∈ LowDeg p wt d) :
    (fun u => g (φ u)) ∈ LowDeg p wt' d := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨e, -, he, rfl⟩ := hg
    have h1 : (fun u => mono p e (φ u)) = ∏ i, (fun u => φ u i) ^ e i := by
      funext u
      simp [mono, Finset.prod_apply]
    rw [h1]
    refine lowDeg_mono ?_ (prod_mem_lowDeg Finset.univ _ (fun i => e i * wt i)
      fun i _ => pow_mem_lowDeg (hφ i) (e i))
    refine le_trans (le_of_eq ?_) he
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  | zero => exact Submodule.zero_mem _
  | add g g' _ _ ih ih' => exact Submodule.add_mem _ ih ih'
  | smul c g _ ih => exact Submodule.smul_mem _ c ih

/-- A function of one variable has degree at most `p - 1` in it. -/
theorem single_var_mem [DecidableEq N] (i : N) (g : ZMod p → ZMod p) :
    (fun x : N → ZMod p => g (x i)) ∈ LowDeg p wt ((p - 1) * wt i) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have key : (fun x : N → ZMod p => g (x i)) =
      ∑ a : ZMod p, g a • ((fun _ => (1 : ZMod p)) -
        ((fun x : N → ZMod p => x i) - fun _ => a) ^ (p - 1)) := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single (x i)]
    · simp [zero_pow (show p - 1 ≠ 0 by omega)]
    · intro a _ ha
      have : x i - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
      simp [zmod_pow_card_sub_one this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [key]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  refine Submodule.sub_mem _ (const_mem 1) ?_
  exact pow_mem_lowDeg (Submodule.sub_mem _ (var_mem i le_rfl) (const_mem a)) (p - 1)

/-- Every function on `F_p^N` is a reduced polynomial. -/
theorem mem_lowDeg_full [DecidableEq N] (f : (N → ZMod p) → ZMod p) :
    f ∈ LowDeg p wt (∑ i, (p - 1) * wt i) := by
  have key : f = ∑ a : N → ZMod p, f a •
      ∏ i, fun x : N → ZMod p => if x i = a i then (1 : ZMod p) else 0 := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single x]
    · simp [Finset.prod_apply]
    · intro a _ ha
      have : ∃ i, x i ≠ a i := by
        by_contra hno
        push_neg at hno
        exact ha (funext fun i => (hno i).symm)
      obtain ⟨i, hi⟩ := this
      rw [Pi.smul_apply, Finset.prod_apply, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),
        smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [key]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  exact prod_mem_lowDeg Finset.univ _ (fun i => (p - 1) * wt i) fun i _ =>
    single_var_mem i fun y => if y = a i then 1 else 0

/-- **Codimension of the low-degree space (Section 4).** The functions of weighted degree at
most `d` have codimension at most the number of reduced monomials of weight above `d`. -/
theorem card_le_finrank_lowDeg_add [DecidableEq N] (wt : N → ℕ) (d : ℕ) :
    Fintype.card (N → ZMod p) ≤ finrank (ZMod p) (LowDeg p wt d) +
      (Finset.univ.filter fun e : N → Fin p => d < wdeg wt fun i => (e i : ℕ)).card := by
  classical
  let hi : Finset (N → Fin p) := Finset.univ.filter fun e => d < wdeg wt fun i => (e i : ℕ)
  let gens : Finset ((N → ZMod p) → ZMod p) := hi.image fun e => mono p fun i => (e i : ℕ)
  let W' : Submodule (ZMod p) ((N → ZMod p) → ZMod p) := Submodule.span (ZMod p) (gens : Set _)
  have htop : (⊤ : Submodule (ZMod p) ((N → ZMod p) → ZMod p)) ≤ LowDeg p wt d ⊔ W' := by
    intro f _
    have hf := mem_lowDeg_full (wt := wt) f
    refine (Submodule.span_le.2 ?_ : LowDeg p wt (∑ i, (p - 1) * wt i) ≤ _) hf
    rintro g ⟨e, he, -, rfl⟩
    by_cases hd : wdeg wt e ≤ d
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨e, he, hd, rfl⟩)
    · refine Submodule.mem_sup_right (Submodule.subset_span ?_)
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨fun i => ⟨e i, he i⟩, ?_, rfl⟩)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hd⟩
  have h1 : Fintype.card (N → ZMod p) =
      finrank (ZMod p) (⊤ : Submodule (ZMod p) ((N → ZMod p) → ZMod p)) := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card]
  have h2 : finrank (ZMod p) (⊤ : Submodule (ZMod p) ((N → ZMod p) → ZMod p)) ≤
      finrank (ZMod p) (LowDeg p wt d ⊔ W' : Submodule (ZMod p) ((N → ZMod p) → ZMod p)) :=
    Submodule.finrank_mono htop
  have h3 := Submodule.finrank_add_le_finrank_add_finrank (LowDeg p wt d) W'
  have h4 : finrank (ZMod p) W' ≤ gens.card := finrank_span_finset_le_card gens
  have h5 : gens.card ≤ hi.card := Finset.card_image_le
  show Fintype.card (N → ZMod p) ≤ finrank (ZMod p) (LowDeg p wt d) + hi.card
  omega

end Degree

/-! ### Expansion in a second group of variables -/

section Expansion

variable {p : ℕ} [Fact p.Prime] {N₁ N₂ : Type*} [Fintype N₁] [Fintype N₂]
  [DecidableEq N₁] [DecidableEq N₂]

/-- A monomial sums to zero over `F_p^N` unless every exponent is at least `p - 1`. -/
theorem le_of_sum_mono_ne_zero {N : Type*} [Fintype N] [DecidableEq N] (e : N → ℕ)
    (h : ∑ x : N → ZMod p, mono p e x ≠ 0) (c : N) : p - 1 ≤ e c := by
  by_contra hc
  apply h
  have := sum_monomial_eq_zero (K := ZMod p) e c (by rw [ZMod.card]; omega)
  exact this

/-- **Expansion in foreign variables (Section 5).** Let `F` have weighted degree at most `d`
in two groups of variables. Then `F = ∑_μ P_μ(x₁) μ(x₂)` over the reduced monomials `μ` of the
second group, and for any monomial `x₁^U` the sum `∑_{x₁} P_μ(x₁) x₁^U` vanishes unless the
full weight of the first group plus the weight of `μ` is at most `d` plus the weight of
`U`. -/
theorem exists_expansion (wt₁ : N₁ → ℕ) (wt₂ : N₂ → ℕ) (d : ℕ)
    (F : (N₁ ⊕ N₂ → ZMod p) → ZMod p) (hF : F ∈ LowDeg p (Sum.elim wt₁ wt₂) d) :
    ∃ P : (N₂ → Fin p) → (N₁ → ZMod p) → ZMod p,
      (∀ x₁ x₂, F (Sum.elim x₁ x₂) = ∑ μ, P μ x₁ * mono p (fun i => (μ i : ℕ)) x₂) ∧
      ∀ (μ : N₂ → Fin p) (U : N₁ → ℕ), ∑ x₁, P μ x₁ * mono p U x₁ ≠ 0 →
        (p - 1) * ∑ i, wt₁ i + wdeg wt₂ (fun i => (μ i : ℕ)) ≤ d + wdeg wt₁ U := by
  classical
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨e, he, hd, rfl⟩ := hF
    let μ₀ : N₂ → Fin p := fun i => ⟨e (Sum.inr i), he _⟩
    let e₁ : N₁ → ℕ := fun i => e (Sum.inl i)
    refine ⟨fun μ x₁ => if μ = μ₀ then mono p e₁ x₁ else 0, ?_, ?_⟩
    · intro x₁ x₂
      rw [Finset.sum_eq_single μ₀]
      · simp only [mono, if_true, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
        rfl
      · intro μ _ hμ
        simp only [if_neg hμ, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro μ U hne
      by_cases hμ : μ = μ₀
      · subst hμ
        simp only [if_true] at hne
        have hne' : ∑ x₁ : N₁ → ZMod p, mono p (e₁ + U) x₁ ≠ 0 := by
          rw [← mono_mul]
          exact hne
        have hfull : (p - 1) * ∑ i, wt₁ i ≤ wdeg wt₁ (e₁ + U) := by
          unfold wdeg
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [mul_comm]
          exact Nat.mul_le_mul_left _ (le_of_sum_mono_ne_zero _ hne' i)
        have hsplit : wdeg (Sum.elim wt₁ wt₂) e =
            wdeg wt₁ e₁ + wdeg wt₂ (fun i => ((μ₀ i : Fin p) : ℕ)) := by
          unfold wdeg
          rw [Fintype.sum_sum_type]
          rfl
        rw [wdeg_add] at hfull
        omega
      · exfalso
        apply hne
        simp [hμ]
  | zero =>
    refine ⟨fun _ _ => 0, ?_, ?_⟩
    · intro x₁ x₂
      simp
    · intro μ U hne
      simp at hne
  | add F F' _ _ ih ih' =>
    obtain ⟨P, hP1, hP2⟩ := ih
    obtain ⟨P', hP1', hP2'⟩ := ih'
    refine ⟨fun μ x₁ => P μ x₁ + P' μ x₁, ?_, ?_⟩
    · intro x₁ x₂
      rw [Pi.add_apply, hP1, hP1', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ => by ring
    · intro μ U hne
      have hsum : ∑ x₁, (P μ x₁ + P' μ x₁) * mono p U x₁ =
          ∑ x₁, P μ x₁ * mono p U x₁ + ∑ x₁, P' μ x₁ * mono p U x₁ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hsum] at hne
      by_cases h0 : ∑ x₁, P μ x₁ * mono p U x₁ = 0
      · rw [h0, zero_add] at hne
        exact hP2' μ U hne
      · exact hP2 μ U h0
  | smul c F _ ih =>
    obtain ⟨P, hP1, hP2⟩ := ih
    refine ⟨fun μ x₁ => c * P μ x₁, ?_, ?_⟩
    · intro x₁ x₂
      rw [Pi.smul_apply, hP1, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => by ring
    · intro μ U hne
      have hsum : ∑ x₁, c * P μ x₁ * mono p U x₁ = c * ∑ x₁, P μ x₁ * mono p U x₁ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hsum] at hne
      exact hP2 μ U (right_ne_zero_of_mul hne)

end Expansion

end FullOrder

#print axioms FullOrder.zmod_pow_redExp
#print axioms FullOrder.mono_mem
#print axioms FullOrder.mul_mem_lowDeg
#print axioms FullOrder.comp_mem_lowDeg
#print axioms FullOrder.single_var_mem
#print axioms FullOrder.mem_lowDeg_full
#print axioms FullOrder.card_le_finrank_lowDeg_add
#print axioms FullOrder.exists_expansion
