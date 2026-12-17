/-
The set of steps (Corollary 6(a)).

Let `q = p^m`, `m ≥ 2`, `h = q/p`, and let `I` be as in Theorem 2. Let `c = 6δ²/(h²-1)` with
`δ` admissible. If `A ⊆ Z_q^n` has density above `exp(-ck)` for an integer `1 ≤ k ≤ n`, then
the steps of order `q` of the copies of `I` in `A` have at least `(p^n - 1)/(p^k - 1)` distinct
reductions modulo `p`.

The paper restricts `A` to cosets of a free direct summand of rank `k` and counts the subspaces
of dimension `k` through a vector. The proof here is the same restriction with a different
count. Let `S ⊆ F_p^n` be a set with fewer than `(p^n - 1)/(p^k - 1)` elements. Vectors
`u_1, …, u_k ∈ F_p^n` are chosen one at a time so that no nontrivial combination of them is zero
or lies in `S`. Given `u_1, …, u_j` with `j < k`, a vector `v` is excluded if it is a
combination of them or if `a v + w ∈ S` for some `a ≠ 0` and some combination `w`. At most
`p^j + (p - 1)|S| p^j < p^n` vectors are excluded. Lift the `u_j` to `Z_q^n` and let
`T y = ∑ y_j u_j` on `Z_q^k`. Some translate of `A` has a preimage under `T` of density at least
that of `A`. Theorem 2 in `Z_q^k` gives a copy of `I` in it with a step `d` of order `q`, and
`T d` is the step of a copy in `A` whose reduction is a nontrivial combination of the `u_j`. It
is not zero, so `T d` has order `q`, and it is not in `S`.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Admissible

namespace FullOrder

/-! ### Vectors whose combinations avoid a small set -/

section Greedy

/-- The count of excluded vectors. Here `P = p^(k-1)`, `Pj = p^j` with `j < k`, `X = p^n` with
`k ≤ n`, and `s = |S|`. -/
theorem excluded_lt {p P Pj X s : ℝ} (hp : 2 ≤ p) (hPj : 0 ≤ Pj) (hPjP : Pj ≤ P) (hP : 1 ≤ P)
    (hX : p * P ≤ X) (hs : 0 ≤ s) (h : s * (p * P - 1) < X - 1) :
    Pj + (p - 1) * s * Pj < X := by
  by_contra hge
  push_neg at hge
  have h0 : 0 ≤ 1 + (p - 1) * s := by nlinarith
  have h1 : X ≤ P + (p - 1) * s * P := by
    nlinarith [mul_le_mul_of_nonneg_left hPjP h0]
  have hpP : 0 < p * P - 1 := by nlinarith
  have h2 : X * (p * P - 1) ≤ (P + (p - 1) * s * P) * (p * P - 1) :=
    mul_le_mul_of_nonneg_right h1 hpP.le
  have h3 : (p - 1) * P * (s * (p * P - 1)) < (p - 1) * P * (X - 1) :=
    mul_lt_mul_of_pos_left h (by nlinarith)
  have h4 : p * P * (P - 1) ≤ X * (P - 1) := mul_le_mul_of_nonneg_right hX (by linarith)
  nlinarith

variable {p : ℕ} [Fact p.Prime] {C : Type*} [Fintype C] [DecidableEq C]

/-- **Combinations that avoid a small set.** Let `S ⊆ F_p^n` and `k ≤ n` with
`|S| (p^k - 1) < p^n - 1`. Then there are `u_1, …, u_k ∈ F_p^n` such that no combination
`∑ c_j u_j` with `c ≠ 0` is zero or lies in `S`. -/
theorem exists_avoiding_combinations (S : Finset (C → ZMod p)) {k : ℕ}
    (hk : k ≤ Fintype.card C)
    (hS : (S.card : ℝ) * ((p : ℝ) ^ k - 1) < (p : ℝ) ^ Fintype.card C - 1) :
    ∃ u : Fin k → C → ZMod p, ∀ c : Fin k → ZMod p, c ≠ 0 →
      ∑ j, c j • u j ≠ 0 ∧ ∑ j, c j • u j ∉ S := by
  classical
  have hp := (Fact.out : p.Prime)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have key : ∀ j : ℕ, j ≤ k → ∃ u : Fin j → C → ZMod p, ∀ c : Fin j → ZMod p, c ≠ 0 →
      ∑ i, c i • u i ≠ 0 ∧ ∑ i, c i • u i ∉ S := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨fun i => i.elim0, fun c hc => absurd (Subsingleton.elim c 0) hc⟩
    | succ j ih =>
      intro hj
      obtain ⟨u, hu⟩ := ih (Nat.le_of_succ_le hj)
      -- the excluded vectors
      let B : Finset (C → ZMod p) :=
        (Finset.univ.image fun c : Fin j → ZMod p => ∑ i, c i • u i) ∪
        ((((Finset.univ.erase (0 : ZMod p)) ×ˢ S) ×ˢ
            (Finset.univ : Finset (Fin j → ZMod p))).image
          fun x => x.1.1⁻¹ • (x.1.2 - ∑ i, x.2 i • u i))
      have hBcard : (B.card : ℝ) < (p : ℝ) ^ Fintype.card C := by
        have h1 : B.card ≤ p ^ j + (p - 1) * S.card * p ^ j := by
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
          · refine Finset.card_image_le.trans (le_of_eq ?_)
            rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
          · refine Finset.card_image_le.trans (le_of_eq ?_)
            rw [Finset.card_product, Finset.card_product,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
              Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        have h2 : (B.card : ℝ) ≤ (p : ℝ) ^ j + ((p : ℝ) - 1) * S.card * (p : ℝ) ^ j := by
          have h := (Nat.cast_le (α := ℝ)).2 h1
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le,
            Nat.cast_one] at h
          exact h
        have hk1 : k - 1 + 1 = k := by omega
        have hpk : (p : ℝ) * (p : ℝ) ^ (k - 1) = (p : ℝ) ^ k := by
          rw [← pow_succ', hk1]
        refine lt_of_le_of_lt h2 (excluded_lt (P := (p : ℝ) ^ (k - 1)) hp2 (by positivity)
          (pow_le_pow_right₀ (by linarith) (by omega))
          (one_le_pow₀ (by linarith)) ?_ (Nat.cast_nonneg _) ?_)
        · rw [hpk]
          exact pow_le_pow_right₀ (by linarith) hk
        · rw [hpk]
          exact hS
      obtain ⟨v, hv⟩ : ∃ v, v ∉ B := by
        by_contra hall
        push_neg at hall
        have hB : B = Finset.univ := Finset.eq_univ_iff_forall.2 hall
        rw [hB, Finset.card_univ, Fintype.card_fun, ZMod.card] at hBcard
        exact lt_irrefl _ (by exact_mod_cast hBcard)
      refine ⟨Fin.cons v u, fun c hc => ?_⟩
      have hsum : ∑ i, c i • (Fin.cons v u : Fin (j + 1) → C → ZMod p) i =
          c 0 • v + ∑ i : Fin j, c i.succ • u i := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hsum]
      by_cases h0 : c 0 = 0
      · rw [h0, zero_smul, zero_add]
        refine hu (fun i => c i.succ) fun h => hc ?_
        funext i
        refine Fin.cases h0 (fun i => ?_) i
        exact congrFun h i
      · constructor
        · intro hz
          refine hv (Finset.mem_union_left _ (Finset.mem_image.2
            ⟨fun i => -((c 0)⁻¹ * c i.succ), Finset.mem_univ _, ?_⟩))
          have e : v = (c 0)⁻¹ • (c 0 • v) := by
            rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          rw [e, eq_neg_of_add_eq_zero_left hz, smul_neg, Finset.smul_sum,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [neg_smul, smul_smul]
        · intro hs
          refine hv (Finset.mem_union_right _ (Finset.mem_image.2
            ⟨((c 0, c 0 • v + ∑ i : Fin j, c i.succ • u i), fun i => c i.succ), ?_, ?_⟩))
          · rw [Finset.mem_product, Finset.mem_product]
            exact ⟨⟨Finset.mem_erase.2 ⟨h0, Finset.mem_univ _⟩, hs⟩, Finset.mem_univ _⟩
          · show (c 0)⁻¹ • (c 0 • v + ∑ i : Fin j, c i.succ • u i -
              ∑ i : Fin j, c i.succ • u i) = v
            rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ h0, one_smul]
  exact key k le_rfl

end Greedy

/-! ### Restriction to the image of `Z_q^k` -/

section Pullback

variable {q : ℕ} {C : Type*} {k : ℕ}

/-- The combination `∑_j y_j v_j` of vectors `v_1, …, v_k ∈ Z_q^C`. -/
def comb (v : Fin k → C → ZMod q) (y : Fin k → ZMod q) : C → ZMod q := ∑ j, y j • v j

theorem comb_add (v : Fin k → C → ZMod q) (y y' : Fin k → ZMod q) :
    comb v (y + y') = comb v y + comb v y' := by
  unfold comb
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, add_smul]

theorem comb_smul (v : Fin k → C → ZMod q) (i : ZMod q) (y : Fin k → ZMod q) :
    comb v (i • y) = i • comb v y := by
  unfold comb
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- **Averaging over translates.** For any map `T : Z_q^k → Z_q^C` and any `A ⊆ Z_q^C`, some
translate of `A` has a preimage under `T` whose density is at least that of `A`. -/
theorem exists_translate_density_ge [NeZero q] [Fintype C] [DecidableEq C]
    (A : Finset (C → ZMod q)) (T : (Fin k → ZMod q) → C → ZMod q) :
    ∃ x : C → ZMod q, (A.card : ℝ) / (q : ℝ) ^ Fintype.card C ≤
      ((Finset.univ.filter fun y : Fin k → ZMod q => x + T y ∈ A).card : ℝ) / (q : ℝ) ^ k := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hfib : ∀ y : Fin k → ZMod q,
      (Finset.univ.filter fun x : C → ZMod q => x + T y ∈ A).card = A.card := by
    intro y
    refine Finset.card_bij (fun x _ => x + T y) (fun x hx => (Finset.mem_filter.1 hx).2)
      (fun x _ x' _ h => add_right_cancel h) (fun a ha => ⟨a - T y,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [sub_add_cancel]⟩, sub_add_cancel _ _⟩)
  have hdouble : ∑ x : C → ZMod q,
      (Finset.univ.filter fun y : Fin k → ZMod q => x + T y ∈ A).card = q ^ k * A.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, hfib]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      smul_eq_mul]
  have hdouble' : ∑ x : C → ZMod q,
      ((Finset.univ.filter fun y : Fin k → ZMod q => x + T y ∈ A).card : ℝ) =
        (q : ℝ) ^ k * A.card := by
    exact_mod_cast hdouble
  by_contra hno
  push_neg at hno
  have hlt : ∀ x : C → ZMod q,
      ((Finset.univ.filter fun y : Fin k → ZMod q => x + T y ∈ A).card : ℝ) <
        (A.card : ℝ) / (q : ℝ) ^ Fintype.card C * (q : ℝ) ^ k := fun x =>
    (div_lt_iff₀ (pow_pos hq0 k)).1 (hno x)
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := C → ZMod q))
    fun x _ => hlt x
  rw [hdouble', Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul,
    Nat.cast_pow] at hsum
  have e : (q : ℝ) ^ Fintype.card C * ((A.card : ℝ) / (q : ℝ) ^ Fintype.card C * (q : ℝ) ^ k) =
      (q : ℝ) ^ k * A.card := by
    field_simp
  rw [e] at hsum
  exact lt_irrefl _ hsum

end Pullback

/-! ### The set of steps -/

section Steps

variable {p : ℕ} [Fact p.Prime] {K : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
/-- The residue of the representative is the reduction modulo `p`. -/
theorem natCast_val_eq_castHom (z : ZMod (p ^ (K + 1))) :
    ((z.val : ℕ) : ZMod p) = ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero K)) (ZMod p) z := by
  rw [ZMod.natCast_val, ZMod.castHom_apply]

/-- **Many reduced steps from a density bound in dimension `k`.** Let `q = p^(K+1)`,
`I ⊆ Z_q` and `1 ≤ k ≤ n`. Suppose every subset of `Z_q^k` without a copy of `I` with a step of
order `q` has density at most `θ`. If `A ⊆ Z_q^n` has density above `θ`, then any set `S` that
contains the reductions modulo `p` of all steps of order `q` of copies of `I` in `A` has at
least `(p^n - 1)/(p^k - 1)` elements. -/
theorem card_reduced_steps_ge (I : Finset (ZMod (p ^ (K + 1)))) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card C) (θ : ℝ)
    (hθ : ∀ B : Finset (Fin k → ZMod (p ^ (K + 1))),
      (∀ y d : Fin k → ZMod (p ^ (K + 1)), addOrderOf d = p ^ (K + 1) →
        ¬ ∀ i ∈ I, y + i • d ∈ B) →
      (B.card : ℝ) / ((p : ℝ) ^ (K + 1)) ^ k ≤ θ)
    (A : Finset (C → ZMod (p ^ (K + 1))))
    (hA : θ < (A.card : ℝ) / ((p : ℝ) ^ (K + 1)) ^ Fintype.card C)
    (S : Finset (C → ZMod p))
    (hS : ∀ x d : C → ZMod (p ^ (K + 1)), addOrderOf d = p ^ (K + 1) →
      (∀ i ∈ I, x + i • d ∈ A) → (fun c => (((d c).val : ℕ) : ZMod p)) ∈ S) :
    ((p : ℝ) ^ Fintype.card C - 1) / ((p : ℝ) ^ k - 1) ≤ S.card := by
  classical
  have hp := (Fact.out : p.Prime)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpk : 0 < (p : ℝ) ^ k - 1 := by
    have := one_lt_pow₀ hp1 (by omega : k ≠ 0)
    linarith
  by_contra hlt
  push_neg at hlt
  rw [lt_div_iff₀ hpk] at hlt
  obtain ⟨u, hu⟩ := exists_avoiding_combinations S hk hlt
  -- lift the vectors to `Z_q^C`
  obtain ⟨v, hv⟩ : ∃ v : Fin k → C → ZMod (p ^ (K + 1)),
      ∀ j c, v j c = (((u j c).val : ℕ) : ZMod (p ^ (K + 1))) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨x, hx⟩ := exists_translate_density_ge A (comb v)
  rw [Nat.cast_pow] at hx
  -- a copy in the preimage
  have hcopy : ∃ y d : Fin k → ZMod (p ^ (K + 1)), addOrderOf d = p ^ (K + 1) ∧
      ∀ i ∈ I, y + i • d ∈
        Finset.univ.filter fun y : Fin k → ZMod (p ^ (K + 1)) => x + comb v y ∈ A := by
    by_contra hnone
    push_neg at hnone
    have h := hθ (Finset.univ.filter fun y : Fin k → ZMod (p ^ (K + 1)) => x + comb v y ∈ A)
      (fun y d hd hall => by
        obtain ⟨i, hi, hni⟩ := hnone y d hd
        exact hni (hall i hi))
    linarith
  obtain ⟨y, d, hd, hall⟩ := hcopy
  have hcopyA : ∀ i ∈ I, (x + comb v y) + i • comb v d ∈ A := by
    intro i hi
    have h := (Finset.mem_filter.1 (hall i hi)).2
    rwa [comb_add, comb_smul, ← add_assoc] at h
  -- the reduction of the step
  have hred : (fun c => (((comb v d c).val : ℕ) : ZMod p)) =
      ∑ j, (((d j).val : ℕ) : ZMod p) • u j := by
    funext c
    rw [natCast_val_eq_castHom]
    unfold comb
    rw [Finset.sum_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
      ← natCast_val_eq_castHom, hv, map_natCast, ZMod.natCast_zmod_val]
  have hcbar : (fun j => (((d j).val : ℕ) : ZMod p)) ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ := (addOrderOf_eq_prime_pow_iff d).1 hd
    exact hj ((ZMod.natCast_eq_zero_iff _ _).1 (congrFun h0 j))
  obtain ⟨hne, hnS⟩ := hu _ hcbar
  have hord : addOrderOf (comb v d) = p ^ (K + 1) := by
    rw [addOrderOf_eq_prime_pow_iff]
    by_contra hnone
    push_neg at hnone
    apply hne
    rw [← hred]
    funext c
    exact (ZMod.natCast_eq_zero_iff _ _).2 (hnone c)
  exact hnS (hred ▸ hS _ _ hord hcopyA)

end Steps

/-! ### Corollary 6(a) -/

section Corollary

/-- **Corollary 6(a).** Let `p` be prime, `m ≥ 2`, `q = p^m`, `h = q/p`, and let `I` consist
of four indices in `Z_q`, two in each of two residue classes modulo `p`. Let `δ` be admissible
for `q` and `1 ≤ k ≤ n`. If `A ⊆ Z_q^n` has density above `exp(-6δ²k/(h²-1))`, then every set
`S ⊆ F_p^n` that contains the reductions modulo `p` of the steps of additive order `q` of the
copies of `I` in `A` has at least `(p^n - 1)/(p^k - 1)` elements. -/
theorem reduced_steps_two_classes {p m q h n k : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hq : q = p ^ m)
    (hh : h = q / p) (I : Finset (ZMod q)) (hI : TwoInEachOfTwoClasses p I)
    (A : Finset (Fin n → ZMod q)) {δ : ℝ} (hδ : Admissible p q δ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hA : Real.exp (-(6 * δ ^ 2 * k / ((h : ℝ) ^ 2 - 1))) < (A.card : ℝ) / (q : ℝ) ^ n)
    (S : Finset (Fin n → ZMod p))
    (hS : ∀ x d : Fin n → ZMod q, addOrderOf d = q → (∀ i ∈ I, x + i • d ∈ A) →
      (fun c => (((d c).val : ℕ) : ZMod p)) ∈ S) :
    ((p : ℝ) ^ n - 1) / ((p : ℝ) ^ k - 1) ≤ S.card := by
  subst hq
  obtain ⟨K, rfl⟩ : ∃ K, m = K + 1 + 1 := ⟨m - 2, by omega⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have eh : p ^ (K + 1 + 1) / p = p ^ (K + 1) := by
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  subst hh
  rw [eh] at hA
  have e : 6 * δ ^ 2 * (k : ℝ) / (((p ^ (K + 1) : ℕ) : ℝ) ^ 2 - 1) =
      6 * δ ^ 2 / (((p : ℝ) ^ (K + 1)) ^ 2 - 1) * k := by
    push_cast
    ring
  rw [e, Nat.cast_pow] at hA
  have h := card_reduced_steps_ge (C := Fin n) (K := K + 1) I hk1
    (by rwa [Fintype.card_fin])
    (Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (K + 1)) ^ 2 - 1) * k)))
    (fun B hB => by
      have h := density_le_of_admissible_set I hI B hB hδ
      rwa [Fintype.card_fin] at h)
    A (by rwa [Fintype.card_fin]) S hS
  rwa [Fintype.card_fin] at h

end Corollary

end FullOrder

#print axioms FullOrder.excluded_lt
#print axioms FullOrder.exists_avoiding_combinations
#print axioms FullOrder.comb_add
#print axioms FullOrder.comb_smul
#print axioms FullOrder.exists_translate_density_ge
#print axioms FullOrder.natCast_val_eq_castHom
#print axioms FullOrder.card_reduced_steps_ge
#print axioms FullOrder.reduced_steps_two_classes
