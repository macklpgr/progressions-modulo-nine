/-
The rank bound for subsets of `Z_q^n`, `q = p^(k+1)`.

`Main.lean` proves the bound for sets of pairs of a residue and a suffix given by digits.
Here a point of `Z_q^n` is split into its residue modulo `p` and the digits of its higher part,
the map (4) of the paper is identified with `x ↦ x + pa·d`, and the bound is stated for a set
`A ⊆ Z_q^n` with no four points `x, x + d, x + pa·d, x + (1 + pb)·d` with `d` primitive.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Main

namespace FullOrder

section Cyclic

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {C : Type*}

/-- The residue modulo `p` of a point of `Z_q^C`. -/
def resOf (x : C → ZMod (p ^ (k + 1))) : Residue p C := fun c => (((x c).val : ℕ) : ZMod p)

/-- The suffix of a point of `Z_q^C`, that is, the digits of its higher part `⌊x / p⌋`. -/
def sufOf (x : C → ZMod (p ^ (k + 1))) : Suffix p k C :=
  digitsOf p k fun c => ((x c).val : ℤ) / (p : ℤ)

theorem resOf_eq_castHom (x : C → ZMod (p ^ (k + 1))) (c : C) :
    resOf x c = ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) (x c) := by
  unfold resOf
  rw [ZMod.natCast_val, ZMod.castHom_apply]

theorem val_resOf (x : C → ZMod (p ^ (k + 1))) (c : C) :
    ((resOf x c).val : ℤ) = ((x c).val : ℤ) % (p : ℤ) := by
  unfold resOf
  rw [ZMod.val_natCast]
  push_cast
  rfl

theorem sval_sufOf (x : C → ZMod (p ^ (k + 1))) (c : C) :
    sval (sufOf x) c = ((x c).val : ℤ) / (p : ℤ) := by
  have hp : 0 < (p : ℤ) := int_prime_pos
  have hlt : ((x c).val : ℤ) < (p : ℤ) ^ k * (p : ℤ) := by
    have h := ZMod.val_lt (x c)
    rw [← pow_succ]
    exact_mod_cast h
  exact eq_of_modEq_of_range (sval_digitsOf _ c) (sval_nonneg _ c) (sval_lt _ c)
    (Int.ediv_nonneg (Int.natCast_nonneg _) hp.le) (Int.ediv_lt_of_lt_mul hp hlt)

/-- A point is determined by its residue and its suffix. -/
theorem resOf_sufOf_injective :
    Function.Injective fun x : C → ZMod (p ^ (k + 1)) => (resOf x, sufOf x) := by
  intro x y h
  have h1 : resOf x = resOf y := congrArg Prod.fst h
  have h2 : sufOf x = sufOf y := congrArg Prod.snd h
  funext c
  apply ZMod.val_injective
  have e1 : ((x c).val : ℤ) % (p : ℤ) = ((y c).val : ℤ) % (p : ℤ) := by
    rw [← val_resOf, ← val_resOf, h1]
  have e2 : ((x c).val : ℤ) / (p : ℤ) = ((y c).val : ℤ) / (p : ℤ) := by
    rw [← sval_sufOf, ← sval_sufOf, h2]
  have e3 : ((x c).val : ℤ) = ((y c).val : ℤ) := by
    rw [← Int.emod_add_mul_ediv ((x c).val : ℤ) (p : ℤ),
      ← Int.emod_add_mul_ediv ((y c).val : ℤ) (p : ℤ), e1, e2]
  exact_mod_cast e3

omit [Fact p.Prime] in
theorem shift_apply (a : ℤ) (x y : C → ZMod (p ^ (k + 1))) (c : C) :
    (x + ((p : ℤ) * a) • (y - x)) c =
      x c + ((p : ZMod (p ^ (k + 1))) * (a : ZMod (p ^ (k + 1)))) * (y c - x c) := by
  rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]

/-- **The map (4) of the paper.** The point `x + pa(y - x)` has the residue of `x`, and its
suffix has the digits of `w + a(s - r) + pa(z - w)`, where `r, w` and `s, z` are the residues
and suffixes of `x` and `y`. -/
theorem resOf_sufOf_shift (a : ℤ) (x y : C → ZMod (p ^ (k + 1))) :
    resOf (x + ((p : ℤ) * a) • (y - x)) = resOf x ∧
      sufOf (x + ((p : ℤ) * a) • (y - x)) = out a (resOf x) (sufOf x) (resOf y) (sufOf y) := by
  have hp : 0 < (p : ℤ) := int_prime_pos
  constructor
  · funext c
    rw [resOf_eq_castHom, resOf_eq_castHom, shift_apply, map_add, map_mul, map_mul, map_natCast,
      ZMod.natCast_self, zero_mul, zero_mul, add_zero]
  · have key : ∀ c, (((x + ((p : ℤ) * a) • (y - x)) c).val : ℤ) / (p : ℤ) ≡
        shift a (resOf x) (sufOf x) (resOf y) (sufOf y) c [ZMOD (p : ℤ) ^ k] := by
      intro c
      have hX' : (((x + ((p : ℤ) * a) • (y - x)) c).val : ℤ) ≡
          ((x c).val : ℤ) + (p : ℤ) * a * (((y c).val : ℤ) - ((x c).val : ℤ))
            [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_sub,
          ZMod.natCast_zmod_val, shift_apply]
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 hX'
      push_cast at ht
      have hx := Int.emod_add_mul_ediv ((x c).val : ℤ) (p : ℤ)
      have hy := Int.emod_add_mul_ediv ((y c).val : ℤ) (p : ℤ)
      have hshift : shift a (resOf x) (sufOf x) (resOf y) (sufOf y) c =
          ((x c).val : ℤ) / (p : ℤ) +
            a * (((y c).val : ℤ) % (p : ℤ) - ((x c).val : ℤ) % (p : ℤ)) +
            (p : ℤ) * a * (((y c).val : ℤ) / (p : ℤ) - ((x c).val : ℤ) / (p : ℤ)) := by
        unfold shift
        rw [val_resOf, val_resOf, sval_sufOf, sval_sufOf]
      have hval : (((x + ((p : ℤ) * a) • (y - x)) c).val : ℤ) =
          ((x c).val : ℤ) % (p : ℤ) + (p : ℤ) *
            (shift a (resOf x) (sufOf x) (resOf y) (sufOf y) c - (p : ℤ) ^ k * t) := by
        rw [hshift]
        linear_combination (-1 + (p : ℤ) * a) * hx - (p : ℤ) * a * hy - ht
      rw [hval, Int.add_mul_ediv_left _ _ hp.ne',
        Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp), zero_add,
        Int.modEq_iff_dvd]
      exact ⟨t, by ring⟩
    exact digitsOf_congr key

variable [Fintype C] [DecidableEq C]

/-- **The rank bound in `Z_q^n` (Sections 4 and 5).** Let `q = p^(k+1)` and let `a, b` be
integers. Suppose `A ⊆ Z_q^n` contains no four points

  `x`, `x + d`, `x + pa·d`, `x + (1 + pb)·d`

with `d` nonzero modulo `p` in some coordinate. Then for every `D`,
`|A| ≤ p^n · 2E + N · p^(kn)`, with `E` the number of reduced suffix monomials of weight above
`D` and `N` the number of pairs of foreign monomials that survive in Section 5. -/
theorem card_le_cyclic (a b : ℤ) (A : Finset (C → ZMod (p ^ (k + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1)), (∃ c, ¬ p ∣ (d c).val) → x ∈ A → x + d ∈ A →
      x + ((p : ℤ) * a) • d ∈ A → x + (1 + (p : ℤ) * b) • d ∈ A → False)
    (D : ℕ) :
    A.card ≤ p ^ Fintype.card C * (2 * (highMonomials p k C D).card) +
      (survivors p k C D).card * p ^ (k * Fintype.card C) := by
  classical
  rw [← Finset.card_image_of_injective A (resOf_sufOf_injective (p := p) (k := k) (C := C))]
  refine card_le_of_no_pattern a b _ ?_ D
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
  refine hA x (y - x) ?_ hxA ?_ ?_ ?_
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

/-- The same bound with the tuples of the slack inequality (7). -/
theorem card_le_cyclic_slack (a b : ℤ) (A : Finset (C → ZMod (p ^ (k + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1)), (∃ c, ¬ p ∣ (d c).val) → x ∈ A → x + d ∈ A →
      x + ((p : ℤ) * a) • d ∈ A → x + (1 + (p : ℤ) * b) • d ∈ A → False)
    (D : ℕ) :
    A.card ≤ p ^ Fintype.card C * (2 * (highMonomials p k C D).card) +
      (slackSet p k C D).card * p ^ (k * Fintype.card C) :=
  (card_le_cyclic a b A hA D).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Finset.card_le_card (survivors_subset_slackSet D))) _)

/-! ### Four indices, two in each of two residue classes -/

omit [Fintype C] [DecidableEq C] in
/-- An element of `Z_q` is divisible by `p` exactly when its residue vanishes. -/
theorem dvd_val_iff (z : ZMod (p ^ (k + 1))) :
    p ∣ z.val ↔ ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) z = 0 := by
  rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff]

omit [Fintype C] [DecidableEq C] in
theorem dvd_val_mul_right {z : ZMod (p ^ (k + 1))} (h : p ∣ z.val) (w : ZMod (p ^ (k + 1))) :
    p ∣ (z * w).val := by
  rw [dvd_val_iff] at h ⊢
  rw [map_mul, h, zero_mul]

omit [Fintype C] [DecidableEq C] in
theorem not_dvd_val_mul {v d : ZMod (p ^ (k + 1))} (hv : ¬ p ∣ v.val) (hd : ¬ p ∣ d.val) :
    ¬ p ∣ (v * d).val := by
  rw [dvd_val_iff] at hv hd ⊢
  rw [map_mul]
  exact mul_ne_zero hv hd

omit [Fintype C] [DecidableEq C] in
/-- An element of `Z_q` divisible by `p` is `p` times an integer. -/
theorem exists_eq_prime_mul (z : ZMod (p ^ (k + 1))) (h : p ∣ z.val) :
    ∃ a : ℤ, z = (((p : ℤ) * a : ℤ) : ZMod (p ^ (k + 1))) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  have hz : z = ((p * m : ℕ) : ZMod (p ^ (k + 1))) := by rw [← hm, ZMod.natCast_zmod_val]
  rw [hz, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]

/-- **The rank bound for four indices (hypothesis of Theorem 2).** Let `i₀, i₁, i₂, i₃ ∈ Z_q`
with `i₂ ≡ i₀` and `i₃ ≡ i₁` modulo `p` and `i₁ ≢ i₀` modulo `p`. If `A ⊆ Z_q^n` contains no
four points `x + i₀ d`, `x + i₁ d`, `x + i₂ d`, `x + i₃ d` with `d` nonzero modulo `p` in some
coordinate, then `|A| ≤ p^n · 2E + N · p^(kn)` for every `D`. The proof is the affine change of
index at the start of Section 3. -/
theorem card_le_four_indices (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False)
    (D : ℕ) :
    A.card ≤ p ^ Fintype.card C * (2 * (highMonomials p k C D).card) +
      (survivors p k C D).card * p ^ (k * Fintype.card C) := by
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
  refine card_le_cyclic a b A ?_ D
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

end Cyclic

end FullOrder

#print axioms FullOrder.resOf_sufOf_injective
#print axioms FullOrder.resOf_sufOf_shift
#print axioms FullOrder.card_le_cyclic
#print axioms FullOrder.card_le_cyclic_slack
#print axioms FullOrder.card_le_four_indices
