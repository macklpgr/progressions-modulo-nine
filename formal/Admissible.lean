/-
An admissible `t` is not close to one, and Theorem 2 with the hypotheses of the paper.

`Levels.lean` proves the bound `exp(-6δ²n/(h²-1))` from two conditions on `δ` and `t`,

  `(φ(t) ψ(t))² t^(-4δ) ≤ p`   and   `t ≤ exp(-3δ/(h²-1))`.

The first is the definition of an admissible `δ` in Section 6 of the paper. This file proves
that the first condition implies the second, which is the paragraph "An admissible `t` is not
close to one". The argument is the one of the paper. By the inequality between the arithmetic
and the geometric mean `φ(t)² ≥ p² t^(p-1)`, and `ψ(t) ≥ 1`, so

  `log p ≤ (p - 1 - 4δ) log(1/t)`.

Hence `4δ < p - 1`, and with `log p ≥ 1 - 1/p` this gives `log(1/t) ≥ 1/p > 3δ/(p²-1)`.

The second half of the file states Theorem 2 as in the paper. The modulus is `q = p^m` with
`m ≥ 2`, `h = q/p`, the indices form a set `I` of four elements of `Z_q` with two in each of
two residue classes modulo `p`, the set `A ⊆ Z_q^n` contains no set `{x + i d : i ∈ I}` with
`d` of additive order `q`, and `δ > 0` is admissible if the base is at most `p` for some
`0 < t < 1`. `two_class_bound` has the first bound, the bound for every admissible `δ`, and the
bound for `q = 4`. `table_two_admissible` says that the eight values of Table 2 are admissible.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import FirstBound

namespace FullOrder

/-! ### An admissible `t` is not close to one -/

section NotCloseToOne

/-- The arithmetic mean of `1, t, …, t^(n-1)` is at least the geometric mean, in the form
`n² t^(n-1) ≤ (∑_{i<n} t^i)²`. The terms `t^i` and `t^(n-1-i)` are paired. -/
theorem sq_mul_pow_le_sq_geom_sum {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (n : ℝ) ^ 2 * t ^ (n - 1) ≤ (∑ i ∈ Finset.range n, t ^ i) ^ 2 := by
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = t :=
    ⟨Real.sqrt t, Real.sqrt_nonneg t, Real.sq_sqrt ht⟩
  have hpair : ∀ i ∈ Finset.range n,
      2 * s ^ (n - 1) ≤ (s ^ 2) ^ i + (s ^ 2) ^ (n - 1 - i) := by
    intro i hi
    have hi' : i + (n - 1 - i) = n - 1 := by
      have := Finset.mem_range.1 hi
      omega
    have e : s ^ (n - 1) = s ^ i * s ^ (n - 1 - i) := by rw [← pow_add, hi']
    rw [e, ← pow_mul, ← pow_mul, mul_comm 2 i, mul_comm 2 (n - 1 - i), pow_mul, pow_mul]
    nlinarith [sq_nonneg (s ^ i - s ^ (n - 1 - i))]
  have hsum := Finset.sum_le_sum hpair
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_range_reflect (fun i => (s ^ 2) ^ i) n] at hsum
  have h1 : (n : ℝ) * s ^ (n - 1) ≤ ∑ i ∈ Finset.range n, (s ^ 2) ^ i := by linarith
  have h0 : 0 ≤ (n : ℝ) * s ^ (n - 1) := by positivity
  calc (n : ℝ) ^ 2 * (s ^ 2) ^ (n - 1) = ((n : ℝ) * s ^ (n - 1)) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ h0 h1 2

/-- If the base `(φ(t) ψ(t))² t^(-4δ)` is at most `p`, then
`log p ≤ (p - 1 - 4δ) log(1/t)`. Here `ψ` may be a sum over any positive number `N` of terms,
and `δ` and `t > 0` are arbitrary. -/
theorem log_le_of_base_le {p N : ℕ} (hp : p.Prime) (hN : 0 < N) {δ t : ℝ} (ht0 : 0 < t)
    (hadm : ((∑ i ∈ Finset.range p, t ^ i) *
        ∑ i ∈ Finset.range N, (t ^ (p - 1)) ^ i) ^ 2 * t ^ (-(4 * δ)) ≤ (p : ℝ)) :
    Real.log p ≤ ((p : ℝ) - 1 - 4 * δ) * (-Real.log t) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hφ := sq_mul_pow_le_sq_geom_sum ht0.le p
  have hψ : 1 ≤ ∑ i ∈ Finset.range N, (t ^ (p - 1)) ^ i := by
    obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [Finset.sum_range_succ', pow_zero]
    have : 0 ≤ ∑ i ∈ Finset.range N', (t ^ (p - 1)) ^ (i + 1) :=
      Finset.sum_nonneg fun i _ => pow_nonneg (pow_nonneg ht0.le _) _
    linarith
  have hT : 0 < t ^ (-(4 * δ)) := Real.rpow_pos_of_pos ht0 _
  have htp : 0 < t ^ (p - 1) := pow_pos ht0 _
  have hbase : (p : ℝ) ^ 2 * t ^ (p - 1) ≤ ((∑ i ∈ Finset.range p, t ^ i) *
      ∑ i ∈ Finset.range N, (t ^ (p - 1)) ^ i) ^ 2 := by
    have h0 : 0 ≤ (∑ i ∈ Finset.range p, t ^ i) ^ 2 := sq_nonneg _
    have h1 : (1 : ℝ) ≤ (∑ i ∈ Finset.range N, (t ^ (p - 1)) ^ i) ^ 2 :=
      one_le_pow₀ hψ
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  have h1 : (p : ℝ) * ((p : ℝ) * t ^ (p - 1) * t ^ (-(4 * δ))) ≤ (p : ℝ) * 1 := by
    rw [mul_one]
    calc (p : ℝ) * ((p : ℝ) * t ^ (p - 1) * t ^ (-(4 * δ)))
        = (p : ℝ) ^ 2 * t ^ (p - 1) * t ^ (-(4 * δ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hbase hT.le).trans hadm
  have h2 : (p : ℝ) * t ^ (p - 1) * t ^ (-(4 * δ)) ≤ 1 := le_of_mul_le_mul_left h1 hp0
  have h3 := Real.log_le_log (mul_pos (mul_pos hp0 htp) hT) h2
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [Real.log_one, Real.log_mul (mul_pos hp0 htp).ne' hT.ne', Real.log_mul hp0.ne' htp.ne',
    Real.log_pow, Real.log_rpow ht0, hcast] at h3
  have e : ((p : ℝ) - 1 - 4 * δ) * (-Real.log t) =
      -(((p : ℝ) - 1) * Real.log t + -(4 * δ) * Real.log t) := by ring
  rw [e]
  linarith

/-- **An admissible `t` is not close to one.** Let `p` be prime, `δ ≥ 0` and `0 < t ≤ 1` with
`(φ(t) ψ(t))² t^(-4δ) ≤ p`. Then `4δ < p - 1`, and `3δ/H < log(1/t)` for every
`H ≥ p² - 1`. -/
theorem lt_neg_log_of_base_le {p N : ℕ} (hp : p.Prime) (hN : 0 < N) {δ t H : ℝ} (hδ : 0 ≤ δ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hH : (p : ℝ) ^ 2 - 1 ≤ H)
    (hadm : ((∑ i ∈ Finset.range p, t ^ i) *
        ∑ i ∈ Finset.range N, (t ^ (p - 1)) ^ i) ^ 2 * t ^ (-(4 * δ)) ≤ (p : ℝ)) :
    4 * δ < (p : ℝ) - 1 ∧ 3 * δ / H < -Real.log t := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog := log_le_of_base_le hp hN ht0 hadm
  have hL0 : 0 ≤ -Real.log t := neg_nonneg.2 (Real.log_nonpos ht0.le ht1)
  have hinv : (p : ℝ)⁻¹ * p = 1 := inv_mul_cancel₀ hp0.ne'
  have hinv1 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hp0 (by norm_num)]
    linarith
  have hlogp : 1 - (p : ℝ)⁻¹ ≤ Real.log p := Real.one_sub_inv_le_log_of_pos hp0
  have h4 : 4 * δ < (p : ℝ) - 1 := by
    by_contra hge
    push_neg at hge
    have : ((p : ℝ) - 1 - 4 * δ) * (-Real.log t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hL0
    linarith
  refine ⟨h4, ?_⟩
  -- `log(1/t) ≥ 1/p`
  have h5 : ((p : ℝ) - 1 - 4 * δ) * (-Real.log t) ≤ ((p : ℝ) - 1) * (-Real.log t) :=
    mul_le_mul_of_nonneg_right (by linarith) hL0
  have h6 : ((p : ℝ) - 1) * 1 ≤ ((p : ℝ) - 1) * (-Real.log t * p) := by
    have h7 : (1 - (p : ℝ)⁻¹) * p ≤ ((p : ℝ) - 1) * (-Real.log t) * p :=
      mul_le_mul_of_nonneg_right (by linarith) hp0.le
    have e : (1 - (p : ℝ)⁻¹) * p = (p : ℝ) - 1 := by rw [sub_mul, one_mul, hinv]
    rw [e] at h7
    linarith
  have hLp : 1 ≤ -Real.log t * p := le_of_mul_le_mul_left h6 (by linarith)
  have hH0 : 0 < H := by nlinarith
  rw [div_lt_iff₀ hH0]
  have h8 : -Real.log t * ((p : ℝ) ^ 2 - 1) ≤ -Real.log t * H :=
    mul_le_mul_of_nonneg_left hH hL0
  have h9 : (p : ℝ) - 1 ≤ -Real.log t * ((p : ℝ) ^ 2 - 1) := by
    have h10 : 1 * ((p : ℝ) - 1) ≤ -Real.log t * p * ((p : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hLp (by linarith)
    nlinarith
  linarith

variable {p : ℕ} [Fact p.Prime] {k : ℕ}

/-- **The second condition of `card_le_of_admissible` follows from the first.** For
`h = p^(k+1)`, `δ ≥ 0` and `0 < t ≤ 1`, if `(φ(t) ψ(t))² t^(-4δ) ≤ p` then
`t < exp(-3δ/(h²-1))`. -/
theorem lt_exp_of_base_le {δ t : ℝ} (hδ : 0 ≤ δ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hadm : ((∑ i ∈ Finset.range p, t ^ i) *
        ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 * t ^ (-(4 * δ)) ≤ (p : ℝ)) :
    t < Real.exp (-(3 * δ / (((p : ℝ) ^ (k + 1)) ^ 2 - 1))) := by
  have hp := (Fact.out : p.Prime)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hph : (p : ℝ) ≤ (p : ℝ) ^ (k + 1) := le_self_pow₀ hp1.le (Nat.succ_ne_zero k)
  have hH : (p : ℝ) ^ 2 - 1 ≤ ((p : ℝ) ^ (k + 1)) ^ 2 - 1 := by nlinarith
  have h := (lt_neg_log_of_base_le hp (pow_pos hp.pos k) hδ ht0 ht1 hH hadm).2
  rw [← Real.log_lt_iff_lt_exp ht0]
  linarith

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- **The bound for every admissible `δ`, with one condition.** Let `q = p^(k+2)` and
`h = p^(k+1)`, and let the indices and `A ⊆ Z_q^n` be as in `card_le_four_indices`. If
`δ ≥ 0` and `0 < t ≤ 1` satisfy `(φ(t) ψ(t))² t^(-4δ) ≤ p`, with `φ(t) = ∑_{i<p} t^i` and
`ψ(t) = ∑_{i<h/p} t^((p-1)i)`, then `|A| ≤ exp(-6δ²/(h²-1))^n · q^n`. This is
`card_le_of_admissible` without its second hypothesis. -/
theorem card_le_of_base_le (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1 + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1 + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1 + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False)
    (δ t : ℝ) (hδ : 0 ≤ δ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hadm : ((∑ i ∈ Finset.range p, t ^ i) *
        ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 * t ^ (-(4 * δ)) ≤ (p : ℝ)) :
    (A.card : ℝ) ≤ Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1))) ^ Fintype.card C *
      ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C :=
  card_le_of_admissible i₀ i₁ i₂ i₃ h01 h02 h13 A hA δ t hδ ht0 ht1 hadm
    (lt_exp_of_base_le hδ ht0 ht1 hadm).le

end NotCloseToOne

/-! ### The hypotheses of the paper -/

section Paper

/-- **Admissible `δ` (Section 6).** For `q = p^m` and `h = q/p`, the number `δ > 0` is
admissible for `q` if `t^(-4δ) φ(t)² ψ(t)² ≤ p` for some `0 < t < 1`, where
`φ(t) = ∑_{i<p} t^i` and `ψ(t) = ∑_{i<h/p} t^((p-1)i)`. -/
def Admissible (p q : ℕ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    t ^ (-(4 * δ)) * (∑ i ∈ Finset.range p, t ^ i) ^ 2 *
      (∑ i ∈ Finset.range (q / p / p), t ^ ((p - 1) * i)) ^ 2 ≤ (p : ℝ)

/-- **The index sets of Theorem 2.** `I` consists of four elements of `Z_q`, two in each of
two residue classes modulo `p`. The classes are those of the representatives `a` and `b`. -/
def TwoInEachOfTwoClasses (p : ℕ) {q : ℕ} (I : Finset (ZMod q)) : Prop :=
  I.card = 4 ∧ ∃ a b : ℕ, a ≠ b ∧
    (I.filter fun i => i.val % p = a).card = 2 ∧ (I.filter fun i => i.val % p = b).card = 2

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {C : Type*}

/-- Two elements of `Z_q` differ by a multiple of `p` exactly when their representatives are
congruent modulo `p`. -/
theorem dvd_val_sub_iff (x y : ZMod (p ^ (k + 1))) :
    p ∣ (x - y).val ↔ x.val % p = y.val % p := by
  rw [dvd_val_iff, map_sub, sub_eq_zero, ZMod.castHom_apply, ZMod.castHom_apply,
    ← ZMod.natCast_val, ← ZMod.natCast_val, ZMod.natCast_eq_natCast_iff']

/-- A set `I` as in Theorem 2 can be listed as `i₀, i₁, i₂, i₃` with `i₂ ≡ i₀`, `i₃ ≡ i₁` and
`i₁ ≢ i₀` modulo `p`, and a set `A` without a copy of `I` with a step of order `q` has no four
points `x + i₀ d, …, x + i₃ d` with such a step. -/
theorem exists_indices_of_set (I : Finset (ZMod (p ^ (k + 1))))
    (hI : TwoInEachOfTwoClasses p I) (A : Finset (C → ZMod (p ^ (k + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1)), addOrderOf d = p ^ (k + 1) →
      ¬ ∀ i ∈ I, x + i • d ∈ A) :
    ∃ i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1)),
      ¬ p ∣ (i₁ - i₀).val ∧ p ∣ (i₂ - i₀).val ∧ p ∣ (i₃ - i₁).val ∧
      ∀ x d : C → ZMod (p ^ (k + 1)), addOrderOf d = p ^ (k + 1) →
        x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False := by
  classical
  obtain ⟨h4, a, b, hab, ha, hb⟩ := hI
  obtain ⟨i₀, i₂, -, eA⟩ := Finset.card_eq_two.1 ha
  obtain ⟨i₁, i₃, -, eB⟩ := Finset.card_eq_two.1 hb
  have hmemA : ∀ i, i = i₀ ∨ i = i₂ → i.val % p = a := by
    intro i hi
    have h : i ∈ I.filter fun i => i.val % p = a := by
      rw [eA, Finset.mem_insert, Finset.mem_singleton]
      exact hi
    exact (Finset.mem_filter.1 h).2
  have hmemB : ∀ i, i = i₁ ∨ i = i₃ → i.val % p = b := by
    intro i hi
    have h : i ∈ I.filter fun i => i.val % p = b := by
      rw [eB, Finset.mem_insert, Finset.mem_singleton]
      exact hi
    exact (Finset.mem_filter.1 h).2
  have m0 := hmemA i₀ (Or.inl rfl)
  have m2 := hmemA i₂ (Or.inr rfl)
  have m1 := hmemB i₁ (Or.inl rfl)
  have m3 := hmemB i₃ (Or.inr rfl)
  have hdisj : Disjoint (I.filter fun i => i.val % p = a) (I.filter fun i => i.val % p = b) :=
    Finset.disjoint_filter.2 fun x _ hx hx' => hab (hx.symm.trans hx')
  have hU : (I.filter fun i => i.val % p = a) ∪ (I.filter fun i => i.val % p = b) = I := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
    rw [Finset.card_union_of_disjoint hdisj, ha, hb, h4]
  refine ⟨i₀, i₁, i₂, i₃, ?_, ?_, ?_, ?_⟩
  · rw [dvd_val_sub_iff, m1, m0]
    exact fun h => hab h.symm
  · rw [dvd_val_sub_iff, m2, m0]
  · rw [dvd_val_sub_iff, m3, m1]
  · intro x d hd h0 h1 h2 h3
    refine hA x d hd fun i hi => ?_
    rw [← hU, eA, eB, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with (rfl | rfl) | (rfl | rfl)
    · exact h0
    · exact h2
    · exact h1
    · exact h3

variable [Fintype C] [DecidableEq C]

omit [Fact p.Prime] in
/-- A bound `|A| ≤ exp(-c)^n q^n` is the bound `|A|/q^n ≤ exp(-cn)` on the density. -/
theorem density_le_of_card_le {q : ℝ} (hq : 0 < q) {a c : ℝ} (n : ℕ)
    (h : a ≤ Real.exp (-c) ^ n * q ^ n) : a / q ^ n ≤ Real.exp (-(c * n)) := by
  rw [div_le_iff₀ (pow_pos hq n), ← neg_mul, mul_comm (-c) (n : ℝ), Real.exp_nat_mul]
  exact h

/-- **The bound for every admissible `δ`, for a set of indices.** Let `q = p^(k+2)` and
`h = p^(k+1)`, let `I ⊆ Z_q` have two elements in each of two classes modulo `p`, and let
`A ⊆ Z_q^n` contain no set `{x + i d : i ∈ I}` with `d` of additive order `q`. Then
`|A|/q^n ≤ exp(-6δ²n/(h²-1))` for every `δ` that is admissible for `q`. -/
theorem density_le_of_admissible_set (I : Finset (ZMod (p ^ (k + 1 + 1))))
    (hI : TwoInEachOfTwoClasses p I) (A : Finset (C → ZMod (p ^ (k + 1 + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1 + 1)), addOrderOf d = p ^ (k + 1 + 1) →
      ¬ ∀ i ∈ I, x + i • d ∈ A)
    {δ : ℝ} (hδ : Admissible p (p ^ (k + 1 + 1)) δ) :
    (A.card : ℝ) / ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C ≤
      Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1) * Fintype.card C)) := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨i₀, i₁, i₂, i₃, h01, h02, h13, hA'⟩ := exists_indices_of_set I hI A hA
  obtain ⟨hδ0, t, ht0, ht1, hadm⟩ := hδ
  have eN : p ^ (k + 1 + 1) / p / p = p ^ k := by
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos, pow_succ, Nat.mul_div_cancel _ hp.pos]
  rw [eN] at hadm
  have hadm' : ((∑ i ∈ Finset.range p, t ^ i) *
      ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 * t ^ (-(4 * δ)) ≤ (p : ℝ) := by
    have e : ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i =
        ∑ i ∈ Finset.range (p ^ k), t ^ ((p - 1) * i) :=
      Finset.sum_congr rfl fun i _ => (pow_mul t (p - 1) i).symm
    rw [e, mul_pow]
    linarith
  exact density_le_of_card_le (pow_pos hp0 _) _
    (card_le_of_base_le i₀ i₁ i₂ i₃ h01 h02 h13 A
      (fun x d hd => hA' x d ((addOrderOf_eq_prime_pow_iff d).2 hd)) δ t hδ0.le ht0 ht1.le hadm')

/-- **The first bound, for a set of indices.** Under the hypotheses of
`density_le_of_admissible_set`, `|A|/q^n ≤ exp(-κ_p n/(h²-1))`. -/
theorem density_le_first_bound_set (I : Finset (ZMod (p ^ (k + 1 + 1))))
    (hI : TwoInEachOfTwoClasses p I) (A : Finset (C → ZMod (p ^ (k + 1 + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1 + 1)), addOrderOf d = p ^ (k + 1 + 1) →
      ¬ ∀ i ∈ I, x + i • d ∈ A) :
    (A.card : ℝ) / ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C ≤
      Real.exp (-(kappa p / (((p : ℝ) ^ (k + 1)) ^ 2 - 1) * Fintype.card C)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨i₀, i₁, i₂, i₃, h01, h02, h13, hA'⟩ := exists_indices_of_set I hI A hA
  exact density_le_of_card_le (pow_pos hp0 _) _
    (card_le_first_bound i₀ i₁ i₂ i₃ h01 h02 h13 A hA')

end Paper

/-! ### Table 2 -/

section TableTwo

/-- Admissibility from a rational certificate. With `δ = a/(4b)`, it suffices to find
`0 < t < 1` and `r` with `(1/t)^a ≤ r^b` and `(φ(t) ψ(t))² r ≤ p`. -/
theorem admissible_of_certificate (p q a b : ℕ) (ha : 0 < a) (hb : 0 < b) (t r : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) (hr : 0 < r) (hpow : (1 / t) ^ a ≤ r ^ b)
    (hnum : ((∑ i ∈ Finset.range p, t ^ i) *
        ∑ i ∈ Finset.range (q / p / p), t ^ ((p - 1) * i)) ^ 2 * r ≤ (p : ℝ)) :
    Admissible p q ((a : ℝ) / (4 * b)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have he : -(4 * ((a : ℝ) / (4 * b))) = -((a : ℝ) / b) := by
    field_simp
  have h1 := rpow_neg_le_of_pow_le ht0 hr a b hb hpow
  refine ⟨by positivity, t, ht0, ht1, ?_⟩
  rw [he]
  calc t ^ (-((a : ℝ) / b)) * (∑ i ∈ Finset.range p, t ^ i) ^ 2 *
        (∑ i ∈ Finset.range (q / p / p), t ^ ((p - 1) * i)) ^ 2
      = ((∑ i ∈ Finset.range p, t ^ i) *
          ∑ i ∈ Finset.range (q / p / p), t ^ ((p - 1) * i)) ^ 2 * t ^ (-((a : ℝ) / b)) := by
        ring
    _ ≤ ((∑ i ∈ Finset.range p, t ^ i) *
          ∑ i ∈ Finset.range (q / p / p), t ^ ((p - 1) * i)) ^ 2 * r :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ ≤ _ := hnum

/-- `δ = 11/200` is admissible for `q = 4`, with `t = 3/25`. -/
theorem admissible_four : Admissible 2 4 (11 / 200) := by
  have h := admissible_of_certificate 2 4 11 50 (by norm_num) (by norm_num) (3 / 25) (169 / 106)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ])
  have e : (((11 : ℕ) : ℝ) / (4 * ((50 : ℕ) : ℝ))) = 11 / 200 := by norm_num
  rwa [e] at h

set_option exponentiation.threshold 675 in
/-- `δ = 26/625` is admissible for `q = 8`, with `t = 1/25`. -/
theorem admissible_eight : Admissible 2 8 (26 / 625) := by
  have h := admissible_of_certificate 2 8 104 625 (by norm_num) (by norm_num) (1 / 25) (94 / 55)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ])
  have e : (((104 : ℕ) : ℝ) / (4 * ((625 : ℕ) : ℝ))) = 26 / 625 := by norm_num
  rwa [e] at h

set_option exponentiation.threshold 1300 in
/-- `δ = 207/5000` is admissible for `q = 16`, with `t = 1/25`. -/
theorem admissible_sixteen : Admissible 2 16 (207 / 5000) := by
  have h := admissible_of_certificate 2 16 207 1250 (by norm_num) (by norm_num) (1 / 25)
    (288 / 169) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ])
  have e : (((207 : ℕ) : ℝ) / (4 * ((1250 : ℕ) : ℝ))) = 207 / 5000 := by norm_num
  rwa [e] at h

/-- `δ = 13/125` is admissible for `q = 9`, with `t = 19/100`. -/
theorem admissible_nine : Admissible 3 9 (13 / 125) := by
  have h := admissible_of_certificate 3 9 52 125 (by norm_num) (by norm_num) (19 / 100)
    (439 / 220) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ])
  have e : (((52 : ℕ) : ℝ) / (4 * ((125 : ℕ) : ℝ))) = 13 / 125 := by norm_num
  rwa [e] at h

/-- `δ = 97/1000` is admissible for `q = 27`, with `t = 7/50`. -/
theorem admissible_twenty_seven : Admissible 3 27 (97 / 1000) := by
  have h := admissible_of_certificate 3 27 97 250 (by norm_num) (by norm_num) (7 / 50)
    (193 / 90) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ])
  have e : (((97 : ℕ) : ℝ) / (4 * ((250 : ℕ) : ℝ))) = 97 / 1000 := by norm_num
  rwa [e] at h

/-- `δ = 3/16` is admissible for `q = 25`, with `t = 7/25`. -/
theorem admissible_twenty_five : Admissible 5 25 (3 / 16) := by
  have h := admissible_of_certificate 5 25 3 4 (by norm_num) (by norm_num) (7 / 25) (13 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ])
  have e : (((3 : ℕ) : ℝ) / (4 * ((4 : ℕ) : ℝ))) = 3 / 16 := by norm_num
  rwa [e] at h

/-- `δ = 129/500` is admissible for `q = 49`, with `t = 17/50`. -/
theorem admissible_forty_nine : Admissible 7 49 (129 / 500) := by
  have h := admissible_of_certificate 7 49 129 125 (by norm_num) (by norm_num) (17 / 50)
    (61 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ])
  have e : (((129 : ℕ) : ℝ) / (4 * ((125 : ℕ) : ℝ))) = 129 / 500 := by norm_num
  rwa [e] at h

/-- `δ = 47/125` is admissible for `q = 121`, with `t = 43/100`. -/
theorem admissible_one_hundred_twenty_one : Admissible 11 121 (47 / 125) := by
  have h := admissible_of_certificate 11 121 188 125 (by norm_num) (by norm_num) (43 / 100)
    (25 / 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ])
  have e : (((188 : ℕ) : ℝ) / (4 * ((125 : ℕ) : ℝ))) = 47 / 125 := by norm_num
  rwa [e] at h

/-- **Table 2.** The eight values of `δ` listed in the paper are admissible for their `q`. -/
theorem table_two_admissible :
    Admissible 2 4 (11 / 200) ∧ Admissible 2 8 (26 / 625) ∧ Admissible 2 16 (207 / 5000) ∧
    Admissible 3 9 (13 / 125) ∧ Admissible 3 27 (97 / 1000) ∧ Admissible 5 25 (3 / 16) ∧
    Admissible 7 49 (129 / 500) ∧ Admissible 11 121 (47 / 125) :=
  ⟨admissible_four, admissible_eight, admissible_sixteen, admissible_nine,
    admissible_twenty_seven, admissible_twenty_five, admissible_forty_nine,
    admissible_one_hundred_twenty_one⟩

end TableTwo

/-! ### Theorem 2 -/

section TheoremOne

/-- An admissible `δ` satisfies `4δ < p - 1`. -/
theorem four_mul_lt_of_admissible {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) {δ : ℝ}
    (hδ : Admissible p (p ^ m) δ) : 4 * δ < (p : ℝ) - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 + 1 := ⟨m - 2, by omega⟩
  obtain ⟨hδ0, t, ht0, ht1, hadm⟩ := hδ
  have eN : p ^ (k + 1 + 1) / p / p = p ^ k := by
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos, pow_succ, Nat.mul_div_cancel _ hp.pos]
  rw [eN] at hadm
  have hadm' : ((∑ i ∈ Finset.range p, t ^ i) *
      ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 * t ^ (-(4 * δ)) ≤ (p : ℝ) := by
    have e : ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i =
        ∑ i ∈ Finset.range (p ^ k), t ^ ((p - 1) * i) :=
      Finset.sum_congr rfl fun i _ => (pow_mul t (p - 1) i).symm
    rw [e, mul_pow]
    linarith
  exact (lt_neg_log_of_base_le hp (pow_pos hp.pos k) hδ0.le ht0 ht1.le le_rfl hadm').1

/-- **Theorem 2.** Let `p` be prime, `m ≥ 2`, `q = p^m` and `h = q/p`. Let `I` consist of
four indices in `Z_q`, two in each of two residue classes modulo `p`. Suppose `A ⊆ Z_q^n`
contains no set `{x + i d : i ∈ I}` with `d` of additive order `q`. Then

  `|A|/q^n ≤ exp(-κ_p n/(h²-1))`,   `κ_2 = 1/100`,   `κ_p = (√p - 1)²/10` for odd `p`,

and `|A|/q^n ≤ exp(-6δ²n/(h²-1))` for every `δ` that is admissible for `q`. For `q = 4`,
`|A|/4^n ≤ exp(-121n/20000)`. -/
theorem two_class_bound {p m q h n : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hq : q = p ^ m)
    (hh : h = q / p) (I : Finset (ZMod q)) (hI : TwoInEachOfTwoClasses p I)
    (A : Finset (Fin n → ZMod q))
    (hA : ∀ x d : Fin n → ZMod q, addOrderOf d = q → ¬ ∀ i ∈ I, x + i • d ∈ A) :
    (A.card : ℝ) / (q : ℝ) ^ n ≤ Real.exp (-(kappa p * n / ((h : ℝ) ^ 2 - 1))) ∧
    (∀ δ : ℝ, Admissible p q δ →
      (A.card : ℝ) / (q : ℝ) ^ n ≤ Real.exp (-(6 * δ ^ 2 * n / ((h : ℝ) ^ 2 - 1)))) ∧
    (q = 4 → (A.card : ℝ) / (q : ℝ) ^ n ≤ Real.exp (-(121 * n / 20000))) := by
  subst hq
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 + 1 := ⟨m - 2, by omega⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have eh : p ^ (k + 1 + 1) / p = p ^ (k + 1) := by
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  subst hh
  rw [eh]
  have hadm : ∀ δ : ℝ, Admissible p (p ^ (k + 1 + 1)) δ →
      (A.card : ℝ) / ((p ^ (k + 1 + 1) : ℕ) : ℝ) ^ n ≤
        Real.exp (-(6 * δ ^ 2 * n / (((p ^ (k + 1) : ℕ) : ℝ) ^ 2 - 1))) := by
    intro δ hδ
    have h := density_le_of_admissible_set I hI A hA hδ
    rw [Fintype.card_fin] at h
    have e : 6 * δ ^ 2 * (n : ℝ) / (((p ^ (k + 1) : ℕ) : ℝ) ^ 2 - 1) =
        6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1) * n := by
      push_cast
      ring
    rw [e]
    exact_mod_cast h
  refine ⟨?_, hadm, ?_⟩
  · have h := density_le_first_bound_set I hI A hA
    rw [Fintype.card_fin] at h
    have e : kappa p * (n : ℝ) / (((p ^ (k + 1) : ℕ) : ℝ) ^ 2 - 1) =
        kappa p / (((p : ℝ) ^ (k + 1)) ^ 2 - 1) * n := by
      push_cast
      ring
    rw [e]
    exact_mod_cast h
  · intro h4
    have hp2 : p = 2 := by
      have hdvd : p ∣ 2 ^ 2 := by
        have : p ∣ p ^ (k + 1 + 1) := dvd_pow_self p (Nat.succ_ne_zero _)
        rw [h4] at this
        exact this
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hdvd)
    subst hp2
    have hk : k = 0 := by
      have h5 : 2 ^ (k + 1 + 1) = 2 ^ 2 := h4
      have := Nat.pow_right_injective (le_refl 2) h5
      omega
    subst hk
    have h := hadm (11 / 200) admissible_four
    have e : 6 * (11 / 200 : ℝ) ^ 2 * (n : ℝ) / (((2 ^ (0 + 1) : ℕ) : ℝ) ^ 2 - 1) =
        121 * n / 20000 := by
      norm_num
      ring
    rwa [e] at h

/-- **Condition `(∗∗)` gives admissibility for every `m`.** If `δ > 0` and `t` satisfy
`FirstBoundParams p δ t`, then `δ` is admissible for every `q`, because
`ψ(t) ≤ 1/(1 - t^(p-1))` for any number of terms. -/
theorem admissible_of_params {p : ℕ} (hp : p.Prime) {δ t : ℝ} (hpar : FirstBoundParams p δ t)
    (hδ0 : 0 < δ) (q : ℕ) : Admissible p q δ := by
  obtain ⟨-, ht0, ht1, hcond, -⟩ := hpar
  have hpk : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hs0 : 0 ≤ t ^ (p - 1) := pow_nonneg ht0.le _
  have hs1 : t ^ (p - 1) ≤ t := (pow_le_pow_of_le_one ht0.le ht1.le hpk).trans_eq (pow_one t)
  have hG : 0 < (1 - t) * (1 - t ^ (p - 1)) := mul_pos (by linarith) (by linarith)
  have g1 : (∑ i ∈ Finset.range p, t ^ i) * (1 - t) = 1 - t ^ p := geom_sum_mul_neg t p
  have g2 := geom_bound (t ^ (p - 1)) hs0 (q / p / p)
  have hψ : 0 ≤ ∑ i ∈ Finset.range (q / p / p), (t ^ (p - 1)) ^ i :=
    Finset.sum_nonneg fun i _ => pow_nonneg hs0 i
  have hT : 0 ≤ t ^ (-(4 * δ)) := Real.rpow_nonneg ht0.le _
  have htp : 0 ≤ 1 - t ^ p := by
    have : t ^ p ≤ 1 := pow_le_one₀ ht0.le ht1.le
    linarith
  have e : ∑ i ∈ Finset.range (q / p / p), t ^ ((p - 1) * i) =
      ∑ i ∈ Finset.range (q / p / p), (t ^ (p - 1)) ^ i :=
    Finset.sum_congr rfl fun i _ => pow_mul t (p - 1) i
  refine ⟨hδ0, t, ht0, ht1, ?_⟩
  rw [e]
  refine le_of_mul_le_mul_right ?_ (pow_pos hG 2)
  have h3 : (1 - t ^ p) * ((1 - t ^ (p - 1)) *
      ∑ i ∈ Finset.range (q / p / p), (t ^ (p - 1)) ^ i) ≤ (1 - t ^ p) * 1 :=
    mul_le_mul_of_nonneg_left g2 htp
  have h4 := pow_le_pow_left₀ (mul_nonneg htp (mul_nonneg (by linarith) hψ)) h3 2
  calc t ^ (-(4 * δ)) * (∑ i ∈ Finset.range p, t ^ i) ^ 2 *
        (∑ i ∈ Finset.range (q / p / p), (t ^ (p - 1)) ^ i) ^ 2 *
        ((1 - t) * (1 - t ^ (p - 1))) ^ 2
      = (((∑ i ∈ Finset.range p, t ^ i) * (1 - t)) * ((1 - t ^ (p - 1)) *
          ∑ i ∈ Finset.range (q / p / p), (t ^ (p - 1)) ^ i)) ^ 2 * t ^ (-(4 * δ)) := by ring
    _ = ((1 - t ^ p) * ((1 - t ^ (p - 1)) *
          ∑ i ∈ Finset.range (q / p / p), (t ^ (p - 1)) ^ i)) ^ 2 * t ^ (-(4 * δ)) := by
        rw [g1]
    _ ≤ ((1 - t ^ p) * 1) ^ 2 * t ^ (-(4 * δ)) := mul_le_mul_of_nonneg_right h4 hT
    _ = (1 - t ^ p) ^ 2 * t ^ (-(4 * δ)) := by rw [mul_one]
    _ ≤ _ := hcond

/-- The constant `κ_p` is positive. -/
theorem kappa_pos {p : ℕ} (hp : p.Prime) : 0 < kappa p := by
  unfold kappa
  split_ifs with h2
  · norm_num
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have h1 : 1 < Real.sqrt (p : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have h3 : 0 < Real.sqrt (p : ℝ) - 1 := by linarith
    positivity

/-- **The first bound is a case of the second.** For every prime `p` and every `q` there is a
`δ` that is admissible for `q` with `6δ² ≥ κ_p`. -/
theorem exists_admissible_kappa {p : ℕ} (hp : p.Prime) (q : ℕ) :
    ∃ δ : ℝ, Admissible p q δ ∧ kappa p ≤ 6 * δ ^ 2 := by
  obtain ⟨δ, t, hpar, hκ⟩ := exists_params p hp
  have hκ0 := kappa_pos hp
  have hδ0 : 0 < δ := by
    rcases eq_or_lt_of_le hpar.1 with h | h
    · rw [← h] at hκ
      norm_num at hκ
      linarith
    · exact h
  exact ⟨δ, admissible_of_params hp hpar hδ0 q, hκ⟩

/-- **Four distinct terms in arithmetic progression in `Z_4^n`.** This is `two_class_bound` for
`q = 4` and `I = {0, 1, 2, 3}`, and shows that the hypotheses of `two_class_bound` can be met. -/
theorem density_le_progressions_mod_four {n : ℕ} (A : Finset (Fin n → ZMod 4))
    (hA : ∀ x d : Fin n → ZMod 4, addOrderOf d = 4 →
      ¬ ∀ i ∈ ({0, 1, 2, 3} : Finset (ZMod 4)), x + i • d ∈ A) :
    (A.card : ℝ) / (4 : ℝ) ^ n ≤ Real.exp (-(121 * n / 20000)) := by
  have hI : TwoInEachOfTwoClasses 2 ({0, 1, 2, 3} : Finset (ZMod 4)) :=
    ⟨by decide, 0, 1, by decide, by decide, by decide⟩
  have h := (two_class_bound (p := 2) (m := 2) (q := 4) (h := 2) Nat.prime_two le_rfl
    (by norm_num) (by norm_num) _ hI A hA).2.2 rfl
  exact_mod_cast h

end TheoremOne

end FullOrder

#print axioms FullOrder.sq_mul_pow_le_sq_geom_sum
#print axioms FullOrder.log_le_of_base_le
#print axioms FullOrder.lt_neg_log_of_base_le
#print axioms FullOrder.lt_exp_of_base_le
#print axioms FullOrder.card_le_of_base_le
#print axioms FullOrder.dvd_val_sub_iff
#print axioms FullOrder.exists_indices_of_set
#print axioms FullOrder.density_le_of_card_le
#print axioms FullOrder.density_le_of_admissible_set
#print axioms FullOrder.density_le_first_bound_set
#print axioms FullOrder.admissible_of_certificate
#print axioms FullOrder.admissible_four
#print axioms FullOrder.admissible_eight
#print axioms FullOrder.admissible_sixteen
#print axioms FullOrder.admissible_nine
#print axioms FullOrder.admissible_twenty_seven
#print axioms FullOrder.admissible_twenty_five
#print axioms FullOrder.admissible_forty_nine
#print axioms FullOrder.admissible_one_hundred_twenty_one
#print axioms FullOrder.table_two_admissible
#print axioms FullOrder.four_mul_lt_of_admissible
#print axioms FullOrder.two_class_bound
#print axioms FullOrder.admissible_of_params
#print axioms FullOrder.kappa_pos
#print axioms FullOrder.exists_admissible_kappa
#print axioms FullOrder.density_le_progressions_mod_four
