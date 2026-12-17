/-
The count of Section 6 and the rank bound in the form of inequalities (6) and (8).

The number of tuples allowed by the slack inequality (7) is bounded by a generating function,
which factors over the coordinates into `φ(t)^2 ψ(t)^2` with
`φ(t) = ∑_{i<p} t^i` and `ψ(t) = ∑_{i<h} t^((p-1) i)`, `h = p^k`. Combined with `Cyclic.lean`
this gives, for a set `A ⊆ Z_q^n` without the four-point pattern and any `0 < t ≤ 1`,

  `|A| ≤ 2E · p^n + t^(-(4D - 2W)) (φ(t) ψ(t))^(2n) · h^n`,   `W = (h - 1) n`.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Cyclic
import Costs

namespace FullOrder

/-! ### Geometric sums over digits -/

section Geometric

variable {R : Type*} [CommSemiring R]

theorem sum_range_mul_pow (s : R) (a b : ℕ) :
    ∑ i ∈ Finset.range (a * b), s ^ i =
      (∑ i ∈ Finset.range a, s ^ i) * ∑ e ∈ Finset.range b, (s ^ a) ^ e := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pow_add, ← pow_mul, mul_comm]

/-- In base `p`, the exponents `∑_j e_j p^j` with digits `e_j < p` take each value below `p^k`
once. As an identity of generating functions. -/
theorem prod_digit_geom (s : R) (p k : ℕ) :
    ∏ j ∈ Finset.range k, ∑ e ∈ Finset.range p, (s ^ p ^ j) ^ e =
      ∑ i ∈ Finset.range (p ^ k), s ^ i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ih, pow_succ, sum_range_mul_pow]

end Geometric

section Count

variable (p : ℕ) [Fact p.Prime] (k : ℕ) (C : Type*) [Fintype C] [DecidableEq C]

/-- The cost of the exponents of a foreign monomial in the slack inequality (7). An exponent
of a residue digit costs one and an exponent of a suffix digit in layer `j` costs
`(p - 1) p^j`. -/
def costWt : C ⊕ (Fin k × C) → ℕ := Sum.elim (fun _ => 1) fun v => (p - 1) * p ^ (v.1 : ℕ)

variable {p k C}

omit [Fact p.Prime] [DecidableEq C] in
theorem wdeg_costWt (μ : C ⊕ (Fin k × C) → ℕ) :
    wdeg (costWt p k C) μ =
      ∑ c, μ (Sum.inl c) + (p - 1) * wdeg (wtOwn p k C) fun v => μ (Sum.inr v) := by
  unfold wdeg
  rw [Fintype.sum_sum_type, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun c _ => by simp [costWt]
  · refine Finset.sum_congr rfl fun v _ => ?_
    simp only [costWt, wtOwn, Sum.elim_inr]
    ring

omit [DecidableEq C] in
/-- The largest weight of a reduced suffix monomial is `W = (h - 1) n`. -/
theorem fullWeight_eq : fullWeight p k C = Fintype.card C * (p ^ k - 1) := by
  have hgeom : ∀ j : ℕ, (p - 1) * ∑ i ∈ Finset.range j, p ^ i = p ^ j - 1 := by
    intro j
    have h := lower_layers_weight (p - 1) j
    rw [Nat.sub_add_cancel (Fact.out : p.Prime).one_le] at h
    rw [Finset.mul_sum]
    omega
  unfold fullWeight wtOwn
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => p ^ j) k, mul_left_comm, hgeom]

omit [Fact p.Prime] in
/-- **The generating function of the costs (Section 6).** It factors over the coordinates. -/
theorem sum_pow_cost (t : ℝ) :
    ∑ μ : C ⊕ (Fin k × C) → Fin p, t ^ wdeg (costWt p k C) (fun i => (μ i : ℕ)) =
      ((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^
        Fintype.card C := by
  have h1 : ∀ μ : C ⊕ (Fin k × C) → Fin p, t ^ wdeg (costWt p k C) (fun i => (μ i : ℕ)) =
      ∏ i, t ^ (costWt p k C i * (μ i : ℕ)) := by
    intro μ
    unfold wdeg
    rw [Finset.prod_pow_eq_pow_sum]
  have h2 := Finset.prod_univ_sum (fun _ : C ⊕ (Fin k × C) => (Finset.univ : Finset (Fin p)))
    (fun i e => t ^ (costWt p k C i * (e : ℕ)))
  rw [Fintype.piFinset_univ] at h2
  have h3 : ∀ w : ℕ, ∑ e : Fin p, t ^ (w * (e : ℕ)) = ∑ e ∈ Finset.range p, (t ^ w) ^ e := by
    intro w
    rw [Fin.sum_univ_eq_sum_range (fun e => t ^ (w * e)) p]
    exact Finset.sum_congr rfl fun e _ => pow_mul t w e
  rw [Finset.sum_congr rfl fun μ _ => h1 μ, ← h2, Fintype.prod_sum_type]
  have hA : ∏ c : C, ∑ e : Fin p, t ^ (costWt p k C (Sum.inl c) * (e : ℕ)) =
      (∑ i ∈ Finset.range p, t ^ i) ^ Fintype.card C := by
    have : ∀ c : C, ∑ e : Fin p, t ^ (costWt p k C (Sum.inl c) * (e : ℕ)) =
        ∑ i ∈ Finset.range p, t ^ i := by
      intro c
      rw [h3]
      simp [costWt]
    rw [Finset.prod_congr rfl fun c _ => this c, Finset.prod_const, Finset.card_univ]
  have hB : ∏ v : Fin k × C, ∑ e : Fin p, t ^ (costWt p k C (Sum.inr v) * (e : ℕ)) =
      (∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ Fintype.card C := by
    have : ∀ v : Fin k × C, ∑ e : Fin p, t ^ (costWt p k C (Sum.inr v) * (e : ℕ)) =
        ∑ e ∈ Finset.range p, ((t ^ (p - 1)) ^ p ^ (v.1 : ℕ)) ^ e := by
      intro v
      rw [h3]
      simp only [costWt, Sum.elim_inr, pow_mul]
    rw [Finset.prod_congr rfl fun v _ => this v, Fintype.prod_prod_type]
    simp only [Finset.prod_const, Finset.card_univ]
    rw [Finset.prod_pow,
      Fin.prod_univ_eq_prod_range (fun j => ∑ e ∈ Finset.range p, ((t ^ (p - 1)) ^ p ^ j) ^ e) k,
      prod_digit_geom]
  rw [hA, hB, mul_pow]

omit [Fact p.Prime] in
/-- **The count of Section 6.** For `0 ≤ t ≤ 1`, the number of tuples allowed by the slack
inequality (7), times `t^(4D - 2W)`, is at most `(φ(t) ψ(t))^(2n)`. -/
theorem slackSet_card_mul_pow_le (D : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((slackSet p k C D).card : ℝ) * t ^ (4 * D - 2 * fullWeight p k C) ≤
      (((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^
        Fintype.card C) ^ 2 := by
  classical
  let cost : (C ⊕ (Fin k × C) → Fin p) × (C ⊕ (Fin k × C) → Fin p) → ℕ := fun x =>
    wdeg (costWt p k C) (fun i => (x.1 i : ℕ)) + wdeg (costWt p k C) (fun i => (x.2 i : ℕ))
  have hsub : slackSet p k C D ⊆
      Finset.univ.filter fun x => cost x ≤ 4 * D - 2 * fullWeight p k C := by
    intro x hx
    have h := (Finset.mem_filter.1 hx).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    show wdeg (costWt p k C) (fun i => (x.1 i : ℕ)) + wdeg (costWt p k C) (fun i => (x.2 i : ℕ)) ≤
      4 * D - 2 * fullWeight p k C
    rw [wdeg_costWt, wdeg_costWt]
    rw [mul_add] at h
    omega
  have h1 : ((slackSet p k C D).card : ℝ) ≤
      ((Finset.univ.filter fun x => cost x ≤ 4 * D - 2 * fullWeight p k C).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 := card_filter_mul_pow_le Finset.univ cost (4 * D - 2 * fullWeight p k C) t ht0 ht1
  have h3 : ∑ x : (C ⊕ (Fin k × C) → Fin p) × (C ⊕ (Fin k × C) → Fin p), t ^ cost x =
      (∑ μ : C ⊕ (Fin k × C) → Fin p, t ^ wdeg (costWt p k C) (fun i => (μ i : ℕ))) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => pow_add t _ _
  rw [h3, sum_pow_cost] at h2
  exact le_trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg ht0 _)) h2

/-- **The rank bound in the form of (6) and (8).** Let `q = p^(k+1)`, `h = p^k` and let
`i₀, i₁, i₂, i₃ ∈ Z_q` with `i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo `p`. If `A ⊆ Z_q^n`
contains no four points `x + i₀ d`, `x + i₁ d`, `x + i₂ d`, `x + i₃ d` with `d` nonzero
modulo `p` in some coordinate, then for every `D` and every real `0 < t ≤ 1`

  `|A| ≤ 2E · p^n + (φ(t) ψ(t))^(2n) / t^(4D - 2W) · h^n`,

where `E` is the number of reduced suffix monomials of weight above `D`, `W = (h - 1) n`,
`φ(t) = ∑_{i<p} t^i` and `ψ(t) = ∑_{i<h} t^((p-1) i)`. -/
theorem card_le_four_indices_real (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False)
    (D : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (A.card : ℝ) ≤ 2 * (highMonomials p k C D).card * (p : ℝ) ^ Fintype.card C +
      (((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^
        Fintype.card C) ^ 2 / t ^ (4 * D - 2 * (Fintype.card C * (p ^ k - 1))) *
        ((p : ℝ) ^ k) ^ Fintype.card C := by
  have h1 := card_le_four_indices i₀ i₁ i₂ i₃ h01 h02 h13 A hA D
  have h2 : (survivors p k C D).card ≤ (slackSet p k C D).card :=
    Finset.card_le_card (survivors_subset_slackSet D)
  have h3 := slackSet_card_mul_pow_le (p := p) (k := k) (C := C) D t ht0.le ht1
  rw [fullWeight_eq] at h3
  have htB : 0 < t ^ (4 * D - 2 * (Fintype.card C * (p ^ k - 1))) := pow_pos ht0 _
  have h4 : ((slackSet p k C D).card : ℝ) ≤
      (((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^
        Fintype.card C) ^ 2 / t ^ (4 * D - 2 * (Fintype.card C * (p ^ k - 1))) :=
    (le_div_iff₀ htB).2 h3
  have h5 : (A.card : ℝ) ≤ (p : ℝ) ^ Fintype.card C * (2 * (highMonomials p k C D).card) +
      ((survivors p k C D).card : ℝ) * (p : ℝ) ^ (k * Fintype.card C) := by
    exact_mod_cast h1
  have h6 : ((survivors p k C D).card : ℝ) ≤ ((slackSet p k C D).card : ℝ) := by
    exact_mod_cast h2
  have hpk : (0 : ℝ) ≤ (p : ℝ) ^ (k * Fintype.card C) := pow_nonneg (Nat.cast_nonneg p) _
  have h7 : ((survivors p k C D).card : ℝ) * (p : ℝ) ^ (k * Fintype.card C) ≤
      (((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^
        Fintype.card C) ^ 2 / t ^ (4 * D - 2 * (Fintype.card C * (p ^ k - 1))) *
        (p : ℝ) ^ (k * Fintype.card C) :=
    mul_le_mul_of_nonneg_right (h6.trans h4) hpk
  rw [← pow_mul (p : ℝ) k (Fintype.card C)]
  calc (A.card : ℝ) ≤ (p : ℝ) ^ Fintype.card C * (2 * (highMonomials p k C D).card) +
        ((survivors p k C D).card : ℝ) * (p : ℝ) ^ (k * Fintype.card C) := h5
    _ = 2 * (highMonomials p k C D).card * (p : ℝ) ^ Fintype.card C +
        ((survivors p k C D).card : ℝ) * (p : ℝ) ^ (k * Fintype.card C) := by ring
    _ ≤ _ := add_le_add_left h7 _

end Count

end FullOrder

#print axioms FullOrder.prod_digit_geom
#print axioms FullOrder.fullWeight_eq
#print axioms FullOrder.sum_pow_cost
#print axioms FullOrder.slackSet_card_mul_pow_le
#print axioms FullOrder.card_le_four_indices_real
