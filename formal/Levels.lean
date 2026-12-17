/-
The bound `exp(-6δ²n/(h²-1))` for every admissible `δ`.

Let `q = p^(k+2)` and `h = p^(k+1)`. Call `δ ≥ 0` admissible if for some `0 < t ≤ 1`

  `(φ(t) ψ(t))² t^(-4δ) ≤ p`,   `φ(t) = ∑_{i<p} t^i`,   `ψ(t) = ∑_{i<h/p} t^((p-1)i)`,

and `t ≤ exp(-3δ/(h²-1))`. Then a set `A ⊆ Z_q^n` without the four-point pattern has

  `|A| ≤ exp(-6δ²/(h²-1))^n · q^n`.

Compared with the criterion of `Uniform.lean` the right side of the condition is `p` and not
`p · exp(-6δ²/(h²-1))`. The proof uses the degrees `D_j = ⌊((h-1)/2 + jδ/K) n⌋` for
`j = 1, …, K` at once. A residue whose fibre is large at level `j + 1` and small at level `j`
is counted by the rank bound at level `j + 1` and has a fibre of size at most `2E` at level
`j`. Summing over the levels gives `|A| ≤ (2K + 2) exp(-(6δ²/(h²-1) - 4δζ/K) n) q^n` with
`ζ = log(1/t)`. Cartesian powers remove the constant, and then `K` tends to infinity.

The condition `t ≤ exp(-3δ/(h²-1))` says that `t` is not close to one. It follows from the
first condition by the argument formalised in Admissible.lean.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Uniform

namespace FullOrder

/-! ### Fibres at several thresholds -/

section Fibres

variable {R Ω : Type*} [Fintype R] [DecidableEq R]

/-- **Counting with several thresholds.** Let `A ⊆ R × Ω`. Suppose every fibre has at most
`c 0` points, and for each `j` every fibre outside a set `S (j+1)` has at most `c (j+1)`
points. Then `|A| ≤ |R| c_K + ∑_{j<K} |S_{j+1}| c_j`. For `K = 1` this is the split (6). -/
theorem card_le_levels (A : Finset (R × Ω)) (c : ℕ → ℕ) (S : ℕ → Finset R)
    (h0 : ∀ r, (A.filter fun x => x.1 = r).card ≤ c 0)
    (hS : ∀ j r, r ∉ S (j + 1) → (A.filter fun x => x.1 = r).card ≤ c (j + 1)) (K : ℕ) :
    A.card ≤ Fintype.card R * c K + ∑ j ∈ Finset.range K, (S (j + 1)).card * c j := by
  classical
  have hfib : A.card = ∑ r : R, (A.filter fun x => x.1 = r).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have hle : ∀ K : ℕ, ∀ r : R, (A.filter fun x => x.1 = r).card ≤
      c K + ∑ j ∈ Finset.range K, if r ∈ S (j + 1) then c j else 0 := by
    intro K
    induction K with
    | zero =>
      intro r
      simpa using h0 r
    | succ K ih =>
      intro r
      rw [Finset.sum_range_succ]
      by_cases hr : r ∈ S (K + 1)
      · rw [if_pos hr]
        have := ih r
        omega
      · rw [if_neg hr]
        have := hS K r hr
        omega
  rw [hfib]
  refine (Finset.sum_le_sum fun r _ => hle K r).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 2
  ext r
  simp

end Fibres

/-! ### The rank bound at several degrees -/

section Digits

variable (p : ℕ) [Fact p.Prime] (k : ℕ) (C : Type*) [Fintype C] [DecidableEq C]

/-- The bound on a fibre that is small at level `j`. At level zero this is the number of all
suffixes, and at level `j + 1` it is `2E` for the degree `D (j + 1)`. -/
def levelCap (D : ℕ → ℕ) : ℕ → ℕ
  | 0 => p ^ ((k + 1) * Fintype.card C)
  | j + 1 => 2 * (highMonomials p (k + 1) C (D (j + 1))).card

variable {p k C}

/-- **The rank bound in digits at several degrees.** For a set of points in digits without
the pattern, any degrees `D 1, …, D K` and `N_j` the number of pairs in `survivorsTrim` at
degree `D j`,

  `|A| ≤ p^n · 2E_K + N_1 · h^n + ∑_{1 ≤ j < K} N_{j+1} · 2E_j`. -/
theorem card_le_levels_digits (a b : ℤ) (A : Finset (Residue p C × Suffix p (k + 1) C))
    (hA : ∀ (r s : Residue p C) (w z : Suffix p (k + 1) C), r ≠ s → (r, w) ∈ A →
      (s, z) ∈ A → (r, out a r w s z) ∈ A → (s, out (-b) s z r w) ∈ A → False)
    (D : ℕ → ℕ) (K : ℕ) :
    A.card ≤ p ^ Fintype.card C * levelCap p k C D K +
      ∑ j ∈ Finset.range K, (survivorsTrim p k C (D (j + 1))).card * levelCap p k C D j := by
  classical
  have h := card_le_levels A (levelCap p k C D)
    (fun j => Finset.univ.filter fun r : Residue p C =>
      2 * (highMonomials p (k + 1) C (D j)).card < (A.filter fun x => x.1 = r).card)
    (by
      intro r
      have h1 : (A.filter fun x => x.1 = r).card ≤
          (Finset.univ : Finset (Suffix p (k + 1) C)).card := by
        refine Finset.card_le_card_of_injOn (fun x => x.2) (fun x _ => Finset.mem_univ _) ?_
        intro x hx y hy hxy
        exact Prod.ext (((Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2).trans
          ((Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2).symm) hxy
      rwa [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_prod,
        Fintype.card_fin] at h1)
    (by
      intro j r hr
      exact not_lt.1 fun hlt => hr (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩))
    K
  rw [Fintype.card_fun, ZMod.card] at h
  exact h.trans (Nat.add_le_add_left (Finset.sum_le_sum fun j _ =>
    Nat.mul_le_mul_right _ (card_large_fibres_le_trim a b A hA (D (j + 1)))) _)

/-- The same for subsets of `Z_q^n`, `q = p^(k+2)`, under the hypotheses of
`card_le_four_indices`. -/
theorem card_le_levels_four_indices (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1 + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1 + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1 + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False)
    (D : ℕ → ℕ) (K : ℕ) :
    A.card ≤ p ^ Fintype.card C * levelCap p k C D K +
      ∑ j ∈ Finset.range K, (survivorsTrim p k C (D (j + 1))).card * levelCap p k C D j :=
  card_le_of_digit_bound (fun a b A' h => card_le_levels_digits a b A' h D K)
    i₀ i₁ i₂ i₃ h01 h02 h13 A hA

end Digits

/-! ### The analytic step -/

section Analytic

/-- The inequality between exponents at one level. Here `u` is the lower level `δ_j`,
`u + w` the upper level `δ_{j+1}`, `H = h² - 1` and `ζ = log(1/t)`. -/
theorem level_exponent_le {H δ ζ u w : ℝ} (hH : 0 < H) (huδ : u ≤ δ) (hζ : 3 * δ / H ≤ ζ) :
    -ζ * (4 * (δ - (u + w))) + -(6 * u ^ 2 / H) ≤ -(6 * δ ^ 2 / H) + 4 * ζ * w := by
  have hκ : 0 < 6 / H := by positivity
  have h1 : 6 / H * δ / 2 ≤ ζ := by
    have e : 3 * δ / H = 6 / H * δ / 2 := by ring
    linarith
  have h2 : 0 ≤ 4 * ζ - 6 / H * (δ + u) := by
    nlinarith [mul_nonneg hκ.le (sub_nonneg.2 huδ)]
  have h3 := mul_nonneg (sub_nonneg.2 huδ) h2
  have e : -(6 * δ ^ 2 / H) + 4 * ζ * w - (-ζ * (4 * (δ - (u + w))) + -(6 * u ^ 2 / H)) =
      (δ - u) * (4 * ζ - 6 / H * (δ + u)) := by ring
  linarith

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

/-- **The tail at the rate of the variance.** With `D = ⌊((h-1)/2 + δ) n⌋`,
`E ≤ (h · exp(-6δ²/(h²-1)))^n`. -/
theorem highMonomials_card_le_rate (δ : ℝ) (hδ : 0 ≤ δ) :
    ((highMonomials p k C ⌊(((p : ℝ) ^ k - 1) / 2 + δ) * Fintype.card C⌋₊).card : ℝ) ≤
      ((p : ℝ) ^ k * Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ k) ^ 2 - 1)))) ^ Fintype.card C := by
  have hh1 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_prime_pow_real
  have hden : 0 ≤ ((p : ℝ) ^ k) ^ 2 - 1 := by nlinarith
  have h := highMonomials_card_le_exp (p := p) (k := k) (C := C) δ
    (12 * δ / (((p : ℝ) ^ k) ^ 2 - 1)) (div_nonneg (by positivity) hden)
  rwa [tail_exponent_eq hh1 δ] at h

/-- **The count at a real level.** With `D = ⌊((h-1)/2 + δ) n⌋` and `h = p^(k+1)`, the number
of pairs in `survivorsTrim` is at most `((φ(t) ψ(t))² t^(-4δ))^n`. -/
theorem survivorsTrim_card_le_real (δ t : ℝ) (hδ : 0 ≤ δ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((survivorsTrim p k C ⌊(((p : ℝ) ^ (k + 1) - 1) / 2 + δ) * Fintype.card C⌋₊).card : ℝ) ≤
      (((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 *
        t ^ (-(4 * δ))) ^ Fintype.card C := by
  have h3 := survivorsTrim_card_mul_pow_le (p := p) (k := k) (C := C)
    ⌊(((p : ℝ) ^ (k + 1) - 1) / 2 + δ) * Fintype.card C⌋₊ t ht0.le ht1
  rw [fullWeight_eq] at h3
  have htB : 0 < t ^ (4 * ⌊(((p : ℝ) ^ (k + 1) - 1) / 2 + δ) * Fintype.card C⌋₊ -
      2 * (Fintype.card C * (p ^ (k + 1) - 1))) := pow_pos ht0 _
  exact ((le_div_iff₀ htB).2 h3).trans
    (rank_term_le (p := p) (k := k + 1) (C := C) δ t _ hδ ht0 ht1)

/-- **The bound with `K + 1` levels.** Let `q = p^(k+2)`, `h = p^(k+1)`, and let `δ ≥ 0`,
`0 < t ≤ 1` with `(φ(t) ψ(t))² t^(-4δ) ≤ p` and `t ≤ exp(-3δ/(h²-1))`. Then for every `K`

  `|A| ≤ (2(K+1) + 2) · exp(-6δ²/(h²-1) + 4δ log(1/t)/(K+1))^n · q^n`. -/
theorem card_le_levels_real (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1 + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1 + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1 + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False)
    (δ t : ℝ) (hδ : 0 ≤ δ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hadm : ((∑ i ∈ Finset.range p, t ^ i) *
        ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 * t ^ (-(4 * δ)) ≤ (p : ℝ))
    (hζ : t ≤ Real.exp (-(3 * δ / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)))) (K : ℕ) :
    (A.card : ℝ) ≤ (2 * ((K : ℝ) + 1) + 2) *
      Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)) +
        4 * δ * (-Real.log t) * (1 / ((K : ℝ) + 1))) ^ Fintype.card C *
      ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hh2 : (2 : ℝ) ≤ (p : ℝ) ^ (k + 1) :=
    le_trans hp2 (le_self_pow₀ (by linarith) (Nat.succ_ne_zero k))
  have hh0 : (0 : ℝ) < (p : ℝ) ^ (k + 1) := by linarith
  have hH : 0 < ((p : ℝ) ^ (k + 1)) ^ 2 - 1 := by nlinarith
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hζ' : 3 * δ / (((p : ℝ) ^ (k + 1)) ^ 2 - 1) ≤ -Real.log t := by
    have := (Real.log_le_iff_le_exp ht0).2 hζ
    linarith
  have hζ0 : 0 ≤ -Real.log t := le_trans (by positivity) hζ'
  have hX0 : 0 ≤ ((∑ i ∈ Finset.range p, t ^ i) *
      ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 := sq_nonneg _
  -- the degrees
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℕ, ∀ j : ℕ, D j =
      ⌊(((p : ℝ) ^ (k + 1) - 1) / 2 + δ * (j : ℝ) / ((K : ℝ) + 1)) * Fintype.card C⌋₊ :=
    ⟨_, fun _ => rfl⟩
  have hmain := card_le_levels_four_indices i₀ i₁ i₂ i₃ h01 h02 h13 A hA D (K + 1)
  have hmain' : (A.card : ℝ) ≤ (p : ℝ) ^ Fintype.card C * (levelCap p k C D (K + 1) : ℝ) +
      ∑ j ∈ Finset.range (K + 1),
        ((survivorsTrim p k C (D (j + 1))).card : ℝ) * (levelCap p k C D j : ℝ) := by
    exact_mod_cast hmain
  -- the cap at each level
  have hcap : ∀ j : ℕ, (levelCap p k C D j : ℝ) ≤
      2 * ((p : ℝ) ^ (k + 1) * Real.exp (-(6 * (δ * (j : ℝ) / ((K : ℝ) + 1)) ^ 2 /
        (((p : ℝ) ^ (k + 1)) ^ 2 - 1)))) ^ Fintype.card C := by
    intro j
    cases j with
    | zero =>
      have e : (levelCap p k C D 0 : ℝ) = ((p : ℝ) ^ (k + 1)) ^ Fintype.card C := by
        show ((p ^ ((k + 1) * Fintype.card C) : ℕ) : ℝ) = _
        rw [Nat.cast_pow, pow_mul]
      have e0 : -(6 * (δ * ((0 : ℕ) : ℝ) / ((K : ℝ) + 1)) ^ 2 /
          (((p : ℝ) ^ (k + 1)) ^ 2 - 1)) = 0 := by simp
      have hpos := pow_pos hh0 (Fintype.card C)
      rw [e, e0, Real.exp_zero, mul_one]
      linarith
    | succ j =>
      have h1 := highMonomials_card_le_rate (p := p) (k := k + 1) (C := C)
        (δ * ((j + 1 : ℕ) : ℝ) / ((K : ℝ) + 1)) (by positivity)
      rw [← hD (j + 1)] at h1
      have e : (levelCap p k C D (j + 1) : ℝ) =
          2 * ((highMonomials p (k + 1) C (D (j + 1))).card : ℝ) := by
        show ((2 * (highMonomials p (k + 1) C (D (j + 1))).card : ℕ) : ℝ) = _
        rw [Nat.cast_mul, Nat.cast_ofNat]
      rw [e]
      exact mul_le_mul_of_nonneg_left h1 zero_le_two
  -- the count at each level
  have hN : ∀ j : ℕ, ((survivorsTrim p k C (D (j + 1))).card : ℝ) ≤
      (((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 *
        t ^ (-(4 * (δ * ((j + 1 : ℕ) : ℝ) / ((K : ℝ) + 1))))) ^ Fintype.card C := by
    intro j
    have h1 := survivorsTrim_card_le_real (p := p) (k := k) (C := C)
      (δ * ((j + 1 : ℕ) : ℝ) / ((K : ℝ) + 1)) t (by positivity) ht0 ht1
    rwa [← hD (j + 1)] at h1
  -- one level
  have hbase : ∀ j ∈ Finset.range (K + 1),
      ((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 *
          t ^ (-(4 * (δ * ((j + 1 : ℕ) : ℝ) / ((K : ℝ) + 1)))) *
        ((p : ℝ) ^ (k + 1) * Real.exp (-(6 * (δ * (j : ℝ) / ((K : ℝ) + 1)) ^ 2 /
          (((p : ℝ) ^ (k + 1)) ^ 2 - 1)))) ≤
      (p : ℝ) * ((p : ℝ) ^ (k + 1) *
        Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)) +
          4 * δ * (-Real.log t) * (1 / ((K : ℝ) + 1)))) := by
    intro j hj
    have hjK : (j : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have huδ : δ * (j : ℝ) / ((K : ℝ) + 1) ≤ δ := by
      rw [div_le_iff₀ hK]
      nlinarith
    have esplit : δ * ((j + 1 : ℕ) : ℝ) / ((K : ℝ) + 1) =
        δ * (j : ℝ) / ((K : ℝ) + 1) + δ * (1 / ((K : ℝ) + 1)) := by
      push_cast
      ring
    have hexp := level_exponent_le hH huδ hζ' (w := δ * (1 / ((K : ℝ) + 1)))
    have ht : t ^ (-(4 * (δ * ((j + 1 : ℕ) : ℝ) / ((K : ℝ) + 1)))) =
        t ^ (-(4 * δ)) * Real.exp (Real.log t * (4 * (δ - (δ * (j : ℝ) / ((K : ℝ) + 1) +
          δ * (1 / ((K : ℝ) + 1)))))) := by
      rw [← Real.rpow_def_of_pos ht0, ← Real.rpow_add ht0, esplit]
      congr 1
      ring
    rw [ht]
    calc ((∑ i ∈ Finset.range p, t ^ i) * ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 *
          (t ^ (-(4 * δ)) * Real.exp (Real.log t * (4 * (δ - (δ * (j : ℝ) / ((K : ℝ) + 1) +
            δ * (1 / ((K : ℝ) + 1))))))) *
          ((p : ℝ) ^ (k + 1) * Real.exp (-(6 * (δ * (j : ℝ) / ((K : ℝ) + 1)) ^ 2 /
            (((p : ℝ) ^ (k + 1)) ^ 2 - 1))))
        = (((∑ i ∈ Finset.range p, t ^ i) *
            ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 * t ^ (-(4 * δ))) *
          ((p : ℝ) ^ (k + 1) * Real.exp (Real.log t * (4 * (δ - (δ * (j : ℝ) / ((K : ℝ) + 1) +
            δ * (1 / ((K : ℝ) + 1))))) + -(6 * (δ * (j : ℝ) / ((K : ℝ) + 1)) ^ 2 /
            (((p : ℝ) ^ (k + 1)) ^ 2 - 1)))) := by
          rw [Real.exp_add]
          ring
      _ ≤ _ := by
          refine mul_le_mul hadm (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hh0.le)
            (mul_nonneg hh0.le (Real.exp_pos _).le) hp0.le
          linear_combination hexp
  -- assembling
  have hTle : Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1))) ≤
      Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)) +
        4 * δ * (-Real.log t) * (1 / ((K : ℝ) + 1))) := by
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ 4 * δ * (-Real.log t) * (1 / ((K : ℝ) + 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ) hζ0) (by positivity)
    linarith
  have hT0 : 0 ≤ (p : ℝ) ^ (k + 1) * Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)) +
      4 * δ * (-Real.log t) * (1 / ((K : ℝ) + 1))) := mul_nonneg hh0.le (Real.exp_pos _).le
  have eK : δ * ((K + 1 : ℕ) : ℝ) / ((K : ℝ) + 1) = δ := by
    push_cast
    field_simp
  have hfirst : (p : ℝ) ^ Fintype.card C * (levelCap p k C D (K + 1) : ℝ) ≤
      2 * ((p : ℝ) * ((p : ℝ) ^ (k + 1) *
        Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)) +
          4 * δ * (-Real.log t) * (1 / ((K : ℝ) + 1))))) ^ Fintype.card C := by
    have h1 := hcap (K + 1)
    rw [eK] at h1
    have h2 := pow_le_pow_left₀ (mul_nonneg hh0.le (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left hTle hh0.le) (Fintype.card C)
    rw [mul_pow (p : ℝ)]
    have hpn : (0 : ℝ) ≤ (p : ℝ) ^ Fintype.card C := pow_nonneg hp0.le _
    nlinarith [mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two))
      hpn]
  have hsum : ∑ j ∈ Finset.range (K + 1),
      ((survivorsTrim p k C (D (j + 1))).card : ℝ) * (levelCap p k C D j : ℝ) ≤
      ∑ _j ∈ Finset.range (K + 1), 2 * ((p : ℝ) * ((p : ℝ) ^ (k + 1) *
        Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)) +
          4 * δ * (-Real.log t) * (1 / ((K : ℝ) + 1))))) ^ Fintype.card C := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hb := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hX0 (Real.rpow_nonneg ht0.le _))
      (mul_nonneg hh0.le (Real.exp_pos _).le)) (hbase j hj) (Fintype.card C)
    rw [mul_pow] at hb
    calc ((survivorsTrim p k C (D (j + 1))).card : ℝ) * (levelCap p k C D j : ℝ)
        ≤ (((∑ i ∈ Finset.range p, t ^ i) *
            ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 *
            t ^ (-(4 * (δ * ((j + 1 : ℕ) : ℝ) / ((K : ℝ) + 1))))) ^ Fintype.card C *
          (2 * ((p : ℝ) ^ (k + 1) * Real.exp (-(6 * (δ * (j : ℝ) / ((K : ℝ) + 1)) ^ 2 /
            (((p : ℝ) ^ (k + 1)) ^ 2 - 1)))) ^ Fintype.card C) :=
          mul_le_mul (hN j) (hcap j) (Nat.cast_nonneg _)
            (pow_nonneg (mul_nonneg hX0 (Real.rpow_nonneg ht0.le _)) _)
      _ ≤ _ := by linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  calc (A.card : ℝ) ≤ _ := hmain'
    _ ≤ 2 * ((p : ℝ) * ((p : ℝ) ^ (k + 1) *
          Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)) +
            4 * δ * (-Real.log t) * (1 / ((K : ℝ) + 1))))) ^ Fintype.card C +
        ((K + 1 : ℕ) : ℝ) * (2 * ((p : ℝ) * ((p : ℝ) ^ (k + 1) *
          Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)) +
            4 * δ * (-Real.log t) * (1 / ((K : ℝ) + 1))))) ^ Fintype.card C) :=
        add_le_add hfirst hsum
    _ = _ := by
        rw [pow_succ (p : ℝ) (k + 1), mul_pow, mul_pow, mul_pow]
        push_cast
        ring

/-- **The bound for every admissible `δ`.** Let `q = p^(k+2)` and `h = p^(k+1)`, and let the
indices and `A ⊆ Z_q^n` be as in `card_le_four_indices`. If `δ ≥ 0` and `0 < t ≤ 1` satisfy

  `(φ(t) ψ(t))² t^(-4δ) ≤ p`   and   `t ≤ exp(-3δ/(h²-1))`,

with `φ(t) = ∑_{i<p} t^i` and `ψ(t) = ∑_{i<h/p} t^((p-1)i)`, then
`|A| ≤ exp(-6δ²/(h²-1))^n · q^n`. -/
theorem card_le_of_admissible (i₀ i₁ i₂ i₃ : ZMod (p ^ (k + 1 + 1)))
    (h01 : ¬ p ∣ (i₁ - i₀).val) (h02 : p ∣ (i₂ - i₀).val) (h13 : p ∣ (i₃ - i₁).val)
    (A : Finset (C → ZMod (p ^ (k + 1 + 1))))
    (hA : ∀ x d : C → ZMod (p ^ (k + 1 + 1)), (∃ c, ¬ p ∣ (d c).val) →
      x + i₀ • d ∈ A → x + i₁ • d ∈ A → x + i₂ • d ∈ A → x + i₃ • d ∈ A → False)
    (δ t : ℝ) (hδ : 0 ≤ δ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hadm : ((∑ i ∈ Finset.range p, t ^ i) *
        ∑ i ∈ Finset.range (p ^ k), (t ^ (p - 1)) ^ i) ^ 2 * t ^ (-(4 * δ)) ≤ (p : ℝ))
    (hζ : t ≤ Real.exp (-(3 * δ / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)))) :
    (A.card : ℝ) ≤ Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1))) ^ Fintype.card C *
      ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq0 : (0 : ℝ) ≤ ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C :=
    pow_nonneg (pow_nonneg hp0.le _) _
  -- Cartesian powers remove the constant for each number of levels
  have hK : ∀ K : ℕ, (A.card : ℝ) ≤
      Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)) +
        4 * δ * (-Real.log t) * (1 / ((K : ℝ) + 1))) ^ Fintype.card C *
      ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C := by
    intro K
    refine le_of_forall_pow_le_mul (K := 2 * ((K : ℝ) + 1) + 2)
      (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) hq0) fun m => ?_
    have hB := card_le_levels_real (C := Fin m × C) i₀ i₁ i₂ i₃ h01 h02 h13 (blockPower m A)
      (blockPower_no_pattern i₀ i₁ i₂ i₃ A hA m) δ t hδ ht0 ht1 hadm hζ K
    rw [card_blockPower, Fintype.card_prod, Fintype.card_fin] at hB
    push_cast at hB
    calc (A.card : ℝ) ^ m ≤ _ := hB
      _ = _ := by rw [mul_pow, pow_mul', pow_mul', mul_assoc]
  -- the number of levels tends to infinity
  have e : ∀ K : ℕ, Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1)) +
        4 * δ * (-Real.log t) * (1 / ((K : ℝ) + 1))) ^ Fintype.card C *
        ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C =
      Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1))) ^ Fintype.card C *
        ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C *
        Real.exp ((Fintype.card C : ℝ) * (4 * δ * (-Real.log t)) * (1 / ((K : ℝ) + 1))) := by
    intro K
    have e1 : (Fintype.card C : ℝ) * (4 * δ * (-Real.log t)) * (1 / ((K : ℝ) + 1)) =
        (Fintype.card C : ℝ) * (4 * δ * (-Real.log t) * (1 / ((K : ℝ) + 1))) := by ring
    rw [Real.exp_add, mul_pow, e1, Real.exp_nat_mul]
    ring
  have hlim : Filter.Tendsto (fun K : ℕ =>
      Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1))) ^ Fintype.card C *
        ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C *
        Real.exp ((Fintype.card C : ℝ) * (4 * δ * (-Real.log t)) * (1 / ((K : ℝ) + 1))))
      Filter.atTop (nhds (Real.exp (-(6 * δ ^ 2 / (((p : ℝ) ^ (k + 1)) ^ 2 - 1))) ^
        Fintype.card C * ((p : ℝ) ^ (k + 1 + 1)) ^ Fintype.card C *
        Real.exp ((Fintype.card C : ℝ) * (4 * δ * (-Real.log t)) * 0))) :=
    ((Real.continuous_exp.tendsto _).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _)).const_mul _
  have h := ge_of_tendsto' hlim fun K => (hK K).trans_eq (e K)
  rwa [mul_zero, Real.exp_zero, mul_one] at h

end Analytic

end FullOrder

#print axioms FullOrder.card_le_levels
#print axioms FullOrder.card_le_levels_digits
#print axioms FullOrder.card_le_levels_four_indices
#print axioms FullOrder.card_le_levels_real
#print axioms FullOrder.card_le_of_admissible
