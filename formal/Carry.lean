/-
The cost of a carry (Lemma 5 of the paper) and the weighted degree of a substituted factor.

* The digit of `L` in layer `j` is the coefficient of `T^(p^j)` in `(1+T)^L` over `F_p`. This
  case of Lucas's theorem is proved directly from `(1+T)^(p^j) = 1 + T^(p^j)`.
* For an integer affine form `L` in digits, where a digit of weight `p^e` has a coefficient
  divisible by `p^e`, the digit of `L` in layer `j` has weighted degree at most `p^j`.
* For the map (4) of the paper this is Lemma 5. Substituting the output digits into a
  function of weighted degree at most `D` therefore costs at most `D` in the weights of
  Table 1, and a factor `f(w) g(w')` has weighted degree at most `2D`.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Degree
import Triangular
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination

open Polynomial

namespace FullOrder

/-! ### The digit in layer `j` as a coefficient of `(1+T)^L` -/

section Lucas

/-- The coefficient of `X^q` in `(1 + X^q)^Q G`. -/
theorem coeff_one_add_X_pow_pow_mul {R : Type*} [CommSemiring R] (q : ℕ) (hq : 0 < q) (Q : ℕ)
    (G : R[X]) : ((1 + X ^ q) ^ Q * G).coeff q = Q * G.coeff 0 + G.coeff q := by
  have h0 : ∀ Q : ℕ, ((1 + X ^ q : R[X]) ^ Q * G).coeff 0 = G.coeff 0 := by
    intro Q
    rw [mul_coeff_zero, coeff_zero_eq_eval_zero ((1 + X ^ q : R[X]) ^ Q)]
    simp [hq.ne']
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hexp : (1 + X ^ q : R[X]) ^ (Q + 1) * G =
        (1 + X ^ q) ^ Q * G + X ^ q * ((1 + X ^ q) ^ Q * G) := by ring
    have hshift := coeff_X_pow_mul ((1 + X ^ q : R[X]) ^ Q * G) q 0
    rw [zero_add] at hshift
    rw [hexp, coeff_add, ih, hshift, h0]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime]

/-- **A case of Lucas's theorem.** Over `F_p` the coefficient of `X^(p^j)` in `(1+X)^L` is
`⌊L / p^j⌋`, whose residue modulo `p` is the digit of `L` in layer `j`. -/
theorem coeff_one_add_X_pow_prime_pow (L j : ℕ) :
    ((1 + X : (ZMod p)[X]) ^ L).coeff (p ^ j) = ((L / p ^ j : ℕ) : ZMod p) := by
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  have hL : (1 + X : (ZMod p)[X]) ^ L =
      (1 + X ^ (p ^ j)) ^ (L / p ^ j) * (1 + X) ^ (L % p ^ j) := by
    conv_lhs => rw [← Nat.div_add_mod L (p ^ j)]
    rw [pow_add, pow_mul, add_pow_char_pow, one_pow]
  rw [hL, coeff_one_add_X_pow_pow_mul _ hq, coeff_one_add_X_pow, coeff_one_add_X_pow,
    Nat.choose_zero_right, Nat.choose_eq_zero_of_lt (Nat.mod_lt _ hq)]
  simp

end Lucas

/-! ### Families of polynomials in `T` whose coefficients have bounded weighted degree -/

section Graded

variable {p : ℕ} [Fact p.Prime] {N : Type*} [Fintype N]

/-- A family of polynomials in `T`, indexed by the points of `F_p^N`, in which the coefficient
of `T^n` is a function of weighted degree at most `n`. -/
def Graded (p : ℕ) [Fact p.Prime] (wt : N → ℕ) (P : (N → ZMod p) → (ZMod p)[X]) : Prop :=
  ∀ n, (fun u => (P u).coeff n) ∈ LowDeg p wt n

variable {wt : N → ℕ}

theorem graded_const (Q : (ZMod p)[X]) : Graded p wt fun _ => Q := fun _ => const_mem _

theorem graded_mul {P P' : (N → ZMod p) → (ZMod p)[X]} (h : Graded p wt P)
    (h' : Graded p wt P') : Graded p wt fun u => P u * P' u := by
  intro n
  have key : (fun u => (P u * P' u).coeff n) = ∑ x ∈ Finset.antidiagonal n,
      (fun u => (P u).coeff x.1) * fun u => (P' u).coeff x.2 := by
    funext u
    rw [coeff_mul, Finset.sum_apply]
    rfl
  rw [key]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hx' : x.1 + x.2 = n := Finset.mem_antidiagonal.1 hx
  rw [← hx']
  exact mul_mem_lowDeg (h x.1) (h' x.2)

theorem graded_prod {ι : Type*} (s : Finset ι) (P : ι → (N → ZMod p) → (ZMod p)[X])
    (h : ∀ i ∈ s, Graded p wt (P i)) : Graded p wt fun u => ∏ i ∈ s, P i u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact graded_const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact graded_mul (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem graded_sum {ι : Type*} (s : Finset ι) (P : ι → (N → ZMod p) → (ZMod p)[X])
    (h : ∀ i ∈ s, Graded p wt (P i)) : Graded p wt fun u => ∑ i ∈ s, P i u := by
  intro n
  have key : (fun u => (∑ i ∈ s, P i u).coeff n) = ∑ i ∈ s, fun u => (P i u).coeff n := by
    funext u
    rw [finset_sum_coeff, Finset.sum_apply]
  rw [key]
  exact Submodule.sum_mem _ fun i hi => h i hi n

theorem graded_C_mul_X_pow {g : (N → ZMod p) → ZMod p} {d : ℕ} (hg : g ∈ LowDeg p wt d) :
    Graded p wt fun u => C (g u) * X ^ d := by
  intro n
  by_cases hn : n = d
  · subst hn
    have key : (fun u => (C (g u) * X ^ n : (ZMod p)[X]).coeff n) = g := by
      funext u
      simp
    rw [key]
    exact hg
  · have key : (fun u => (C (g u) * X ^ d : (ZMod p)[X]).coeff n) = 0 := by
      funext u
      simp [hn]
    rw [key]
    exact Submodule.zero_mem _

variable [DecidableEq N]

/-- The binomial coefficient `C(c u, m)` modulo `p`, as a function of the digit `u`, has
degree at most `m`. For `m < p` it is the usual polynomial of degree `m`. For larger `m` any
function of one digit has degree at most `p - 1`. -/
theorem choose_mem (i : N) (c m : ℕ) :
    (fun u : N → ZMod p => ((Nat.choose (c * (u i).val) m : ℕ) : ZMod p)) ∈
      LowDeg p wt (m * wt i) := by
  by_cases hm : m < p
  · induction m with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one]
      exact const_mem 1
    | succ m ih =>
      have ihm := ih (by omega)
      have hne : ((m : ZMod p) + 1) ≠ 0 := by
        have h1 : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hdvd
          have := Nat.le_of_dvd (Nat.succ_pos m) hdvd
          omega
        simpa using h1
      have key : (fun u : N → ZMod p => ((Nat.choose (c * (u i).val) (m + 1) : ℕ) : ZMod p)) =
          ((m : ZMod p) + 1)⁻¹ •
            ((fun u : N → ZMod p => ((Nat.choose (c * (u i).val) m : ℕ) : ZMod p)) *
              ((c : ZMod p) • (fun u : N → ZMod p => u i) - fun _ => (m : ZMod p))) := by
        funext u
        have h1 := Nat.choose_succ_right_eq (c * (u i).val) m
        have h2 : ((Nat.choose (c * (u i).val) (m + 1) : ℕ) : ZMod p) * ((m : ZMod p) + 1) =
            ((Nat.choose (c * (u i).val) m : ℕ) : ZMod p) * ((c : ZMod p) * u i - m) := by
          rcases le_or_gt m (c * (u i).val) with hle | hlt
          · have h3 := congrArg (Nat.cast : ℕ → ZMod p) h1
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul,
              ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_one] at h3
            exact h3
          · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]
            simp
        simp only [Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, smul_eq_mul]
        rw [← h2, mul_comm _ ((m : ZMod p) + 1), inv_mul_cancel_left₀ hne]
      rw [key, Nat.succ_mul]
      refine Submodule.smul_mem _ _ (mul_mem_lowDeg ihm ?_)
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (var_mem i le_rfl)) (const_mem _)
  · refine lowDeg_mono ?_
      (single_var_mem i fun y => ((Nat.choose (c * y.val) m : ℕ) : ZMod p))
    exact Nat.mul_le_mul_right _ (by omega)

/-- The factor contributed by one digit of weight `p^e` whose coefficient is a multiple of
`p^e`. -/
theorem graded_factor (i : N) (e c : ℕ) (hwt : wt i = p ^ e) :
    Graded p wt fun u => (1 + X : (ZMod p)[X]) ^ (wt i * (c * (u i).val)) := by
  have hrw : ∀ u : N → ZMod p, (1 + X : (ZMod p)[X]) ^ (wt i * (c * (u i).val)) =
      ∑ m ∈ Finset.range (c * p + 1),
        C ((Nat.choose (c * (u i).val) m : ℕ) : ZMod p) * X ^ (m * wt i) := by
    intro u
    have hle : c * (u i).val + 1 ≤ c * p + 1 :=
      Nat.succ_le_succ (Nat.mul_le_mul_left c (ZMod.val_lt (u i)).le)
    have hchar : (1 + X : (ZMod p)[X]) ^ wt i = X ^ wt i + 1 := by
      rw [hwt, add_pow_char_pow, one_pow, add_comm]
    rw [pow_mul, hchar, add_pow, ← Finset.sum_subset (Finset.range_mono hle)]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [one_pow, mul_one, ← pow_mul, C_eq_natCast, mul_comm, mul_comm (wt i) m]
    · intro m _ hm
      have hlt : c * (u i).val < m := by
        have := Finset.mem_range.not.1 hm
        omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
  intro n
  have key : (fun u : N → ZMod p => ((1 + X : (ZMod p)[X]) ^ (wt i * (c * (u i).val))).coeff n) =
      fun u => (∑ m ∈ Finset.range (c * p + 1),
        C ((Nat.choose (c * (u i).val) m : ℕ) : ZMod p) * X ^ (m * wt i)).coeff n := by
    funext u
    rw [hrw u]
  rw [key]
  exact graded_sum _ _ (fun m _ => graded_C_mul_X_pow (choose_mem i c m)) n

/-- **Digits of an affine form, natural coefficients.** If the digit `u i` has weight `p^e`
and enters `L` with a coefficient divisible by its weight, then `⌊L / p^j⌋` modulo `p` has
weighted degree at most `p^j`. -/
theorem digit_mem_nat (wt : N → ℕ) (hwt : ∀ i, ∃ e, wt i = p ^ e) (c₀ : ℕ) (c : N → ℕ) (j : ℕ) :
    (fun u : N → ZMod p =>
      (((c₀ + ∑ i, wt i * (c i * (u i).val)) / p ^ j : ℕ) : ZMod p)) ∈ LowDeg p wt (p ^ j) := by
  have hG : Graded p wt fun u => (1 + X : (ZMod p)[X]) ^ c₀ *
      ∏ i, (1 + X : (ZMod p)[X]) ^ (wt i * (c i * (u i).val)) :=
    graded_mul (graded_const _) (graded_prod _ _ fun i _ => by
      obtain ⟨e, he⟩ := hwt i
      exact graded_factor i e (c i) he)
  have heq : (fun u : N → ZMod p =>
      (((c₀ + ∑ i, wt i * (c i * (u i).val)) / p ^ j : ℕ) : ZMod p)) =
      fun u => ((1 + X : (ZMod p)[X]) ^ c₀ *
        ∏ i, (1 + X : (ZMod p)[X]) ^ (wt i * (c i * (u i).val))).coeff (p ^ j) := by
    funext u
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, coeff_one_add_X_pow_prime_pow]
  rw [heq]
  exact hG (p ^ j)

/-- **Digits of an affine form, integer coefficients.** The digit in layer `j` of
`c₀ + ∑ cᵢ uᵢ`, where each `uᵢ ∈ {0, …, p-1}` is a digit of weight `wt i`, a power of `p`
dividing `cᵢ`, has weighted degree at most `p^j`. Negative coefficients are allowed. -/
theorem digit_mem_int (wt : N → ℕ) (hwt : ∀ i, ∃ e, wt i = p ^ e) (c₀ : ℤ) (c : N → ℤ)
    (hc : ∀ i, (wt i : ℤ) ∣ c i) (j : ℕ) :
    (fun u : N → ZMod p =>
      (((c₀ + ∑ i, c i * ((u i).val : ℤ)) / (p : ℤ) ^ j % (p : ℤ) : ℤ) : ZMod p)) ∈
      LowDeg p wt (p ^ j) := by
  have hp : 0 < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hQ : 0 < (p : ℤ) ^ (j + 1) := pow_pos hp _
  choose b hb using hc
  let c₀' : ℕ := (c₀ % (p : ℤ) ^ (j + 1)).toNat
  let b' : N → ℕ := fun i => (b i % (p : ℤ) ^ (j + 1)).toNat
  have hc₀' : (c₀' : ℤ) = c₀ % (p : ℤ) ^ (j + 1) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hQ.ne')
  have hb' : ∀ i, (b' i : ℤ) = b i % (p : ℤ) ^ (j + 1) := fun i =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hQ.ne')
  have heq : (fun u : N → ZMod p =>
      (((c₀ + ∑ i, c i * ((u i).val : ℤ)) / (p : ℤ) ^ j % (p : ℤ) : ℤ) : ZMod p)) =
      fun u => (((c₀' + ∑ i, wt i * (b' i * (u i).val)) / p ^ j : ℕ) : ZMod p) := by
    funext u
    have hmod : c₀ + ∑ i, c i * ((u i).val : ℤ) ≡
        ((c₀' + ∑ i, wt i * (b' i * (u i).val) : ℕ) : ℤ) [ZMOD (p : ℤ) ^ (j + 1)] := by
      rw [Int.modEq_iff_dvd]
      have e1 : (p : ℤ) ^ (j + 1) ∣ (c₀' : ℤ) - c₀ := by
        rw [hc₀']
        exact Int.modEq_iff_dvd.1 (Int.mod_modEq c₀ _).symm
      have e2 : ∀ i, (p : ℤ) ^ (j + 1) ∣
          (wt i : ℤ) * ((b' i : ℤ) * ((u i).val : ℤ)) - c i * ((u i).val : ℤ) := by
        intro i
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 (Int.mod_modEq (b i) ((p : ℤ) ^ (j + 1))).symm
        refine ⟨(wt i : ℤ) * ((u i).val : ℤ) * t, ?_⟩
        rw [hb i, hb' i]
        linear_combination (wt i : ℤ) * ((u i).val : ℤ) * ht
      have e3 : ((c₀' + ∑ i, wt i * (b' i * (u i).val) : ℕ) : ℤ) -
          (c₀ + ∑ i, c i * ((u i).val : ℤ)) =
          ((c₀' : ℤ) - c₀) + ∑ i, ((wt i : ℤ) * ((b' i : ℤ) * ((u i).val : ℤ)) -
            c i * ((u i).val : ℤ)) := by
        rw [Finset.sum_sub_distrib]
        push_cast
        ring
      rw [e3]
      exact dvd_add e1 (Finset.dvd_sum fun i _ => e2 i)
    rw [digit_congr hp j hmod]
    have hcast : ((c₀' + ∑ i, wt i * (b' i * (u i).val) : ℕ) : ℤ) / (p : ℤ) ^ j % (p : ℤ) =
        (((c₀' + ∑ i, wt i * (b' i * (u i).val)) / p ^ j % p : ℕ) : ℤ) := by
      norm_cast
    rw [hcast, Int.cast_natCast, ZMod.natCast_mod]
  rw [heq]
  exact digit_mem_nat wt hwt c₀' b' j

end Graded

/-! ### Digit vectors and their integer values -/

section Digits

/-- Bounds for a number written with `k` digits. -/
theorem digitSum_bounds {p : ℤ} (hp : 0 < p) (d : ℕ → ℤ) (hd : ∀ j, 0 ≤ d j ∧ d j < p)
    (k : ℕ) : 0 ≤ ∑ j ∈ Finset.range k, d j * p ^ j ∧ ∑ j ∈ Finset.range k, d j * p ^ j < p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpk : 0 < p ^ k := pow_pos hp k
    have h1 : 0 ≤ d k * p ^ k := mul_nonneg (hd k).1 hpk.le
    have h2 : d k * p ^ k ≤ (p - 1) * p ^ k :=
      mul_le_mul_of_nonneg_right (by have := (hd k).2; omega) hpk.le
    have h3 : p ^ (k + 1) = (p - 1) * p ^ k + p ^ k := by rw [pow_succ]; ring
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-- A number written with `k` digits has those digits. -/
theorem digitSum_digit {p : ℤ} (hp : 0 < p) (d : ℕ → ℤ) (hd : ∀ j, 0 ≤ d j ∧ d j < p)
    (k i : ℕ) (hi : i < k) : (∑ j ∈ Finset.range k, d j * p ^ j) / p ^ i % p = d i := by
  induction k with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · rw [← ih hlt]
      apply digit_congr hp
      rw [Int.modEq_iff_dvd]
      obtain ⟨t, ht⟩ := pow_dvd_pow p (show i + 1 ≤ k from hlt)
      exact ⟨-(d k * t), by rw [ht]; ring⟩
    · have hb := digitSum_bounds hp d hd i
      rw [Int.add_mul_ediv_right _ _ (pow_pos hp i).ne', Int.ediv_eq_zero_of_lt hb.1 hb.2,
        zero_add]
      exact Int.emod_eq_of_lt (hd i).1 (hd i).2

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {C : Type*}

/-- The integer in `[0, p^k)` with the given digits in coordinate `c`. A suffix assigns a
digit to each pair of a layer `j < k` and a coordinate. -/
def sval (w : Fin k × C → ZMod p) (c : C) : ℤ :=
  ∑ j : Fin k, ((w (j, c)).val : ℤ) * (p : ℤ) ^ (j : ℕ)

/-- The digits of an integer vector in layers `0, …, k-1`. -/
def digitsOf (p k : ℕ) (L : C → ℤ) : Fin k × C → ZMod p :=
  fun v => ((L v.2 / (p : ℤ) ^ (v.1 : ℕ) % (p : ℤ) : ℤ) : ZMod p)

theorem int_prime_pos : 0 < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos

/-- The digit function behind `sval`, extended by zero. -/
private def digitFn (w : Fin k × C → ZMod p) (c : C) (j : ℕ) : ℤ :=
  if h : j < k then ((w (⟨j, h⟩, c)).val : ℤ) else 0

private theorem digitFn_bounds (w : Fin k × C → ZMod p) (c : C) (j : ℕ) :
    0 ≤ digitFn w c j ∧ digitFn w c j < (p : ℤ) := by
  unfold digitFn
  split_ifs with h
  · exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩
  · exact ⟨le_rfl, int_prime_pos⟩

omit [Fact p.Prime] in
private theorem sval_eq (w : Fin k × C → ZMod p) (c : C) :
    sval w c = ∑ j ∈ Finset.range k, digitFn w c j * (p : ℤ) ^ j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => digitFn w c j * (p : ℤ) ^ j) k]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold digitFn
  rw [dif_pos j.2]

theorem sval_nonneg (w : Fin k × C → ZMod p) (c : C) : 0 ≤ sval w c := by
  rw [sval_eq]
  exact (digitSum_bounds int_prime_pos _ (digitFn_bounds w c) k).1

theorem sval_lt (w : Fin k × C → ZMod p) (c : C) : sval w c < (p : ℤ) ^ k := by
  rw [sval_eq]
  exact (digitSum_bounds int_prime_pos _ (digitFn_bounds w c) k).2

theorem sval_digit (w : Fin k × C → ZMod p) (c : C) (j : Fin k) :
    sval w c / (p : ℤ) ^ (j : ℕ) % (p : ℤ) = ((w (j, c)).val : ℤ) := by
  rw [sval_eq, digitSum_digit int_prime_pos _ (digitFn_bounds w c) k j j.2]
  unfold digitFn
  rw [dif_pos j.2]

theorem digitsOf_sval (w : Fin k × C → ZMod p) : digitsOf p k (sval w) = w := by
  funext v
  obtain ⟨j, c⟩ := v
  unfold digitsOf
  rw [sval_digit, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem sval_injective : Function.Injective (sval : (Fin k × C → ZMod p) → C → ℤ) := by
  intro w w' h
  rw [← digitsOf_sval w, ← digitsOf_sval w', h]

/-- The digits of `L` recombine to `L` modulo `p^k`. -/
theorem sval_digitsOf (L : C → ℤ) (c : C) :
    sval (digitsOf p k L) c ≡ L c [ZMOD (p : ℤ) ^ k] := by
  refine modEq_of_digits k fun l hl => ?_
  have h := sval_digit (digitsOf p k L) c ⟨l, hl⟩
  rw [show ((⟨l, hl⟩ : Fin k) : ℕ) = l from rfl] at h
  rw [h]
  unfold digitsOf
  rw [ZMod.val_intCast]
  exact Int.emod_emod_of_dvd _ dvd_rfl

theorem digitsOf_congr {L L' : C → ℤ} (h : ∀ c, L c ≡ L' c [ZMOD (p : ℤ) ^ k]) :
    digitsOf p k L = digitsOf p k L' := by
  funext v
  unfold digitsOf
  rw [digit_congr int_prime_pos (v.1 : ℕ) ((h v.2).of_dvd (pow_dvd_pow _ v.1.2))]

end Digits

/-! ### Lemma 5 and the cost of a substituted factor -/

section Carry

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {C : Type*}

/-- The suffix value `w + a(s - ρ) + pa(z - w)` of the map (4) of the paper, in one
coordinate. Here `ρ` is the residue of the point with suffix `w`, and `s`, `z` are the residue
and suffix of the other point. Residues are represented by integers in `{0, …, p-1}`. -/
def shift (a : ℤ) (ρ : C → ZMod p) (w : Fin k × C → ZMod p) (s : C → ZMod p)
    (z : Fin k × C → ZMod p) (c : C) : ℤ :=
  sval w c + a * (((s c).val : ℤ) - ((ρ c).val : ℤ)) + (p : ℤ) * a * (sval z c - sval w c)

/-- The digits of the output suffix `w'` of the map (4). -/
def out (a : ℤ) (ρ : C → ZMod p) (w : Fin k × C → ZMod p) (s : C → ZMod p)
    (z : Fin k × C → ZMod p) : Fin k × C → ZMod p :=
  digitsOf p k (shift a ρ w s z)

/-- Weight `p^j` for a digit in layer `j` of the suffix a function is evaluated on. -/
def wtOwn (p k : ℕ) (C : Type*) : Fin k × C → ℕ := fun v => p ^ (v.1 : ℕ)

/-- The weights of the foreign variables in Table 1. A digit of the foreign residue has
weight one and a digit in layer `j` of the foreign suffix has weight `p^(j+1)`. -/
def wtForeign (p k : ℕ) (C : Type*) : C ⊕ (Fin k × C) → ℕ :=
  Sum.elim (fun _ => 1) fun v => p ^ ((v.1 : ℕ) + 1)

/-- The variables of one factor: its own suffix, the foreign residue and the foreign
suffix. -/
abbrev FVar (k : ℕ) (C : Type*) := (Fin k × C) ⊕ (C ⊕ (Fin k × C))

/-- The weights of Table 1 on the variables of one factor. -/
def wtFactor (p k : ℕ) (C : Type*) : FVar k C → ℕ := Sum.elim (wtOwn p k C) (wtForeign p k C)

variable [Fintype C] [DecidableEq C]

omit [Fact p.Prime] in
private theorem sum_prod_ite (c : C) (A : Fin k × C → ℤ) :
    ∑ x : Fin k × C, (if x.2 = c then A x else 0) = ∑ j, A (j, c) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ c fun c' => A (j, c')]
  simp

/-- **Lemma 5 (the cost of a carry).** Fix the residue `ρ`. Every digit in layer `j` of the
output suffix `w' = w + a(s - ρ) + pa(z - w)` is a function of the digits of `w`, `s` and `z`
of weighted degree at most `p^j`, where a digit of `w` in layer `i` has weight `p^i`, a digit
of `z` in layer `i` weight `p^(i+1)` and a digit of `s` weight one. -/
theorem carry_mem (a : ℤ) (ρ : C → ZMod p) (v : Fin k × C) :
    (fun u : FVar k C → ZMod p =>
        out a ρ (fun x => u (Sum.inl x)) (fun c => u (Sum.inr (Sum.inl c)))
          (fun x => u (Sum.inr (Sum.inr x))) v) ∈
      LowDeg p (wtFactor p k C) (p ^ (v.1 : ℕ)) := by
  obtain ⟨j, c⟩ := v
  let coef : FVar k C → ℤ := Sum.elim
    (fun x => if x.2 = c then (p : ℤ) ^ (x.1 : ℕ) * (1 - (p : ℤ) * a) else 0)
    (Sum.elim (fun c' => if c' = c then a else 0)
      fun x => if x.2 = c then (p : ℤ) ^ ((x.1 : ℕ) + 1) * a else 0)
  have hwt : ∀ i : FVar k C, ∃ e, wtFactor p k C i = p ^ e := by
    rintro (x | c' | x)
    · exact ⟨x.1, rfl⟩
    · exact ⟨0, by simp [wtFactor, wtForeign]⟩
    · exact ⟨(x.1 : ℕ) + 1, rfl⟩
  have hc : ∀ i : FVar k C, (wtFactor p k C i : ℤ) ∣ coef i := by
    rintro (x | c' | x)
    · show ((p ^ (x.1 : ℕ) : ℕ) : ℤ) ∣ if x.2 = c then _ else 0
      split_ifs
      · push_cast
        exact dvd_mul_right _ _
      · exact dvd_zero _
    · show ((1 : ℕ) : ℤ) ∣ _
      simp
    · show ((p ^ ((x.1 : ℕ) + 1) : ℕ) : ℤ) ∣ if x.2 = c then _ else 0
      split_ifs
      · push_cast
        exact dvd_mul_right _ _
      · exact dvd_zero _
  have key := digit_mem_int (wtFactor p k C) hwt (-a * ((ρ c).val : ℤ)) coef hc j
  have heq : (fun u : FVar k C → ZMod p =>
      out a ρ (fun x => u (Sum.inl x)) (fun c => u (Sum.inr (Sum.inl c)))
        (fun x => u (Sum.inr (Sum.inr x))) (j, c)) =
      fun u => (((-a * ((ρ c).val : ℤ) + ∑ i, coef i * ((u i).val : ℤ)) / (p : ℤ) ^ (j : ℕ) %
        (p : ℤ) : ℤ) : ZMod p) := by
    funext u
    have hsum : ∑ i, coef i * ((u i).val : ℤ) =
        (1 - (p : ℤ) * a) * sval (fun x => u (Sum.inl x)) c +
          (a * ((u (Sum.inr (Sum.inl c))).val : ℤ) +
            (p : ℤ) * a * sval (fun x => u (Sum.inr (Sum.inr x))) c) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [coef, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul]
      rw [sum_prod_ite, sum_prod_ite, Finset.sum_ite_eq' Finset.univ c]
      simp only [Finset.mem_univ, if_true]
      unfold sval
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
    unfold out digitsOf
    rw [hsum]
    congr 3
    unfold shift
    ring
  rw [heq]
  exact key

/-- The point of `F_p^(FVar)` with own suffix `w`, foreign residue `s` and foreign suffix
`z`. -/
def fpt (w : Fin k × C → ZMod p) (s : C → ZMod p) (z : Fin k × C → ZMod p) :
    FVar k C → ZMod p :=
  Sum.elim w (Sum.elim s z)

/-- **The cost of a substituted factor (Section 5).** If `f` and `g` have weighted degree at
most `D` in the digits of a suffix, then `f(w) g(w')` has weighted degree at most `2D` in the
digits of `w`, `s` and `z` with the weights of Table 1. -/
theorem factor_mem {f g : (Fin k × C → ZMod p) → ZMod p} {D : ℕ}
    (hf : f ∈ LowDeg p (wtOwn p k C) D) (hg : g ∈ LowDeg p (wtOwn p k C) D) (a : ℤ)
    (ρ : C → ZMod p) :
    (fun u : FVar k C → ZMod p => f (fun x => u (Sum.inl x)) *
        g (out a ρ (fun x => u (Sum.inl x)) (fun c => u (Sum.inr (Sum.inl c)))
          fun x => u (Sum.inr (Sum.inr x)))) ∈
      LowDeg p (wtFactor p k C) (D + D) := by
  have h1 : (fun u : FVar k C → ZMod p => f fun x => u (Sum.inl x)) ∈
      LowDeg p (wtFactor p k C) D :=
    comp_mem_lowDeg (fun u x => u (Sum.inl x)) (fun x => var_mem (Sum.inl x) le_rfl) hf
  have h2 : (fun u : FVar k C → ZMod p =>
      g (out a ρ (fun x => u (Sum.inl x)) (fun c => u (Sum.inr (Sum.inl c)))
        fun x => u (Sum.inr (Sum.inr x)))) ∈ LowDeg p (wtFactor p k C) D :=
    comp_mem_lowDeg (fun u => out a ρ (fun x => u (Sum.inl x))
      (fun c => u (Sum.inr (Sum.inl c))) fun x => u (Sum.inr (Sum.inr x)))
      (fun v => carry_mem a ρ v) hg
  exact mul_mem_lowDeg h1 h2

end Carry

end FullOrder

#print axioms FullOrder.coeff_one_add_X_pow_prime_pow
#print axioms FullOrder.choose_mem
#print axioms FullOrder.graded_factor
#print axioms FullOrder.digit_mem_nat
#print axioms FullOrder.digit_mem_int
#print axioms FullOrder.digitSum_digit
#print axioms FullOrder.sval_digit
#print axioms FullOrder.sval_injective
#print axioms FullOrder.sval_digitsOf
#print axioms FullOrder.carry_mem
#print axioms FullOrder.factor_mem
