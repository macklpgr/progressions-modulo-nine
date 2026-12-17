import Nine
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The final density step of Theorem 1 at q = 9

The inputs are the mean count estimate in Proposition 3 and the paper's
sampling bound applied to every power of each fibre. We prove the exact
exponent, including the integer choice of dimension and loss of constants.
-/

namespace FullOrder.ThreeClasses.Nine

open Real

/-- For a nonempty fibre with density a and normalised count m, the paper
obtains this bound by sampling k-dimensional affine subspaces in the j-fold
power. For k > jn it also holds trivially since m ≥ 3^(-n). -/
def Sampling (a m : ℝ) : Prop :=
  ∀ j k : ℕ, 0 < j →
    a^j ≤ exp (-(k : ℝ)/12) + a^j * (3:ℝ)^k * m^j

private theorem sampled_power {a m : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hm : 0 < m) (h : Sampling a m) (j : ℕ) (hj : 0 < j) :
    a^j ≤ 5 * exp (log m / (12 * log 3)) ^ j := by
  have l : 0 < log 3 := log_pos (by norm_num)
  have l2 : log 2 ≤ log 3 := log_le_log (by norm_num) (by norm_num)
  let t := (-(j:ℝ)*log m - log 2)/log 3
  let k := ⌊t⌋₊
  have low : -(j:ℝ)*log m - log 2 < ((k:ℝ)+1)*log 3 :=
    (div_lt_iff₀ l).mp (Nat.lt_floor_add_one t)
  have control : a^j ≤ 2 * exp (-(k:ℝ)/12) := by
    by_cases ht : 0 ≤ t
    · have high : (k:ℝ)*log 3 ≤ -(j:ℝ)*log m - log 2 :=
        (le_div_iff₀ l).mp (Nat.floor_le ht)
      have hprod : (3:ℝ)^k * m^j * 2 ≤ 1 := by
        have hh := exp_le_exp.mpr (show (k:ℝ)*log 3 + (j:ℝ)*log m + log 2 ≤ 0 by linarith)
        rwa [exp_add,exp_add,exp_nat_mul,exp_nat_mul,exp_log hm,
          exp_log (by norm_num : (0:ℝ)<3),exp_log (by norm_num : (0:ℝ)<2),exp_zero] at hh
      linarith only [h j k hj, mul_le_mul_of_nonneg_left hprod (pow_nonneg ha j)]
    · have hk : k = 0 := Nat.floor_eq_zero.mpr (by linarith)
      rw [hk]
      norm_num
      linarith [pow_le_one₀ ha ha' (n := j)]
  have loss : exp (-(k:ℝ)/12) ≤ 2 * exp (log m / (12 * log 3)) ^ j := by
    have l2' : 1/2 ≤ log 2 := by
      have hr := add_one_le_exp (-(log 2))
      rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2)] at hr
      linarith
    have hi : -(k:ℝ)/12 ≤ log 2 + (j:ℝ)*(log m / (12*log 3)) := by
      field_simp
      nlinarith only [low,l2,l,mul_le_mul_of_nonneg_right l2' l.le]
    have a1 := exp_le_exp.mpr hi
    rwa [exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at a1
  linarith only [control,loss,pow_nonneg ha j]

private theorem tangent {a m t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hm : 0 ≤ m) (ht : 0 < t) (hempty : m = 0 → a = 0)
    (h : Sampling a m) :
    let b := 1/(12 * log 3)
    a ≤ (1-b)*exp (log t * b) + (b * exp (log t * b)/t) * m := by
  let b := 1/(12 * log 3)
  have l : 1/2 ≤ log 3 := by
    have h3 := add_one_le_exp (-(log 3))
    rw [exp_neg, exp_log (by norm_num : (0:ℝ)<3)] at h3
    linarith
  have hp : 0 < 12 * log 3 := by linarith
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : 0 ≤ 1-b := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  change a ≤ (1-b)*exp (log t*b) + (b*exp (log t*b)/t) * m
  rcases hm.eq_or_lt with hz|hm'
  · rw [hempty hz.symm, ← hz, mul_zero,add_zero]
    exact mul_nonneg hb' (exp_pos _).le
  have hbound : a ≤ exp (log m / (12*log 3)) :=
    remove_five (exp_pos _) (fun j hj => sampled_power ha ha' hm' h j hj)
  have hc := convexOn_exp.2 (Set.mem_univ (log t*b))
    (Set.mem_univ (log t*b+log m-log t)) hb' hb (by ring)
  simp only [smul_eq_mul] at hc
  rw [show (1-b)*(log t*b)+b*(log t*b+log m-log t) = log m/(12*log 3)
    by unfold b; ring, exp_sub, exp_add, exp_log ht, exp_log hm'] at hc
  exact hbound.trans (by convert hc using 1; ring)

open Finset in
/-- From the sampling hypothesis for each fibre and the mean bound in
Proposition 3, obtain the claimed density exponent for four terms mod 9.
The conclusion is multiplied through by the number of residues. -/
theorem density_from_counts {R : Type*} [Fintype R] (dim : ℕ)
    (a m : R → ℝ) (ha : ∀ r, 0 ≤ a r) (ha' : ∀ r, a r ≤ 1)
    (hm : ∀ r, 0 ≤ m r) (hempty : ∀ r, m r = 0 → a r = 0)
    (sample : ∀ r, Sampling (a r) (m r))
    (count : ∑ r, m r ≤ Fintype.card R * exp (-3*(dim:ℝ)/4000)) :
    ∑ r, a r ≤ Fintype.card R * exp (-(dim:ℝ)/(16000 * log 3)) := by
  let t := exp (-3*(dim:ℝ)/4000)
  let b := 1/(12 * log 3)
  let y := exp (log t*b)
  have ht : 0 < t := exp_pos _
  have hb : 0 < b := div_pos one_pos (mul_pos (by norm_num) (log_pos (by norm_num)))
  have hy : 0 < y := exp_pos _
  have he : exp (-(dim:ℝ)/(16000 * log 3)) = y := by
    unfold y t b
    rw [log_exp]
    congr 1
    ring
  rw [he]
  calc
    _ ≤ ∑ r, ((1-b)*y + (b*y/t) * m r) :=
      sum_le_sum (fun r _ => tangent (ha r) (ha' r) (hm r) ht (hempty r) (sample r))
    _ = Fintype.card R * ((1-b)*y) + (b*y/t) * ∑ r, m r := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sum]
    _ ≤ Fintype.card R * ((1-b)*y) + (b*y/t) * (Fintype.card R*t) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left count (by positivity))
    _ = _ := by field_simp; ring

end FullOrder.ThreeClasses.Nine

#print axioms FullOrder.ThreeClasses.Nine.density_from_counts
