import DensityNine

/-!
# Sampling for the consecutive pattern at nine

Use all affine maps into the suffix space, including singular maps. Distinct
source points have independent uniform images. A collapsed progression is
charged to a zero step, which is included in the paper's count.
-/

namespace FullOrder.ThreeClasses.Nine

open Finset Real
noncomputable section
open scoped Classical

/-- The prime-modulus bound from the base case of Theorem 1. -/
def CapBound : Prop :=
  ∀ k (S : Finset (Word k)), (∀ x ∈ S, ∀ y ∈ S, (2 : ZMod 3) • y - x ∈ S → x = y) →
    (S.card : ℝ) ≤ (3 : ℝ)^k * exp (-(k : ℝ)/12)

-- A surjective additive evaluation has uniform fibres. Sum over translations
-- first in the target, then in the source.
private theorem uniform {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (e : G → H) (add : ∀ a b, e (a+b) = e a + e b)
    (surj : Function.Surjective e) (f : H → ℝ) :
    ∑ g, f (e g) = Fintype.card G * ((∑ h, f h) / Fintype.card H) := by
  have hc : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have ht (h : H) : ∑ g, f (h + e g) = ∑ g, f (e g) := by
    obtain ⟨a,rfl⟩ := surj h
    simp_rw [← add]
    exact Equiv.sum_comp (Equiv.addLeft a) (fun g => f (e g))
  have h1 : ∑ h, ∑ g, f (h + e g) = (Fintype.card H : ℝ) * ∑ g, f (e g) := by
    simp_rw [ht]
    simp
  have h2 (g : G) : ∑ h, f (h + e g) = ∑ h, f h := Equiv.sum_comp (Equiv.addRight (e g)) f
  rw [sum_comm] at h1
  simp_rw [h2] at h1
  rw [sum_const,card_univ,nsmul_eq_mul] at h1
  rw [← mul_div_assoc,eq_div_iff hc.ne', mul_comm]
  exact h1.symm

variable {k : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod 3) V]

-- We need only maps preserving the three-term relation. These form a
-- finite additive group and contain all the affine maps used below.
private def maps (k : ℕ) (V : Type) [AddCommGroup V] [Module (ZMod 3) V] :
    AddSubgroup (Word k → V) where
  carrier := {g | ∀ x y, g ((2 : ZMod 3) • y - x) = (2 : ZMod 3) • g y - g x}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro f g hf hg x y
    simp only [Pi.add_apply, hf x y, hg x y, smul_add]
    abel
  neg_mem' := by
    intro f hf x y
    simp only [Pi.neg_apply, hf x y, smul_neg]
    abel

private theorem pair_onto (x y : Word k) (hne : x ≠ y) :
    Function.Surjective (fun g : maps k V => (g.val x, g.val y)) := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hne
  rintro ⟨a,b⟩
  let v := (y i - x i)⁻¹ • (b - a)
  let g : Word k → V := fun z => a + (z i - x i) • v
  have hg : g ∈ maps k V := by
    intro s t
    change a + ((2:ZMod 3) * t i - s i - x i) • v =
      (2:ZMod 3) • (a + (t i - x i) • v) - (a + (s i - x i) • v)
    rw [smul_add, ← mul_smul (2:ZMod 3) (t i - x i) v, show (2:ZMod 3) * t i - s i - x i =
      2 * (t i - x i) - (s i - x i) by ring, sub_smul (2 * (t i - x i)) (s i - x i) v, two_smul (ZMod 3) a]
    generalize (2 * (t i - x i)) • v = u
    generalize (s i - x i) • v = w
    abel
  refine ⟨⟨g,hg⟩, ?_⟩
  change (g x, g y) = (a,b)
  simp only [g,v,sub_self,zero_smul,add_zero,smul_inv_smul₀ (sub_ne_zero.mpr hi.symm)]
  rw [add_comm,sub_add_cancel]

/-- Indicator of a triple, with x first and y second. -/
def triple (f : V → ℝ) (x y : V) : ℝ :=
  f x * f y * f ((2 : ZMod 3) • y - x)

-- Keep starting points from which no nonconstant triple survives.
-- Every other occupied point can be charged to its own ordered pair.
private theorem deletion (cap : CapBound) (f : Word k → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) :
    ∑ x, f x ≤ (3:ℝ)^k * exp (-(k:ℝ)/12) +
      ∑ x, ∑ y, if x = y then 0 else triple f x y := by
  let good (x : Word k) := f x = 1 ∧
    ∀ y, f y = 1 → f ((2 : ZMod 3) • y - x) = 1 → x = y
  let S := univ.filter good
  have mem (x : Word k) : x ∈ S ↔ good x := by simp [S]
  have hs := cap k S (fun x hx y hy hz =>
    ((mem x).mp hx).2 y ((mem y).mp hy).1 ((mem _).mp hz).1)
  have nonneg (x : Word k) : 0 ≤ f x := by rcases hf x with h|h <;> simp [h]
  have bad (x y : Word k) : 0 ≤ if x = y then 0 else triple f x y := by
    split
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (nonneg _) (nonneg _)) (nonneg _)
  have pt (x : Word k) :
      f x ≤ (if x ∈ S then (1:ℝ) else 0) +
        ∑ y, if x = y then 0 else triple f x y := by
    have hn := sum_nonneg (s := univ) (fun y _ => bad x y)
    split
    · rcases hf x with h|h <;> linarith
    next hx =>
      rw [zero_add]
      rcases hf x with h|h
      · exact h.trans_le hn
      have he : ¬ good x := mt (mem x).mpr hx
      simp only [good,h,true_and] at he
      push_neg at he
      obtain ⟨y,hy,hz,hne⟩ := he
      have hl := single_le_sum (s := univ) (fun z _ => bad x z) (mem_univ y)
      simpa [hne,triple,h,hy,hz] using hl
  have hh := sum_le_sum (s := univ) (fun x _ => pt x)
  rw [sum_add_distrib, sum_boole,filter_mem_eq_inter,univ_inter] at hh
  exact hh.trans (add_le_add hs le_rfl)

variable [Fintype V]

/-- The mean deletion cost uses all ordered target pairs, including x = y. -/
theorem affine_sampling (cap : CapBound) (k : ℕ) (f : V → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    (∑ x, f x) / Fintype.card V ≤ exp (-(k:ℝ)/12) +
      (3:ℝ)^k * ((∑ x, ∑ y, triple f x y) / (Fintype.card V : ℝ)^2) := by
  let Ω := ↥(maps k V)
  let M := (Fintype.card Ω : ℝ)
  let a := (∑ x, f x) / Fintype.card V
  let t := (∑ x, ∑ y, triple f x y) / (Fintype.card V : ℝ)^2
  have hp : 0 < M := by unfold M; exact_mod_cast Fintype.card_pos
  have nn (x : V) : 0 ≤ f x := by rcases hf x with h|h <;> simp [h]
  have ht : 0 ≤ t := by
    apply div_nonneg _ (sq_nonneg _)
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ =>
      mul_nonneg (mul_nonneg (nn _) (nn _)) (nn _)))
  have pt (x : Word k) : ∑ g : Ω, f (g.val x) = M * a := by
    apply uniform (fun g : Ω => g.val x) (fun _ _ => rfl)
    intro v
    refine ⟨⟨fun _ => v, ?_⟩,rfl⟩
    intro _ _
    exact (by rw [two_smul, add_sub_cancel_right] : v = (2 : ZMod 3) • v - v)
  let cost (g : Ω) (x y : Word k) : ℝ :=
    if x = y then 0 else triple (fun z => f (g.val z)) x y
  have pair (x y : Word k) : ∑ g : Ω, cost g x y ≤ M * t := by
    by_cases h : x = y
    · simpa [cost,h] using mul_nonneg hp.le ht
    have u := uniform (fun g : Ω => (g.val x,g.val y)) (fun _ _ => rfl)
      (pair_onto x y h) (fun p => triple f p.1 p.2)
    rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sq] at u
    refine le_of_eq (Eq.trans ?_ u)
    apply sum_congr rfl
    intro g _
    simp only [cost, if_neg h, triple, g.property x y]
  have words : (Fintype.card (Word k) : ℝ) = 3^k := by
    simp [Word, ZMod.card]
  have bound (g : Ω) := deletion cap (fun x : Word k => f (g.val x))
    (fun x => hf (g.val x))
  have d : ∑ g : Ω, ∑ x, f (g.val x) ≤ ∑ g : Ω,
      ((3:ℝ)^k * exp (-(k:ℝ)/12) + ∑ x, ∑ y, cost g x y) :=
    sum_le_sum (fun g _ => bound g)
  have b : ∑ g : Ω, ∑ x, ∑ y, cost g x y ≤ ∑ _x : Word k, ∑ _y : Word k, M * t := by
    rw [sum_comm]
    apply sum_le_sum
    intro x _
    rw [sum_comm]
    exact sum_le_sum (fun y _ => pair x y)
  rw [sum_comm, sum_add_distrib] at d
  have d' := d.trans (add_le_add le_rfl b)
  simp only [pt,sum_const,card_univ,nsmul_eq_mul,words] at d'
  apply le_of_mul_le_mul_left _ (show 0 < (3:ℝ)^k * M by positivity)
  change _ * a ≤ _ * (exp _ + _ * t)
  change (3:ℝ)^k * (M * a) ≤ M * _ + _ at d'
  linarith only [d']

omit [AddCommGroup V] [Module (ZMod 3) V] in
private theorem power_sum (f : V → ℝ) (j : ℕ) :
    ∑ x : Fin j → V, ∏ i, f (x i) = (∑ x, f x)^j := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin j => V) (fun _ x => f x)]
  simp

-- Multiplicativity needs the full count, including repeated points.
private theorem power_pairs (f : V → ℝ) (j : ℕ) :
    ∑ x : Fin j → V, ∑ y : Fin j → V,
      triple (fun z => ∏ i, f (z i)) x y = (∑ x, ∑ y, triple f x y)^j := by
  rw [← power_sum (fun x => ∑ y, triple f x y) j]
  apply sum_congr rfl
  intro x _
  rw [Fintype.prod_sum (κ := fun _ : Fin j => V) (fun i y => triple f (x i) y)]
  simp only [triple,Pi.sub_apply,Pi.smul_apply,prod_mul_distrib]

variable {n : ℕ} (B : Finset (Word n))

private def flag (x : Word n) : ℝ := if x ∈ B then 1 else 0

private theorem flag_count :
    ∑ x, ∑ y, triple (flag B) x y = (Fintype.card (Hits B) : ℝ) := by
  let p := fun z : B × B => (2 : ZMod 3) • (z.2 : Word n) - (z.1 : Word n) ∈ B
  have h : (Fintype.card (Hits B) : ℝ) = ∑ z : B × B, if p z then (1:ℝ) else 0 := by
    rw [sum_boole]
    exact_mod_cast Fintype.card_subtype p
  rw [h, Fintype.sum_prod_type]
  have restrict (f : Word n → ℝ) : (∑ x, flag B x * f x) = ∑ x : B, f x.val := by
    rw [sum_coe_sort]
    simp [flag,ite_mul]
  unfold triple
  simp_rw [mul_assoc, ← mul_sum]
  rw [restrict]
  apply sum_congr rfl
  intro x _
  rw [restrict]
  rfl

/-- The normalised count includes the diagonal. For the empty fibre this is zero. -/
def meanHits : ℝ :=
  Fintype.card (Hits B) / ((Fintype.card (Word n) : ℝ) * B.card)

/-- The exact hypothesis used in DensityNine, on every Cartesian power of B. -/
theorem sampling_of_cap (cap : CapBound) :
    Sampling ((B.card : ℝ) / Fintype.card (Word n)) (meanHits B) := by
  intro j k hj
  let f := fun x : Fin j → Word n => ∏ i, flag B (x i)
  have hf (x) : f x = 0 ∨ f x = 1 := by
    simp only [f,flag,prod_boole]
    split <;> simp
  have h := affine_sampling cap k f hf
  have hsum : ∑ x, flag B x = (B.card : ℝ) := by
    simp [flag]
  unfold f at h
  rw [power_sum,hsum,power_pairs,flag_count,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow, ← div_pow, pow_right_comm, ← div_pow] at h
  by_cases h0 : B.card = 0
  · simp only [h0,Nat.cast_zero,zero_div,zero_pow hj.ne',zero_mul,add_zero]
    exact (exp_pos _).le
  have hn : (B.card : ℝ) ≠ 0 := by exact_mod_cast h0
  have hc : 0 < (Fintype.card (Word n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have he : (Fintype.card (Hits B) : ℝ) / (Fintype.card (Word n) : ℝ)^2 =
      B.card / (Fintype.card (Word n) : ℝ) * meanHits B := by
    unfold meanHits
    field_simp
  rw [he, mul_pow] at h
  exact h.trans_eq (by rw [mul_left_comm, mul_assoc])

private theorem empty_of_zero (hm : meanHits B = 0) : B.card = 0 := by
  by_contra h
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  let a : B := ⟨x,hx⟩
  have hh : Nonempty (Hits B) := by
    refine ⟨⟨(a,a),?_⟩⟩
    change (2 : ZMod 3) • x - x ∈ B
    rwa [two_smul,add_sub_cancel_right]
  have ht : 0 < (Fintype.card (Hits B) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn : 0 < (Fintype.card (Word n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  exact (div_pos ht (mul_pos hn hb)).ne' hm

/-- The suffixes of A above r, using exactly the digits from Nine.lean. -/
def fibre (A : Finset (Fin n → ZMod 9)) (r : Word n) : Finset (Word n) :=
  univ.filter (fun w => lift r w ∈ A)

private def digits (n : ℕ) : Word n × Word n ≃ (Fin n → ZMod 9) where
  toFun p := lift p.1 p.2
  invFun z := (fun i => ((z i).val : ZMod 3), fun i => (((z i).val / 3 : ℕ) : ZMod 3))
  left_inv := by
    let L := fun x y : ZMod 3 => ((x.val : ZMod 9) + 3 * y.val)
    have h : ∀ x y : ZMod 3, ((L x y).val : ZMod 3) = x ∧
      (((L x y).val / 3 : ℕ) : ZMod 3) = y := by unfold L; decide
    intro p
    exact Prod.ext (funext fun i => (h (p.1 i) (p.2 i)).1)
      (funext fun i => (h (p.1 i) (p.2 i)).2)
  right_inv := by
    have h : ∀ x : ZMod 9, (((x.val : ZMod 3).val : ZMod 9) +
      3 * (((x.val / 3 : ℕ) : ZMod 3).val : ZMod 9)) = x := by decide
    intro z
    exact funext fun i => h (z i)

/-- The remaining hypotheses are precisely the prime-field cap estimate
and the mean-count estimate of Proposition 3 for the supplied set A. -/
theorem density_of_cap_and_mean (cap : CapBound) (A : Finset (Fin n → ZMod 9))
    (count : ∑ r, meanHits (fibre A r) ≤ Fintype.card (Word n) * exp (-3*(n:ℝ)/4000)) :
    (A.card : ℝ) / (9:ℝ)^n ≤ exp (-(n:ℝ)/(16000 * log 3)) := by
  have hc : 0 < (Fintype.card (Word n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have size (r : Word n) :
      ((fibre A r).card : ℝ) / Fintype.card (Word n) ≤ 1 := by
    apply (div_le_one hc).mpr
    exact_mod_cast card_le_univ _
  have h := density_from_counts n
    (fun r => ((fibre A r).card : ℝ) / Fintype.card (Word n))
    (fun r => meanHits (fibre A r)) (fun r => by positivity) size
    (fun r => by unfold meanHits; positivity)
    (fun r hr => by simp [empty_of_zero _ hr]) (fun r => sampling_of_cap _ cap) count
  have split : ∑ r, ((fibre A r).card : ℝ) = A.card := by
    have he := Equiv.sum_comp (digits n) (fun z => if z ∈ A then (1:ℝ) else 0)
    rw [Fintype.sum_prod_type, sum_boole, filter_mem_eq_inter, univ_inter] at he
    simp only [sum_boole] at he
    exact he
  have words : (Fintype.card (Word n) : ℝ) = 3^n := by simp [Word,ZMod.card]
  simp only [div_eq_mul_inv, ← sum_mul, split] at h
  rw [← div_eq_mul_inv,div_le_iff₀ hc,words] at h
  rw [div_le_iff₀ (by positivity),show (9:ℝ) = 3 * 3 by norm_num, mul_pow]
  exact h.trans_eq (by rw [mul_comm ((3:ℝ)^n) (exp _),mul_assoc,div_eq_mul_inv])

end
end FullOrder.ThreeClasses.Nine

#print axioms FullOrder.ThreeClasses.Nine.affine_sampling
#print axioms FullOrder.ThreeClasses.Nine.sampling_of_cap
#print axioms FullOrder.ThreeClasses.Nine.density_of_cap_and_mean
