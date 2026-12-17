/-
Lexicographic forcing for triangular maps (Sections 4, 8 and 9 of the paper).

A common opposite pivot `t` forces every input and every output of a triangular system to
equal `t`, and the diagonal entry of the contracted matrix or tensor is therefore one.
The digit systems `Y = (I + pB) X` with zero row sums, and in particular the map (4) of the
paper on a diagonal entry, are shown to be triangular.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Mathlib.Order.PiLex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace FullOrder

/-! ### Forcing in the lexicographic order

Words are functions `Fin m → α`. Layer `0` is compared first, as in the paper, where the
least significant digit vector has priority. -/

section Forcing

variable {ι : Type*} {m : ℕ} {α : Type*} [LinearOrder α]

theorem toLex_le_iff (x y : Fin m → α) :
    toLex x ≤ toLex y ↔ x = y ∨ ∃ j, (∀ i, i < j → x i = y i) ∧ x j < y j := by
  rw [le_iff_eq_or_lt]
  exact Iff.or (by simp) Iff.rfl

/-- If `x ≤ y` lexicographically and they agree below layer `j`, then `x j ≤ y j`. -/
theorem layer_le_of_toLex_le {x y : Fin m → α} (h : toLex x ≤ toLex y) (j : Fin m)
    (hpre : ∀ i, i < j → x i = y i) : x j ≤ y j := by
  rcases (toLex_le_iff x y).1 h with rfl | ⟨j0, hj0, hlt⟩
  · exact le_rfl
  · rcases lt_trichotomy j0 j with hlt' | rfl | hgt
    · exact absurd (hpre j0 hlt') (ne_of_lt hlt)
    · exact hlt.le
    · exact (hj0 j hgt).le

/-- One step of the pivot argument. -/
theorem layer_forced {x y t : Fin m → α} (hx : toLex t ≤ toLex x) (hy : toLex y ≤ toLex t)
    (j : Fin m) (hpre : ∀ i, i < j → x i = t i ∧ y i = t i) (hj : y j = x j) :
    x j = t j ∧ y j = t j := by
  have h1 : t j ≤ x j := layer_le_of_toLex_le hx j fun i hi => (hpre i hi).1.symm
  have h2 : y j ≤ t j := layer_le_of_toLex_le hy j fun i hi => (hpre i hi).2
  rw [hj] at h2
  have h3 : x j = t j := le_antisymm h2 h1
  exact ⟨h3, hj.trans h3⟩

/-- **Lexicographic forcing.** Suppose that whenever all inputs agree below layer `j`, each
output agrees with its own input in layer `j`. If every input is at least `t` and every output
at most `t`, then all inputs and outputs equal `t`. Inputs and outputs may be unrelated in any
other way, and no cancellation is used. -/
theorem triangular_forcing (X Y : ι → Fin m → α) (t : Fin m → α)
    (htri : ∀ j : Fin m, (∀ i i' : ι, ∀ l, l < j → X i l = X i' l) → ∀ i, Y i j = X i j)
    (hX : ∀ i, toLex t ≤ toLex (X i)) (hY : ∀ i, toLex (Y i) ≤ toLex t) :
    ∀ i, X i = t ∧ Y i = t := by
  have key : ∀ n : ℕ, ∀ j : Fin m, (j : ℕ) = n → ∀ i, X i j = t j ∧ Y i j = t j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hj i
      have hpre : ∀ i' : ι, ∀ l, l < j → X i' l = t l ∧ Y i' l = t l := fun i' l hl =>
        ih l.val (by rw [← hj]; exact hl) l rfl i'
      exact layer_forced (hX i) (hY i) j (hpre i)
        (htri j (fun i1 i2 l hl => by rw [(hpre i1 l hl).1, (hpre i2 l hl).1]) i)
  intro i
  exact ⟨funext fun j => (key j j rfl i).1, funext fun j => (key j j rfl i).2⟩

/-- The same statement in the additive form (9) of the paper. Layer `j` of output `i` is
layer `j` of input `i` plus a shift that vanishes when all inputs agree below layer `j`. -/
theorem triangular_forcing_add [AddGroup α] (X : ι → Fin m → α) (t : Fin m → α)
    (L : ι → Fin m → (ι → Fin m → α) → α)
    (hL : ∀ i j (Z : ι → Fin m → α), (∀ i i' : ι, ∀ l, l < j → Z i l = Z i' l) → L i j Z = 0)
    (hX : ∀ i, toLex t ≤ toLex (X i))
    (hY : ∀ i, toLex (fun j => X i j + L i j X) ≤ toLex t) :
    ∀ i, X i = t ∧ (fun j => X i j + L i j X) = t :=
  triangular_forcing X (fun i j => X i j + L i j X) t
    (fun j h i => by simp [hL i j X h]) hX hY

end Forcing

/-! ### The diagonal entry -/

section Diagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
  {K : Type*} [CommRing K]

omit [DecidableEq Ω] in
/-- Abstract diagonal sum. `r` is any relation, `f` vanishes unless `r t u`, and `g` vanishes
unless `r u t`. If the system `φ` is forced at `t` and fixes the constant tuple `t`, the
contracted sum equals one. -/
theorem diagonal_sum_eq_one (r : Ω → Ω → Prop) (t : Ω) (f g : Ω → K)
    (hft : f t = 1) (hgt : g t = 1)
    (hf : ∀ u, ¬ r t u → f u = 0) (hg : ∀ u, ¬ r u t → g u = 0)
    (φ : (ι → Ω) → ι → Ω)
    (hforce : ∀ X : ι → Ω, (∀ i, r t (X i)) → (∀ i, r (φ X i) t) → ∀ i, X i = t)
    (hfix : ∀ i, φ (fun _ => t) i = t) :
    ∑ X : ι → Ω, ∏ i, f (X i) * g (φ X i) = 1 := by
  classical
  rw [Finset.sum_eq_single (fun _ => t)]
  · simp [hfix, hft, hgt]
  · intro X _ hne
    by_cases hall : (∀ i, r t (X i)) ∧ (∀ i, r (φ X i) t)
    · exact absurd (funext (hforce X hall.1 hall.2)) hne
    · have hex : ∃ i, ¬ r t (X i) ∨ ¬ r (φ X i) t := by
        by_contra hno
        push_neg at hno
        exact hall ⟨fun i => (hno i).1, fun i => (hno i).2⟩
      obtain ⟨i, hi⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rcases hi with hi | hi
      · rw [hf _ hi, zero_mul]
      · rw [hg _ hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable {m : ℕ} {α : Type*} [LinearOrder α] [Fintype α]

/-- **The diagonal entry of the tensor is one (Sections 4 and 8).** Let `f` vanish below `t`
and `g` above `t` in the lexicographic order, with `f t = g t = 1`. For a triangular system
`Φ` the sum over all input tuples of `∏ᵢ f(Xᵢ) g(Φ(X)ᵢ)` equals one. The single surviving
summand is `X = (t, …, t)`. This holds in every commutative ring, in particular in
characteristic two. -/
theorem triangular_diagonal_sum (t : Fin m → α) (f g : (Fin m → α) → K)
    (hft : f t = 1) (hgt : g t = 1)
    (hf : ∀ u, toLex u < toLex t → f u = 0) (hg : ∀ u, toLex t < toLex u → g u = 0)
    (Φ : (ι → Fin m → α) → ι → Fin m → α)
    (htri : ∀ (X : ι → Fin m → α) (j : Fin m),
      (∀ i i' : ι, ∀ l, l < j → X i l = X i' l) → ∀ i, Φ X i j = X i j) :
    ∑ X : ι → Fin m → α, ∏ i, f (X i) * g (Φ X i) = 1 := by
  refine diagonal_sum_eq_one (fun u v => toLex u ≤ toLex v) t f g hft hgt
    (fun u hu => hf u (not_le.1 hu)) (fun u hu => hg u (not_le.1 hu)) Φ ?_ ?_
  · intro X hX hY i
    exact (triangular_forcing X (Φ X) t (htri X) hX hY i).1
  · intro i
    funext j
    exact htri (fun _ => t) j (fun _ _ _ _ => rfl) i

end Diagonal

/-! ### Digit systems are triangular -/

section Digits

/-- Congruent integers modulo `p^(j+1)` have the same digit in position `j`. -/
theorem digit_congr {p : ℤ} (hp : 0 < p) (j : ℕ) {x y : ℤ} (h : x ≡ y [ZMOD p ^ (j + 1)]) :
    x / p ^ j % p = y / p ^ j % p := by
  obtain ⟨c, hc⟩ := h.dvd
  have hpj : p ^ j ≠ 0 := pow_ne_zero j hp.ne'
  have hy : y = x + p ^ j * (p * c) := by rw [pow_succ] at hc; linear_combination hc
  rw [hy, Int.add_mul_ediv_left _ _ hpj, Int.add_mul_emod_self_left]

/-- Integers with the same digits in positions below `j` are congruent modulo `p^j`. -/
theorem modEq_of_digits {p : ℤ} (j : ℕ) {x y : ℤ}
    (h : ∀ l, l < j → x / p ^ l % p = y / p ^ l % p) : x ≡ y [ZMOD p ^ j] := by
  induction j with
  | zero => simpa using Int.modEq_one
  | succ j ih =>
    have hm : x % p ^ j = y % p ^ j := ih fun l hl => h l (Nat.lt_succ_of_lt hl)
    have hd : x / p ^ j % p = y / p ^ j % p := h j (Nat.lt_succ_self j)
    have ex : x = x % p ^ j + p ^ j * (x / p ^ j % p + p * (x / p ^ j / p)) := by
      rw [Int.emod_add_mul_ediv, Int.emod_add_mul_ediv]
    have ey : y = y % p ^ j + p ^ j * (y / p ^ j % p + p * (y / p ^ j / p)) := by
      rw [Int.emod_add_mul_ediv, Int.emod_add_mul_ediv]
    refine (Int.modEq_iff_dvd).2 ⟨y / p ^ j / p - x / p ^ j / p, ?_⟩
    linear_combination ey - ex - hm - p ^ j * hd

variable {ι : Type*} [Fintype ι] {C : Type*} {α : Type*} [LinearOrder α]

/-- The word of digit vectors of `x`, with `M` layers. The map `enc` transports any fixed
total order to the set of digit vectors. -/
def layers (p : ℤ) (M : ℕ) (enc : (C → ℤ) → α) (x : C → ℤ) : Fin M → α :=
  fun j => enc fun c => x c / p ^ (j : ℕ) % p

omit [LinearOrder α] in
/-- A system `Y = (I + pB) X` modulo `p^M` with zero row sums is triangular in the digit
vectors. If all inputs agree below layer `j`, each output has the digit vector of its input in
layer `j`. -/
theorem matrix_system_triangular {p : ℤ} (hp : 0 < p) (M : ℕ) (B : ι → ι → ℤ)
    (hB : ∀ i, ∑ k, B i k = 0) (enc : (C → ℤ) → α) (henc : Function.Injective enc)
    (X Y : ι → C → ℤ)
    (hXY : ∀ i c, Y i c ≡ X i c + p * ∑ k, B i k * X k c [ZMOD p ^ M]) (j : Fin M)
    (hpre : ∀ i i' : ι, ∀ l, l < j → layers p M enc (X i) l = layers p M enc (X i') l) (i : ι) :
    layers p M enc (Y i) j = layers p M enc (X i) j := by
  unfold layers
  refine congrArg enc (funext fun c => ?_)
  apply digit_congr hp
  have hXc : ∀ k, X k c ≡ X i c [ZMOD p ^ (j : ℕ)] := fun k =>
    modEq_of_digits (j : ℕ) fun l hl =>
      congrFun (henc (hpre k i ⟨l, lt_trans hl j.2⟩ (Fin.mk_lt_of_lt_val hl))) c
  have hsum : ∑ k, B i k * X k c = ∑ k, B i k * (X k c - X i c) := by
    have : ∑ k, B i k * (X k c - X i c) = ∑ k, B i k * X k c - (∑ k, B i k) * X i c := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, hB i]; ring
  have hdiv : p ^ (j : ℕ) ∣ ∑ k, B i k * (X k c - X i c) :=
    Finset.dvd_sum fun k _ => Dvd.dvd.mul_left ((Int.modEq_iff_dvd).1 (hXc k).symm) _
  have h1 : Y i c ≡ X i c + p * ∑ k, B i k * X k c [ZMOD p ^ ((j : ℕ) + 1)] :=
    (hXY i c).of_dvd (pow_dvd_pow p j.2)
  refine h1.trans ((Int.modEq_iff_dvd).2 ?_)
  obtain ⟨d, hd⟩ := hdiv
  refine ⟨-d, ?_⟩
  rw [hsum, hd, pow_succ]; ring

/-- **Forcing for `Y = (I + pB) X`.** With digit vectors compared lexicographically, least
significant first, a common pivot `t` between all inputs and all outputs forces every input
and output to be congruent to `t` modulo `p^M`. -/
theorem matrix_system_forcing {p : ℤ} (hp : 0 < p) (M : ℕ) (B : ι → ι → ℤ)
    (hB : ∀ i, ∑ k, B i k = 0) (enc : (C → ℤ) → α) (henc : Function.Injective enc)
    (X Y : ι → C → ℤ) (t : C → ℤ)
    (hXY : ∀ i c, Y i c ≡ X i c + p * ∑ k, B i k * X k c [ZMOD p ^ M])
    (hX : ∀ i, toLex (layers p M enc t) ≤ toLex (layers p M enc (X i)))
    (hY : ∀ i, toLex (layers p M enc (Y i)) ≤ toLex (layers p M enc t)) :
    ∀ i c, X i c ≡ t c [ZMOD p ^ M] ∧ Y i c ≡ t c [ZMOD p ^ M] := by
  have hforce := triangular_forcing (fun i => layers p M enc (X i))
    (fun i => layers p M enc (Y i)) (layers p M enc t)
    (fun j hpre i => matrix_system_triangular hp M B hB enc henc X Y hXY j hpre i) hX hY
  have conv : ∀ x : C → ℤ, layers p M enc x = layers p M enc t →
      ∀ c, x c ≡ t c [ZMOD p ^ M] := fun x hx c =>
    modEq_of_digits M fun l hl => congrFun (henc (congrFun hx ⟨l, hl⟩)) c
  exact fun i c => ⟨conv _ (hforce i).1 c, conv _ (hforce i).2 c⟩

/-- **The map (4) of the paper on a diagonal entry.** Here `h = p^M`, the residues `r, s` are
integer representatives and `w, z, w', z'` are the higher parts. When `r = s`, a common pivot
`t` with `w ≥ t ≥ w'` and `z ≥ t ≥ z'` forces `w ≡ z ≡ t`. The coefficients `a, b` are
arbitrary integers. -/
theorem cyclic_pair_forcing {p : ℤ} (hp : 0 < p) (M : ℕ) (a b : ℤ)
    (enc : (C → ℤ) → α) (henc : Function.Injective enc)
    (r s w z w' z' t : C → ℤ) (hrs : r = s)
    (hw' : ∀ c, w' c ≡ w c + a * (s c - r c) + p * a * (z c - w c) [ZMOD p ^ M])
    (hz' : ∀ c, z' c ≡ z c + b * (s c - r c) + p * b * (z c - w c) [ZMOD p ^ M])
    (hw : toLex (layers p M enc t) ≤ toLex (layers p M enc w))
    (hz : toLex (layers p M enc t) ≤ toLex (layers p M enc z))
    (hwt : toLex (layers p M enc w') ≤ toLex (layers p M enc t))
    (hzt : toLex (layers p M enc z') ≤ toLex (layers p M enc t)) :
    ∀ c, w c ≡ t c [ZMOD p ^ M] ∧ z c ≡ t c [ZMOD p ^ M] := by
  subst hrs
  have key := matrix_system_forcing (ι := Bool) hp M
    (fun i k => if i then (if k then b else -b) else (if k then a else -a))
    (by intro i; cases i <;> simp) enc henc
    (fun i => if i then z else w) (fun i => if i then z' else w') t
    (by
      intro i c
      cases i
      · have := hw' c
        simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
        refine this.trans ?_
        unfold Int.ModEq
        congr 1
        ring
      · have := hz' c
        simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
        refine this.trans ?_
        unfold Int.ModEq
        congr 1
        ring)
    (by intro i; cases i <;> simpa using by assumption)
    (by intro i; cases i <;> simpa using by assumption)
  exact fun c => ⟨(key false c).1, (key true c).1⟩

/-- Congruent integers in the range `[0, p^M)` are equal. Together with the forcing theorems
this gives equality of the higher parts as elements of `ℤ/p^M`. -/
theorem eq_of_modEq_of_range {n x y : ℤ} (h : x ≡ y [ZMOD n]) (hx0 : 0 ≤ x) (hx : x < n)
    (hy0 : 0 ≤ y) (hy : y < n) : x = y := by
  have h' : x % n = y % n := h
  rwa [Int.emod_eq_of_lt hx0 hx, Int.emod_eq_of_lt hy0 hy] at h'

end Digits

end FullOrder

#print axioms FullOrder.triangular_forcing
#print axioms FullOrder.triangular_forcing_add
#print axioms FullOrder.diagonal_sum_eq_one
#print axioms FullOrder.triangular_diagonal_sum
#print axioms FullOrder.digit_congr
#print axioms FullOrder.modEq_of_digits
#print axioms FullOrder.matrix_system_triangular
#print axioms FullOrder.matrix_system_forcing
#print axioms FullOrder.cyclic_pair_forcing
#print axioms FullOrder.eq_of_modEq_of_range
