# Lean checks for "Four-term progressions modulo nine"

**The main modulo-nine bound in Theorem 1 is a written proof.** Five results in [ThreeClasses.lean](ThreeClasses.lean) formalise key parts of Proposition 3. [Nine.lean](Nine.lean), [DensityNine.lean](DensityNine.lean), [SamplingNine.lean](SamplingNine.lean) and [CapNine.lean](CapNine.lean) specialise further steps to nine. The other twenty files contain the full proof of Theorem 2 and the stated checks below.

For Theorem 2, let `q = p^m` with `m ≥ 2` and `h = q/p`, let `I` consist of four indices in `Z_q`, two in each of two residue classes modulo `p`, and let `A` contain no set `{x + i d : i ∈ I}` with `d` of additive order `q`. Then `|A|/q^n ≤ exp(-κ_p n/(h²-1))` with `κ_2 = 1/100` and `κ_p = (√p-1)²/10` for odd `p`, and `|A|/q^n ≤ exp(-6δ²n/(h²-1))` for every `δ` that is admissible for `q`. The eight values of Table 2 are admissible, and for `q = 4` the bound is `exp(-121n/20000)`. The files also prove Corollary 6(a) on the set of steps. The exact scope is listed below.

Claude Fable wrote the two-class Lean proofs. Codex wrote the three-class lemmas and the additional modulo-nine proofs. See the [repository provenance](../README.md#provenance).

## Versions

- Lean 4.24.0
- Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`

## Three residue classes

The statements below are in namespace `FullOrder.ThreeClasses`. The first three can be checked for any coefficient field. They count entries as natural numbers even if their sum in the field is zero.

| Declaration | What Lean proves |
| --- | --- |
| `matching_loss` | A partial permutation pairing on finite sets which vanishes on two subspaces has at most the sum of their codimensions in matched entries. The proof uses opposite pivots in the order of the matches. |
| `pair_space` | Products of two function spaces span a space of the product dimension. A linear identity on pure products extends to that space. |
| `four_space_loss` | In a fibre with b points and restricted dimensions u,v,w as in (3), if the form vanishes on all four inputs, the number of matched pairs is at most 2b² − uv − wu. The two row and column maps must be injective. |
| `detected_le_labels` | Given the separated expansions of the two factors in (2), the vanishing condition outside a set of monomial labels and witnesses isolating the diagonal, the number of isolated blocks is at most the number of labels. The two word sets can have different sizes. |
| `label_budget` | For p ≥ 3, the two degree inequalities at ε = 1/10 and δ = 1/(10p) imply 3(d + u + v) ≤ n. |

For four consecutive indices at nine, the additional files use the namespace `FullOrder.ThreeClasses.Nine`.

| Declaration | Scope |
| --- | --- |
| `distinct_gaps`, `same_fibre` | The three possible gaps are all nonzero exactly when a step has a nonzero residue. Inside a single fibre the suffixes are w, z, 2z−w, w. |
| `output_injective`, `count_hits` | On any subset of the suffix space the assignment (w,z) ↦ (2z−w,w) is injective. For an undetectable block the rank loss bounds the actual number of hits by the fibre size times the sum of four codimensions. |
| `average_bound`, `remove_five` | Given the local and global losses and the bound on detectable residues, sum over all residues. Given the corresponding inequality on powers, discard the constant five. |
| `density_from_counts` | From the mean estimate in Proposition 3 and the sampling inequality on Cartesian powers, derive the exponential density bound with denominator 16000 log 3. The proof handles empty fibres separately. It uses a supporting line in place of Jensen’s inequality. |
| `affine_sampling`, `sampling_of_cap` | Assuming the cap set bound, prove the sampling inequality on every Cartesian power of an arbitrary fibre. The count includes zero steps. |
| `cap_three` | Every subset of the k-dimensional space over the field of three elements without a nonconstant three-term progression has density at most exp(−k/12). |
| `density_of_mean` | Given Proposition 3’s mean-count bound for the actual fibres of a set in ℤ₉ⁿ, its density is at most exp(−n/(16000 log 3)). The cap set and sampling estimates are proved internally. |

### What remains in the written proof at nine

The remaining implication is from four-term avoidance to the mean-count bound in Proposition 3. In particular, the paper supplies the substitutions and vanishing conditions in the separated expansion, the filtrations and isolating witnesses, the bound on the number of labels and the product argument for the mean. The Lean files prove parts of that implication. They do not prove Proposition 3 or Theorem 1 end to end.

### Two differences from the paper at nine

* **Sampling.** The paper samples translates of free summands. Lean averages over maps preserving the three-term relation. For any two distinct source points, affine maps alone can prescribe both images. Translation in the finite group of relation-preserving maps therefore makes those images independent and uniform. They may coincide. This costs a zero step, already included in `Hits`. Deleting all starting points of nonconstant progressions leaves a cap and costs at most the number of ordered progressions. The resulting estimate works even when the source dimension exceeds the target dimension.
* **Cap sets.** Lean sums a product of three low-degree functions over progressions. Below total degree 4k this sum vanishes. On a cap only the diagonal contributes. Two opposite pivots isolate a coordinate where the third function takes value one. This bounds the cap size by three times the number of omitted monomials. The exponential moment at 1/2 and Cartesian powers give the exponent 1/12.

In particular, `card_le_mod_nine` in Table.lean is for two pairs of indices modulo three, such as 0,1,3,4. It does not apply to four consecutive terms modulo nine.

## Two residue classes

### Theorem 2 as stated in the paper

`Admissible.lean` has two definitions that copy the paper.

```lean
def Admissible (p q : ℕ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    t ^ (-(4 * δ)) * (∑ i ∈ Finset.range p, t ^ i) ^ 2 *
      (∑ i ∈ Finset.range (q / p / p), t ^ ((p - 1) * i)) ^ 2 ≤ (p : ℝ)

def TwoInEachOfTwoClasses (p : ℕ) {q : ℕ} (I : Finset (ZMod q)) : Prop :=
  I.card = 4 ∧ ∃ a b : ℕ, a ≠ b ∧
    (I.filter fun i => i.val % p = a).card = 2 ∧ (I.filter fun i => i.val % p = b).card = 2
```

The first is the definition of an admissible `δ` in Section 6, with `φ(t) = ∑_{i<p} t^i` and `ψ(t) = ∑_{i<h/p} t^((p-1)i)`. The second says that `I` has four elements, two in each of two residue classes modulo `p`.

```lean
theorem two_class_bound {p m q h n : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hq : q = p ^ m)
    (hh : h = q / p) (I : Finset (ZMod q)) (hI : TwoInEachOfTwoClasses p I)
    (A : Finset (Fin n → ZMod q))
    (hA : ∀ x d : Fin n → ZMod q, addOrderOf d = q → ¬ ∀ i ∈ I, x + i • d ∈ A) :
    (A.card : ℝ) / (q : ℝ) ^ n ≤ Real.exp (-(kappa p * n / ((h : ℝ) ^ 2 - 1))) ∧
    (∀ δ : ℝ, Admissible p q δ →
      (A.card : ℝ) / (q : ℝ) ^ n ≤ Real.exp (-(6 * δ ^ 2 * n / ((h : ℝ) ^ 2 - 1)))) ∧
    (q = 4 → (A.card : ℝ) / (q : ℝ) ^ n ≤ Real.exp (-(121 * n / 20000)))

theorem table_two_admissible :
    Admissible 2 4 (11 / 200) ∧ Admissible 2 8 (26 / 625) ∧ Admissible 2 16 (207 / 5000) ∧
    Admissible 3 9 (13 / 125) ∧ Admissible 3 27 (97 / 1000) ∧ Admissible 5 25 (3 / 16) ∧
    Admissible 7 49 (129 / 500) ∧ Admissible 11 121 (47 / 125)
```

Here `kappa p` is `κ_p`. The statement holds for every `n`, including `n = 0`. With `reduced_steps_two_classes` in `Steps.lean` these are the statements a reader should compare with the paper.

### Main statements for two pairs

`C` is any finite index set of size `n` and `p` is any prime. In the statements with four listed indices `i₀, i₁, i₂, i₃ ∈ Z_q`, these satisfy `i₂ ≡ i₀`, `i₃ ≡ i₁` and `i₁ ≢ i₀` modulo `p`, and they need not be distinct. The set `A ⊆ Z_q^C` contains no four points `x + i₀d, x + i₁d, x + i₂d, x + i₃d` whose step `d` has additive order `q`. In `FirstBound.lean`, `Levels.lean` and `Table.lean` the modulus is `q = p^(k+2)` and `h = p^(k+1)`, which covers every `m ≥ 2`.

| Lean name | File | Statement |
|---|---|---|
| `two_class_bound` | `Admissible.lean` | Theorem 2 with the hypotheses of the paper. The first bound, the bound for every admissible `δ`, and `exp(-121n/20000)` for `q = 4`. |
| `table_two_admissible` | `Admissible.lean` | The eight values of `δ` in Table 2 are admissible for their `q`. |
| `lt_exp_of_base_le` | `Admissible.lean` | If `δ ≥ 0`, `0 < t ≤ 1` and `(φ(t)ψ(t))² t^(-4δ) ≤ p`, then `t < exp(-3δ/(h²-1))`. See “Bounding t” in Section 6. |
| `card_le_of_base_le` | `Admissible.lean` | `card_le_of_admissible` with the first condition only. |
| `exists_admissible_kappa` | `Admissible.lean` | For every prime `p` and every `q` some admissible `δ` has `6δ² ≥ κ_p`. So the first bound is a case of the second. |
| `reduced_steps_two_classes` | `Steps.lean` | Corollary 6(a). If `δ` is admissible, `1 ≤ k ≤ n` and `\|A\|/q^n > exp(-6δ²k/(h²-1))`, the steps of order `q` of the copies of `I` in `A` have at least `(p^n-1)/(p^k-1)` reductions modulo `p`. |
| `card_le_first_bound` | `FirstBound.lean` | `\|A\| ≤ exp(-κ_p/(h²-1))^n q^n` with `κ_2 = 1/100` and `κ_p = (√p-1)²/10` for odd `p`. This is the first bound of Theorem 2. |
| `density_le_first_bound` | `FirstBound.lean` | The same as `\|A\|/q^n ≤ exp(-κ_p n/(h²-1))`. |
| `card_le_four_term_two_pow` | `FirstBound.lean` | For `q = 2^(k+2)` and no `x, x+d, x+2d, x+3d` with `d` of order `q`, `\|A\| ≤ exp(-1/(25(q²-4)))^n q^n`. |
| `card_le_of_admissible` | `Levels.lean` | If `δ ≥ 0` and `0 < t ≤ 1` satisfy `(φ(t)ψ(t))² t^(-4δ) ≤ p` and `t ≤ exp(-3δ/(h²-1))`, then `\|A\| ≤ exp(-6δ²/(h²-1))^n q^n`. The second condition follows from the first by `lt_exp_of_base_le`. |
| `card_le_mod_four` and ten more | `Table.lean` | `\|A\| ≤ exp(-c)^n q^n` with the exponents `c` of the table below. |
| `addOrderOf_eq_prime_pow_iff` | `Order.lean` | A vector of `Z_q^C` has additive order `q` exactly when some coordinate is not divisible by `p`. |
| `sum_exp_pow_le` | `Moment.lean` | `∑_{i<h} e^(λi) ≤ h exp(λ(h-1)/2 + λ²(h²-1)/24)` for every `h ≥ 1` and `λ ≥ 0`. This gives the tail bound (1) with the constant `6δ²/(h²-1)`. |
| `card_le_levels_four_indices` | `Levels.lean` | The rank inequality at several degrees at once, which is the count behind the paragraph on levels in Section 6. |
| `card_le_four_indices` | `Cyclic.lean` | The split (6) with rank bounded by the number of tuples satisfying (7), for one degree `D`. |
| `carry_mem` | `Carry.lean` | Lemma 5 on the cost of a carry. |
| `card_le_full_order` | `Uniform.lean` | `\|A\| ≤ exp(-3p/(625(h²-1)))^n q^n` for `q = p^(k+1)`, `h = p^k`. This is what one degree gives. It is weaker than `card_le_first_bound`. |

Here `φ(t) = ∑_{i<p} t^i` and `ψ(t) = ∑_{i<h/p} t^((p-1)i)`.

Exponents proved in `Table.lean`. The last column is the first bound for comparison, rounded.

| `q` | Lean name | `δ` | `t` | exponent `c = 6δ²/(h²-1)` | `κ_p/(h²-1)` |
|---|---|---|---|---|---|
| 4 | `card_le_mod_four` | `11/200` | `3/25` | `121/20000 = 60.5·10⁻⁴` | `33.3·10⁻⁴` |
| 8 | `card_le_mod_eight_sharp` | `26/625` | `1/25` | `1352/1953125 > 6.92·10⁻⁴` | `6.67·10⁻⁴` |
| 16 | `card_le_mod_sixteen_sharp` | `207/5000` | `1/25` | `14283/87500000 > 1.632·10⁻⁴` | `1.587·10⁻⁴` |
| 32 | `card_le_mod_thirty_two_sharp` | `41/1000` | `41/1000` | `1681/42500000 > 3.95·10⁻⁵` | `3.92·10⁻⁵` |
| 9 | `card_le_mod_nine` | `13/125` | `19/100` | `507/62500 > 81.1·10⁻⁴` | `67.0·10⁻⁴` |
| 27 | `card_le_mod_twenty_seven` | `97/1000` | `7/50` | `28227/40000000 > 7.05·10⁻⁴` | `6.70·10⁻⁴` |
| 25 | `card_le_mod_twenty_five` | `3/16` | `7/25` | `9/1024 > 87.8·10⁻⁴` | `63.7·10⁻⁴` |
| 125 | `card_le_mod_one_hundred_twenty_five` | `37/200` | `13/50` | `1369/4160000 > 3.29·10⁻⁴` | `2.45·10⁻⁴` |
| 49 | `card_le_mod_forty_nine` | `129/500` | `17/50` | `16641/2000000 > 83.2·10⁻⁴` | `56.4·10⁻⁴` |
| 121 | `card_le_mod_one_hundred_twenty_one` | `47/125` | `43/100` | `2209/312500 > 70.6·10⁻⁴` | `44.7·10⁻⁴` |
| 169 | `card_le_mod_one_hundred_sixty_nine` | `17/40` | `23/50` | `289/44800 > 64.5·10⁻⁴` | `40.4·10⁻⁴` |

The rows for `q = 4, 8, 16, 9, 27, 25, 49, 121` are the eight rows of Table 2 of the paper, with the same `δ` and `t`. The rows for `q = 32, 125, 169` are not in the paper.

## How to check

Use a built Mathlib checkout at the revision above. In that checkout set the two environment variables below, keeping absolute paths on the search path when moving directories. The commands use an existing installation of the specified Lean version.

~~~sh
export DEPS="$(lake env printenv LEAN_PATH)"
export LEAN="$(lake env which lean)"
~~~

From this directory run the sources in dependency order. The output directory can be empty. The proof files themselves need no network access.

~~~sh
set -eu
mkdir -p build
for f in Pivots Triangular Rank Costs Degree Carry Main Cyclic Count Explicit \
         Moment Order Trimmed Uniform Levels Table FirstBound Admissible Steps Weights \
         ThreeClasses Nine DensityNine SamplingNine CapNine
do
  LEAN_PATH="$PWD/build:$DEPS" "$LEAN" -j1 -o "build/$f.olean" "$f.lean"
done
~~~

The 25 files contain 186 `#print axioms` commands. The checked dependency lists contain only `propext`, `Classical.choice` and `Quot.sound`, or a subset. There are no admitted proofs or additional axioms. On a partial Mathlib installation ensure that `Mathlib.Algebra.Field.ZMod` is compiled as well.

### Source fingerprints

| File | Lines | Results printed | SHA-256 |
|---|---|---|---|
| [Admissible.lean](Admissible.lean) | 609 | 26 | `5da0b39b227d415bc92a770c5635bed7b07345fed6c41cac2108c27c1b010a2f` |
| [Carry.lean](Carry.lean) | 537 | 11 | `3461018bb621c94558887ecb8d1c9d6a8f4c7fb63984b5eccc69935b069a954e` |
| [Costs.lean](Costs.lean) | 150 | 8 | `b3a7fb1adbd8b61019eba2a832e7669480b6c703a544255747323abf31d3a036` |
| [Count.lean](Count.lean) | 211 | 5 | `2fdf55c99885072efb949263998e4be61f7b0e8ee9e40070a12f00140d2a9641` |
| [Cyclic.lean](Cyclic.lean) | 276 | 5 | `de6afb116524e89c703b238928f418ad993ccbae79d44aa460e06a3532c08787` |
| [Degree.lean](Degree.lean) | 400 | 8 | `3f310457ef1608cccd4ed8fa4e6921ff8551403a46f093e3fdba897a750a8399` |
| [Explicit.lean](Explicit.lean) | 357 | 9 | `61e0dcde9273e1d953d9757f9ba584e3b66aa302c6da6d6e8faafc1d465eeaf9` |
| [FirstBound.lean](FirstBound.lean) | 532 | 11 | `f359b71e0fc45e5283917e02112cc3ee73d5cd37470fa85e238fdf549059a88f` |
| [Levels.lean](Levels.lean) | 421 | 5 | `ca97a9855eb50f226b1b90bc56c8e1f98d9e2e5ffd727a3cc855d8bebe9387bf` |
| [Main.lean](Main.lean) | 365 | 5 | `fc6c1e85b0d0348487de7c3576cd40d394e3327702c21ec0be5fee3de633a8a5` |
| [Moment.lean](Moment.lean) | 343 | 7 | `2efc0ff4375a9cdc32fdc04574a1e19cf47050d04108d3241edd861e4ddbe2ce` |
| [Order.lean](Order.lean) | 59 | 2 | `4ff7ddc4f08f54385c8b2be0bf5765b56b1238f8044fa5a1012d82d5cd808599` |
| [Pivots.lean](Pivots.lean) | 175 | 5 | `015118b0e292c000f67a986587669214e37200b77ec91a023cd9d44dc31cbaaa` |
| [Rank.lean](Rank.lean) | 267 | 7 | `a4144eec9e49d61dcec8061f9af2960d16b7c0dd43c1a8d3e408ce887e5cfea0` |
| [Steps.lean](Steps.lean) | 342 | 8 | `c7d2c04f5b92d685981c4dbdb5aff8e265fbe5f575be5c87b704e454bad14015` |
| [Table.lean](Table.lean) | 285 | 13 | `bc0296ee292a8a2b49ae887a1efde118093d0534b9d5926c383837d52256cb71` |
| [ThreeClasses.lean](ThreeClasses.lean) | 233 | 5 | `c2fdf713cf121c3b78b2105a7140c298edaf1197754f3c30e51ddcce67428d65` |
| [Triangular.lean](Triangular.lean) | 288 | 10 | `a70e983004dd9b163a24be2eb8e74fa6853bf8d93cada8fee4aaf4247104f16b` |
| [Trimmed.lean](Trimmed.lean) | 522 | 8 | `5b41d871a6af23fae10618612b06715c08fe7a7ddd93eb8ca2318d7bff68ed9e` |
| [Uniform.lean](Uniform.lean) | 640 | 13 | `ce1284c2c5a3b61fc7a6a09710fd332d990b62b0af8ad3e7d92e36999b2f04dd` |
| [Weights.lean](Weights.lean) | 61 | 3 | `b36a8d30dc624defba365d398b7f11d3281a87c7fe33dfde0951b15515a26976` |

## Two-class files and supporting lemmas

### `Pivots.lean` (Lemma 4 and the dimension count of Section 4)

| Lean name | Statement |
|---|---|
| `exists_opposite_pivots` | Lemma 4 in full, over any field and any finite totally ordered set. |
| `exists_opposite_pivots_of_supported` | The same when all functions vanish outside a set `A` and `2 dim U > \|A\|`. The pivot lies in `A`. |
| `card_le_finrank_inf_supportedOn_add` | If `W` has codimension at most `E`, the members of `W` supported on `A` have dimension at least `\|A\| - E`. |
| `exists_opposite_pivots_on_fibre` | The two combined. If `\|A\| > 2E` then `W` contains opposite pivot rows supported on `A`. |

### `Triangular.lean` (forcing on the diagonal, Sections 4, 8 and 9)

| Lean name | Statement |
|---|---|
| `triangular_forcing`, `triangular_forcing_add` | A common pivot between all inputs and all outputs of a triangular system forces every input and output to equal the pivot. |
| `triangular_diagonal_sum` | The diagonal entry of the matrix or tensor is one, in any commutative ring. |
| `matrix_system_triangular`, `matrix_system_forcing` | Digit systems `Y = (I + pB)X` modulo `p^M` with zero row sums are triangular. |
| `cyclic_pair_forcing` | The map (4) with `r = s` and arbitrary integers `a, b`. |

### `Rank.lean` (Sections 4 and 5)

| Lean name | Statement |
|---|---|
| `card_le_of_rank_one_sum` | An identity matrix that is a sum of `\|T\|` rank-one terms has at most `\|T\|` rows. |
| `card_le_surviving_pairs` | The separation step of Section 5 with the vanishing pairs discarded. |
| `card_le_split`, `card_le_split_of_rank_one_sum` | The counting behind inequality (6). |
| `sum_pow_eq_zero`, `sum_monomial_eq_zero`, `sum_eq_zero_of_weight_lt` | Over a finite field, a monomial with an exponent below `q - 1` sums to zero. |

### `Costs.lean` (identities and bounds)

`slack_bound` is inequality (7) over the reals. `lower_layers_weight_lt`, `variance_sum`, `card_filter_mul_pow_le` and `geom_factor_bound` are the arithmetic of Sections 4 to 6. `layer_cost_eq` is the cost of a shift for the weights of a variant of Theorem 9 using larger weights, with `W₁ = ℓ(p-1)`. The present weights are in `Weights.lean`.

### `Degree.lean` (reduced polynomials and weighted degree)

Functions on `F_p^N` are treated directly. `LowDeg p wt d` is the span of the reduced monomials of weighted degree at most `d`.

| Lean name | Statement |
|---|---|
| `mono_mem` | Reduction by `x^p = x` does not raise the weighted degree. |
| `mul_mem_lowDeg`, `comp_mem_lowDeg` | Degrees add under products. Substituting functions of degree at most `wt i` for the variables preserves the degree bound. |
| `single_var_mem`, `mem_lowDeg_full` | A function of one variable has degree at most `p - 1` in it. Every function is a reduced polynomial. |
| `card_le_finrank_lowDeg_add` | The space of weighted degree at most `d` has codimension at most the number of reduced monomials of weight above `d`. This is the hypothesis `hW` of `Pivots.lean`. |
| `exists_expansion` | A function of weighted degree at most `d` in two groups of variables is `∑ P_μ(x₁) μ(x₂)` over reduced monomials `μ` of the second group, and `∑_{x₁} P_μ(x₁) x₁^U` vanishes unless `W₁ + wt(μ) ≤ d + wt(U)`. |

### `Carry.lean` (Lemma 5)

| Lean name | Statement |
|---|---|
| `coeff_one_add_X_pow_prime_pow` | Over `F_p` the coefficient of `X^(p^j)` in `(1+X)^L` is `⌊L/p^j⌋`. This case of Lucas's theorem is proved directly from `(1+X)^(p^j) = 1 + X^(p^j)`. |
| `choose_mem`, `graded_factor` | The binomial coefficient `C(cu, m)` modulo `p` has degree at most `m` in the digit `u`. The factor `(1+T)^(c p^e u)` has coefficients of weighted degree at most the power of `T`. |
| `digit_mem_nat`, `digit_mem_int` | For an integer affine form in digits, where a digit of weight `p^e` has a coefficient divisible by `p^e`, the digit in layer `j` has weighted degree at most `p^j`. Negative coefficients are allowed. |
| `sval_digit`, `sval_injective`, `sval_digitsOf` | Digit vectors and their integer values. |
| `carry_mem` | Lemma 5 for the map (4). |
| `factor_mem` | The first factor `f(w) g(w')` has weighted degree at most `2D` in the weights of Table 1. |

### `Main.lean` (the rank bound in digits)

A point is a residue in `F_p^n` with a suffix given by its digits. `card_le_of_no_pattern` combines the pivots, the forcing (`diagonal_eq_one`), the vanishing of off-diagonal entries, Lemma 5, the expansion of both factors, the rank bound and the split (6). `survivors_subset_slackSet` adds the two weight conditions to get the tuples of (7).

### `Cyclic.lean` (subsets of `Z_q^n`)

`resOf_sufOf_shift` identifies the map (4) with `x ↦ x + pa(y - x)` on `Z_q^n`. `card_le_cyclic` is the rank bound for the indices `0, 1, pa, 1 + pb`. `card_le_four_indices` reduces four general indices to this form by the affine change of index at the start of Section 3.

### `Count.lean` (Section 6)

`prod_digit_geom` says that the weights of the reduced monomials in one coordinate take each value below `p^k` once. `sum_pow_cost` and `slackSet_card_mul_pow_le` are the generating-function count leading to (8). `fullWeight_eq` is `W = (h-1)n`.

### `Explicit.lean` (exponential bounds)

`highMonomials_card_mul_pow_le` bounds `E` by `x^(-(D+1)) (∑_{i<h} x^i)^n` for `x ≥ 1`. `card_le_param` takes `D = ⌊an/b⌋` and combines both bounds. `card_le_of_bases_sharp` removes the constant by Cartesian powers, as at the end of Section 6. The three instances evaluate the two bases at rational parameters with `norm_num`.

### `Moment.lean` (the exponential moment behind the tail bound)

This file imports only Mathlib and uses no calculus.

| Lean name | Statement |
|---|---|
| `cosh_le_exp_half_sq` | `cosh x ≤ exp(x²/2)`. |
| `sinh_le_mul_cosh` | `sinh x ≤ x cosh x` for `x ≥ 0`. |
| `cosh_le_cosh_mul_exp`, `cosh_nat_mul_le` | `cosh v ≤ cosh u · exp((v²-u²)/2)` for `0 ≤ u ≤ v`, and `cosh(hu) ≤ cosh(u) exp((h²-1)u²/2)`. |
| `geom_sum_double` | `(∑_{i<h} x^(2i))(1 + x) = (∑_{i<h} x^i)(1 + x^h)`. |
| `sum_exp_pow_le` | `∑_{i<h} e^(λi) ≤ h exp(λ(h-1)/2 + λ²(h²-1)/24)`. A uniform variable on `h` consecutive integers is sub-Gaussian with its own variance. |

The three hyperbolic inequalities are proved by doubling the argument, starting from the Taylor bound `Real.exp_bound` on `[-1, 1]`. The moment bound iterates `F(2u) = F(u) e^((h-1)u) cosh(hu)/cosh(u)` for `F(u) = ∑_{i<h} e^(2ui)` and passes to the limit. The paper proves the same bound with Euler's product for `sinh`.

### `Order.lean` (primitive steps)

`addOrderOf_eq_prime_pow_iff` says that `d ∈ Z_q^C` has additive order `q` if and only if some coordinate of `d` is not divisible by `p`. This file imports only Mathlib.

### `Trimmed.lean` (the top foreign layer does not occur)

For `q = p^(k+2)` a suffix has layers `0, …, k`. `out_padTop_dropTop` shows that the output suffix of the map (4) does not depend on the foreign digit in layer `k`. `factor_mem_trim` gives the weighted degree `2D` of a factor as a function of its own digits, the foreign residue and the foreign layers below `k`. `card_large_fibres_le_trim` repeats the rank bound of `Main.lean` with these variables. It says that the number of residues whose fibre has more than `2E` points is at most the number of surviving pairs, which is `|R| = rank M ≤ N`. `survivorsTrim_card_mul_pow_le` is the count with `ψ(t) = ∑_{i<h/p} t^((p-1)i)`. `card_le_of_digit_bound` moves any bound from digits to subsets of `Z_q^n`, and `card_le_four_indices_trim_real` is the resulting form of (6) and (8).

### `Uniform.lean` (real parameters and the bound from one degree)

| Lean name | Statement |
|---|---|
| `highMonomials_card_le_exp` | With `D = ⌊((h-1)/2 + δ)n⌋`, `E ≤ (h exp(λ²(h²-1)/24 - λδ))^n` for `λ ≥ 0`. With `λ = 12δ/(h²-1)` this is `E/h^n ≤ exp(-6δ²n/(h²-1))`. |
| `rank_term_le` | `X^(2n)/t^(4D-2W) ≤ (X² t^(-4δ))^n` for the same `D`. |
| `card_le_real_param` | `\|A\| ≤ 2(h exp(λ²(h²-1)/24 - λδ))^n p^n + ((φψ)² t^(-4δ))^n h^n` for real `δ, λ ≥ 0` and `0 < t ≤ 1`. |
| `card_le_of_rank_inequalities` | The step from rank inequalities for all Cartesian powers to a bound without a constant. |
| `card_le_of_rank_condition`, `card_le_of_rank_condition_trim`, `card_le_of_geom_condition` | If `(φ(t)ψ(t))² t^(-4δ) ≤ p exp(-6δ²/(h²-1))`, then `\|A\| ≤ exp(-6δ²/(h²-1))^n q^n`. Three forms of `ψ`. |
| `card_le_uniform`, `card_le_full_order`, `density_le_full_order` | `\|A\| ≤ exp(-3p/(625(h²-1)))^n q^n` for `q = p^(k+1)`. For `k = 0` the quotient is zero in Lean and the statement is `\|A\| ≤ q^n`. |

### `Levels.lean` (every admissible `δ`)

| Lean name | Statement |
|---|---|
| `card_le_levels` | Counting with several thresholds. If every fibre outside `S_{j+1}` has at most `c_{j+1}` points, then `\|A\| ≤ \|R\| c_K + ∑_{j<K} \|S_{j+1}\| c_j`. |
| `card_le_levels_digits`, `card_le_levels_four_indices` | The rank bound at degrees `D_1, …, D_K`, in digits and in `Z_q^n`. |
| `card_le_levels_real` | With `K + 1` levels `δ_j = jδ/(K+1)`, `\|A\| ≤ (2(K+1)+2) exp(-6δ²/(h²-1) + 4δ log(1/t)/(K+1))^n q^n`. |
| `card_le_of_admissible` | The bound `exp(-6δ²/(h²-1))^n q^n`, after Cartesian powers and the limit in `K`. |

### `Table.lean` (Table 2)

`rpow_neg_le_of_pow_le` reduces `t^(-a/b) ≤ r` to `(1/t)^a ≤ r^b`. `card_le_of_certificate` takes `δ = a/(4b)` and rationals `t, r` with `(1/t)^a ≤ r^b`, `(φ(t)ψ(t))² r ≤ p` and `t + 3δ/(h²-1) ≤ 1`, and returns `|A| ≤ exp(-6δ²/(h²-1))^n q^n`. The eleven instances check the three inequalities with `norm_num`. The header of the file lists `r` for each `q`.

### `FirstBound.lean` (the first bound of Theorem 2)

| Lean name | Statement |
|---|---|
| `card_le_of_params` | If `(1 - t^p)² t^(-4δ) ≤ p((1 - t)(1 - t^(p-1)))²` and `t + 3δ/(p²-1) ≤ 1`, then `δ` is admissible for every `m ≥ 2` and the bound of `card_le_of_admissible` holds. This is the condition `(∗∗)` of the paper. |
| `params_two`, `params_three`, …, `params_forty_three` | The condition for `p = 2` with `δ = 409/10000`, `t = 41/1000`, and for the thirteen odd primes up to 43 with the pairs listed in the paper. Each comes with `(√p - 1)²/10 ≤ 6δ²`. |
| `one_add_mul_add_le_pow`, `exp_one_le` | `1 + ny + n(n-1)y²/2 ≤ (1+y)^n` for `y ≥ 0`, and `e ≤ 2.7183`. |
| `params_large` | The condition for `p ≥ 47` with `x = (1291/2500)(√p - 1)`, `δ = x/4`, `t = x/(x+2)`. |
| `card_le_first_bound`, `density_le_first_bound`, `card_le_four_term_two_pow` | The theorems of the headline table. `kappa p` is `κ_p`. |

### `Admissible.lean` (admissibility, and Theorem 2 as in the paper)

| Lean name | Statement |
|---|---|
| `sq_mul_pow_le_sq_geom_sum` | `n² t^(n-1) ≤ (∑_{i<n} t^i)²` for `t ≥ 0`. The arithmetic mean of `1, t, …, t^(n-1)` is at least the geometric mean. |
| `log_le_of_base_le` | If `(φ(t)ψ(t))² t^(-4δ) ≤ p` with `t > 0`, then `log p ≤ (p-1-4δ) log(1/t)`. |
| `lt_neg_log_of_base_le` | If moreover `δ ≥ 0` and `t ≤ 1`, then `4δ < p-1` and `3δ/H < log(1/t)` for every `H ≥ p²-1`. |
| `lt_exp_of_base_le` | The same as `t < exp(-3δ/(h²-1))` for `h = p^(k+1)`. |
| `card_le_of_base_le` | `card_le_of_admissible` of `Levels.lean` without its second hypothesis. |
| `dvd_val_sub_iff`, `exists_indices_of_set` | A set `I` with two elements in each of two classes can be listed as `i₀, i₁, i₂, i₃` with `i₂ ≡ i₀`, `i₃ ≡ i₁`, `i₁ ≢ i₀`, and a set without a copy of `I` has no four such points. |
| `density_le_of_admissible_set`, `density_le_first_bound_set` | The two bounds of Theorem 2 for a set `I` and any finite index set, as bounds on `\|A\|/q^n`. |
| `admissible_of_certificate` | Admissibility of `δ = a/(4b)` from rationals `t, r` with `(1/t)^a ≤ r^b` and `(φ(t)ψ(t))² r ≤ p`. |
| `admissible_four`, …, `admissible_one_hundred_twenty_one`, `table_two_admissible` | The eight rows of Table 2, with the `t` of the paper. |
| `four_mul_lt_of_admissible` | An admissible `δ` for `q = p^m`, `m ≥ 2`, has `4δ < p-1`. |
| `two_class_bound` | Theorem 2. |
| `admissible_of_params`, `kappa_pos`, `exists_admissible_kappa` | Condition `(∗∗)` gives admissibility for every `q`, `κ_p > 0`, and some admissible `δ` has `6δ² ≥ κ_p`. |
| `density_le_progressions_mod_four` | `two_class_bound` for `q = 4` and `I = {0, 1, 2, 3}`. This shows that the hypotheses of `two_class_bound` can be met. |

### `Steps.lean` (Corollary 6(a))

| Lean name | Statement |
|---|---|
| `excluded_lt`, `exists_avoiding_combinations` | If `S ⊆ F_p^n`, `k ≤ n` and `\|S\|(p^k-1) < p^n-1`, there are `u_1, …, u_k ∈ F_p^n` such that no combination `∑ c_j u_j` with `c ≠ 0` is zero or lies in `S`. |
| `comb_add`, `comb_smul`, `exists_translate_density_ge` | For `T y = ∑ y_j v_j` from `Z_q^k` to `Z_q^n`, some translate of `A` has a preimage under `T` of density at least that of `A`. |
| `card_reduced_steps_ge` | If every subset of `Z_q^k` without a copy of `I` has density at most `θ`, and `A ⊆ Z_q^n` has density above `θ`, then every set that contains the reductions of the steps of order `q` of the copies of `I` in `A` has at least `(p^n-1)/(p^k-1)` elements. |
| `reduced_steps_two_classes` | Corollary 6(a), with `θ = exp(-6δ²k/(h²-1))` from `density_le_of_admissible_set`. |

The reduction of a step `d` is the vector `c ↦ (d c).val` read modulo `p`.

### `Weights.lean` (the weights of Theorem 9)

`shiftWeight` has the present weights `W₁ = (ℓ-1)(p-1)` and `W_{j+1} = (1 + (2ℓ-1)(p-1)) W_j`. `shift_cost_eq` is the identity `(ℓ-1)(p-1) + (2ℓ-1)(p-1) ∑_{k<j} W_k = W_j` displayed in the proof of Theorem 9. `shiftWeight_eq` is the closed form, and `shiftWeight_le_layerWeight` compares with the larger weights of `Costs.lean`. This is only the arithmetic of the weights.

## Where the Lean proofs differ from the paper

- **The moment bound.** The paper uses Euler's product for `sinh`. Lean proves the same inequality by doubling.
- **Levels.** The paper fixes `K` levels `δ_k = kδ/K`. Lean uses `K + 1` levels and counts by induction on the number of levels, without using that the sets `R_δ` increase with `δ`.
- **Admissibility.** The paper shows `log(1/t) > 3δ/(h²-1)` through `4(p+1) log p ≥ 3(p-1)`, with separate numerical checks for `p = 2` and `p ≥ 3`. Lean uses `log p ≥ 1 - 1/p` for all `p` at once, which gives `log(1/t) ≥ 1/p` and then the same conclusion. The inequality between the means is proved by pairing `t^i` with `t^(p-1-i)`.
- **Hypotheses.** In `two_class_bound` the set `I` has four distinct elements, as in the paper. The statements with listed indices `i₀, …, i₃` allow repetitions. `two_class_bound` also holds for `n = 0`.
- **The set of steps.** The paper counts the subspaces of dimension `k` through a nonzero vector. Lean chooses `k` vectors one at a time so that their nontrivial combinations avoid a set that is too small. The restriction to the image of `Z_q^k` and the averaging over cosets are as in the paper. The conclusion is stated for any set that contains all the reduced steps.
- **Large primes.** The paper takes `δ = (√p-1)/√60`. Lean takes `δ = 0.1291(√p-1)`, which is larger, and bounds `t^(p-1)` by `1/480` with Bernoulli's inequality to second order.
- **Rational certificates.** Each real power `t^(-4δ)` is bounded by a rational `r` through `(1/t)^a ≤ r^b`. The numerical checks accompanying the paper enclose logarithms instead.

## Remaining written proofs

- Theorem 1, Proposition 3 as a whole, the transfer to multiples of nine and the seven-symbol lower bound. The extension of Corollary 6 to three classes also uses Theorem 1.
- The tangent certificates for the one-percent comparison in Table 2, the large-prime asymptotic for the optimal admissible parameter, and the refinement using the exact moment generating function.
- Corollary 6(b,c) on steps with large support and counts at all prime-power reductions, and the two numerical examples after that corollary.
- Section 7, including Proposition 7, the cap set bound, Corollary 8 and the iteration for any fixed list of factors.
- Theorem 9 as a whole. The forcing and the arithmetic of the weights are in `Triangular.lean`, `Costs.lean` and `Weights.lean`. The cost of a general shift, the section dimension bound, support deletion, greedy selection, ordered residue count, endpoint obstruction and the linear refinement are not formalised.
- Section 9 on group applications and limits, including the word maps on finite `p`-groups, the gain when `p^e` divides both multipliers, and the coefficient obstruction for digit weights.
- The example of ten points in `Z_4^2` and the other extremal examples.
