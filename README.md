# Four-term progressions modulo nine

Mack Grenfell · 17 December 2026

[Paper](paper/main.pdf) · [pdfLaTeX source](paper/main.tex) · [Lean statements and reproduction](formal/README.md)

The paper proves that a subset of ℤ₉ⁿ with no four **distinct** terms in arithmetic progression has density at most exp(−n/(16000 log 3)). A step of order three repeats its first term at the end. The bound forces a step of order nine. The same ordinary avoidance estimate holds for every modulus divisible by nine, by taking cosets.

## Which patterns are covered?

| Result | Hypotheses and conclusion |
| --- | --- |
| Theorem 1 | Four indices in three residue classes modulo an odd prime p. The step has order pᵐ. This includes four consecutive terms modulo every 3ᵐ for m ≥ 2. |
| Theorem 2 | Four indices in two pairs modulo p. This includes four consecutive terms modulo 2ᵐ for m ≥ 2, extending [Karam's modulus-four theorem](https://arxiv.org/abs/2612.27199v1). |
| Theorem 9 | Several input and output pairs with coordinatewise shifts depending on earlier digits. Every nonzero linear combination of the input residues can be required to have large support. The paper also counts distinct ordered tuples of such residues. |

At modulus nine the Table 2 exponent applies to indices 0, 1, 3, 4. The bound for 0, 1, 2, 3 uses Theorem 1. Neither statement gives a fifth consecutive term.

## Verification scope

| Result | Evidence |
| --- | --- |
| Theorem 1, including four consecutive terms modulo nine | Written proof in Sections 1 and 2. No end-to-end Lean proof. |
| Parts of Proposition 3 | [ThreeClasses.lean](formal/ThreeClasses.lean) proves the rank loss for a partial permutation and for four restricted spaces, the bound on isolated blocks given the separated expansions and vanishing hypotheses, and the integer degree inequality. |
| Four consecutive terms at nine | [Nine.lean](formal/Nine.lean) checks the step criterion, the within-fibre map and rank loss, the averaging bound and removal of the factor five. [SamplingNine.lean](formal/SamplingNine.lean) and [CapNine.lean](formal/CapNine.lean) prove the sampling and cap set bounds. Together with [DensityNine.lean](formal/DensityNine.lean), they give the stated density bound from Proposition 3 alone. The proof that four-term avoidance implies Proposition 3 still relies on the paper. |
| Theorem 2, including all admissible parameters and the rate 121/20000 modulo four | Lean, [two_class_bound](formal/Admissible.lean) |
| Admissibility of the eight values in Table 2 | Lean, [table_two_admissible](formal/Admissible.lean) |
| Corollary 6(a) for the two-class patterns | Lean, [reduced_steps_two_classes](formal/Steps.lean) |
| Corollary 6(b,c), the extension to three classes, products, Theorem 9 and its applications, optimality comparisons, exact moments and weight obstructions | Written proofs. The Lean notes identify formalised ingredients. |

The case of twelve terms modulo twelve combines Karam's result with the cap set theorem. Its product avoidance hypothesis need not persist under Cartesian powers.

## Build the PDF

Run these commands from this directory with pdfLaTeX on PATH. The figures and tables are inline.

~~~sh
cd paper
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
~~~

## Run the checks

Use Python 3.10 or later, with the standard library and assertions enabled. The two extended runs include all cases from the shorter runs. Omit their --full options for a quicker check.

~~~sh
cd checks
python3 -B lib.py
python3 -B exact.py
python3 -B three_classes.py
python3 -B carry.py --full
python3 -B matrix.py --full
python3 -B triangular.py
python3 -B extensions.py
python3 -B extremal.py
~~~

| File | Scope |
| --- | --- |
| [three_classes.py](checks/three_classes.py) | Interpolates the two maps in (2), checks (2) against (3), the codimension losses, the count per point, its multiplicativity, sampling and the seven-symbol lower construction. Enumerates all 4,608 pattern/subset combinations in dimension one modulo nine. The standard cut there gives zero detectable blocks on avoiding sets. Raising the cut by one for a stress test gives 1,836 detectable blocks. |
| [exact.py](checks/exact.py) | Rational enclosures of logarithms. Checks the first bound, the tangent certificates for Table 2, the exact moment example, support thresholds, product constants, weight recursion, three pairs modulo nine and the quaternion constant. Tests the two tail bounds at small dimensions. |
| [carry.py](checks/carry.py) | Interpolates both output digits for every multiplier and fixed own residue. Checks the signed carry coefficient, heavier foreign weights and absence of the top foreign layer. The full run covers moduli 4, 8, 16, 32, 64, 9, 27, 81, 25, 125, 49 and 121. |
| [matrix.py](checks/matrix.py) | Constructs the supported spaces and checks opposite pivots, the diagonal, the rank-one expansion and the inequalities on surviving terms for random small instances and pruned sets. |
| [triangular.py](checks/triangular.py) | Tests linear and random triangular maps, powers and commutator words on eleven groups with sampled central series. Enumerates the data for a single section in five small cases. Tests support deletion and greedy extraction on seeded random tensors, and enumerates ordered residue tuples in 15 cases. |
| [extensions.py](checks/extensions.py) | Enumerates primitive-step incidences in small direct summands, the Cartesian-square obstruction modulo twelve, the example modulo 72, deletion on a small product, quaternion cells and the top-digit reduction. |
| [extremal.py](checks/extremal.py) | Enumerates all subsets of the two-dimensional group modulo four and checks Figure 1 and its lift. Also checks the examples of 36 points and 128 points. Maximality of those last two examples is from Elsholtz and Pach. |
| [lib.py](checks/lib.py) | Finite-field helpers with a round-trip test. |

The rational inequalities certify numerical choices conditional on the formulas. Finite enumeration and random tests do not prove the general arguments. The cited theorems are external inputs.

### Independent finite tests for the three-class proof

These additional programs need NumPy (tested with 1.26.4). Run from the repository root with assertions enabled.

~~~sh
python3 -B checks/test_contraction.py
python3 -B checks/test_fibres.py
python3 -B checks/test_sampling.py
~~~

* `test_contraction.py` uses the Newton binomial basis and finite differences. It compares two ways of computing the contraction. In the ten-coordinate sample at nine, the matrix for indices 0, 1, 2, 3 has rank 165 over the three-element field, with 166 allowed labels. This is a sampled submatrix of the unrestricted contraction.
* `test_fibres.py` tests opposite filtrations and isolation on 126 sets at three choices of degree cuts, including two deliberately looser cuts. It also checks deletion on every nonempty subset of the affine plane over the three-element field.
* `test_sampling.py` enumerates the 117 free lines and 117 free planes through zero in the three-dimensional module modulo nine. It checks the primitive-pair probabilities, the rational constants and the normalisation of the four indices.

## Provenance

This work was primarily AI-generated. Codex developed the three-class proof, the later Lean supplements and the independent Python checks, and worked on the two-class proof, the supporting examples, several-pair bounds and revisions. Gemini Neon contributed a symmetric contraction. Claude Fable refined estimates, extended the proofs and wrote the two-class Lean development. Claude Opus audited earlier arguments and edited the manuscript. Automated review included a separate Codex examination of the three-class proof. No human verification or external peer review is claimed.
