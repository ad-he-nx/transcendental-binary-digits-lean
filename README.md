# Transcendental numbers and their binary digits

## A characterization of ordinary and exponential periods

Adam Henriksson · 26 December 2026

[Preprint](paper/Periods.pdf) · [LaTeX source](paper/Periods.tex) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Palomar metadata](formalization.yaml)

Which transcendental numbers are periods? For each of the two classes, the answer can be read from two nondecreasing counters. At stage $h$, both use only the integer parts and the first $h$ binary digits of the real and imaginary parts of $z$.

The first counter tests integer polynomials for nonvanishing at $z$. The second tests candidate integral representations against rational grid sums. A complex number is a transcendental member of the chosen class if and only if the first counter tends to infinity and the second stays bounded.

The ordinary class uses an absolutely convergent rational integral for each component. The exponential class uses a proper exponent with bounded imaginary part.

## Results in the comparison

[Challenge.lean](Challenge.lean) gives the definitions and eleven statements in the namespace `BinaryPeriods`. [Solution.lean](Solution.lean) gives the proofs. The list in [comparator.json](comparator.json) fixes the scope of the comparison.

| Paper | Lean declarations | Content |
|---|---|---|
| Theorem 1 (1) | `ordinary_moments` | Both components are coordinate moments of a single compact semialgebraic body of volume one in a prescribed box. |
| Theorem 1 (2) | `exponential_kernel` | A single integral of $e^{-s+iv}$ over a closed semialgebraic subset of the prescribed envelope represents the exponential period. In both representations the set is the closure of its nonempty interior. |
| Proposition 5 | `block_integrals` | Each component is a finite sum of integrals over unit cubes. |
| Lemma 6 and (10) | `grid_rate`, `rational_grids` | For each fixed list of blocks the rational grid error is eventually at most $K4^{-n}$. The constant and starting index may depend on the list. The limits characterize the two classes. |
| Theorem 7 | `monotonicity`, `finite_prefix` | Both counters are nondecreasing. Inputs agreeing through stage $h$ give the same values at that stage. |
| Theorem 7 | `transcendence`, `period_membership` | Divergence detects transcendence. Boundedness of the second counter detects membership. |
| Theorem 7 | `ordinary_digits`, `exponential_digits` | The two binary criteria hold for every complex number, in both directions. |

For a real component $x$, the prefix of order $n$ is $\lfloor 2^n x\rfloor$. This convention covers negative values and chooses trailing zeros at dyadic rationals. The parameter `false` selects ordinary periods and `true` selects exponential periods.

## Scope of the exponential result

The starting point is a naive exponential integral in real coordinates. [Presentation](Challenge.lean) specifies a closed semialgebraic support, compatible local orientations outside a lower-dimensional set, local regularity, properness, the strip condition and a finite partition for integration. [NaiveComplex.lean](NaiveComplex.lean) proves convergence and independence of the partition. [Solution.lean](Solution.lean) identifies the resulting values with those used in the proof.

The geometric interpretation of this presentation and the passage to the absolutely convergent class use [Commelin, Habegger and Huber, *Exponential periods and o-minimality*](https://arxiv.org/abs/2007.08280v4) in the paper. These steps lie outside the Lean comparison. The comparison also excludes the later results in Sections 7 and 8 and the separate supplement. The complete original archive is available with v2.

## Reproducing the checks

The comparison uses Lean 4.36.0 and [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The v2 archive uses Lean 4.34.1 and [Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612). The port uses Lean’s module system, updates the polynomial representation and writes out the encodings of the polynomial and sign-test syntax in [BlockEncoding.lean](BlockEncoding.lean). The dependency files [PrimePeriodsV2.lean](PrimePeriodsV2.lean) and [PrimePeriodsV3.lean](PrimePeriodsV3.lean) both come from the v2 archive. Their filenames refer to stages of the earlier development.

With Git, Elan and Bubblewrap installed on 64-bit Linux, run the following from the repository root.

```sh
lake exe cache get
lake build
lake env lean CheckSubmission.lean
lake env leanchecker -v Solution
lake comparator --config comparator.json
```

[CheckSubmission.lean](CheckSubmission.lean) prints the [statements and their axiom dependencies](Statements.txt). The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The eleven proof placeholders in the challenge mark the statements to compare. The solution imports the proof modules independently.

[Palomar preflight](.github/workflows/preflight.yml) runs the full mechanical checks on the selected commit. [GitHub Actions](https://github.com/ad-he-nx/transcendental-binary-digits-lean/actions/workflows/preflight.yml) records each run and its status.

## Authorship and review

AI tools assisted with the research, programming and drafting. GPT-6.3 Astra made the principal AI contribution to the proof. OpenAI Codex (GPT-6) prepared the Lean port and comparison. The preprint has not undergone peer review.

[Creative Commons Attribution 4.0 International](LICENSE) applies to the original material. The [OpenAI math sources](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) in [OAI](OAI) and the semialgebraic definitions drawn from them retain their [Apache 2.0 license](OAI/LICENSE). The [third-party notices](THIRD-PARTY-NOTICES.txt) list the porting changes and the Mathlib source of the tree encoding.

## Versions

| Zenodo | Date |
|---|---|
| [v1](https://zenodo.org/records/24970175) | 8 December 2026 |
| [v2](https://zenodo.org/records/25664113) | 26 December 2026 |
