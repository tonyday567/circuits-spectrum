# numhask-atg

Arithmetic tensor geometry over `NumHask.Array`, with exact library witnesses and executable examples. The examples use NumHask directly; they do not depend on circuits.

## Examples

- `example-tensor-geometry` evaluates finite shared-index tensors, planar costs, local restrictions and exact cut ranks, including the little Coppersmith–Winograd comparison from *Arithmetic tensor geometry*.
- `example-interpolation` evaluates and multiplies exact sparse polynomials, recovers product coefficients from samples at 0, 1 and -1, and uses the same Lagrange maps to reconstruct the binary addition tensor.
- `example-planar-geometry` evaluates overflow-safe spectral smooth maxima, entropy-optimal weights, transport and copying bounds, detour gains and the optimal normalized heavy-wire triangle placements.
- `example-two-error` validates exact dyadic and divisible decompositions, constructs Chapter 8's rank-one identity impostor, and checks the modulo-two and numerical cut-rank bounds.
- `example-arithmetic-transfer` covers Chapters 9–11: finite planar capacity, modular thresholds and grids, exact signed-permutation averages, quadratic traces, transfer decompositions and uniform-certificate budgets.
- `example-slice-rank` evaluates Chapter 12's finite arithmetic slice-rank bound, exact conjugate transfer and encoded diagonal counterexample, including the book's `d = 2^40` finite estimate.
- `example-applications` covers Chapters 14–15's explicit inspection, repeated-block, parity and hidden-position tensors, exact local restrictions, shared-label gains, abc margins and toy parameter contradictions.
- `example-value` covers Chapter 16's sparse value tensors, exact rational and prime-field label ranks, masked-digit gains, normalized excess and degree-pressure bounds.
- `example-filtration` covers Chapter 17's vanishing-order means and truncations, fixed-line bounds, exact line and hyperbola orbit factors, and bidegree evaluation-grid ranks.
- `example-tensor-functionals` evaluates quantum functionals on exact published moment polytopes and fixed-support Strassen approximations for W, GHZ and Coppersmith–Winograd tensors against frozen SciPy oracles.
- `example-adelic` checks rational product-formula values, primitive tensor heights, Smith-factor comparison, local advantages and placewise-choice budgets against independent Python `Decimal` expectations, including both finite and infinite `diag(1,p^m)` measurements.
- `example-abc` checks coprime sums, exact radicals and logarithmic qualities against independent Python `Decimal` expectations, and retains the effective theorem's six-level threshold symbolically.
- `example-exponential-ring` checks canonical free exponential-ring laws, keeps Terza's two quotient relations nonzero freely, and verifies both under their complex interpretation.
- `example-asymptotic-restriction` screens quantum-function inequalities in both directions, certifying the GHZ/W obstruction and T10/T11 incomparability while reporting an unobstructed finite sample as inconclusive.
- `example-beal` reproduces the bounded perfect-power search in Lemma 2.1 of *Beal's conjecture and primes of order three*. The default uses an independently checked small bound; `--full` runs the published bound below 2^57.
- `example-spectral-height` evaluates the same paper's two frequency profiles, exact scalar contacts, archimedean kernels and logarithmic height-offset identities through `NumHask.ATG.Measurement`.
- `example-euclidean-crossing` checks direct-sum cut ranks and an exact integer crossing identity from *Euclidean geometry in the asymptotic spectrum of tensors*, with separate asymptotic price calculations.
- `example-fourier-exponent` compares an exact radix-two Walsh circuit with direct matrix evaluation and computes rectangle character-table prices.
- `example-matrix-exponent` constructs the two-by-two matrix multiplication tensor and evaluates the tripod ratio nine-fourths.
- `example-tape-multiplication` multiplies through local tape transitions and exercises exact address interchange, with transition and visited-cell counts.
- `example-kleene-recursion` fixes a self-reading controller and checks its exact `Z(u) = I + F(u)` tensor identity.
- `example-succinct-cook-levin` compares direct NRAM accepting paths with verified execution traces, using bitonic address-time sorting for memory consistency.

The `input/` fixtures and `oracle/` generators provide independent expectations for the abc, adelic and tensor-functional examples. Each example retains its named failing mutants.

## Verification

```bash
cabal build all
cabal run numhask-atg-axioma
cabal run numhask-atg-examples-axioma
```

The library runner checks the exact `NumHask.ATG` witnesses. The examples runner resolves all 22 executables with `cabal list-bin`, runs 54 passing and intentionally failing commands, and exits non-zero if any result contradicts its expectation.
