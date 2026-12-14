# Wirsing Constant 221-Digit Enclosure (`C_83a`)

This directory contains a self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving `ErdosC83a.wirsing_constant_enclosure` for [`teorth/optimizationproblems` constant `83a`](https://teorth.github.io/optimizationproblems/constants/83a.html) (the Wirsing constant). Part 1 proves conditionally — for every already-given $C^1([0, 1])$ eigenpair $(f, -\lambda)$ of `gkwOp` whose Wirsing derivative $((1 + x) f(x))'$ is continuous, nonnegative on $[0, 1]$, and positive somewhere — the 221-digit spectral enclosure

$$\text{wirsingLo} < \lambda < \text{wirsingHi}, \qquad \text{wirsingHi} - \text{wirsingLo} = 10^{-221},$$

and Part 2 proves unconditionally that there exist positive constants $0 < K_1 \le K_2$ giving two-sided bounds $K_1 \cdot \text{wirsingLo}^n \le \sup_{x \in [0, 1]} |r_n(x)| \le K_2 \cdot \text{wirsingHi}^n$ on the Gauss–Kuzmin distribution error $r_n(x) = m_n(x) - \log(1 + x)/\log 2$ for every $n \in \mathbb{N}$,

verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` in proofs and zero `native_decide`.

## Provenance & Comparison Benchmarks

- **Adapted mathematical framework (`Wirsing 1974`)**: Adapts Eduard Wirsing's positive operator identity `((1 + x) * gkwOp f x)' = -wirsingOp h x` and Frobenius/Collatz–Wielandt spectral bracketing (*On the theorem of Gauss-Kusmin-Levy and a Frobenius-type theorem for function spaces*, *Acta Arithmetica* **24** (1974), 507–528, [doi:10.4064/aa-24-5-507-528](https://doi.org/10.4064/aa-24-5-507-528)), formalized in Lean 4.36.0 in `Wirsing/OperatorIdentity.lean` and `Wirsing/TransferDerivative.lean`.
- **Newly certified contribution**: Constructs a 260-pole rational approximate eigenfunction $\hat{\phi}$ for `wirsingOp`, proves self-contained real Euler–Maclaurin bounds up to order $2R = 180$ for Hurwitz zeta values $\zeta(s, 11/2)$, and executes a sharded 860-bit exact fixed-point integer interval certificate inside the Lean 4.36.0 kernel to enclose $C_{83a}$ within width $10^{-221}$.
- **Prior certified benchmarks**:
  - **`[MR1987]`** (Dieter Mayer & Gert Roepstorff, *J. Stat. Phys.* **47** (1987), 149–171): early certified enclosure $0.30366299 \le C_{83a} \le 0.30366327$ via generalized Temple inequalities.
  - **`[GKW2026]`** (Isaia Nisoli, *Certified spectral approximation of transfer operators and the Gauss map*, [arXiv:2602.19435](https://arxiv.org/abs/2602.19435), 2026): certified spectral enclosure to 175 decimal digits (Theorem 1.1 radius $10^{-175}$, tightened in §5.4 to radius $5 \times 10^{-176}$, width $10^{-175}$; Nisoli also establishes spectral isolation, simplicity, and spectral expansion). Our 221-digit rational enclosure (width $10^{-221}$) narrows the §5.4 interval width by 46 orders of magnitude. (Keith M. Briggs's 2003 preprint, OEIS A038517, provides a non-certified high-precision numerical computation.)

## Proof Architecture

1. **Positive Operator Identity & Collatz–Wielandt Spectral Sandwich (`Wirsing/Defs.lean`, `Wirsing/OperatorIdentity.lean`, `Wirsing/TransferDerivative.lean`)**:
   - Proves termwise differentiability of the GKW transfer operator series (`hasDerivAt_one_add_mul_gkwOp`): for any $C^1([0,1])$ function $f$ with $h(x) = ((1 + x)f(x))'$, $((1 + x)\,\mathrm{gkwOp}\,f(x))' = -\mathrm{wirsingOp}\,h(x)$ on $[0, 1]$, along with invariance of the Gauss measure (`gauss_measure_invariant`), continuity, and monotonicity of `wirsingOp`. Because at $x = 1$ every evaluation point $1/(x+k+1)$ and integration interval $[1/(x+k+2), 1/(x+k+1)]$ lies in $[0, 1/2]$, a continuous nonnegative function supported in $(1/2, 1]$ can vanish under `wirsingOp` at $x = 1$; instead, `Wirsing/OperatorIdentity.lean` proves that `wirsingOp` maps any continuous nonnegative function strictly positive somewhere on $(0, 1/2)$ to a strictly positive function on all of $[0, 1]$ (`hU_int_pos`).
   - Proves the Collatz–Wielandt bracket (`collatz_wielandt_eigenvalue`) and Gauss–Kuzmin error rate sandwich (`gaussKuzminErr_rate_sandwich`): for the lower bound on an eigenfunction $h \ge 0$ satisfying `wirsingOp h = λ h` and $h(x_0) > 0$, even if $x_0 \in [1/2, 1]$, the $k = 0$ integral term over $[1/2, 1]$ yields $0 < (\mathrm{wirsingOp}\,h)(0) = \lambda h(0)$, forcing $h(0) > 0$ and positivity on $(0, 1/2)$ by continuity (`hex_in_half`), after which `hU_int_pos` and the eigenrelation propagate strict positivity $h(x) > 0$ across all of $[0, 1]$ (`hh_all_pos`), guaranteeing $\min_{x \in [0, 1]} h(x)/\hat{\phi}(x) > 0$ and permitting cancellation at the minimizer. Consequently, any continuous test function $\hat{\phi}$ on $[0, 1]$ satisfying $\hat{\phi} \ge 7 > 0$ and $|\lambda_0 \hat{\phi}(x) - (\mathrm{wirsingOp}\,\hat{\phi})(x)| \le \varepsilon$ uniformly on $[0, 1]$ yields $\lambda_0 - \varepsilon/7 \le \lambda \le \lambda_0 + \varepsilon/7$ for every nontrivial nonnegative-derivative $C^1([0,1])$ eigenpair $(f, -\lambda)$ of `gkwOp`, and—whenever $0 < \lambda_0 - \varepsilon/7$ (in particular for our certified positive endpoints `wirsingLo` and `wirsingHi`)—also yields $K_1 (\lambda_0 - \varepsilon/7)^n \le \sup_{x \in [0, 1]} |r_n(x)| \le K_2 (\lambda_0 + \varepsilon/7)^n$ for all $n \in \mathbb{N}$ for some positive constants $0 < K_1 \le K_2$.
2. **Real Euler–Maclaurin Formula & Hurwitz Zeta Shards (`Wirsing/EulerMaclaurin.lean`, `Wirsing/BernoulliCert.lean`, `Wirsing/ZetaCert.lean`, `Wirsing/Cert/Bernoulli.lean`, `Wirsing/Cert/Zeta0..13.lean`, `Wirsing/Cert/ZetaAll.lean`)**:
   - Proves the order-$2R$ real Euler–Maclaurin formula (`hurwitzZeta_euler_maclaurin`) for $\zeta(s, b) = \sum_{k=0}^\infty (b + k)^{-s}$ using Mathlib's `Polynomial.bernoulli` and `bernoulli`, with the elementary triangle remainder bound $|B_{2R}(u)|/(2R)! \le \sum_{j=0}^{2R} \binom{2R}{j}|B_j|/(2R)!$ on $[0, 1]$.
   - Certifies the even Bernoulli table up to $B_{180}$ (`91` entries), Euler–Maclaurin coefficients `emCoeffs90`, and exact triangle-bound rationals at orders $2R = 110$ ($R = 55$) and $2R = 180$ ($R = 90$) via `decide +kernel`, then certifies `632` scaled Hurwitz zeta enclosures $5^s \zeta(s, 11/2)$ (`z5All.length = 632`) across `14` parallel shards (`Zeta0..13`).
3. **260-Pole Rational Approximate Eigenfunction & 4-Piece Taylor Decomposition (`Wirsing/FixedPointIv.lean`, `Wirsing/PoleAnalytic.lean`, `Wirsing/PoleCert.lean`, `Wirsing/CertBridge.lean`, `Wirsing/Assembly.lean`, `Wirsing/GkwFullBridge.lean`, `Wirsing/TailCert.lean`, `Wirsing/TailAssembly.lean`)**:
   - Uses 860-bit outward-rounded fixed-point integer interval arithmetic (`scaleBits = 860`, `scaleR = 2^860`, `fshr`/`cshr`) to expand $\lambda_0 \hat{\phi}(1/2 + u) - (\mathrm{wirsingOp}\,\hat{\phi})(1/2 + u)$ on $|u| \le 1/2$ to degree $M - 2 = 523$ ($524$ terms, $m = 1, \dots, 524$, with $M = 525$) across four certified pieces:
     - **Piece 1 (`Cert/PhiPoles0..3.lean`, `Cert/PhiPos.lean`)**: 260 poles (`polesAll` across `Poles0..3`) contributing $\lambda_0 \hat{\phi}(1/2 + u)$ (`g1All`, remainder `rem1All`). `Cert/PhiPos.lean` also certifies $\hat{\phi}(x) \ge 7$ on $[0, 1]$ (`phi_ge_7`) via `checkPhiPos16`, evaluating the 25-term (degree-24) Horner truncation (`g1All` 0-based indices `0..24`, corresponding to $m = 1, \dots, 25$) on `16` subintervals covering $[-1/2, 1/2]$ and subtracting the certified tail bound `phiTailHi` covering `g1All.drop 25` (0-based indices `25..523`, corresponding to $m = 26, \dots, 524$) plus `rem1All`.
     - **Piece 2A (`Cert/GkwPoles2A.lean`) & Piece 2B (`Cert/GkwPoles0..7.lean`, `Cert/GkwPolesAll.lean`)**: direct transfer-operator terms for $k = 1, 2, 3, 4$, yielding `g2aAcc`/`rem2aHi` and `g2bAll`/`rem2bAll`.
     - **Piece 3A & Maclaurin Tail (`Cert/Mac0..3.lean`, `Cert/MacAll.lean`, `Cert/Tail0..5.lean`, `Cert/TailAll.lean`)**: expands the $k \ge 5$ Hurwitz-zeta series through $P = 360$ Maclaurin terms (`dAll.length = 360`, tail `macTailAll`) and `mTail = 270` derivative orders across `6` parallel shards (`Tail0..5`), yielding `g3All` (length `524`) and `tailRemAll`.
4. **Master Certificate Discharge & Endpoint Verification (`Wirsing/Cert/Final.lean`, `Solution.lean`, `AxiomAudit.lean`)**:
   - Sums the four length-524 interval lists into `gTotal` (`gTotal_eq`), combines all six error budgets (`seriesTailBoundGo 1 gTotal 0 + rem1All + rem2aHi + rem2bAll + tailRemAll + cdiv (4 * 362 * macTailAll) (5 ^ 361)`), and discharges the strict integer endpoint checks `lo_endpoint_ok` and `hi_endpoint_ok` against `7 * wirsingLo` and `7 * wirsingHi` by `decide +kernel`.
   - Analytic bridge lemmas use standard Mathlib tactics (`ring`, `linarith`, `nlinarith`, `field_simp`, `omega`, `norm_num`, `positivity`, `simp`); sharded fixed-point interval checks and integer endpoint checks execute inside the Lean 4.36.0 kernel via `decide +kernel` (with small arithmetic side conditions by `decide`).

## Scope & Limitations

- The Lean theorem `ErdosC83a.wirsing_constant_enclosure` certifies both (1) the strict 221-decimal-digit conditional spectral enclosure `wirsingLo < lam < wirsingHi` (`wirsingHi - wirsingLo = 10^-221`) for every already-given $C^1([0, 1])$ eigenpair $(f, -\lambda)$ of `gkwOp` with continuous, nonnegative, non-identically-zero Wirsing derivative $((1 + x)f(x))'$, and (2) the existence of positive constants $0 < K_1 \le K_2$ giving the unconditional two-base finite-iterate bounds $K_1 \cdot \text{wirsingLo}^n \le \sup_{x \in [0, 1]} |r_n(x)| \le K_2 \cdot \text{wirsingHi}^n$ for every $n \in \mathbb{N}$ on the Gauss–Kuzmin error $r_n(x) = m_n(x) - \log(1 + x)/\log 2$.
- **Classical results not formalized here**: This formalization does not prove existence or subdominant eigenvalue simplicity of the GKW eigenpair, existence of the asymptotic decay-rate limit $\lim_{n \to \infty} (\sup |r_n|)^{1/n}$, or its identification with the spectral parameter $\lambda$ (those classical results of Wirsing 1974 are used externally to interpret the two verified bounds as an enclosure of the classical Wirsing constant). Likewise, it does not prove irrationality, transcendence, or algebraic independence of the Wirsing constant.

## Building

```bash
lake build
```

## Automation & AI Assistance

Offline high-precision numerical scripts constructed the 260-pole rational approximate eigenfunction, order-180 Hurwitz-zeta Euler–Maclaurin tables, and 860-bit fixed-point integer interval shards under `Wirsing/Cert/*.lean` (outside the trusted base; every interval and endpoint inequality is verified inside Lean 4.36.0 via `decide +kernel`). AI assistance drafted and structured the Lean 4.36.0 analytic theory and tactic proof scripts; see `formalization.yaml` for structured automation metadata.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
