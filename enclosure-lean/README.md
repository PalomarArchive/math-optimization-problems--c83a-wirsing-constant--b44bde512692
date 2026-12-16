# Wirsing Constant 221-Digit Enclosure (`C_83a`)

This directory contains the Lean 4.36.0 (`Mathlib v4.36.0`) formalization of `ErdosC83a.wirsing_constant_enclosure` for [`teorth/optimizationproblems` constant `83a`](https://teorth.github.io/optimizationproblems/constants/83a.html). The theorem proves two statements for two explicit 221-decimal-digit rationals satisfying $\text{wirsingHi} - \text{wirsingLo} = 10^{-221}$:

1. **Conditional spectral enclosure**: For every eigenpair $(f, -\lambda)$ of `gkwOp` such that $h(x) = ((1 + x) f(x))'$ is continuous, nonnegative on $[0, 1]$, and positive somewhere,
   $$\text{wirsingLo} < \lambda < \text{wirsingHi}.$$
   The Lean statement uses real-line representatives $f : \mathbb{R} \to \mathbb{R}$ with `HasDerivAt` (ordinary two-sided derivatives) at every point of $[0, 1]$, including both endpoints $0$ and $1$, rather than `HasDerivWithinAt`.
2. **Unconditional finite-iterate error bounds**: There exist $0 < K_1 \le K_2$ such that for every $n \in \mathbb{N}$,
   $$K_1 \cdot \text{wirsingLo}^n \le \sup_{x \in [0, 1]} |r_n(x)| \le K_2 \cdot \text{wirsingHi}^n, \qquad r_n(x) = m_n(x) - \frac{\log(1 + x)}{\log 2}.$$

(See [Scope & Limitations](#scope--limitations) for the unformalized classical identification with the Wirsing constant $C_{83} = |\lambda_2|$. `ErdosC83a` is a historical namespace identifier unrelated to Erdős.)

## Comparison Benchmarks

| Reference | Interval / Width | Notes |
| :--- | :--- | :--- |
| `[MR1987]` (Mayer & Roepstorff, *J. Stat. Phys.* **47**, 1987, 149–171) | $[0.30366299, 0.30366327]$ | Generalized Temple inequalities. |
| `[GKW2026]` (Nisoli, [arXiv:2602.19435](https://arxiv.org/abs/2602.19435), 2026) | Thm 1.1: width $2 \times 10^{-175}$; §5.4: width $10^{-175}$ | Also proves spectral isolation, simplicity, and expansion (outside the scope of this Lean proof). |
| This formalization | Width $10^{-221}$ | Two-sided bounds (1) and (2) above; endpoint width is $10^{46}$ times narrower than `[GKW2026]` §5.4. |
| `[GuptaC832026]` (Gupta, 14 Dec 2026, [mnn31/wirsing-83a@212ca18a](https://github.com/mnn31/wirsing-83a/tree/212ca18a95e4cf122687bfb8c2548a0ffe591c30)) | Width $81898 \times 10^{-349} < 10^{-344}$ (`*`) | Narrower subsequent unrefereed starred candidate on `constants/83a.md` (no Lean proof or independent replay recorded). |

(Keith M. Briggs's 2003 preprint, OEIS A038517, gives a non-certified high-precision numerical computation.)

## Proof Architecture

1. **Positive Operator Identity & Positivity (`Wirsing/Defs.lean`, `Wirsing/OperatorIdentity.lean`, `Wirsing/TransferDerivative.lean`)**:
   - *Derivative identity*: `hasDerivAt_one_add_mul_gkwOp` proves termwise differentiability of the GKW transfer operator series: for $f : \mathbb{R} \to \mathbb{R}$ with ordinary derivative `HasDerivAt (fun t => (1 + t) * f t) (h x) x` on $[0, 1]$, $((1 + x)\,\mathrm{gkwOp}\,f(x))' = -\mathrm{wirsingOp}\,h(x)$ on $[0, 1]$, together with invariance of the Gauss measure (`gauss_measure_invariant`), continuity, and monotonicity of `wirsingOp`.
   - *Why general strong positivity fails*: At $x = 1$, every evaluation point $1/(x+k+1)$ and integration interval $[1/(x+k+2), 1/(x+k+1)]$ lies in $[0, 1/2]$, so a continuous nonnegative function supported in $(1/2, 1]$ can vanish under `wirsingOp` at $x = 1$.
   - *Positivity propagation*: Instead, `Wirsing/OperatorIdentity.lean` proves (via the local `have` step `hU_int_pos` inside `collatz_wielandt_eigenvalue`, not a standalone public lemma) that `wirsingOp` maps any continuous nonnegative function strictly positive somewhere on $(0, 1/2)$ to a strictly positive function on all of $[0, 1]$.
   - *Collatz–Wielandt bracket (`collatz_wielandt_eigenvalue`)*: For an eigenfunction $h \ge 0$ with `wirsingOp h = λ h` and $h(x_0) > 0$, even if $x_0 \in [1/2, 1]$, the $k = 0$ integral over $[1/2, 1]$ gives $0 < (\mathrm{wirsingOp}\,h)(0) = \lambda h(0)$, forcing positivity on $(0, 1/2)$ by continuity (local `have` `hex_in_half`), and hence $h(x) > 0$ on all of $[0, 1]$ (local `have` `hh_all_pos`). Thus $\min_{x \in [0, 1]} h(x)/\hat{\phi}(x) > 0$. Any continuous $\hat{\phi}$ on $[0, 1]$ with $\hat{\phi} \ge 7$ and $|\lambda_0 \hat{\phi} - \mathrm{wirsingOp}\,\hat{\phi}| \le \varepsilon$ gives $\lambda_0 - \varepsilon/7 \le \lambda \le \lambda_0 + \varepsilon/7$.
   - *Finite-iterate error sandwich (`gaussKuzminErr_rate_sandwich`)*: Given $0 < \lambda_{\mathrm{lo}} \le \lambda_{\mathrm{hi}}$ and a continuous positive $\hat{\phi}$ ($c_{\mathrm{lo}} \le \hat{\phi} \le c_{\mathrm{hi}}$) satisfying $\lambda_{\mathrm{lo}} \hat{\phi} \le \mathrm{wirsingOp}\,\hat{\phi} \le \lambda_{\mathrm{hi}} \hat{\phi}$ on $[0, 1]$ (obtained from the residual bound, $\hat{\phi} \ge 7$, and the strict endpoint checks discharged in `Wirsing/Cert/Final.lean` and consumed by the assembly lemmas in `Wirsing/Assembly.lean`), monotonicity compares $\mathrm{wirsingOp}^{[n]}(1)$ against $\hat{\phi}$, yielding slope bounds $A_1 \lambda_{\mathrm{lo}}^n \le F_n'(t) \le A_2 \lambda_{\mathrm{hi}}^n$ on $[0, 1]$ for $F_n(t) = (-1)^n (1 + t)\,\mathrm{gkwErrDensity}_n(t)$ ($A_1 = c_{\mathrm{lo}}/c_{\mathrm{hi}}$, $A_2 = c_{\mathrm{hi}}/c_{\mathrm{lo}}$).
   - *Zero crossing and error constants*: Since $r_n(0) = r_n(1) = 0$, $\int_0^1 F_n(t)/(1+t)\,dt = 0$, forcing a zero $c \in [0, 1]$ with $F_n(c) = 0$ by `intermediate_value_Icc`. Integrating $(-F_n(t))/(1+t)$ on $[0, c]$ and $F_n(t)/(1+t)$ on $[c, 1]$ gives $|r_n(c)| \ge A_1 \lambda_{\mathrm{lo}}^n \max(c^2, (1-c)^2)/4 \ge (A_1/16)\lambda_{\mathrm{lo}}^n$, while integrating $|F_n(t)|/(1+t) \le A_2 \lambda_{\mathrm{hi}}^n$ yields $|r_n(x)| \le A_2 \lambda_{\mathrm{hi}}^n$ on $[0, 1]$.

2. **Real Euler–Maclaurin Formula & Hurwitz Zeta Shards (`Wirsing/EulerMaclaurin.lean`, `Wirsing/BernoulliCert.lean`, `Wirsing/ZetaCert.lean`, `Wirsing/Cert/Bernoulli.lean`, `Wirsing/Cert/Zeta0..13.lean`, `Wirsing/Cert/ZetaAll.lean`)**:
   - Proves the order-$2R$ real Euler–Maclaurin formula (`hurwitzZeta_euler_maclaurin`) for $\zeta(s, b) = \sum_{k=0}^\infty (b + k)^{-s}$ using Mathlib's `Polynomial.bernoulli` and `bernoulli`, with the triangle remainder bound $|B_{2R}(u)|/(2R)! \le \sum_{j=0}^{2R} \binom{2R}{j}|B_j|/(2R)!$ on $[0, 1]$.
   - Certifies the even Bernoulli table up to $B_{180}$ (`91` entries), Euler–Maclaurin coefficients `emCoeffs90`, and triangle-bound rationals at orders $2R = 110$ ($R = 55$) and $2R = 180$ ($R = 90$) via `decide +kernel`, then certifies `632` scaled Hurwitz zeta enclosures $5^s \zeta(s, 11/2)$ (`z5All.length = 632`) distributed across `14` shards (`Zeta0..13`).

3. **260-Pole Rational Approximate Eigenfunction & 4-Piece Taylor Decomposition (`Wirsing/FixedPointIv.lean`, `Wirsing/PoleAnalytic.lean`, `Wirsing/PoleCert.lean`, `Wirsing/CertBridge.lean`, `Wirsing/Assembly.lean`, `Wirsing/GkwFullBridge.lean`, `Wirsing/TailCert.lean`, `Wirsing/TailAssembly.lean`, `Wirsing/ShardCombine.lean`, `Wirsing/ShardHelpers.lean`, `Wirsing/Cert/Data.lean`)**:
   - Uses 860-bit outward-rounded fixed-point integer interval arithmetic (`scaleBits = 860`, `scaleR = 2^860`, `fshr`/`cshr`) to expand $\lambda_0 \hat{\phi}(1/2 + u) - (\mathrm{wirsingOp}\,\hat{\phi})(1/2 + u)$ on $|u| \le 1/2$ to degree $M - 2 = 523$ ($524$ terms, $m = 1, \dots, 524$, with $M = 525$) across four certified pieces:
     - **Piece 1 (`Cert/PhiPoles0..3.lean`, `Cert/PhiPos.lean`)**: 260 poles (`polesAll` across `Poles0..3`) contributing $\lambda_0 \hat{\phi}(1/2 + u)$ (`g1All`, remainder `rem1All`). `Cert/PhiPos.lean` also certifies $\hat{\phi}(x) \ge 7$ on $[0, 1]$ (`phi_ge_7`) via `checkPhiPos16`, evaluating the 25-term (degree-24) Horner truncation (`g1All` indices `0..24`) on `16` subintervals covering $[-1/2, 1/2]$ and subtracting the tail bound `phiTailHi` covering `g1All.drop 25` plus `rem1All`.
     - **Piece 2A (`Cert/GkwPoles2A.lean`) & Piece 2B (`Cert/GkwPoles0..7.lean`, `Cert/GkwPolesAll.lean`)**: direct transfer-operator terms for $k = 1, 2, 3, 4$, yielding `g2aAcc`/`rem2aHi` and `g2bAll`/`rem2bAll`.
     - **Piece 3A & Maclaurin Tail (`Cert/Mac0..3.lean`, `Cert/MacAll.lean`, `Cert/Tail0..5.lean`, `Cert/TailAll.lean`)**: expands the $k \ge 5$ Hurwitz-zeta series through $P = 360$ Maclaurin terms (`dAll.length = 360`, tail `macTailAll`) and `mTail = 270` derivative orders across `6` shards (`Tail0..5`), yielding `g3All` (length `524`, with `254` zero-padded tail entries) and `tailRemAll`.

4. **Master Certificate Discharge & Endpoint Verification (`Wirsing/Cert/Final.lean`, `Solution.lean`, `AxiomAudit.lean`)**:
   - Sums the four length-524 interval lists into `gTotal` (`gTotal_eq`), combines all six error budgets (`seriesTailBoundGo 1 gTotal 0 + rem1All + rem2aHi + rem2bAll + tailRemAll + cdiv (4 * 362 * macTailAll) (5 ^ 361)`), and discharges the strict integer endpoint checks `lo_endpoint_ok` and `hi_endpoint_ok` against `7 * wirsingLo` and `7 * wirsingHi` in `Wirsing/Cert/Final.lean` via `decide +kernel`, passing them into the assembly lemmas.

## Scope & Limitations

- The following classical facts (from Wirsing 1974) are **not** formalized here and are used only in the classical interpretation connecting the verified bounds to $C_{83} = |\lambda_2|$: existence of an eigenpair satisfying (1), identification of its eigenvalue $\lambda$ with the subdominant eigenvalue $|\lambda_2|$ (including spectral simplicity/isolation), and existence of the asymptotic decay-rate limit $\lim_{n \to \infty} (\sup |r_n|)^{1/n}$. (Note that Part 2 unconditionally gives $\text{wirsingLo} \le \liminf (\sup |r_n|)^{1/n} \le \limsup (\sup |r_n|)^{1/n} \le \text{wirsingHi}$.)
- Part 1 uses `HasDerivAt` at endpoints $0$ and $1$ rather than one-sided `HasDerivWithinAt`.
- Offline scripts used to generate the certificate data are not included; the repository verifies the stored certificate only.
- This formalization is not independently peer-reviewed.

## Verification & Building

`Solution.lean` and its proof imports use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` or `native_decide` (`Challenge.lean` retains the intentional `sorry` placeholder for Comparator checking). `AxiomAudit.lean` locks the expected axiom output via `#guard_msgs`.

```bash
lake build
```

## Automation & AI Assistance

Offline numerical scripts generated the 260-pole approximate eigenfunction, order-180 Euler–Maclaurin tables, and 860-bit fixed-point integer interval shards under `Wirsing/Cert/*.lean` (verified inside Lean via `decide +kernel`). AI assistance helped write the Lean analytic theory and tactic scripts; see `formalization.yaml` for metadata.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
