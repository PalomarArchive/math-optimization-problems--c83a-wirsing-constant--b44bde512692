# Wirsing Constant 221-Digit Enclosure (`C_83a`)

Combining Wirsing's (1974) positive operator identity and Collatz–Wielandt spectral bracketing with a 260-pole rational approximate eigenfunction, order-180 real Euler–Maclaurin Hurwitz-zeta bounds, and an 860-bit fixed-point integer interval kernel certificate, this Lean 4.36.0 (`Mathlib v4.36.0`) formalization of `ErdosC83a.wirsing_constant_enclosure` for [`teorth/optimizationproblems` constant `83a`](https://teorth.github.io/optimizationproblems/constants/83a.html) (the Wirsing constant) narrows Nisoli's (2026, §5.4) 175-digit certified enclosure by 46 orders of magnitude to two explicit 221-decimal-digit rational bounds with

$$\text{wirsingHi} - \text{wirsingLo} = 10^{-221}$$

namely:
1. for every already-given $C^1([0, 1])$ eigenpair $(f, -\lambda)$ of the Gauss–Kuzmin–Wirsing (GKW) transfer operator `gkwOp` whose Wirsing derivative $h(x) = ((1 + x) f(x))'$ is continuous, nonnegative, and not identically zero on $[0, 1]$, the strict spectral enclosure $\text{wirsingLo} < \lambda < \text{wirsingHi}$; and
2. the existence of positive constants $0 < K_1 \le K_2$ such that $K_1 \cdot \text{wirsingLo}^n \le \sup_{x \in [0, 1]} |r_n(x)| \le K_2 \cdot \text{wirsingHi}^n$ for every $n \in \mathbb{N}$, where $r_n(x) = m_n(x) - \log(1 + x) / \log 2$ is the Gauss–Kuzmin distribution error,

verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` in proofs and zero `native_decide`. (Eigenpair existence, subdominant eigenvalue simplicity, existence of the asymptotic decay-rate limit, and its identification with $\lambda$ are not formalized here and come from the classical results of Wirsing 1974.)

## Provenance & Comparison Benchmarks

- **Adapted mathematical framework**: Builds on Eduard Wirsing's (1974) positive operator identity $((1 + x)(L f)(x))' = -(W h)(x)$ and Collatz–Wielandt spectral bracketing (*Acta Arithmetica* **24** (1974), 507–528, [doi:10.4064/aa-24-5-507-528](https://doi.org/10.4064/aa-24-5-507-528)), formalized in Lean 4.36.0 in `enclosure-lean/Wirsing/OperatorIdentity.lean` and `enclosure-lean/Wirsing/TransferDerivative.lean`.
- **Newly certified contribution**: Constructs and formally certifies a 260-pole rational approximate eigenfunction $\hat{\phi}$, order-180 real Euler–Maclaurin Hurwitz-zeta bounds for $\zeta(s, 11/2)$, and an 860-bit fixed-point integer interval kernel certificate sharpening the certified enclosure of $C_{83a}$ to width $10^{-221}$.
- **Prior certified benchmarks**:
  - **`[MR1987]`** (Dieter Mayer & Gert Roepstorff, *J. Stat. Phys.* **47** (1987), 149–171): early certified enclosure $0.30366299 \le C_{83a} \le 0.30366327$ via generalized Temple inequalities.
  - **`[GKW2026]`** (Isaia Nisoli, [arXiv:2602.19435](https://arxiv.org/abs/2602.19435), 2026): certified spectral enclosure for $C_{83a}$ to 175 decimal digits (Theorem 1.1 radius $10^{-175}$, tightened in §5.4 to radius $5 \times 10^{-176}$, width $10^{-175}$); the 221-digit enclosure certified here (width $10^{-221}$) narrows the §5.4 interval width by 46 orders of magnitude.

## Repository Layout

- [`enclosure-lean/`](enclosure-lean/) — Complete Lean 4.36.0 formalization (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`, `Wirsing/*.lean` analytic theory, `Wirsing/Cert/*.lean` sharded 860-bit fixed-point kernel certificates, `formalization.yaml`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `SHA256SUMS.txt`). See [`enclosure-lean/README.md`](enclosure-lean/README.md) for the full proof architecture, verification tactics, and scope/limitations.
- `LICENSE` — Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International (`CC-BY-NC-SA-4.0`).

## Building

```bash
cd enclosure-lean
lake build
```

## Automation & AI Assistance

Offline high-precision numerical scripts constructed the 260-pole rational approximate eigenfunction, order-180 Hurwitz-zeta Euler–Maclaurin data, and 860-bit fixed-point integer interval shards (outside the trusted base; every interval and endpoint inequality is verified inside Lean 4.36.0 via `decide +kernel`). AI assistance drafted and structured the Lean 4.36.0 analytic framework and tactic proof scripts. See [`enclosure-lean/formalization.yaml`](enclosure-lean/formalization.yaml) for structured metadata.

---

## License

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
