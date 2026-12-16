# Wirsing Constant 221-Digit Enclosure (`C_83a`)

Lean verifies a conditional spectral enclosure and unconditional finite-iterate Gauss–Kuzmin error bounds with rational endpoints of width $10^{-221}$ (`ErdosC83a.wirsing_constant_enclosure`, [`teorth/optimizationproblems` constant `83a`](https://teorth.github.io/optimizationproblems/constants/83a.html)). Identifying the enclosed parameter with the classical Wirsing constant $C_{83} = |\lambda_2|$ uses Wirsing's (1974) spectral theory.

The theorem proves two statements for two explicit 221-decimal-digit rationals satisfying $\text{wirsingHi} - \text{wirsingLo} = 10^{-221}$:

1. **Conditional spectral enclosure**: For every eigenpair $(f, -\lambda)$ of the Gauss–Kuzmin–Wirsing (GKW) transfer operator `gkwOp` such that $h(x) = ((1 + x) f(x))'$ is continuous, nonnegative, and not identically zero on $[0, 1]$, one has $\text{wirsingLo} < \lambda < \text{wirsingHi}$. (The Lean statement uses real-line representatives with `HasDerivAt` — ordinary two-sided derivatives — at every point of $[0, 1]$, including both endpoints $0$ and $1$, rather than `HasDerivWithinAt`.)
2. **Unconditional finite-iterate error bounds**: There exist constants $0 < K_1 \le K_2$ such that $K_1 \cdot \text{wirsingLo}^n \le \sup_{x \in [0, 1]} |r_n(x)| \le K_2 \cdot \text{wirsingHi}^n$ for every $n \in \mathbb{N}$, where $r_n(x) = m_n(x) - \log(1 + x) / \log 2$ is the Gauss–Kuzmin distribution error. (This unconditionally implies that both $\liminf$ and $\limsup$ of $(\sup |r_n|)^{1/n}$ lie in $[\text{wirsingLo}, \text{wirsingHi}]$.)

**Classical identification not formalized here**: Existence of an eigenpair satisfying (1) and its identification as the subdominant eigenvalue $\lambda_2$ (along with spectral simplicity/isolation, and existence of the decay-rate limit if equated with $\lim (\sup |r_n|)^{1/n}$) rely externally on Wirsing (1974).

The proof uses Wirsing's positive operator identity, Collatz–Wielandt bracketing, a 260-pole rational approximate eigenfunction, order-180 real Euler–Maclaurin Hurwitz-zeta bounds, and an 860-bit fixed-point integer interval certificate verified inside Lean 4.36.0 (`Mathlib v4.36.0`). (`ErdosC83a` is a historical namespace identifier preserved for compatibility; the Wirsing constant is unrelated to Erdős.)

## Provenance & Comparison Benchmarks

- **Mathematical source**: Uses Eduard Wirsing's (1974) positive operator identity $((1 + x)(L f)(x))' = -(W h)(x)$ and Collatz–Wielandt spectral bracketing (*Acta Arithmetica* **24** (1974), 507–528, [doi:10.4064/aa-24-5-507-528](https://doi.org/10.4064/aa-24-5-507-528)), formalized in `enclosure-lean/Wirsing/OperatorIdentity.lean` and `enclosure-lean/Wirsing/TransferDerivative.lean`.
- **Numerical certificate**: The certificate uses a 260-pole rational approximate eigenfunction $\hat{\phi}$, order-180 real Euler–Maclaurin Hurwitz-zeta bounds for $\zeta(s, 11/2)$, and sharded 860-bit fixed-point integer intervals of endpoint width $10^{-221}$.
- **Comparison on `constants/83a.md`** (this is not the narrowest reported interval):
  - **`[MR1987]`** (Mayer & Roepstorff, *J. Stat. Phys.* **47** (1987), 149–171): certified enclosure $0.30366299 \le C_{83a} \le 0.30366327$.
  - **`[GKW2026]`** (Isaia Nisoli, [arXiv:2602.19435](https://arxiv.org/abs/2602.19435), 2026): certified spectral enclosure (Theorem 1.1 radius $10^{-175}$, width $2 \times 10^{-175}$; §5.4 radius $5 \times 10^{-176}$, width $10^{-175}$), together with spectral isolation, simplicity, and expansion (which are outside the scope of this Lean formalization). Our endpoint width $10^{-221}$ narrows the §5.4 interval width by 46 orders of magnitude.
  - **`[GuptaC832026]`** (Manan Gupta, 14 December 2026, [mnn31/wirsing-83a@212ca18a](https://github.com/mnn31/wirsing-83a/tree/212ca18a95e4cf122687bfb8c2548a0ffe591c30)): narrower subsequent unrefereed starred candidate giving a 344-digit two-sided enclosure (width $81898 \times 10^{-349} < 10^{-344}$; no Lean proof or independent external replay recorded on `constants/83a.md`).

## Repository Layout

- [`enclosure-lean/`](enclosure-lean/) — Lean sources for the two stated bounds (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`, `Wirsing/*.lean`, `Wirsing/Cert/*.lean`, `formalization.yaml`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `SHA256SUMS.txt`). See [`enclosure-lean/README.md`](enclosure-lean/README.md) for architecture and verification details.
- `LICENSE` — Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International (`CC-BY-NC-SA-4.0`).

## Verification & Building

`enclosure-lean/Solution.lean` and its proof imports use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` or `native_decide` (`Challenge.lean` retains the intentional `sorry` placeholder for Comparator checking).

```bash
cd enclosure-lean
lake build
```

## Automation & AI Assistance

Offline high-precision numerical scripts generated the certificate data (the 260-pole approximate eigenfunction, Euler–Maclaurin tables, and 860-bit interval shards); those generation scripts are not bundled here, so the repository verifies the stored certificate rather than regenerating it. AI assistance helped write the Lean 4.36.0 proofs and metadata (see [`enclosure-lean/formalization.yaml`](enclosure-lean/formalization.yaml)).

---

## License

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
