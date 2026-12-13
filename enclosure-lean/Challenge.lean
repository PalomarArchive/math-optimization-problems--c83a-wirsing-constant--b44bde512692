module

public import Mathlib

@[expose] public section

/-!
# Wirsing Constant Spectral and Gauss–Kuzmin Rate Enclosure (`C_83a`)

States two 221-digit rational bounds (`wirsingHi - wirsingLo = 10⁻²²¹`) related to the
Wirsing constant `C_83a` (`teorth/optimizationproblems` constant `83a`):
1. Conditional spectral enclosure: every already-given `C¹([0, 1])` eigenpair `(f, -λ)` of the
   Gauss–Kuzmin–Wirsing transfer operator `(L f)(x) = ∑'_{k : ℕ} (x + k + 1)⁻² f((x + k + 1)⁻¹)`
   with continuous, nonnegative, not identically zero Wirsing derivative `((1 + x) f(x))'`
   satisfies `wirsingLo < λ < wirsingHi`;
2. Unconditional two-sided finite-iterate bounds for the Gauss–Kuzmin distribution error
   `r_n(x) = m_n(x) - log(1 + x) / log 2` on `[0, 1]` (where `m_0(x) = x` and
   `m_{n+1}(x) = ∑'_{k : ℕ} (m_n(1 / (k + 1)) - m_n(1 / (k + 1 + x)))`): there exist positive
   constants `0 < K₁ ≤ K₂` sandwiching `sup_{x ∈ [0, 1]} |r_n(x)|` between `K₁ * wirsingLo ^ n`
   and `K₂ * wirsingHi ^ n` for every `n : ℕ`.
(Eigenpair existence, uniqueness, and identification with the classical Wirsing constant rely
externally on Wirsing 1974.)
-/

namespace ErdosC83a

/-- Exact 221-digit rational lower bound for the Wirsing constant `C_83a`. -/
noncomputable def wirsingLo : ℝ :=
  (30366300289873265859744812190155623311087735225365789518824548146722699529424691098434081193436363681109827226371061693847461485974580131606526538181823787913244613989647642974095044629375949048702977287725110583351759220 : ℝ) /
    (10 : ℝ) ^ 221

/-- Exact 221-digit rational upper bound for the Wirsing constant `C_83a`. -/
noncomputable def wirsingHi : ℝ :=
  (30366300289873265859744812190155623311087735225365789518824548146722699529424691098434081193436363681109827226371061693847461485974580131606526538181823787913244613989647642974095044629375949048702977287725110583351759221 : ℝ) /
    (10 : ℝ) ^ 221

/-- The Gauss–Kuzmin–Wirsing (GKW) transfer operator on `[0, 1]`. -/
noncomputable def gkwOp (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (1 / (x + (k : ℝ) + 1) ^ 2) * f (1 / (x + (k : ℝ) + 1))

/-- The Gauss–Kuzmin distribution sequence `m_n` on `[0, 1]`, starting from Lebesgue measure `m_0(x) = x`. -/
noncomputable def gaussKuzminDist : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x =>
      ∑' k : ℕ, (gaussKuzminDist n (1 / ((k : ℝ) + 1)) - gaussKuzminDist n (1 / ((k : ℝ) + 1 + x)))

/-- The `n`-th Gauss–Kuzmin error function `r_n(x) = m_n(x) - log(1 + x) / log 2`. -/
noncomputable def gaussKuzminErr (n : ℕ) (x : ℝ) : ℝ :=
  gaussKuzminDist n x - Real.log (1 + x) / Real.log 2

/-- 221-digit two-sided spectral (conditional on a given eigenpair) and Gauss–Kuzmin finite-iterate error (unconditional for all `n`) enclosure for `C_83a`:
1. Every `C¹([0, 1])` eigenpair `(f, -λ)` of the GKW transfer operator `gkwOp` whose
   Wirsing derivative `h(x) = ((1 + x) f(x))'` is continuous, nonnegative on `[0, 1]`,
   and positive at some point of `[0, 1]` satisfies `wirsingLo < λ ∧ λ < wirsingHi`.
2. There exist positive constants `0 < K₁ ≤ K₂` such that for every `n : ℕ`,
   `sup_{x ∈ [0, 1]} |gaussKuzminErr n x|` is sandwiched between `K₁ * wirsingLo ^ n`
   and `K₂ * wirsingHi ^ n`. -/
theorem wirsing_constant_enclosure :
    (∀ (f h : ℝ → ℝ) (lam : ℝ),
      ContinuousOn h (Set.Icc 0 1) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t => (1 + t) * f t) (h x) x) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, gkwOp f x = -lam * f x) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x) →
      (∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < h x) →
      wirsingLo < lam ∧ lam < wirsingHi) ∧
    (∃ K₁ K₂ : ℝ, 0 < K₁ ∧ K₁ ≤ K₂ ∧
      ∀ n : ℕ,
        (∃ x ∈ Set.Icc (0 : ℝ) 1, K₁ * wirsingLo ^ n ≤ |gaussKuzminErr n x|) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |gaussKuzminErr n x| ≤ K₂ * wirsingHi ^ n)) := by
  sorry

end ErdosC83a
