module

public import Wirsing.Cert.Final

@[expose] public section

namespace ErdosC83a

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
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |gaussKuzminErr n x| ≤ K₂ * wirsingHi ^ n)) :=
  Cert.wirsing_enclosure_proved

end ErdosC83a
