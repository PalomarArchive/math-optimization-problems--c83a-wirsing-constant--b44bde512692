module

public import Wirsing.Assembly

@[expose] public section

namespace ErdosC83a


def runPiece2ASlice (sumAlphaInt : Int) : List (Nat × Nat) → List Iv × Int → List Iv × Int
  | [], st => st
  | (k, mCut) :: rest, (acc, remHi) =>
      let aVal := -(Int.ofNat (k - 1) * sumAlphaInt)
      runPiece2ASlice sumAlphaInt rest (addPole acc remHi (aVal, aVal) (2 * k + 1) 2 mCut)

lemma runPiece2ASlice_spec {sumAlphaInt : Int} {M : Nat}
    (slice : List (Nat × Nat))
    (hvalid : ∀ e ∈ slice, 1 ≤ e.1 ∧ 2 ≤ e.2 ∧ e.2 - 1 ≤ M - 1) :
    ∀ (acc : List Iv) (f : Nat → ℝ) (remHi : Int) (rrem : ℝ),
      acc.length = M - 1 →
      IvListMem acc f →
      rrem * scaleR ≤ (remHi : ℝ) →
      let res := runPiece2ASlice sumAlphaInt slice (acc, remHi)
      let sAlpha : ℝ := (sumAlphaInt : ℝ) / scaleR
      res.1.length = M - 1 ∧
      ∃ (G : Nat → ℝ) (remAdd : ℝ),
        IvListMem res.1 (fun i => f i + G i) ∧
        (rrem + remAdd) * scaleR ≤ (res.2 : ℝ) ∧
        ∀ u : ℝ, |u| ≤ 1 / 2 →
          |(slice.map fun e =>
              (((e.1 - 1 : Nat) : ℝ) * sAlpha) / ((1 / 2 + u) + (e.1 : ℝ)) ^ 2).sum -
            ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G (m - 1) * u ^ (m - 1)| ≤ remAdd := by
  induction slice with
  | nil =>
      intro acc f remHi rrem hlen hacc hrem
      exact ⟨hlen, fun _ => 0, 0, by simpa [runPiece2ASlice] using hacc, by simpa [runPiece2ASlice] using hrem, fun _ _ => by simp⟩
  | cons e rest ih =>
      intro acc f remHi rrem hlen hacc hrem
      rcases e with ⟨k, mCut⟩
      dsimp only [runPiece2ASlice]
      have he := hvalid (k, mCut) (by simp)
      dsimp only at he
      obtain ⟨hk1, hm2, hmlen⟩ := he
      have hrest_val : ∀ e' ∈ rest, 1 ≤ e'.1 ∧ 2 ≤ e'.2 ∧ e'.2 - 1 ≤ M - 1 :=
        fun e' he' => hvalid e' (by simp [he'])
      set sAlpha : ℝ := (sumAlphaInt : ℝ) / scaleR
      set A_k : ℝ := -(((k - 1 : Nat) : ℝ) * sAlpha)
      set C_k : ℝ := (k : ℝ) + 1 / 2
      have hA_mem : IvMem (-(Int.ofNat (k - 1) * sumAlphaInt), -(Int.ofNat (k - 1) * sumAlphaInt)) A_k := by
        have hval_eq : A_k * scaleR = ((-(Int.ofNat (k - 1) * sumAlphaInt) : Int) : ℝ) := by
          dsimp [A_k, sAlpha]
          simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast]
          field_simp [scaleR_pos.ne']
        exact ⟨le_of_eq hval_eq.symm, le_of_eq hval_eq⟩
      have hC_eq : ((2 * k + 1 : Nat) : ℝ) / (2 : ℝ) = C_k := by
        dsimp [C_k]; push_cast; ring
      have hadd := addPole_spec (by decide : 0 < 2) (by omega : 2 < 2 * (2 * k + 1)) hm2 (by omega) hacc hrem hA_mem
      have hrec := ih hrest_val _ _ _ _ (by rw [hadd.1, hlen]) hadd.2.1 hadd.2.2
      obtain ⟨hlen', G_rest, rem_rest, hmem_rest, hrem_rest, herr_rest⟩ := hrec
      set g0 : Nat → ℝ := fun i =>
        if i + 1 < mCut then A_k * ((-1 : ℝ) ^ (i + 1) / C_k ^ (i + 2)) else 0
      set rem0 : ℝ :=
        (|A_k| / C_k ^ mCut) * (C_k * (2 * (mCut : ℝ))) / ((2 : ℝ) ^ (mCut - 1) * (C_k - 1 / 2) ^ 2)
      refine ⟨hlen', fun i => g0 i + G_rest i, rem0 + rem_rest, ?_, ?_, ?_⟩
      · intro i hi
        have hm := hmem_rest i hi
        convert hm using 1; dsimp [g0]; rw [hC_eq]; ring
      · convert hrem_rest using 1; dsimp [rem0]; rw [hC_eq]; ring
      · intro u hu
        have hCk_gt : 1 / 2 < C_k := by
          dsimp [C_k]; have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        have hpole := pole_deriv_rem_bound A_k hCk_gt hu (by omega : 1 ≤ mCut)
        have hsum_cut :
            ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * g0 (m - 1) * u ^ (m - 1) =
            ∑ m ∈ Finset.Ico 1 mCut, (m : ℝ) * (A_k * ((-1 : ℝ) ^ m / C_k ^ (m + 1))) * u ^ (m - 1) := by
          have hsub : Finset.Ico 1 mCut ⊆ Finset.Ico 1 M := fun m hm => by
            simp only [Finset.mem_Ico] at hm ⊢; omega
          rw [← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl; intro m hm
            have hm1 : 1 ≤ m := (Finset.mem_Ico.1 hm).1
            have hmlt : m < mCut := (Finset.mem_Ico.1 hm).2
            dsimp [g0]; rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega]
            simp only [hmlt, ↓reduceIte]
          · intro m hm hnot
            simp only [Finset.mem_Ico] at hm hnot
            dsimp [g0]; rw [show m - 1 + 1 = m by omega]
            have hng : ¬ (m < mCut) := by omega
            simp only [hng, ↓reduceIte]; ring
        have hhead_eq : (((k - 1 : Nat) : ℝ) * sAlpha) / ((1 / 2 + u) + (k : ℝ)) ^ 2 = -A_k / (C_k + u) ^ 2 := by
          dsimp [A_k, C_k]; ring_nf
        have hsum_split :
            ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * (g0 (m - 1) + G_rest (m - 1)) * u ^ (m - 1) =
            (∑ m ∈ Finset.Ico 1 mCut, (m : ℝ) * (A_k * ((-1 : ℝ) ^ m / C_k ^ (m + 1))) * u ^ (m - 1)) +
              ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G_rest (m - 1) * u ^ (m - 1) := by
          rw [← hsum_cut, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro m _; ring
        simp only [List.map_cons, List.sum_cons, hhead_eq, hsum_split]
        have htri := abs_add_le
          (-A_k / (C_k + u) ^ 2 - ∑ m ∈ Finset.Ico 1 mCut, (m : ℝ) * (A_k * ((-1 : ℝ) ^ m / C_k ^ (m + 1))) * u ^ (m - 1))
          ((rest.map fun e => (((e.1 - 1 : Nat) : ℝ) * sAlpha) / ((1 / 2 + u) + (e.1 : ℝ)) ^ 2).sum -
            ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G_rest (m - 1) * u ^ (m - 1))
        have herr_r := herr_rest u hu
        have hrew : -A_k / (C_k + u) ^ 2 +
            (List.map (fun e => (((e.1 - 1 : Nat) : ℝ) * sAlpha) / (1 / 2 + u + (e.1 : ℝ)) ^ 2) rest).sum -
            ((∑ m ∈ Finset.Ico 1 mCut, (m : ℝ) * (A_k * ((-1 : ℝ) ^ m / C_k ^ (m + 1))) * u ^ (m - 1)) +
              ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G_rest (m - 1) * u ^ (m - 1)) =
            (-A_k / (C_k + u) ^ 2 -
              ∑ m ∈ Finset.Ico 1 mCut, (m : ℝ) * (A_k * ((-1 : ℝ) ^ m / C_k ^ (m + 1))) * u ^ (m - 1)) +
            ((List.map (fun e => (((e.1 - 1 : Nat) : ℝ) * sAlpha) / (1 / 2 + u + (e.1 : ℝ)) ^ 2) rest).sum -
              ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G_rest (m - 1) * u ^ (m - 1)) := by ring
        rw [hrew]
        linarith

theorem gkw_full_deriv_decomp {poles : List (Int × Nat × Nat)} (hval : polesValid poles)
    (P : ℕ) (hP : 1 ≤ P) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    let x : ℝ := 1 / 2 + u
    let sAlpha : ℝ := (poles.map poleAlpha).sum
    let dCoeff : ℕ → ℝ := fun p => (poles.map fun q => poleAlpha q * ((-1 : ℝ) ^ p / poleBeta q ^ (p + 1))).sum
    let sTail : ℝ := (poles.map fun q => |poleAlpha q| / poleBeta q ^ (P + 1)).sum
    ∃ D_mac : ℝ,
      |D_mac| ≤ 4 * ((P + 2 : ℕ) : ℝ) * sTail / (5 : ℝ) ^ (P + 1) ∧
      -wirsingOp (phiHat poles) x =
        (∑ k ∈ Finset.Icc 1 4, (((k - 1 : ℕ) : ℝ) * sAlpha) / (x + (k : ℝ)) ^ 2) +
        (∑ k ∈ Finset.Icc 1 4,
          (poles.map fun q => -(poleAlpha q * (((k - 1 : ℕ) : ℝ) + 1 / poleBeta q)) /
            (x + (k : ℝ) + 1 / poleBeta q) ^ 2).sum) +
        (∑ p ∈ Finset.range P, dCoeff p *
          (hurwitzZeta (p + 2) (11 / 2 + u) + (3 / 2 + u) * (-((p + 2 : ℕ) : ℝ) * hurwitzZeta (p + 3) (11 / 2 + u)))) +
        D_mac := by
  intro x sAlpha dCoeff sTail
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [x]; linarith [(abs_le.1 hu).1], by dsimp [x]; linarith [(abs_le.1 hu).2]⟩
  have hFd : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t => (1 + t) * Fhat poles t) (phiHat poles y) y :=
    fun y hy => hasDerivAt_one_add_Fhat hval hy.1
  have hLHS : HasDerivAt (fun t => (1 + t) * gkwOp (Fhat poles) t) (-wirsingOp (phiHat poles) x) x :=
    hasDerivAt_one_add_mul_gkwOp (continuousOn_phiHat hval) hFd hx
  obtain ⟨D_mac, hDmac_deriv, hDmac_abs⟩ := hasDerivAt_maclaurin_gkw_tail hval P hP hx
  refine ⟨D_mac, hDmac_abs, ?_⟩
  set remF : ℝ → ℝ := fun t => Fhat poles t - ∑ p ∈ Finset.range P, dCoeff p * t ^ p
  set fn2A : ℝ → ℝ := fun y => ∑ k ∈ Finset.Icc 1 4, (-(((k - 1 : ℕ) : ℝ) * sAlpha)) / (y + (k : ℝ))
  set fn2B : ℝ → ℝ := fun y => ∑ k ∈ Finset.Icc 1 4,
    (poles.map fun q => poleAlpha q * (((k - 1 : ℕ) : ℝ) + 1 / poleBeta q) / (y + (k : ℝ) + 1 / poleBeta q)).sum
  set fn3A : ℝ → ℝ := fun y => (1 + y) * ∑ p ∈ Finset.range P, dCoeff p * hurwitzZeta (p + 2) (y + 5)
  set fn3B : ℝ → ℝ := fun y => (1 + y) * ∑' k : ℕ, (1 / (y + ((k + 5 : ℕ) : ℝ)) ^ 2) * remF (1 / (y + ((k + 5 : ℕ) : ℝ)))
  have heq_nhds : (fun y => (1 + y) * gkwOp (Fhat poles) y) =ᶠ[nhds x] (fun y => fn2A y + fn2B y + fn3A y + fn3B y) := by
    have hx_oo : x ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    filter_upwards [isOpen_Ioo.mem_nhds hx_oo] with y hy
    have hF_bdd : ∃ MF : ℝ, 0 ≤ MF ∧ ∀ t : ℝ, 0 ≤ t → |Fhat poles t| ≤ MF := by
      refine ⟨(poles.map fun q => |poleAlpha q| / poleBeta q).sum, ?_, fun t ht => ?_⟩
      · clear fn2A fn2B fn3A fn3B dCoeff remF sAlpha sTail hLHS hDmac_deriv hDmac_abs hFd
        induction poles with
        | nil => simp
        | cons q rest ih =>
            have hq := hval q (by simp)
            have hβ : 0 < poleBeta q := lt_trans zero_lt_one (poleBeta_gt_one hq)
            simp only [List.map_cons, List.sum_cons]
            have : 0 ≤ |poleAlpha q| / poleBeta q := by positivity
            linarith [ih fun r hr => hval r (by simp [hr])]
      · clear fn2A fn2B fn3A fn3B dCoeff remF sAlpha sTail hLHS hDmac_deriv hDmac_abs hFd
        induction poles with
        | nil => simp [Fhat]
        | cons q rest ih =>
            have hq := hval q (by simp)
            have hβ : 0 < poleBeta q := lt_trans zero_lt_one (poleBeta_gt_one hq)
            unfold Fhat; simp only [List.map_cons, List.sum_cons]
            have h1 : |poleAlpha q / (t + poleBeta q)| ≤ |poleAlpha q| / poleBeta q := by
              rw [abs_div, abs_of_pos (show 0 < t + poleBeta q by linarith)]
              exact div_le_div_of_nonneg_left (abs_nonneg _) hβ (by linarith)
            have htri := abs_add_le (poleAlpha q / (t + poleBeta q)) ((rest.map fun p => poleAlpha p / (t + poleBeta p)).sum)
            have hih := ih fun r hr => hval r (by simp [hr])
            unfold Fhat at hih
            linarith
    obtain ⟨MF, hMF0, hMF⟩ := hF_bdd
    have hsum_gkw : Summable (fun k : ℕ => (1 / (y + (k : ℝ) + 1) ^ 2) * Fhat poles (1 / (y + (k : ℝ) + 1))) := by
      refine Summable.of_norm_bounded (g := fun k => (4 * MF) * (1 / ((k : ℝ) + 1) ^ 2))
        (summable_inv_succ_sq.mul_left (4 * MF)) fun k => ?_
      have hpos : 0 < y + (k : ℝ) + 1 := by linarith [hy.1, Nat.cast_nonneg (α := ℝ) k]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have hden : ((k : ℝ) + 1) / 2 ≤ y + (k : ℝ) + 1 := by linarith [hy.1, Nat.cast_nonneg (α := ℝ) k]
      have hfrac : 1 / (y + (k : ℝ) + 1) ^ 2 ≤ 4 / ((k : ℝ) + 1) ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hpos) (by positivity)]
        nlinarith [show (0 : ℝ) < (k : ℝ) + 1 by positivity]
      have hmul := mul_le_mul hfrac (hMF _ (div_nonneg zero_le_one hpos.le)) (abs_nonneg _) (by positivity)
      linarith [show 4 / ((k : ℝ) + 1) ^ 2 * MF = (4 * MF) * (1 / ((k : ℝ) + 1) ^ 2) by ring]
    unfold gkwOp
    rw [← hsum_gkw.sum_add_tsum_nat_add 4, mul_add]
    have hpart2 : (1 + y) * ∑ k ∈ Finset.range 4, (1 / (y + (k : ℝ) + 1) ^ 2) * Fhat poles (1 / (y + (k : ℝ) + 1)) =
        fn2A y + fn2B y := by
      rw [Finset.mul_sum]
      dsimp [fn2A, fn2B]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro k1 _ k2 _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.2 (by omega), by omega⟩
      · intro k hk
        simp only [Finset.mem_range] at hk
        have hrew : y + (k : ℝ) + 1 = y + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hrew, Nat.add_sub_cancel]
        have hyk : 0 < y + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [hy.1, Nat.cast_nonneg (α := ℝ) k]
        clear fn2A fn2B fn3A fn3B dCoeff remF sTail hLHS hDmac_deriv hDmac_abs hFd hsum_gkw MF hMF0 hMF
        dsimp [Fhat, sAlpha]
        induction poles with
        | nil => simp
        | cons q rest ih =>
            have hq := hval q (by simp)
            have hβ : 0 < poleBeta q := lt_trans zero_lt_one (poleBeta_gt_one hq)
            have hden : 0 < y + ((k + 1 : ℕ) : ℝ) + 1 / poleBeta q := by positivity
            have hpf := gkw_pole_partial_fraction hyk.ne' hβ hden.ne'
            have hmul := mul_one_add_pole_diff hyk.ne' hden.ne'
            have h1 : (1 + y) * ((1 / (y + ((k + 1 : ℕ) : ℝ)) ^ 2) * (poleAlpha q / (1 / (y + ((k + 1 : ℕ) : ℝ)) + poleBeta q))) =
                -(k : ℝ) * poleAlpha q / (y + ((k + 1 : ℕ) : ℝ)) +
                  poleAlpha q * ((k : ℝ) + 1 / poleBeta q) / (y + ((k + 1 : ℕ) : ℝ) + 1 / poleBeta q) := by
              have hstep1 : (1 / (y + ((k + 1 : ℕ) : ℝ)) ^ 2) * (poleAlpha q / (1 / (y + ((k + 1 : ℕ) : ℝ)) + poleBeta q)) =
                  poleAlpha q * ((1 / (y + ((k + 1 : ℕ) : ℝ)) ^ 2) * (1 / (1 / (y + ((k + 1 : ℕ) : ℝ)) + poleBeta q))) := by ring
              rw [hstep1, hpf]
              have hstep2 : (1 + y) * (poleAlpha q * (1 / (y + ((k + 1 : ℕ) : ℝ)) - 1 / (y + ((k + 1 : ℕ) : ℝ) + 1 / poleBeta q))) =
                  poleAlpha q * ((1 + y) * (1 / (y + ((k + 1 : ℕ) : ℝ)) - 1 / (y + ((k + 1 : ℕ) : ℝ) + 1 / poleBeta q))) := by ring
              rw [hstep2, hmul]
              push_cast; ring
            simp only [List.map_cons, List.sum_cons]
            rw [mul_add, mul_add, h1, ih (fun r hr => hval r (by simp [hr]))]
            ring
    have hpart3 : (1 + y) * ∑' k : ℕ, (1 / (y + ((k + 4 : ℕ) : ℝ) + 1) ^ 2) * Fhat poles (1 / (y + ((k + 4 : ℕ) : ℝ) + 1)) =
        fn3A y + fn3B y := by
      have hy5 : 0 < y + 5 := by linarith [hy.1]
      have hsum_p (p : ℕ) : Summable (fun k : ℕ => dCoeff p * ((1 : ℝ) / (y + 5 + (k : ℝ)) ^ (p + 2))) :=
        (hurwitzZeta_summable (by omega) hy5).mul_left (dCoeff p)
      have hsum_poly : Summable (fun k : ℕ => ∑ p ∈ Finset.range P, dCoeff p * ((1 : ℝ) / (y + 5 + (k : ℝ)) ^ (p + 2))) :=
        summable_sum fun p _ => hsum_p p
      have hsum_tail_gkw : Summable (fun k : ℕ =>
          (1 / (y + ((k + 5 : ℕ) : ℝ)) ^ 2) * Fhat poles (1 / (y + ((k + 5 : ℕ) : ℝ)))) := by
        have h1 := (summable_nat_add_iff 4).2 hsum_gkw
        exact h1.congr fun k => by push_cast; ring_nf
      have hsum_rem : Summable (fun k : ℕ =>
          (1 / (y + ((k + 5 : ℕ) : ℝ)) ^ 2) * remF (1 / (y + ((k + 5 : ℕ) : ℝ)))) := by
        have hsub := hsum_tail_gkw.sub hsum_poly
        refine hsub.congr fun k => ?_
        dsimp [remF]
        rw [mul_sub, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro p _
        have hrew : y + ((k + 5 : ℕ) : ℝ) = y + 5 + (k : ℝ) := by push_cast; ring
        rw [hrew, one_div_pow, show p + 2 = 2 + p by omega, pow_add]
        field_simp [(by linarith [hy5, Nat.cast_nonneg (α := ℝ) k] : y + 5 + (k : ℝ) ≠ 0)]
      have hswap : ∑ p ∈ Finset.range P, dCoeff p * hurwitzZeta (p + 2) (y + 5) =
          ∑' k : ℕ, ∑ p ∈ Finset.range P, dCoeff p * ((1 : ℝ) / (y + 5 + (k : ℝ)) ^ (p + 2)) := by
        rw [Summable.tsum_finsetSum (fun p _ => hsum_p p)]
        apply Finset.sum_congr rfl; intro p _; unfold hurwitzZeta; rw [tsum_mul_left]
      dsimp [fn3A, fn3B]
      rw [← mul_add, hswap, ← hsum_poly.tsum_add hsum_rem]
      congr 1; apply tsum_congr; intro k
      dsimp [remF]
      rw [mul_sub, Finset.mul_sum]
      have hrew1 : y + ((k + 4 : ℕ) : ℝ) + 1 = y + ((k + 5 : ℕ) : ℝ) := by push_cast; ring
      have hrew2 : y + ((k + 5 : ℕ) : ℝ) = y + 5 + (k : ℝ) := by push_cast; ring
      have hsum_eq : ∑ p ∈ Finset.range P, dCoeff p * (1 / (y + 5 + (k : ℝ)) ^ (p + 2)) =
          ∑ p ∈ Finset.range P, 1 / (y + ((k + 5 : ℕ) : ℝ)) ^ 2 * (dCoeff p * (1 / (y + ((k + 5 : ℕ) : ℝ))) ^ p) := by
        apply Finset.sum_congr rfl; intro p _
        rw [hrew2, one_div_pow, show p + 2 = 2 + p by omega, pow_add]
        field_simp [(by linarith [hy5, Nat.cast_nonneg (α := ℝ) k] : y + 5 + (k : ℝ) ≠ 0)]
      rw [hrew1, hsum_eq]; ring
    rw [hpart2, hpart3]; ring
  have hd2A : HasDerivAt fn2A (∑ k ∈ Finset.Icc 1 4, (((k - 1 : ℕ) : ℝ) * sAlpha) / (x + (k : ℝ)) ^ 2) x := by
    apply HasDerivAt.fun_sum
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hk).1
    have hpos : 0 < x + (k : ℝ) := by linarith [hx.1]
    have h1 := ((hasDerivAt_id x).add_const (k : ℝ)).inv hpos.ne' |>.const_mul (-(((k - 1 : ℕ) : ℝ) * sAlpha))
    convert h1 using 1
    · ext y; simp [div_eq_mul_inv]
    · simp only [id_eq]; ring
  have hd2B : HasDerivAt fn2B
      (∑ k ∈ Finset.Icc 1 4,
        (poles.map fun q => -(poleAlpha q * (((k - 1 : ℕ) : ℝ) + 1 / poleBeta q)) /
          (x + (k : ℝ) + 1 / poleBeta q) ^ 2).sum) x := by
    apply HasDerivAt.fun_sum
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hk).1
    clear fn2A fn2B fn3A fn3B dCoeff remF sAlpha sTail hLHS hDmac_deriv hDmac_abs hFd heq_nhds hd2A
    induction poles with
    | nil => simp; exact hasDerivAt_const x 0
    | cons q rest ih =>
        have hq := hval q (by simp)
        have hβ : 0 < poleBeta q := lt_trans zero_lt_one (poleBeta_gt_one hq)
        have hpos : 0 < x + (k : ℝ) + 1 / poleBeta q := by linarith [hx.1, one_div_pos.2 hβ]
        have hd_q : HasDerivAt
            (fun y => poleAlpha q * (((k - 1 : ℕ) : ℝ) + 1 / poleBeta q) / (y + (k : ℝ) + 1 / poleBeta q))
            (-(poleAlpha q * (((k - 1 : ℕ) : ℝ) + 1 / poleBeta q)) / (x + (k : ℝ) + 1 / poleBeta q) ^ 2) x := by
          have h1 := (((hasDerivAt_id x).add_const (k : ℝ)).add_const (1 / poleBeta q)).inv hpos.ne'
            |>.const_mul (poleAlpha q * (((k - 1 : ℕ) : ℝ) + 1 / poleBeta q))
          convert h1 using 1
          · ext y; simp [div_eq_mul_inv]
          · simp only [id_eq]; ring
        have hsum := hd_q.add (ih fun r hr => hval r (by simp [hr]))
        convert hsum using 1 <;> (try ext y) <;> simp
  have hd3A : HasDerivAt fn3A
      (∑ p ∈ Finset.range P, dCoeff p *
        (hurwitzZeta (p + 2) (11 / 2 + u) + (3 / 2 + u) * (-((p + 2 : ℕ) : ℝ) * hurwitzZeta (p + 3) (11 / 2 + u)))) x := by
    have hsum_d : HasDerivAt (fun y => ∑ p ∈ Finset.range P, dCoeff p * hurwitzZeta (p + 2) (y + 5))
        (∑ p ∈ Finset.range P, dCoeff p * (-((p + 2 : ℕ) : ℝ) * hurwitzZeta (p + 3) (11 / 2 + u))) x := by
      apply HasDerivAt.fun_sum
      intro p _
      have hz := hasDerivAt_hurwitzZeta_shift (by omega : 2 ≤ p + 2) hu
      have hshift : HasDerivAt (fun y : ℝ => y - 1 / 2) 1 x := by simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
      have hxu : x - 1 / 2 = u := by dsimp [x]; ring
      have hz' : HasDerivAt (fun t : ℝ => hurwitzZeta (p + 2) (11 / 2 + t))
          (-((p + 2 : ℕ) : ℝ) * hurwitzZeta (p + 2 + 1) (11 / 2 + (x - 1 / 2))) (x - 1 / 2) := by
        rw [hxu]; exact hz
      have hcomp := HasDerivAt.comp x hz' hshift
      have hmul := hcomp.const_mul (dCoeff p)
      convert hmul using 1
      · ext y; dsimp only [Function.comp_apply]; congr 2; ring
      · rw [hxu, show p + 2 + 1 = p + 3 by omega]; ring
    have h1x : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    have hprod := h1x.mul hsum_d
    convert hprod using 1
    rw [one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _
    have hx5 : x + 5 = 11 / 2 + u := by dsimp [x]; ring
    have h1x_eq : 1 + x = 3 / 2 + u := by dsimp [x]; ring
    rw [hx5, h1x_eq]; ring
  have hRHS := ((hd2A.add hd2B).add hd3A).add hDmac_deriv
  exact hLHS.unique (hRHS.congr_of_eventuallyEq heq_nhds)

end ErdosC83a
