module

public import Wirsing.OperatorIdentity
import Wirsing.EulerMaclaurin

@[expose] public section

namespace ErdosC83a


theorem hasDerivAt_one_add_mul_gkwOp {f h : ℝ → ℝ}
    (hhc : ContinuousOn h (Set.Icc 0 1))
    (hFd : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t => (1 + t) * f t) (h x) x)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => (1 + t) * gkwOp f t) (-wirsingOp h x) x := by
  set F : ℝ → ℝ := fun t => (1 + t) * f t
  have hFc : ContinuousOn F (Set.Icc 0 1) :=
    fun t ht => (hFd t ht).continuousAt.continuousWithinAt
  obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hhc
  have hMF0 : 0 ≤ MF := le_trans (norm_nonneg _) (hMF 0 ⟨le_rfl, zero_le_one⟩)
  have hMh0 : 0 ≤ Mh := le_trans (norm_nonneg _) (hMh 0 ⟨le_rfl, zero_le_one⟩)
  set u : ℕ → ℝ → ℝ := fun k t =>
    ((t + 1) / ((t + (k : ℝ) + 1) * (t + (k : ℝ) + 2))) * F (1 / (t + (k : ℝ) + 1))
  set u' : ℕ → ℝ → ℝ := fun k t =>
    (((k : ℝ) / (t + (k : ℝ) + 1) ^ 2 - ((k : ℝ) + 1) / (t + (k : ℝ) + 2) ^ 2) * F (1 / (t + (k : ℝ) + 1)) -
      (t + 1) / ((t + (k : ℝ) + 1) ^ 3 * (t + (k : ℝ) + 2)) * h (1 / (t + (k : ℝ) + 1)))
  have hu_eq : ∀ t ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2),
      (1 + t) * gkwOp f t = u 0 t + ∑' k : ℕ, u (k + 1) t := by
    intro t ht
    have hterm_eq (k : ℕ) :
        (1 + t) * ((1 / (t + (k : ℝ) + 1) ^ 2) * f (1 / (t + (k : ℝ) + 1))) = u k t := by
      dsimp [u, F]
      have h1 : t + (k : ℝ) + 1 ≠ 0 := by linarith [ht.1]
      have h2 : t + (k : ℝ) + 2 ≠ 0 := by linarith [ht.1]
      have h3 : 1 + 1 / (t + (k : ℝ) + 1) = (t + (k : ℝ) + 2) / (t + (k : ℝ) + 1) := by
        field_simp [h1]; ring
      rw [h3]; field_simp [h1, h2]; ring
    have hsum_u : Summable (fun k : ℕ => u (k + 1) t) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => (3 * MF) * (1 / ((k : ℝ) + 1) ^ 2))
        (summable_inv_succ_sq.mul_left (3 * MF)) fun k => ?_
      have htk1 : (k : ℝ) + 1 < t + ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [ht.1]
      have htk1_pos : 0 < t + ((k + 1 : ℕ) : ℝ) + 1 := lt_trans (by positivity) htk1
      have htk2_pos : 0 < t + ((k + 1 : ℕ) : ℝ) + 2 := by linarith
      have ht1_pos : 0 < t + 1 := by linarith [ht.1]
      have hpt : 1 / (t + ((k + 1 : ℕ) : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one htk1_pos).2 (by linarith [show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) k]])⟩
      rw [Real.norm_eq_abs]
      dsimp [u]
      rw [abs_mul, abs_div, abs_of_pos ht1_pos, abs_of_pos (mul_pos htk1_pos htk2_pos)]
      have hnum : t + 1 ≤ 3 := by linarith [ht.2]
      have hden : ((k : ℝ) + 1) ^ 2 ≤ (t + ((k + 1 : ℕ) : ℝ) + 1) * (t + ((k + 1 : ℕ) : ℝ) + 2) := by
        have h1 : (k : ℝ) + 1 ≤ t + ((k + 1 : ℕ) : ℝ) + 1 := htk1.le
        have h2 : (k : ℝ) + 1 ≤ t + ((k + 1 : ℕ) : ℝ) + 2 := by linarith
        nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity]
      have hfrac : (t + 1) / ((t + ((k + 1 : ℕ) : ℝ) + 1) * (t + ((k + 1 : ℕ) : ℝ) + 2)) ≤
          3 / ((k : ℝ) + 1) ^ 2 := div_le_div₀ (by positivity) hnum (by positivity) hden
      have hF : |F (1 / (t + ((k + 1 : ℕ) : ℝ) + 1))| ≤ MF := by simpa [Real.norm_eq_abs] using hMF _ hpt
      have hres := mul_le_mul hfrac hF (abs_nonneg _) (by positivity)
      linarith [show 3 / ((k : ℝ) + 1) ^ 2 * MF = 3 * MF * (1 / ((k : ℝ) + 1) ^ 2) by ring]
    have hsum_all : Summable (fun k : ℕ => u k t) := (summable_nat_add_iff 1).1 hsum_u
    unfold gkwOp
    rw [← tsum_mul_left]
    have hrew : (∑' k : ℕ, (1 + t) * ((1 / (t + (k : ℝ) + 1) ^ 2) * f (1 / (t + (k : ℝ) + 1)))) =
        ∑' k : ℕ, u k t := tsum_congr hterm_eq
    rw [hrew, hsum_all.tsum_eq_zero_add]
  have hu_deriv (k : ℕ) (t : ℝ) (ht1 : 0 < t + (k : ℝ) + 1)
      (hpt : 1 / (t + (k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (u k) (u' k t) t := by
    have ht2 : 0 < t + (k : ℝ) + 2 := by linarith
    have hinv : HasDerivAt (fun y : ℝ => 1 / (y + (k : ℝ) + 1)) (-1 / (t + (k : ℝ) + 1) ^ 2) t := by
      have h1 : HasDerivAt (fun y : ℝ => y + (k : ℝ) + 1) 1 t := by
        simpa using ((hasDerivAt_id t).add_const (k : ℝ)).add_const 1
      convert h1.inv ht1.ne' using 1
      ext y; simp [one_div]
    have hcomp : HasDerivAt (fun y : ℝ => F (1 / (y + (k : ℝ) + 1)))
        (h (1 / (t + (k : ℝ) + 1)) * (-1 / (t + (k : ℝ) + 1) ^ 2)) t :=
      HasDerivAt.comp t (hFd _ hpt) hinv
    have hrat : HasDerivAt (fun y : ℝ => (y + 1) / ((y + (k : ℝ) + 1) * (y + (k : ℝ) + 2)))
        ((k : ℝ) / (t + (k : ℝ) + 1) ^ 2 - ((k : ℝ) + 1) / (t + (k : ℝ) + 2) ^ 2) t := by
      have h1 : HasDerivAt (fun y : ℝ => y + 1) 1 t := by simpa using (hasDerivAt_id t).add_const 1
      have h2 : HasDerivAt (fun y : ℝ => y + (k : ℝ) + 1) 1 t := by
        simpa using ((hasDerivAt_id t).add_const (k : ℝ)).add_const 1
      have h3 : HasDerivAt (fun y : ℝ => y + (k : ℝ) + 2) 1 t := by
        simpa using ((hasDerivAt_id t).add_const (k : ℝ)).add_const 2
      have hdiv := h1.div (h2.mul h3) (mul_ne_zero ht1.ne' ht2.ne')
      convert hdiv using 1
      simp only [Pi.mul_apply]
      have h12 : (t + (k : ℝ) + 1) * (t + (k : ℝ) + 2) ≠ 0 := mul_ne_zero ht1.ne' ht2.ne'
      rw [div_sub_div _ _ (pow_ne_zero 2 ht1.ne') (pow_ne_zero 2 ht2.ne'),
        div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 ht1.ne') (pow_ne_zero 2 ht2.ne')) (pow_ne_zero 2 h12)]
      ring
    have hprod := hrat.mul hcomp
    convert hprod using 1
    dsimp [u']; field_simp [ht1.ne', ht2.ne']; ring
  have hu'_bound : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) →
      ‖u' (k + 1) t‖ ≤ (8 * MF + 3 * Mh) * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k t ht
    have htk1 : (k : ℝ) + 1 < t + ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [ht.1]
    have htk1_pos : 0 < t + ((k + 1 : ℕ) : ℝ) + 1 := lt_trans (by positivity) htk1
    have hpt : 1 / (t + ((k + 1 : ℕ) : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one htk1_pos).2 (by linarith [show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) k]])⟩
    rw [Real.norm_eq_abs]
    dsimp [u']
    set A : ℝ := t + ((k + 1 : ℕ) : ℝ) + 1
    have hA_gt : (k : ℝ) + 1 < A := htk1
    have hA_pos : 0 < A := htk1_pos
    have hA1_pos : 0 < A + 1 := by linarith
    have hfrac_eq : ((k + 1 : ℕ) : ℝ) / A ^ 2 - (((k + 1 : ℕ) : ℝ) + 1) / (A + 1) ^ 2 =
        (((k + 1 : ℕ) : ℝ) * (2 * A + 1) - A ^ 2) / (A ^ 2 * (A + 1) ^ 2) := by
      field_simp [hA_pos.ne', hA1_pos.ne']; ring
    have hfrac_abs : |((k + 1 : ℕ) : ℝ) / A ^ 2 - (((k + 1 : ℕ) : ℝ) + 1) / (A + 1) ^ 2| ≤
        4 / ((k : ℝ) + 1) ^ 2 := by
      rw [hfrac_eq, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hA_pos) (sq_pos_of_pos hA1_pos))]
      have hnum : |((k + 1 : ℕ) : ℝ) * (2 * A + 1) - A ^ 2| ≤ 4 * A ^ 2 := by
        have hkA : ((k + 1 : ℕ) : ℝ) ≤ A := by push_cast; linarith
        have h1 : 1 ≤ A := by
          have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          linarith
        rw [abs_le]
        constructor <;> nlinarith
      have h1 : |((k + 1 : ℕ) : ℝ) * (2 * A + 1) - A ^ 2| / (A ^ 2 * (A + 1) ^ 2) ≤
          (4 * A ^ 2) / (A ^ 2 * (A + 1) ^ 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      have h2 : (4 * A ^ 2) / (A ^ 2 * (A + 1) ^ 2) = 4 / (A + 1) ^ 2 := by
        field_simp [hA_pos.ne', hA1_pos.ne']
      have h3 : 4 / (A + 1) ^ 2 ≤ 4 / ((k : ℝ) + 1) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      linarith
    have hterm1 : |(((k + 1 : ℕ) : ℝ) / A ^ 2 - (((k + 1 : ℕ) : ℝ) + 1) / (A + 1) ^ 2) * F (1 / A)| ≤
        (8 * MF) * (1 / ((k : ℝ) + 1) ^ 2) := by
      rw [abs_mul]
      have hF : |F (1 / A)| ≤ MF := by simpa [Real.norm_eq_abs] using hMF _ hpt
      have h1 := mul_le_mul hfrac_abs hF (abs_nonneg _) (by positivity)
      have hrew : 4 / ((k : ℝ) + 1) ^ 2 * MF = (4 * MF) * (1 / ((k : ℝ) + 1) ^ 2) := by ring
      linarith [mul_nonneg (show (0 : ℝ) ≤ 4 * MF by positivity) (show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) ^ 2 by positivity)]
    have hterm2 : |(t + 1) / (A ^ 3 * (A + 1)) * h (1 / A)| ≤ (3 * Mh) * (1 / ((k : ℝ) + 1) ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos (by linarith [ht.1]),
        abs_of_pos (mul_pos (pow_pos hA_pos 3) hA1_pos)]
      have hnum : t + 1 ≤ 3 := by linarith [ht.2]
      have hden : ((k : ℝ) + 1) ^ 2 ≤ A ^ 3 * (A + 1) := by
        have h1 : (1 : ℝ) ≤ A := by
          have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          linarith
        have h2 : ((k : ℝ) + 1) ^ 2 ≤ A ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos hA_pos]
      have hfrac : (t + 1) / (A ^ 3 * (A + 1)) ≤ 3 / ((k : ℝ) + 1) ^ 2 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      have hh : |h (1 / A)| ≤ Mh := by simpa [Real.norm_eq_abs] using hMh _ hpt
      have h1 := mul_le_mul hfrac hh (abs_nonneg _) (by positivity)
      linarith [show 3 / ((k : ℝ) + 1) ^ 2 * Mh = (3 * Mh) * (1 / ((k : ℝ) + 1) ^ 2) by ring]
    have hA_rew : t + ((k + 1 : ℕ) : ℝ) + 2 = A + 1 := by dsimp [A]; ring
    rw [hA_rew]
    exact le_trans (abs_sub _ _) (by linarith)
  have hx0 : 0 ≤ x := hx.1
  have hx_mem : x ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsum_u0 : Summable (fun k : ℕ => u (k + 1) x) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => (3 * MF) * (1 / ((k : ℝ) + 1) ^ 2))
      (summable_inv_succ_sq.mul_left (3 * MF)) fun k => ?_
    have hxk1 : (k : ℝ) + 1 < x + ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [hx.1]
    have hxk1_pos : 0 < x + ((k + 1 : ℕ) : ℝ) + 1 := lt_trans (by positivity) hxk1
    have hpt : 1 / (x + ((k + 1 : ℕ) : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hxk1_pos).2 (by linarith [show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) k]])⟩
    rw [Real.norm_eq_abs]
    dsimp [u]
    rw [abs_mul, abs_div, abs_of_pos (by linarith [hx.1]), abs_of_pos (mul_pos hxk1_pos (by linarith))]
    have hfrac : (x + 1) / ((x + ((k + 1 : ℕ) : ℝ) + 1) * (x + ((k + 1 : ℕ) : ℝ) + 2)) ≤
        3 / ((k : ℝ) + 1) ^ 2 :=
      div_le_div₀ (by positivity) (by linarith [hx.2]) (by positivity) (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity])
    have hF : |F (1 / (x + ((k + 1 : ℕ) : ℝ) + 1))| ≤ MF := by simpa [Real.norm_eq_abs] using hMF _ hpt
    have h1 := mul_le_mul hfrac hF (abs_nonneg _) (by positivity)
    linarith [show 3 / ((k : ℝ) + 1) ^ 2 * MF = (3 * MF) * (1 / ((k : ℝ) + 1) ^ 2) by ring]
  have hd_tail : HasDerivAt (fun t => ∑' k : ℕ, u (k + 1) t) (∑' k : ℕ, u' (k + 1) x) x :=
    hasDerivAt_tsum_of_isPreconnected
      (summable_inv_succ_sq.mul_left (8 * MF + 3 * Mh))
      isOpen_Ioo isPreconnected_Ioo
      (fun k t ht =>
        have ht_pos : 0 < t + ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]
        have ht_ge1 : (1 : ℝ) ≤ t + ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]
        hu_deriv (k + 1) t ht_pos ⟨by positivity, (div_le_one ht_pos).2 ht_ge1⟩)
      hu'_bound
      hx_mem hsum_u0 hx_mem
  have hd_0 : HasDerivAt (u 0) (u' 0 x) x :=
    hu_deriv 0 x (by linarith [hx.1])
      ⟨by positivity, (div_le_one (by linarith [hx.1])).2 (by linarith [hx.1])⟩
  have hd_sum : HasDerivAt (fun t => (1 + t) * gkwOp f t) (u' 0 x + ∑' k : ℕ, u' (k + 1) x) x := by
    have hcong : (fun t => (1 + t) * gkwOp f t) =ᶠ[nhds x] (fun t => u 0 t + ∑' k : ℕ, u (k + 1) t) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx_mem) hu_eq
    exact (hd_0.add hd_tail).congr_of_eventuallyEq hcong
  have hsum_u' : Summable (fun k : ℕ => u' k x) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_norm_bounded (g := fun k => (8 * MF + 3 * Mh) * (1 / ((k : ℝ) + 1) ^ 2))
      (summable_inv_succ_sq.mul_left (8 * MF + 3 * Mh)) fun k => hu'_bound k x hx_mem
  have hval_eq : u' 0 x + ∑' k : ℕ, u' (k + 1) x = -wirsingOp h x := by
    rw [← hsum_u'.tsum_eq_zero_add]
    have hftc_diff (k : ℕ) :
        F (1 / (x + (k : ℝ) + 2)) - F (1 / (x + (k : ℝ) + 1)) =
          -(∫ t in (1 / (x + (k : ℝ) + 2))..(1 / (x + (k : ℝ) + 1)), h t) := by
      have hle : 1 / (x + (k : ℝ) + 2) ≤ 1 / (x + (k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith [hx.1])
      have hsub : Set.Icc (1 / (x + (k : ℝ) + 2)) (1 / (x + (k : ℝ) + 1)) ⊆ Set.Icc (0 : ℝ) 1 :=
        fun t ht => ⟨le_trans (by positivity) ht.1,
          le_trans ht.2 ((div_le_one (by linarith [hx.1])).2 (by linarith [hx.1]))⟩
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hFd t (hsub (by rw [Set.uIcc_of_le hle] at ht; exact ht)))
        ((hhc.mono hsub).intervalIntegrable_of_Icc hle)
      linarith
    have hpart_eq (N : ℕ) :
        ∑ k ∈ Finset.range N, u' k x =
          -(∑ k ∈ Finset.range N,
            ((x + 1) / ((x + (k : ℝ) + 1) ^ 3 * (x + (k : ℝ) + 2)) * h (1 / (x + (k : ℝ) + 1)) +
              ((k : ℝ) + 1) / (x + (k : ℝ) + 2) ^ 2 *
                ∫ t in (1 / (x + (k : ℝ) + 2))..(1 / (x + (k : ℝ) + 1)), h t)) -
          ((N : ℝ) / (x + (N : ℝ) + 1) ^ 2) * F (1 / (x + (N : ℝ) + 1)) := by
      induction N with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have hd := hftc_diff n
          dsimp [u']
          push_cast
          have hrew : x + ((n : ℝ) + 1) + 1 = x + (n : ℝ) + 2 := by ring
          rw [hrew]
          have h1 : ((n : ℝ) + 1) / (x + (n : ℝ) + 2) ^ 2 *
              (F (1 / (x + (n : ℝ) + 2)) - F (1 / (x + (n : ℝ) + 1))) =
              ((n : ℝ) + 1) / (x + (n : ℝ) + 2) ^ 2 *
                (-(∫ t in (1 / (x + (n : ℝ) + 2))..(1 / (x + (n : ℝ) + 1)), h t)) := by rw [hd]
          linarith
    have hbdry : Filter.Tendsto
        (fun N : ℕ => ((N : ℝ) / (x + (N : ℝ) + 1) ^ 2) * F (1 / (x + (N : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (fun N => ?_)
        ((tendsto_const_div_atTop_nhds_zero_nat MF).comp (Filter.tendsto_add_atTop_nat 1))
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      have hpt : 1 / (x + (N : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by linarith [hx.1])).2 (by linarith [hx.1])⟩
      rw [norm_mul, Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (sq_pos_of_pos (by linarith [hx.1]))]
      have hfrac : (N : ℝ) / (x + (N : ℝ) + 1) ^ 2 ≤ 1 / ((N : ℝ) + 1) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith [hx.1])) (by positivity)]
        nlinarith [hx.1, Nat.cast_nonneg (α := ℝ) N]
      have h1 := mul_le_mul hfrac (hMF _ hpt) (norm_nonneg _) (by positivity)
      linarith [show 1 / ((N : ℝ) + 1) * MF = MF / ((N : ℝ) + 1) by ring]
    have hlim_rhs : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, u' k x)
        Filter.atTop (nhds (-wirsingOp h x)) := by
      have h1 := (wirsingOp_summable hhc hx).hasSum.tendsto_sum_nat.neg.sub hbdry
      simpa [wirsingOp, hpart_eq] using h1
    exact tendsto_nhds_unique hsum_u'.hasSum.tendsto_sum_nat hlim_rhs
  rwa [hval_eq] at hd_sum

lemma gauss_measure_invariant {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑' k : ℕ, (Real.log (1 + 1 / ((k : ℝ) + 1)) - Real.log (1 + 1 / ((k : ℝ) + 1 + x))) =
      Real.log (1 + x) := by
  have hx0 : 0 ≤ x := hx.1
  have hterm (k : ℕ) :
      Real.log (1 + 1 / ((k : ℝ) + 1)) - Real.log (1 + 1 / ((k : ℝ) + 1 + x)) =
        (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) -
          (Real.log ((k : ℝ) + 2 + x) - Real.log ((k : ℝ) + 1 + x)) := by
    have h1 : 1 + 1 / ((k : ℝ) + 1) = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
    have h2 : 1 + 1 / ((k : ℝ) + 1 + x) = ((k : ℝ) + 2 + x) / ((k : ℝ) + 1 + x) := by
      field_simp [(by linarith [hx.1] : (k : ℝ) + 1 + x ≠ 0)]; ring
    rw [h1, h2, Real.log_div (by positivity) (by positivity),
      Real.log_div (by linarith [hx.1]) (by linarith [hx.1])]
  have hpart (N : ℕ) :
      ∑ k ∈ Finset.range N, (Real.log (1 + 1 / ((k : ℝ) + 1)) - Real.log (1 + 1 / ((k : ℝ) + 1 + x))) =
        Real.log (1 + x) - Real.log (1 + x / ((N : ℝ) + 1)) := by
    have htele :
        ∑ k ∈ Finset.range N, (Real.log (1 + 1 / ((k : ℝ) + 1)) - Real.log (1 + 1 / ((k : ℝ) + 1 + x))) =
          Real.log ((N : ℝ) + 1) - Real.log ((N : ℝ) + 1 + x) + Real.log (1 + x) := by
      induction N with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, ih, hterm n]
          push_cast
          have h1 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
          rw [h1]
          ring
    rw [htele]
    have hdiv : 1 + x / ((N : ℝ) + 1) = ((N : ℝ) + 1 + x) / ((N : ℝ) + 1) := by
      field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]
    rw [hdiv, Real.log_div (by linarith [hx.1]) (by positivity)]
    ring
  have hlim : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N,
        (Real.log (1 + 1 / ((k : ℝ) + 1)) - Real.log (1 + 1 / ((k : ℝ) + 1 + x))))
      Filter.atTop (nhds (Real.log (1 + x))) := by
    have hzero : Filter.Tendsto (fun N : ℕ => x / ((N : ℝ) + 1)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat x).comp (Filter.tendsto_add_atTop_nat 1)
    have hlog1 : Filter.Tendsto (fun N : ℕ => Real.log (1 + x / ((N : ℝ) + 1))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun N : ℕ => 1 + x / ((N : ℝ) + 1)) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add hzero
      simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    have h2 : Filter.Tendsto (fun N : ℕ => Real.log (1 + x) - Real.log (1 + x / ((N : ℝ) + 1)))
        Filter.atTop (nhds (Real.log (1 + x))) := by
      simpa using tendsto_const_nhds.sub hlog1
    exact h2.congr fun N => (hpart N).symm
  have hsum : Summable (fun k : ℕ =>
      Real.log (1 + 1 / ((k : ℝ) + 1)) - Real.log (1 + 1 / ((k : ℝ) + 1 + x))) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) summable_inv_succ_sq
    · apply sub_nonneg.2
      apply Real.log_le_log (by positivity)
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1) (by linarith [hx.1] : (k : ℝ) + 1 ≤ (k : ℝ) + 1 + x)]
    · have h1 : Real.log (1 + 1 / ((k : ℝ) + 1)) - Real.log (1 + 1 / ((k : ℝ) + 1 + x)) =
          Real.log ((1 + 1 / ((k : ℝ) + 1)) / (1 + 1 / ((k : ℝ) + 1 + x))) :=
        (Real.log_div (by positivity) (by positivity)).symm
      rw [h1]
      refine le_trans (Real.log_le_sub_one_of_pos (by positivity)) ?_
      have hnum : (1 + 1 / ((k : ℝ) + 1)) / (1 + 1 / ((k : ℝ) + 1 + x)) - 1 =
          x / (((k : ℝ) + 1) * ((k : ℝ) + 2 + x)) := by
        field_simp [(by positivity : (k : ℝ) + 1 ≠ 0), (by linarith [hx.1] : (k : ℝ) + 1 + x ≠ 0),
          (by linarith [hx.1] : (k : ℝ) + 2 + x ≠ 0)]
        ring
      rw [hnum]
      exact div_le_div₀ (by positivity) hx.2 (by positivity) (by nlinarith [hx.1])
  exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim

noncomputable def gkwErrDensity : ℕ → ℝ → ℝ
  | 0, x => 1 - 1 / ((1 + x) * Real.log 2)
  | n + 1, x => gkwOp (gkwErrDensity n) x

lemma continuousOn_wirsingOp {h : ℝ → ℝ} (hc : ContinuousOn h (Set.Icc 0 1)) :
    ContinuousOn (wirsingOp h) (Set.Icc 0 1) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩)
  unfold wirsingOp
  apply continuousOn_tsum (u := fun k : ℕ => (3 * M) * (1 / ((k : ℝ) + 1) ^ 3))
  · intro k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hcont1 : ContinuousOn (fun x : ℝ => (x + 1) / ((x + (k : ℝ) + 1) ^ 3 * (x + (k : ℝ) + 2)) *
        h (1 / (x + (k : ℝ) + 1))) (Set.Icc 0 1) := by
      apply ContinuousOn.mul
      · intro x hx
        have hx0 : 0 ≤ x := hx.1
        exact ((continuousAt_id.add continuousAt_const).div
          (((continuousAt_id.add continuousAt_const).add continuousAt_const |>.pow 3).mul
            ((continuousAt_id.add continuousAt_const).add continuousAt_const))
          (mul_ne_zero (pow_ne_zero 3 (by linarith [hx.1, hk0] : 0 < x + (k : ℝ) + 1).ne')
            (by linarith [hx.1, hk0] : 0 < x + (k : ℝ) + 2).ne')).continuousWithinAt
      · apply hc.comp
        · intro x hx
          have hx0 : 0 ≤ x := hx.1
          exact (continuousAt_const.div ((continuousAt_id.add continuousAt_const).add continuousAt_const)
            (by linarith [hx.1, hk0] : 0 < x + (k : ℝ) + 1).ne').continuousWithinAt
        · intro x hx
          have hx0 : 0 ≤ x := hx.1
          exact ⟨by positivity, (div_le_one (by linarith [hx.1, hk0])).2 (by linarith [hx.1, hk0])⟩
    have hcont2 : ContinuousOn (fun x : ℝ => ((k : ℝ) + 1) / (x + (k : ℝ) + 2) ^ 2 *
        ∫ t in (1 / (x + (k : ℝ) + 2))..(1 / (x + (k : ℝ) + 1)), h t) (Set.Icc 0 1) := by
      apply ContinuousOn.mul
      · intro x hx
        have hx0 : 0 ≤ x := hx.1
        exact (continuousAt_const.div (((continuousAt_id.add continuousAt_const).add continuousAt_const).pow 2)
          (pow_ne_zero 2 (by linarith [hx.1, hk0] : 0 < x + (k : ℝ) + 2).ne')).continuousWithinAt
      ·
        have hint0 : ContinuousOn (fun y : ℝ => ∫ t in (0 : ℝ)..y, h t) (Set.Icc 0 1) := by
          intro y hy
          have hhi : IntervalIntegrable h MeasureTheory.volume 0 1 := hc.intervalIntegrable_of_Icc zero_le_one
          have hsub : ∀ z ∈ Set.Icc (0 : ℝ) 1,
              |(∫ t in (0 : ℝ)..z, h t) - (∫ t in (0 : ℝ)..y, h t)| ≤ M * |z - y| := by
            intro z hz
            have h1 : (∫ t in (0 : ℝ)..z, h t) - (∫ t in (0 : ℝ)..y, h t) = ∫ t in y..z, h t := by
              have hsp := intervalIntegral.integral_add_adjacent_intervals
                (hhi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hy.1 hy.2)))
                (hhi.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hy.1 hy.2) (Set.mem_uIcc_of_le hz.1 hz.2)))
              linarith
            rw [h1]
            have hsub_yz : Set.uIoc y z ⊆ Set.Icc (0 : ℝ) 1 :=
              Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hy hz)
            simpa [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun t ht => hM t (hsub_yz ht)
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          refine ⟨ε / (M + 1), by positivity, fun z hz hdz => ?_⟩
          rw [Real.dist_eq] at hdz ⊢
          have := hsub z hz
          have h1 : M * |z - y| ≤ (M + 1) * |z - y| := by nlinarith [abs_nonneg (z - y)]
          have h2 : (M + 1) * |z - y| < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hdz (by linarith)
          have h3 : (M + 1) * (ε / (M + 1)) = ε := mul_div_cancel₀ ε (by linarith)
          linarith
        have heq : Set.EqOn
            (fun x : ℝ => ∫ t in (1 / (x + (k : ℝ) + 2))..(1 / (x + (k : ℝ) + 1)), h t)
            (fun x : ℝ => (∫ t in (0 : ℝ)..(1 / (x + (k : ℝ) + 1)), h t) -
              (∫ t in (0 : ℝ)..(1 / (x + (k : ℝ) + 2)), h t)) (Set.Icc 0 1) := by
          intro x hx
          have hx0 : 0 ≤ x := hx.1
          have hhi : IntervalIntegrable h MeasureTheory.volume 0 1 := hc.intervalIntegrable_of_Icc zero_le_one
          have ha : 1 / (x + (k : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one (by linarith [hx.1])).2 (by linarith [hx.1])⟩
          have hb : 1 / (x + (k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one (by linarith [hx.1])).2 (by linarith [hx.1])⟩
          have hsp := intervalIntegral.integral_add_adjacent_intervals
            (hhi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le ha.1 ha.2)))
            (hhi.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ha.1 ha.2) (Set.mem_uIcc_of_le hb.1 hb.2)))
          linarith
        refine ContinuousOn.congr ?_ heq
        apply ContinuousOn.sub
        · exact hint0.comp (fun x hx => by
            have hx0 : 0 ≤ x := hx.1
            exact (continuousAt_const.div ((continuousAt_id.add continuousAt_const).add continuousAt_const)
              (by linarith [hx.1, hk0] : 0 < x + (k : ℝ) + 1).ne').continuousWithinAt)
            (fun x hx => by
              have hx0 : 0 ≤ x := hx.1
              exact ⟨by positivity, (div_le_one (by linarith [hx.1, hk0])).2 (by linarith [hx.1, hk0])⟩)
        · exact hint0.comp (fun x hx => by
            have hx0 : 0 ≤ x := hx.1
            exact (continuousAt_const.div ((continuousAt_id.add continuousAt_const).add continuousAt_const)
              (by linarith [hx.1, hk0] : 0 < x + (k : ℝ) + 2).ne').continuousWithinAt)
            (fun x hx => by
              have hx0 : 0 ≤ x := hx.1
              exact ⟨by positivity, (div_le_one (by linarith [hx.1, hk0])).2 (by linarith [hx.1, hk0])⟩)
    exact hcont1.add hcont2
  · exact summable_inv_succ_cube.mul_left (3 * M)
  · intro k x hx
    have hx0 : 0 ≤ x := hx.1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hpt : 1 / (x + (k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by linarith [hx.1])).2 (by linarith [hx.1])⟩
    have hlo : 1 / (x + (k : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by linarith [hx.1])).2 (by linarith [hx.1])⟩
    have hle_ab : 1 / (x + (k : ℝ) + 2) ≤ 1 / (x + (k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith [hx.1])
    have h1 : ‖(x + 1) / ((x + (k : ℝ) + 1) ^ 3 * (x + (k : ℝ) + 2)) * h (1 / (x + (k : ℝ) + 1))‖ ≤
        2 * M * (1 / ((k : ℝ) + 1) ^ 3) := by
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      have hden : ((k : ℝ) + 1) ^ 3 ≤ (x + (k : ℝ) + 1) ^ 3 * (x + (k : ℝ) + 2) := by
        have h3 : ((k : ℝ) + 1) ^ 3 ≤ (x + (k : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith [hx.1]) 3
        have hxk2 : (1 : ℝ) ≤ x + (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith [pow_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) 3]
      have hc' : (x + 1) / ((x + (k : ℝ) + 1) ^ 3 * (x + (k : ℝ) + 2)) ≤ 2 / ((k : ℝ) + 1) ^ 3 :=
        div_le_div₀ (by positivity) (by linarith [hx.2]) (by positivity) hden
      have hmul := mul_le_mul hc' (hM _ hpt) (norm_nonneg _) (by positivity)
      linarith [show 2 / ((k : ℝ) + 1) ^ 3 * M = 2 * M * (1 / ((k : ℝ) + 1) ^ 3) by ring]
    have h2 : ‖((k : ℝ) + 1) / (x + (k : ℝ) + 2) ^ 2 *
        ∫ t in (1 / (x + (k : ℝ) + 2))..(1 / (x + (k : ℝ) + 1)), h t‖ ≤
        M * (1 / ((k : ℝ) + 1) ^ 3) := by
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      have hint_le : ‖∫ t in (1 / (x + (k : ℝ) + 2))..(1 / (x + (k : ℝ) + 1)), h t‖ ≤
          M * (1 / (x + (k : ℝ) + 1) - 1 / (x + (k : ℝ) + 2)) := by
        have hsub : Set.uIoc (1 / (x + (k : ℝ) + 2)) (1 / (x + (k : ℝ) + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
          rw [Set.uIoc_of_le hle_ab]
          intro t ht; exact ⟨le_trans hlo.1 ht.1.le, le_trans ht.2 hpt.2⟩
        have := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun t ht => hM t (hsub ht)
        rwa [abs_of_nonneg (sub_nonneg.2 hle_ab)] at this
      have hdiff : 1 / (x + (k : ℝ) + 1) - 1 / (x + (k : ℝ) + 2) =
          1 / ((x + (k : ℝ) + 1) * (x + (k : ℝ) + 2)) := by
        field_simp [(by linarith [hx.1] : x + (k : ℝ) + 1 ≠ 0), (by linarith [hx.1] : x + (k : ℝ) + 2 ≠ 0)]; ring
      rw [hdiff] at hint_le
      have hden : ((k : ℝ) + 1) ^ 4 ≤ (x + (k : ℝ) + 2) ^ 2 * ((x + (k : ℝ) + 1) * (x + (k : ℝ) + 2)) := by
        have h1' : ((k : ℝ) + 1) ^ 2 ≤ (x + (k : ℝ) + 2) ^ 2 := by nlinarith [hx.1]
        have h2' : ((k : ℝ) + 1) ^ 2 ≤ (x + (k : ℝ) + 1) * (x + (k : ℝ) + 2) := by nlinarith [hx.1]
        nlinarith [sq_nonneg ((k : ℝ) + 1)]
      have hfrac : ((k : ℝ) + 1) / ((x + (k : ℝ) + 2) ^ 2 * ((x + (k : ℝ) + 1) * (x + (k : ℝ) + 2))) ≤
          1 / ((k : ℝ) + 1) ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hden]
      have hrew : ((k : ℝ) + 1) / (x + (k : ℝ) + 2) ^ 2 *
          (M * (1 / ((x + (k : ℝ) + 1) * (x + (k : ℝ) + 2)))) =
          M * (((k : ℝ) + 1) / ((x + (k : ℝ) + 2) ^ 2 * ((x + (k : ℝ) + 1) * (x + (k : ℝ) + 2)))) := by
        field_simp [(by linarith [hx.1] : x + (k : ℝ) + 1 ≠ 0), (by linarith [hx.1] : x + (k : ℝ) + 2 ≠ 0)]
      exact le_trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
        (by rw [hrew]; exact mul_le_mul_of_nonneg_left hfrac hM0)
    exact le_trans (norm_add_le _ _) (by linarith)

lemma gaussKuzminErr_props (n : ℕ) :
    gaussKuzminErr n 0 = 0 ∧
    gaussKuzminErr n 1 = 0 ∧
    ContinuousOn (wirsingOp^[n] (fun _ => (1 : ℝ))) (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (gaussKuzminErr n) (gkwErrDensity n x) x) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t => (1 + t) * gkwErrDensity n t)
        ((-1 : ℝ) ^ n * wirsingOp^[n] (fun _ => (1 : ℝ)) x) x) := by
  induction n with
  | zero =>
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      refine ⟨by simp [gaussKuzminErr, gaussKuzminDist],
        by unfold gaussKuzminErr gaussKuzminDist; norm_num [div_self hlog2],
        continuousOn_const, ?_, ?_⟩
      · intro x hx
        unfold gaussKuzminErr gaussKuzminDist gkwErrDensity
        have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun t : ℝ => Real.log (1 + t) / Real.log 2)
            (1 / ((1 + x) * Real.log 2)) x := by
          have hlog := ((hasDerivAt_id x).const_add (1 : ℝ)).log (by linarith [hx.1] : 1 + x ≠ 0)
          convert hlog.div_const (Real.log 2) using 1
          · ext t; rfl
          · simp only [id_eq]; rw [← div_div]
        exact h1.sub h2
      · intro x hx
        simp only [pow_zero, one_mul, Function.iterate_zero, id_eq]
        have heq : (fun t : ℝ => (1 + t) * gkwErrDensity 0 t) =ᶠ[nhds x]
            (fun t : ℝ => 1 + t - 1 / Real.log 2) := by
          filter_upwards [isOpen_Ioi.mem_nhds (show (-1 : ℝ) < x by linarith [hx.1])] with t ht
          unfold gkwErrDensity
          have ht1 : 1 + t ≠ 0 := by linarith [Set.mem_Ioi.1 ht]
          field_simp [hlog2, ht1]
        have hd : HasDerivAt (fun t : ℝ => 1 + t - 1 / Real.log 2) 1 x := by
          simpa using ((hasDerivAt_id x).const_add 1).sub_const (1 / Real.log 2)
        exact hd.congr_of_eventuallyEq heq
  | succ n ih =>
      obtain ⟨hr0, hr1, hhc, hrd, hFd⟩ := ih
      have hhc_sgn : ContinuousOn (fun t => (-1 : ℝ) ^ n * wirsingOp^[n] (fun _ => (1 : ℝ)) t) (Set.Icc 0 1) :=
        continuousOn_const.mul hhc
      have hFc : ContinuousOn (gkwErrDensity n) (Set.Icc 0 1) := by
        intro x hx
        have h1 : ContinuousWithinAt (fun t => (1 + t) * gkwErrDensity n t) (Set.Icc 0 1) x :=
          (hFd x hx).continuousAt.continuousWithinAt
        have h2 : ContinuousWithinAt (fun t : ℝ => ((1 + t) * gkwErrDensity n t) / (1 + t)) (Set.Icc 0 1) x :=
          h1.div ((continuousAt_const.add continuousAt_id).continuousWithinAt) (by linarith [hx.1] : 0 < 1 + x).ne'
        refine h2.congr (fun t ht => ?_) ?_
        · field_simp [(by linarith [ht.1] : 1 + t ≠ 0)]
        · field_simp [(by linarith [hx.1] : 1 + x ≠ 0)]
      obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
      have hMf0 : 0 ≤ Mf := le_trans (norm_nonneg _) (hMf 0 ⟨le_rfl, zero_le_one⟩)
      have herr_rec : ∀ x ∈ Set.Icc (0 : ℝ) 1,
          gaussKuzminErr (n + 1) x =
            ∑' k : ℕ, (gaussKuzminErr n (1 / ((k : ℝ) + 1)) - gaussKuzminErr n (1 / ((k : ℝ) + 1 + x))) := by
        intro x hx
        have hx0 : 0 ≤ x := hx.1
        have hsum_err : Summable (fun k : ℕ =>
            gaussKuzminErr n (1 / ((k : ℝ) + 1)) - gaussKuzminErr n (1 / ((k : ℝ) + 1 + x))) := by
          refine Summable.of_norm_bounded (g := fun k : ℕ => Mf * (1 / ((k : ℝ) + 1) ^ 2))
            (summable_inv_succ_sq.mul_left Mf) fun k => ?_
          have hle : 1 / ((k : ℝ) + 1 + x) ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith [hx.1])
          have hsub : Set.Icc (1 / ((k : ℝ) + 1 + x)) (1 / ((k : ℝ) + 1)) ⊆ Set.Icc (0 : ℝ) 1 :=
            fun t ht => ⟨le_trans (by positivity) ht.1, le_trans ht.2 ((div_le_one (by positivity)).2 (by linarith))⟩
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht => hrd t (hsub (by rw [Set.uIcc_of_le hle] at ht; exact ht)))
            ((hFc.mono hsub).intervalIntegrable_of_Icc hle)
          rw [← hftc]
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := Mf)
            fun t ht => hMf t (hsub (by rw [Set.uIoc_of_le hle] at ht; exact ⟨ht.1.le, ht.2⟩))
          rw [abs_of_nonneg (sub_nonneg.2 hle)] at hnorm
          have hdiff : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + x) ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
            have hrew : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + x) =
                x / (((k : ℝ) + 1) * ((k : ℝ) + 1 + x)) := by
              field_simp [(by positivity : (k : ℝ) + 1 ≠ 0), (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k] : (k : ℝ) + 1 + x ≠ 0)]; ring
            rw [hrew]
            exact div_le_div₀ (by positivity) hx.2 (by positivity) (by nlinarith [hx.1, Nat.cast_nonneg (α := ℝ) k])
          exact le_trans hnorm (mul_le_mul_of_nonneg_left hdiff hMf0)
        have hsum_log : Summable (fun k : ℕ =>
            (Real.log (1 + 1 / ((k : ℝ) + 1)) - Real.log (1 + 1 / ((k : ℝ) + 1 + x))) / Real.log 2) := by
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (summable_inv_succ_sq.div_const (Real.log 2))
          · have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            apply div_nonneg _ hlog2.le
            apply sub_nonneg.2
            exact Real.log_le_log (by positivity) (by linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1) (by linarith [hx.1] : (k : ℝ) + 1 ≤ (k : ℝ) + 1 + x)])
          · have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            apply div_le_div_of_nonneg_right _ hlog2.le
            have h1 : Real.log (1 + 1 / ((k : ℝ) + 1)) - Real.log (1 + 1 / ((k : ℝ) + 1 + x)) =
                Real.log ((1 + 1 / ((k : ℝ) + 1)) / (1 + 1 / ((k : ℝ) + 1 + x))) :=
              (Real.log_div (by positivity) (by positivity)).symm
            rw [h1]
            refine le_trans (Real.log_le_sub_one_of_pos (by positivity)) ?_
            have hnum : (1 + 1 / ((k : ℝ) + 1)) / (1 + 1 / ((k : ℝ) + 1 + x)) - 1 =
                x / (((k : ℝ) + 1) * ((k : ℝ) + 2 + x)) := by
              have hne1 : (k : ℝ) + 1 ≠ 0 := by positivity
              have hne2 : (k : ℝ) + 1 + x ≠ 0 := by positivity
              have hne3 : (k : ℝ) + 2 + x ≠ 0 := by positivity
              have hne4 : 1 + 1 / ((k : ℝ) + 1 + x) ≠ 0 := by positivity
              field_simp [hne1, hne2, hne3, hne4]; ring
            rw [hnum]
            exact div_le_div₀ (by positivity) hx.2 (by positivity) (by nlinarith [hx.1, hk0])
        have hlog_eq : Real.log (1 + x) / Real.log 2 =
            ∑' k : ℕ, (Real.log (1 + 1 / ((k : ℝ) + 1)) - Real.log (1 + 1 / ((k : ℝ) + 1 + x))) / Real.log 2 := by
          rw [tsum_div_const, gauss_measure_invariant hx]
        have hadd := hsum_err.tsum_add hsum_log
        have hdist_eq : gaussKuzminDist (n + 1) x =
            (∑' k : ℕ, (gaussKuzminErr n (1 / ((k : ℝ) + 1)) - gaussKuzminErr n (1 / ((k : ℝ) + 1 + x)))) +
              Real.log (1 + x) / Real.log 2 := by
          rw [hlog_eq, ← hadd]
          unfold gaussKuzminDist gaussKuzminErr
          apply tsum_congr; intro k; ring
        change gaussKuzminDist (n + 1) x - Real.log (1 + x) / Real.log 2 = _
        rw [hdist_eq]
        ring
      have hr0_next : gaussKuzminErr (n + 1) 0 = 0 := by
        rw [herr_rec 0 ⟨le_rfl, zero_le_one⟩]; simp
      have hr1_next : gaussKuzminErr (n + 1) 1 = 0 := by
        rw [herr_rec 1 ⟨zero_le_one, le_rfl⟩]
        have hpart (N : ℕ) :
            ∑ k ∈ Finset.range N, (gaussKuzminErr n (1 / ((k : ℝ) + 1)) - gaussKuzminErr n (1 / ((k : ℝ) + 1 + 1))) =
              gaussKuzminErr n 1 - gaussKuzminErr n (1 / ((N : ℝ) + 1)) := by
          induction N with
          | zero => simp
          | succ m ih =>
              rw [Finset.sum_range_succ, ih]
              push_cast; ring_nf
        have hlim0 : Filter.Tendsto (fun N : ℕ => gaussKuzminErr n (1 / ((N : ℝ) + 1)))
            Filter.atTop (nhds (gaussKuzminErr n 0)) := by
          have hc0 : ContinuousWithinAt (gaussKuzminErr n) (Set.Icc 0 1) 0 :=
            (hrd 0 ⟨le_rfl, zero_le_one⟩).continuousAt.continuousWithinAt
          have ht : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) Filter.atTop (nhdsWithin 0 (Set.Icc 0 1)) := by
            rw [nhdsWithin, Filter.tendsto_inf]
            refine ⟨?_, Filter.tendsto_principal.2 (Filter.Eventually.of_forall fun N =>
                ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) N])⟩)⟩
            simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
              (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          exact hc0.tendsto.comp ht
        have hsum_1 : Summable (fun k : ℕ =>
            gaussKuzminErr n (1 / ((k : ℝ) + 1)) - gaussKuzminErr n (1 / ((k : ℝ) + 1 + 1))) := by
          refine Summable.of_norm_bounded (g := fun k : ℕ => Mf * (1 / ((k : ℝ) + 1) ^ 2))
            (summable_inv_succ_sq.mul_left Mf) fun k => ?_
          have hle : 1 / ((k : ℝ) + 1 + 1) ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          have hsub : Set.Icc (1 / ((k : ℝ) + 1 + 1)) (1 / ((k : ℝ) + 1)) ⊆ Set.Icc (0 : ℝ) 1 :=
            fun t ht => ⟨le_trans (by positivity) ht.1, le_trans ht.2 ((div_le_one (by positivity)).2 (by linarith))⟩
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht => hrd t (hsub (by rw [Set.uIcc_of_le hle] at ht; exact ht)))
            ((hFc.mono hsub).intervalIntegrable_of_Icc hle)
          rw [← hftc]
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := Mf)
            fun t ht => hMf t (hsub (by rw [Set.uIoc_of_le hle] at ht; exact ⟨ht.1.le, ht.2⟩))
          rw [abs_of_nonneg (sub_nonneg.2 hle)] at hnorm
          have hdiff : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + 1) ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
            have hrew : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + 1) =
                1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
              field_simp [(by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (k : ℝ) + 1 + 1 ≠ 0)]; ring
            rw [hrew]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          exact le_trans hnorm (mul_le_mul_of_nonneg_left hdiff hMf0)
        have hlim : Filter.Tendsto (fun N : ℕ =>
            ∑ k ∈ Finset.range N, (gaussKuzminErr n (1 / ((k : ℝ) + 1)) - gaussKuzminErr n (1 / ((k : ℝ) + 1 + 1))))
            Filter.atTop (nhds 0) := by
          have hsub : Filter.Tendsto (fun N : ℕ => gaussKuzminErr n 1 - gaussKuzminErr n (1 / ((N : ℝ) + 1)))
              Filter.atTop (nhds (gaussKuzminErr n 1 - gaussKuzminErr n 0)) :=
            tendsto_const_nhds.sub hlim0
          rw [hr1, hr0, sub_zero] at hsub
          exact hsub.congr fun N => by rw [hpart N, hr1]
        exact tendsto_nhds_unique hsum_1.hasSum.tendsto_sum_nat hlim
      have hhc_next : ContinuousOn (wirsingOp^[n + 1] (fun _ => (1 : ℝ))) (Set.Icc 0 1) := by
        rw [Function.iterate_succ_apply']
        exact continuousOn_wirsingOp hhc
      have hrd_next : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (gaussKuzminErr (n + 1)) (gkwErrDensity (n + 1) x) x := by
        intro x hx
        have hx0 : 0 ≤ x := hx.1
        have hmd (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
            HasDerivAt (gaussKuzminDist n) (gkwErrDensity n y + 1 / ((1 + y) * Real.log 2)) y := by
          have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t) / Real.log 2)
              (1 / ((1 + y) * Real.log 2)) y := by
            have hd := ((hasDerivAt_id y).const_add (1 : ℝ)).log (by linarith [hy.1] : 1 + y ≠ 0)
            convert hd.div_const (Real.log 2) using 1
            · ext t; rfl
            · simp only [id_eq]; rw [← div_div]
          have heq : gaussKuzminDist n = fun t => gaussKuzminErr n t + Real.log (1 + t) / Real.log 2 := by
            ext t; unfold gaussKuzminErr; ring
          rw [heq]
          exact (hrd y hy).add hlog
        set Mm : ℝ := Mf + 1 / Real.log 2
        have hMm0 : 0 ≤ Mm := by
          have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
        have hdm_bdd (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
            ‖gkwErrDensity n y + 1 / ((1 + y) * Real.log 2)‖ ≤ Mm := by
          have hy0 : 0 ≤ y := hy.1
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have h1 : ‖1 / ((1 + y) * Real.log 2)‖ ≤ 1 / Real.log 2 := by
            rw [Real.norm_of_nonneg (by positivity)]
            exact one_div_le_one_div_of_le hlog2 (by nlinarith [hy.1])
          exact le_trans (norm_add_le _ _) (by linarith [hMf y hy])
        set g : ℕ → ℝ → ℝ := fun k t =>
          gaussKuzminDist n (1 / ((k : ℝ) + 1)) - gaussKuzminDist n (1 / ((k : ℝ) + 1 + t))
        set g' : ℕ → ℝ → ℝ := fun k t =>
          (1 / (t + (k : ℝ) + 1) ^ 2) *
            (gkwErrDensity n (1 / (t + (k : ℝ) + 1)) + 1 / ((1 + 1 / (t + (k : ℝ) + 1)) * Real.log 2))
        have hg_deriv (k : ℕ) (t : ℝ) (ht : 0 < t + (k : ℝ) + 1)
            (hpt : 1 / (t + (k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1) :
            HasDerivAt (g k) (g' k t) t := by
          have hinv : HasDerivAt (fun y : ℝ => 1 / ((k : ℝ) + 1 + y)) (-1 / (t + (k : ℝ) + 1) ^ 2) t := by
            have h1 : HasDerivAt (fun y : ℝ => (k : ℝ) + 1 + y) 1 t := by
              simpa using (hasDerivAt_id t).const_add ((k : ℝ) + 1)
            convert h1.inv (by linarith : (k : ℝ) + 1 + t ≠ 0) using 1
            · ext y; simp [one_div]
            · ring
          have hcomp : HasDerivAt (fun y : ℝ => gaussKuzminDist n (1 / ((k : ℝ) + 1 + y)))
              ((gkwErrDensity n (1 / (t + (k : ℝ) + 1)) + 1 / ((1 + 1 / (t + (k : ℝ) + 1)) * Real.log 2)) *
                (-1 / (t + (k : ℝ) + 1) ^ 2)) t := by
            have hinv' : HasDerivAt (fun y : ℝ => 1 / ((k : ℝ) + 1 + y)) (-1 / (t + (k : ℝ) + 1) ^ 2) t := hinv
            have hmd' : HasDerivAt (gaussKuzminDist n)
                (gkwErrDensity n (1 / (t + (k : ℝ) + 1)) + 1 / ((1 + 1 / (t + (k : ℝ) + 1)) * Real.log 2))
                (1 / ((k : ℝ) + 1 + t)) := by
              simpa [show (k : ℝ) + 1 + t = t + (k : ℝ) + 1 by ring] using hmd (1 / (t + (k : ℝ) + 1)) hpt
            exact HasDerivAt.comp t hmd' hinv'
          have hsub := (hasDerivAt_const t (gaussKuzminDist n (1 / ((k : ℝ) + 1)))).sub hcomp
          convert hsub using 1
          dsimp [g']; ring
        have hsum_g (t : ℝ) (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2)) :
            Summable (fun k : ℕ => g (k + 1) t) := by
          refine Summable.of_norm_bounded (g := fun k : ℕ => (3 * Mm) * (1 / ((k : ℝ) + 1) ^ 2))
            (summable_inv_succ_sq.mul_left (3 * Mm)) fun k => ?_
          have htk_pos : 0 < ((k + 1 : ℕ) : ℝ) + 1 + t := by push_cast; linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]
          have htk_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 + t := by push_cast; linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]
          have hpt1 : 1 / (((k + 1 : ℕ) : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one (by positivity)).2 (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])⟩
          have hpt2 : 1 / (((k + 1 : ℕ) : ℝ) + 1 + t) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one htk_pos).2 htk_ge1⟩
          have hsub : Set.uIcc (1 / (((k + 1 : ℕ) : ℝ) + 1 + t)) (1 / (((k + 1 : ℕ) : ℝ) + 1)) ⊆ Set.Icc (0 : ℝ) 1 :=
            Set.uIcc_subset_Icc hpt2 hpt1
          have hcm : ContinuousOn (fun y => gkwErrDensity n y + 1 / ((1 + y) * Real.log 2)) (Set.Icc 0 1) :=
            hFc.add (fun y hy => (continuousAt_const.div ((continuousAt_const.add continuousAt_id).mul continuousAt_const)
              (mul_ne_zero (by linarith [hy.1] : 1 + y ≠ 0) (Real.log_pos (by norm_num)).ne')).continuousWithinAt)
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun y hy => hmd y (hsub hy))
            ((hcm.mono hsub).intervalIntegrable)
          rw [Real.norm_eq_abs]
          dsimp [g]
          rw [← hftc, ← Real.norm_eq_abs]
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := Mm)
            fun y hy => hdm_bdd y (hsub (Set.uIoc_subset_uIcc hy))
          have hdiff : |1 / (((k + 1 : ℕ) : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1 + t)| ≤
              3 / ((k : ℝ) + 1) ^ 2 := by
            have h1 : (((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
            have h2 : (((k + 1 : ℕ) : ℝ) + 1 + t) ≠ 0 := htk_pos.ne'
            have hrew : 1 / (((k + 1 : ℕ) : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1 + t) =
                t / ((((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 1 + t)) := by
              field_simp [h1, h2]; ring
            rw [hrew, abs_div, abs_of_pos (mul_pos (by positivity) htk_pos)]
            have ht_abs : |t| ≤ 3 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
            have hden : ((k : ℝ) + 1) ^ 2 ≤ (((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 1 + t) := by
              push_cast; nlinarith [ht.1, Nat.cast_nonneg (α := ℝ) k]
            exact div_le_div₀ (by positivity) ht_abs (by positivity) hden
          have hres := le_trans hnorm (mul_le_mul_of_nonneg_left hdiff hMm0)
          linarith [show Mm * (3 / ((k : ℝ) + 1) ^ 2) = 3 * Mm * (1 / ((k : ℝ) + 1) ^ 2) by ring]
        have hx_mem : x ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hd_tail : HasDerivAt (fun t => ∑' k : ℕ, g (k + 1) t) (∑' k : ℕ, g' (k + 1) x) x :=
          hasDerivAt_tsum_of_isPreconnected
            (summable_inv_succ_sq.mul_left Mm)
            isOpen_Ioo isPreconnected_Ioo
            (fun k t ht =>
              have htp : 0 < t + ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]
              have htg : (1 : ℝ) ≤ t + ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]
              hg_deriv (k + 1) t htp ⟨by positivity, (div_le_one htp).2 htg⟩)
            (fun k t ht => by
              have htp : 0 < t + ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]
              have htg : (1 : ℝ) ≤ t + ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]
              have hpt : 1 / (t + ((k + 1 : ℕ) : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨by positivity, (div_le_one htp).2 htg⟩
              rw [Real.norm_eq_abs]
              dsimp [g']
              rw [abs_mul, abs_of_nonneg (by positivity)]
              have h1 : (1 : ℝ) / (t + ((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2 :=
                one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith [ht.1, Nat.cast_nonneg (α := ℝ) k])
              have hb : |gkwErrDensity n (1 / (t + ((k + 1 : ℕ) : ℝ) + 1)) +
                  1 / ((1 + 1 / (t + ((k + 1 : ℕ) : ℝ) + 1)) * Real.log 2)| ≤ Mm := by
                simpa [Real.norm_eq_abs] using hdm_bdd _ hpt
              have h2 := mul_le_mul h1 hb (abs_nonneg _) (by positivity)
              linarith [show 1 / ((k : ℝ) + 1) ^ 2 * Mm = Mm * (1 / ((k : ℝ) + 1) ^ 2) by ring])
            hx_mem (hsum_g x hx_mem) hx_mem
        have hd_0 : HasDerivAt (g 0) (g' 0 x) x :=
          hg_deriv 0 x (by linarith [hx.1])
            ⟨by positivity, (div_le_one (by linarith [hx.1])).2 (by linarith [hx.1])⟩
        have hd_dist : HasDerivAt (gaussKuzminDist (n + 1)) (g' 0 x + ∑' k : ℕ, g' (k + 1) x) x := by
          have hcong : gaussKuzminDist (n + 1) =ᶠ[nhds x] (fun t => g 0 t + ∑' k : ℕ, g (k + 1) t) := by
            filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with t ht
            have hsum_all : Summable (fun k : ℕ => g k t) := (summable_nat_add_iff 1).1 (hsum_g t ht)
            exact hsum_all.tsum_eq_zero_add
          exact (hd_0.add hd_tail).congr_of_eventuallyEq hcong
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        have hd_log : HasDerivAt (fun t : ℝ => Real.log (1 + t) / Real.log 2)
            (1 / ((1 + x) * Real.log 2)) x := by
          have hd := ((hasDerivAt_id x).const_add (1 : ℝ)).log (by linarith [hx.1] : 1 + x ≠ 0)
          convert hd.div_const (Real.log 2) using 1
          · ext t; rfl
          · simp only [id_eq]; rw [← div_div]
        have hd_err := hd_dist.sub hd_log
        have hsum_g1 : Summable (fun k : ℕ => (1 / (x + (k : ℝ) + 1) ^ 2) * gkwErrDensity n (1 / (x + (k : ℝ) + 1))) := by
          refine Summable.of_norm_bounded (g := fun k : ℕ => Mf * (1 / ((k : ℝ) + 1) ^ 2))
            (summable_inv_succ_sq.mul_left Mf) fun k => ?_
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hpt : 1 / (x + (k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one (by linarith [hx.1])).2 (by linarith [hx.1])⟩
          rw [norm_mul, Real.norm_of_nonneg (by positivity)]
          have h1 : (1 : ℝ) / (x + (k : ℝ) + 1) ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) (by nlinarith [hx.1, hk0])
          have h2 := mul_le_mul h1 (hMf _ hpt) (norm_nonneg _) (by positivity)
          linarith [show 1 / ((k : ℝ) + 1) ^ 2 * Mf = Mf * (1 / ((k : ℝ) + 1) ^ 2) by ring]
        have hsum_g2 : Summable (fun k : ℕ =>
            (1 / (x + (k : ℝ) + 1) ^ 2) * (1 / ((1 + 1 / (x + (k : ℝ) + 1)) * Real.log 2))) := by
          have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
          refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
            (summable_inv_succ_sq.div_const (Real.log 2))
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have h1 : (1 / (x + (k : ℝ) + 1) ^ 2) * (1 / ((1 + 1 / (x + (k : ℝ) + 1)) * Real.log 2)) =
              1 / ((x + (k : ℝ) + 1) * (x + (k : ℝ) + 2) * Real.log 2) := by
            have hne1 : x + (k : ℝ) + 1 ≠ 0 := by positivity
            have hne2 : x + (k : ℝ) + 2 ≠ 0 := by positivity
            have hne3 : 1 + 1 / (x + (k : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hne1, hne2, hne3, hlog2]; ring
          rw [h1, div_div]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (by nlinarith [hx.1, hk0]) hlog2p.le)
        have hgauss_sum : ∑' k : ℕ, (1 / (x + (k : ℝ) + 1) ^ 2) * (1 / ((1 + 1 / (x + (k : ℝ) + 1)) * Real.log 2)) =
            1 / ((1 + x) * Real.log 2) := by
          have htele (N : ℕ) :
              ∑ k ∈ Finset.range N, (1 / (x + (k : ℝ) + 1) ^ 2) * (1 / ((1 + 1 / (x + (k : ℝ) + 1)) * Real.log 2)) =
                (1 / (1 + x) - 1 / (x + (N : ℝ) + 1)) / Real.log 2 := by
            induction N with
            | zero => simp [add_comm]
            | succ m ih =>
                rw [Finset.sum_range_succ, ih]
                have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                have h1 : x + (m : ℝ) + 1 ≠ 0 := by positivity
                have h2 : x + (m : ℝ) + 2 ≠ 0 := by positivity
                have h3 : 1 + x ≠ 0 := by positivity
                have h4 : 1 + 1 / (x + (m : ℝ) + 1) ≠ 0 := by positivity
                push_cast
                have hrew : x + ((m : ℝ) + 1) + 1 = x + (m : ℝ) + 2 := by ring
                rw [hrew]
                field_simp [h1, h2, h3, h4, hlog2]
                ring
          have hlim : Filter.Tendsto (fun N : ℕ => (1 / (1 + x) - 1 / (x + (N : ℝ) + 1)) / Real.log 2)
              Filter.atTop (nhds (1 / ((1 + x) * Real.log 2))) := by
            have hz : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (x + (N : ℝ) + 1)) Filter.atTop (nhds 0) := by
              refine squeeze_zero (fun N => by positivity) (fun N => ?_)
                (by simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
                  (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
              have hle : (N : ℝ) + 1 ≤ x + (N : ℝ) + 1 := by linarith [hx.1]
              rw [← one_div]
              exact one_div_le_one_div_of_le (by positivity) hle
            have hsub := ((tendsto_const_nhds (x := (1 / (1 + x) : ℝ))).sub hz).div_const (Real.log 2)
            rw [sub_zero, div_div] at hsub
            exact hsub
          exact tendsto_nhds_unique hsum_g2.hasSum.tendsto_sum_nat (hlim.congr fun N => (htele N).symm)
        have hsum_g' : Summable (fun k : ℕ => g' k x) := by
          have := hsum_g1.add hsum_g2
          exact this.congr fun k => by dsimp [g']; ring
        have hderiv_eq : g' 0 x + (∑' k : ℕ, g' (k + 1) x) - 1 / ((1 + x) * Real.log 2) =
            gkwErrDensity (n + 1) x := by
          rw [← hsum_g'.tsum_eq_zero_add]
          have hsplit : ∑' k : ℕ, g' k x = gkwOp (gkwErrDensity n) x +
              ∑' k : ℕ, (1 / (x + (k : ℝ) + 1) ^ 2) * (1 / ((1 + 1 / (x + (k : ℝ) + 1)) * Real.log 2)) := by
            unfold gkwOp
            rw [← hsum_g1.tsum_add hsum_g2]
            apply tsum_congr; intro k; dsimp [g']; ring
          rw [hsplit, hgauss_sum]
          unfold gkwErrDensity
          ring
        convert hd_err using 1
        · ext t; rfl
        · exact hderiv_eq.symm
      have hFd_next : ∀ x ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun t => (1 + t) * gkwErrDensity (n + 1) t)
            ((-1 : ℝ) ^ (n + 1) * wirsingOp^[n + 1] (fun _ => (1 : ℝ)) x) x := by
        intro x hx
        have hd := hasDerivAt_one_add_mul_gkwOp hhc_sgn hFd hx
        have hcm : -wirsingOp (fun t => (-1 : ℝ) ^ n * wirsingOp^[n] (fun _ => (1 : ℝ)) t) x =
            (-1 : ℝ) ^ (n + 1) * wirsingOp^[n + 1] (fun _ => (1 : ℝ)) x := by
          rw [wirsingOp_const_mul, Function.iterate_succ_apply', pow_succ]; ring
        convert hd using 1
        · ext t; rfl
        · exact hcm.symm
      exact ⟨hr0_next, hr1_next, hhc_next, hrd_next, hFd_next⟩

theorem gaussKuzminErr_rate_sandwich {φ : ℝ → ℝ} {c_lo c_hi lamLo lamHi : ℝ}
    (hφc : ContinuousOn φ (Set.Icc 0 1))
    (hc_lo : 0 < c_lo) (hlamLo : 0 < lamLo) (hlamLe : lamLo ≤ lamHi)
    (hφ_bdd : ∀ x ∈ Set.Icc (0 : ℝ) 1, c_lo ≤ φ x ∧ φ x ≤ c_hi)
    (hφ_lo : ∀ x ∈ Set.Icc (0 : ℝ) 1, lamLo * φ x ≤ wirsingOp φ x)
    (hφ_hi : ∀ x ∈ Set.Icc (0 : ℝ) 1, wirsingOp φ x ≤ lamHi * φ x) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ K₁ ≤ K₂ ∧
      ∀ n : ℕ,
        (∃ x ∈ Set.Icc (0 : ℝ) 1, K₁ * lamLo ^ n ≤ |gaussKuzminErr n x|) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |gaussKuzminErr n x| ≤ K₂ * lamHi ^ n) := by
  have hc_hi : 0 < c_hi := lt_of_lt_of_le hc_lo (le_trans (hφ_bdd 0 ⟨le_rfl, zero_le_one⟩).1 (hφ_bdd 0 ⟨le_rfl, zero_le_one⟩).2)
  have hlamHi_pos : 0 < lamHi := lt_of_lt_of_le hlamLo hlamLe
  have hiter (n : ℕ) : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (1 / c_hi) * lamLo ^ n * φ x ≤ wirsingOp^[n] (fun _ => (1 : ℝ)) x ∧
      wirsingOp^[n] (fun _ => (1 : ℝ)) x ≤ (1 / c_lo) * lamHi ^ n * φ x := by
    induction n with
    | zero =>
        intro x hx
        simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
        exact ⟨by rw [one_div_mul_eq_div, div_le_one hc_hi]; exact (hφ_bdd x hx).2,
               by rw [one_div_mul_eq_div, one_le_div hc_lo]; exact (hφ_bdd x hx).1⟩
    | succ n ih =>
        intro x hx
        have hhc : ContinuousOn (wirsingOp^[n] (fun _ => (1 : ℝ))) (Set.Icc 0 1) :=
          (gaussKuzminErr_props n).2.2.1
        rw [Function.iterate_succ_apply']
        constructor
        · have h1 := wirsingOp_mono (h₁ := fun t => (1 / c_hi) * lamLo ^ n * φ t)
            (continuousOn_const.mul hφc) hhc (fun t ht => (ih t ht).1) hx
          rw [wirsingOp_const_mul ((1 / c_hi) * lamLo ^ n) x] at h1
          have h2 : (1 / c_hi) * lamLo ^ n * (lamLo * φ x) ≤ (1 / c_hi) * lamLo ^ n * wirsingOp φ x :=
            mul_le_mul_of_nonneg_left (hφ_lo x hx) (by positivity)
          have hrew : (1 / c_hi) * lamLo ^ (n + 1) * φ x = (1 / c_hi) * lamLo ^ n * (lamLo * φ x) := by
            rw [pow_succ]; ring
          linarith
        · have h1 := wirsingOp_mono (h₂ := fun t => (1 / c_lo) * lamHi ^ n * φ t)
            hhc (continuousOn_const.mul hφc) (fun t ht => (ih t ht).2) hx
          rw [wirsingOp_const_mul ((1 / c_lo) * lamHi ^ n) x] at h1
          have h2 : (1 / c_lo) * lamHi ^ n * wirsingOp φ x ≤ (1 / c_lo) * lamHi ^ n * (lamHi * φ x) :=
            mul_le_mul_of_nonneg_left (hφ_hi x hx) (by positivity)
          have hrew : (1 / c_lo) * lamHi ^ (n + 1) * φ x = (1 / c_lo) * lamHi ^ n * (lamHi * φ x) := by
            rw [pow_succ]; ring
          linarith
  set A₁ : ℝ := c_lo / c_hi
  set A₂ : ℝ := c_hi / c_lo
  have hA₁_pos : 0 < A₁ := div_pos hc_lo hc_hi
  have hA₂_pos : 0 < A₂ := div_pos hc_hi hc_lo
  have hA₁_le : A₁ ≤ A₂ := by
    have hcc : c_lo ≤ c_hi := le_trans (hφ_bdd 0 ⟨le_rfl, zero_le_one⟩).1 (hφ_bdd 0 ⟨le_rfl, zero_le_one⟩).2
    dsimp [A₁, A₂]; rw [div_le_div_iff₀ hc_hi hc_lo]; nlinarith
  refine ⟨A₁ / 16, A₂, by positivity, by linarith, fun n => ?_⟩
  obtain ⟨hr0, hr1, hhc, hrd, hFd⟩ := gaussKuzminErr_props n
  set hn : ℝ → ℝ := wirsingOp^[n] (fun _ => (1 : ℝ))
  set Fn : ℝ → ℝ := fun t => (-1 : ℝ) ^ n * ((1 + t) * gkwErrDensity n t)
  have hFn_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Fn (hn t) t := by
    intro t ht
    have hd := (hFd t ht).const_mul ((-1 : ℝ) ^ n)
    have hsq : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * hn t) = hn t := by
      rw [← mul_assoc, ← mul_pow]; simp
    simpa [Fn, hsq] using hd
  have hhn_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, A₁ * lamLo ^ n ≤ hn t ∧ hn t ≤ A₂ * lamHi ^ n := by
    intro t ht
    obtain ⟨h1, h2⟩ := hiter n t ht
    obtain ⟨hp1, hp2⟩ := hφ_bdd t ht
    constructor
    · have : (1 / c_hi) * lamLo ^ n * c_lo ≤ (1 / c_hi) * lamLo ^ n * φ t :=
        mul_le_mul_of_nonneg_left hp1 (by positivity)
      have hrew : (1 / c_hi) * lamLo ^ n * c_lo = A₁ * lamLo ^ n := by dsimp [A₁]; ring
      linarith
    · have : (1 / c_lo) * lamHi ^ n * φ t ≤ (1 / c_lo) * lamHi ^ n * c_hi :=
        mul_le_mul_of_nonneg_left hp2 (by positivity)
      have hrew : (1 / c_lo) * lamHi ^ n * c_hi = A₂ * lamHi ^ n := by dsimp [A₂]; ring
      linarith
  have hFn_c : ContinuousOn Fn (Set.Icc 0 1) := fun t ht => (hFn_d t ht).continuousAt.continuousWithinAt
  have hfn_c : ContinuousOn (gkwErrDensity n) (Set.Icc 0 1) := by
    intro t ht
    have h1 : ContinuousWithinAt (fun y => (1 + y) * gkwErrDensity n y) (Set.Icc 0 1) t :=
      (hFd t ht).continuousAt.continuousWithinAt
    have h2 : ContinuousWithinAt (fun y => ((1 + y) * gkwErrDensity n y) / (1 + y)) (Set.Icc 0 1) t :=
      h1.div ((continuousAt_const.add continuousAt_id).continuousWithinAt) (by linarith [ht.1] : 0 < 1 + t).ne'
    exact h2.congr (fun y hy => by field_simp [(by linarith [hy.1] : 1 + y ≠ 0)])
      (by field_simp [(by linarith [ht.1] : 1 + t ≠ 0)])
  have hint_zero : ∫ t in (0 : ℝ)..1, Fn t / (1 + t) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hrd t (by rw [Set.uIcc_of_le zero_le_one] at ht; exact ht))
      (hfn_c.intervalIntegrable_of_Icc zero_le_one)
    have hrew : ∫ t in (0 : ℝ)..1, Fn t / (1 + t) = (-1 : ℝ) ^ n * ∫ t in (0 : ℝ)..1, gkwErrDensity n t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      dsimp [Fn]; field_simp [(by linarith [ht.1] : 1 + t ≠ 0)]
    rw [hrew, hftc, hr1, hr0, sub_zero, mul_zero]
  have hFn_diff (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
      A₁ * lamLo ^ n * (b - a) ≤ Fn b - Fn a ∧ Fn b - Fn a ≤ A₂ * lamHi ^ n * (b - a) := by
    have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := fun t ht => ⟨le_trans ha.1 ht.1, le_trans ht.2 hb.2⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hFn_d t (hsub (by rw [Set.uIcc_of_le hab] at ht; exact ht)))
      ((hhc.mono hsub).intervalIntegrable_of_Icc hab)
    rw [← hftc]
    constructor
    · have h := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := MeasureTheory.volume))
        ((hhc.mono hsub).intervalIntegrable_of_Icc hab) fun t ht => (hhn_bdd t (hsub ht)).1
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      linarith
    · have h := intervalIntegral.integral_mono_on hab
        ((hhc.mono hsub).intervalIntegrable_of_Icc hab) (intervalIntegrable_const (μ := MeasureTheory.volume)) fun t ht => (hhn_bdd t (hsub ht)).2
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      linarith
  have hFn0_le : Fn 0 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hge : ∀ t ∈ Set.Icc (0 : ℝ) 1, Fn 0 / 2 ≤ Fn t / (1 + t) := by
      intro t ht
      have h1 : Fn 0 ≤ Fn t := by
        have := (hFn_diff 0 t ⟨le_rfl, zero_le_one⟩ ht ht.1).1
        nlinarith [mul_nonneg (show 0 ≤ A₁ * lamLo ^ n by positivity) ht.1]
      exact div_le_div₀ (le_trans hpos.le h1) h1 (by linarith [ht.1]) (by linarith [ht.2])
    have hint_pos : Fn 0 / 2 ≤ ∫ t in (0 : ℝ)..1, Fn t / (1 + t) := by
      have hc' : ContinuousOn (fun t => Fn t / (1 + t)) (Set.Icc 0 1) :=
        hFn_c.div (continuousOn_const.add continuousOn_id) (fun t ht => by linarith [ht.1])
      have h := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (μ := MeasureTheory.volume))
        (hc'.intervalIntegrable_of_Icc zero_le_one) hge
      simpa using h
    linarith
  have hFn1_ge : 0 ≤ Fn 1 := by
    by_contra hneg
    push Not at hneg
    have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, Fn t / (1 + t) ≤ Fn 1 / 2 := by
      intro t ht
      have h1 : Fn t ≤ Fn 1 := by
        have := (hFn_diff t 1 ht ⟨zero_le_one, le_rfl⟩ ht.2).1
        nlinarith [mul_nonneg (show 0 ≤ A₁ * lamLo ^ n by positivity) (sub_nonneg.2 ht.2)]
      have h2 : Fn t / (1 + t) ≤ Fn 1 / (1 + t) := div_le_div_of_nonneg_right h1 (by linarith [ht.1])
      have h3 : Fn 1 / (1 + t) ≤ Fn 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith [ht.1]) (by norm_num)]
        nlinarith [ht.2]
      exact le_trans h2 h3
    have hint_neg : ∫ t in (0 : ℝ)..1, Fn t / (1 + t) ≤ Fn 1 / 2 := by
      have hc' : ContinuousOn (fun t => Fn t / (1 + t)) (Set.Icc 0 1) :=
        hFn_c.div (continuousOn_const.add continuousOn_id) (fun t ht => by linarith [ht.1])
      have h := intervalIntegral.integral_mono_on zero_le_one
        (hc'.intervalIntegrable_of_Icc zero_le_one) (intervalIntegrable_const (μ := MeasureTheory.volume)) hle
      simpa using h
    linarith
  obtain ⟨c, hc_mem, hc_zero⟩ := intermediate_value_Icc zero_le_one hFn_c ⟨hFn0_le, hFn1_ge⟩
  constructor
  ·
    refine ⟨c, hc_mem, ?_⟩
    have hc_int1 : |gaussKuzminErr n c| = ∫ t in (0 : ℝ)..c, (-Fn t) / (1 + t) := by
      have hsub0c : Set.Icc (0 : ℝ) c ⊆ Set.Icc 0 1 := fun t ht => ⟨ht.1, le_trans ht.2 hc_mem.2⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hrd t (hsub0c (by rw [Set.uIcc_of_le hc_mem.1] at ht; exact ht)))
        ((hfn_c.mono hsub0c).intervalIntegrable_of_Icc hc_mem.1)
      rw [hr0, sub_zero] at hftc
      have hrew : ∫ t in (0 : ℝ)..c, (-Fn t) / (1 + t) = -((-1 : ℝ) ^ n * gaussKuzminErr n c) := by
        rw [← hftc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hc_mem.1] at ht
        dsimp [Fn]; field_simp [(by linarith [ht.1] : 1 + t ≠ 0)]
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..c, (-Fn t) / (1 + t) := by
        apply intervalIntegral.integral_nonneg hc_mem.1
        intro t ht
        have h1 : Fn t ≤ 0 := by
          have := (hFn_diff t c ⟨ht.1, le_trans ht.2 hc_mem.2⟩ hc_mem ht.2).1
          nlinarith [mul_nonneg (show 0 ≤ A₁ * lamLo ^ n by positivity) (sub_nonneg.2 ht.2)]
        exact div_nonneg (by linarith) (by linarith [ht.1])
      rw [hrew] at hnn ⊢
      have habs : |-((-1 : ℝ) ^ n * gaussKuzminErr n c)| = |gaussKuzminErr n c| := by
        rw [abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [← habs, abs_of_nonneg hnn]
    have hc_int2 : |gaussKuzminErr n c| = ∫ t in c..1, Fn t / (1 + t) := by
      have hsub0c : Set.Icc (0 : ℝ) c ⊆ Set.Icc 0 1 := fun t ht => ⟨ht.1, le_trans ht.2 hc_mem.2⟩
      have hsubc1 : Set.Icc c 1 ⊆ Set.Icc 0 1 := fun t ht => ⟨le_trans hc_mem.1 ht.1, ht.2⟩
      have hc' : ContinuousOn (fun t => Fn t / (1 + t)) (Set.Icc 0 1) :=
        hFn_c.div (continuousOn_const.add continuousOn_id) (fun t ht => by linarith [ht.1])
      have hsp : (∫ t in (0 : ℝ)..c, Fn t / (1 + t)) + (∫ t in c..1, Fn t / (1 + t)) =
          ∫ t in (0 : ℝ)..1, Fn t / (1 + t) :=
        intervalIntegral.integral_add_adjacent_intervals
          ((hc'.mono hsub0c).intervalIntegrable_of_Icc hc_mem.1)
          ((hc'.mono hsubc1).intervalIntegrable_of_Icc hc_mem.2)
      have hneg : ∫ t in (0 : ℝ)..c, (-Fn t) / (1 + t) = -(∫ t in (0 : ℝ)..c, Fn t / (1 + t)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t _ => by ring
      linarith
    have hlb1 : A₁ * lamLo ^ n * c ^ 2 / 4 ≤ |gaussKuzminErr n c| := by
      rw [hc_int1]
      have hsub0c : Set.Icc (0 : ℝ) c ⊆ Set.Icc 0 1 := fun t ht => ⟨ht.1, le_trans ht.2 hc_mem.2⟩
      have hc' : ContinuousOn (fun t => (-Fn t) / (1 + t)) (Set.Icc 0 c) :=
        (hFn_c.mono hsub0c).neg.div
          (continuousOn_const.add continuousOn_id) (fun t ht => by linarith [ht.1])
      have hmono : ∫ t in (0 : ℝ)..c, A₁ * lamLo ^ n * (c - t) / 2 ≤ ∫ t in (0 : ℝ)..c, (-Fn t) / (1 + t) := by
        apply intervalIntegral.integral_mono_on hc_mem.1
          (((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div_const 2).intervalIntegrable_of_Icc hc_mem.1)
          (hc'.intervalIntegrable_of_Icc hc_mem.1)
        intro t ht
        have h1 : A₁ * lamLo ^ n * (c - t) ≤ -Fn t := by
          have := (hFn_diff t c ⟨ht.1, le_trans ht.2 hc_mem.2⟩ hc_mem ht.2).1
          linarith
        have h2 : 1 + t ≤ 2 := by linarith [ht.2, hc_mem.2]
        have hct_nn : 0 ≤ c - t := sub_nonneg.2 ht.2
        have hnum_nn : 0 ≤ A₁ * lamLo ^ n * (c - t) := by positivity
        exact div_le_div₀ (le_trans hnum_nn h1) h1 (by linarith [ht.1]) h2
      have heval : ∫ t in (0 : ℝ)..c, A₁ * lamLo ^ n * (c - t) / 2 = A₁ * lamLo ^ n * c ^ 2 / 4 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := (0 : ℝ)) (b := c)
          (f := fun t => -A₁ * lamLo ^ n * (c - t) ^ 2 / 4)
          (f' := fun t => A₁ * lamLo ^ n * (c - t) / 2)
          (fun t _ => by
            have hd1 : HasDerivAt (fun y : ℝ => c - y) (-1) t := by simpa using (hasDerivAt_id t).const_sub c
            have hd2 := ((hd1.pow 2).const_mul (-A₁ * lamLo ^ n)).div_const 4
            convert hd2 using 1
            ring)
          (((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div_const 2).intervalIntegrable_of_Icc hc_mem.1)
        rw [hftc]; ring
      linarith
    have hlb2 : A₁ * lamLo ^ n * (1 - c) ^ 2 / 4 ≤ |gaussKuzminErr n c| := by
      rw [hc_int2]
      have hsubc1 : Set.Icc c 1 ⊆ Set.Icc 0 1 := fun t ht => ⟨le_trans hc_mem.1 ht.1, ht.2⟩
      have hc' : ContinuousOn (fun t => Fn t / (1 + t)) (Set.Icc c 1) :=
        (hFn_c.mono hsubc1).div
          (continuousOn_const.add continuousOn_id) (fun t ht => by linarith [ht.1, hc_mem.1])
      have hmono : ∫ t in c..1, A₁ * lamLo ^ n * (t - c) / 2 ≤ ∫ t in c..1, Fn t / (1 + t) := by
        apply intervalIntegral.integral_mono_on hc_mem.2
          (((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div_const 2).intervalIntegrable_of_Icc hc_mem.2)
          (hc'.intervalIntegrable_of_Icc hc_mem.2)
        intro t ht
        have h1 : A₁ * lamLo ^ n * (t - c) ≤ Fn t := by
          have := (hFn_diff c t hc_mem ⟨le_trans hc_mem.1 ht.1, ht.2⟩ ht.1).1
          linarith
        have htc_nn : 0 ≤ t - c := sub_nonneg.2 ht.1
        have hnum_nn : 0 ≤ A₁ * lamLo ^ n * (t - c) := by positivity
        exact div_le_div₀ (le_trans hnum_nn h1) h1 (by linarith [ht.1, hc_mem.1]) (by linarith [ht.2])
      have heval : ∫ t in c..1, A₁ * lamLo ^ n * (t - c) / 2 = A₁ * lamLo ^ n * (1 - c) ^ 2 / 4 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := c) (b := 1)
          (f := fun t => A₁ * lamLo ^ n * (t - c) ^ 2 / 4)
          (f' := fun t => A₁ * lamLo ^ n * (t - c) / 2)
          (fun t _ => by
            have hd1 : HasDerivAt (fun y : ℝ => y - c) 1 t := by simpa using (hasDerivAt_id t).sub_const c
            have hd2 := ((hd1.pow 2).const_mul (A₁ * lamLo ^ n)).div_const 4
            convert hd2 using 1
            ring)
          (((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div_const 2).intervalIntegrable_of_Icc hc_mem.2)
        rw [hftc]; ring
      linarith
    rcases le_total c (1 / 2) with hc_le | hc_ge
    · have : (1 / 4 : ℝ) ≤ (1 - c) ^ 2 := by nlinarith
      nlinarith [show 0 ≤ A₁ * lamLo ^ n by positivity]
    · have : (1 / 4 : ℝ) ≤ c ^ 2 := by nlinarith
      nlinarith [show 0 ≤ A₁ * lamLo ^ n by positivity]
  ·
    intro x hx
    have hsub0x : Set.Icc (0 : ℝ) x ⊆ Set.Icc 0 1 := fun t ht => ⟨ht.1, le_trans ht.2 hx.2⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hrd t (hsub0x (by rw [Set.uIcc_of_le hx.1] at ht; exact ht)))
      ((hfn_c.mono hsub0x).intervalIntegrable_of_Icc hx.1)
    rw [hr0, sub_zero] at hftc
    rw [← hftc]
    have hfb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖gkwErrDensity n t‖ ≤ A₂ * lamHi ^ n := by
      intro t ht
      have hFn_abs : |Fn t| ≤ A₂ * lamHi ^ n := by
        rcases le_total t c with htc | hct
        · have h1 := (hFn_diff t c ht hc_mem htc).1
          have h2 := (hFn_diff t c ht hc_mem htc).2
          rw [abs_le]
          constructor <;> nlinarith [hc_mem.2, ht.1, show 0 ≤ A₁ * lamLo ^ n by positivity, show 0 ≤ A₂ * lamHi ^ n by positivity]
        · have h1 := (hFn_diff c t hc_mem ht hct).1
          have h2 := (hFn_diff c t hc_mem ht hct).2
          rw [abs_le]
          constructor <;> nlinarith [ht.2, hc_mem.1, show 0 ≤ A₁ * lamLo ^ n by positivity, show 0 ≤ A₂ * lamHi ^ n by positivity]
      have hrew : |gkwErrDensity n t| = |Fn t| / (1 + t) := by
        have h1 : |Fn t| = (1 + t) * |gkwErrDensity n t| := by
          dsimp [Fn]
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_pos (by linarith [ht.1])]
        rw [h1]; field_simp [(by linarith [ht.1] : 1 + t ≠ 0)]
      rw [Real.norm_eq_abs, hrew]
      exact le_trans (div_le_self (abs_nonneg _) (by linarith [ht.1])) hFn_abs
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := A₂ * lamHi ^ n)
      fun t ht => hfb t (by
        rw [Set.uIoc_of_le hx.1] at ht
        exact ⟨ht.1.le, le_trans ht.2 hx.2⟩)
    simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at hnorm
    nlinarith [hx.2, show 0 ≤ A₂ * lamHi ^ n by positivity]

end ErdosC83a
