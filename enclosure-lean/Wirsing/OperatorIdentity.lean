module

public import Wirsing.Defs

@[expose] public section

namespace ErdosC83a


lemma summable_inv_succ_sq : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
  have := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
  exact (this.comp_injective Nat.succ_injective).congr fun k => by simp [Nat.cast_succ]

lemma summable_inv_succ_cube : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 3) := by
  have := (Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num)
  exact (this.comp_injective Nat.succ_injective).congr fun k => by simp [Nat.cast_succ]

lemma wirsingOp_summable {h : ℝ → ℝ} (hc : ContinuousOn h (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun k : ℕ =>
      (x + 1) / ((x + (k : ℝ) + 1) ^ 3 * (x + (k : ℝ) + 2)) * h (1 / (x + (k : ℝ) + 1)) +
        ((k : ℝ) + 1) / (x + (k : ℝ) + 2) ^ 2 *
          ∫ t in (1 / (x + (k : ℝ) + 2))..(1 / (x + (k : ℝ) + 1)), h t) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine Summable.of_norm_bounded (g := fun k : ℕ => (3 * M) * (1 / ((k : ℝ) + 1) ^ 3))
    (summable_inv_succ_cube.mul_left (3 * M)) fun k => ?_
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hxk1 : (k : ℝ) + 1 ≤ x + (k : ℝ) + 1 := by linarith
  have hxk2 : (k : ℝ) + 1 ≤ x + (k : ℝ) + 2 := by linarith
  have hpt_mem : 1 / (x + (k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
  have hlo_mem : 1 / (x + (k : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
  have hle_ab : 1 / (x + (k : ℝ) + 2) ≤ 1 / (x + (k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h1 : ‖(x + 1) / ((x + (k : ℝ) + 1) ^ 3 * (x + (k : ℝ) + 2)) * h (1 / (x + (k : ℝ) + 1))‖ ≤
      2 * M * (1 / ((k : ℝ) + 1) ^ 3) := by
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    have hbh : ‖h (1 / (x + (k : ℝ) + 1))‖ ≤ M := hM _ hpt_mem
    have hcoeff : (x + 1) / ((x + (k : ℝ) + 1) ^ 3 * (x + (k : ℝ) + 2)) ≤ 2 / ((k : ℝ) + 1) ^ 3 := by
      have hden : ((k : ℝ) + 1) ^ 3 ≤ (x + (k : ℝ) + 1) ^ 3 * (x + (k : ℝ) + 2) := by
        have h3 : ((k : ℝ) + 1) ^ 3 ≤ (x + (k : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) hxk1 3
        nlinarith [pow_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) 3]
      exact div_le_div₀ (by positivity) (by linarith) (by positivity) hden
    have hmul := mul_le_mul hcoeff hbh (norm_nonneg _) (by positivity)
    have hrew : 2 / ((k : ℝ) + 1) ^ 3 * M = 2 * M * (1 / ((k : ℝ) + 1) ^ 3) := by ring
    linarith
  have h2 : ‖((k : ℝ) + 1) / (x + (k : ℝ) + 2) ^ 2 *
      ∫ t in (1 / (x + (k : ℝ) + 2))..(1 / (x + (k : ℝ) + 1)), h t‖ ≤
      M * (1 / ((k : ℝ) + 1) ^ 3) := by
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    have hint_le : ‖∫ t in (1 / (x + (k : ℝ) + 2))..(1 / (x + (k : ℝ) + 1)), h t‖ ≤
        M * (1 / (x + (k : ℝ) + 1) - 1 / (x + (k : ℝ) + 2)) := by
      have hsub : Set.uIoc (1 / (x + (k : ℝ) + 2)) (1 / (x + (k : ℝ) + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le hle_ab]
        intro t ht; exact ⟨le_trans hlo_mem.1 ht.1.le, le_trans ht.2 hpt_mem.2⟩
      have := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun t ht => hM t (hsub ht)
      rwa [abs_of_nonneg (sub_nonneg.2 hle_ab)] at this
    have hdiff : 1 / (x + (k : ℝ) + 1) - 1 / (x + (k : ℝ) + 2) =
        1 / ((x + (k : ℝ) + 1) * (x + (k : ℝ) + 2)) := by
      field_simp [(by linarith : x + (k : ℝ) + 1 ≠ 0), (by linarith : x + (k : ℝ) + 2 ≠ 0)]; ring
    rw [hdiff] at hint_le
    have hprod : ((k : ℝ) + 1) / (x + (k : ℝ) + 2) ^ 2 *
        (M * (1 / ((x + (k : ℝ) + 1) * (x + (k : ℝ) + 2)))) ≤ M * (1 / ((k : ℝ) + 1) ^ 3) := by
      have hden : ((k : ℝ) + 1) ^ 4 ≤ (x + (k : ℝ) + 2) ^ 2 * ((x + (k : ℝ) + 1) * (x + (k : ℝ) + 2)) := by
        have h1' : ((k : ℝ) + 1) ^ 2 ≤ (x + (k : ℝ) + 2) ^ 2 := by nlinarith
        have h2' : ((k : ℝ) + 1) ^ 2 ≤ (x + (k : ℝ) + 1) * (x + (k : ℝ) + 2) := by nlinarith
        nlinarith [sq_nonneg ((k : ℝ) + 1)]
      have hfrac : ((k : ℝ) + 1) / ((x + (k : ℝ) + 2) ^ 2 * ((x + (k : ℝ) + 1) * (x + (k : ℝ) + 2))) ≤
          1 / ((k : ℝ) + 1) ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hden]
      have hrew : ((k : ℝ) + 1) / (x + (k : ℝ) + 2) ^ 2 *
          (M * (1 / ((x + (k : ℝ) + 1) * (x + (k : ℝ) + 2)))) =
          M * (((k : ℝ) + 1) / ((x + (k : ℝ) + 2) ^ 2 * ((x + (k : ℝ) + 1) * (x + (k : ℝ) + 2)))) := by
        field_simp [(by linarith : x + (k : ℝ) + 1 ≠ 0), (by linarith : x + (k : ℝ) + 2 ≠ 0)]
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hfrac hM0
    exact le_trans (mul_le_mul_of_nonneg_left hint_le (by positivity)) hprod
  exact le_trans (norm_add_le _ _) (by linarith)

lemma wirsingOp_mono {h₁ h₂ : ℝ → ℝ}
    (hc₁ : ContinuousOn h₁ (Set.Icc 0 1)) (hc₂ : ContinuousOn h₂ (Set.Icc 0 1))
    (hle : ∀ x ∈ Set.Icc (0 : ℝ) 1, h₁ x ≤ h₂ x)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    wirsingOp h₁ x ≤ wirsingOp h₂ x := by
  unfold wirsingOp
  apply (wirsingOp_summable hc₁ hx).tsum_le_tsum _ (wirsingOp_summable hc₂ hx)
  intro k
  have hx0 : 0 ≤ x := hx.1
  have hle_ab : 1 / (x + (k : ℝ) + 2) ≤ 1 / (x + (k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hpt : 1 / (x + (k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
  have hsub : Set.Icc (1 / (x + (k : ℝ) + 2)) (1 / (x + (k : ℝ) + 1)) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun t ht => ⟨le_trans (by positivity) ht.1, le_trans ht.2 hpt.2⟩
  have h1 : (x + 1) / ((x + (k : ℝ) + 1) ^ 3 * (x + (k : ℝ) + 2)) * h₁ (1 / (x + (k : ℝ) + 1)) ≤
      (x + 1) / ((x + (k : ℝ) + 1) ^ 3 * (x + (k : ℝ) + 2)) * h₂ (1 / (x + (k : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left (hle _ hpt) (by positivity)
  have h2 : ((k : ℝ) + 1) / (x + (k : ℝ) + 2) ^ 2 *
        ∫ t in (1 / (x + (k : ℝ) + 2))..(1 / (x + (k : ℝ) + 1)), h₁ t ≤
      ((k : ℝ) + 1) / (x + (k : ℝ) + 2) ^ 2 *
        ∫ t in (1 / (x + (k : ℝ) + 2))..(1 / (x + (k : ℝ) + 1)), h₂ t := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply intervalIntegral.integral_mono_on hle_ab
      ((hc₁.mono hsub).intervalIntegrable_of_Icc hle_ab)
      ((hc₂.mono hsub).intervalIntegrable_of_Icc hle_ab)
    intro t ht; exact hle t (hsub ht)
  linarith

lemma wirsingOp_const_mul {h : ℝ → ℝ} (c : ℝ) (x : ℝ) :
    wirsingOp (fun t => c * h t) x = c * wirsingOp h x := by
  unfold wirsingOp
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [intervalIntegral.integral_const_mul]
  ring

lemma wirsingOp_nonneg {h : ℝ → ℝ} (hc : ContinuousOn h (Set.Icc 0 1))
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ wirsingOp h x := by
  have h0 : wirsingOp (fun _ => 0) x = 0 := by
    unfold wirsingOp; simp
  rw [← h0]
  exact wirsingOp_mono continuousOn_const hc hnn hx

theorem collatz_wielandt_eigenvalue {φ h : ℝ → ℝ} {lamLo lamHi lam : ℝ}
    (hφc : ContinuousOn φ (Set.Icc 0 1))
    (hφpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < φ x)
    (hφ_lo : ∀ x ∈ Set.Icc (0 : ℝ) 1, lamLo * φ x ≤ wirsingOp φ x)
    (hφ_hi : ∀ x ∈ Set.Icc (0 : ℝ) 1, wirsingOp φ x ≤ lamHi * φ x)
    (hhc : ContinuousOn h (Set.Icc 0 1))
    (hhnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hhpos : ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, 0 < h x₀)
    (heig : ∀ x ∈ Set.Icc (0 : ℝ) 1, wirsingOp h x = lam * h x) :
    lamLo ≤ lam ∧ lam ≤ lamHi := by
  have hquot_cont : ContinuousOn (fun x => h x / φ x) (Set.Icc 0 1) :=
    hhc.div hφc (fun x hx => (hφpos x hx).ne')
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hquot_cont
  set M : ℝ := h xmax / φ xmax
  obtain ⟨x₀, hx₀_mem, hx₀_pos⟩ := hhpos
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos hx₀_pos (hφpos x₀ hx₀_mem)) (hxmax hx₀_mem)
  have hle_M : ∀ x ∈ Set.Icc (0 : ℝ) 1, h x ≤ M * φ x := by
    intro x hx
    exact (div_le_iff₀ (hφpos x hx)).1 (hxmax hx)
  have hU_hi : lam * h xmax ≤ lamHi * (M * φ xmax) := by
    calc lam * h xmax = wirsingOp h xmax := (heig xmax hxmax_mem).symm
      _ ≤ wirsingOp (fun t => M * φ t) xmax :=
          wirsingOp_mono hhc (continuousOn_const.mul hφc) hle_M hxmax_mem
      _ = M * wirsingOp φ xmax := wirsingOp_const_mul M xmax
      _ ≤ M * (lamHi * φ xmax) := mul_le_mul_of_nonneg_left (hφ_hi xmax hxmax_mem) hM_pos.le
      _ = lamHi * (M * φ xmax) := by ring
  have hMφ_eq : M * φ xmax = h xmax := div_mul_cancel₀ _ (hφpos xmax hxmax_mem).ne'
  have hxmax_pos : 0 < h xmax := by
    rw [← hMφ_eq]; exact mul_pos hM_pos (hφpos xmax hxmax_mem)
  have hlam_le : lam ≤ lamHi := by
    rw [hMφ_eq] at hU_hi
    exact le_of_mul_le_mul_right hU_hi hxmax_pos
  have hU_int_pos : ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc 0 1) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x) →
      (∃ t₀ ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < g t₀) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < wirsingOp g x := by
    intro g hgc hgnn ⟨t₀, ht₀, hgt₀⟩ x hx
    have hx0 : 0 ≤ x := hx.1
    have hcont_at : ContinuousAt g t₀ := hgc.continuousAt (Icc_mem_nhds ht₀.1 (by linarith [ht₀.2]))
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.1 hcont_at (g t₀ / 2) (by linarith)
    set ε := min δ (min (t₀ / 2) ((1 / 2 - t₀) / 2))
    have hεpos : 0 < ε := lt_min hδpos (lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2]))
    have ht₀_lt : t₀ < 1 / (x + 1) := by
      have : (1 : ℝ) / 2 ≤ 1 / (x + 1) := one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith [hx.2])
      linarith [ht₀.2]
    have hinv_gt : x + 1 < 1 / t₀ := (lt_div_iff₀ ht₀.1).2 (by
      have := (lt_div_iff₀ (by linarith [hx.1] : 0 < x + 1)).1 ht₀_lt; linarith)
    set k : ℕ := Nat.floor (1 / t₀ - (x + 1))
    have hk_le : (k : ℝ) ≤ 1 / t₀ - (x + 1) := Nat.floor_le (by linarith)
    have hk_gt : 1 / t₀ - (x + 1) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlow : 1 / (x + (k : ℝ) + 2) < t₀ := by
      rw [div_lt_iff₀ (by linarith [hx.1])]
      have := (div_lt_iff₀ ht₀.1).1 (by linarith : 1 / t₀ < x + (k : ℝ) + 2)
      linarith
    have hhigh : t₀ ≤ 1 / (x + (k : ℝ) + 1) := by
      rw [le_div_iff₀ (by linarith [hx.1])]
      have := (le_div_iff₀ ht₀.1).1 (by linarith : x + (k : ℝ) + 1 ≤ 1 / t₀)
      linarith
    set a₁ := max (1 / (x + (k : ℝ) + 2)) (t₀ - ε / 2)
    have ha₁_lt : a₁ < t₀ := max_lt hlow (by linarith)
    have ha₁_ge : 1 / (x + (k : ℝ) + 2) ≤ a₁ := le_max_left _ _
    have hint_pos : 0 < ∫ t in (1 / (x + (k : ℝ) + 2))..(1 / (x + (k : ℝ) + 1)), g t := by
      have hsub : Set.Icc (1 / (x + (k : ℝ) + 2)) (1 / (x + (k : ℝ) + 1)) ⊆ Set.Icc (0 : ℝ) 1 :=
        fun t ht => ⟨le_trans (by positivity) ht.1, le_trans ht.2 ((div_le_one (by linarith [hx.1])).2 (by linarith [hx.1]))⟩
      have hint_all : IntervalIntegrable g MeasureTheory.volume (1 / (x + (k : ℝ) + 2)) (1 / (x + (k : ℝ) + 1)) :=
        (hgc.mono hsub).intervalIntegrable_of_Icc (le_trans ha₁_ge (le_trans ha₁_lt.le hhigh))
      have hge_sub : ∫ t in a₁..t₀, g t ≤ ∫ t in (1 / (x + (k : ℝ) + 2))..(1 / (x + (k : ℝ) + 1)), g t := by
        have h1 : ∫ t in (1 / (x + (k : ℝ) + 2))..a₁, g t ≥ 0 :=
          intervalIntegral.integral_nonneg ha₁_ge fun t ht => hgnn t (hsub ⟨ht.1, le_trans ht.2 (le_trans ha₁_lt.le hhigh)⟩)
        have h2 : ∫ t in t₀..(1 / (x + (k : ℝ) + 1)), g t ≥ 0 :=
          intervalIntegral.integral_nonneg hhigh fun t ht => hgnn t (hsub ⟨le_trans (le_trans ha₁_ge ha₁_lt.le) ht.1, ht.2⟩)
        have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
          (hint_all.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (Set.mem_uIcc_of_le ha₁_ge (le_trans ha₁_lt.le hhigh))))
          (hint_all.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ha₁_ge (le_trans ha₁_lt.le hhigh)) (Set.mem_uIcc_of_le (le_trans ha₁_ge ha₁_lt.le) hhigh)))
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
          (hint_all.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (Set.mem_uIcc_of_le (le_trans ha₁_ge ha₁_lt.le) hhigh)))
          (hint_all.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (le_trans ha₁_ge ha₁_lt.le) hhigh) (Set.right_mem_uIcc)))
        linarith
      have hge_c : (t₀ - a₁) * (g t₀ / 2) ≤ ∫ t in a₁..t₀, g t := by
        have hmono : ∫ _ in a₁..t₀, (g t₀ / 2) ≤ ∫ t in a₁..t₀, g t := by
          apply intervalIntegral.integral_mono_on ha₁_lt.le intervalIntegrable_const
            (hint_all.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ha₁_ge (le_trans ha₁_lt.le hhigh)) (Set.mem_uIcc_of_le (le_trans ha₁_ge ha₁_lt.le) hhigh)))
          intro t ht
          have hdist : dist t t₀ < δ := by
            rw [Real.dist_eq, abs_lt]
            have : t₀ - ε / 2 ≤ a₁ := le_max_right _ _
            have hεle : ε ≤ δ := min_le_left _ _
            constructor <;> linarith [ht.1, ht.2]
          have hclose := hδ hdist
          rw [Real.dist_eq, abs_lt] at hclose
          linarith
        simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
        linarith
      linarith [mul_pos (sub_pos.2 ha₁_lt) (by linarith : 0 < g t₀ / 2)]
    unfold wirsingOp
    have hnn_term : ∀ j : ℕ, 0 ≤
        (x + 1) / ((x + (j : ℝ) + 1) ^ 3 * (x + (j : ℝ) + 2)) * g (1 / (x + (j : ℝ) + 1)) +
          ((j : ℝ) + 1) / (x + (j : ℝ) + 2) ^ 2 *
            ∫ t in (1 / (x + (j : ℝ) + 2))..(1 / (x + (j : ℝ) + 1)), g t := by
      intro j
      have hj_le : 1 / (x + (j : ℝ) + 2) ≤ 1 / (x + (j : ℝ) + 1) :=
        one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith [hx.1])
      have hj_pt : 1 / (x + (j : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by linarith [hx.1])).2 (by linarith [hx.1])⟩
      have h1 : 0 ≤ (x + 1) / ((x + (j : ℝ) + 1) ^ 3 * (x + (j : ℝ) + 2)) * g (1 / (x + (j : ℝ) + 1)) :=
        mul_nonneg (by positivity) (hgnn _ hj_pt)
      have h2 : 0 ≤ ((j : ℝ) + 1) / (x + (j : ℝ) + 2) ^ 2 *
          ∫ t in (1 / (x + (j : ℝ) + 2))..(1 / (x + (j : ℝ) + 1)), g t :=
        mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hj_le fun t ht =>
          hgnn t ⟨le_trans (by positivity) ht.1, le_trans ht.2 hj_pt.2⟩)
      linarith
    have hk_pos : 0 < (x + 1) / ((x + (k : ℝ) + 1) ^ 3 * (x + (k : ℝ) + 2)) * g (1 / (x + (k : ℝ) + 1)) +
        ((k : ℝ) + 1) / (x + (k : ℝ) + 2) ^ 2 *
          ∫ t in (1 / (x + (k : ℝ) + 2))..(1 / (x + (k : ℝ) + 1)), g t := by
      have h1 : 0 ≤ (x + 1) / ((x + (k : ℝ) + 1) ^ 3 * (x + (k : ℝ) + 2)) * g (1 / (x + (k : ℝ) + 1)) :=
        mul_nonneg (by positivity) (hgnn _ ⟨by positivity, (div_le_one (by linarith [hx.1])).2 (by linarith [hx.1])⟩)
      have h2 : 0 < ((k : ℝ) + 1) / (x + (k : ℝ) + 2) ^ 2 *
          ∫ t in (1 / (x + (k : ℝ) + 2))..(1 / (x + (k : ℝ) + 1)), g t :=
        mul_pos (by positivity) hint_pos
      linarith
    exact lt_of_lt_of_le hk_pos ((wirsingOp_summable hgc hx).le_tsum k (fun j _ => hnn_term j))
  have hex_in_half : ∃ t₁ ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < h t₁ := by
    by_cases hx0_lt : x₀ < 1 / 2
    ·
      have hmem : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin x₀ (Set.Icc 0 1) := self_mem_nhdsWithin
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hhc x₀ hx₀_mem) (h x₀ / 2) (by linarith)
      set t₁ := if x₀ = 0 then min (δ / 2) (1 / 4) else x₀
      refine ⟨t₁, ?_, ?_⟩
      · dsimp [t₁]; split_ifs with h0
        · exact ⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
        · exact ⟨lt_of_le_of_ne hx₀_mem.1 (Ne.symm h0), hx0_lt⟩
      · dsimp [t₁]; split_ifs with h0
        · have ht1_mem : min (δ / 2) (1 / 4) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_min (by linarith) (by norm_num), le_trans (min_le_right _ _) (by norm_num)⟩
          have hdist : dist (min (δ / 2) (1 / 4)) x₀ < δ := by
            rw [h0, Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) (by norm_num))]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have hc := hδ ht1_mem hdist
          rw [Real.dist_eq, abs_lt] at hc; linarith
        · exact hx₀_pos
    ·
      have hx0_ge : 1 / 2 ≤ x₀ := not_lt.1 hx0_lt
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hhc x₀ hx₀_mem) (h x₀ / 2) (by linarith)
      set a₂ := max (1 / 2 : ℝ) (x₀ - δ / 2)
      set b₂ := min (1 : ℝ) (x₀ + δ / 2)
      have hab : a₂ < b₂ := by
        dsimp [a₂, b₂]
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith [hx₀_mem.2], by linarith⟩⟩
      have hsub2 : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
      have hint_half : 0 < ∫ t in (1 / 2 : ℝ)..1, h t := by
        have hi : IntervalIntegrable h MeasureTheory.volume (1 / 2 : ℝ) 1 :=
          (hhc.mono hsub2).intervalIntegrable_of_Icc (by norm_num)
        have ha_ge : (1 / 2 : ℝ) ≤ a₂ := le_max_left _ _
        have hb_le : b₂ ≤ 1 := min_le_left _ _
        have h1 : 0 ≤ ∫ t in (1 / 2 : ℝ)..a₂, h t :=
          intervalIntegral.integral_nonneg ha_ge fun t ht => hhnn t (hsub2 ⟨ht.1, le_trans ht.2 (le_trans hab.le hb_le)⟩)
        have h2 : 0 ≤ ∫ t in b₂..1, h t :=
          intervalIntegral.integral_nonneg hb_le fun t ht => hhnn t (hsub2 ⟨le_trans ha_ge (le_trans hab.le ht.1), ht.2⟩)
        have hsp1 := intervalIntegral.integral_add_adjacent_intervals
          (hi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le ha_ge (le_trans hab.le hb_le))))
          (hi.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ha_ge (le_trans hab.le hb_le)) (Set.mem_uIcc_of_le (le_trans ha_ge hab.le) hb_le)))
        have hsp2 := intervalIntegral.integral_add_adjacent_intervals
          (hi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le (le_trans ha_ge hab.le) hb_le)))
          (hi.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (le_trans ha_ge hab.le) hb_le) Set.right_mem_uIcc))
        have hmid : (b₂ - a₂) * (h x₀ / 2) ≤ ∫ t in a₂..b₂, h t := by
          have hm : ∫ _ in a₂..b₂, (h x₀ / 2) ≤ ∫ t in a₂..b₂, h t := by
            apply intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
              (hi.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ha_ge (le_trans hab.le hb_le)) (Set.mem_uIcc_of_le (le_trans ha_ge hab.le) hb_le)))
            intro t ht
            have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := hsub2 ⟨le_trans ha_ge ht.1, le_trans ht.2 hb_le⟩
            have hdist : dist t x₀ < δ := by
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [ht.1, le_max_right (1 / 2 : ℝ) (x₀ - δ / 2)],
                     by linarith [ht.2, min_le_right (1 : ℝ) (x₀ + δ / 2)]⟩
            have hc := hδ ht_mem hdist
            rw [Real.dist_eq, abs_lt] at hc; linarith
          simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
          linarith
        linarith [mul_pos (sub_pos.2 hab) (by linarith : 0 < h x₀ / 2)]
      have hU0_pos : 0 < wirsingOp h 0 := by
        unfold wirsingOp
        have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        have hnn_term : ∀ j : ℕ, 0 ≤
            ((0 : ℝ) + 1) / (((0 : ℝ) + (j : ℝ) + 1) ^ 3 * ((0 : ℝ) + (j : ℝ) + 2)) * h (1 / ((0 : ℝ) + (j : ℝ) + 1)) +
              ((j : ℝ) + 1) / ((0 : ℝ) + (j : ℝ) + 2) ^ 2 *
                ∫ t in (1 / ((0 : ℝ) + (j : ℝ) + 2))..(1 / ((0 : ℝ) + (j : ℝ) + 1)), h t := by
          intro j
          have hj_le : 1 / ((0 : ℝ) + (j : ℝ) + 2) ≤ 1 / ((0 : ℝ) + (j : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          have hj_pt : 1 / ((0 : ℝ) + (j : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
          have h1 : 0 ≤ ((0 : ℝ) + 1) / (((0 : ℝ) + (j : ℝ) + 1) ^ 3 * ((0 : ℝ) + (j : ℝ) + 2)) * h (1 / ((0 : ℝ) + (j : ℝ) + 1)) :=
            mul_nonneg (by positivity) (hhnn _ hj_pt)
          have h2 : 0 ≤ ((j : ℝ) + 1) / ((0 : ℝ) + (j : ℝ) + 2) ^ 2 *
              ∫ t in (1 / ((0 : ℝ) + (j : ℝ) + 2))..(1 / ((0 : ℝ) + (j : ℝ) + 1)), h t :=
            mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hj_le fun t ht =>
              hhnn t ⟨le_trans (by positivity) ht.1, le_trans ht.2 hj_pt.2⟩)
          linarith
        have h0_pos : 0 < ((0 : ℝ) + 1) / (((0 : ℝ) + (0 : ℕ) + 1) ^ 3 * ((0 : ℝ) + (0 : ℕ) + 2)) *
              h (1 / ((0 : ℝ) + (0 : ℕ) + 1)) +
            (((0 : ℕ) : ℝ) + 1) / ((0 : ℝ) + (0 : ℕ) + 2) ^ 2 *
              ∫ t in (1 / ((0 : ℝ) + (0 : ℕ) + 2))..(1 / ((0 : ℝ) + (0 : ℕ) + 1)), h t := by
          have h1 : 0 ≤ (1 / 2 : ℝ) * h 1 := mul_nonneg (by norm_num) (hhnn 1 ⟨zero_le_one, le_rfl⟩)
          have h2 : 0 < (1 / 4 : ℝ) * ∫ t in (1 / 2 : ℝ)..1, h t := mul_pos (by norm_num) hint_half
          norm_num at *
          linarith
        exact lt_of_lt_of_le h0_pos ((wirsingOp_summable hhc h0_mem).le_tsum 0 (fun j _ => hnn_term j))
      have hlam_h0 : 0 < lam * h 0 := by rw [← heig 0 ⟨le_rfl, zero_le_one⟩]; exact hU0_pos
      have hh0_pos : 0 < h 0 := by
        rcases eq_or_lt_of_le (hhnn 0 ⟨le_rfl, zero_le_one⟩) with h0 | h0
        · rw [← h0, mul_zero] at hlam_h0; exact absurd hlam_h0 (lt_irrefl 0)
        · exact h0
      obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.continuousWithinAt_iff.1 (hhc 0 ⟨le_rfl, zero_le_one⟩) (h 0 / 2) (by linarith)
      refine ⟨min (δ₀ / 2) (1 / 4), ⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, ?_⟩
      have htm : min (δ₀ / 2) (1 / 4) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_min (by linarith) (by norm_num), le_trans (min_le_right _ _) (by norm_num)⟩
      have hd : dist (min (δ₀ / 2) (1 / 4)) 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) (by norm_num))]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hc := hδ₀ htm hd
      rw [Real.dist_eq, abs_lt] at hc; linarith
  have hh_all_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < h x := by
    intro x hx
    have hUx := hU_int_pos h hhc hhnn hex_in_half x hx
    rw [heig x hx] at hUx
    rcases eq_or_lt_of_le (hhnn x hx) with h0 | h0
    · rw [← h0, mul_zero] at hUx; exact absurd hUx (lt_irrefl 0)
    · exact h0
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hquot_cont
  set m : ℝ := h xmin / φ xmin
  have hm_pos : 0 < m := div_pos (hh_all_pos xmin hxmin_mem) (hφpos xmin hxmin_mem)
  have hge_m : ∀ x ∈ Set.Icc (0 : ℝ) 1, m * φ x ≤ h x := by
    intro x hx
    exact (le_div_iff₀ (hφpos x hx)).1 (hxmin hx)
  have hU_lo : lamLo * (m * φ xmin) ≤ lam * h xmin := by
    calc lamLo * (m * φ xmin) = m * (lamLo * φ xmin) := by ring
      _ ≤ m * wirsingOp φ xmin := mul_le_mul_of_nonneg_left (hφ_lo xmin hxmin_mem) hm_pos.le
      _ = wirsingOp (fun t => m * φ t) xmin := (wirsingOp_const_mul m xmin).symm
      _ ≤ wirsingOp h xmin := wirsingOp_mono (continuousOn_const.mul hφc) hhc hge_m hxmin_mem
      _ = lam * h xmin := heig xmin hxmin_mem
  have hmφ_eq : m * φ xmin = h xmin := div_mul_cancel₀ _ (hφpos xmin hxmin_mem).ne'
  rw [hmφ_eq] at hU_lo
  exact ⟨le_of_mul_le_mul_right hU_lo (hh_all_pos xmin hxmin_mem), hlam_le⟩

end ErdosC83a
