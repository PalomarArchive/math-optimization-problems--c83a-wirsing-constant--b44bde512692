module

public import Wirsing.PoleAnalytic

@[expose] public section

namespace ErdosC83a


noncomputable def bernPolyR (n : ℕ) (u : ℝ) : ℝ :=
  Polynomial.aeval u (Polynomial.bernoulli n)

noncomputable def bernNumR (n : ℕ) : ℝ :=
  (bernoulli n : ℝ)

lemma bernPolyR_zero (u : ℝ) : bernPolyR 0 u = 1 := by
  simp [bernPolyR, Polynomial.bernoulli_zero]

lemma bernPolyR_one (u : ℝ) : bernPolyR 1 u = u - 1 / 2 := by
  unfold bernPolyR
  rw [Polynomial.bernoulli_one]
  simp [sub_eq_add_neg]

lemma bernPolyR_eval_zero (n : ℕ) : bernPolyR n 0 = bernNumR n := by
  unfold bernPolyR bernNumR
  have h := Polynomial.aeval_algebraMap_apply (A := ℚ) (B := ℝ) (x := (0 : ℚ)) (p := Polynomial.bernoulli n)
  simp only [map_zero, Polynomial.coe_aeval_eq_eval, Polynomial.bernoulli_eval_zero, eq_ratCast] at h
  exact h

lemma bernPolyR_eval_one {n : ℕ} (hn : 2 ≤ n) : bernPolyR n 1 = bernNumR n := by
  unfold bernPolyR bernNumR
  have h := Polynomial.aeval_algebraMap_apply (A := ℚ) (B := ℝ) (x := (1 : ℚ)) (p := Polynomial.bernoulli n)
  have h1 : (Polynomial.bernoulli n).eval 1 = bernoulli n := by
    rw [Polynomial.bernoulli_eval_one, bernoulli'_eq_bernoulli]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp [show k + k = 2 * k by omega, pow_mul]
    · have hodd := bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)
      simp [hodd]
  simp only [map_one, Polynomial.coe_aeval_eq_eval, h1, eq_ratCast] at h
  exact h

lemma bernNumR_odd_eq_zero {k : ℕ} (hk : 1 ≤ k) : bernNumR (2 * k + 1) = 0 := by
  unfold bernNumR
  have h : bernoulli (2 * k + 1) = 0 := bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)
  simp [h]

lemma hasDerivAt_bernPolyR (n : ℕ) (u : ℝ) :
    HasDerivAt (bernPolyR (n + 1)) (((n : ℝ) + 1) * bernPolyR n u) u := by
  unfold bernPolyR
  have hd := Polynomial.hasDerivAt_aeval (q := Polynomial.bernoulli (n + 1)) (x := u)
  rw [Polynomial.derivative_bernoulli] at hd
  simpa [map_mul, map_natCast, Nat.cast_add, Nat.cast_one] using hd

lemma continuous_bernPolyR (n : ℕ) : Continuous (bernPolyR n) := by
  cases n with
  | zero =>
      have : bernPolyR 0 = fun _ => 1 := funext bernPolyR_zero
      rw [this]; exact continuous_const
  | succ k =>
      exact continuous_iff_continuousAt.2 fun u => (hasDerivAt_bernPolyR k u).continuousAt

noncomputable def bernTriangleBound (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ((Nat.choose n j : ℕ) : ℝ) * |(bernoulli j : ℝ)|

lemma abs_bernPolyR_le_triangle (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |bernPolyR n u| ≤ bernTriangleBound n := by
  unfold bernPolyR bernTriangleBound
  rw [Polynomial.bernoulli_def]
  simp only [map_sum, map_mul, map_natCast, Polynomial.aeval_monomial, eq_ratCast]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hrefl :
      ∑ j ∈ Finset.range (n + 1), ((Nat.choose n j : ℕ) : ℝ) * |(bernoulli (n - j) : ℝ)| =
      ∑ j ∈ Finset.range (n + 1), ((Nat.choose n j : ℕ) : ℝ) * |(bernoulli j : ℝ)| := by
    refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
    · intro j1 h1 j2 h2 heq; simp only [Finset.mem_range] at h1 h2; omega
    · intro k hk; simp only [Finset.mem_range] at hk; exact ⟨n - k, Finset.mem_range.2 (by omega), by omega⟩
    · intro j hj; simp only [Finset.mem_range] at hj; rw [Nat.choose_symm (by omega)]
  rw [← hrefl]
  apply Finset.sum_le_sum
  intro j _
  have hu_abs : |u| = u := abs_of_nonneg hu.1
  have hpow : u ^ j ≤ 1 := pow_le_one₀ hu.1 hu.2
  have hnn : 0 ≤ ((Nat.choose n j : ℕ) : ℝ) * |(bernoulli (n - j) : ℝ)| := by positivity
  simp only [abs_mul, abs_pow, Nat.abs_cast, hu_abs]
  nlinarith

noncomputable def powDeriv (s m : ℕ) (a u : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * ((Nat.ascFactorial s m : ℕ) : ℝ) / (a + u) ^ (s + m)

lemma hasDerivAt_powDeriv {s : ℕ} (hs : 1 ≤ s) (m : ℕ) {a u : ℝ} (hau : 0 < a + u) :
    HasDerivAt (powDeriv s m a) (powDeriv s (m + 1) a u) u := by
  unfold powDeriv
  have hlin : HasDerivAt (fun y : ℝ => a + y) 1 u := by simpa using (hasDerivAt_id u).const_add a
  have hinv := (hlin.pow (s + m)).inv (pow_ne_zero _ hau.ne')
  have hcm := hinv.const_mul ((-1 : ℝ) ^ m * ((Nat.ascFactorial s m : ℕ) : ℝ))
  convert hcm using 1
  · ext y; simp [div_eq_mul_inv]
  · have hasc : (Nat.ascFactorial s (m + 1) : ℕ) = (s + m) * Nat.ascFactorial s m :=
      Nat.ascFactorial_succ
    have hascR : ((Nat.ascFactorial s (m + 1) : ℕ) : ℝ) =
        ((s : ℝ) + (m : ℝ)) * ((Nat.ascFactorial s m : ℕ) : ℝ) := by
      rw [hasc]; push_cast; ring
    have hpow2 : ((a + u) ^ (s + m)) ^ 2 = (a + u) ^ (s + m - 1) * (a + u) ^ (s + (m + 1)) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have h1 : (a + u) ^ (s + (m + 1)) ≠ 0 := pow_ne_zero _ hau.ne'
    have h2 : (a + u) ^ (s + m - 1) ≠ 0 := pow_ne_zero _ hau.ne'
    have hsm : ((s + m : ℕ) : ℝ) = (s : ℝ) + (m : ℝ) := by push_cast; rfl
    simp only [Pi.pow_apply, mul_one]
    rw [hascR, pow_succ (-1 : ℝ), hpow2, hsm, ← mul_div_assoc]
    rw [div_eq_div_iff h1 (mul_ne_zero h2 h1)]
    ring

lemma continuousOn_powDeriv {s : ℕ} (hs : 1 ≤ s) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (powDeriv s m a) (Set.Icc 0 1) := by
  intro u hu
  exact (hasDerivAt_powDeriv hs m (by linarith [hu.1])).continuousAt.continuousWithinAt

lemma em_step_ibp {s : ℕ} (hs : 1 ≤ s) (k : ℕ) {a : ℝ} (ha : 0 < a) (hk : 1 ≤ k) :
    -(∫ u in (0 : ℝ)..1, (bernPolyR (2 * k) u / (Nat.factorial (2 * k) : ℝ)) * powDeriv s (2 * k) a u) =
      (bernNumR (2 * k + 2) / (Nat.factorial (2 * k + 2) : ℝ)) *
          (powDeriv s (2 * k + 1) a 1 - powDeriv s (2 * k + 1) a 0) -
        ∫ u in (0 : ℝ)..1,
          (bernPolyR (2 * k + 2) u / (Nat.factorial (2 * k + 2) : ℝ)) * powDeriv s (2 * k + 2) a u := by
  have hstep1 :
      ∫ u in (0 : ℝ)..1, (bernPolyR (2 * k) u / (Nat.factorial (2 * k) : ℝ)) * powDeriv s (2 * k) a u =
        -(∫ u in (0 : ℝ)..1, (bernPolyR (2 * k + 1) u / (Nat.factorial (2 * k + 1) : ℝ)) * powDeriv s (2 * k + 1) a u) := by
    have hprod : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun t => (bernPolyR (2 * k + 1) t / (Nat.factorial (2 * k + 1) : ℝ)) * powDeriv s (2 * k) a t)
          ((bernPolyR (2 * k) u / (Nat.factorial (2 * k) : ℝ)) * powDeriv s (2 * k) a u +
            (bernPolyR (2 * k + 1) u / (Nat.factorial (2 * k + 1) : ℝ)) * powDeriv s (2 * k + 1) a u) u := by
      intro u hu
      have hd1 := (hasDerivAt_bernPolyR (2 * k) u).div_const (Nat.factorial (2 * k + 1) : ℝ)
      have hd2 := hasDerivAt_powDeriv hs (2 * k) (a := a) (u := u) (by linarith [ha, hu.1])
      have hfac : (Nat.factorial (2 * k + 1) : ℝ) = ((2 * k : ℝ) + 1) * (Nat.factorial (2 * k) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne1 : ((2 * k : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : (Nat.factorial (2 * k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hd1' : HasDerivAt (fun t => bernPolyR (2 * k + 1) t / (Nat.factorial (2 * k + 1) : ℝ))
          (bernPolyR (2 * k) u / (Nat.factorial (2 * k) : ℝ)) u := by
        convert hd1 using 1
        rw [hfac]; push_cast; field_simp [hne1, hne2]
      exact hd1'.mul hd2
    have hcont1 : ContinuousOn (fun u => (bernPolyR (2 * k) u / (Nat.factorial (2 * k) : ℝ)) * powDeriv s (2 * k) a u) (Set.Icc 0 1) :=
      ((continuous_bernPolyR (2 * k)).continuousOn.div_const _).mul (continuousOn_powDeriv hs (2 * k) ha)
    have hcont2 : ContinuousOn (fun u => (bernPolyR (2 * k + 1) u / (Nat.factorial (2 * k + 1) : ℝ)) * powDeriv s (2 * k + 1) a u) (Set.Icc 0 1) :=
      ((continuous_bernPolyR (2 * k + 1)).continuousOn.div_const _).mul (continuousOn_powDeriv hs (2 * k + 1) ha)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hprod u (by rw [Set.uIcc_of_le (by norm_num)] at hu; exact hu))
      ((hcont1.intervalIntegrable_of_Icc (by norm_num)).add (hcont2.intervalIntegrable_of_Icc (by norm_num)))
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable_of_Icc (by norm_num))
      (hcont2.intervalIntegrable_of_Icc (by norm_num))] at hftc
    rw [bernPolyR_eval_one (by omega), bernPolyR_eval_zero, bernNumR_odd_eq_zero hk] at hftc
    simp only [zero_div, zero_mul, sub_zero] at hftc
    linarith
  have hstep2 :
      ∫ u in (0 : ℝ)..1, (bernPolyR (2 * k + 1) u / (Nat.factorial (2 * k + 1) : ℝ)) * powDeriv s (2 * k + 1) a u =
        (bernNumR (2 * k + 2) / (Nat.factorial (2 * k + 2) : ℝ)) *
            (powDeriv s (2 * k + 1) a 1 - powDeriv s (2 * k + 1) a 0) -
          ∫ u in (0 : ℝ)..1,
            (bernPolyR (2 * k + 2) u / (Nat.factorial (2 * k + 2) : ℝ)) * powDeriv s (2 * k + 2) a u := by
    have hprod : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun t => (bernPolyR (2 * k + 2) t / (Nat.factorial (2 * k + 2) : ℝ)) * powDeriv s (2 * k + 1) a t)
          ((bernPolyR (2 * k + 1) u / (Nat.factorial (2 * k + 1) : ℝ)) * powDeriv s (2 * k + 1) a u +
            (bernPolyR (2 * k + 2) u / (Nat.factorial (2 * k + 2) : ℝ)) * powDeriv s (2 * k + 2) a u) u := by
      intro u hu
      have hd1 := (hasDerivAt_bernPolyR (2 * k + 1) u).div_const (Nat.factorial (2 * k + 2) : ℝ)
      have hd2 := hasDerivAt_powDeriv hs (2 * k + 1) (a := a) (u := u) (by linarith [ha, hu.1])
      have hfac : (Nat.factorial (2 * k + 2) : ℝ) = (((2 * k + 1 : ℕ) : ℝ) + 1) * (Nat.factorial (2 * k + 1) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne1 : (((2 * k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hd1' : HasDerivAt (fun t => bernPolyR (2 * k + 2) t / (Nat.factorial (2 * k + 2) : ℝ))
          (bernPolyR (2 * k + 1) u / (Nat.factorial (2 * k + 1) : ℝ)) u := by
        convert hd1 using 1
        rw [hfac]; field_simp [hne1, hne2]
      exact hd1'.mul hd2
    have hcont1 : ContinuousOn (fun u => (bernPolyR (2 * k + 1) u / (Nat.factorial (2 * k + 1) : ℝ)) * powDeriv s (2 * k + 1) a u) (Set.Icc 0 1) :=
      ((continuous_bernPolyR (2 * k + 1)).continuousOn.div_const _).mul (continuousOn_powDeriv hs (2 * k + 1) ha)
    have hcont2 : ContinuousOn (fun u => (bernPolyR (2 * k + 2) u / (Nat.factorial (2 * k + 2) : ℝ)) * powDeriv s (2 * k + 2) a u) (Set.Icc 0 1) :=
      ((continuous_bernPolyR (2 * k + 2)).continuousOn.div_const _).mul (continuousOn_powDeriv hs (2 * k + 2) ha)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hprod u (by rw [Set.uIcc_of_le (by norm_num)] at hu; exact hu))
      ((hcont1.intervalIntegrable_of_Icc (by norm_num)).add (hcont2.intervalIntegrable_of_Icc (by norm_num)))
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable_of_Icc (by norm_num))
      (hcont2.intervalIntegrable_of_Icc (by norm_num))] at hftc
    rw [bernPolyR_eval_one (by omega), bernPolyR_eval_zero] at hftc
    linarith
  linarith

lemma em_base_step {s : ℕ} (hs : 1 ≤ s) {a : ℝ} (ha : 0 < a) :
    (powDeriv s 0 a 0 + powDeriv s 0 a 1) / 2 - ∫ u in (0 : ℝ)..1, powDeriv s 0 a u =
      (bernNumR 2 / (Nat.factorial 2 : ℝ)) * (powDeriv s 1 a 1 - powDeriv s 1 a 0) -
        ∫ u in (0 : ℝ)..1, (bernPolyR 2 u / (Nat.factorial 2 : ℝ)) * powDeriv s 2 a u := by
  have htrap : (powDeriv s 0 a 0 + powDeriv s 0 a 1) / 2 - ∫ u in (0 : ℝ)..1, powDeriv s 0 a u =
      ∫ u in (0 : ℝ)..1, bernPolyR 1 u * powDeriv s 1 a u := by
    have hprod : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun t => bernPolyR 1 t * powDeriv s 0 a t)
          (powDeriv s 0 a u + bernPolyR 1 u * powDeriv s 1 a u) u := by
      intro u hu
      have hd1 : HasDerivAt (bernPolyR 1) 1 u := by
        have := hasDerivAt_bernPolyR 0 u
        simpa [bernPolyR_zero] using this
      have hd2 := hasDerivAt_powDeriv hs 0 (a := a) (u := u) (by linarith [ha, hu.1])
      convert hd1.mul hd2 using 1
      ring
    have hcont1 := continuousOn_powDeriv hs 0 ha
    have hcont2 : ContinuousOn (fun u => bernPolyR 1 u * powDeriv s 1 a u) (Set.Icc 0 1) :=
      (continuous_bernPolyR 1).continuousOn.mul (continuousOn_powDeriv hs 1 ha)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hprod u (by rw [Set.uIcc_of_le (by norm_num)] at hu; exact hu))
      ((hcont1.intervalIntegrable_of_Icc (by norm_num)).add (hcont2.intervalIntegrable_of_Icc (by norm_num)))
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable_of_Icc (by norm_num))
      (hcont2.intervalIntegrable_of_Icc (by norm_num))] at hftc
    rw [bernPolyR_one 1, bernPolyR_one 0] at hftc
    linarith
  have hstep2 : ∫ u in (0 : ℝ)..1, bernPolyR 1 u * powDeriv s 1 a u =
      (bernNumR 2 / (Nat.factorial 2 : ℝ)) * (powDeriv s 1 a 1 - powDeriv s 1 a 0) -
        ∫ u in (0 : ℝ)..1, (bernPolyR 2 u / (Nat.factorial 2 : ℝ)) * powDeriv s 2 a u := by
    have hprod : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun t => (bernPolyR 2 t / (Nat.factorial 2 : ℝ)) * powDeriv s 1 a t)
          (bernPolyR 1 u * powDeriv s 1 a u +
            (bernPolyR 2 u / (Nat.factorial 2 : ℝ)) * powDeriv s 2 a u) u := by
      intro u hu
      have hd1 := (hasDerivAt_bernPolyR 1 u).div_const (Nat.factorial 2 : ℝ)
      have hd1' : HasDerivAt (fun t => bernPolyR 2 t / (Nat.factorial 2 : ℝ)) (bernPolyR 1 u) u := by
        convert hd1 using 1; norm_num [Nat.factorial]
      exact hd1'.mul (hasDerivAt_powDeriv hs 1 (a := a) (u := u) (by linarith [ha, hu.1]))
    have hcont1 : ContinuousOn (fun u => bernPolyR 1 u * powDeriv s 1 a u) (Set.Icc 0 1) :=
      (continuous_bernPolyR 1).continuousOn.mul (continuousOn_powDeriv hs 1 ha)
    have hcont2 : ContinuousOn (fun u => (bernPolyR 2 u / (Nat.factorial 2 : ℝ)) * powDeriv s 2 a u) (Set.Icc 0 1) :=
      ((continuous_bernPolyR 2).continuousOn.div_const _).mul (continuousOn_powDeriv hs 2 ha)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hprod u (by rw [Set.uIcc_of_le (by norm_num)] at hu; exact hu))
      ((hcont1.intervalIntegrable_of_Icc (by norm_num)).add (hcont2.intervalIntegrable_of_Icc (by norm_num)))
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable_of_Icc (by norm_num))
      (hcont2.intervalIntegrable_of_Icc (by norm_num))] at hftc
    rw [bernPolyR_eval_one (by decide), bernPolyR_eval_zero] at hftc
    linarith
  linarith

theorem hurwitzZeta_euler_maclaurin {s R : ℕ} (hs : 2 ≤ s) (hR : 1 ≤ R) {b : ℝ} (hb : 0 < b) :
    |hurwitzZeta s b -
      (1 / (((s : ℝ) - 1) * b ^ (s - 1)) + 1 / (2 * b ^ s) +
        ∑ r ∈ Finset.Icc 1 R,
          (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) * (-powDeriv s (2 * r - 1) b 0))| ≤
      (bernTriangleBound (2 * R) / (Nat.factorial (2 * R) : ℝ)) * (-powDeriv s (2 * R - 1) b 0) := by
  have h1iv : ∀ a : ℝ, 0 < a →
      (powDeriv s 0 a 0 + powDeriv s 0 a 1) / 2 - ∫ u in (0 : ℝ)..1, powDeriv s 0 a u =
        (∑ r ∈ Finset.Icc 1 R,
          (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) *
            (powDeriv s (2 * r - 1) a 1 - powDeriv s (2 * r - 1) a 0)) -
          ∫ u in (0 : ℝ)..1, (bernPolyR (2 * R) u / (Nat.factorial (2 * R) : ℝ)) * powDeriv s (2 * R) a u := by
    intro a ha
    induction R, hR using Nat.le_induction with
    | base =>
        simpa [Finset.Icc_self] using em_base_step (by omega : 1 ≤ s) ha
    | succ k hk ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hstep := em_step_ibp (by omega : 1 ≤ s) k ha hk
        have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
        have h2k1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [h2k2, h2k1] at *
        linarith
  have hpow_shift (m : ℕ) (k : ℕ) : powDeriv s m (b + (k : ℝ)) 1 = powDeriv s m (b + ((k + 1 : ℕ) : ℝ)) 0 := by
    unfold powDeriv; push_cast; ring_nf
  have hpow0 (x : ℝ) : powDeriv s 0 x 0 = 1 / x ^ s := by simp [powDeriv]
  have hpow_neg_pos (m : ℕ) (x : ℝ) (hx : 0 < x) : 0 ≤ (-powDeriv s (2 * m + 1) x 0) := by
    unfold powDeriv
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, neg_div, neg_neg]
    positivity
  have hpow_even_pos (m : ℕ) (x u : ℝ) (hxu : 0 < x + u) : 0 ≤ powDeriv s (2 * m) x u := by
    unfold powDeriv
    rw [pow_mul, neg_one_sq, one_pow, one_mul]
    positivity
  have hfin (N : ℕ) :
      (∑ k ∈ Finset.range N, (1 : ℝ) / (b + (k : ℝ)) ^ s) -
        (1 / (((s : ℝ) - 1) * b ^ (s - 1)) - 1 / (((s : ℝ) - 1) * (b + (N : ℝ)) ^ (s - 1))) -
        (1 / (2 * b ^ s) - 1 / (2 * (b + (N : ℝ)) ^ s)) -
        (∑ r ∈ Finset.Icc 1 R,
          (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) *
            (powDeriv s (2 * r - 1) (b + (N : ℝ)) 0 - powDeriv s (2 * r - 1) b 0)) =
      -(∑ k ∈ Finset.range N,
        ∫ u in (0 : ℝ)..1, (bernPolyR (2 * R) u / (Nat.factorial (2 * R) : ℝ)) *
          powDeriv s (2 * R) (b + (k : ℝ)) u) := by
    induction N with
    | zero => simp
    | succ n ih =>
        have hbn : 0 < b + (n : ℝ) := by positivity
        have hstep := h1iv (b + (n : ℝ)) hbn
        have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          linarith
        have hint_val : ∫ u in (0 : ℝ)..1, powDeriv s 0 (b + (n : ℝ)) u =
            1 / (((s : ℝ) - 1) * (b + (n : ℝ)) ^ (s - 1)) -
              1 / (((s : ℝ) - 1) * (b + ((n + 1 : ℕ) : ℝ)) ^ (s - 1)) := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (a := (0 : ℝ)) (b := 1)
            (f := fun u => -1 / (((s : ℝ) - 1) * (b + (n : ℝ) + u) ^ (s - 1)))
            (f' := powDeriv s 0 (b + (n : ℝ)))
            (fun u hu => by
              rw [Set.uIcc_of_le (by norm_num)] at hu
              have hu_pos : 0 < b + (n : ℝ) + u := by linarith [hu.1]
              have hlin : HasDerivAt (fun t : ℝ => b + (n : ℝ) + t) 1 u := by
                simpa using (hasDerivAt_id u).const_add (b + (n : ℝ))
              have h1 := ((hlin.pow (s - 1)).const_mul ((s : ℝ) - 1)).inv
                (mul_ne_zero hs1.ne' (pow_ne_zero _ hu_pos.ne'))
              have h2 := h1.const_mul (-1 : ℝ)
              convert h2 using 1
              · ext t; simp [div_eq_mul_inv]
              · unfold powDeriv
                simp only [Pi.pow_apply, neg_div, neg_mul, mul_neg, neg_neg, one_mul, mul_one,
                  pow_zero, Nat.ascFactorial_zero, Nat.cast_one, Nat.add_zero, Nat.sub_sub]
                have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
                have hp : ((b + (n : ℝ) + u) ^ (s - 1)) ^ 2 =
                    (b + (n : ℝ) + u) ^ (s - (1 + 1)) * (b + (n : ℝ) + u) ^ s := by
                  rw [← pow_mul, ← pow_add]; congr 1; omega
                have h1ne : (b + (n : ℝ) + u) ^ s ≠ 0 := pow_ne_zero _ hu_pos.ne'
                have hden_ne : (((s : ℝ) - 1) * (b + (n : ℝ) + u) ^ (s - 1)) ^ 2 ≠ 0 :=
                  pow_ne_zero 2 (mul_ne_zero hs1.ne' (pow_ne_zero _ hu_pos.ne'))
                rw [hcast, div_eq_div_iff h1ne hden_ne, mul_pow, hp]
                ring)
            ((continuousOn_powDeriv (by omega : 1 ≤ s) 0 hbn).intervalIntegrable_of_Icc (by norm_num))
          rw [hftc]; push_cast; ring
        rw [hint_val, hpow0, hpow_shift 0 n, hpow0] at hstep
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hsum_diff :
            (∑ r ∈ Finset.Icc 1 R,
              (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) *
                (powDeriv s (2 * r - 1) (b + ((n + 1 : ℕ) : ℝ)) 0 - powDeriv s (2 * r - 1) b 0)) -
            (∑ r ∈ Finset.Icc 1 R,
              (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) *
                (powDeriv s (2 * r - 1) (b + (n : ℝ)) 0 - powDeriv s (2 * r - 1) b 0)) =
            ∑ r ∈ Finset.Icc 1 R,
              (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) *
                (powDeriv s (2 * r - 1) (b + (n : ℝ)) 1 - powDeriv s (2 * r - 1) (b + (n : ℝ)) 0) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro r _
          rw [hpow_shift (2 * r - 1) n]
          ring
        have hhalf_rew : (1 / (b + (n : ℝ)) ^ s + 1 / (b + ((n + 1 : ℕ) : ℝ)) ^ s) / 2 =
            1 / (b + (n : ℝ)) ^ s - (1 / (2 * (b + (n : ℝ)) ^ s) - 1 / (2 * (b + ((n + 1 : ℕ) : ℝ)) ^ s)) := by
          ring
        linarith
  have hrem_bound (N : ℕ) :
      |-(∑ k ∈ Finset.range N,
        ∫ u in (0 : ℝ)..1, (bernPolyR (2 * R) u / (Nat.factorial (2 * R) : ℝ)) *
          powDeriv s (2 * R) (b + (k : ℝ)) u)| ≤
        (bernTriangleBound (2 * R) / (Nat.factorial (2 * R) : ℝ)) *
          (powDeriv s (2 * R - 1) (b + (N : ℝ)) 0 - powDeriv s (2 * R - 1) b 0) := by
    rw [abs_neg]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm_le (k : ℕ) :
        |∫ u in (0 : ℝ)..1, (bernPolyR (2 * R) u / (Nat.factorial (2 * R) : ℝ)) *
          powDeriv s (2 * R) (b + (k : ℝ)) u| ≤
        (bernTriangleBound (2 * R) / (Nat.factorial (2 * R) : ℝ)) *
          (powDeriv s (2 * R - 1) (b + ((k + 1 : ℕ) : ℝ)) 0 - powDeriv s (2 * R - 1) (b + (k : ℝ)) 0) := by
      have hbk : 0 < b + (k : ℝ) := by positivity
      have hint_d : ∫ u in (0 : ℝ)..1, powDeriv s (2 * R) (b + (k : ℝ)) u =
          powDeriv s (2 * R - 1) (b + ((k + 1 : ℕ) : ℝ)) 0 - powDeriv s (2 * R - 1) (b + (k : ℝ)) 0 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := (0 : ℝ)) (b := 1)
          (f := powDeriv s (2 * R - 1) (b + (k : ℝ)))
          (f' := powDeriv s (2 * R) (b + (k : ℝ)))
          (fun u hu => by
            rw [Set.uIcc_of_le (by norm_num)] at hu
            simpa [show 2 * R - 1 + 1 = 2 * R by omega] using hasDerivAt_powDeriv (by omega : 1 ≤ s) (2 * R - 1) (by linarith [hu.1]))
          ((continuousOn_powDeriv (by omega : 1 ≤ s) (2 * R) hbk).intervalIntegrable_of_Icc (by norm_num))
        rw [hftc, hpow_shift]
      rw [← hint_d, ← intervalIntegral.integral_const_mul]
      refine le_trans (intervalIntegral.abs_integral_le_integral_abs (by norm_num)) ?_
      apply intervalIntegral.integral_mono_on (by norm_num)
      · exact ((((continuous_bernPolyR (2 * R)).continuousOn.div_const _).mul
          (continuousOn_powDeriv (by omega : 1 ≤ s) (2 * R) hbk)).abs).intervalIntegrable_of_Icc (by norm_num)
      · exact (continuousOn_const.mul (continuousOn_powDeriv (by omega : 1 ≤ s) (2 * R) hbk)).intervalIntegrable_of_Icc (by norm_num)
      · intro u hu
        rw [abs_mul, abs_div, abs_of_pos (Nat.cast_pos (α := ℝ).2 (Nat.factorial_pos (2 * R))),
          abs_of_nonneg (hpow_even_pos R (b + (k : ℝ)) u (by linarith [hu.1]))]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (abs_bernPolyR_le_triangle (2 * R) hu) (Nat.cast_nonneg _))
          (hpow_even_pos R (b + (k : ℝ)) u (by linarith [hu.1]))
    have htele :
        ∑ k ∈ Finset.range N,
          (powDeriv s (2 * R - 1) (b + ((k + 1 : ℕ) : ℝ)) 0 - powDeriv s (2 * R - 1) (b + (k : ℝ)) 0) =
        powDeriv s (2 * R - 1) (b + (N : ℝ)) 0 - powDeriv s (2 * R - 1) b 0 := by
      induction N with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    calc ∑ k ∈ Finset.range N,
          |∫ u in (0 : ℝ)..1, (bernPolyR (2 * R) u / (Nat.factorial (2 * R) : ℝ)) *
            powDeriv s (2 * R) (b + (k : ℝ)) u|
        ≤ ∑ k ∈ Finset.range N,
            (bernTriangleBound (2 * R) / (Nat.factorial (2 * R) : ℝ)) *
              (powDeriv s (2 * R - 1) (b + ((k + 1 : ℕ) : ℝ)) 0 - powDeriv s (2 * R - 1) (b + (k : ℝ)) 0) :=
          Finset.sum_le_sum fun k _ => hterm_le k
      _ = (bernTriangleBound (2 * R) / (Nat.factorial (2 * R) : ℝ)) *
            (powDeriv s (2 * R - 1) (b + (N : ℝ)) 0 - powDeriv s (2 * R - 1) b 0) := by
          rw [← Finset.mul_sum, htele]
  have hmb : 0 < min b 1 := lt_min hb zero_lt_one
  have hlin (N : ℕ) : min b 1 * ((N : ℝ) + 1) ≤ b + (N : ℝ) := by
    have h1' : min b 1 ≤ b := min_le_left _ _
    have h2' : min b 1 ≤ 1 := min_le_right _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hinv_pow_zero (p : ℕ) (hp : 1 ≤ p) (C : ℝ) (hC : 0 ≤ C) :
      Filter.Tendsto (fun N : ℕ => C / (b + (N : ℝ)) ^ p) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun N => by positivity) (fun N => ?_)
      ((tendsto_const_div_atTop_nhds_zero_nat (C / (min b 1) ^ p)).comp (Filter.tendsto_add_atTop_nat 1))
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    have hpow_le : (min b 1 * ((N : ℝ) + 1)) ^ p ≤ (b + (N : ℝ)) ^ p :=
      pow_le_pow_left₀ (by positivity) (hlin N) p
    rw [mul_pow] at hpow_le
    have hNge : ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ p :=
      le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by omega)
    have hpow_ge : (min b 1) ^ p * ((N : ℝ) + 1) ≤ (b + (N : ℝ)) ^ p :=
      le_trans (mul_le_mul_of_nonneg_left hNge (by positivity)) hpow_le
    rw [div_div]
    exact div_le_div_of_nonneg_left hC (by positivity) hpow_ge
  have hpow_zero (m : ℕ) : Filter.Tendsto (fun N : ℕ => powDeriv s m (b + (N : ℝ)) 0) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun N => ?_)
      (hinv_pow_zero (s + m) (by omega) ((Nat.ascFactorial s m : ℕ) : ℝ) (Nat.cast_nonneg _))
    unfold powDeriv
    have hbn : 0 < b + (N : ℝ) := by positivity
    rw [add_zero, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos hbn _)]
  have hsum_lim : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / (b + (k : ℝ)) ^ s)
      Filter.atTop (nhds (hurwitzZeta s b)) :=
    (hurwitzZeta_summable hs hb).hasSum.tendsto_sum_nat
  have hlim_int : Filter.Tendsto
      (fun N : ℕ => 1 / (((s : ℝ) - 1) * b ^ (s - 1)) - 1 / (((s : ℝ) - 1) * (b + (N : ℝ)) ^ (s - 1)))
      Filter.atTop (nhds (1 / (((s : ℝ) - 1) * b ^ (s - 1)))) := by
    have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    have hz : Filter.Tendsto (fun N : ℕ => (1 / ((s : ℝ) - 1)) / (b + (N : ℝ)) ^ (s - 1))
        Filter.atTop (nhds 0) := hinv_pow_zero (s - 1) (by omega) (1 / ((s : ℝ) - 1)) (by positivity)
    have hz' : Filter.Tendsto (fun N : ℕ => 1 / (((s : ℝ) - 1) * (b + (N : ℝ)) ^ (s - 1)))
        Filter.atTop (nhds 0) := hz.congr fun N => by rw [div_div]
    simpa using tendsto_const_nhds.sub hz'
  have hlim_half : Filter.Tendsto
      (fun N : ℕ => 1 / (2 * b ^ s) - 1 / (2 * (b + (N : ℝ)) ^ s))
      Filter.atTop (nhds (1 / (2 * b ^ s))) := by
    have hz : Filter.Tendsto (fun N : ℕ => (1 / (2 : ℝ)) / (b + (N : ℝ)) ^ s)
        Filter.atTop (nhds 0) := hinv_pow_zero s (by omega) (1 / 2) (by norm_num)
    have hz' : Filter.Tendsto (fun N : ℕ => 1 / (2 * (b + (N : ℝ)) ^ s))
        Filter.atTop (nhds 0) := hz.congr fun N => by rw [div_div]
    simpa using tendsto_const_nhds.sub hz'
  have hlim_em : Filter.Tendsto
      (fun N : ℕ => ∑ r ∈ Finset.Icc 1 R,
        (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) *
          (powDeriv s (2 * r - 1) (b + (N : ℝ)) 0 - powDeriv s (2 * r - 1) b 0))
      Filter.atTop
      (nhds (∑ r ∈ Finset.Icc 1 R,
        (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) * (-powDeriv s (2 * r - 1) b 0))) := by
    apply tendsto_finsetSum
    intro r _
    have hsub : Filter.Tendsto (fun N : ℕ => powDeriv s (2 * r - 1) (b + (N : ℝ)) 0 - powDeriv s (2 * r - 1) b 0)
        Filter.atTop (nhds (-powDeriv s (2 * r - 1) b 0)) := by
      simpa using (hpow_zero (2 * r - 1)).sub tendsto_const_nhds
    exact tendsto_const_nhds.mul hsub
  have hlim_lhs : Filter.Tendsto
      (fun N : ℕ =>
        |(∑ k ∈ Finset.range N, (1 : ℝ) / (b + (k : ℝ)) ^ s) -
          (1 / (((s : ℝ) - 1) * b ^ (s - 1)) - 1 / (((s : ℝ) - 1) * (b + (N : ℝ)) ^ (s - 1))) -
          (1 / (2 * b ^ s) - 1 / (2 * (b + (N : ℝ)) ^ s)) -
          (∑ r ∈ Finset.Icc 1 R,
            (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) *
              (powDeriv s (2 * r - 1) (b + (N : ℝ)) 0 - powDeriv s (2 * r - 1) b 0))|)
      Filter.atTop
      (nhds |hurwitzZeta s b -
        (1 / (((s : ℝ) - 1) * b ^ (s - 1)) + 1 / (2 * b ^ s) +
          ∑ r ∈ Finset.Icc 1 R,
            (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) * (-powDeriv s (2 * r - 1) b 0))|) := by
    have hsub := ((hsum_lim.sub hlim_int).sub hlim_half).sub hlim_em
    have heq : hurwitzZeta s b - 1 / (((s : ℝ) - 1) * b ^ (s - 1)) - 1 / (2 * b ^ s) -
        (∑ r ∈ Finset.Icc 1 R,
          (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) * (-powDeriv s (2 * r - 1) b 0)) =
      hurwitzZeta s b -
        (1 / (((s : ℝ) - 1) * b ^ (s - 1)) + 1 / (2 * b ^ s) +
          ∑ r ∈ Finset.Icc 1 R,
            (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) * (-powDeriv s (2 * r - 1) b 0)) := by ring
    rw [heq] at hsub
    exact hsub.abs
  have hlim_rhs : Filter.Tendsto
      (fun N : ℕ =>
        (bernTriangleBound (2 * R) / (Nat.factorial (2 * R) : ℝ)) *
          (powDeriv s (2 * R - 1) (b + (N : ℝ)) 0 - powDeriv s (2 * R - 1) b 0))
      Filter.atTop
      (nhds ((bernTriangleBound (2 * R) / (Nat.factorial (2 * R) : ℝ)) * (-powDeriv s (2 * R - 1) b 0))) := by
    have hsub : Filter.Tendsto (fun N : ℕ => powDeriv s (2 * R - 1) (b + (N : ℝ)) 0 - powDeriv s (2 * R - 1) b 0)
        Filter.atTop (nhds (-powDeriv s (2 * R - 1) b 0)) := by
      simpa using (hpow_zero (2 * R - 1)).sub tendsto_const_nhds
    exact tendsto_const_nhds.mul hsub
  apply le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
  filter_upwards with N
  rw [hfin N]
  exact hrem_bound N

end ErdosC83a
