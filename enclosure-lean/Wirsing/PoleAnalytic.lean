module

public import Mathlib

@[expose] public section

namespace ErdosC83a


lemma geom_deriv_sum_eq (q : ℝ) :
    ∀ K : ℕ, 1 ≤ K →
      (1 - q) ^ 2 * ∑ m ∈ Finset.Ico 1 K, (m : ℝ) * q ^ (m - 1) =
        1 - (K : ℝ) * q ^ (K - 1) + ((K - 1 : ℕ) : ℝ) * q ^ K := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
      simp
  | succ k hk ih =>
      have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), mul_add, ih]
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
      have hpow : q ^ k = q * q ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [hk1]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ q k, hpow]
      ring

lemma pole_deriv_rem_eq {C u : ℝ} (hC : C ≠ 0) (hCu : C + u ≠ 0) {K : ℕ} (hK : 1 ≤ K) :
    -1 / (C + u) ^ 2 - ∑ m ∈ Finset.Ico 1 K, (m : ℝ) * ((-1 : ℝ) ^ m / C ^ (m + 1)) * u ^ (m - 1) =
      -((-u / C) ^ (K - 1) * ((K : ℝ) + ((K - 1 : ℕ) : ℝ) * (u / C))) / (C + u) ^ 2 := by
  set q : ℝ := -u / C
  have h1mq : 1 - q = (C + u) / C := by dsimp [q]; field_simp [hC]; ring
  have h1mq_ne : 1 - q ≠ 0 := by rw [h1mq]; exact div_ne_zero hCu hC
  have hsum :
      ∑ m ∈ Finset.Ico 1 K, (m : ℝ) * ((-1 : ℝ) ^ m / C ^ (m + 1)) * u ^ (m - 1) =
        -(1 / C ^ 2) * ∑ m ∈ Finset.Ico 1 K, (m : ℝ) * q ^ (m - 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.1 hm).1
    dsimp [q]
    rw [div_pow, neg_eq_neg_one_mul, mul_pow]
    have hpow1 : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      ring
    have hpowC : C ^ (m + 1) = C ^ 2 * C ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow1, hpowC]
    field_simp [hC]
    ring
  rw [hsum]
  have hid := geom_deriv_sum_eq q K hK
  have hdiv : ∑ m ∈ Finset.Ico 1 K, (m : ℝ) * q ^ (m - 1) =
      (1 - (K : ℝ) * q ^ (K - 1) + ((K - 1 : ℕ) : ℝ) * q ^ K) / (1 - q) ^ 2 := by
    field_simp [h1mq_ne]; linarith
  rw [hdiv, h1mq]
  have hqK : q ^ K = q ^ (K - 1) * (-u / C) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
  rw [hqK]
  have hq_def : q = -u / C := rfl
  field_simp [hC, hCu]
  rw [hq_def]
  ring

lemma pole_deriv_rem_bound (A : ℝ) {C u : ℝ} (hC : 1 / 2 < C) (hu : |u| ≤ 1 / 2) {K : ℕ} (hK : 1 ≤ K) :
    |-A / (C + u) ^ 2 - ∑ m ∈ Finset.Ico 1 K, (m : ℝ) * (A * ((-1 : ℝ) ^ m / C ^ (m + 1))) * u ^ (m - 1)| ≤
      (|A| / C ^ K) * (C * (2 * (K : ℝ))) / ((2 : ℝ) ^ (K - 1) * (C - 1 / 2) ^ 2) := by
  have hCpos : 0 < C := by linarith
  have hCmlo : 0 < C - 1 / 2 := by linarith
  have hCu_lo : C - 1 / 2 ≤ C + u := by linarith [(abs_le.1 hu).1]
  have hCu_pos : 0 < C + u := lt_of_lt_of_le hCmlo hCu_lo
  have hfac :
      -A / (C + u) ^ 2 - ∑ m ∈ Finset.Ico 1 K, (m : ℝ) * (A * ((-1 : ℝ) ^ m / C ^ (m + 1))) * u ^ (m - 1) =
        A * (-1 / (C + u) ^ 2 - ∑ m ∈ Finset.Ico 1 K, (m : ℝ) * ((-1 : ℝ) ^ m / C ^ (m + 1)) * u ^ (m - 1)) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro m _; ring
  rw [hfac, pole_deriv_rem_eq hCpos.ne' hCu_pos.ne' hK, abs_mul, abs_div, abs_neg, abs_mul,
    abs_pow, abs_div, abs_neg, abs_of_pos hCpos, abs_of_pos (sq_pos_of_pos hCu_pos)]
  have huC : |u| / C ≤ 1 / (2 * C) := by
    rw [div_le_div_iff₀ hCpos (by positivity)]
    nlinarith [hu, hCpos]
  have hpow : (|u| / C) ^ (K - 1) ≤ (1 / (2 * C)) ^ (K - 1) :=
    pow_le_pow_left₀ (by positivity) huC (K - 1)
  have hlin_abs : |(K : ℝ) + ((K - 1 : ℕ) : ℝ) * (u / C)| ≤ 2 * (K : ℝ) := by
    have h1 : |u / C| ≤ 1 := by
      rw [abs_div, abs_of_pos hCpos, div_le_one hCpos]; linarith
    have h2 : |((K - 1 : ℕ) : ℝ) * (u / C)| ≤ (K : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hK1 : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
      nlinarith [Nat.cast_nonneg (α := ℝ) (K - 1)]
    have h3 := abs_add_le (K : ℝ) (((K - 1 : ℕ) : ℝ) * (u / C))
    have hKabs : |(K : ℝ)| = (K : ℝ) := abs_of_nonneg (Nat.cast_nonneg K)
    linarith
  have hden : (C - 1 / 2) ^ 2 ≤ (C + u) ^ 2 := by nlinarith
  have hnum : (|u| / C) ^ (K - 1) * |(K : ℝ) + ((K - 1 : ℕ) : ℝ) * (u / C)| ≤
      (1 / (2 * C)) ^ (K - 1) * (2 * (K : ℝ)) :=
    mul_le_mul hpow hlin_abs (abs_nonneg _) (by positivity)
  have hstep1 :
      |A| * ((|u| / C) ^ (K - 1) * |(K : ℝ) + ((K - 1 : ℕ) : ℝ) * (u / C)| / (C + u) ^ 2) ≤
        |A| * ((1 / (2 * C)) ^ (K - 1) * (2 * (K : ℝ)) / (C - 1 / 2) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg A)
    exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hCmlo) hden
  refine le_trans hstep1 (le_of_eq ?_)
  have hCK : C ^ K = C * C ^ (K - 1) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
  rw [one_div_pow, mul_pow, hCK]
  field_simp [hCpos.ne', hCmlo.ne']

lemma gkw_pole_partial_fraction {x k β : ℝ} (hxk : x + k ≠ 0) (hβ : 0 < β) (hden : x + k + 1 / β ≠ 0) :
    (1 / (x + k) ^ 2) * (1 / (1 / (x + k) + β)) = 1 / (x + k) - 1 / (x + k + 1 / β) := by
  have hβ0 : β ≠ 0 := hβ.ne'
  have hden' : 1 + (x + k) * β ≠ 0 := by
    intro h
    apply hden
    field_simp [hβ0]
    linarith
  have h1 : (1 / (x + k) ^ 2) * (1 / (1 / (x + k) + β)) = 1 / ((x + k) * (1 + (x + k) * β)) := by
    have h2 : 1 / (x + k) + β = (1 + (x + k) * β) / (x + k) := by field_simp [hxk]
    rw [h2]
    field_simp [hxk, hden']
  have h3 : 1 / (x + k) - 1 / (x + k + 1 / β) = 1 / ((x + k) * (1 + (x + k) * β)) := by
    have h4 : x + k + 1 / β = (1 + (x + k) * β) / β := by field_simp [hβ0]; ring
    rw [h4]
    field_simp [hxk, hβ0, hden']
    ring
  rw [h1, h3]

lemma mul_one_add_pole_diff {x k β : ℝ} (hxk : x + k ≠ 0) (hden : x + k + 1 / β ≠ 0) :
    (1 + x) * (1 / (x + k) - 1 / (x + k + 1 / β)) =
      -(k - 1) / (x + k) + (k - 1 + 1 / β) / (x + k + 1 / β) := by
  field_simp [hxk, hden]
  ring

lemma maclaurin_pole_rem {t β : ℝ} (ht : 0 ≤ t) (hβ : 0 < β) (P : ℕ) :
    |1 / (t + β) - ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * t ^ p / β ^ (p + 1)| ≤ t ^ P / β ^ (P + 1) := by
  have htb : 0 < t + β := by linarith
  have hid : 1 / (t + β) - ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * t ^ p / β ^ (p + 1) =
      (-t / β) ^ P / (t + β) := by
    have hq : 1 - (-t / β) = (t + β) / β := by field_simp [hβ.ne']; ring
    have hgs := geom_sum_mul (-t / β) P
    have hsum : ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * t ^ p / β ^ (p + 1) =
        (1 / β) * ∑ p ∈ Finset.range P, (-t / β) ^ p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [div_pow, neg_eq_neg_one_mul, mul_pow, pow_succ]
      field_simp [hβ.ne']
      ring
    rw [hsum]
    have hgs' : (∑ p ∈ Finset.range P, (-t / β) ^ p) * ((t + β) / β) = 1 - (-t / β) ^ P := by
      have hneg : (t + β) / β = -(-t / β - 1) := by field_simp [hβ.ne']; ring
      rw [hneg, mul_neg, hgs]
      ring
    have hval : ∑ p ∈ Finset.range P, (-t / β) ^ p = (1 - (-t / β) ^ P) / ((t + β) / β) :=
      eq_div_of_mul_eq (div_ne_zero htb.ne' hβ.ne') hgs'
    rw [hval]
    field_simp [hβ.ne', htb.ne']
    ring
  rw [hid, abs_div, abs_pow, abs_div, abs_neg, abs_of_nonneg ht, abs_of_pos hβ, abs_of_pos htb,
    div_pow, div_div, pow_succ]
  exact div_le_div_of_nonneg_left (pow_nonneg ht P) (by positivity) (by nlinarith [pow_pos hβ P])

lemma maclaurin_pole_deriv_rem {t β : ℝ} (ht : 0 ≤ t) (hβ : 0 < β) {P : ℕ} (hP : 1 ≤ P) :
    |-1 / (t + β) ^ 2 - ∑ p ∈ Finset.Ico 1 P, (p : ℝ) * ((-1 : ℝ) ^ p / β ^ (p + 1)) * t ^ (p - 1)| ≤
      ((P : ℝ) + 1) * t ^ (P - 1) / β ^ (P + 1) := by
  have htb : 0 < t + β := by linarith
  rw [show t + β = β + t by ring]
  rw [pole_deriv_rem_eq hβ.ne' (by linarith) hP]
  rw [abs_div, abs_neg, abs_mul, abs_pow, abs_div, abs_neg, abs_of_nonneg ht, abs_of_pos hβ,
    abs_of_pos (sq_pos_of_pos (by linarith : 0 < β + t))]
  have hnum : (P : ℝ) + ((P - 1 : ℕ) : ℝ) * (t / β) ≤ (P : ℝ) * ((β + t) / β) := by
    have hP1 : ((P - 1 : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast Nat.sub_le P 1
    have hdiv : 0 ≤ t / β := div_nonneg ht hβ.le
    have : (P : ℝ) * ((β + t) / β) = (P : ℝ) + (P : ℝ) * (t / β) := by field_simp [hβ.ne']
    rw [this]
    nlinarith
  have hpos_in : 0 ≤ (P : ℝ) + ((P - 1 : ℕ) : ℝ) * (t / β) := by positivity
  rw [abs_of_nonneg hpos_in]
  have h1 : (t / β) ^ (P - 1) * ((P : ℝ) + ((P - 1 : ℕ) : ℝ) * (t / β)) / (β + t) ^ 2 ≤
      (t / β) ^ (P - 1) * ((P : ℝ) * ((β + t) / β)) / (β + t) ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hnum (pow_nonneg (div_nonneg ht hβ.le) _)
  refine le_trans h1 ?_
  have hsimp : (t / β) ^ (P - 1) * ((P : ℝ) * ((β + t) / β)) / (β + t) ^ 2 =
      (P : ℝ) * t ^ (P - 1) / (β ^ P * (β + t)) := by
    have hβP : β ^ P = β ^ (P - 1) * β := by
      conv_lhs => rw [show P = (P - 1) + 1 by omega, pow_succ]
    rw [div_pow, hβP]
    field_simp [hβ.ne', (show β + t ≠ 0 by linarith)]
  rw [hsimp]
  have h2 : (P : ℝ) * t ^ (P - 1) / (β ^ P * (β + t)) ≤ (P : ℝ) * t ^ (P - 1) / β ^ (P + 1) := by
    rw [pow_succ]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [pow_pos hβ P])
  have h3 : (P : ℝ) * t ^ (P - 1) / β ^ (P + 1) ≤ ((P : ℝ) + 1) * t ^ (P - 1) / β ^ (P + 1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [pow_nonneg ht (P - 1)]
  exact le_trans h2 h3

noncomputable def hurwitzZeta (s : ℕ) (a : ℝ) : ℝ :=
  ∑' k : ℕ, (1 : ℝ) / (a + (k : ℝ)) ^ s

lemma hurwitzZeta_summable {s : ℕ} (hs : 2 ≤ s) {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℕ => (1 : ℝ) / (a + (k : ℝ)) ^ s) := by
  have h2 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
    exact (this.comp_injective Nat.succ_injective).congr fun k => by simp [Nat.cast_succ]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (h2.mul_left (max (1 / a ^ s) 4))
  by_cases hk : k = 0
  · subst hk
    simp only [Nat.cast_zero, add_zero, zero_add, one_pow, div_one, mul_one]
    exact le_max_left _ _
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 hk)
    have hge1 : 1 ≤ a + (k : ℝ) := by linarith
    have hpow1 : (a + (k : ℝ)) ^ 2 ≤ (a + (k : ℝ)) ^ s := pow_le_pow_right₀ hge1 hs
    have hle : (1 : ℝ) / (a + (k : ℝ)) ^ s ≤ (1 : ℝ) / (k : ℝ) ^ 2 := by
      have hk_sq : (k : ℝ) ^ 2 ≤ (a + (k : ℝ)) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) (le_trans hk_sq hpow1)
    have h4 : (1 : ℝ) / (k : ℝ) ^ 2 ≤ 4 * (1 / ((k : ℝ) + 1) ^ 2) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans hle (le_trans h4 (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

lemma hurwitzZeta_split {s : ℕ} (hs : 2 ≤ s) {a : ℝ} (ha : 0 < a) (L : ℕ) :
    hurwitzZeta s a =
      (∑ k ∈ Finset.range L, (1 : ℝ) / (a + (k : ℝ)) ^ s) + hurwitzZeta s (a + (L : ℝ)) := by
  unfold hurwitzZeta
  rw [← (hurwitzZeta_summable hs ha).sum_add_tsum_nat_add L]
  congr 1
  apply tsum_congr
  intro k
  push_cast
  ring_nf

lemma hurwitzZeta_integral_sandwich {s : ℕ} (hs : 2 ≤ s) {b : ℝ} (hb : 0 < b) :
    1 / (((s : ℝ) - 1) * b ^ (s - 1)) ≤ hurwitzZeta s b ∧
      hurwitzZeta s b ≤ 1 / b ^ s + 1 / (((s : ℝ) - 1) * b ^ (s - 1)) := by
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hterm (k : ℕ) :
      1 / (b + (k : ℝ) + 1) ^ s ≤
        (1 / (((s : ℝ) - 1) * (b + (k : ℝ)) ^ (s - 1)) -
          1 / (((s : ℝ) - 1) * (b + (k : ℝ) + 1) ^ (s - 1))) ∧
      (1 / (((s : ℝ) - 1) * (b + (k : ℝ)) ^ (s - 1)) -
          1 / (((s : ℝ) - 1) * (b + (k : ℝ) + 1) ^ (s - 1))) ≤
        1 / (b + (k : ℝ)) ^ s := by
    set c : ℝ := b + (k : ℝ)
    have hc : 0 < c := by dsimp [c]; positivity
    have hc1 : 0 < c + 1 := by linarith
    have hf : ∀ t ∈ Set.Icc c (c + 1),
        HasDerivAt (fun x => -1 / (((s : ℝ) - 1) * x ^ (s - 1))) (1 / t ^ s) t := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hc ht.1
      have h1 : HasDerivAt (fun x : ℝ => x ^ (s - 1)) (((s - 1 : ℕ) : ℝ) * t ^ (s - 2)) t := by
        simpa [Nat.sub_sub] using hasDerivAt_pow (s - 1) t
      have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      have h2 := (h1.const_mul ((s : ℝ) - 1)).inv (by positivity)
      have h3 := h2.const_mul (-1 : ℝ)
      convert h3 using 1
      · ext x; simp [div_eq_mul_inv]
      · rw [hcast]
        have hp1 : t ^ (s - 2) * t ^ s = (t ^ (s - 1)) ^ 2 := by
          rw [← pow_add, ← pow_mul]; congr 1; omega
        field_simp [hs1.ne', htpos.ne']
        nlinarith [hp1]
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / t ^ s) (Set.Icc c (c + 1)) := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hc ht.1
      exact (continuousAt_const.div ((continuousAt_id (x := t)).pow s) (pow_ne_zero s htpos.ne')).continuousWithinAt
    have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t ^ s) MeasureTheory.volume c (c + 1) :=
      hcont.intervalIntegrable_of_Icc (by linarith)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hf t (by
      rw [Set.uIcc_of_le (by linarith)] at ht; exact ht)) hint
    have heq : ∫ t in c..(c + 1), (1 : ℝ) / t ^ s =
        1 / (((s : ℝ) - 1) * c ^ (s - 1)) - 1 / (((s : ℝ) - 1) * (c + 1) ^ (s - 1)) := by
      rw [hftc]; ring
    rw [← heq]
    constructor
    · have hlo : ∫ _ in c..(c + 1), (1 : ℝ) / (c + 1) ^ s ≤ ∫ t in c..(c + 1), (1 : ℝ) / t ^ s := by
        apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint
        intro t ht
        have htpos : 0 < t := lt_of_lt_of_le hc ht.1
        exact one_div_le_one_div_of_le (pow_pos htpos s) (pow_le_pow_left₀ htpos.le ht.2 s)
      simpa using hlo
    · have hhi : ∫ t in c..(c + 1), (1 : ℝ) / t ^ s ≤ ∫ _ in c..(c + 1), (1 : ℝ) / c ^ s := by
        apply intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
        intro t ht
        exact one_div_le_one_div_of_le (pow_pos hc s) (pow_le_pow_left₀ hc.le ht.1 s)
      simpa using hhi
  have hsum := hurwitzZeta_summable hs hb
  have htele (N : ℕ) :
      ∑ k ∈ Finset.range N,
        (1 / (((s : ℝ) - 1) * (b + (k : ℝ)) ^ (s - 1)) -
          1 / (((s : ℝ) - 1) * (b + (k : ℝ) + 1) ^ (s - 1))) =
      1 / (((s : ℝ) - 1) * b ^ (s - 1)) -
        1 / (((s : ℝ) - 1) * (b + (N : ℝ)) ^ (s - 1)) := by
    induction N with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
  have hlim : Filter.Tendsto
      (fun N : ℕ => 1 / (((s : ℝ) - 1) * b ^ (s - 1)) -
        1 / (((s : ℝ) - 1) * (b + (N : ℝ)) ^ (s - 1)))
      Filter.atTop (nhds (1 / (((s : ℝ) - 1) * b ^ (s - 1)))) := by
    have hzero : Filter.Tendsto (fun N : ℕ => 1 / (((s : ℝ) - 1) * (b + (N : ℝ)) ^ (s - 1)))
        Filter.atTop (nhds 0) := by
      have hmb : 0 < min b 1 := lt_min hb zero_lt_one
      refine squeeze_zero (fun N => by positivity) (fun N => ?_)
        ((tendsto_const_div_atTop_nhds_zero_nat (1 / (((s : ℝ) - 1) * (min b 1) ^ (s - 1)))).comp
          (Filter.tendsto_add_atTop_nat 1))
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      have hlin : min b 1 * ((N : ℝ) + 1) ≤ b + (N : ℝ) := by
        have h1' : min b 1 ≤ b := min_le_left _ _
        have h2' : min b 1 ≤ 1 := min_le_right _ _
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hpow_le : (min b 1 * ((N : ℝ) + 1)) ^ (s - 1) ≤ (b + (N : ℝ)) ^ (s - 1) :=
        pow_le_pow_left₀ (by positivity) hlin (s - 1)
      rw [mul_pow] at hpow_le
      have hNge : ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ (s - 1) :=
        le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by omega)
      have hge1 : (min b 1) ^ (s - 1) * ((N : ℝ) + 1) ≤ (b + (N : ℝ)) ^ (s - 1) :=
        le_trans (mul_le_mul_of_nonneg_left hNge (by positivity)) hpow_le
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hs1, hge1])
    simpa using tendsto_const_nhds.sub hzero
  constructor
  · apply le_of_tendsto_of_tendsto hlim hsum.hasSum.tendsto_sum_nat
    filter_upwards with N
    rw [← htele N]
    exact Finset.sum_le_sum fun k _ => (hterm k).2
  · have hsum_shift : Filter.Tendsto
        (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / (b + (k : ℝ)) ^ s)
        Filter.atTop (nhds (hurwitzZeta s b)) := hsum.hasSum.tendsto_sum_nat
    have hlim2 : Filter.Tendsto
        (fun N : ℕ => 1 / b ^ s + (1 / (((s : ℝ) - 1) * b ^ (s - 1)) -
          1 / (((s : ℝ) - 1) * (b + (N : ℝ)) ^ (s - 1))))
        Filter.atTop (nhds (1 / b ^ s + 1 / (((s : ℝ) - 1) * b ^ (s - 1)))) :=
      tendsto_const_nhds.add hlim
    apply le_of_tendsto_of_tendsto hsum_shift hlim2
    filter_upwards with N
    cases N with
    | zero => simp; positivity
    | succ n =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, add_zero]
        have hle1 : ∑ k ∈ Finset.range n, (1 : ℝ) / (b + ((k + 1 : ℕ) : ℝ)) ^ s ≤
            1 / (((s : ℝ) - 1) * b ^ (s - 1)) - 1 / (((s : ℝ) - 1) * (b + (n : ℝ)) ^ (s - 1)) := by
          rw [← htele n]
          apply Finset.sum_le_sum
          intro k _
          push_cast
          simpa [add_assoc] using (hterm k).1
        have hmon : 1 / (((s : ℝ) - 1) * (b + ((n + 1 : ℕ) : ℝ)) ^ (s - 1)) ≤
            1 / (((s : ℝ) - 1) * (b + (n : ℝ)) ^ (s - 1)) := by
          apply one_div_le_one_div_of_le (by positivity)
          apply mul_le_mul_of_nonneg_left _ hs1.le
          apply pow_le_pow_left₀ (by positivity)
          push_cast; linarith
        linarith

lemma inv_pow_taylor_rem {A u : ℝ} (hA : 1 / 2 < A) (hu : |u| ≤ 1 / 2) (s M : ℕ) (hs : 1 ≤ s) (hM : 1 ≤ M) :
    |(1 : ℝ) / (A + u) ^ s -
      ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * ((Nat.choose (s + m - 1) m : ℕ) : ℝ) * u ^ m / A ^ (s + m)| ≤
      ((Nat.choose (s + M - 1) M : ℕ) : ℝ) * |u| ^ M / (A - 1 / 2) ^ (s + M) := by
  have hApos : 0 < A := by linarith
  have hAmlo : 0 < A - 1 / 2 := by linarith
  have hderiv (m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun y : ℝ => (-1 : ℝ) ^ m * ((Nat.choose (s + m - 1) m : ℕ) : ℝ) *
          (Nat.factorial m : ℝ) * u ^ m / (A + y * u) ^ (s + m))
        ((-1 : ℝ) ^ (m + 1) * ((Nat.choose (s + (m + 1) - 1) (m + 1) : ℕ) : ℝ) *
          (Nat.factorial (m + 1) : ℝ) * u ^ (m + 1) / (A + t * u) ^ (s + (m + 1))) t := by
    have hAtu : 0 < A + t * u := by
      have htu : |t * u| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [ht.2, hu, abs_nonneg u]
      linarith [(abs_le.1 htu).1]
    have hlin : HasDerivAt (fun y : ℝ => A + y * u) u t := by
      simpa using (hasDerivAt_id t).mul_const u |>.const_add A
    have hpow := hlin.pow (s + m)
    have hinv := hpow.inv (pow_ne_zero (s + m) hAtu.ne')
    have hcm := hinv.const_mul ((-1 : ℝ) ^ m * ((Nat.choose (s + m - 1) m : ℕ) : ℝ) *
      (Nat.factorial m : ℝ) * u ^ m)
    convert hcm using 1
    · ext y; simp [div_eq_mul_inv]
    · have hchoose : (Nat.choose (s + (m + 1) - 1) (m + 1) : ℕ) * (m + 1) =
          (Nat.choose (s + m - 1) m : ℕ) * (s + m) := by
        have h1 : s + (m + 1) - 1 = s + m := by omega
        have h2 : (s + m - 1) + 1 = s + m := by omega
        have h3 := Nat.add_one_mul_choose_eq (s + m - 1) m
        rw [h2] at h3
        rw [h1]
        linarith
      have hchR : ((Nat.choose (s + (m + 1) - 1) (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) =
          ((Nat.choose (s + m - 1) m : ℕ) : ℝ) * ((s : ℝ) + (m : ℝ)) := by exact_mod_cast hchoose
      have hfac : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpow2 : ((A + t * u) ^ (s + m)) ^ 2 =
          (A + t * u) ^ (s + m - 1) * (A + t * u) ^ (s + (m + 1)) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have hsm : ((s + m : ℕ) : ℝ) = (s : ℝ) + (m : ℝ) := by push_cast; rfl
      have h1 : (A + t * u) ^ (s + (m + 1)) ≠ 0 := pow_ne_zero _ hAtu.ne'
      have h2 : (A + t * u) ^ (s + m - 1) ≠ 0 := pow_ne_zero _ hAtu.ne'
      simp only [Pi.pow_apply]
      rw [hfac, pow_succ (-1 : ℝ), pow_succ u, hpow2, hsm, ← mul_div_assoc]
      rw [div_eq_div_iff h1 (mul_ne_zero h2 h1)]
      linear_combination
        -((-1 : ℝ) ^ m * (Nat.factorial m : ℝ) * u ^ m * u * (A + t * u) ^ (s + m - 1) *
          (A + t * u) ^ (s + (m + 1))) * hchR
  have hrem : ∀ n : ℕ, 1 ≤ n →
      (1 : ℝ) / (A + u) ^ s -
        ∑ m ∈ Finset.range n, (-1 : ℝ) ^ m * ((Nat.choose (s + m - 1) m : ℕ) : ℝ) * u ^ m / A ^ (s + m) =
      ∫ t in (0 : ℝ)..1,
        (1 - t) ^ (n - 1) * (n : ℝ) *
          ((-1 : ℝ) ^ n * ((Nat.choose (s + n - 1) n : ℕ) : ℝ) * u ^ n / (A + t * u) ^ (s + n)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
        simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.add_zero, Nat.choose_zero_right,
          Nat.cast_one, mul_one, one_mul, Nat.sub_self, Nat.cast_one, pow_one, Nat.choose_one_right]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := (0 : ℝ)) (b := 1)
          (f := fun y : ℝ => (1 : ℝ) / (A + y * u) ^ s)
          (f' := fun t : ℝ => (-1 : ℝ) ^ 1 * ((Nat.choose s 1 : ℕ) : ℝ) * u ^ 1 / (A + t * u) ^ (s + 1))
          (fun t ht => by
            rw [Set.uIcc_of_le (by norm_num)] at ht
            simpa [Nat.factorial_zero, Nat.factorial_one, Nat.add_sub_cancel] using hderiv 0 t ht)
          (by
            apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
            intro t ht
            have hAtu : 0 < A + t * u := by
              have htu : |t * u| ≤ 1 / 2 := by rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [ht.2, hu, abs_nonneg u]
              linarith [(abs_le.1 htu).1]
            exact (continuousAt_const.div
              ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow (s + 1))
              (pow_ne_zero _ hAtu.ne')).continuousWithinAt)
        simpa [Nat.add_sub_cancel] using hftc.symm
    | succ k hk ih =>
        rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
        set gk : ℝ → ℝ := fun t => (-1 : ℝ) ^ k * ((Nat.choose (s + k - 1) k : ℕ) : ℝ) * u ^ k / (A + t * u) ^ (s + k)
        set gk' : ℝ → ℝ := fun t => (-1 : ℝ) ^ (k + 1) * ((Nat.choose (s + (k + 1) - 1) (k + 1) : ℕ) : ℝ) *
          ((k : ℝ) + 1) * u ^ (k + 1) / (A + t * u) ^ (s + (k + 1))
        have hgk_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt gk (gk' t) t := by
          intro t ht
          have hd := (hderiv k t ht).div_const (Nat.factorial k : ℝ)
          have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
          have hfk1 : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          convert hd using 1
          · ext y; dsimp [gk]; field_simp [hfk]
          · dsimp [gk']; rw [hfk1]; field_simp [hfk]
        have hpoly_d : ∀ t : ℝ, HasDerivAt (fun y : ℝ => -(1 - y) ^ k) ((k : ℝ) * (1 - t) ^ (k - 1)) t := by
          intro t
          have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
          have h2 := (h1.pow k).neg
          convert h2 using 1; ring
        have hprod_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            HasDerivAt (fun y : ℝ => -(1 - y) ^ k * gk y)
              ((k : ℝ) * (1 - t) ^ (k - 1) * gk t + -(1 - t) ^ k * gk' t) t := by
          intro t ht
          exact (hpoly_d t).mul (hgk_d t ht)
        have hcont_g : ContinuousOn gk (Set.Icc 0 1) := fun t ht => (hgk_d t ht).continuousAt.continuousWithinAt
        have hcont_g' : ContinuousOn gk' (Set.Icc 0 1) := by
          intro t ht
          have hAtu : 0 < A + t * u := by
            have htu : |t * u| ≤ 1 / 2 := by rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [ht.2, hu, abs_nonneg u]
            linarith [(abs_le.1 htu).1]
          exact (continuousAt_const.div
            ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow (s + (k + 1)))
            (pow_ne_zero _ hAtu.ne')).continuousWithinAt
        have hint1 : IntervalIntegrable (fun t : ℝ => (k : ℝ) * (1 - t) ^ (k - 1) * gk t) MeasureTheory.volume 0 1 :=
          (((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow (k - 1))).mul hcont_g)).intervalIntegrable_of_Icc (by norm_num)
        have hint2 : IntervalIntegrable (fun t : ℝ => -(1 - t) ^ k * gk' t) MeasureTheory.volume 0 1 :=
          ((((continuousOn_const.sub continuousOn_id).pow k).neg.mul hcont_g')).intervalIntegrable_of_Icc (by norm_num)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hprod_d t (by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ht)) (hint1.add hint2)
        rw [intervalIntegral.integral_add hint1 hint2] at hftc
        have h0 : -(1 - (1 : ℝ)) ^ k * gk 1 - -(1 - (0 : ℝ)) ^ k * gk 0 = gk 0 := by
          rw [sub_self, zero_pow (by omega : k ≠ 0)]; simp
        rw [h0] at hftc
        have hgk0 : gk 0 = (-1 : ℝ) ^ k * ((Nat.choose (s + k - 1) k : ℕ) : ℝ) * u ^ k / A ^ (s + k) := by
          simp [gk]
        rw [hgk0] at hftc
        have hgoal1 : (∫ t in (0 : ℝ)..1, (1 - t) ^ (k - 1) * (k : ℝ) * gk t) -
            (-1 : ℝ) ^ k * ((Nat.choose (s + k - 1) k : ℕ) : ℝ) * u ^ k / A ^ (s + k) =
            ∫ t in (0 : ℝ)..1, (1 - t) ^ k * gk' t := by
          have h1 : (∫ t in (0 : ℝ)..1, (1 - t) ^ (k - 1) * (k : ℝ) * gk t) =
              ∫ t in (0 : ℝ)..1, (k : ℝ) * (1 - t) ^ (k - 1) * gk t :=
            intervalIntegral.integral_congr fun t _ => by ring
          have h2 : (∫ t in (0 : ℝ)..1, -(1 - t) ^ k * gk' t) =
              -(∫ t in (0 : ℝ)..1, (1 - t) ^ k * gk' t) := by
            rw [← intervalIntegral.integral_neg]
            exact intervalIntegral.integral_congr fun t _ => by ring
          linarith
        rw [hgoal1]
        apply intervalIntegral.integral_congr
        intro t _
        dsimp [gk']
        simp only [Nat.cast_add, Nat.cast_one]
        ring
  rw [hrem M hM]
  have hnorm : |∫ t in (0 : ℝ)..1,
      (1 - t) ^ (M - 1) * (M : ℝ) *
        ((-1 : ℝ) ^ M * ((Nat.choose (s + M - 1) M : ℕ) : ℝ) * u ^ M / (A + t * u) ^ (s + M))| ≤
      ∫ t in (0 : ℝ)..1,
        (1 - t) ^ (M - 1) * (M : ℝ) *
          (((Nat.choose (s + M - 1) M : ℕ) : ℝ) * |u| ^ M / (A - 1 / 2) ^ (s + M)) := by
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs (by norm_num)) ?_
    apply intervalIntegral.integral_mono_on (by norm_num)
    · apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      intro t ht
      have hAtu : 0 < A + t * u := by
        have htu : |t * u| ≤ 1 / 2 := by rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [ht.2, hu, abs_nonneg u]
        linarith [(abs_le.1 htu).1]
      exact (((((continuousAt_const.sub continuousAt_id).pow (M - 1)).mul continuousAt_const).mul
        (continuousAt_const.div ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow (s + M))
          (pow_ne_zero _ hAtu.ne'))).abs).continuousWithinAt
    · apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      exact ((((continuousOn_const.sub continuousOn_id).pow (M - 1)).mul continuousOn_const).mul continuousOn_const)
    · intro t ht
      have h1mt : 0 ≤ 1 - t := sub_nonneg.2 ht.2
      have hAtu_lo : A - 1 / 2 ≤ A + t * u := by
        have htu : |t * u| ≤ 1 / 2 := by rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [ht.2, hu, abs_nonneg u]
        linarith [(abs_le.1 htu).1]
      have hAtu_pos : 0 < A + t * u := lt_of_lt_of_le hAmlo hAtu_lo
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h1mt _), abs_of_nonneg (Nat.cast_nonneg _),
        abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_of_pos (pow_pos hAtu_pos _)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hAmlo _) (pow_le_pow_left₀ hAmlo.le hAtu_lo _)
  refine le_trans hnorm (le_of_eq ?_)
  rw [intervalIntegral.integral_mul_const]
  have hint_one : ∫ t in (0 : ℝ)..1, (1 - t) ^ (M - 1) * (M : ℝ) = 1 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1)
      (f := fun y : ℝ => -(1 - y) ^ M)
      (f' := fun t : ℝ => (1 - t) ^ (M - 1) * (M : ℝ))
      (fun t _ => by
        have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
        convert (h1.pow M).neg using 1; ring)
      (((continuousOn_const.sub continuousOn_id).pow (M - 1)).mul continuousOn_const |>.intervalIntegrable_of_Icc (by norm_num))
    rw [hftc, sub_self, zero_pow (by omega : M ≠ 0)]
    simp
  rw [hint_one, one_mul]

end ErdosC83a
