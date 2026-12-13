module

public import Wirsing.TransferDerivative
public import Wirsing.ZetaCert
public import Wirsing.TailCert

@[expose] public section

namespace ErdosC83a


noncomputable def poleAlpha (p : Int × Nat × Nat) : ℝ :=
  (p.1 : ℝ) / scaleR

noncomputable def poleBeta (p : Int × Nat × Nat) : ℝ :=
  (p.2.1 : ℝ) / (p.2.2 : ℝ)

def polesValid (poles : List (Int × Nat × Nat)) : Prop :=
  ∀ p ∈ poles, 0 < p.2.2 ∧ p.2.2 < p.2.1

noncomputable def Fhat (poles : List (Int × Nat × Nat)) (x : ℝ) : ℝ :=
  (poles.map fun p => poleAlpha p / (x + poleBeta p)).sum

noncomputable def phiHat (poles : List (Int × Nat × Nat)) (x : ℝ) : ℝ :=
  (poles.map fun p => poleAlpha p * (poleBeta p - 1) / (x + poleBeta p) ^ 2).sum

lemma poleBeta_gt_one {p : Int × Nat × Nat} (hp : 0 < p.2.2 ∧ p.2.2 < p.2.1) :
    1 < poleBeta p := by
  unfold poleBeta
  have h1 : (0 : ℝ) < (p.2.2 : ℝ) := by exact_mod_cast hp.1
  have h2 : (p.2.2 : ℝ) < (p.2.1 : ℝ) := by exact_mod_cast hp.2
  exact (one_lt_div h1).2 h2

lemma hasDerivAt_one_add_Fhat {poles : List (Int × Nat × Nat)} (hval : polesValid poles)
    {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun t => (1 + t) * Fhat poles t) (phiHat poles x) x := by
  induction poles with
  | nil =>
      simp only [Fhat, phiHat, List.map_nil, List.sum_nil, mul_zero]
      exact hasDerivAt_const x 0
  | cons p rest ih =>
      have hp : 0 < p.2.2 ∧ p.2.2 < p.2.1 := hval p (by simp)
      have hrest : polesValid rest := fun q hq => hval q (by simp [hq])
      have hβ : 1 < poleBeta p := poleBeta_gt_one hp
      have hden : 0 < x + poleBeta p := by linarith
      have hd_head : HasDerivAt (fun t => (1 + t) * (poleAlpha p / (t + poleBeta p)))
          (poleAlpha p * (poleBeta p - 1) / (x + poleBeta p) ^ 2) x := by
        have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
        have h2 : HasDerivAt (fun t : ℝ => t + poleBeta p) 1 x := by
          simpa using (hasDerivAt_id x).add_const (poleBeta p)
        have h3 := (h2.inv hden.ne').const_mul (poleAlpha p)
        have hprod := h1.mul h3
        convert hprod using 1
        · ext t; simp [div_eq_mul_inv]
        · dsimp only [Pi.inv_apply, Pi.mul_apply]; field_simp [hden.ne']; ring
      have hsum := hd_head.add (ih hrest)
      convert hsum using 1
      · ext t; unfold Fhat; simp [mul_add]
      · unfold phiHat; simp

lemma continuousOn_phiHat {poles : List (Int × Nat × Nat)} (hval : polesValid poles) :
    ContinuousOn (phiHat poles) (Set.Icc 0 1) := by
  induction poles with
  | nil =>
      change ContinuousOn (fun _ => (0 : ℝ)) (Set.Icc 0 1)
      exact continuousOn_const
  | cons p rest ih =>
      have hp : 0 < p.2.2 ∧ p.2.2 < p.2.1 := hval p (by simp)
      have hrest : polesValid rest := fun q hq => hval q (by simp [hq])
      have hβ : 1 < poleBeta p := poleBeta_gt_one hp
      have hc_head : ContinuousOn (fun x => poleAlpha p * (poleBeta p - 1) / (x + poleBeta p) ^ 2) (Set.Icc 0 1) := by
        intro x hx
        exact (continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2)
          (pow_ne_zero 2 (show 0 < x + poleBeta p by linarith [hx.1]).ne')).continuousWithinAt
      have heq : phiHat (p :: rest) =
          fun x => poleAlpha p * (poleBeta p - 1) / (x + poleBeta p) ^ 2 + phiHat rest x := by
        ext x; unfold phiHat; simp
      rw [heq]
      exact hc_head.add (ih hrest)

lemma hasDerivAt_maclaurin_gkw_tail {poles : List (Int × Nat × Nat)} (hval : polesValid poles)
    (P : ℕ) (hP : 1 ≤ P) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    let dCoeff : ℕ → ℝ := fun p => (poles.map fun q => poleAlpha q * ((-1 : ℝ) ^ p / poleBeta q ^ (p + 1))).sum
    let remF : ℝ → ℝ := fun t => Fhat poles t - ∑ p ∈ Finset.range P, dCoeff p * t ^ p
    let sTail : ℝ := (poles.map fun q => |poleAlpha q| / poleBeta q ^ (P + 1)).sum
    ∃ D : ℝ,
      HasDerivAt (fun y => (1 + y) * ∑' k : ℕ, (1 / (y + ((k + 5 : ℕ) : ℝ)) ^ 2) * remF (1 / (y + ((k + 5 : ℕ) : ℝ)))) D x ∧
      |D| ≤ 4 * ((P + 2 : ℕ) : ℝ) * sTail / (5 : ℝ) ^ (P + 1) := by
  intro dCoeff remF sTail
  set remF' : ℝ → ℝ := fun t =>
    (poles.map fun q => -poleAlpha q / (t + poleBeta q) ^ 2).sum -
      ∑ p ∈ Finset.Ico 1 P, (p : ℝ) * dCoeff p * t ^ (p - 1)
  have hrem_d : ∀ t : ℝ, 0 ≤ t → HasDerivAt remF (remF' t) t := by
    intro t ht
    have hF_d : HasDerivAt (Fhat poles) ((poles.map fun q => -poleAlpha q / (t + poleBeta q) ^ 2).sum) t := by
      clear dCoeff remF sTail remF'
      induction poles with
      | nil => change HasDerivAt (fun _ => (0 : ℝ)) 0 t; exact hasDerivAt_const t 0
      | cons q rest ih =>
          have hq := hval q (by simp)
          have hβ : 1 < poleBeta q := poleBeta_gt_one hq
          have hden : 0 < t + poleBeta q := by linarith
          have hd1 : HasDerivAt (fun y => poleAlpha q / (y + poleBeta q)) (-poleAlpha q / (t + poleBeta q) ^ 2) t := by
            have h1 := ((hasDerivAt_id t).add_const (poleBeta q)).inv hden.ne' |>.const_mul (poleAlpha q)
            convert h1 using 1
            · ext y; simp [div_eq_mul_inv]
            · simp only [id_eq]; ring
          have hsum := hd1.add (ih fun r hr => hval r (by simp [hr]))
          convert hsum using 1 <;> (try ext y) <;> simp [Fhat]
    have hpoly_d : HasDerivAt (fun y => ∑ p ∈ Finset.range P, dCoeff p * y ^ p)
        (∑ p ∈ Finset.Ico 1 P, (p : ℝ) * dCoeff p * t ^ (p - 1)) t := by
      have hd := HasDerivAt.fun_sum (u := Finset.range P) (A := fun p y => dCoeff p * y ^ p)
        (A' := fun p => dCoeff p * ((p : ℝ) * t ^ (p - 1))) fun p _ =>
          (hasDerivAt_pow p t).const_mul (dCoeff p)
      convert hd using 1
      have hrange : Finset.range P = insert 0 (Finset.Ico 1 P) := by
        ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
      apply Finset.sum_congr rfl; intro p _; ring
    exact hF_d.sub hpoly_d
  have hrem_abs : ∀ t : ℝ, 0 ≤ t → |remF t| ≤ sTail * t ^ P := by
    intro t ht
    have hsplit : remF t = (poles.map fun q =>
        poleAlpha q * (1 / (t + poleBeta q) - ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * t ^ p / poleBeta q ^ (p + 1))).sum := by
      dsimp [remF, dCoeff, Fhat]
      clear remF remF' dCoeff sTail hrem_d
      induction poles with
      | nil => simp
      | cons q rest ih =>
          simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
          have h1 : ∑ p ∈ Finset.range P, poleAlpha q * ((-1 : ℝ) ^ p / poleBeta q ^ (p + 1)) * t ^ p =
              poleAlpha q * ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * t ^ p / poleBeta q ^ (p + 1) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
          have ih' := ih (fun r hr => hval r (by simp [hr]))
          rw [mul_sub, mul_one_div, ← h1]
          linarith
    rw [hsplit]
    clear hsplit remF remF' dCoeff hrem_d
    induction poles with
    | nil => simp [sTail]
    | cons q rest ih =>
        have hq := hval q (by simp)
        have hβ : 0 < poleBeta q := lt_trans zero_lt_one (poleBeta_gt_one hq)
        have h1 := maclaurin_pole_rem ht hβ P
        have hhead : |poleAlpha q * (1 / (t + poleBeta q) -
            ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * t ^ p / poleBeta q ^ (p + 1))| ≤
            (|poleAlpha q| / poleBeta q ^ (P + 1)) * t ^ P := by
          rw [abs_mul]
          have hm := mul_le_mul_of_nonneg_left h1 (abs_nonneg (poleAlpha q))
          linarith [show |poleAlpha q| * (t ^ P / poleBeta q ^ (P + 1)) = (|poleAlpha q| / poleBeta q ^ (P + 1)) * t ^ P by ring]
        have ih' := ih (fun r hr => hval r (by simp [hr]))
        simp only [List.map_cons, List.sum_cons] at ih' ⊢
        have htri := abs_add_le
          (poleAlpha q * (1 / (t + poleBeta q) - ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * t ^ p / poleBeta q ^ (p + 1)))
          ((rest.map fun q => poleAlpha q * (1 / (t + poleBeta q) - ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * t ^ p / poleBeta q ^ (p + 1))).sum)
        dsimp [sTail] at ih' ⊢
        simp only [List.map_cons, List.sum_cons, add_mul]
        linarith
  have hrem'_abs : ∀ t : ℝ, 0 ≤ t → |remF' t| ≤ ((P : ℝ) + 1) * sTail * t ^ (P - 1) := by
    intro t ht
    have hsplit : remF' t = (poles.map fun q =>
        poleAlpha q * (-1 / (t + poleBeta q) ^ 2 -
          ∑ p ∈ Finset.Ico 1 P, (p : ℝ) * ((-1 : ℝ) ^ p / poleBeta q ^ (p + 1)) * t ^ (p - 1))).sum := by
      dsimp [remF', dCoeff]
      clear remF remF' dCoeff sTail hrem_d hrem_abs
      induction poles with
      | nil => simp
      | cons q rest ih =>
          simp only [List.map_cons, List.sum_cons, mul_add, add_mul, Finset.sum_add_distrib]
          have h1 : ∑ p ∈ Finset.Ico 1 P, (p : ℝ) * (poleAlpha q * ((-1 : ℝ) ^ p / poleBeta q ^ (p + 1))) * t ^ (p - 1) =
              poleAlpha q * ∑ p ∈ Finset.Ico 1 P, (p : ℝ) * ((-1 : ℝ) ^ p / poleBeta q ^ (p + 1)) * t ^ (p - 1) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
          have ih' := ih (fun r hr => hval r (by simp [hr]))
          have hneg : poleAlpha q * (-1 / (t + poleBeta q) ^ 2) = -poleAlpha q / (t + poleBeta q) ^ 2 := by ring
          rw [mul_sub, hneg, ← h1]
          linarith
    rw [hsplit]
    clear hsplit remF remF' dCoeff hrem_d hrem_abs
    induction poles with
    | nil => simp [sTail]
    | cons q rest ih =>
        have hq := hval q (by simp)
        have hβ : 0 < poleBeta q := lt_trans zero_lt_one (poleBeta_gt_one hq)
        have h1 := maclaurin_pole_deriv_rem ht hβ hP
        have hhead : |poleAlpha q * (-1 / (t + poleBeta q) ^ 2 -
            ∑ p ∈ Finset.Ico 1 P, (p : ℝ) * ((-1 : ℝ) ^ p / poleBeta q ^ (p + 1)) * t ^ (p - 1))| ≤
            ((P : ℝ) + 1) * (|poleAlpha q| / poleBeta q ^ (P + 1)) * t ^ (P - 1) := by
          rw [abs_mul]
          have hm := mul_le_mul_of_nonneg_left h1 (abs_nonneg (poleAlpha q))
          linarith [show |poleAlpha q| * (((P : ℝ) + 1) * t ^ (P - 1) / poleBeta q ^ (P + 1)) =
            ((P : ℝ) + 1) * (|poleAlpha q| / poleBeta q ^ (P + 1)) * t ^ (P - 1) by ring]
        have ih' := ih (fun r hr => hval r (by simp [hr]))
        have htri := abs_add_le
          (poleAlpha q * (-1 / (t + poleBeta q) ^ 2 - ∑ p ∈ Finset.Ico 1 P, (p : ℝ) * ((-1 : ℝ) ^ p / poleBeta q ^ (p + 1)) * t ^ (p - 1)))
          ((rest.map fun q => poleAlpha q * (-1 / (t + poleBeta q) ^ 2 - ∑ p ∈ Finset.Ico 1 P, (p : ℝ) * ((-1 : ℝ) ^ p / poleBeta q ^ (p + 1)) * t ^ (p - 1))).sum)
        dsimp [sTail] at ih' ⊢
        simp only [List.map_cons, List.sum_cons, mul_add, add_mul]
        linarith
  have hsTail_nn : 0 ≤ sTail := by
    dsimp [sTail]
    clear dCoeff remF sTail remF' hrem_d hrem_abs hrem'_abs
    induction poles with
    | nil => simp
    | cons q rest ih =>
        have hq := hval q (by simp)
        have hβ : 0 < poleBeta q := lt_trans zero_lt_one (poleBeta_gt_one hq)
        simp only [List.map_cons, List.sum_cons]
        have : 0 ≤ |poleAlpha q| / poleBeta q ^ (P + 1) := by positivity
        linarith [ih fun r hr => hval r (by simp [hr])]
  set term : ℕ → ℝ → ℝ := fun k y =>
    ((1 + y) / (y + ((k + 5 : ℕ) : ℝ)) ^ 2) * remF (1 / (y + ((k + 5 : ℕ) : ℝ)))
  set term' : ℕ → ℝ → ℝ := fun k y =>
    (((k + 5 : ℕ) : ℝ) - y - 2) / (y + ((k + 5 : ℕ) : ℝ)) ^ 3 * remF (1 / (y + ((k + 5 : ℕ) : ℝ))) -
      (1 + y) / (y + ((k + 5 : ℕ) : ℝ)) ^ 4 * remF' (1 / (y + ((k + 5 : ℕ) : ℝ)))
  have ht_deriv : ∀ (k : ℕ) (y : ℝ), y ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) → HasDerivAt (term k) (term' k y) y := by
    intro k y hy
    have hpos : 0 < y + ((k + 5 : ℕ) : ℝ) := by push_cast; linarith [hy.1, Nat.cast_nonneg (α := ℝ) k]
    have h1 : HasDerivAt (fun z : ℝ => (1 + z) / (z + ((k + 5 : ℕ) : ℝ)) ^ 2)
        ((((k + 5 : ℕ) : ℝ) - y - 2) / (y + ((k + 5 : ℕ) : ℝ)) ^ 3) y := by
      have ha : HasDerivAt (fun z : ℝ => 1 + z) 1 y := by simpa using (hasDerivAt_id y).const_add 1
      have hb : HasDerivAt (fun z : ℝ => (z + ((k + 5 : ℕ) : ℝ)) ^ 2) (2 * (y + ((k + 5 : ℕ) : ℝ))) y := by
        have hlin : HasDerivAt (fun z : ℝ => z + ((k + 5 : ℕ) : ℝ)) 1 y := by
          simpa using (hasDerivAt_id y).add_const ((k + 5 : ℕ) : ℝ)
        convert hlin.pow 2 using 1; ring
      convert ha.div hb (pow_ne_zero 2 hpos.ne') using 1
      field_simp [hpos.ne']; ring
    have hinv : HasDerivAt (fun z : ℝ => 1 / (z + ((k + 5 : ℕ) : ℝ))) (-1 / (y + ((k + 5 : ℕ) : ℝ)) ^ 2) y := by
      have hlin : HasDerivAt (fun z : ℝ => z + ((k + 5 : ℕ) : ℝ)) 1 y := by
        simpa using (hasDerivAt_id y).add_const ((k + 5 : ℕ) : ℝ)
      convert hlin.inv hpos.ne' using 1
      ext z; simp [one_div]
    have hcomp := (hrem_d (1 / (y + ((k + 5 : ℕ) : ℝ))) (by positivity)).comp y hinv
    convert h1.mul hcomp using 1
    · ext z; rfl
    · dsimp only [term', Function.comp_apply]; field_simp [hpos.ne']; ring
  have ht'_bdd : ∀ (k : ℕ) (y : ℝ), y ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) →
      ‖term' k y‖ ≤ (4 * ((P + 2 : ℕ) : ℝ) * sTail) * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k y hy
    have hge : (k : ℝ) + 1 ≤ y + ((k + 5 : ℕ) : ℝ) := by push_cast; linarith [hy.1]
    have hge4 : (4 : ℝ) ≤ y + ((k + 5 : ℕ) : ℝ) := by push_cast; linarith [hy.1, Nat.cast_nonneg (α := ℝ) k]
    have hpos : 0 < y + ((k + 5 : ℕ) : ℝ) := by linarith
    have hinv_le1 : 1 / (y + ((k + 5 : ℕ) : ℝ)) ≤ 1 := (div_le_one hpos).2 (by linarith)
    dsimp only [term']
    have hpart1 : ‖(((k + 5 : ℕ) : ℝ) - y - 2) / (y + ((k + 5 : ℕ) : ℝ)) ^ 3 * remF (1 / (y + ((k + 5 : ℕ) : ℝ)))‖ ≤
        sTail * (1 / ((k : ℝ) + 1) ^ 2) := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hpos 3)]
      have hnum : |((k + 5 : ℕ) : ℝ) - y - 2| ≤ y + ((k + 5 : ℕ) : ℝ) := by
        rw [abs_le]; push_cast; constructor <;> linarith [hy.1, hy.2, Nat.cast_nonneg (α := ℝ) k]
      have hfrac : |((k + 5 : ℕ) : ℝ) - y - 2| / (y + ((k + 5 : ℕ) : ℝ)) ^ 3 ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
        have h1 : |((k + 5 : ℕ) : ℝ) - y - 2| / (y + ((k + 5 : ℕ) : ℝ)) ^ 3 ≤ 1 / (y + ((k + 5 : ℕ) : ℝ)) ^ 2 := by
          rw [div_le_div_iff₀ (pow_pos hpos 3) (sq_pos_of_pos hpos)]
          nlinarith [sq_pos_of_pos hpos]
        exact le_trans h1 (one_div_le_one_div_of_le (by positivity) (by nlinarith))
      have hrem1 : |remF (1 / (y + ((k + 5 : ℕ) : ℝ)))| ≤ sTail := by
        refine le_trans (hrem_abs _ (by positivity)) ?_
        have : (1 / (y + ((k + 5 : ℕ) : ℝ))) ^ P ≤ 1 := pow_le_one₀ (by positivity) hinv_le1
        nlinarith
      have hmul := mul_le_mul hfrac hrem1 (abs_nonneg _) (by positivity)
      linarith
    have hpart2 : ‖(1 + y) / (y + ((k + 5 : ℕ) : ℝ)) ^ 4 * remF' (1 / (y + ((k + 5 : ℕ) : ℝ)))‖ ≤
        (3 * ((P : ℝ) + 1) * sTail) * (1 / ((k : ℝ) + 1) ^ 2) := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [hy.1]),
        abs_of_pos (pow_pos hpos 4)]
      have hfrac : (1 + y) / (y + ((k + 5 : ℕ) : ℝ)) ^ 4 ≤ 3 / ((k : ℝ) + 1) ^ 2 := by
        have hden : ((k : ℝ) + 1) ^ 2 ≤ (y + ((k + 5 : ℕ) : ℝ)) ^ 4 := by
          have hsq : ((k : ℝ) + 1) ^ 2 ≤ (y + ((k + 5 : ℕ) : ℝ)) ^ 2 := by nlinarith
          have h1 : (1 : ℝ) ≤ (y + ((k + 5 : ℕ) : ℝ)) ^ 2 := by nlinarith
          nlinarith [sq_pos_of_pos hpos]
        exact div_le_div₀ (by positivity) (by linarith [hy.2]) (by positivity) hden
      have hrem2 : |remF' (1 / (y + ((k + 5 : ℕ) : ℝ)))| ≤ ((P : ℝ) + 1) * sTail := by
        refine le_trans (hrem'_abs _ (by positivity)) ?_
        have : (1 / (y + ((k + 5 : ℕ) : ℝ))) ^ (P - 1) ≤ 1 := pow_le_one₀ (by positivity) hinv_le1
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ (P : ℝ) + 1 by positivity) hsTail_nn]
      have hmul := mul_le_mul hfrac hrem2 (abs_nonneg _) (by positivity)
      linarith [show 3 / ((k : ℝ) + 1) ^ 2 * (((P : ℝ) + 1) * sTail) = (3 * ((P : ℝ) + 1) * sTail) * (1 / ((k : ℝ) + 1) ^ 2) by ring]
    have htri := norm_sub_le
      ((((k + 5 : ℕ) : ℝ) - y - 2) / (y + ((k + 5 : ℕ) : ℝ)) ^ 3 * remF (1 / (y + ((k + 5 : ℕ) : ℝ))))
      ((1 + y) / (y + ((k + 5 : ℕ) : ℝ)) ^ 4 * remF' (1 / (y + ((k + 5 : ℕ) : ℝ))))
    have hcoeff_le : sTail + 3 * ((P : ℝ) + 1) * sTail ≤ 4 * ((P + 2 : ℕ) : ℝ) * sTail := by
      push_cast; nlinarith [hsTail_nn, Nat.cast_nonneg (α := ℝ) P]
    have hinv_nn : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) ^ 2 := by positivity
    have hfac : sTail * (1 / ((k : ℝ) + 1) ^ 2) + (3 * ((P : ℝ) + 1) * sTail) * (1 / ((k : ℝ) + 1) ^ 2) =
        (sTail + 3 * ((P : ℝ) + 1) * sTail) * (1 / ((k : ℝ) + 1) ^ 2) := by ring
    linarith [htri, hpart1, hpart2, hfac, mul_le_mul_of_nonneg_right hcoeff_le hinv_nn]
  have hx_mem : x ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsum_term : Summable (fun k : ℕ => term k x) := by
    refine Summable.of_norm_bounded (g := fun k => (2 * sTail) * (1 / ((k : ℝ) + 1) ^ 2))
      (summable_inv_succ_sq.mul_left (2 * sTail)) fun k => ?_
    have hpos : 0 < x + ((k + 5 : ℕ) : ℝ) := by push_cast; linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
    have hge : (k : ℝ) + 1 ≤ x + ((k + 5 : ℕ) : ℝ) := by push_cast; linarith [hx.1]
    have hinv_le1 : 1 / (x + ((k + 5 : ℕ) : ℝ)) ≤ 1 := (div_le_one hpos).2 (by push_cast; linarith [hx.1, Nat.cast_nonneg (α := ℝ) k])
    dsimp only [term]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (show (0 : ℝ) < 1 + x by linarith [hx.1]), abs_of_pos (sq_pos_of_pos hpos)]
    have hfrac : (1 + x) / (x + ((k + 5 : ℕ) : ℝ)) ^ 2 ≤ 2 / ((k : ℝ) + 1) ^ 2 :=
      div_le_div₀ (by positivity) (by linarith [hx.2]) (by positivity) (by nlinarith)
    have hrem1 : |remF (1 / (x + ((k + 5 : ℕ) : ℝ)))| ≤ sTail := by
      refine le_trans (hrem_abs _ (by positivity)) ?_
      have : (1 / (x + ((k + 5 : ℕ) : ℝ))) ^ P ≤ 1 := pow_le_one₀ (by positivity) hinv_le1
      nlinarith
    have hmul := mul_le_mul hfrac hrem1 (abs_nonneg _) (by positivity)
    linarith [show 2 / ((k : ℝ) + 1) ^ 2 * sTail = (2 * sTail) * (1 / ((k : ℝ) + 1) ^ 2) by ring]
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected
    (summable_inv_succ_sq.mul_left _) isOpen_Ioo isPreconnected_Ioo ht_deriv ht'_bdd hx_mem hsum_term hx_mem
  refine ⟨∑' k : ℕ, term' k x, ?_, ?_⟩
  · convert hd_tsum using 1
    ext y
    rw [← tsum_mul_left]
    apply tsum_congr; intro k; dsimp [term]; ring
  ·
    have htight (k : ℕ) :
        ‖term' k x‖ ≤ ((P + 2 : ℕ) : ℝ) * sTail * ((1 : ℝ) / (5 + (k : ℝ)) ^ (P + 2)) := by
      set A : ℝ := x + ((k + 5 : ℕ) : ℝ)
      have hA5 : 5 + (k : ℝ) ≤ A := by dsimp [A]; push_cast; linarith [hx.1]
      have hA_ge5 : (5 : ℝ) ≤ A := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hApos : 0 < A := by linarith
      dsimp only [term']
      have h1 : ‖(((k + 5 : ℕ) : ℝ) - x - 2) / A ^ 3 * remF (1 / A)‖ ≤
          sTail * ((1 : ℝ) / (5 + (k : ℝ)) ^ (P + 2)) := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hApos 3)]
        have hnum : |((k + 5 : ℕ) : ℝ) - x - 2| ≤ A := by
          dsimp [A]; rw [abs_le]; push_cast; constructor <;> linarith [hx.1, hx.2, Nat.cast_nonneg (α := ℝ) k]
        have hfrac : |((k + 5 : ℕ) : ℝ) - x - 2| / A ^ 3 ≤ 1 / A ^ 2 := by
          rw [div_le_div_iff₀ (pow_pos hApos 3) (sq_pos_of_pos hApos)]
          nlinarith [sq_pos_of_pos hApos]
        have hrem1 := hrem_abs (1 / A) (by positivity)
        have hmul := mul_le_mul hfrac hrem1 (abs_nonneg _) (by positivity)
        have hpow : (1 / A ^ 2) * (sTail * (1 / A) ^ P) = sTail * (1 / A ^ (P + 2)) := by
          rw [one_div_pow, show P + 2 = 2 + P by omega, pow_add]; field_simp [hApos.ne']
        rw [hpow] at hmul
        refine le_trans hmul (mul_le_mul_of_nonneg_left ?_ hsTail_nn)
        exact one_div_le_one_div_of_le (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) hA5 _)
      have h2 : ‖(1 + x) / A ^ 4 * remF' (1 / A)‖ ≤
          (((P : ℝ) + 1) * sTail) * ((1 : ℝ) / (5 + (k : ℝ)) ^ (P + 2)) := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [hx.1]),
          abs_of_pos (pow_pos hApos 4)]
        have hfrac : (1 + x) / A ^ 4 ≤ 1 / A ^ 3 := by
          rw [div_le_div_iff₀ (pow_pos hApos 4) (pow_pos hApos 3)]
          have h1x : 1 + x ≤ A := by linarith [hx.2]
          nlinarith [pow_pos hApos 3]
        have hrem2 := hrem'_abs (1 / A) (by positivity)
        have hmul := mul_le_mul hfrac hrem2 (abs_nonneg _) (by positivity)
        have hpow : (1 / A ^ 3) * (((P : ℝ) + 1) * sTail * (1 / A) ^ (P - 1)) =
            (((P : ℝ) + 1) * sTail) * (1 / A ^ (P + 2)) := by
          rw [one_div_pow, show P + 2 = 3 + (P - 1) by omega, pow_add]; field_simp [hApos.ne']
        rw [hpow] at hmul
        refine le_trans hmul (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact one_div_le_one_div_of_le (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) hA5 _)
      have htri := norm_sub_le
        ((((k + 5 : ℕ) : ℝ) - x - 2) / A ^ 3 * remF (1 / A))
        ((1 + x) / A ^ 4 * remF' (1 / A))
      have hrew : sTail * ((1 : ℝ) / (5 + (k : ℝ)) ^ (P + 2)) +
          (((P : ℝ) + 1) * sTail) * ((1 : ℝ) / (5 + (k : ℝ)) ^ (P + 2)) =
          ((P + 2 : ℕ) : ℝ) * sTail * ((1 : ℝ) / (5 + (k : ℝ)) ^ (P + 2)) := by
        push_cast; ring
      change ‖(((k + 5 : ℕ) : ℝ) - x - 2) / A ^ 3 * remF (1 / A) - (1 + x) / A ^ 4 * remF' (1 / A)‖ ≤ _
      linarith
    have hsum_rhs : Summable (fun k : ℕ => ((P + 2 : ℕ) : ℝ) * sTail * ((1 : ℝ) / (5 + (k : ℝ)) ^ (P + 2))) :=
      (hurwitzZeta_summable (by omega) (by norm_num : (0 : ℝ) < 5)).mul_left _
    have hnorm := norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsum_rhs htight).norm
    rw [Real.norm_eq_abs] at hnorm
    have hle := (Summable.of_norm_bounded hsum_rhs htight).norm.tsum_le_tsum htight hsum_rhs
    have hrhs_eq : ∑' k : ℕ, ((P + 2 : ℕ) : ℝ) * sTail * ((1 : ℝ) / (5 + (k : ℝ)) ^ (P + 2)) =
        ((P + 2 : ℕ) : ℝ) * sTail * hurwitzZeta (P + 2) 5 := by
      unfold hurwitzZeta; rw [tsum_mul_left]
    have hz_le : hurwitzZeta (P + 2) 5 ≤ 4 / (5 : ℝ) ^ (P + 1) := by
      have hsand := (hurwitzZeta_integral_sandwich (by omega : 2 ≤ P + 2) (by norm_num : (0 : ℝ) < 5)).2
      have h1 : 1 / (5 : ℝ) ^ (P + 2) ≤ 1 / (5 : ℝ) ^ (P + 1) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      have h2 : 1 / ((((P + 2 : ℕ) : ℝ) - 1) * (5 : ℝ) ^ (P + 2 - 1)) ≤ 1 / (5 : ℝ) ^ (P + 1) := by
        have hge1 : (1 : ℝ) ≤ ((P + 2 : ℕ) : ℝ) - 1 := by
          have : (2 : ℝ) ≤ ((P + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ P + 2 by omega)
          linarith
        rw [show P + 2 - 1 = P + 1 by omega]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 5) (P + 1)])
      have hadd : (1 : ℝ) / (5 : ℝ) ^ (P + 1) + 1 / (5 : ℝ) ^ (P + 1) ≤ 4 / (5 : ℝ) ^ (P + 1) := by
        have hpos5 : (0 : ℝ) < (5 : ℝ) ^ (P + 1) := by positivity
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hpos5.le
      linarith
    have hfin := mul_le_mul_of_nonneg_left hz_le (show (0 : ℝ) ≤ ((P + 2 : ℕ) : ℝ) * sTail by positivity)
    linarith [show ((P + 2 : ℕ) : ℝ) * sTail * (4 / (5 : ℝ) ^ (P + 1)) =
      4 * ((P + 2 : ℕ) : ℝ) * sTail / (5 : ℝ) ^ (P + 1) by ring]

end ErdosC83a
