module

public import Wirsing.FixedPointIv
public import Wirsing.EulerMaclaurin
import Wirsing.PoleCert

@[expose] public section

namespace ErdosC83a


lemma choose_add_two_eq (n k : Nat) :
    Nat.choose n (k + 2) = Nat.choose n k * (n - k) * (n - k - 1) / ((k + 1) * (k + 2)) := by
  have h1 : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := by
    have := Nat.choose_succ_right_eq n k
    linarith
  have h2 : Nat.choose n (k + 2) * (k + 2) = Nat.choose n (k + 1) * (n - (k + 1)) := by
    have := Nat.choose_succ_right_eq n (k + 1)
    linarith
  have h3 : Nat.choose n (k + 2) * ((k + 1) * (k + 2)) = Nat.choose n k * (n - k) * (n - k - 1) := by
    have hsub : n - (k + 1) = n - k - 1 := by omega
    calc Nat.choose n (k + 2) * ((k + 1) * (k + 2))
        = (Nat.choose n (k + 2) * (k + 2)) * (k + 1) := by ring
      _ = (Nat.choose n (k + 1) * (n - (k + 1))) * (k + 1) := by rw [h2]
      _ = (Nat.choose n (k + 1) * (k + 1)) * (n - k - 1) := by rw [hsub]; ring
      _ = Nat.choose n k * (n - k) * (n - k - 1) := by rw [h1]
  rw [← h3, Nat.mul_div_cancel _ (by positivity)]

def bernEvenDotGo (n i rem : Nat) (c : Nat) (bs : List Int) (acc : Int) : Int :=
  match rem, bs with
  | 0, _ => acc
  | _, [] => acc
  | rem' + 1, b :: rest =>
      let acc' := acc + Int.ofNat c * b
      let c' := c * (n - 2 * i) * (n - 2 * i - 1) / ((2 * i + 1) * (2 * i + 2))
      bernEvenDotGo n (i + 1) rem' c' rest acc'

lemma bernEvenDotGo_eq (n : Nat) :
    ∀ (rem i : Nat) (bs : List Int) (acc : Int),
      rem ≤ bs.length →
      bernEvenDotGo n i rem (Nat.choose n (2 * i)) bs acc =
        acc + ∑ j ∈ Finset.range rem, Int.ofNat (Nat.choose n (2 * (i + j))) * bs.getD j 0 := by
  intro rem
  induction rem with
  | zero =>
      intro i bs acc _
      simp [bernEvenDotGo]
  | succ rem' ih =>
      intro i bs acc hlen
      cases bs with
      | nil => simp at hlen
      | cons b rest =>
          simp only [bernEvenDotGo, List.length_cons] at hlen ⊢
          have hc' : Nat.choose n (2 * i) * (n - 2 * i) * (n - 2 * i - 1) / ((2 * i + 1) * (2 * i + 2)) =
              Nat.choose n (2 * (i + 1)) := by
            have := choose_add_two_eq n (2 * i)
            simpa [show 2 * (i + 1) = 2 * i + 2 by omega] using this.symm
          rw [hc', ih (i + 1) rest _ (by omega), Finset.sum_range_succ']
          simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
          have hsum_congr :
              ∑ j ∈ Finset.range rem', Int.ofNat (Nat.choose n (2 * (i + 1 + j))) * rest.getD j 0 =
              ∑ j ∈ Finset.range rem', Int.ofNat (Nat.choose n (2 * (i + (j + 1)))) * rest.getD j 0 := by
            apply Finset.sum_congr rfl
            intro j _
            congr 3; omega
          rw [hsum_congr]
          ring

def checkBernRow (D : Nat) (bEven : List Int) (r : Nat) : Bool :=
  bernEvenDotGo (2 * r + 1) 0 (r + 1) 1 bEven 0 == Int.ofNat ((2 * r + 1) * (D / 2))

def checkBernTableGo (D : Nat) (bEven : List Int) (r rem : Nat) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 => checkBernRow D bEven r && checkBernTableGo D bEven (r + 1) rem'

def checkBernTable (D Rmax : Nat) (bEven : List Int) : Bool :=
  decide (0 < D) && decide (D % 2 = 0) && decide (Rmax < bEven.length) &&
    (bEven.getD 0 0 == Int.ofNat D) && checkBernTableGo D bEven 1 Rmax

lemma checkBernTableGo_sound (D : Nat) (bEven : List Int) :
    ∀ (rem r : Nat), checkBernTableGo D bEven r rem = true →
      ∀ k : Nat, r ≤ k → k < r + rem → checkBernRow D bEven k = true := by
  intro rem
  induction rem with
  | zero => intro r _ k h1 h2; omega
  | succ rem' ih =>
      intro r h k h1 h2
      simp only [checkBernTableGo, Bool.and_eq_true] at h
      by_cases hkr : k = r
      · subst hkr; exact h.1
      · exact ih (r + 1) h.2 k (by omega) (by omega)

theorem checkBernTable_sound {D Rmax : Nat} {bEven : List Int}
    (hcheck : checkBernTable D Rmax bEven = true) :
    0 < D ∧ D % 2 = 0 ∧
      ∀ r : Nat, r ≤ Rmax → (bernoulli (2 * r) : ℝ) = (bEven.getD r 0 : ℝ) / (D : ℝ) := by
  simp only [checkBernTable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  obtain ⟨⟨⟨⟨hDpos, hDeven⟩, hlen⟩, hb0⟩, hrows⟩ := hcheck
  refine ⟨hDpos, hDeven, ?_⟩
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hD2 : (2 : ℝ) * ((D / 2 : Nat) : ℝ) = (D : ℝ) := by
    have hnat : 2 * (D / 2) = D := by omega
    exact_mod_cast hnat
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
      intro hr
      cases r with
      | zero =>
          simp only [Nat.mul_zero, bernoulli_zero, Rat.cast_one, hb0, Int.ofNat_eq_natCast, Int.cast_natCast]
          exact (div_self hDR.ne').symm
      | succ r0 =>
          set r1 := r0 + 1
          have hrow := checkBernTableGo_sound D bEven Rmax 1 hrows r1 (by omega) (by omega)
          simp only [checkBernRow, beq_iff_eq] at hrow
          have hdot := bernEvenDotGo_eq (2 * r1 + 1) (r1 + 1) 0 bEven 0 (by omega)
          simp only [Nat.mul_zero, Nat.choose_zero_right, zero_add] at hdot
          rw [hdot] at hrow
          have hsbQ : ∑ j ∈ Finset.range (2 * r1 + 1), ((Nat.choose (2 * r1 + 1) j : Nat) : ℚ) * bernoulli j = 0 := by
            simp
          have hsbR : ∑ j ∈ Finset.range (2 * r1 + 1), ((Nat.choose (2 * r1 + 1) j : Nat) : ℝ) * (bernoulli j : ℝ) = 0 := by
            have h := congrArg (Rat.cast (K := ℝ)) hsbQ
            simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zero] at h
            exact h
          have hsplit :
              ∑ j ∈ Finset.range (2 * r1 + 1), ((Nat.choose (2 * r1 + 1) j : Nat) : ℝ) * (bernoulli j : ℝ) =
                ((2 * r1 + 1 : Nat) : ℝ) * (-1 / 2 : ℝ) +
                  ∑ i ∈ Finset.range (r1 + 1), ((Nat.choose (2 * r1 + 1) (2 * i) : Nat) : ℝ) * (bernoulli (2 * i) : ℝ) := by
            have hdecomp : ∀ m : Nat, 1 ≤ m →
                ∑ j ∈ Finset.range (2 * m + 1), ((Nat.choose (2 * r1 + 1) j : Nat) : ℝ) * (bernoulli j : ℝ) =
                  ((2 * r1 + 1 : Nat) : ℝ) * (-1 / 2 : ℝ) +
                    ∑ i ∈ Finset.range (m + 1), ((Nat.choose (2 * r1 + 1) (2 * i) : Nat) : ℝ) * (bernoulli (2 * i) : ℝ) := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base =>
                  simp only [Nat.mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
                    Nat.choose_one_right, bernoulli_one]
                  ring
              | succ k hk ihk =>
                  have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
                  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ihk]
                  conv_rhs => rw [Finset.sum_range_succ]
                  have hodd : (bernoulli (2 * k + 1) : ℝ) = 0 := by
                    have := bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)
                    simp [this]
                  have hev : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
                  rw [hodd, mul_zero, add_zero, hev]
                  ring
            exact hdecomp r1 (by omega)
          rw [hsplit] at hsbR
          have hrowR : ∑ i ∈ Finset.range (r1 + 1),
              ((Nat.choose (2 * r1 + 1) (2 * i) : Nat) : ℝ) * ((bEven.getD i 0 : ℝ) / (D : ℝ)) =
              ((2 * r1 + 1 : Nat) : ℝ) * (1 / 2 : ℝ) := by
            have hR : ((∑ i ∈ Finset.range (r1 + 1), Int.ofNat (Nat.choose (2 * r1 + 1) (2 * i)) * bEven.getD i 0 : Int) : ℝ) =
                ((Int.ofNat ((2 * r1 + 1) * (D / 2)) : Int) : ℝ) := by exact_mod_cast hrow
            simp only [Int.cast_sum, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul] at hR
            have hdiv := congrArg (fun z : ℝ => z / (D : ℝ)) hR
            rw [Finset.sum_div] at hdiv
            have hlhs : ∑ i ∈ Finset.range (r1 + 1),
                ((Nat.choose (2 * r1 + 1) (2 * i) : Nat) : ℝ) * (bEven.getD i 0 : ℝ) / (D : ℝ) =
                ∑ i ∈ Finset.range (r1 + 1),
                  ((Nat.choose (2 * r1 + 1) (2 * i) : Nat) : ℝ) * ((bEven.getD i 0 : ℝ) / (D : ℝ)) := by
              apply Finset.sum_congr rfl; intro i _; ring
            rw [hlhs] at hdiv
            rw [hdiv]
            have hDne : (D : ℝ) ≠ 0 := hDR.ne'
            field_simp [hDne]
            linarith [hD2]
          rw [Finset.sum_range_succ] at hsbR hrowR
          have hpref :
              ∑ i ∈ Finset.range r1, ((Nat.choose (2 * r1 + 1) (2 * i) : Nat) : ℝ) * (bernoulli (2 * i) : ℝ) =
              ∑ i ∈ Finset.range r1, ((Nat.choose (2 * r1 + 1) (2 * i) : Nat) : ℝ) * ((bEven.getD i 0 : ℝ) / (D : ℝ)) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hi' : i < r1 := Finset.mem_range.1 hi
            rw [ih i hi' (by omega)]
          rw [hpref] at hsbR
          have hch : Nat.choose (2 * r1 + 1) (2 * r1) = 2 * r1 + 1 := by
            rw [Nat.choose_symm_add]
            simp
          have hch_pos : (0 : ℝ) < ((Nat.choose (2 * r1 + 1) (2 * r1) : Nat) : ℝ) := by
            rw [hch]; positivity
          nlinarith

def bernTriAbsGo (n i rem : Nat) (c : Nat) (bs : List Int) (acc : Nat) : Nat :=
  match rem, bs with
  | 0, _ => acc
  | _, [] => acc
  | rem' + 1, b :: rest =>
      let acc' := acc + c * b.natAbs
      let c' := c * (n - 2 * i) * (n - 2 * i - 1) / ((2 * i + 1) * (2 * i + 2))
      bernTriAbsGo n (i + 1) rem' c' rest acc'

lemma bernTriAbsGo_eq (n : Nat) :
    ∀ (rem i : Nat) (bs : List Int) (acc : Nat),
      rem ≤ bs.length →
      bernTriAbsGo n i rem (Nat.choose n (2 * i)) bs acc =
        acc + ∑ j ∈ Finset.range rem, Nat.choose n (2 * (i + j)) * (bs.getD j 0).natAbs := by
  intro rem
  induction rem with
  | zero => intro i bs acc _; simp [bernTriAbsGo]
  | succ rem' ih =>
      intro i bs acc hlen
      cases bs with
      | nil => simp at hlen
      | cons b rest =>
          simp only [bernTriAbsGo, List.length_cons] at hlen ⊢
          have hc' : Nat.choose n (2 * i) * (n - 2 * i) * (n - 2 * i - 1) / ((2 * i + 1) * (2 * i + 2)) =
              Nat.choose n (2 * (i + 1)) := by
            have := choose_add_two_eq n (2 * i)
            simpa [show 2 * (i + 1) = 2 * i + 2 by omega] using this.symm
          rw [hc', ih (i + 1) rest _ (by omega), Finset.sum_range_succ']
          simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
          have hsum_congr :
              ∑ j ∈ Finset.range rem', Nat.choose n (2 * (i + 1 + j)) * (rest.getD j 0).natAbs =
              ∑ j ∈ Finset.range rem', Nat.choose n (2 * (i + (j + 1))) * (rest.getD j 0).natAbs := by
            apply Finset.sum_congr rfl; intro j _; congr 3; omega
          rw [hsum_congr]
          ring

def bernTriangleNum (D R : Nat) (bEven : List Int) : Nat :=
  (2 * R) * (D / 2) + bernTriAbsGo (2 * R) 0 (R + 1) 1 bEven 0

theorem bernTriangleBound_eq_div {D Rmax R : Nat} {bEven : List Int}
    (hcheck : checkBernTable D Rmax bEven = true) (hR : 1 ≤ R) (hRle : R ≤ Rmax) :
    bernTriangleBound (2 * R) = (bernTriangleNum D R bEven : ℝ) / (D : ℝ) := by
  obtain ⟨hDpos, hDeven, hb⟩ := checkBernTable_sound hcheck
  have hlen : Rmax < bEven.length := by
    simp only [checkBernTable, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    exact hcheck.1.1.2
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hD2 : (2 : ℝ) * ((D / 2 : Nat) : ℝ) = (D : ℝ) := by
    have hnat : 2 * (D / 2) = D := by omega
    exact_mod_cast hnat
  unfold bernTriangleBound bernTriangleNum
  have hdot := bernTriAbsGo_eq (2 * R) (R + 1) 0 bEven 0 (by omega)
  simp only [Nat.mul_zero, Nat.choose_zero_right, zero_add] at hdot
  rw [hdot]
  have hdecomp : ∀ m : Nat, 1 ≤ m →
      ∑ j ∈ Finset.range (2 * m + 1), ((Nat.choose (2 * R) j : Nat) : ℝ) * |(bernoulli j : ℝ)| =
        ((2 * R : Nat) : ℝ) * (1 / 2 : ℝ) +
          ∑ i ∈ Finset.range (m + 1), ((Nat.choose (2 * R) (2 * i) : Nat) : ℝ) * |(bernoulli (2 * i) : ℝ)| := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
        simp only [Nat.mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.choose_one_right, bernoulli_one]
        norm_num
        ring
    | succ k hk ihk =>
        have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ihk]
        conv_rhs => rw [Finset.sum_range_succ]
        have hodd : (bernoulli (2 * k + 1) : ℝ) = 0 := by
          have := bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)
          simp [this]
        have hev : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [hodd, abs_zero, mul_zero, add_zero, hev]
        ring
  rw [hdecomp R hR]
  have hsum_eq :
      ∑ i ∈ Finset.range (R + 1), ((Nat.choose (2 * R) (2 * i) : Nat) : ℝ) * |(bernoulli (2 * i) : ℝ)| =
      (∑ i ∈ Finset.range (R + 1), ((Nat.choose (2 * R) (2 * i) * (bEven.getD i 0).natAbs : Nat) : ℝ)) / (D : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_le : i ≤ Rmax := by have := Finset.mem_range.1 hi; omega
    rw [hb i hi_le, abs_div, abs_of_pos hDR]
    have habs : |(bEven.getD i 0 : ℝ)| = ((bEven.getD i 0).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs, Nat.cast_mul]
    ring
  rw [hsum_eq]
  push_cast
  have hDne : (D : ℝ) ≠ 0 := hDR.ne'
  field_simp [hDne]
  nlinarith [hD2]

theorem emCoeff_ivMem {D Rmax r : Nat} {bEven : List Int}
    (hcheck : checkBernTable D Rmax bEven = true) (hr : r ≤ Rmax) :
    IvMem (ivFrac (bEven.getD r 0) (D * Nat.factorial (2 * r)))
      (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) := by
  obtain ⟨hDpos, _, hb⟩ := checkBernTable_sound hcheck
  have hden_pos : 0 < D * Nat.factorial (2 * r) := Nat.mul_pos hDpos (Nat.factorial_pos _)
  have hmem := ivFrac_mem (bEven.getD r 0) hden_pos
  have heq : ((bEven.getD r 0 : Int) : ℝ) / ((D * Nat.factorial (2 * r) : Nat) : ℝ) =
      bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ) := by
    unfold bernNumR
    rw [hb r hr, Nat.cast_mul, div_div]
  rwa [heq] at hmem

end ErdosC83a
