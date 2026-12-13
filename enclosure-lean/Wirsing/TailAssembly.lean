module

public import Wirsing.ShardHelpers

@[expose] public section

namespace ErdosC83a


lemma addTailP_spec {s mTail : Nat} (hs : 2 ≤ s) (hmTail : 5 ≤ mTail)
    {acc : List Iv} {f : Nat → ℝ} {remHi : Int} {rrem : ℝ}
    {dpIv : Iv} {rdp : ℝ} {z5s : List Iv} {pow5s : List Nat}
    (hlen : acc.length = mTail) (hlenZ : mTail ≤ z5s.length) (hlenP : mTail < pow5s.length)
    (hacc : IvListMem acc f) (hrem : rrem * scaleR ≤ (remHi : ℝ)) (hdp : IvMem dpIv rdp)
    (hz : ∀ j : Nat, j < mTail → IvMem (z5s.getD j ivZero) ((5 : ℝ) ^ (s + j) * hurwitzZeta (s + j) (11 / 2)))
    (hp5 : ∀ j : Nat, j ≤ mTail → pow5s.getD j 0 = 5 ^ (s + j)) :
    let res := addTailP acc remHi dpIv z5s pow5s s
    res.1.length = mTail ∧
    IvListMem res.1
      (fun m => f m + rdp * ((-1 : ℝ) ^ m * ((Nat.choose (s + m - 1) m : Nat) : ℝ) * hurwitzZeta (s + m) (11 / 2))) ∧
    (rrem + |rdp| * (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (s + mTail - 1) mTail : Nat) : ℝ) /
      ((5 : ℝ) ^ (s + mTail) * (2 : ℝ) ^ (mTail - 1)))) * scaleR ≤ (res.2 : ℝ) := by
  have hgo := addTailPGo_spec hs dpIv rdp hdp acc f 0 z5s pow5s (by omega) (by omega) hacc
    (fun j hj => by simpa [Nat.add_zero] using hz j (by omega))
    (fun j hj => by simpa [Nat.add_zero] using hp5 j (by omega))
  dsimp only [addTailP]
  simp only [Nat.choose_zero_right, Nat.zero_add, hlen] at hgo ⊢
  refine ⟨hgo.1, hgo.2.1, ?_⟩
  have hbn : (addTailPGo s 0 1 acc dpIv z5s pow5s).2 = Nat.choose (s + mTail - 1) mTail := hgo.2.2
  have hp5m : pow5s.getD mTail 1 = 5 ^ (s + mTail) := by
    have hlt : mTail < pow5s.length := hlenP
    have h0 := hp5 mTail le_rfl
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at h0 ⊢
    simpa using h0
  rw [hbn, hp5m]
  have hden_pos : 0 < (5 ^ (s + mTail)) <<< (mTail - 1) := by
    rw [Nat.shiftLeft_eq]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hdenR : (((5 ^ (s + mTail)) <<< (mTail - 1) : Nat) : ℝ) =
      (5 : ℝ) ^ (s + mTail) * (2 : ℝ) ^ (mTail - 1) := by
    rw [Nat.shiftLeft_eq]; push_cast; ring
  have hdenR_pos : (0 : ℝ) < (5 : ℝ) ^ (s + mTail) * (2 : ℝ) ^ (mTail - 1) := by positivity
  have hcd := le_cdiv_mul (ivAbsHi dpIv * Int.ofNat ((4 * mTail + 1) * Nat.choose (s + mTail - 1) mTail)) hden_pos
  have hcast : ((ivAbsHi dpIv * Int.ofNat ((4 * mTail + 1) * Nat.choose (s + mTail - 1) mTail) : Int) : ℝ) =
      (ivAbsHi dpIv : ℝ) * (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (s + mTail - 1) mTail : Nat) : ℝ)) := by
    rw [Int.ofNat_eq_natCast]; push_cast; ring
  rw [hcast, hdenR] at hcd
  have habs := abs_le_ivAbsHi hdp
  have hmul : (|rdp| * scaleR) * (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (s + mTail - 1) mTail : Nat) : ℝ)) ≤
      (ivAbsHi dpIv : ℝ) * (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (s + mTail - 1) mTail : Nat) : ℝ)) :=
    mul_le_mul_of_nonneg_right habs (by positivity)
  have hrew : |rdp| * (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (s + mTail - 1) mTail : Nat) : ℝ) /
      ((5 : ℝ) ^ (s + mTail) * (2 : ℝ) ^ (mTail - 1))) * scaleR *
      ((5 : ℝ) ^ (s + mTail) * (2 : ℝ) ^ (mTail - 1)) =
      (|rdp| * scaleR) * (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (s + mTail - 1) mTail : Nat) : ℝ)) := by
    field_simp [hdenR_pos.ne']
  have hstep : |rdp| * (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (s + mTail - 1) mTail : Nat) : ℝ) /
      ((5 : ℝ) ^ (s + mTail) * (2 : ℝ) ^ (mTail - 1))) * scaleR ≤
      (cdiv (ivAbsHi dpIv * Int.ofNat ((4 * mTail + 1) * Nat.choose (s + mTail - 1) mTail))
        ((5 ^ (s + mTail)) <<< (mTail - 1)) : ℝ) := by
    nlinarith [hcd, hmul, hrew, hdenR_pos]
  rw [add_mul, Int.cast_add]
  linarith

theorem runTailSlice_spec {mTail : Nat} (hmTail : 5 ≤ mTail) :
    ∀ (ds : List Iv) (s : Nat) (dCoeff : Nat → ℝ) (z5s : List Iv) (pow5s : List Nat)
      (acc : List Iv) (f : Nat → ℝ) (remHi : Int) (rrem : ℝ),
      2 ≤ s →
      acc.length = mTail →
      ds.length + mTail ≤ z5s.length →
      ds.length + mTail ≤ pow5s.length →
      IvListMem acc f →
      rrem * scaleR ≤ (remHi : ℝ) →
      (∀ i : Nat, i < ds.length → IvMem (ds.getD i ivZero) (dCoeff (s + i))) →
      (∀ j : Nat, j < ds.length + mTail →
        IvMem (z5s.getD j ivZero) ((5 : ℝ) ^ (s + j) * hurwitzZeta (s + j) (11 / 2))) →
      (∀ j : Nat, j ≤ ds.length + mTail → pow5s.getD j 0 = 5 ^ (s + j)) →
      let res := runTailSlice mTail s ds z5s pow5s (acc, remHi)
      res.1.length = mTail ∧
      IvListMem res.1
        (fun m => f m + ∑ i ∈ Finset.range ds.length, dCoeff (s + i) *
          ((-1 : ℝ) ^ m * ((Nat.choose (s + i + m - 1) m : Nat) : ℝ) * hurwitzZeta (s + i + m) (11 / 2))) ∧
      (rrem + ∑ i ∈ Finset.range ds.length, |dCoeff (s + i)| *
        (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (s + i + mTail - 1) mTail : Nat) : ℝ) /
          ((5 : ℝ) ^ (s + i + mTail) * (2 : ℝ) ^ (mTail - 1)))) * scaleR ≤ (res.2 : ℝ)
  | [], _, _, _, _, acc, _, remHi, _, _, hlen, _, _, hacc, hrem, _, _, _ => by
      exact ⟨hlen, by simpa [runTailSlice] using hacc, by simpa [runTailSlice] using hrem⟩
  | dp :: restD, s, dCoeff, z5s, pow5s, acc, f, remHi, rrem, hs, hlen, hlenZ, hlenP, hacc, hrem, hds, hz, hp5 => by
      simp only [runTailSlice, List.length_cons] at hlenZ hlenP hz hp5 ⊢
      have hdp0 : IvMem dp (dCoeff s) := by simpa using hds 0 (by simp)
      have hadd := addTailP_spec hs hmTail hlen (by omega) (by omega) hacc hrem hdp0
        (fun j hj => hz j (by omega)) (fun j hj => hp5 j (by omega))
      have hds_rest : ∀ i : Nat, i < restD.length → IvMem (restD.getD i ivZero) (dCoeff (s + 1 + i)) := by
        intro i hi
        have := hds (i + 1) (by simp; omega)
        have hidx : s + (i + 1) = s + 1 + i := by omega
        rw [hidx] at this; simpa using this
      have hz_tail : ∀ j : Nat, j < restD.length + mTail →
          IvMem (z5s.tail.getD j ivZero) ((5 : ℝ) ^ (s + 1 + j) * hurwitzZeta (s + 1 + j) (11 / 2)) := by
        intro j hj
        have := hz (j + 1) (by omega)
        have hidx : s + (j + 1) = s + 1 + j := by omega
        rw [hidx] at this
        cases z5s with
        | nil => simp at hlenZ
        | cons _ _ => simpa using this
      have hp5_tail : ∀ j : Nat, j ≤ restD.length + mTail → pow5s.tail.getD j 0 = 5 ^ (s + 1 + j) := by
        intro j hj
        have := hp5 (j + 1) (by omega)
        have hidx : s + (j + 1) = s + 1 + j := by omega
        rw [hidx] at this
        cases pow5s with
        | nil => simp at hlenP
        | cons _ _ => simpa using this
      have hrec := runTailSlice_spec hmTail restD (s + 1) dCoeff z5s.tail pow5s.tail _ _ _ _
        (by omega) hadd.1 (by cases z5s <;> simp at hlenZ ⊢; omega) (by cases pow5s <;> simp at hlenP ⊢; omega)
        hadd.2.1 hadd.2.2 hds_rest hz_tail hp5_tail
      refine ⟨hrec.1, ?_, ?_⟩
      · intro m hm
        have hmem := hrec.2.1 m hm
        convert hmem using 1
        dsimp only
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero]
        have hcongr :
            ∑ i ∈ Finset.range restD.length, dCoeff (s + 1 + i) *
              ((-1 : ℝ) ^ m * ((Nat.choose (s + 1 + i + m - 1) m : Nat) : ℝ) * hurwitzZeta (s + 1 + i + m) (11 / 2)) =
            ∑ i ∈ Finset.range restD.length, dCoeff (s + (i + 1)) *
              ((-1 : ℝ) ^ m * ((Nat.choose (s + (i + 1) + m - 1) m : Nat) : ℝ) * hurwitzZeta (s + (i + 1) + m) (11 / 2)) := by
          apply Finset.sum_congr rfl
          intro i _
          have h1 : s + 1 + i = s + (i + 1) := by omega
          rw [h1]
        rw [hcongr]; ring
      · convert hrec.2.2 using 2
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero]
        have hcongr :
            ∑ i ∈ Finset.range restD.length, |dCoeff (s + 1 + i)| *
              (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (s + 1 + i + mTail - 1) mTail : Nat) : ℝ) /
                ((5 : ℝ) ^ (s + 1 + i + mTail) * (2 : ℝ) ^ (mTail - 1))) =
            ∑ i ∈ Finset.range restD.length, |dCoeff (s + (i + 1))| *
              (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (s + (i + 1) + mTail - 1) mTail : Nat) : ℝ) /
                ((5 : ℝ) ^ (s + (i + 1) + mTail) * (2 : ℝ) ^ (mTail - 1))) := by
          apply Finset.sum_congr rfl
          intro i _
          have h1 : s + 1 + i = s + (i + 1) := by omega
          rw [h1]
        rw [hcongr]; ring

lemma mul_three_halves_deriv_eq (tailA : Nat → ℝ) {mTail M : Nat} (hm : 1 ≤ mTail) (hmM : mTail < M) (u : ℝ) :
    let G3 : Nat → ℝ := fun j =>
      if j < mTail then (if j + 1 < mTail then (3 / 2 : ℝ) * tailA (j + 1) else 0) + tailA j else 0
    ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G3 (m - 1) * u ^ (m - 1) =
      (∑ m ∈ Finset.range mTail, tailA m * u ^ m) +
        (3 / 2 + u) * (∑ m ∈ Finset.Ico 1 mTail, (m : ℝ) * tailA m * u ^ (m - 1)) := by
  intro G3
  have hsub : Finset.Ico 1 (mTail + 1) ⊆ Finset.Ico 1 M := fun m h => by
    simp only [Finset.mem_Ico] at h ⊢; omega
  have htrim : ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G3 (m - 1) * u ^ (m - 1) =
      ∑ m ∈ Finset.Ico 1 (mTail + 1), (m : ℝ) * G3 (m - 1) * u ^ (m - 1) := by
    rw [← Finset.sum_subset hsub]
    intro m hm hnot
    simp only [Finset.mem_Ico] at hm hnot
    dsimp [G3]
    have hng : ¬ (m - 1 < mTail) := by omega
    simp only [hng, ↓reduceIte]; ring
  rw [htrim]
  have hIco_split : Finset.Ico 1 (mTail + 1) = insert mTail (Finset.Ico 1 mTail) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco_split, Finset.sum_insert (by simp)]
  have hlast : (mTail : ℝ) * G3 (mTail - 1) * u ^ (mTail - 1) = (mTail : ℝ) * tailA (mTail - 1) * u ^ (mTail - 1) := by
    dsimp [G3]
    have h1 : mTail - 1 < mTail := by omega
    have h2 : ¬ (mTail - 1 + 1 < mTail) := by omega
    simp only [h1, h2, ↓reduceIte, zero_add]
  rw [hlast]
  have hmid : ∑ m ∈ Finset.Ico 1 mTail, (m : ℝ) * G3 (m - 1) * u ^ (m - 1) =
      (3 / 2 : ℝ) * (∑ m ∈ Finset.Ico 1 mTail, (m : ℝ) * tailA m * u ^ (m - 1)) +
        ∑ m ∈ Finset.Ico 1 mTail, (m : ℝ) * tailA (m - 1) * u ^ (m - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_Ico] at hm
    dsimp [G3]
    have h1 : m - 1 < mTail := by omega
    have h3 : m - 1 + 1 = m := by omega
    simp only [h1, h3, hm.2, ↓reduceIte]; ring
  rw [hmid]
  have hcomb : (mTail : ℝ) * tailA (mTail - 1) * u ^ (mTail - 1) +
      ∑ m ∈ Finset.Ico 1 mTail, (m : ℝ) * tailA (m - 1) * u ^ (m - 1) =
      ∑ j ∈ Finset.range mTail, ((j : ℝ) + 1) * tailA j * u ^ j := by
    have hbij : ∑ m ∈ Finset.Ico 1 (mTail + 1), (m : ℝ) * tailA (m - 1) * u ^ (m - 1) =
        ∑ j ∈ Finset.range mTail, ((j : ℝ) + 1) * tailA j * u ^ j := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Ico] at hm; simp only [Finset.mem_range]; omega
      · intro m1 h1 m2 h2 heq; simp only [Finset.mem_Ico] at h1 h2; omega
      · intro j hj; simp only [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        have hcast : ((m - 1 : Nat) : ℝ) + 1 = (m : ℝ) := by rw [Nat.cast_sub hm.1, Nat.cast_one]; ring
        rw [hcast]
    rw [hIco_split, Finset.sum_insert (by simp)] at hbij
    exact hbij
  have hsplit_u : ∑ j ∈ Finset.range mTail, ((j : ℝ) + 1) * tailA j * u ^ j =
      (∑ j ∈ Finset.range mTail, tailA j * u ^ j) +
        u * ∑ m ∈ Finset.Ico 1 mTail, (m : ℝ) * tailA m * u ^ (m - 1) := by
    have hrange : Finset.range mTail = insert 0 (Finset.Ico 1 mTail) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hu_sum : u * ∑ m ∈ Finset.Ico 1 mTail, (m : ℝ) * tailA m * u ^ (m - 1) =
        ∑ m ∈ Finset.Ico 1 mTail, (m : ℝ) * tailA m * u ^ m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.1 hm).1
      have hp : u ^ m = u * u ^ (m - 1) := by conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      rw [hp]; ring
    rw [hu_sum, hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, zero_add, one_mul, pow_zero]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro m _; ring
  linarith

theorem master_cert_discharge {poles : List (Int × Nat × Nat)} (hval : polesValid poles)
    {M P mTail : Nat} (hP : 1 ≤ P) (hmTail : 5 ≤ mTail) (hmM : mTail < M)
    {lamInt rem1Hi rem2AHi rem2BHi tailRemHi macTailAll : Int}
    {gTotal : List Iv} {G1 G2A G2B : Nat → ℝ} {rem1 rem2A rem2B : ℝ}
    (hlenG : gTotal.length = M - 1)
    (hphi_ge7 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 7 ≤ phiHat poles x)
    (herr1 : ∀ u : ℝ, |u| ≤ 1 / 2 →
      |((lamInt : ℝ) / scaleR) * phiHat poles (1 / 2 + u) -
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)| ≤ rem1)
    (herr2A : ∀ u : ℝ, |u| ≤ 1 / 2 →
      |(∑ k ∈ Finset.Icc 1 4, (((k - 1 : Nat) : ℝ) * (poles.map poleAlpha).sum) / ((1 / 2 + u) + (k : ℝ)) ^ 2) -
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2A (m - 1) * u ^ (m - 1)| ≤ rem2A)
    (herr2B : ∀ u : ℝ, |u| ≤ 1 / 2 →
      |(∑ k ∈ Finset.Icc 1 4, (poles.map fun q => -(poleAlpha q * (((k - 1 : Nat) : ℝ) + 1 / poleBeta q)) /
          ((1 / 2 + u) + (k : ℝ) + 1 / poleBeta q) ^ 2).sum) -
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2B (m - 1) * u ^ (m - 1)| ≤ rem2B)
    (hrem1 : rem1 * scaleR ≤ (rem1Hi : ℝ))
    (hrem2A : rem2A * scaleR ≤ (rem2AHi : ℝ))
    (hrem2B : rem2B * scaleR ≤ (rem2BHi : ℝ))
    (htailRem :
      (∑ p ∈ Finset.range P,
        |(poles.map fun q => poleAlpha q * ((-1 : ℝ) ^ p / poleBeta q ^ (p + 1))).sum| *
          (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (p + 2 + mTail - 1) mTail : Nat) : ℝ) /
            ((5 : ℝ) ^ (p + 2 + mTail) * (2 : ℝ) ^ (mTail - 1)))) * scaleR ≤ (tailRemHi : ℝ))
    (hmacTail : (poles.map fun q => |poleAlpha q| / poleBeta q ^ (P + 1)).sum * scaleR ≤ (macTailAll : ℝ))
    (hgTotal : IvListMem gTotal (fun j =>
      let tailA := fun m => ∑ p ∈ Finset.range P,
        (poles.map fun q => poleAlpha q * ((-1 : ℝ) ^ p / poleBeta q ^ (p + 1))).sum *
          ((-1 : ℝ) ^ m * ((Nat.choose (p + 2 + m - 1) m : Nat) : ℝ) * hurwitzZeta (p + 2 + m) (11 / 2))
      G1 j + G2A j + G2B j +
        (if j < mTail then (if j + 1 < mTail then (3 / 2 : ℝ) * tailA (j + 1) else 0) + tailA j else 0)))
    (hloCheck :
      7 * 30366300289873265859744812190155623311087735225365789518824548146722699529424691098434081193436363681109827226371061693847461485974580131606526538181823787913244613989647642974095044629375949048702977287725110583351759220 *
        Int.ofNat (1 <<< scaleBits) <
      (7 * lamInt - (seriesTailBoundGo 1 gTotal 0 + rem1Hi + rem2AHi + rem2BHi + tailRemHi +
        cdiv (Int.ofNat (4 * (P + 2)) * macTailAll) (5 ^ (P + 1)))) * (10 : Int) ^ 221)
    (hhiCheck :
      (7 * lamInt + (seriesTailBoundGo 1 gTotal 0 + rem1Hi + rem2AHi + rem2BHi + tailRemHi +
        cdiv (Int.ofNat (4 * (P + 2)) * macTailAll) (5 ^ (P + 1)))) * (10 : Int) ^ 221 <
      7 * 30366300289873265859744812190155623311087735225365789518824548146722699529424691098434081193436363681109827226371061693847461485974580131606526538181823787913244613989647642974095044629375949048702977287725110583351759221 *
        Int.ofNat (1 <<< scaleBits)) :
    (∀ (f h : ℝ → ℝ) (eigLam : ℝ),
      ContinuousOn h (Set.Icc 0 1) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t => (1 + t) * f t) (h x) x) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, gkwOp f x = -eigLam * f x) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x) →
      (∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < h x) →
      wirsingLo < eigLam ∧ eigLam < wirsingHi) ∧
    (∃ K₁ K₂ : ℝ, 0 < K₁ ∧ K₁ ≤ K₂ ∧
      ∀ n : ℕ,
        (∃ x ∈ Set.Icc (0 : ℝ) 1, K₁ * wirsingLo ^ n ≤ |gaussKuzminErr n x|) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |gaussKuzminErr n x| ≤ K₂ * wirsingHi ^ n)) := by
  set dCoeff : Nat → ℝ := fun p =>
    (poles.map fun q => poleAlpha q * ((-1 : ℝ) ^ p / poleBeta q ^ (p + 1))).sum
  set tailA : Nat → ℝ := fun m =>
    ∑ p ∈ Finset.range P, dCoeff p *
      ((-1 : ℝ) ^ m * ((Nat.choose (p + 2 + m - 1) m : Nat) : ℝ) * hurwitzZeta (p + 2 + m) (11 / 2))
  set G3 : Nat → ℝ := fun j =>
    if j < mTail then (if j + 1 < mTail then (3 / 2 : ℝ) * tailA (j + 1) else 0) + tailA j else 0
  set Gtot : Nat → ℝ := fun j => G1 j + G2A j + G2B j + G3 j
  set epsInt : Int := seriesTailBoundGo 1 gTotal 0 + rem1Hi + rem2AHi + rem2BHi + tailRemHi +
    cdiv (Int.ofNat (4 * (P + 2)) * macTailAll) (5 ^ (P + 1))
  set lam : ℝ := (lamInt : ℝ) / scaleR
  set eps : ℝ := (epsInt : ℝ) / scaleR
  have hscale := scaleR_pos
  have h10p : (0 : ℝ) < (10 : ℝ) ^ 221 := pow_pos (by norm_num) 221
  have h7s : (0 : ℝ) < 7 * scaleR := mul_pos (by norm_num) hscale
  have hseries := seriesTailBoundGo_sound gTotal 1 (fun m => Gtot (m - 1)) 0 0 le_rfl
    (fun j hj => by simpa [Nat.add_sub_cancel_left] using hgTotal j hj) (by simp)
  rw [zero_add, hlenG] at hseries
  have h5pos : 0 < 5 ^ (P + 1) := Nat.pow_pos (by decide)
  have hmac_le : (4 * ((P + 2 : Nat) : ℝ) * (poles.map fun q => |poleAlpha q| / poleBeta q ^ (P + 1)).sum /
      (5 : ℝ) ^ (P + 1)) * scaleR ≤ (cdiv (Int.ofNat (4 * (P + 2)) * macTailAll) (5 ^ (P + 1)) : ℝ) := by
    have hcd := le_cdiv_mul (Int.ofNat (4 * (P + 2)) * macTailAll) h5pos
    have hcast : ((Int.ofNat (4 * (P + 2)) * macTailAll : Int) : ℝ) =
        ((4 * (P + 2) : Nat) : ℝ) * (macTailAll : ℝ) := by
      rw [Int.ofNat_eq_natCast]; push_cast; ring
    rw [hcast, Nat.cast_pow, Nat.cast_ofNat] at hcd
    have hmul := mul_le_mul_of_nonneg_left hmacTail (show (0 : ℝ) ≤ ((4 * (P + 2) : Nat) : ℝ) by positivity)
    have hrew : (4 * ((P + 2 : Nat) : ℝ) * (poles.map fun q => |poleAlpha q| / poleBeta q ^ (P + 1)).sum /
        (5 : ℝ) ^ (P + 1)) * scaleR * (5 : ℝ) ^ (P + 1) =
        ((4 * (P + 2) : Nat) : ℝ) * ((poles.map fun q => |poleAlpha q| / poleBeta q ^ (P + 1)).sum * scaleR) := by
      push_cast; field_simp [(by positivity : (5 : ℝ) ^ (P + 1) ≠ 0)]
    have h5R : (0 : ℝ) < (5 : ℝ) ^ (P + 1) := by positivity
    nlinarith [hcd, hmul, hrew, h5R]
  have herr_all : ∀ x ∈ Set.Icc (0 : ℝ) 1, |lam * phiHat poles x - wirsingOp (phiHat poles) x| ≤ eps := by
    intro x hx
    set u : ℝ := x - 1 / 2
    have hu : |u| ≤ 1 / 2 := by dsimp only [u]; rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have h12u : 1 / 2 + u = x := by dsimp [u]; ring
    obtain ⟨D_mac, hDmac_abs, hdecomp⟩ := gkw_full_deriv_decomp hval P hP hu
    rw [h12u] at hdecomp
    have herr3A : |(∑ p ∈ Finset.range P, dCoeff p *
          (hurwitzZeta (p + 2) (11 / 2 + u) + (3 / 2 + u) * (-((p + 2 : Nat) : ℝ) * hurwitzZeta (p + 3) (11 / 2 + u)))) -
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G3 (m - 1) * u ^ (m - 1)| ≤
        ∑ p ∈ Finset.range P, |dCoeff p| *
          (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (p + 2 + mTail - 1) mTail : Nat) : ℝ) /
            ((5 : ℝ) ^ (p + 2 + mTail) * (2 : ℝ) ^ (mTail - 1))) := by
      rw [mul_three_halves_deriv_eq tailA (by omega) hmM u]
      have hswap1 : ∑ m ∈ Finset.range mTail, tailA m * u ^ m =
          ∑ p ∈ Finset.range P, dCoeff p *
            ∑ m ∈ Finset.range mTail, (-1 : ℝ) ^ m * ((Nat.choose (p + 2 + m - 1) m : Nat) : ℝ) *
              hurwitzZeta (p + 2 + m) (11 / 2) * u ^ m := by
        dsimp [tailA]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
      have hswap2 : ∑ m ∈ Finset.Ico 1 mTail, (m : ℝ) * tailA m * u ^ (m - 1) =
          ∑ p ∈ Finset.range P, dCoeff p *
            ∑ m ∈ Finset.Ico 1 mTail, (m : ℝ) * ((-1 : ℝ) ^ m * ((Nat.choose (p + 2 + m - 1) m : Nat) : ℝ) *
              hurwitzZeta (p + 2 + m) (11 / 2)) * u ^ (m - 1) := by
        dsimp [tailA]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro m _; ring
      rw [hswap1, hswap2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
      have hfac : dCoeff p * (hurwitzZeta (p + 2) (11 / 2 + u) + (3 / 2 + u) * (-((p + 2 : Nat) : ℝ) * hurwitzZeta (p + 3) (11 / 2 + u))) -
          (dCoeff p * ∑ m ∈ Finset.range mTail, (-1 : ℝ) ^ m * ((Nat.choose (p + 2 + m - 1) m : Nat) : ℝ) *
              hurwitzZeta (p + 2 + m) (11 / 2) * u ^ m +
            (3 / 2 + u) * (dCoeff p * ∑ m ∈ Finset.Ico 1 mTail, (m : ℝ) * ((-1 : ℝ) ^ m * ((Nat.choose (p + 2 + m - 1) m : Nat) : ℝ) *
              hurwitzZeta (p + 2 + m) (11 / 2)) * u ^ (m - 1))) =
          dCoeff p * ((hurwitzZeta (p + 2) (11 / 2 + u) -
              ∑ m ∈ Finset.range mTail, (-1 : ℝ) ^ m * ((Nat.choose (p + 2 + m - 1) m : Nat) : ℝ) *
                hurwitzZeta (p + 2 + m) (11 / 2) * u ^ m) +
            (3 / 2 + u) * (-((p + 2 : Nat) : ℝ) * hurwitzZeta (p + 2 + 1) (11 / 2 + u) -
              ∑ m ∈ Finset.Ico 1 mTail, (m : ℝ) * ((-1 : ℝ) ^ m * ((Nat.choose (p + 2 + m - 1) m : Nat) : ℝ) *
                hurwitzZeta (p + 2 + m) (11 / 2)) * u ^ (m - 1))) := by ring
      rw [hfac, abs_mul]
      exact mul_le_mul_of_nonneg_left (hurwitzZeta_mul_deriv_rem_bound (by omega) hmTail hu) (abs_nonneg _)
    have hpoly_abs : |∑ m ∈ Finset.Ico 1 M, (m : ℝ) * Gtot (m - 1) * u ^ (m - 1)| ≤
        ∑ j ∈ Finset.range (M - 1), ((1 + j : Nat) : ℝ) * |Gtot (1 + j - 1)| / (2 : ℝ) ^ (1 + j - 1) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hbij : ∑ m ∈ Finset.Ico 1 M, |(m : ℝ) * Gtot (m - 1) * u ^ (m - 1)| =
          ∑ j ∈ Finset.range (M - 1), |((1 + j : Nat) : ℝ) * Gtot (1 + j - 1) * u ^ (1 + j - 1)| := by
        refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Ico] at hm; simp only [Finset.mem_range]; omega
        · intro m1 h1 m2 h2 heq; simp only [Finset.mem_Ico] at h1 h2; omega
        · intro j hj; simp only [Finset.mem_range] at hj; exact ⟨1 + j, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
        · intro m hm; simp only [Finset.mem_Ico] at hm; rw [show 1 + (m - 1) = m by omega]
      rw [hbij]
      apply Finset.sum_le_sum; intro j _
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      have hup : |u| ^ (1 + j - 1) ≤ (1 / 2 : ℝ) ^ (1 + j - 1) := pow_le_pow_left₀ (abs_nonneg _) hu _
      have hm := mul_le_mul_of_nonneg_left hup (show 0 ≤ ((1 + j : Nat) : ℝ) * |Gtot (1 + j - 1)| by positivity)
      rw [one_div_pow] at hm
      linarith [show ((1 + j : Nat) : ℝ) * |Gtot (1 + j - 1)| * (1 / (2 : ℝ) ^ (1 + j - 1)) =
        ((1 + j : Nat) : ℝ) * |Gtot (1 + j - 1)| / (2 : ℝ) ^ (1 + j - 1) by ring]
    have hsplit_tot : lam * phiHat poles x - wirsingOp (phiHat poles) x =
        (lam * phiHat poles (1 / 2 + u) - ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)) +
        ((∑ k ∈ Finset.Icc 1 4, (((k - 1 : Nat) : ℝ) * (poles.map poleAlpha).sum) / ((1 / 2 + u) + (k : ℝ)) ^ 2) -
          ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2A (m - 1) * u ^ (m - 1)) +
        ((∑ k ∈ Finset.Icc 1 4, (poles.map fun q => -(poleAlpha q * (((k - 1 : Nat) : ℝ) + 1 / poleBeta q)) /
            ((1 / 2 + u) + (k : ℝ) + 1 / poleBeta q) ^ 2).sum) -
          ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2B (m - 1) * u ^ (m - 1)) +
        ((∑ p ∈ Finset.range P, dCoeff p *
            (hurwitzZeta (p + 2) (11 / 2 + u) + (3 / 2 + u) * (-((p + 2 : Nat) : ℝ) * hurwitzZeta (p + 3) (11 / 2 + u)))) -
          ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G3 (m - 1) * u ^ (m - 1)) +
        D_mac +
        (∑ m ∈ Finset.Ico 1 M, (m : ℝ) * Gtot (m - 1) * u ^ (m - 1)) := by
      have hGsum : ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * Gtot (m - 1) * u ^ (m - 1) =
          (∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)) +
          (∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2A (m - 1) * u ^ (m - 1)) +
          (∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2B (m - 1) * u ^ (m - 1)) +
          (∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G3 (m - 1) * u ^ (m - 1)) := by
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro m _; dsimp [Gtot]; ring
      rw [hGsum, h12u]
      have hsub_eq : lam * phiHat poles x - wirsingOp (phiHat poles) x =
          lam * phiHat poles x + (-wirsingOp (phiHat poles) x) := by ring
      rw [hsub_eq, hdecomp]
      ring
    have he1 := herr1 u hu
    have he2A := herr2A u hu
    have he2B := herr2B u hu
    have htri1 := abs_add_le
      ((lam * phiHat poles (1 / 2 + u) - ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)) +
        ((∑ k ∈ Finset.Icc 1 4, (((k - 1 : Nat) : ℝ) * (poles.map poleAlpha).sum) / ((1 / 2 + u) + (k : ℝ)) ^ 2) -
          ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2A (m - 1) * u ^ (m - 1)) +
        ((∑ k ∈ Finset.Icc 1 4, (poles.map fun q => -(poleAlpha q * (((k - 1 : Nat) : ℝ) + 1 / poleBeta q)) /
            ((1 / 2 + u) + (k : ℝ) + 1 / poleBeta q) ^ 2).sum) -
          ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2B (m - 1) * u ^ (m - 1)) +
        ((∑ p ∈ Finset.range P, dCoeff p *
            (hurwitzZeta (p + 2) (11 / 2 + u) + (3 / 2 + u) * (-((p + 2 : Nat) : ℝ) * hurwitzZeta (p + 3) (11 / 2 + u)))) -
          ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G3 (m - 1) * u ^ (m - 1)) +
        D_mac)
      (∑ m ∈ Finset.Ico 1 M, (m : ℝ) * Gtot (m - 1) * u ^ (m - 1))
    have htri2 := abs_add_le
      ((lam * phiHat poles (1 / 2 + u) - ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)) +
        ((∑ k ∈ Finset.Icc 1 4, (((k - 1 : Nat) : ℝ) * (poles.map poleAlpha).sum) / ((1 / 2 + u) + (k : ℝ)) ^ 2) -
          ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2A (m - 1) * u ^ (m - 1)) +
        ((∑ k ∈ Finset.Icc 1 4, (poles.map fun q => -(poleAlpha q * (((k - 1 : Nat) : ℝ) + 1 / poleBeta q)) /
            ((1 / 2 + u) + (k : ℝ) + 1 / poleBeta q) ^ 2).sum) -
          ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2B (m - 1) * u ^ (m - 1)) +
        ((∑ p ∈ Finset.range P, dCoeff p *
            (hurwitzZeta (p + 2) (11 / 2 + u) + (3 / 2 + u) * (-((p + 2 : Nat) : ℝ) * hurwitzZeta (p + 3) (11 / 2 + u)))) -
          ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G3 (m - 1) * u ^ (m - 1)))
      D_mac
    have htri3 := abs_add_le
      ((lam * phiHat poles (1 / 2 + u) - ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)) +
        ((∑ k ∈ Finset.Icc 1 4, (((k - 1 : Nat) : ℝ) * (poles.map poleAlpha).sum) / ((1 / 2 + u) + (k : ℝ)) ^ 2) -
          ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2A (m - 1) * u ^ (m - 1)) +
        ((∑ k ∈ Finset.Icc 1 4, (poles.map fun q => -(poleAlpha q * (((k - 1 : Nat) : ℝ) + 1 / poleBeta q)) /
            ((1 / 2 + u) + (k : ℝ) + 1 / poleBeta q) ^ 2).sum) -
          ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2B (m - 1) * u ^ (m - 1)))
      ((∑ p ∈ Finset.range P, dCoeff p *
          (hurwitzZeta (p + 2) (11 / 2 + u) + (3 / 2 + u) * (-((p + 2 : Nat) : ℝ) * hurwitzZeta (p + 3) (11 / 2 + u)))) -
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G3 (m - 1) * u ^ (m - 1))
    have htri4 := abs_add_le
      ((lam * phiHat poles (1 / 2 + u) - ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)) +
        ((∑ k ∈ Finset.Icc 1 4, (((k - 1 : Nat) : ℝ) * (poles.map poleAlpha).sum) / ((1 / 2 + u) + (k : ℝ)) ^ 2) -
          ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2A (m - 1) * u ^ (m - 1)))
      ((∑ k ∈ Finset.Icc 1 4, (poles.map fun q => -(poleAlpha q * (((k - 1 : Nat) : ℝ) + 1 / poleBeta q)) /
          ((1 / 2 + u) + (k : ℝ) + 1 / poleBeta q) ^ 2).sum) -
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2B (m - 1) * u ^ (m - 1))
    have htri5 := abs_add_le
      (lam * phiHat poles (1 / 2 + u) - ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1))
      ((∑ k ∈ Finset.Icc 1 4, (((k - 1 : Nat) : ℝ) * (poles.map poleAlpha).sum) / ((1 / 2 + u) + (k : ℝ)) ^ 2) -
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2A (m - 1) * u ^ (m - 1))
    have htot_le : |lam * phiHat poles x - wirsingOp (phiHat poles) x| * scaleR ≤ (epsInt : ℝ) := by
      have hcast_eps : (epsInt : ℝ) = (seriesTailBoundGo 1 gTotal 0 : ℝ) + (rem1Hi : ℝ) + (rem2AHi : ℝ) +
          (rem2BHi : ℝ) + (tailRemHi : ℝ) + (cdiv (Int.ofNat (4 * (P + 2)) * macTailAll) (5 ^ (P + 1)) : ℝ) := by
        dsimp [epsInt]; push_cast; ring
      rw [hsplit_tot, hcast_eps]
      nlinarith [htri1, htri2, htri3, htri4, htri5, he1, he2A, he2B, herr3A, hDmac_abs, hpoly_abs,
        hseries, hrem1, hrem2A, hrem2B, htailRem, hmac_le, hscale]
    exact (le_div_iff₀ hscale).2 htot_le
  have h1sh : ((Int.ofNat (1 <<< scaleBits) : Int) : ℝ) = scaleR := by
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat]
    rfl
  have hloR : wirsingLo < lam - eps / 7 := by
    have hc : ((7 * 30366300289873265859744812190155623311087735225365789518824548146722699529424691098434081193436363681109827226371061693847461485974580131606526538181823787913244613989647642974095044629375949048702977287725110583351759220 *
        Int.ofNat (1 <<< scaleBits) : Int) : ℝ) <
        (((7 * lamInt - epsInt) * (10 : Int) ^ 221 : Int) : ℝ) := by exact_mod_cast hloCheck
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, h1sh] at hc
    unfold wirsingLo; dsimp [lam, eps]
    rw [show (lamInt : ℝ) / scaleR - (epsInt : ℝ) / scaleR / 7 = (7 * (lamInt : ℝ) - (epsInt : ℝ)) / (7 * scaleR) by
      field_simp [hscale.ne']]
    rw [div_lt_div_iff₀ h10p h7s, ← mul_assoc, mul_comm (30366300289873265859744812190155623311087735225365789518824548146722699529424691098434081193436363681109827226371061693847461485974580131606526538181823787913244613989647642974095044629375949048702977287725110583351759220 : ℝ) 7]
    exact hc
  have hhiR : lam + eps / 7 < wirsingHi := by
    have hc : (((7 * lamInt + epsInt) * (10 : Int) ^ 221 : Int) : ℝ) <
        ((7 * 30366300289873265859744812190155623311087735225365789518824548146722699529424691098434081193436363681109827226371061693847461485974580131606526538181823787913244613989647642974095044629375949048702977287725110583351759221 *
        Int.ofNat (1 <<< scaleBits) : Int) : ℝ) := by exact_mod_cast hhiCheck
    simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat, h1sh] at hc
    unfold wirsingHi; dsimp [lam, eps]
    rw [show (lamInt : ℝ) / scaleR + (epsInt : ℝ) / scaleR / 7 = (7 * (lamInt : ℝ) + (epsInt : ℝ)) / (7 * scaleR) by
      field_simp [hscale.ne']]
    rw [div_lt_div_iff₀ h7s h10p, ← mul_assoc, mul_comm (30366300289873265859744812190155623311087735225365789518824548146722699529424691098434081193436363681109827226371061693847461485974580131606526538181823787913244613989647642974095044629375949048702977287725110583351759221 : ℝ) 7]
    exact hc
  exact assemble_wirsing_enclosure hval hphi_ge7 herr_all hloR hhiR

end ErdosC83a
