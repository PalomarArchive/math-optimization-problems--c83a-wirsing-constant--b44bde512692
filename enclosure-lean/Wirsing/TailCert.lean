module

public import Wirsing.PoleCert
public import Wirsing.ZetaCert
public import Wirsing.OperatorIdentity

@[expose] public section

namespace ErdosC83a


lemma choose_tail_step {s : Nat} (hs : 1 ≤ s) (m : Nat) :
    Nat.choose (s + m - 1) m * (s + m) / (m + 1) = Nat.choose (s + (m + 1) - 1) (m + 1) := by
  have h1 : s + (m + 1) - 1 = s + m := by omega
  have h2 : (s + m - 1) + 1 = s + m := by omega
  have h3 := Nat.add_one_mul_choose_eq (s + m - 1) m
  rw [h2] at h3
  rw [h1, mul_comm (Nat.choose (s + m - 1) m) (s + m), h3,
    Nat.mul_div_cancel _ (Nat.succ_pos m)]

lemma mul_choose_deriv_eq {s M : Nat} (hs : 1 ≤ s) (hM : 1 ≤ M) :
    s * Nat.choose (s + M - 1) (M - 1) = M * Nat.choose (s + M - 1) M := by
  have h := Nat.choose_succ_right_eq (s + M - 1) (M - 1)
  have h1 : M - 1 + 1 = M := by omega
  have h2 : s + M - 1 - (M - 1) = s := by omega
  rw [h1, h2] at h
  linarith

def addTailPGo (s : Nat) : Nat → Nat → List Iv → Iv → List Iv → List Nat → List Iv × Nat
  | _, bn, [], _, _, _ => ([], bn)
  | m, bn, a :: restA, dpIv, z :: restZ, p5 :: restP5 =>
      let w0 := ivNatShifted (bn <<< scaleBits) p5
      let w := if m % 2 == 1 then ivNeg w0 else w0
      let a' := ivAdd a (ivMul dpIv (ivMul w z))
      let bn' := bn * (s + m) / (m + 1)
      let res := addTailPGo s (m + 1) bn' restA dpIv restZ restP5
      (a' :: res.1, res.2)
  | _, bn, acc, _, _, _ => (acc, bn)

lemma addTailPGo_spec {s : Nat} (hs : 2 ≤ s) (dpIv : Iv) (rdp : ℝ) (hdp : IvMem dpIv rdp) :
    ∀ (acc : List Iv) (f : Nat → ℝ) (m : Nat) (z5s : List Iv) (pow5s : List Nat),
      acc.length ≤ z5s.length → acc.length ≤ pow5s.length →
      IvListMem acc f →
      (∀ j : Nat, j < acc.length →
        IvMem (z5s.getD j ivZero) ((5 : ℝ) ^ (s + m + j) * hurwitzZeta (s + m + j) (11 / 2))) →
      (∀ j : Nat, j < acc.length → pow5s.getD j 0 = 5 ^ (s + m + j)) →
      let res := addTailPGo s m (Nat.choose (s + m - 1) m) acc dpIv z5s pow5s
      res.1.length = acc.length ∧
      IvListMem res.1
        (fun j => f j + rdp * ((-1 : ℝ) ^ (m + j) * ((Nat.choose (s + (m + j) - 1) (m + j) : Nat) : ℝ) *
          hurwitzZeta (s + (m + j)) (11 / 2))) ∧
      res.2 = Nat.choose (s + (m + acc.length) - 1) (m + acc.length)
  | [], _, m, _, _, _, _, _, _, _ => by
      simp [addTailPGo, IvListMem]
  | a :: restA, f, m, z :: restZ, p5 :: restP5, hlenZ, hlenP, hacc, hz, hp5 => by
      dsimp only [addTailPGo]
      simp only [List.length_cons] at hlenZ hlenP ⊢
      have hp5_0 : p5 = 5 ^ (s + m) := by simpa using hp5 0 (by simp)
      have hz_0 : IvMem z ((5 : ℝ) ^ (s + m) * hurwitzZeta (s + m) (11 / 2)) := by
        simpa using hz 0 (by simp)
      have hw0 : IvMem (ivNatShifted (Nat.choose (s + m - 1) m <<< scaleBits) p5)
          (((Nat.choose (s + m - 1) m : Nat) : ℝ) / (5 : ℝ) ^ (s + m)) := by
        rw [hp5_0]
        have hm := ivNatShifted_mem (Nat.choose (s + m - 1) m) (Nat.pow_pos (n := s + m) (by decide : 0 < 5))
        simpa [Nat.cast_pow] using hm
      have hw : IvMem (if (m % 2 == 1) = true then ivNeg (ivNatShifted (Nat.choose (s + m - 1) m <<< scaleBits) p5)
            else ivNatShifted (Nat.choose (s + m - 1) m <<< scaleBits) p5)
          ((-1 : ℝ) ^ m * (((Nat.choose (s + m - 1) m : Nat) : ℝ) / (5 : ℝ) ^ (s + m))) := by
        by_cases hodd : m % 2 = 1
        · simp only [beq_iff_eq, hodd, ↓reduceIte]
          have hneg : (-1 : ℝ) ^ m = -1 := by
            rw [show m = 2 * (m / 2) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
          rw [hneg, neg_one_mul]
          exact ivNeg_mem hw0
        · simp only [beq_iff_eq, hodd, ↓reduceIte]
          have hev : (-1 : ℝ) ^ m = 1 := by
            rw [show m = 2 * (m / 2) by omega, pow_mul, neg_one_sq, one_pow]
          rw [hev, one_mul]
          exact hw0
      have hterm : IvMem (ivMul dpIv (ivMul (if (m % 2 == 1) = true
            then ivNeg (ivNatShifted (Nat.choose (s + m - 1) m <<< scaleBits) p5)
            else ivNatShifted (Nat.choose (s + m - 1) m <<< scaleBits) p5) z))
          (rdp * ((-1 : ℝ) ^ m * ((Nat.choose (s + m - 1) m : Nat) : ℝ) * hurwitzZeta (s + m) (11 / 2))) := by
        have hm := ivMul_mem hdp (ivMul_mem hw hz_0)
        convert hm using 1
        have h5ne : (5 : ℝ) ^ (s + m) ≠ 0 := by positivity
        field_simp [h5ne]
      have hbn' : Nat.choose (s + m - 1) m * (s + m) / (m + 1) = Nat.choose (s + (m + 1) - 1) (m + 1) :=
        choose_tail_step (by omega) m
      rw [hbn']
      have hrestA : IvListMem restA (fun k => f (k + 1)) := fun k hk => by
        simpa using hacc (k + 1) (by simp; omega)
      have hz_rest : ∀ j : Nat, j < restA.length →
          IvMem (restZ.getD j ivZero) ((5 : ℝ) ^ (s + (m + 1) + j) * hurwitzZeta (s + (m + 1) + j) (11 / 2)) := by
        intro j hj
        have := hz (j + 1) (by simp; omega)
        have hidx : s + m + (j + 1) = s + (m + 1) + j := by omega
        rw [hidx] at this
        simpa using this
      have hp5_rest : ∀ j : Nat, j < restA.length → restP5.getD j 0 = 5 ^ (s + (m + 1) + j) := by
        intro j hj
        have := hp5 (j + 1) (by simp; omega)
        have hidx : s + m + (j + 1) = s + (m + 1) + j := by omega
        rw [hidx] at this
        simpa using this
      have hrec := addTailPGo_spec hs dpIv rdp hdp restA (fun k => f (k + 1)) (m + 1) restZ restP5
        (by omega) (by omega) hrestA hz_rest hp5_rest
      refine ⟨by simpa [List.length_cons] using hrec.1, fun j hj => ?_, ?_⟩
      · cases j with
        | zero => simpa using ivAdd_mem (hacc 0 (by simp)) hterm
        | succ k =>
            simp only [List.getD_cons_succ]
            have hk := hrec.2.1 k (by simp only [List.length_cons] at hj; omega)
            have hidx : m + 1 + k = m + (k + 1) := by omega
            simpa [hidx] using hk
      · convert hrec.2.2 using 2 <;> omega
  | _ :: _, _, _, [], _, hlenZ, _, _, _, _ => by simp at hlenZ
  | _ :: _, _, _, _ :: _, [], _, hlenP, _, _, _ => by simp at hlenP

def addTailP (tailAcc : List Iv) (tailRemHi : Int) (dpIv : Iv) (z5FromS : List Iv) (pow5FromS : List Nat) (s : Nat) :
    List Iv × Int :=
  let mTail := tailAcc.length
  let res := addTailPGo s 0 1 tailAcc dpIv z5FromS pow5FromS
  let bnM := res.2
  let pow5Rem := pow5FromS.getD mTail 1
  let numRem := ivAbsHi dpIv * Int.ofNat ((4 * mTail + 1) * bnM)
  let denRem := pow5Rem <<< (mTail - 1)
  (res.1, tailRemHi + cdiv numRem denRem)

def mulThreeHalvesPlusU : List Iv → List Iv
  | [] => []
  | [aLast] => [aLast]
  | aPrev :: aCurr :: rest =>
      ivAdd (ivDivNat (ivMulInt aCurr 3) 2) aPrev :: mulThreeHalvesPlusU (aCurr :: rest)

lemma mulThreeHalvesPlusU_spec :
    ∀ (xs : List Iv) (f : Nat → ℝ),
      IvListMem xs f →
      (mulThreeHalvesPlusU xs).length = xs.length ∧
      IvListMem (mulThreeHalvesPlusU xs)
        (fun j => (if j + 1 < xs.length then (3 / 2 : ℝ) * f (j + 1) else 0) + f j)
  | [], _, _ => ⟨rfl, fun _ hi => by simp [mulThreeHalvesPlusU] at hi⟩
  | [a], f, hxs => by
      refine ⟨rfl, fun j hj => ?_⟩
      simp only [mulThreeHalvesPlusU, List.length_singleton] at hj ⊢
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using hxs 0 (by simp)
  | a0 :: a1 :: rest, f, hxs => by
      have htail : IvListMem (a1 :: rest) (fun k => f (k + 1)) := fun k hk => by
        simpa using hxs (k + 1) (by simp at hk ⊢; omega)
      have hrec := mulThreeHalvesPlusU_spec (a1 :: rest) (fun k => f (k + 1)) htail
      refine ⟨by simp [mulThreeHalvesPlusU, hrec.1], fun j hj => ?_⟩
      simp only [mulThreeHalvesPlusU, List.length_cons] at hj ⊢
      cases j with
      | zero =>
          have h0 : IvMem a0 (f 0) := by simpa using hxs 0 (by simp)
          have h1 : IvMem a1 (f 1) := by simpa using hxs 1 (by simp)
          have h32 : IvMem (ivDivNat (ivMulInt a1 3) 2) ((3 / 2 : ℝ) * f 1) := by
            have hm := ivDivNat_mem (ivMulInt_mem h1 3) (by decide : 0 < 2)
            convert hm using 1; norm_num; ring
          simpa using ivAdd_mem h32 h0
      | succ k =>
          simp only [List.getD_cons_succ]
          have hk := hrec.2 k (by omega)
          convert hk using 1
          simp only [List.length_cons]
          by_cases hlt : k + 1 < rest.length + 1
          · have hlt2 : k + 1 + 1 < rest.length + 2 := by omega
            simp [hlt, hlt2]
          · have hlt2 : ¬ (k + 1 + 1 < rest.length + 2) := by omega
            simp [hlt, hlt2]

lemma hasDerivAt_hurwitzZeta_shift {s : ℕ} (hs : 2 ≤ s) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    HasDerivAt (fun t : ℝ => hurwitzZeta s (11 / 2 + t)) (-(s : ℝ) * hurwitzZeta (s + 1) (11 / 2 + u)) u := by
  have hsum_d : Summable (fun k : ℕ => (s : ℝ) * (1 / ((k : ℝ) + 1) ^ 2)) :=
    summable_inv_succ_sq.mul_left (s : ℝ)
  have hu_mem : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2]⟩
  have hderiv : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Ioo (-1 : ℝ) 1 →
      HasDerivAt (fun y : ℝ => (1 : ℝ) / (11 / 2 + y + (k : ℝ)) ^ s)
        (-(s : ℝ) / (11 / 2 + t + (k : ℝ)) ^ (s + 1)) t := by
    intro k t ht
    have hpos : 0 < 11 / 2 + t + (k : ℝ) := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]
    have hlin : HasDerivAt (fun y : ℝ => 11 / 2 + y + (k : ℝ)) 1 t := by
      simpa using ((hasDerivAt_id t).const_add (11 / 2 : ℝ)).add_const (k : ℝ)
    have hinv := (hlin.pow s).inv (pow_ne_zero s hpos.ne')
    convert hinv using 1
    · ext y; simp [one_div]
    · simp only [Pi.pow_apply, mul_one]
      have hpow : ((11 / 2 + t + (k : ℝ)) ^ s) ^ 2 =
          (11 / 2 + t + (k : ℝ)) ^ (s - 1) * (11 / 2 + t + (k : ℝ)) ^ (s + 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hpow, div_eq_div_iff (pow_ne_zero _ hpos.ne') (mul_ne_zero (pow_ne_zero _ hpos.ne') (pow_ne_zero _ hpos.ne'))]
      ring
  have hbdd : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Ioo (-1 : ℝ) 1 →
      ‖-(s : ℝ) / (11 / 2 + t + (k : ℝ)) ^ (s + 1)‖ ≤ (s : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k t ht
    have hpos : 0 < 11 / 2 + t + (k : ℝ) := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos hpos _)]
    have hge1 : (k : ℝ) + 1 ≤ 11 / 2 + t + (k : ℝ) := by linarith [ht.1]
    have hpow1 : ((k : ℝ) + 1) ^ 2 ≤ (11 / 2 + t + (k : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hge1 2
    have hpow2 : (11 / 2 + t + (k : ℝ)) ^ 2 ≤ (11 / 2 + t + (k : ℝ)) ^ (s + 1) :=
      pow_le_pow_right₀ (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]) (by omega)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (le_trans hpow1 hpow2)
  have htsum := hasDerivAt_tsum_of_isPreconnected
    hsum_d isOpen_Ioo isPreconnected_Ioo hderiv hbdd
    hu_mem (hurwitzZeta_summable hs (by linarith [(abs_le.1 hu).1])) hu_mem
  have htsum' : HasDerivAt (fun t : ℝ => hurwitzZeta s (11 / 2 + t))
      (∑' k : ℕ, -(s : ℝ) / (11 / 2 + u + (k : ℝ)) ^ (s + 1)) u := htsum
  refine htsum'.congr_deriv ?_
  unfold hurwitzZeta
  rw [← tsum_mul_left]
  apply tsum_congr; intro k; ring

theorem hurwitzZeta_mul_deriv_rem_bound {s M : ℕ} (hs : 2 ≤ s) (hM : 5 ≤ M) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(hurwitzZeta s (11 / 2 + u) -
        ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * ((Nat.choose (s + m - 1) m : ℕ) : ℝ) *
          hurwitzZeta (s + m) (11 / 2) * u ^ m) +
      (3 / 2 + u) * (-(s : ℝ) * hurwitzZeta (s + 1) (11 / 2 + u) -
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * ((-1 : ℝ) ^ m * ((Nat.choose (s + m - 1) m : ℕ) : ℝ) *
          hurwitzZeta (s + m) (11 / 2)) * u ^ (m - 1))| ≤
      ((4 * M + 1 : ℕ) : ℝ) * ((Nat.choose (s + M - 1) M : ℕ) : ℝ) / ((5 : ℝ) ^ (s + M) * (2 : ℝ) ^ (M - 1)) := by
  have hu_pos : (0 : ℝ) < 11 / 2 + u := by linarith [(abs_le.1 hu).1]
  have h5pos : (0 : ℝ) < (5 : ℝ) := by norm_num
  have hzeta_rem : ∀ (q K : ℕ), 2 ≤ q → 1 ≤ K →
      |hurwitzZeta q (11 / 2 + u) -
        ∑ m ∈ Finset.range K, (-1 : ℝ) ^ m * ((Nat.choose (q + m - 1) m : ℕ) : ℝ) *
          hurwitzZeta (q + m) (11 / 2) * u ^ m| ≤
      ((Nat.choose (q + K - 1) K : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K * hurwitzZeta (q + K) 5 := by
    intro q K hq hK
    have hsum_q := hurwitzZeta_summable hq hu_pos
    have hsum_m (m : ℕ) : Summable (fun k : ℕ =>
        (-1 : ℝ) ^ m * ((Nat.choose (q + m - 1) m : ℕ) : ℝ) * u ^ m / (11 / 2 + (k : ℝ)) ^ (q + m)) := by
      have h1 := (hurwitzZeta_summable (by omega : 2 ≤ q + m) (by norm_num : (0 : ℝ) < 11 / 2)).mul_left
        ((-1 : ℝ) ^ m * ((Nat.choose (q + m - 1) m : ℕ) : ℝ) * u ^ m)
      exact h1.congr fun k => by ring
    have hsum_fin : Summable (fun k : ℕ =>
        ∑ m ∈ Finset.range K, (-1 : ℝ) ^ m * ((Nat.choose (q + m - 1) m : ℕ) : ℝ) * u ^ m / (11 / 2 + (k : ℝ)) ^ (q + m)) :=
      summable_sum fun m _ => hsum_m m
    have hswap : ∑ m ∈ Finset.range K, (-1 : ℝ) ^ m * ((Nat.choose (q + m - 1) m : ℕ) : ℝ) *
          hurwitzZeta (q + m) (11 / 2) * u ^ m =
        ∑' k : ℕ, ∑ m ∈ Finset.range K, (-1 : ℝ) ^ m * ((Nat.choose (q + m - 1) m : ℕ) : ℝ) *
          u ^ m / (11 / 2 + (k : ℝ)) ^ (q + m) := by
      rw [Summable.tsum_finsetSum (fun m _ => hsum_m m)]
      apply Finset.sum_congr rfl
      intro m _
      unfold hurwitzZeta
      rw [mul_right_comm, ← tsum_mul_left]
      apply tsum_congr; intro k; ring
    have hdiff_eq : hurwitzZeta q (11 / 2 + u) -
        ∑ m ∈ Finset.range K, (-1 : ℝ) ^ m * ((Nat.choose (q + m - 1) m : ℕ) : ℝ) *
          hurwitzZeta (q + m) (11 / 2) * u ^ m =
        ∑' k : ℕ, ((1 : ℝ) / ((11 / 2 + (k : ℝ)) + u) ^ q -
          ∑ m ∈ Finset.range K, (-1 : ℝ) ^ m * ((Nat.choose (q + m - 1) m : ℕ) : ℝ) *
            u ^ m / (11 / 2 + (k : ℝ)) ^ (q + m)) := by
      rw [hswap]
      unfold hurwitzZeta
      rw [← hsum_q.tsum_sub hsum_fin]
      apply tsum_congr; intro k; congr 1; congr 2; ring
    rw [hdiff_eq]
    have hsum_rhs : Summable (fun k : ℕ =>
        ((Nat.choose (q + K - 1) K : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K * ((1 : ℝ) / (5 + (k : ℝ)) ^ (q + K))) :=
      (hurwitzZeta_summable (by omega : 2 ≤ q + K) h5pos).mul_left _
    have hterm_le (k : ℕ) :
        ‖(1 : ℝ) / ((11 / 2 + (k : ℝ)) + u) ^ q -
          ∑ m ∈ Finset.range K, (-1 : ℝ) ^ m * ((Nat.choose (q + m - 1) m : ℕ) : ℝ) *
            u ^ m / (11 / 2 + (k : ℝ)) ^ (q + m)‖ ≤
        ((Nat.choose (q + K - 1) K : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K * ((1 : ℝ) / (5 + (k : ℝ)) ^ (q + K)) := by
      rw [Real.norm_eq_abs]
      have h1 := inv_pow_taylor_rem (A := 11 / 2 + (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k]) hu q K (by omega) hK
      have hsub : 11 / 2 + (k : ℝ) - 1 / 2 = 5 + (k : ℝ) := by ring
      rw [hsub] at h1
      refine le_trans h1 ?_
      have hup : |u| ^ K ≤ (1 / 2 : ℝ) ^ K := pow_le_pow_left₀ (abs_nonneg _) hu K
      have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg (α := ℝ) (Nat.choose (q + K - 1) K)))
        (pow_nonneg (by positivity : (0 : ℝ) ≤ 5 + (k : ℝ)) (q + K))
      linarith [show ((Nat.choose (q + K - 1) K : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K * (1 / (5 + (k : ℝ)) ^ (q + K)) =
        ((Nat.choose (q + K - 1) K : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K / (5 + (k : ℝ)) ^ (q + K) by ring]
    have hnorm := norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsum_rhs hterm_le).norm
    rw [Real.norm_eq_abs] at hnorm
    have hle := (Summable.of_norm_bounded hsum_rhs hterm_le).norm.tsum_le_tsum hterm_le hsum_rhs
    have hrhs_eq : ∑' k : ℕ, ((Nat.choose (q + K - 1) K : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K *
          ((1 : ℝ) / (5 + (k : ℝ)) ^ (q + K)) =
        ((Nat.choose (q + K - 1) K : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K * hurwitzZeta (q + K) 5 := by
      unfold hurwitzZeta; rw [tsum_mul_left]
    linarith
  have h0 := hzeta_rem s M hs (by omega)
  have h1_raw := hzeta_rem (s + 1) (M - 1) (by omega) (by omega)
  have h1_rew :
      -(s : ℝ) * hurwitzZeta (s + 1) (11 / 2 + u) -
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * ((-1 : ℝ) ^ m * ((Nat.choose (s + m - 1) m : ℕ) : ℝ) *
          hurwitzZeta (s + m) (11 / 2)) * u ^ (m - 1) =
      -(s : ℝ) * (hurwitzZeta (s + 1) (11 / 2 + u) -
        ∑ j ∈ Finset.range (M - 1), (-1 : ℝ) ^ j * ((Nat.choose (s + 1 + j - 1) j : ℕ) : ℝ) *
          hurwitzZeta (s + 1 + j) (11 / 2) * u ^ j) := by
    have hsum_eq :
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * ((-1 : ℝ) ^ m * ((Nat.choose (s + m - 1) m : ℕ) : ℝ) *
          hurwitzZeta (s + m) (11 / 2)) * u ^ (m - 1) =
        -(s : ℝ) * ∑ j ∈ Finset.range (M - 1), (-1 : ℝ) ^ j * ((Nat.choose (s + 1 + j - 1) j : ℕ) : ℝ) *
          hurwitzZeta (s + 1 + j) (11 / 2) * u ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Ico] at hm; simp only [Finset.mem_range]; omega
      · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_Ico] at hm1 hm2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        have hch : m * Nat.choose (s + m - 1) m = s * Nat.choose (s + m - 1) (m - 1) :=
          (mul_choose_deriv_eq (by omega) hm.1).symm
        have hchR : (m : ℝ) * ((Nat.choose (s + m - 1) m : ℕ) : ℝ) =
            (s : ℝ) * ((Nat.choose (s + m - 1) (m - 1) : ℕ) : ℝ) := by exact_mod_cast hch
        have hidx1 : s + 1 + (m - 1) = s + m := by omega
        have hneg : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          ring
        rw [hidx1, hneg]
        linear_combination (-1 : ℝ) ^ (m - 1) * hurwitzZeta (s + m) (11 / 2) * u ^ (m - 1) * (-hchR)
    rw [hsum_eq]; ring
  have h1 : |-(s : ℝ) * hurwitzZeta (s + 1) (11 / 2 + u) -
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * ((-1 : ℝ) ^ m * ((Nat.choose (s + m - 1) m : ℕ) : ℝ) *
          hurwitzZeta (s + m) (11 / 2)) * u ^ (m - 1)| ≤
      (M : ℝ) * ((Nat.choose (s + M - 1) M : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M - 1) * hurwitzZeta (s + M) 5 := by
    rw [h1_rew, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left h1_raw (Nat.cast_nonneg (α := ℝ) s)
    have hidx1 : s + 1 + (M - 1) - 1 = s + M - 1 := by omega
    have hidx2 : s + 1 + (M - 1) = s + M := by omega
    rw [hidx1, hidx2] at hmul
    have hchR : (s : ℝ) * ((Nat.choose (s + M - 1) (M - 1) : ℕ) : ℝ) =
        (M : ℝ) * ((Nat.choose (s + M - 1) M : ℕ) : ℝ) := by
      exact_mod_cast mul_choose_deriv_eq (by omega) (by omega)
    have hrew : (s : ℝ) * (((Nat.choose (s + M - 1) (M - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M - 1) * hurwitzZeta (s + M) 5) =
        (M : ℝ) * ((Nat.choose (s + M - 1) M : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M - 1) * hurwitzZeta (s + M) 5 := by
      rw [← mul_assoc, ← mul_assoc, hchR]
    linarith
  have hz5_le : hurwitzZeta (s + M) 5 ≤ 2 / (5 : ℝ) ^ (s + M) := by
    have hsand := (hurwitzZeta_integral_sandwich (by omega : 2 ≤ s + M) h5pos).2
    have hge5 : (5 : ℝ) ≤ ((s + M : ℕ) : ℝ) - 1 := by
      have : (6 : ℝ) ≤ ((s + M : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ s + M by omega)
      linarith
    have hpow : (5 : ℝ) ^ (s + M) = 5 * (5 : ℝ) ^ (s + M - 1) := by
      conv_lhs => rw [show s + M = (s + M - 1) + 1 by omega, pow_succ']
    have h2 : 1 / ((((s + M : ℕ) : ℝ) - 1) * (5 : ℝ) ^ (s + M - 1)) ≤ 1 / (5 : ℝ) ^ (s + M) := by
      rw [hpow]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hge5 (by positivity))
    have hadd : (1 : ℝ) / (5 : ℝ) ^ (s + M) + 1 / (5 : ℝ) ^ (s + M) = 2 / (5 : ℝ) ^ (s + M) := by ring
    linarith
  have h32u : |3 / 2 + u| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.1 hu).1, (abs_le.1 hu).2]
  have htri := abs_add_le
    (hurwitzZeta s (11 / 2 + u) -
      ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * ((Nat.choose (s + m - 1) m : ℕ) : ℝ) *
        hurwitzZeta (s + m) (11 / 2) * u ^ m)
    ((3 / 2 + u) * (-(s : ℝ) * hurwitzZeta (s + 1) (11 / 2 + u) -
      ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * ((-1 : ℝ) ^ m * ((Nat.choose (s + m - 1) m : ℕ) : ℝ) *
        hurwitzZeta (s + m) (11 / 2)) * u ^ (m - 1)))
  rw [abs_mul] at htri
  have hprod2 : |3 / 2 + u| * |-(s : ℝ) * hurwitzZeta (s + 1) (11 / 2 + u) -
      ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * ((-1 : ℝ) ^ m * ((Nat.choose (s + m - 1) m : ℕ) : ℝ) *
        hurwitzZeta (s + m) (11 / 2)) * u ^ (m - 1)| ≤
      2 * ((M : ℝ) * ((Nat.choose (s + M - 1) M : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M - 1) * hurwitzZeta (s + M) 5) :=
    mul_le_mul h32u h1 (abs_nonneg _) (by norm_num)
  have hhalf : (1 / 2 : ℝ) ^ M = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (M - 1) := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
  have hsum_c :
      ((Nat.choose (s + M - 1) M : ℕ) : ℝ) * (1 / 2 : ℝ) ^ M * hurwitzZeta (s + M) 5 +
      2 * ((M : ℝ) * ((Nat.choose (s + M - 1) M : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M - 1) * hurwitzZeta (s + M) 5) ≤
      ((4 * M + 1 : ℕ) : ℝ) * ((Nat.choose (s + M - 1) M : ℕ) : ℝ) / ((5 : ℝ) ^ (s + M) * (2 : ℝ) ^ (M - 1)) := by
    have hfac :
        ((Nat.choose (s + M - 1) M : ℕ) : ℝ) * (1 / 2 : ℝ) ^ M * hurwitzZeta (s + M) 5 +
        2 * ((M : ℝ) * ((Nat.choose (s + M - 1) M : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M - 1) * hurwitzZeta (s + M) 5) =
        (((4 * M + 1 : ℕ) : ℝ) / 2) * ((Nat.choose (s + M - 1) M : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M - 1) * hurwitzZeta (s + M) 5 := by
      rw [hhalf]; push_cast; ring
    rw [hfac]
    have hle := mul_le_mul_of_nonneg_left hz5_le
      (show (0 : ℝ) ≤ (((4 * M + 1 : ℕ) : ℝ) / 2) * ((Nat.choose (s + M - 1) M : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M - 1) by positivity)
    refine le_trans hle (le_of_eq ?_)
    rw [one_div_pow]
    field_simp [(by positivity : (5 : ℝ) ^ (s + M) ≠ 0), (by positivity : (2 : ℝ) ^ (M - 1) ≠ 0)]
  linarith

end ErdosC83a
