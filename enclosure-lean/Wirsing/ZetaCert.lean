module

public import Wirsing.BernoulliCert

@[expose] public section

namespace ErdosC83a


def ivNatShifted (numShifted d : Nat) : Iv :=
  (Int.ofNat (numShifted / d), Int.ofNat ((numShifted + d - 1) / d))

lemma ivNatShifted_mem (n : Nat) {d : Nat} (hd : 0 < d) :
    IvMem (ivNatShifted (n <<< scaleBits) d) ((n : ℝ) / (d : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsh : ((n <<< scaleBits : Nat) : ℝ) = (n : ℝ) * scaleR := by
    rw [Nat.shiftLeft_eq]; unfold scaleR; push_cast; ring
  have hmul : ((n : ℝ) / (d : ℝ)) * scaleR * (d : ℝ) = ((n <<< scaleBits : Nat) : ℝ) := by
    rw [hsh]; field_simp [hdR.ne']
  constructor
  · change ((n <<< scaleBits / d : Nat) : ℝ) ≤ (n : ℝ) / (d : ℝ) * scaleR
    have h1 : (n <<< scaleBits / d) * d ≤ n <<< scaleBits := Nat.div_mul_le_self _ d
    have h1R : ((n <<< scaleBits / d : Nat) : ℝ) * (d : ℝ) ≤ ((n <<< scaleBits : Nat) : ℝ) := by exact_mod_cast h1
    exact le_of_mul_le_mul_right (by rw [hmul]; exact h1R) hdR
  · change (n : ℝ) / (d : ℝ) * scaleR ≤ (((n <<< scaleBits + d - 1) / d : Nat) : ℝ)
    have h1 : n <<< scaleBits ≤ ((n <<< scaleBits + d - 1) / d) * d := by
      have hlt := Nat.lt_div_mul_add (a := n <<< scaleBits + d - 1) hd
      omega
    have h1R : ((n <<< scaleBits : Nat) : ℝ) ≤ (((n <<< scaleBits + d - 1) / d : Nat) : ℝ) * (d : ℝ) := by
      exact_mod_cast h1
    exact le_of_mul_le_mul_right (by rw [hmul]; exact h1R) hdR

def z5DirectGo (s num10 : Nat) : Nat → Nat → Iv → Iv
  | 0, _, acc => acc
  | rem + 1, k, acc =>
      let den := (11 + 2 * k) ^ s
      z5DirectGo s num10 rem (k + 1) (ivAdd acc (ivNatShifted num10 den))

lemma z5DirectGo_mem (s : Nat) :
    ∀ (rem k : Nat) (acc : Iv) (racc : ℝ),
      IvMem acc racc →
      IvMem (z5DirectGo s ((10 ^ s) <<< scaleBits) rem k acc)
        (racc + ∑ j ∈ Finset.range rem, (5 : ℝ) ^ s * ((1 : ℝ) / ((11 / 2 : ℝ) + ((k + j : Nat) : ℝ)) ^ s)) := by
  intro rem
  induction rem with
  | zero => intro k acc racc hacc; simpa [z5DirectGo] using hacc
  | succ rem' ih =>
      intro k acc racc hacc
      simp only [z5DirectGo]
      have hden_pos : 0 < (11 + 2 * k) ^ s := Nat.pow_pos (by omega)
      have hterm : IvMem (ivNatShifted ((10 ^ s) <<< scaleBits) ((11 + 2 * k) ^ s))
          ((5 : ℝ) ^ s * ((1 : ℝ) / ((11 / 2 : ℝ) + (k : ℝ)) ^ s)) := by
        have hm := ivNatShifted_mem (10 ^ s) hden_pos
        have heq : ((10 ^ s : Nat) : ℝ) / (((11 + 2 * k) ^ s : Nat) : ℝ) =
            (5 : ℝ) ^ s * ((1 : ℝ) / ((11 / 2 : ℝ) + (k : ℝ)) ^ s) := by
          have h11 : (11 / 2 : ℝ) + (k : ℝ) = ((11 + 2 * k : Nat) : ℝ) / 2 := by push_cast; ring
          have h10 : (10 : ℝ) = 5 * 2 := by norm_num
          rw [h11, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, h10, mul_pow, div_pow]
          have hne : ((11 + 2 * k : Nat) : ℝ) ≠ 0 := by positivity
          field_simp [hne]
        rwa [heq] at hm
      have hnext := ih (k + 1) _ _ (ivAdd_mem hacc hterm)
      convert hnext using 1
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hcongr :
          ∑ j ∈ Finset.range rem', (5 : ℝ) ^ s * ((1 : ℝ) / ((11 / 2 : ℝ) + ((k + 1 + j : Nat) : ℝ)) ^ s) =
          ∑ j ∈ Finset.range rem', (5 : ℝ) ^ s * ((1 : ℝ) / ((11 / 2 : ℝ) + ((k + (j + 1) : Nat) : ℝ)) ^ s) := by
        apply Finset.sum_congr rfl; intro j _; rw [show k + 1 + j = k + (j + 1) by omega]
      rw [hcongr]; ring

noncomputable def z5DerivTerm (s a2 r : Nat) : ℝ :=
  (5 : ℝ) ^ s * (-powDeriv s (2 * r - 1) ((a2 : ℝ) / 2) 0)

lemma z5DerivTerm_one (s a2 : Nat) (ha2 : 0 < a2) :
    z5DerivTerm s a2 1 = ((2 * s * 10 * 10 ^ (s - 1) : Nat) : ℝ) / ((a2 ^ (s - 1) * a2 * a2 : Nat) : ℝ) := by
  unfold z5DerivTerm powDeriv
  have hasc1 : Nat.ascFactorial s 1 = s := by
    rw [show (1 : Nat) = 0 + 1 by rfl, Nat.ascFactorial_succ, Nat.ascFactorial_zero]; ring
  simp only [Nat.mul_one, add_zero, show 2 - 1 = 1 by rfl, pow_one, hasc1,
    neg_one_mul, neg_div, neg_neg]
  have ha2R : (a2 : ℝ) ≠ 0 := by positivity
  by_cases hs : s = 0
  · subst hs; simp
  · have h10 : (10 : ℝ) * (10 : ℝ) ^ (s - 1) = (10 : ℝ) ^ s := by
      conv_rhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    have ha_pow : (a2 : ℝ) ^ (s - 1) * (a2 : ℝ) * (a2 : ℝ) = (a2 : ℝ) ^ (s + 1) := by
      have h1 : (a2 : ℝ) ^ (s - 1) * (a2 : ℝ) = (a2 : ℝ) ^ s := by
        conv_rhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
      rw [h1, pow_succ]
    push_cast
    rw [show (2 : ℝ) * (s : ℝ) * 10 * (10 : ℝ) ^ (s - 1) = 2 * (s : ℝ) * (10 * (10 : ℝ) ^ (s - 1)) by ring,
      h10, ha_pow, div_pow, show (10 : ℝ) = 5 * 2 by norm_num, mul_pow, pow_succ (2 : ℝ)]
    field_simp [ha2R]

lemma z5DerivTerm_step (s a2 r : Nat) (hr : 1 ≤ r) (ha2 : 0 < a2) :
    z5DerivTerm s a2 (r + 1) =
      z5DerivTerm s a2 r * (((4 * (s + 2 * r - 1) * (s + 2 * r) : Nat) : ℝ) / ((a2 * a2 : Nat) : ℝ)) := by
  unfold z5DerivTerm powDeriv
  have ha2R : (a2 : ℝ) ≠ 0 := by positivity
  have hodd1 : (-1 : ℝ) ^ (2 * r - 1) = -1 := by
    rw [show 2 * r - 1 = 2 * (r - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hodd2 : (-1 : ℝ) ^ (2 * (r + 1) - 1) = -1 := by
    rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hasc : Nat.ascFactorial s (2 * (r + 1) - 1) =
      Nat.ascFactorial s (2 * r - 1) * (s + 2 * r - 1) * (s + 2 * r) := by
    have h1 : 2 * (r + 1) - 1 = (2 * r - 1) + 1 + 1 := by omega
    rw [h1, Nat.ascFactorial_succ, Nat.ascFactorial_succ]
    have h2 : s + (2 * r - 1) = s + 2 * r - 1 := by omega
    have h3 : s + (2 * r - 1 + 1) = s + 2 * r := by omega
    rw [h2, h3]; ring
  have hpow : ((a2 : ℝ) / 2) ^ (s + (2 * (r + 1) - 1)) =
      ((a2 : ℝ) / 2) ^ (s + (2 * r - 1)) * (((a2 : ℝ) / 2) ^ 2) := by
    rw [← pow_add]; congr 1; omega
  simp only [add_zero, hodd1, hodd2, neg_one_mul, neg_div, neg_neg]
  rw [hasc, hpow]
  push_cast
  field_simp [ha2R]
  ring

def z5EmLoop (s a2Sq : Nat) : Nat → Nat → List Iv → Iv → Iv → Iv × Iv
  | 0, _, _, _, acc => (acc, ivZero)
  | 1, _, cs, uIv, acc =>
      let c := cs.headD ivZero
      (ivAdd acc (ivMul c uIv), uIv)
  | rem + 2, r, cs, uIv, acc =>
      let c := cs.headD ivZero
      let acc' := ivAdd acc (ivMul c uIv)
      let fac : Int := Int.ofNat (4 * (s + 2 * r - 1) * (s + 2 * r))
      let uNext := ivDivNat (ivMulInt uIv fac) a2Sq
      z5EmLoop s a2Sq (rem + 1) (r + 1) cs.tail uNext acc'

lemma z5EmLoop_mem {s a2 : Nat} (ha2 : 0 < a2) (emCoeffs : List Iv)
    (hcoeff : ∀ r : Nat, 1 ≤ r → r ≤ emCoeffs.length →
      IvMem (emCoeffs.getD (r - 1) ivZero) (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ))) :
    ∀ (rem r : Nat) (cs : List Iv) (uIv acc : Iv) (racc : ℝ),
      1 ≤ rem → 1 ≤ r →
      (∀ j : Nat, j < rem → cs.getD j ivZero = emCoeffs.getD (r - 1 + j) ivZero) →
      r - 1 + rem ≤ emCoeffs.length →
      IvMem uIv (z5DerivTerm s a2 r) →
      IvMem acc racc →
      IvMem (z5EmLoop s (a2 * a2) rem r cs uIv acc).1
        (racc + ∑ k ∈ Finset.Ico r (r + rem),
          (bernNumR (2 * k) / (Nat.factorial (2 * k) : ℝ)) * z5DerivTerm s a2 k) ∧
      IvMem (z5EmLoop s (a2 * a2) rem r cs uIv acc).2 (z5DerivTerm s a2 (r + rem - 1)) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ hrem; omega
  | succ rem' ih =>
      cases rem' with
      | zero =>
          intro r cs uIv acc racc _ hr hcs hlen hu hacc
          simp only [z5EmLoop]
          have hc0 : cs.headD ivZero = emCoeffs.getD (r - 1) ivZero := by
            have := hcs 0 (by omega)
            cases cs <;> simpa using this
          have hcmem : IvMem (cs.headD ivZero) (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) := by
            rw [hc0]; exact hcoeff r hr (by omega)
          have hIco : Finset.Ico r (r + 1) = {r} := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
          rw [hIco, Finset.sum_singleton, show r + 1 - 1 = r by omega]
          exact ⟨ivAdd_mem hacc (ivMul_mem hcmem hu), hu⟩
      | succ rem'' =>
          intro r cs uIv acc racc _ hr hcs hlen hu hacc
          simp only [z5EmLoop]
          have hc0 : cs.headD ivZero = emCoeffs.getD (r - 1) ivZero := by
            have := hcs 0 (by omega)
            cases cs <;> simpa using this
          have hcmem : IvMem (cs.headD ivZero) (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) := by
            rw [hc0]; exact hcoeff r hr (by omega)
          have hacc' := ivAdd_mem hacc (ivMul_mem hcmem hu)
          have ha2Sq : 0 < a2 * a2 := Nat.mul_pos ha2 ha2
          have huNext : IvMem (ivDivNat (ivMulInt uIv (Int.ofNat (4 * (s + 2 * r - 1) * (s + 2 * r)))) (a2 * a2))
              (z5DerivTerm s a2 (r + 1)) := by
            have h1 := ivDivNat_mem (ivMulInt_mem hu (Int.ofNat (4 * (s + 2 * r - 1) * (s + 2 * r)))) ha2Sq
            rw [z5DerivTerm_step s a2 r hr ha2]
            convert h1 using 1
            simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
            ring
          have hcs_tail : ∀ j : Nat, j < rem'' + 1 → cs.tail.getD j ivZero = emCoeffs.getD (r + 1 - 1 + j) ivZero := by
            intro j hj
            have h1 := hcs (j + 1) (by omega)
            have hidx : r - 1 + (j + 1) = r + 1 - 1 + j := by omega
            rw [hidx] at h1
            cases cs with
            | nil => simpa using h1
            | cons _ _ => simpa using h1
          have hrec := ih (r + 1) cs.tail _ _ _ (by omega) (by omega) hcs_tail (by omega) huNext hacc'
          constructor
          · convert hrec.1 using 1
            have hIco : Finset.Ico r (r + (rem'' + 2)) = insert r (Finset.Ico (r + 1) (r + 1 + (rem'' + 1))) := by
              ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hIco, Finset.sum_insert (by simp)]
            ring
          · convert hrec.2 using 1
            congr 1; omega

def evalZ5 (s L_em R_em : Nat) (emCoeffs : List Iv) (cNum cDen : Nat) : Iv :=
  let num10 := (10 ^ s) <<< scaleBits
  let acc0 := z5DirectGo s num10 L_em 0 ivZero
  let a2 := 11 + 2 * L_em
  let a2_sm1 := a2 ^ (s - 1)
  let ten_sm1 := 10 ^ (s - 1)
  let int_iv := ivNatShifted ((5 * ten_sm1) <<< scaleBits) ((s - 1) * a2_sm1)
  let a2_s := a2_sm1 * a2
  let a_neg_s_num := (10 * ten_sm1) <<< scaleBits
  if R_em == 0 then
    let a_hi := Int.ofNat ((a_neg_s_num + a2_s - 1) / a2_s)
    (acc0.1 + int_iv.1, acc0.2 + int_iv.2 + a_hi)
  else
    let half_iv := ivNatShifted a_neg_s_num (2 * a2_s)
    let acc1 := ivAdd acc0 (ivAdd int_iv half_iv)
    let u1_iv := ivNatShifted ((2 * s * 10 * ten_sm1) <<< scaleBits) (a2_s * a2)
    let res := z5EmLoop s (a2 * a2) R_em 1 emCoeffs u1_iv acc1
    let rem_hi := cdiv (Int.ofNat cNum * res.2.2) cDen
    (res.1.1 - rem_hi, res.1.2 + rem_hi)

theorem evalZ5_mem {s L_em R_em cNum cDen : Nat} {emCoeffs : List Iv}
    (hs : 2 ≤ s)
    (hcoeff : R_em = 0 ∨ (R_em ≤ emCoeffs.length ∧
      (∀ r : Nat, 1 ≤ r → r ≤ emCoeffs.length →
        IvMem (emCoeffs.getD (r - 1) ivZero) (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ))) ∧
      0 < cDen ∧
      bernTriangleBound (2 * R_em) / (Nat.factorial (2 * R_em) : ℝ) = (cNum : ℝ) / (cDen : ℝ))) :
    IvMem (evalZ5 s L_em R_em emCoeffs cNum cDen) ((5 : ℝ) ^ s * hurwitzZeta s (11 / 2)) := by
  have h11 : (0 : ℝ) < 11 / 2 := by norm_num
  have hsplit := hurwitzZeta_split hs h11 L_em
  have ha2_eq : (11 / 2 : ℝ) + (L_em : ℝ) = ((11 + 2 * L_em : Nat) : ℝ) / 2 := by push_cast; ring
  set a2 : Nat := 11 + 2 * L_em
  have ha2_pos : 0 < a2 := by dsimp [a2]; omega
  have ha2R_pos : (0 : ℝ) < (a2 : ℝ) / 2 := by positivity
  have hmain_split : (5 : ℝ) ^ s * hurwitzZeta s (11 / 2) =
      (0 + ∑ j ∈ Finset.range L_em, (5 : ℝ) ^ s * ((1 : ℝ) / ((11 / 2 : ℝ) + ((0 + j : Nat) : ℝ)) ^ s)) +
        (5 : ℝ) ^ s * hurwitzZeta s ((a2 : ℝ) / 2) := by
    rw [hsplit, ha2_eq, mul_add, Finset.mul_sum, zero_add]
    congr 1; apply Finset.sum_congr rfl; intro j _; simp
  have hacc0 : IvMem (z5DirectGo s ((10 ^ s) <<< scaleBits) L_em 0 ivZero)
      (0 + ∑ j ∈ Finset.range L_em, (5 : ℝ) ^ s * ((1 : ℝ) / ((11 / 2 : ℝ) + ((0 + j : Nat) : ℝ)) ^ s)) :=
    z5DirectGo_mem s L_em 0 ivZero 0 ivZero_mem
  have hint_eq : ((5 * 10 ^ (s - 1) : Nat) : ℝ) / (((s - 1) * a2 ^ (s - 1) : Nat) : ℝ) =
      (5 : ℝ) ^ s * (1 / (((s : ℝ) - 1) * ((a2 : ℝ) / 2) ^ (s - 1))) := by
    have hs1 : ((s - 1 : Nat) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    have h5 : (5 : ℝ) * (5 : ℝ) ^ (s - 1) = (5 : ℝ) ^ s := by
      conv_rhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    push_cast; rw [hs1, div_pow, show (10 : ℝ) = 5 * 2 by norm_num, mul_pow]
    have hne1 : (s : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    have hne2 : (a2 : ℝ) ≠ 0 := by positivity
    field_simp [hne1, hne2]
    rw [← h5]
  have hint_mem : IvMem (ivNatShifted ((5 * 10 ^ (s - 1)) <<< scaleBits) ((s - 1) * a2 ^ (s - 1)))
      ((5 : ℝ) ^ s * (1 / (((s : ℝ) - 1) * ((a2 : ℝ) / 2) ^ (s - 1)))) := by
    rw [← hint_eq]
    exact ivNatShifted_mem _ (Nat.mul_pos (by omega) (Nat.pow_pos ha2_pos))
  have ha_pow_eq : ((10 * 10 ^ (s - 1) : Nat) : ℝ) / ((a2 ^ (s - 1) * a2 : Nat) : ℝ) =
      (5 : ℝ) ^ s * (1 / ((a2 : ℝ) / 2) ^ s) := by
    have h10 : (10 : ℝ) * (10 : ℝ) ^ (s - 1) = (10 : ℝ) ^ s := by
      conv_rhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    have ha : (a2 : ℝ) ^ (s - 1) * (a2 : ℝ) = (a2 : ℝ) ^ s := by
      conv_rhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
    push_cast; rw [h10, ha, div_pow, show (10 : ℝ) = 5 * 2 by norm_num, mul_pow]
    have hne2 : (a2 : ℝ) ≠ 0 := by positivity
    field_simp [hne2]
  unfold evalZ5
  dsimp only
  by_cases hR0 : R_em = 0
  · subst hR0
    simp only [beq_self_eq_true, ↓reduceIte]
    have hsand := hurwitzZeta_integral_sandwich hs ha2R_pos
    have ha_mem := ivNatShifted_mem (10 * 10 ^ (s - 1)) (Nat.mul_pos (Nat.pow_pos (n := s - 1) ha2_pos) ha2_pos)
    rw [ha_pow_eq] at ha_mem
    have h5pos : (0 : ℝ) ≤ (5 : ℝ) ^ s := by positivity
    have hlo_tail : (5 : ℝ) ^ s * (1 / (((s : ℝ) - 1) * ((a2 : ℝ) / 2) ^ (s - 1))) ≤
        (5 : ℝ) ^ s * hurwitzZeta s ((a2 : ℝ) / 2) := mul_le_mul_of_nonneg_left hsand.1 h5pos
    have hhi_tail : (5 : ℝ) ^ s * hurwitzZeta s ((a2 : ℝ) / 2) ≤
        (5 : ℝ) ^ s * (1 / ((a2 : ℝ) / 2) ^ s) + (5 : ℝ) ^ s * (1 / (((s : ℝ) - 1) * ((a2 : ℝ) / 2) ^ (s - 1))) := by
      have := mul_le_mul_of_nonneg_left hsand.2 h5pos
      linarith
    have hscale := scaleR_pos
    rw [hmain_split]
    constructor
    · simp only [Int.cast_add]
      nlinarith [hacc0.1, hint_mem.1, hlo_tail, hscale]
    · simp only [Int.cast_add]
      have ha2_hi : (5 : ℝ) ^ s * ((1 : ℝ) / ((a2 : ℝ) / 2) ^ s) * scaleR ≤
          ((Int.ofNat (((10 * 10 ^ (s - 1)) <<< scaleBits + a2 ^ (s - 1) * a2 - 1) / (a2 ^ (s - 1) * a2)) : Int) : ℝ) := by
        have h := ha_mem.2
        unfold ivNatShifted at h
        exact h
      nlinarith [hacc0.2, hint_mem.2, ha2_hi, hhi_tail, hscale]
  · have hRpos : 1 ≤ R_em := Nat.one_le_iff_ne_zero.2 hR0
    simp only [beq_iff_eq, hR0, ↓reduceIte]
    rcases hcoeff with hbad | ⟨hRlen, hc_mem, hcDen_pos, hc_eq⟩
    · exact absurd hbad hR0
    have hhalf_mem : IvMem (ivNatShifted ((10 * 10 ^ (s - 1)) <<< scaleBits) (2 * (a2 ^ (s - 1) * a2)))
        ((5 : ℝ) ^ s * (1 / (2 * ((a2 : ℝ) / 2) ^ s))) := by
      have hm := ivNatShifted_mem (10 * 10 ^ (s - 1)) (Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos (Nat.pow_pos (n := s - 1) ha2_pos) ha2_pos))
      have heq : ((10 * 10 ^ (s - 1) : Nat) : ℝ) / ((2 * (a2 ^ (s - 1) * a2) : Nat) : ℝ) =
          (5 : ℝ) ^ s * (1 / (2 * ((a2 : ℝ) / 2) ^ s)) := by
        have h2 : ((2 * (a2 ^ (s - 1) * a2) : Nat) : ℝ) = 2 * ((a2 ^ (s - 1) * a2 : Nat) : ℝ) := by push_cast; ring
        rw [h2, ← div_div, div_right_comm, ha_pow_eq]; ring
      rwa [heq] at hm
    have hu1_mem : IvMem (ivNatShifted ((2 * s * 10 * 10 ^ (s - 1)) <<< scaleBits) (a2 ^ (s - 1) * a2 * a2))
        (z5DerivTerm s a2 1) := by
      rw [z5DerivTerm_one s a2 ha2_pos]
      exact ivNatShifted_mem _ (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos ha2_pos) ha2_pos) ha2_pos)
    have hacc1 := ivAdd_mem hacc0 (ivAdd_mem hint_mem hhalf_mem)
    have hloop := z5EmLoop_mem ha2_pos emCoeffs hc_mem R_em 1 emCoeffs _ _ _ hRpos le_rfl
      (fun j _ => by simp) (by omega) hu1_mem hacc1
    have hIco : Finset.Ico 1 (1 + R_em) = Finset.Icc 1 R_em := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have hloop1 := hloop.1
    rw [hIco] at hloop1
    have hloop2 := hloop.2
    rw [show 1 + R_em - 1 = R_em by omega] at hloop2
    have hem := hurwitzZeta_euler_maclaurin hs hRpos ha2R_pos
    have h5pos : (0 : ℝ) ≤ (5 : ℝ) ^ s := by positivity
    have hem5 := mul_le_mul_of_nonneg_left hem h5pos
    conv_lhs at hem5 => rw [← abs_of_nonneg h5pos, ← abs_mul]
    have hmul_lhs :
        (5 : ℝ) ^ s * (hurwitzZeta s ((a2 : ℝ) / 2) -
          (1 / (((s : ℝ) - 1) * ((a2 : ℝ) / 2) ^ (s - 1)) + 1 / (2 * ((a2 : ℝ) / 2) ^ s) +
            ∑ r ∈ Finset.Icc 1 R_em,
              (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) * (-powDeriv s (2 * r - 1) ((a2 : ℝ) / 2) 0))) =
        (5 : ℝ) ^ s * hurwitzZeta s ((a2 : ℝ) / 2) -
          ((5 : ℝ) ^ s * (1 / (((s : ℝ) - 1) * ((a2 : ℝ) / 2) ^ (s - 1))) +
            (5 : ℝ) ^ s * (1 / (2 * ((a2 : ℝ) / 2) ^ s)) +
            ∑ r ∈ Finset.Icc 1 R_em,
              (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) * z5DerivTerm s a2 r) := by
      rw [mul_sub, mul_add, mul_add, Finset.mul_sum]
      congr 1; congr 1; apply Finset.sum_congr rfl; intro r _; unfold z5DerivTerm; ring
    have hmul_rhs :
        (5 : ℝ) ^ s * ((bernTriangleBound (2 * R_em) / (Nat.factorial (2 * R_em) : ℝ)) *
          (-powDeriv s (2 * R_em - 1) ((a2 : ℝ) / 2) 0)) =
        ((cNum : ℝ) / (cDen : ℝ)) * z5DerivTerm s a2 R_em := by
      rw [hc_eq]; unfold z5DerivTerm; ring
    rw [hmul_lhs, hmul_rhs] at hem5
    have hrem_bound : ((cNum : ℝ) / (cDen : ℝ)) * z5DerivTerm s a2 R_em * scaleR ≤
        (cdiv (Int.ofNat cNum * (z5EmLoop s (a2 * a2) R_em 1 emCoeffs
          (ivNatShifted ((2 * s * 10 * 10 ^ (s - 1)) <<< scaleBits) (a2 ^ (s - 1) * a2 * a2))
          (ivAdd (z5DirectGo s ((10 ^ s) <<< scaleBits) L_em 0 ivZero)
            (ivAdd (ivNatShifted ((5 * 10 ^ (s - 1)) <<< scaleBits) ((s - 1) * a2 ^ (s - 1)))
              (ivNatShifted ((10 * 10 ^ (s - 1)) <<< scaleBits) (2 * (a2 ^ (s - 1) * a2)))))).2.2) cDen : ℝ) := by
      set res := z5EmLoop s (a2 * a2) R_em 1 emCoeffs
        (ivNatShifted ((2 * s * 10 * 10 ^ (s - 1)) <<< scaleBits) (a2 ^ (s - 1) * a2 * a2))
        (ivAdd (z5DirectGo s ((10 ^ s) <<< scaleBits) L_em 0 ivZero)
          (ivAdd (ivNatShifted ((5 * 10 ^ (s - 1)) <<< scaleBits) ((s - 1) * a2 ^ (s - 1)))
            (ivNatShifted ((10 * 10 ^ (s - 1)) <<< scaleBits) (2 * (a2 ^ (s - 1) * a2)))))
      have hcDenR : (0 : ℝ) < (cDen : ℝ) := by exact_mod_cast hcDen_pos
      have hcd := le_cdiv_mul (Int.ofNat cNum * res.2.2) hcDen_pos
      have hcast : ((Int.ofNat cNum * res.2.2 : Int) : ℝ) = (cNum : ℝ) * (res.2.2 : ℝ) := by
        simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
      rw [hcast] at hcd
      have h1 : (cNum : ℝ) * (z5DerivTerm s a2 R_em * scaleR) ≤ (cNum : ℝ) * (res.2.2 : ℝ) :=
        mul_le_mul_of_nonneg_left hloop2.2 (Nat.cast_nonneg _)
      have h2 : ((cNum : ℝ) / (cDen : ℝ)) * z5DerivTerm s a2 R_em * scaleR * (cDen : ℝ) =
          (cNum : ℝ) * (z5DerivTerm s a2 R_em * scaleR) := by field_simp [hcDenR.ne']
      nlinarith
    have habs_le := abs_le.1 hem5
    have hscale := scaleR_pos
    rw [hmain_split]
    constructor
    · simp only [Int.cast_sub]
      nlinarith [hloop1.1, habs_le.1, hrem_bound, hscale]
    · simp only [Int.cast_add]
      nlinarith [hloop1.2, habs_le.2, hrem_bound, hscale]

end ErdosC83a
