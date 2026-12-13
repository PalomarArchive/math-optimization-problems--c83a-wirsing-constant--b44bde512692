module

public import Mathlib

@[expose] public section

namespace ErdosC83a

def scaleBits : Nat := 860

noncomputable def scaleR : ℝ := (2 : ℝ) ^ scaleBits

lemma scaleR_pos : (0 : ℝ) < scaleR := by
  unfold scaleR; positivity

def fshr (a : Int) (s : Nat) : Int :=
  match a with
  | Int.ofNat n => Int.ofNat (n >>> s)
  | Int.negSucc n => Int.negSucc (n >>> s)

def cshr (a : Int) (s : Nat) : Int :=
  -(fshr (-a) s)

def fdiv (a : Int) (b : Nat) : Int :=
  match a with
  | Int.ofNat n => Int.ofNat (n / b)
  | Int.negSucc n => Int.negSucc (n / b)

def cdiv (a : Int) (b : Nat) : Int :=
  -(fdiv (-a) b)

lemma fshr_mul_le (a : Int) (s : Nat) :
    ((fshr a s : Int) : ℝ) * (2 : ℝ) ^ s ≤ (a : ℝ) := by
  have h2pos : 0 < (2 : Nat) ^ s := Nat.pow_pos (by decide)
  cases a with
  | ofNat n =>
      simp only [fshr, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.shiftRight_eq_div_pow]
      have h : (n / 2 ^ s) * 2 ^ s ≤ n := Nat.div_mul_le_self n (2 ^ s)
      exact_mod_cast h
  | negSucc n =>
      simp only [fshr, Int.cast_negSucc, Nat.shiftRight_eq_div_pow]
      have h : n < (n / 2 ^ s) * 2 ^ s + 2 ^ s := Nat.lt_div_mul_add h2pos
      have h' : n + 1 ≤ (n / 2 ^ s + 1) * 2 ^ s := by
        have := Nat.succ_le_of_lt h
        simpa [Nat.add_mul, Nat.one_mul] using this
      have hR : ((n + 1 : ℕ) : ℝ) ≤ (((n / 2 ^ s + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ s := by exact_mod_cast h'
      linarith

lemma le_cshr_mul (a : Int) (s : Nat) :
    (a : ℝ) ≤ ((cshr a s : Int) : ℝ) * (2 : ℝ) ^ s := by
  have h := fshr_mul_le (-a) s
  simp only [cshr, Int.cast_neg] at h ⊢
  linarith

lemma fdiv_mul_le (a : Int) {b : Nat} (hb : 0 < b) :
    ((fdiv a b : Int) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
  cases a with
  | ofNat n =>
      simp only [fdiv, Int.ofNat_eq_natCast, Int.cast_natCast]
      exact_mod_cast Nat.div_mul_le_self n b
  | negSucc n =>
      simp only [fdiv, Int.cast_negSucc]
      have h : n < (n / b) * b + b := Nat.lt_div_mul_add hb
      have h' : n + 1 ≤ (n / b + 1) * b := by
        have := Nat.succ_le_of_lt h
        simpa [Nat.add_mul, Nat.one_mul] using this
      have hR : ((n + 1 : ℕ) : ℝ) ≤ (((n / b + 1 : ℕ) : ℝ)) * (b : ℝ) := by exact_mod_cast h'
      linarith

lemma le_cdiv_mul (a : Int) {b : Nat} (hb : 0 < b) :
    (a : ℝ) ≤ ((cdiv a b : Int) : ℝ) * (b : ℝ) := by
  have h := fdiv_mul_le (-a) hb
  simp only [cdiv, Int.cast_neg] at h ⊢
  linarith

abbrev Iv := Int × Int

def IvMem (iv : Iv) (x : ℝ) : Prop :=
  (iv.1 : ℝ) ≤ x * scaleR ∧ x * scaleR ≤ (iv.2 : ℝ)

def ivZero : Iv := (0, 0)

def ivAdd (x y : Iv) : Iv := (x.1 + y.1, x.2 + y.2)

def ivSub (x y : Iv) : Iv := (x.1 - y.2, x.2 - y.1)

def ivNeg (x : Iv) : Iv := (-x.2, -x.1)

def ivMul (x y : Iv) : Iv :=
  let p1 := x.1 * y.1
  let p2 := x.1 * y.2
  let p3 := x.2 * y.1
  let p4 := x.2 * y.2
  let lo := min (min p1 p2) (min p3 p4)
  let hi := max (max p1 p2) (max p3 p4)
  (fshr lo scaleBits, cshr hi scaleBits)

def ivMulInt (x : Iv) (k : Int) : Iv :=
  if 0 ≤ k then (x.1 * k, x.2 * k) else (x.2 * k, x.1 * k)

def ivDivNat (x : Iv) (k : Nat) : Iv :=
  (fdiv x.1 k, cdiv x.2 k)

def ivFrac (num : Int) (den : Nat) : Iv :=
  let snum :=
    match num with
    | Int.ofNat n => Int.ofNat (n <<< scaleBits)
    | Int.negSucc n => -Int.ofNat ((n + 1) <<< scaleBits)
  (fdiv snum den, cdiv snum den)

def ivAbsHi (x : Iv) : Int :=
  max (-x.1) x.2

lemma ivZero_mem : IvMem ivZero 0 := by
  simp [IvMem, ivZero]

lemma ivAdd_mem {x y : Iv} {rx ry : ℝ} (hx : IvMem x rx) (hy : IvMem y ry) :
    IvMem (ivAdd x y) (rx + ry) := by
  constructor <;> simp only [ivAdd, Int.cast_add, add_mul] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma ivSub_mem {x y : Iv} {rx ry : ℝ} (hx : IvMem x rx) (hy : IvMem y ry) :
    IvMem (ivSub x y) (rx - ry) := by
  constructor <;> simp only [ivSub, Int.cast_sub, sub_mul] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma ivNeg_mem {x : Iv} {rx : ℝ} (hx : IvMem x rx) :
    IvMem (ivNeg x) (-rx) := by
  constructor <;> simp only [ivNeg, Int.cast_neg, neg_mul] <;> linarith [hx.1, hx.2]

lemma ivMulInt_mem {x : Iv} {rx : ℝ} (hx : IvMem x rx) (k : Int) :
    IvMem (ivMulInt x k) ((k : ℝ) * rx) := by
  unfold ivMulInt
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    constructor
    · simp only [Int.cast_mul]; nlinarith [hx.1]
    · simp only [Int.cast_mul]; nlinarith [hx.2]
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (Int.le_of_lt (Int.not_le.mp hk))
    constructor
    · simp only [Int.cast_mul]; nlinarith [hx.2]
    · simp only [Int.cast_mul]; nlinarith [hx.1]

lemma ivDivNat_mem {x : Iv} {rx : ℝ} (hx : IvMem x rx) {k : Nat} (hk : 0 < k) :
    IvMem (ivDivNat x k) (rx / (k : ℝ)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  constructor
  · have h1 := fdiv_mul_le x.1 hk
    have h2 : (rx / (k : ℝ)) * scaleR * (k : ℝ) = rx * scaleR := by field_simp [hkR.ne']
    change ((fdiv x.1 k : Int) : ℝ) ≤ rx / (k : ℝ) * scaleR
    nlinarith [hx.1, h1, h2, hkR]
  · have h1 := le_cdiv_mul x.2 hk
    have h2 : (rx / (k : ℝ)) * scaleR * (k : ℝ) = rx * scaleR := by field_simp [hkR.ne']
    change rx / (k : ℝ) * scaleR ≤ ((cdiv x.2 k : Int) : ℝ)
    nlinarith [hx.2, h1, h2, hkR]

private lemma shiftLeft_int_cast (num : Int) (s : Nat) :
    ((match num with
      | Int.ofNat n => Int.ofNat (n <<< s)
      | Int.negSucc n => -Int.ofNat ((n + 1) <<< s) : Int) : ℝ) = (num : ℝ) * (2 : ℝ) ^ s := by
  cases num with
  | ofNat n =>
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.shiftLeft_eq]
      push_cast; ring
  | negSucc n =>
      simp only [Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast, Int.cast_negSucc, Nat.shiftLeft_eq]
      push_cast; ring

lemma ivFrac_mem (num : Int) {den : Nat} (hd : 0 < den) :
    IvMem (ivFrac num den) ((num : ℝ) / (den : ℝ)) := by
  have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
  set snum : Int :=
    match num with
    | Int.ofNat n => Int.ofNat (n <<< scaleBits)
    | Int.negSucc n => -Int.ofNat ((n + 1) <<< scaleBits)
  have hs : (snum : ℝ) = (num : ℝ) * scaleR := shiftLeft_int_cast num scaleBits
  have hmul : ((num : ℝ) / (den : ℝ)) * scaleR * (den : ℝ) = (snum : ℝ) := by
    rw [hs]; field_simp [hdR.ne']
  constructor
  · have h1 := fdiv_mul_le snum hd
    change ((fdiv snum den : Int) : ℝ) ≤ _
    nlinarith
  · have h1 := le_cdiv_mul snum hd
    change _ ≤ ((cdiv snum den : Int) : ℝ)
    nlinarith

lemma ivMul_mem {x y : Iv} {rx ry : ℝ} (hx : IvMem x rx) (hy : IvMem y ry) :
    IvMem (ivMul x y) (rx * ry) := by
  set X : ℝ := rx * scaleR
  set Y : ℝ := ry * scaleR
  have hXY : rx * ry * scaleR * scaleR = X * Y := by dsimp [X, Y]; ring
  set lo : Int := min (min (x.1 * y.1) (x.1 * y.2)) (min (x.2 * y.1) (x.2 * y.2))
  set hi : Int := max (max (x.1 * y.1) (x.1 * y.2)) (max (x.2 * y.1) (x.2 * y.2))
  have hlo : (lo : ℝ) ≤ X * Y := by
    have h1 : (lo : ℝ) ≤ (x.1 : ℝ) * (y.1 : ℝ) := by exact_mod_cast (le_trans (min_le_left _ _) (min_le_left _ _))
    have h2 : (lo : ℝ) ≤ (x.1 : ℝ) * (y.2 : ℝ) := by exact_mod_cast (le_trans (min_le_left _ _) (min_le_right _ _))
    have h3 : (lo : ℝ) ≤ (x.2 : ℝ) * (y.1 : ℝ) := by exact_mod_cast (le_trans (min_le_right _ _) (min_le_left _ _))
    have h4 : (lo : ℝ) ≤ (x.2 : ℝ) * (y.2 : ℝ) := by exact_mod_cast (le_trans (min_le_right _ _) (min_le_right _ _))
    rcases le_total 0 Y with hY | hY
    · have hXY1 : (x.1 : ℝ) * Y ≤ X * Y := mul_le_mul_of_nonneg_right hx.1 hY
      rcases le_total 0 (x.1 : ℝ) with hx1 | hx1
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hy.1 hx1) hXY1)
      · exact le_trans h2 (le_trans (mul_le_mul_of_nonpos_left hy.2 hx1) hXY1)
    · have hXY2 : (x.2 : ℝ) * Y ≤ X * Y := mul_le_mul_of_nonpos_right hx.2 hY
      rcases le_total 0 (x.2 : ℝ) with hx2 | hx2
      · exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_left hy.1 hx2) hXY2)
      · exact le_trans h4 (le_trans (mul_le_mul_of_nonpos_left hy.2 hx2) hXY2)
  have hhi : X * Y ≤ (hi : ℝ) := by
    have h1 : (x.1 : ℝ) * (y.1 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) (le_max_left _ _))
    have h2 : (x.1 : ℝ) * (y.2 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) (le_max_left _ _))
    have h3 : (x.2 : ℝ) * (y.1 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) (le_max_right _ _))
    have h4 : (x.2 : ℝ) * (y.2 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _))
    rcases le_total 0 Y with hY | hY
    · have hXY2 : X * Y ≤ (x.2 : ℝ) * Y := mul_le_mul_of_nonneg_right hx.2 hY
      rcases le_total 0 (x.2 : ℝ) with hx2 | hx2
      · exact le_trans hXY2 (le_trans (mul_le_mul_of_nonneg_left hy.2 hx2) h4)
      · exact le_trans hXY2 (le_trans (mul_le_mul_of_nonpos_left hy.1 hx2) h3)
    · have hXY1 : X * Y ≤ (x.1 : ℝ) * Y := mul_le_mul_of_nonpos_right hx.1 hY
      rcases le_total 0 (x.1 : ℝ) with hx1 | hx1
      · exact le_trans hXY1 (le_trans (mul_le_mul_of_nonneg_left hy.2 hx1) h2)
      · exact le_trans hXY1 (le_trans (mul_le_mul_of_nonpos_left hy.1 hx1) h1)
  have hs := scaleR_pos
  constructor
  · have hf := fshr_mul_le lo scaleBits
    change ((fshr lo scaleBits : Int) : ℝ) ≤ rx * ry * scaleR
    have : ((fshr lo scaleBits : Int) : ℝ) * scaleR ≤ (lo : ℝ) := hf
    nlinarith
  · have hc := le_cshr_mul hi scaleBits
    change rx * ry * scaleR ≤ ((cshr hi scaleBits : Int) : ℝ)
    have : (hi : ℝ) ≤ ((cshr hi scaleBits : Int) : ℝ) * scaleR := hc
    nlinarith

lemma abs_le_ivAbsHi {x : Iv} {rx : ℝ} (hx : IvMem x rx) :
    |rx| * scaleR ≤ (ivAbsHi x : ℝ) := by
  have hs := scaleR_pos
  rw [← abs_of_pos hs, ← abs_mul, abs_le]
  have h1 : -(ivAbsHi x : ℝ) ≤ (x.1 : ℝ) := by
    have : (-x.1 : Int) ≤ ivAbsHi x := le_max_left _ _
    have hR : (-(x.1 : ℝ)) ≤ (ivAbsHi x : ℝ) := by exact_mod_cast this
    linarith
  have h2 : (x.2 : ℝ) ≤ (ivAbsHi x : ℝ) := by exact_mod_cast (le_max_right (-x.1) x.2)
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

end ErdosC83a
