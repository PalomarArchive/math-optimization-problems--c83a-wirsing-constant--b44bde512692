module

public import Wirsing.FixedPointIv
public import Wirsing.PoleAnalytic
import Wirsing.OperatorIdentity

@[expose] public section

namespace ErdosC83a


def IvListMem (xs : List Iv) (f : Nat → ℝ) : Prop :=
  ∀ i : Nat, i < xs.length → IvMem (xs.getD i ivZero) (f i)

lemma ivListMem_replicate_zero (n : Nat) :
    IvListMem (List.replicate n ivZero) (fun _ => 0) := by
  intro i hi
  simp only [List.length_replicate] at hi
  have hget : (List.replicate n ivZero).getD i ivZero = ivZero := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hi]
  rw [hget]
  exact ivZero_mem

def ivListAdd : List Iv → List Iv → List Iv
  | x :: xs, y :: ys => ivAdd x y :: ivListAdd xs ys
  | [], _ => []
  | _, [] => []

lemma ivListAdd_length : ∀ (xs ys : List Iv), xs.length = ys.length → (ivListAdd xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by simp only [ivListAdd, List.length_cons] at h ⊢; exact congrArg Nat.succ (ivListAdd_length xs ys (by omega))
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma ivListAdd_mem : ∀ {xs ys : List Iv} {fx fy : Nat → ℝ},
    xs.length = ys.length → IvListMem xs fx → IvListMem ys fy →
    IvListMem (ivListAdd xs ys) (fun i => fx i + fy i)
  | [], [], _, _, _, _, _ => fun i hi => by simp [ivListAdd] at hi
  | x :: xs, y :: ys, fx, fy, hlen, hxs, hys => by
      intro i hi
      simp only [ivListAdd, List.length_cons] at hlen hi ⊢
      cases i with
      | zero =>
          simpa using ivAdd_mem (hxs 0 (by simp)) (hys 0 (by simp))
      | succ j =>
          have hxs' : IvListMem xs (fun k => fx (k + 1)) := fun k hk => by
            simpa using hxs (k + 1) (by simp; omega)
          have hys' : IvListMem ys (fun k => fy (k + 1)) := fun k hk => by
            simpa using hys (k + 1) (by simp; omega)
          have hlen_add := ivListAdd_length xs ys (by omega)
          simpa using ivListAdd_mem (by omega) hxs' hys' j (by omega)
  | [], _ :: _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _ => by simp at h

def ivLe (x y : Iv) : Bool :=
  decide (y.1 ≤ x.1) && decide (x.2 ≤ y.2)

lemma ivLe_mem {x y : Iv} {r : ℝ} (hle : ivLe x y = true) (hx : IvMem x r) : IvMem y r := by
  simp only [ivLe, Bool.and_eq_true, decide_eq_true_eq] at hle
  have h1 : (y.1 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hle.1
  have h2 : (x.2 : ℝ) ≤ (y.2 : ℝ) := by exact_mod_cast hle.2
  exact ⟨le_trans h1 hx.1, le_trans hx.2 h2⟩

def ivListLe : List Iv → List Iv → Bool
  | [], [] => true
  | x :: xs, y :: ys => ivLe x y && ivListLe xs ys
  | _, _ => false

lemma ivListLe_sound : ∀ {xs ys : List Iv} {f : Nat → ℝ},
    ivListLe xs ys = true → IvListMem xs f → xs.length = ys.length ∧ IvListMem ys f
  | [], [], _, _, _ => ⟨rfl, fun _ hi => by simp at hi⟩
  | x :: xs, y :: ys, f, hle, hxs => by
      simp only [ivListLe, Bool.and_eq_true] at hle
      have hxs' : IvListMem xs (fun k => f (k + 1)) := fun k hk => by
        simpa using hxs (k + 1) (by simp; omega)
      obtain ⟨hlen, hmem⟩ := ivListLe_sound hle.2 hxs'
      refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => simpa using ivLe_mem hle.1 (hxs 0 (by simp))
      | succ j => simpa using hmem j (by simp at hi; omega)
  | [], _ :: _, _, h, _ => by simp [ivListLe] at h
  | _ :: _, [], _, h, _ => by simp [ivListLe] at h


def addPoleGo : Nat → List Iv → Iv → Iv → List Iv × Iv
  | 0, acc, pw, _ => (acc, pw)
  | 1, a :: rest, pw, _ => (ivAdd a pw :: rest, pw)
  | rem + 2, a :: rest, pw, invNC =>
      let res := addPoleGo (rem + 1) rest (ivMul pw invNC) invNC
      (ivAdd a pw :: res.1, res.2)
  | _ + 1, [], pw, _ => ([], pw)

lemma addPoleGo_spec :
    ∀ (rem : Nat) (acc : List Iv) (f : Nat → ℝ) (pw invNC : Iv) (rpw rinv : ℝ),
      1 ≤ rem → rem ≤ acc.length →
      IvListMem acc f →
      IvMem pw rpw → IvMem invNC rinv →
      (addPoleGo rem acc pw invNC).1.length = acc.length ∧
      IvListMem (addPoleGo rem acc pw invNC).1
        (fun i => f i + if i < rem then rpw * rinv ^ i else 0) ∧
      IvMem (addPoleGo rem acc pw invNC).2 (rpw * rinv ^ (rem - 1)) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
      cases rem' with
      | zero =>
          intro acc f pw invNC rpw rinv _ hlen hacc hpw _
          cases acc with
          | nil => simp at hlen
          | cons a rest =>
              simp only [addPoleGo, List.length_cons, Nat.sub_self, pow_zero, mul_one]
              refine ⟨trivial, fun i hi => ?_, hpw⟩
              cases i with
              | zero =>
                  simpa using ivAdd_mem (hacc 0 (by simp)) hpw
              | succ j =>
                  have hlt : ¬ (j + 1 < 1) := by omega
                  simp only [List.getD_cons_succ, hlt, ↓reduceIte, add_zero]
                  simpa using hacc (j + 1) hi
      | succ rem'' =>
          intro acc f pw invNC rpw rinv _ hlen hacc hpw hinv
          cases acc with
          | nil => simp at hlen
          | cons a rest =>
              simp only [addPoleGo, List.length_cons] at hlen ⊢
              have hrest : IvListMem rest (fun k => f (k + 1)) := fun k hk => by
                simpa using hacc (k + 1) (by simp; omega)
              have hrec := ih rest (fun k => f (k + 1)) (ivMul pw invNC) invNC (rpw * rinv) rinv
                (by omega) (by omega) hrest (ivMul_mem hpw hinv) hinv
              refine ⟨by simp [hrec.1], fun i hi => ?_, ?_⟩
              · cases i with
                | zero =>
                    simpa using ivAdd_mem (hacc 0 (by simp)) hpw
                | succ j =>
                    simp only [List.getD_cons_succ]
                    simp only [List.length_cons] at hi
                    have hj : j < (addPoleGo (rem'' + 1) rest (ivMul pw invNC) invNC).1.length := by
                      rw [hrec.1]; omega
                    have hjm := hrec.2.1 j hj
                    convert hjm using 1
                    by_cases hlt : j < rem'' + 1
                    · have hlt2 : j + 1 < rem'' + 2 := by omega
                      simp only [hlt, hlt2, ↓reduceIte, pow_succ']
                      ring
                    · have hlt2 : ¬ (j + 1 < rem'' + 2) := by omega
                      simp only [hlt, hlt2, ↓reduceIte]
              · convert hrec.2.2 using 1
                rw [show rem'' + 2 - 1 = (rem'' + 1 - 1) + 1 by omega, pow_succ']
                ring

def addPole (acc : List Iv) (remHi : Int) (aIv : Iv) (cNum cDen mCut : Nat) : List Iv × Int :=
  let invC := ivFrac (Int.ofNat cDen) cNum
  let invNC := ivNeg invC
  let pw1 := ivMul (ivMul aIv invC) invNC
  let res := addPoleGo (mCut - 1) acc pw1 invNC
  let absPw := ivAbsHi res.2
  let denLo := 2 * cNum - cDen
  let numRem := absPw * Int.ofNat (cNum * cDen * 8 * mCut)
  let denRem := (denLo * denLo) <<< (mCut - 1)
  (res.1, remHi + cdiv numRem denRem)

lemma addPole_spec {acc : List Iv} {f : Nat → ℝ} {remHi : Int} {rrem : ℝ}
    {aIv : Iv} {A : ℝ} {cNum cDen mCut : Nat}
    (hcDen : 0 < cDen) (hCgt : cDen < 2 * cNum) (hmCut : 2 ≤ mCut) (hmlen : mCut - 1 ≤ acc.length)
    (hacc : IvListMem acc f) (hrem : rrem * scaleR ≤ (remHi : ℝ)) (hA : IvMem aIv A) :
    let res := addPole acc remHi aIv cNum cDen mCut
    let C : ℝ := (cNum : ℝ) / (cDen : ℝ)
    res.1.length = acc.length ∧
    IvListMem res.1
      (fun i => f i + if i + 1 < mCut then A * ((-1 : ℝ) ^ (i + 1) / C ^ (i + 2)) else 0) ∧
    (rrem + (|A| / C ^ mCut) * (C * (2 * (mCut : ℝ))) / ((2 : ℝ) ^ (mCut - 1) * (C - 1 / 2) ^ 2)) * scaleR ≤
      (res.2 : ℝ) := by
  have hcNum : 0 < cNum := by omega
  have hCpos : (0 : ℝ) < (cNum : ℝ) / (cDen : ℝ) := by positivity
  have hinvC : IvMem (ivFrac (Int.ofNat cDen) cNum) (1 / ((cNum : ℝ) / (cDen : ℝ))) := by
    have hm := ivFrac_mem (Int.ofNat cDen) hcNum
    simpa [one_div_div] using hm
  have hinvNC : IvMem (ivNeg (ivFrac (Int.ofNat cDen) cNum)) (-(1 / ((cNum : ℝ) / (cDen : ℝ)))) :=
    ivNeg_mem hinvC
  have hpw1 : IvMem (ivMul (ivMul aIv (ivFrac (Int.ofNat cDen) cNum)) (ivNeg (ivFrac (Int.ofNat cDen) cNum)))
      (A * (1 / ((cNum : ℝ) / (cDen : ℝ))) * (-(1 / ((cNum : ℝ) / (cDen : ℝ))))) :=
    ivMul_mem (ivMul_mem hA hinvC) hinvNC
  have hgo := addPoleGo_spec (mCut - 1) acc f _ _ _ _ (by omega) hmlen hacc hpw1 hinvNC
  dsimp only [addPole]
  refine ⟨hgo.1, ?_, ?_⟩
  · intro i hi
    have hm := hgo.2.1 i hi
    convert hm using 1
    by_cases hlt : i < mCut - 1
    · have hlt2 : i + 1 < mCut := by omega
      simp only [hlt, hlt2, ↓reduceIte]
      have hne : ((cNum : ℝ) / (cDen : ℝ)) ≠ 0 := hCpos.ne'
      rw [neg_eq_neg_one_mul (1 / ((cNum : ℝ) / (cDen : ℝ))), mul_pow, one_div_pow, pow_succ (-1 : ℝ) i,
        show i + 2 = 2 + i by omega, pow_add]
      field_simp [hne]
    · have hlt2 : ¬ (i + 1 < mCut) := by omega
      simp only [hlt, hlt2, ↓reduceIte]
  ·
    set C : ℝ := (cNum : ℝ) / (cDen : ℝ)
    have hlast_eq :
        |A * (1 / C) * (-(1 / C)) * (-(1 / C)) ^ (mCut - 1 - 1)| = |A| / C ^ mCut := by
      have h1 : A * (1 / C) * (-(1 / C)) * (-(1 / C)) ^ (mCut - 1 - 1) =
          (-1 : ℝ) ^ (mCut - 1) * A / C ^ mCut := by
        rw [neg_eq_neg_one_mul (1 / C), mul_pow, one_div_pow]
        have hm2 : 1 + 1 + (mCut - 1 - 1) = mCut := by omega
        have hm1 : 1 + (mCut - 1 - 1) = mCut - 1 := by omega
        have hCpow : C ^ mCut = C * C * C ^ (mCut - 1 - 1) := by
          rw [← pow_two, ← pow_add]; congr 1; omega
        have hnegpow : (-1 : ℝ) ^ (mCut - 1) = (-1 : ℝ) * (-1 : ℝ) ^ (mCut - 1 - 1) := by
          conv_lhs => rw [show mCut - 1 = (mCut - 1 - 1) + 1 by omega, pow_succ']
        rw [hCpow, hnegpow]
        field_simp [hCpos.ne']
      rw [h1, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (pow_pos hCpos mCut)]
    have hpw1_def : ivMul (ivMul aIv (ivFrac (Int.ofNat cDen) cNum)) (ivNeg (ivFrac (Int.ofNat cDen) cNum)) =
        ivMul (ivMul aIv (ivFrac (Int.ofNat cDen) cNum)) (ivNeg (ivFrac (Int.ofNat cDen) cNum)) := rfl
    set pw1 : Iv := ivMul (ivMul aIv (ivFrac (Int.ofNat cDen) cNum)) (ivNeg (ivFrac (Int.ofNat cDen) cNum))
    set invNC : Iv := ivNeg (ivFrac (Int.ofNat cDen) cNum)
    have habs_pw : (|A| / C ^ mCut) * scaleR ≤ (ivAbsHi (addPoleGo (mCut - 1) acc pw1 invNC).2 : ℝ) := by
      rw [← hlast_eq]
      exact abs_le_ivAbsHi hgo.2.2
    have hdenLo_pos : 0 < 2 * cNum - cDen := by omega
    have hdenRem_pos : 0 < ((2 * cNum - cDen) * (2 * cNum - cDen)) <<< (mCut - 1) := by
      rw [Nat.shiftLeft_eq]; exact Nat.mul_pos (Nat.mul_pos hdenLo_pos hdenLo_pos) (Nat.pow_pos (by decide))
    have hcd := le_cdiv_mul (ivAbsHi (addPoleGo (mCut - 1) acc pw1 invNC).2 * Int.ofNat (cNum * cDen * 8 * mCut)) hdenRem_pos
    have hdenLoR : ((2 * cNum - cDen : Nat) : ℝ) = 2 * (cNum : ℝ) - (cDen : ℝ) := by
      rw [Nat.cast_sub (by omega : cDen ≤ 2 * cNum), Nat.cast_mul, Nat.cast_ofNat]
    have hCmlo : C - 1 / 2 = (2 * (cNum : ℝ) - (cDen : ℝ)) / (2 * (cDen : ℝ)) := by
      dsimp [C]; field_simp [(by positivity : (cDen : ℝ) ≠ 0)]
    have hdenRemR : ((((2 * cNum - cDen) * (2 * cNum - cDen)) <<< (mCut - 1) : Nat) : ℝ) =
        (2 * (cNum : ℝ) - (cDen : ℝ)) ^ 2 * (2 : ℝ) ^ (mCut - 1) := by
      rw [Nat.shiftLeft_eq]; push_cast; rw [hdenLoR]; ring
    have hCmlo_pos : (0 : ℝ) < C - 1 / 2 := by
      rw [hCmlo]
      have hsub : (0 : ℝ) < 2 * (cNum : ℝ) - (cDen : ℝ) := by
        have : (cDen : ℝ) < 2 * (cNum : ℝ) := by exact_mod_cast hCgt
        linarith
      positivity
    have hrat_eq :
        (|A| / C ^ mCut) * (C * (2 * (mCut : ℝ))) / ((2 : ℝ) ^ (mCut - 1) * (C - 1 / 2) ^ 2) * scaleR *
          ((((2 * cNum - cDen) * (2 * cNum - cDen)) <<< (mCut - 1) : Nat) : ℝ) =
        ((|A| / C ^ mCut) * scaleR) * ((cNum * cDen * 8 * mCut : Nat) : ℝ) := by
      rw [hdenRemR, hCmlo]
      dsimp [C]
      have h1 : 2 * (cNum : ℝ) - (cDen : ℝ) ≠ 0 := by
        have : (cDen : ℝ) < 2 * (cNum : ℝ) := by exact_mod_cast hCgt
        linarith
      have h1' : (cNum : ℝ) * 2 - (cDen : ℝ) ≠ 0 := by intro h; apply h1; linarith
      have h2 : (cDen : ℝ) ≠ 0 := by positivity
      have h3 : (2 : ℝ) ^ (mCut - 1) ≠ 0 := by positivity
      have h4 : (cNum : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [h1, h1', h2, h3, h4]
      ring
    have hdenRemR_pos : (0 : ℝ) < ((((2 * cNum - cDen) * (2 * cNum - cDen)) <<< (mCut - 1) : Nat) : ℝ) := by
      exact_mod_cast hdenRem_pos
    have hmul_le : ((|A| / C ^ mCut) * scaleR) * ((cNum * cDen * 8 * mCut : Nat) : ℝ) ≤
        (ivAbsHi (addPoleGo (mCut - 1) acc pw1 invNC).2 : ℝ) * ((cNum * cDen * 8 * mCut : Nat) : ℝ) :=
      mul_le_mul_of_nonneg_right habs_pw (Nat.cast_nonneg _)
    have hcast : ((ivAbsHi (addPoleGo (mCut - 1) acc pw1 invNC).2 * Int.ofNat (cNum * cDen * 8 * mCut) : Int) : ℝ) =
        (ivAbsHi (addPoleGo (mCut - 1) acc pw1 invNC).2 : ℝ) * ((cNum * cDen * 8 * mCut : Nat) : ℝ) := by
      simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
    rw [hcast] at hcd
    have hstep_le :
        (|A| / C ^ mCut) * (C * (2 * (mCut : ℝ))) / ((2 : ℝ) ^ (mCut - 1) * (C - 1 / 2) ^ 2) * scaleR ≤
        (cdiv (ivAbsHi (addPoleGo (mCut - 1) acc pw1 invNC).2 * Int.ofNat (cNum * cDen * 8 * mCut))
          (((2 * cNum - cDen) * (2 * cNum - cDen)) <<< (mCut - 1)) : ℝ) := by
      nlinarith [hmul_le, hrat_eq, hcd, hdenRemR_pos]
    simp only [Int.cast_add, add_mul]
    linarith


def addMacGo : List Iv → Iv → Iv → List Iv × Iv
  | [], pw, _ => ([], pw)
  | a :: rest, pw, invNB =>
      let res := addMacGo rest (ivMul pw invNB) invNB
      (ivAdd a pw :: res.1, res.2)

lemma addMacGo_spec :
    ∀ (acc : List Iv) (f : Nat → ℝ) (pw invNB : Iv) (rpw rinv : ℝ),
      IvListMem acc f → IvMem pw rpw → IvMem invNB rinv →
      (addMacGo acc pw invNB).1.length = acc.length ∧
      IvListMem (addMacGo acc pw invNB).1 (fun p => f p + rpw * rinv ^ p) ∧
      IvMem (addMacGo acc pw invNB).2 (rpw * rinv ^ acc.length)
  | [], _, pw, _, rpw, _, _, hpw, _ => by
      simp only [addMacGo, List.length_nil, pow_zero, mul_one]
      exact ⟨trivial, fun _ hi => by simp at hi, hpw⟩
  | a :: rest, f, pw, invNB, rpw, rinv, hacc, hpw, hinv => by
      simp only [addMacGo, List.length_cons]
      have hrest : IvListMem rest (fun k => f (k + 1)) := fun k hk => by
        simpa using hacc (k + 1) (by simp; omega)
      have hrec := addMacGo_spec rest (fun k => f (k + 1)) (ivMul pw invNB) invNB (rpw * rinv) rinv
        hrest (ivMul_mem hpw hinv) hinv
      refine ⟨by simp [hrec.1], fun i hi => ?_, ?_⟩
      · cases i with
        | zero => simpa using ivAdd_mem (hacc 0 (by simp)) hpw
        | succ j =>
            simp only [List.getD_cons_succ]
            simp only [List.length_cons] at hi
            have hjm := hrec.2.1 j (by rw [hrec.1]; omega)
            convert hjm using 1
            rw [pow_succ']; ring
      · convert hrec.2.2 using 1
        rw [pow_succ']; ring

def addMacPole (acc : List Iv) (tailAbs : Int) (alphaInt : Int) (bn bd : Nat) : List Iv × Int :=
  let invB := ivFrac (Int.ofNat bd) bn
  let invNB := ivNeg invB
  let pw0 := ivMul (alphaInt, alphaInt) invB
  let res := addMacGo acc pw0 invNB
  (res.1, tailAbs + ivAbsHi res.2)

lemma addMacPole_spec {acc : List Iv} {f : Nat → ℝ} {tailAbs : Int} {rtail : ℝ}
    {alphaInt : Int} {bn bd : Nat} (hbn : 0 < bn) (hbd : 0 < bd)
    (hacc : IvListMem acc f) (htail : rtail * scaleR ≤ (tailAbs : ℝ)) :
    let res := addMacPole acc tailAbs alphaInt bn bd
    let α : ℝ := (alphaInt : ℝ) / scaleR
    let β : ℝ := (bn : ℝ) / (bd : ℝ)
    res.1.length = acc.length ∧
    IvListMem res.1 (fun p => f p + α * ((-1 : ℝ) ^ p / β ^ (p + 1))) ∧
    (rtail + |α| / β ^ (acc.length + 1)) * scaleR ≤ (res.2 : ℝ) := by
  have hβpos : (0 : ℝ) < (bn : ℝ) / (bd : ℝ) := by positivity
  have hα : IvMem (alphaInt, alphaInt) ((alphaInt : ℝ) / scaleR) := by
    have hs := scaleR_pos.ne'
    constructor <;> (simp only; rw [div_mul_cancel₀ _ hs])
  have hinvB : IvMem (ivFrac (Int.ofNat bd) bn) (1 / ((bn : ℝ) / (bd : ℝ))) := by
    simpa [one_div_div] using ivFrac_mem (Int.ofNat bd) hbn
  have hinvNB := ivNeg_mem hinvB
  have hgo := addMacGo_spec acc f _ _ _ _ hacc (ivMul_mem hα hinvB) hinvNB
  dsimp only [addMacPole]
  refine ⟨hgo.1, ?_, ?_⟩
  · intro p hp
    have hm := hgo.2.1 p hp
    convert hm using 1
    dsimp only
    rw [neg_eq_neg_one_mul (1 / ((bn : ℝ) / (bd : ℝ))), mul_pow, one_div_pow, pow_succ']
    field_simp [hβpos.ne']
  · have habs : |((alphaInt : ℝ) / scaleR) * (1 / ((bn : ℝ) / (bd : ℝ))) *
        (-(1 / ((bn : ℝ) / (bd : ℝ)))) ^ acc.length| =
        |(alphaInt : ℝ) / scaleR| / ((bn : ℝ) / (bd : ℝ)) ^ (acc.length + 1) := by
      rw [neg_eq_neg_one_mul (1 / ((bn : ℝ) / (bd : ℝ))), mul_pow, one_div_pow, abs_mul, abs_mul,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (one_div_pos.2 hβpos),
        abs_of_pos (one_div_pos.2 (pow_pos hβpos _)), pow_succ']
      field_simp [hβpos.ne']
    have hrem := abs_le_ivAbsHi hgo.2.2
    rw [habs] at hrem
    simp only [Int.cast_add, add_mul]
    linarith


def hornerDerivGo : Nat → List Iv → Iv → Iv → Iv
  | _, [], _, acc => acc
  | m, g :: rest, uIv, acc =>
      hornerDerivGo (m - 1) rest uIv (ivAdd (ivMul acc uIv) (ivMulInt g (Int.ofNat m)))

lemma hornerDerivGo_mem (uIv : Iv) (u : ℝ) (hu : IvMem uIv u) :
    ∀ (revG : List Iv) (f : Nat → ℝ) (acc : Iv) (racc : ℝ),
      (∀ j : Nat, j < revG.length → IvMem (revG.getD j ivZero) (f (revG.length - 1 - j))) →
      IvMem acc racc →
      IvMem (hornerDerivGo revG.length revG uIv acc)
        (racc * u ^ revG.length +
          ∑ m ∈ Finset.Ico 1 (revG.length + 1), (m : ℝ) * f (m - 1) * u ^ (m - 1)) := by
  intro revG
  induction revG with
  | nil =>
      intro f acc racc _ hacc
      simp [hornerDerivGo, hacc]
  | cons g rest ih =>
      intro f acc racc hmem hacc
      simp only [List.length_cons, hornerDerivGo, Nat.add_sub_cancel]
      have hg : IvMem g (f rest.length) := by
        have := hmem 0 (by simp)
        simpa using this
      have hrest : ∀ j : Nat, j < rest.length → IvMem (rest.getD j ivZero) (f (rest.length - 1 - j)) := by
        intro j hj
        have := hmem (j + 1) (by simp; omega)
        simpa [show rest.length - (j + 1) = rest.length - 1 - j by omega] using this
      have hacc' : IvMem (ivAdd (ivMul acc uIv) (ivMulInt g (Int.ofNat (rest.length + 1))))
          (racc * u + ((rest.length + 1 : Nat) : ℝ) * f rest.length) :=
        ivAdd_mem (ivMul_mem hacc hu) (by simpa using ivMulInt_mem hg (Int.ofNat (rest.length + 1)))
      have hrec := ih f _ _ hrest hacc'
      convert hrec using 1
      have hIco : Finset.Ico 1 (rest.length + 1 + 1) = insert (rest.length + 1) (Finset.Ico 1 (rest.length + 1)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), Nat.add_sub_cancel, pow_succ]
      ring

def seriesTailBoundGo : Nat → List Iv → Int → Int
  | _, [], acc => acc
  | m, g :: rest, acc =>
      seriesTailBoundGo (m + 1) rest (acc + cshr (Int.ofNat m * ivAbsHi g) (m - 1))

lemma seriesTailBoundGo_sound :
    ∀ (gs : List Iv) (m : Nat) (f : Nat → ℝ) (acc : Int) (racc : ℝ),
      1 ≤ m →
      (∀ j : Nat, j < gs.length → IvMem (gs.getD j ivZero) (f (m + j))) →
      racc * scaleR ≤ (acc : ℝ) →
      (racc + ∑ j ∈ Finset.range gs.length, ((m + j : Nat) : ℝ) * |f (m + j)| / (2 : ℝ) ^ (m + j - 1)) * scaleR ≤
        (seriesTailBoundGo m gs acc : ℝ)
  | [], _, _, _, _, _, _, hacc => by simpa [seriesTailBoundGo] using hacc
  | g :: rest, m, f, acc, racc, hm, hgs, hacc => by
      simp only [seriesTailBoundGo, List.length_cons]
      have hg : IvMem g (f m) := by simpa using hgs 0 (by simp)
      have hterm : ((m : ℝ) * |f m| / (2 : ℝ) ^ (m - 1)) * scaleR ≤
          (cshr (Int.ofNat m * ivAbsHi g) (m - 1) : ℝ) := by
        have hc := le_cshr_mul (Int.ofNat m * ivAbsHi g) (m - 1)
        have hcast : ((Int.ofNat m * ivAbsHi g : Int) : ℝ) = (m : ℝ) * (ivAbsHi g : ℝ) := by
          simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
        rw [hcast] at hc
        have habs := abs_le_ivAbsHi hg
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
        have h1 : (m : ℝ) * (|f m| * scaleR) ≤ (m : ℝ) * (ivAbsHi g : ℝ) :=
          mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg _)
        have h2 : ((m : ℝ) * |f m| / (2 : ℝ) ^ (m - 1)) * scaleR * (2 : ℝ) ^ (m - 1) =
            (m : ℝ) * (|f m| * scaleR) := by field_simp [h2pos.ne']
        nlinarith
      have hacc' : (racc + (m : ℝ) * |f m| / (2 : ℝ) ^ (m - 1)) * scaleR ≤
          ((acc + cshr (Int.ofNat m * ivAbsHi g) (m - 1) : Int) : ℝ) := by
        rw [Int.cast_add, add_mul]; linarith [hacc, hterm]
      have hrest : ∀ j : Nat, j < rest.length → IvMem (rest.getD j ivZero) (f (m + 1 + j)) := by
        intro j hj
        have := hgs (j + 1) (by simp; omega)
        simpa [show m + (j + 1) = m + 1 + j by omega] using this
      have hrec := seriesTailBoundGo_sound rest (m + 1) f _ _ (by omega) hrest hacc'
      convert hrec using 1
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hcongr :
          ∑ j ∈ Finset.range rest.length, ((m + 1 + j : Nat) : ℝ) * |f (m + 1 + j)| / (2 : ℝ) ^ (m + 1 + j - 1) =
          ∑ j ∈ Finset.range rest.length, ((m + (j + 1) : Nat) : ℝ) * |f (m + (j + 1))| / (2 : ℝ) ^ (m + (j + 1) - 1) := by
        apply Finset.sum_congr rfl
        intro j _
        have hidx : m + 1 + j = m + (j + 1) := by omega
        rw [hidx]
      rw [hcongr]; ring

end ErdosC83a
