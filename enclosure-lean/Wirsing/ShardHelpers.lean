module

public import Wirsing.GkwFullBridge

@[expose] public section

namespace ErdosC83a


def checkEmCoeffsGo (D : Nat) : Nat → Nat → List Int → List Iv → Bool
  | _, _, [], [] => true
  | r, fact2rm2, b :: bs, c :: cs =>
      let fact2r := fact2rm2 * (2 * r - 1) * (2 * r)
      ivLe (ivFrac b (D * fact2r)) c && checkEmCoeffsGo D (r + 1) fact2r bs cs
  | _, _, _, _ => false

def checkEmCoeffs (D : Nat) (bEven : List Int) (emCoeffs : List Iv) : Bool :=
  checkEmCoeffsGo D 1 1 bEven.tail emCoeffs

lemma checkEmCoeffsGo_sound {D Rmax : Nat} {bEven : List Int}
    (hbern : checkBernTable D Rmax bEven = true) :
    ∀ (r : Nat) (bs : List Int) (cs : List Iv),
      1 ≤ r →
      (∀ j : Nat, j < bs.length → bs.getD j 0 = bEven.getD (r + j) 0) →
      r + bs.length - 1 ≤ Rmax →
      checkEmCoeffsGo D r (Nat.factorial (2 * (r - 1))) bs cs = true →
      bs.length = cs.length ∧
      ∀ j : Nat, j < cs.length →
        IvMem (cs.getD j ivZero) (bernNumR (2 * (r + j)) / (Nat.factorial (2 * (r + j)) : ℝ)) := by
  intro r bs
  induction bs generalizing r with
  | nil =>
      intro cs _ _ _ h
      cases cs with
      | nil => exact ⟨rfl, fun _ hj => by simp at hj⟩
      | cons _ _ => simp [checkEmCoeffsGo] at h
  | cons b rest ih =>
      intro cs hr hbs hle h
      cases cs with
      | nil => simp [checkEmCoeffsGo] at h
      | cons c restC =>
          simp only [checkEmCoeffsGo, Bool.and_eq_true] at h
          have hfact : Nat.factorial (2 * (r - 1)) * (2 * r - 1) * (2 * r) = Nat.factorial (2 * r) := by
            have h1 : 2 * r = (2 * (r - 1) + 1) + 1 := by omega
            have h2 : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
            rw [h2, h1, Nat.factorial_succ, Nat.factorial_succ]; ring
          have hb0 : b = bEven.getD r 0 := by simpa using hbs 0 (by simp)
          have hc0 : IvMem c (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) := by
            rw [hfact, hb0] at h
            exact ivLe_mem h.1 (emCoeff_ivMem hbern (by simp at hle; omega))
          have hrest_bs : ∀ j : Nat, j < rest.length → rest.getD j 0 = bEven.getD (r + 1 + j) 0 := by
            intro j hj
            have := hbs (j + 1) (by simp; omega)
            have hidx : r + (j + 1) = r + 1 + j := by omega
            rw [hidx] at this
            simpa using this
          have hfact_next : Nat.factorial (2 * (r - 1)) * (2 * r - 1) * (2 * r) =
              Nat.factorial (2 * (r + 1 - 1)) := by
            simpa [Nat.add_sub_cancel] using hfact
          rw [hfact_next] at h
          have hrec := ih (r + 1) restC (by omega) hrest_bs (by simp at hle; omega) h.2
          refine ⟨by simp [hrec.1], fun j hj => ?_⟩
          cases j with
          | zero => simpa using hc0
          | succ k =>
              simp only [List.getD_cons_succ]
              have hk := hrec.2 k (by simp at hj; omega)
              have hidx : r + 1 + k = r + (k + 1) := by omega
              simpa [hidx] using hk

theorem checkEmCoeffs_sound {D Rmax : Nat} {bEven : List Int} {emCoeffs : List Iv}
    (hbern : checkBernTable D Rmax bEven = true)
    (hlenB : bEven.length = Rmax + 1)
    (hcheck : checkEmCoeffs D bEven emCoeffs = true) :
    emCoeffs.length = Rmax ∧
    ∀ r : Nat, 1 ≤ r → r ≤ emCoeffs.length →
      IvMem (emCoeffs.getD (r - 1) ivZero) (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) := by
  have hbt_len : bEven.tail.length = Rmax := by rw [List.length_tail, hlenB]; omega
  have hbs : ∀ j : Nat, j < bEven.tail.length → bEven.tail.getD j 0 = bEven.getD (1 + j) 0 := by
    intro j _
    cases bEven with
    | nil => simp at hlenB
    | cons _ _ => simp [Nat.add_comm]
  have h1 := checkEmCoeffsGo_sound hbern 1 bEven.tail emCoeffs le_rfl hbs (by omega)
    (by simpa [checkEmCoeffs] using hcheck)
  refine ⟨by omega, fun r hr hle => ?_⟩
  have hmem := h1.2 (r - 1) (by omega)
  have hidx : 1 + (r - 1) = r := by omega
  simpa [hidx] using hmem


def evalZ5ForS (emCoeffs : List Iv) (cNum110 cDen110 cNum180 cDen180 s : Nat) : Iv :=
  if s ≤ 120 then evalZ5 s 260 90 emCoeffs cNum180 cDen180
  else if s ≤ 260 then evalZ5 s 190 55 emCoeffs cNum110 cDen110
  else evalZ5 s 55 0 emCoeffs 0 1

def checkZetaSlice (emCoeffs : List Iv) (cNum110 cDen110 cNum180 cDen180 : Nat) : Nat → List Iv → Bool
  | _, [] => true
  | s, z :: rest =>
      ivLe (evalZ5ForS emCoeffs cNum110 cDen110 cNum180 cDen180 s) z &&
        checkZetaSlice emCoeffs cNum110 cDen110 cNum180 cDen180 (s + 1) rest

theorem checkZetaSlice_sound {emCoeffs : List Iv} {cNum110 cDen110 cNum180 cDen180 : Nat}
    (hlen : 90 ≤ emCoeffs.length)
    (hcoeff : ∀ r : Nat, 1 ≤ r → r ≤ emCoeffs.length →
      IvMem (emCoeffs.getD (r - 1) ivZero) (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)))
    (hcDen110 : 0 < cDen110)
    (hc110 : bernTriangleBound 110 / (Nat.factorial 110 : ℝ) = (cNum110 : ℝ) / (cDen110 : ℝ))
    (hcDen180 : 0 < cDen180)
    (hc180 : bernTriangleBound 180 / (Nat.factorial 180 : ℝ) = (cNum180 : ℝ) / (cDen180 : ℝ)) :
    ∀ (sLo : Nat) (zs : List Iv),
      2 ≤ sLo →
      checkZetaSlice emCoeffs cNum110 cDen110 cNum180 cDen180 sLo zs = true →
      ∀ j : Nat, j < zs.length →
        IvMem (zs.getD j ivZero) ((5 : ℝ) ^ (sLo + j) * hurwitzZeta (sLo + j) (11 / 2)) := by
  intro sLo zs
  induction zs generalizing sLo with
  | nil => intro _ _ j hj; simp at hj
  | cons z rest ih =>
      intro hs h j hj
      simp only [checkZetaSlice, Bool.and_eq_true] at h
      cases j with
      | zero =>
          simp only [Nat.add_zero, List.getD_cons_zero]
          refine ivLe_mem h.1 ?_
          unfold evalZ5ForS
          split_ifs
          · exact evalZ5_mem hs (Or.inr ⟨hlen, hcoeff, hcDen180, hc180⟩)
          · exact evalZ5_mem hs (Or.inr ⟨by omega, hcoeff, hcDen110, hc110⟩)
          · exact evalZ5_mem hs (Or.inl rfl)
      | succ k =>
          simp only [List.getD_cons_succ]
          have hk := ih (sLo + 1) (by omega) h.2 k (by simp at hj; omega)
          have hidx : sLo + 1 + k = sLo + (k + 1) := by omega
          simpa [hidx] using hk


def runMacSlice : List (Int × Nat × Nat) → List Iv × Int → List Iv × Int
  | [], st => st
  | (a, bn, bd) :: rest, (acc, tailAbs) =>
      runMacSlice rest (addMacPole acc tailAbs a bn bd)

theorem runMacSlice_spec {P : Nat} (poles : List (Int × Nat × Nat)) (hval : polesValid poles) :
    ∀ (acc : List Iv) (f : Nat → ℝ) (tailAbs : Int) (rtail : ℝ),
      acc.length = P →
      IvListMem acc f →
      rtail * scaleR ≤ (tailAbs : ℝ) →
      let res := runMacSlice poles (acc, tailAbs)
      res.1.length = P ∧
      IvListMem res.1
        (fun p => f p + (poles.map fun q => poleAlpha q * ((-1 : ℝ) ^ p / poleBeta q ^ (p + 1))).sum) ∧
      (rtail + (poles.map fun q => |poleAlpha q| / poleBeta q ^ (P + 1)).sum) * scaleR ≤ (res.2 : ℝ) := by
  induction poles with
  | nil =>
      intro acc f tailAbs rtail hlen hacc htail
      exact ⟨hlen, by simpa [runMacSlice] using hacc, by simpa [runMacSlice] using htail⟩
  | cons q rest ih =>
      intro acc f tailAbs rtail hlen hacc htail
      rcases q with ⟨a, bn, bd⟩
      dsimp only [runMacSlice]
      have hq := hval (a, bn, bd) (by simp)
      dsimp only at hq
      have hbn : 0 < bn := lt_trans hq.1 hq.2
      have hadd := addMacPole_spec (alphaInt := a) hbn hq.1 hacc htail
      have hrec := ih (fun r hr => hval r (by simp [hr])) _ _ _ _ (by rw [hadd.1, hlen]) hadd.2.1 hadd.2.2
      refine ⟨hrec.1, ?_, ?_⟩
      · intro p hp
        have hm := hrec.2.1 p hp
        convert hm using 1
        simp only [List.map_cons, List.sum_cons]; unfold poleAlpha poleBeta; ring
      · convert hrec.2.2 using 1
        rw [hlen]; simp only [List.map_cons, List.sum_cons]; unfold poleAlpha poleBeta; ring


def runTailSlice (mTail : Nat) : Nat → List Iv → List Iv → List Nat → List Iv × Int → List Iv × Int
  | _, [], _, _, st => st
  | s, dp :: restD, z5s, pow5s, (acc, remHi) =>
      let st' := addTailP acc remHi dp z5s pow5s s
      runTailSlice mTail (s + 1) restD z5s.tail pow5s.tail st'

def buildPow5Go : Nat → Nat → List Nat
  | 0, _ => []
  | rem + 1, cur => cur :: buildPow5Go rem (cur * 5)

lemma buildPow5Go_spec :
    ∀ (rem k : Nat),
      (buildPow5Go rem (5 ^ k)).length = rem ∧
      ∀ j : Nat, j < rem → (buildPow5Go rem (5 ^ k)).getD j 0 = 5 ^ (k + j)
  | 0, _ => ⟨rfl, fun _ hj => by omega⟩
  | rem + 1, k => by
      simp only [buildPow5Go, List.length_cons]
      have hpow : 5 ^ k * 5 = 5 ^ (k + 1) := (pow_succ 5 k).symm
      rw [hpow]
      have hrec := buildPow5Go_spec rem (k + 1)
      refine ⟨congrArg Nat.succ hrec.1, fun j hj => ?_⟩
      cases j with
      | zero => simp
      | succ j' =>
          simp only [List.getD_cons_succ]
          have := hrec.2 j' (by omega)
          have hidx : k + 1 + j' = k + (j' + 1) := by omega
          simpa [hidx] using this

end ErdosC83a
