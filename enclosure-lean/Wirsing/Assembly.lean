module

public import Wirsing.CertBridge

@[expose] public section

namespace ErdosC83a


def piece1PoleA (lamIv : Iv) (alphaInt : Int) (bn bd : Nat) : Iv :=
  ivDivNat (ivMulInt (ivMul lamIv (-alphaInt, -alphaInt)) (Int.ofNat (bn - bd))) bd

def runPiece1Slice (lamIv : Iv) : List ((Int × Nat × Nat) × Nat) → List Iv × Int → List Iv × Int
  | [], st => st
  | ((a, bn, bd), mCut) :: rest, (acc, remHi) =>
      let aIv := piece1PoleA lamIv a bn bd
      let cNum := bd + 2 * bn
      let cDen := 2 * bd
      runPiece1Slice lamIv rest (addPole acc remHi aIv cNum cDen mCut)

theorem runPiece1Slice_spec {lamInt : Int} {M : Nat}
    (slice : List ((Int × Nat × Nat) × Nat))
    (hvalid : ∀ e ∈ slice, 0 < e.1.2.2 ∧ e.1.2.2 < e.1.2.1 ∧ 2 ≤ e.2 ∧ e.2 - 1 ≤ M - 1) :
    ∀ (acc : List Iv) (f : Nat → ℝ) (remHi : Int) (rrem : ℝ),
      acc.length = M - 1 →
      IvListMem acc f →
      rrem * scaleR ≤ (remHi : ℝ) →
      let res := runPiece1Slice (lamInt, lamInt) slice (acc, remHi)
      let lam : ℝ := (lamInt : ℝ) / scaleR
      res.1.length = M - 1 ∧
      ∃ (G : Nat → ℝ) (remAdd : ℝ),
        IvListMem res.1 (fun i => f i + G i) ∧
        (rrem + remAdd) * scaleR ≤ (res.2 : ℝ) ∧
        ∀ u : ℝ, |u| ≤ 1 / 2 →
          |lam * phiHat (slice.map Prod.fst) (1 / 2 + u) -
            ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G (m - 1) * u ^ (m - 1)| ≤ remAdd := by
  induction slice with
  | nil =>
      intro acc f remHi rrem hlen hacc hrem
      refine ⟨hlen, fun _ => 0, 0, ?_, by simpa [runPiece1Slice] using hrem, fun u _ => ?_⟩
      · simpa [runPiece1Slice] using hacc
      · simp [phiHat]
  | cons e rest ih =>
      intro acc f remHi rrem hlen hacc hrem
      rcases e with ⟨⟨a, bn, bd⟩, mCut⟩
      dsimp only [runPiece1Slice]
      have he := hvalid ((a, bn, bd), mCut) (by simp)
      dsimp only at he
      obtain ⟨hbd, hbd_lt, hm2, hmlen⟩ := he
      have hrest_val : ∀ e' ∈ rest, 0 < e'.1.2.2 ∧ e'.1.2.2 < e'.1.2.1 ∧ 2 ≤ e'.2 ∧ e'.2 - 1 ≤ M - 1 :=
        fun e' he' => hvalid e' (by simp [he'])
      set lam : ℝ := (lamInt : ℝ) / scaleR
      set α : ℝ := (a : ℝ) / scaleR
      set β : ℝ := (bn : ℝ) / (bd : ℝ)
      have hlam_mem : IvMem (lamInt, lamInt) lam := by
        have hs := scaleR_pos.ne'; constructor <;> (simp only; rw [div_mul_cancel₀ _ hs])
      have hna_mem : IvMem (-a, -a) (-α) := by
        have hs := scaleR_pos.ne'
        constructor <;> (simp only [Int.cast_neg, neg_mul]; rw [div_mul_cancel₀ _ hs])
      have hA_mem : IvMem (piece1PoleA (lamInt, lamInt) a bn bd) (-lam * α * (β - 1)) := by
        unfold piece1PoleA
        have hm := ivDivNat_mem (ivMulInt_mem (ivMul_mem hlam_mem hna_mem) (Int.ofNat (bn - bd))) hbd
        convert hm using 1
        rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_sub (le_of_lt hbd_lt)]
        dsimp [β]; field_simp [(by positivity : (bd : ℝ) ≠ 0)]
      have hC_eq : ((bd + 2 * bn : Nat) : ℝ) / ((2 * bd : Nat) : ℝ) = 1 / 2 + β := by
        dsimp [β]; push_cast; field_simp [(by positivity : (bd : ℝ) ≠ 0)]
      have hadd := addPole_spec (by omega : 0 < 2 * bd) (by omega : 2 * bd < 2 * (bd + 2 * bn))
        hm2 (by omega) hacc hrem hA_mem
      have hrec := ih hrest_val _ _ _ _ (by rw [hadd.1, hlen]) hadd.2.1 hadd.2.2
      obtain ⟨hlen', G_rest, rem_rest, hmem_rest, hrem_rest, herr_rest⟩ := hrec
      set g0 : Nat → ℝ := fun i =>
        if i + 1 < mCut then (-lam * α * (β - 1)) * ((-1 : ℝ) ^ (i + 1) / (1 / 2 + β) ^ (i + 2)) else 0
      set rem0 : ℝ :=
        (|-lam * α * (β - 1)| / (1 / 2 + β) ^ mCut) * ((1 / 2 + β) * (2 * (mCut : ℝ))) /
          ((2 : ℝ) ^ (mCut - 1) * (1 / 2 + β - 1 / 2) ^ 2)
      refine ⟨hlen', fun i => g0 i + G_rest i, rem0 + rem_rest, ?_, ?_, ?_⟩
      · intro i hi
        have hm := hmem_rest i hi
        convert hm using 1
        dsimp [g0]; rw [hC_eq]; ring
      · convert hrem_rest using 1
        dsimp [rem0]; rw [hC_eq]; ring
      · intro u hu
        have hβ1 : 1 < β := by
          dsimp [β]; exact (one_lt_div (by exact_mod_cast hbd)).2 (by exact_mod_cast hbd_lt)
        have hpole := pole_deriv_rem_bound (-lam * α * (β - 1)) (C := 1 / 2 + β) (by linarith) hu (by omega : 1 ≤ mCut)
        have hsum_cut :
            ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * g0 (m - 1) * u ^ (m - 1) =
            ∑ m ∈ Finset.Ico 1 mCut, (m : ℝ) * ((-lam * α * (β - 1)) * ((-1 : ℝ) ^ m / (1 / 2 + β) ^ (m + 1))) * u ^ (m - 1) := by
          have hsub : Finset.Ico 1 mCut ⊆ Finset.Ico 1 M := fun m hm => by
            simp only [Finset.mem_Ico] at hm ⊢; omega
          rw [← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl
            intro m hm
            have hm1 : 1 ≤ m := (Finset.mem_Ico.1 hm).1
            have hmlt : m < mCut := (Finset.mem_Ico.1 hm).2
            dsimp [g0]
            have h1 : m - 1 + 1 = m := by omega
            have h2 : m - 1 + 2 = m + 1 := by omega
            rw [h1, h2]; simp only [hmlt, ↓reduceIte]
          · intro m hm hnot
            simp only [Finset.mem_Ico] at hm hnot
            dsimp [g0]
            have h1 : m - 1 + 1 = m := by omega
            have hng : ¬ (m < mCut) := by omega
            rw [h1]; simp only [hng, ↓reduceIte]; ring
        have hhead_eq : lam * (poleAlpha (a, bn, bd) * (poleBeta (a, bn, bd) - 1) / (1 / 2 + u + poleBeta (a, bn, bd)) ^ 2) =
            -(-lam * α * (β - 1)) / ((1 / 2 + β) + u) ^ 2 := by
          unfold poleAlpha poleBeta; dsimp [α, β]; ring
        have hphi_split : lam * phiHat (((a, bn, bd), mCut) :: rest |>.map Prod.fst) (1 / 2 + u) =
            -(-lam * α * (β - 1)) / ((1 / 2 + β) + u) ^ 2 + lam * phiHat (rest.map Prod.fst) (1 / 2 + u) := by
          unfold phiHat; simp only [List.map_cons, List.sum_cons, mul_add, hhead_eq]
        have hsum_split :
            ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * (g0 (m - 1) + G_rest (m - 1)) * u ^ (m - 1) =
            (∑ m ∈ Finset.Ico 1 mCut, (m : ℝ) * ((-lam * α * (β - 1)) * ((-1 : ℝ) ^ m / (1 / 2 + β) ^ (m + 1))) * u ^ (m - 1)) +
              ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G_rest (m - 1) * u ^ (m - 1) := by
          rw [← hsum_cut, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro m _; ring
        rw [hphi_split, hsum_split]
        have htri := abs_add_le
          (-(-lam * α * (β - 1)) / ((1 / 2 + β) + u) ^ 2 -
            ∑ m ∈ Finset.Ico 1 mCut, (m : ℝ) * ((-lam * α * (β - 1)) * ((-1 : ℝ) ^ m / (1 / 2 + β) ^ (m + 1))) * u ^ (m - 1))
          (lam * phiHat (rest.map Prod.fst) (1 / 2 + u) -
            ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G_rest (m - 1) * u ^ (m - 1))
        have herr_r := herr_rest u hu
        have hrew : -(-lam * α * (β - 1)) / (1 / 2 + β + u) ^ 2 + lam * phiHat (List.map Prod.fst rest) (1 / 2 + u) -
            ((∑ m ∈ Finset.Ico 1 mCut, (m : ℝ) * (-lam * α * (β - 1) * ((-1 : ℝ) ^ m / (1 / 2 + β) ^ (m + 1))) * u ^ (m - 1)) +
              ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G_rest (m - 1) * u ^ (m - 1)) =
            (-(-lam * α * (β - 1)) / ((1 / 2 + β) + u) ^ 2 -
              ∑ m ∈ Finset.Ico 1 mCut, (m : ℝ) * (-lam * α * (β - 1) * ((-1 : ℝ) ^ m / (1 / 2 + β) ^ (m + 1))) * u ^ (m - 1)) +
            (lam * phiHat (List.map Prod.fst rest) (1 / 2 + u) -
              ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G_rest (m - 1) * u ^ (m - 1)) := by ring
        rw [hrew]
        linarith

def runPiece2BSlice : List (Nat × (Int × Nat × Nat) × Nat) → List Iv × Int → List Iv × Int
  | [], st => st
  | (k, (a, bn, bd), mCut) :: rest, (acc, remHi) =>
      let aIv := ivDivNat (ivMulInt (a, a) (Int.ofNat ((k - 1) * bn + bd))) bn
      let cNum := (2 * k + 1) * bn + 2 * bd
      let cDen := 2 * bn
      runPiece2BSlice rest (addPole acc remHi aIv cNum cDen mCut)

theorem runPiece2BSlice_spec {M : Nat}
    (slice : List (Nat × (Int × Nat × Nat) × Nat))
    (hvalid : ∀ e ∈ slice, 1 ≤ e.1 ∧ 0 < e.2.1.2.2 ∧ e.2.1.2.2 < e.2.1.2.1 ∧ 2 ≤ e.2.2 ∧ e.2.2 - 1 ≤ M - 1) :
    ∀ (acc : List Iv) (f : Nat → ℝ) (remHi : Int) (rrem : ℝ),
      acc.length = M - 1 →
      IvListMem acc f →
      rrem * scaleR ≤ (remHi : ℝ) →
      let res := runPiece2BSlice slice (acc, remHi)
      res.1.length = M - 1 ∧
      ∃ (G : Nat → ℝ) (remAdd : ℝ),
        IvListMem res.1 (fun i => f i + G i) ∧
        (rrem + remAdd) * scaleR ≤ (res.2 : ℝ) ∧
        ∀ u : ℝ, |u| ≤ 1 / 2 →
          |(slice.map fun e =>
              -(poleAlpha e.2.1 * (((e.1 - 1 : Nat) : ℝ) + 1 / poleBeta e.2.1)) /
                ((1 / 2 + u) + (e.1 : ℝ) + 1 / poleBeta e.2.1) ^ 2).sum -
            ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G (m - 1) * u ^ (m - 1)| ≤ remAdd := by
  induction slice with
  | nil =>
      intro acc f remHi rrem hlen hacc hrem
      exact ⟨hlen, fun _ => 0, 0, by simpa [runPiece2BSlice] using hacc, by simpa [runPiece2BSlice] using hrem, fun _ _ => by simp⟩
  | cons e rest ih =>
      intro acc f remHi rrem hlen hacc hrem
      rcases e with ⟨k, ⟨a, bn, bd⟩, mCut⟩
      dsimp only [runPiece2BSlice]
      have he := hvalid (k, (a, bn, bd), mCut) (by simp)
      dsimp only at he
      obtain ⟨hk1, hbd, hbd_lt, hm2, hmlen⟩ := he
      have hbn : 0 < bn := lt_trans hbd hbd_lt
      have hrest_val : ∀ e' ∈ rest, 1 ≤ e'.1 ∧ 0 < e'.2.1.2.2 ∧ e'.2.1.2.2 < e'.2.1.2.1 ∧ 2 ≤ e'.2.2 ∧ e'.2.2 - 1 ≤ M - 1 :=
        fun e' he' => hvalid e' (by simp [he'])
      set α : ℝ := (a : ℝ) / scaleR
      set β : ℝ := (bn : ℝ) / (bd : ℝ)
      have hα_mem : IvMem (a, a) α := by
        have hs := scaleR_pos.ne'; constructor <;> (simp only; rw [div_mul_cancel₀ _ hs])
      set A_kr : ℝ := α * (((k - 1 : Nat) : ℝ) + 1 / β)
      set C_kr : ℝ := (k : ℝ) + 1 / 2 + 1 / β
      have hA_mem : IvMem (ivDivNat (ivMulInt (a, a) (Int.ofNat ((k - 1) * bn + bd))) bn) A_kr := by
        have hm := ivDivNat_mem (ivMulInt_mem hα_mem (Int.ofNat ((k - 1) * bn + bd))) hbn
        convert hm using 1
        dsimp [A_kr, β]
        push_cast
        field_simp [(by positivity : (bn : ℝ) ≠ 0), (by positivity : (bd : ℝ) ≠ 0)]
      have hC_eq : (((2 * k + 1) * bn + 2 * bd : Nat) : ℝ) / ((2 * bn : Nat) : ℝ) = C_kr := by
        dsimp [C_kr, β]; push_cast
        field_simp [(by positivity : (bn : ℝ) ≠ 0), (by positivity : (bd : ℝ) ≠ 0)]
      have hCgt : 2 * bn < 2 * ((2 * k + 1) * bn + 2 * bd) := by nlinarith
      have hadd := addPole_spec (by omega : 0 < 2 * bn) hCgt hm2 (by omega) hacc hrem hA_mem
      have hrec := ih hrest_val _ _ _ _ (by rw [hadd.1, hlen]) hadd.2.1 hadd.2.2
      obtain ⟨hlen', G_rest, rem_rest, hmem_rest, hrem_rest, herr_rest⟩ := hrec
      set g0 : Nat → ℝ := fun i =>
        if i + 1 < mCut then A_kr * ((-1 : ℝ) ^ (i + 1) / C_kr ^ (i + 2)) else 0
      set rem0 : ℝ :=
        (|A_kr| / C_kr ^ mCut) * (C_kr * (2 * (mCut : ℝ))) / ((2 : ℝ) ^ (mCut - 1) * (C_kr - 1 / 2) ^ 2)
      refine ⟨hlen', fun i => g0 i + G_rest i, rem0 + rem_rest, ?_, ?_, ?_⟩
      · intro i hi
        have hm := hmem_rest i hi
        convert hm using 1; dsimp [g0]; rw [hC_eq]; ring
      · convert hrem_rest using 1; dsimp [rem0]; rw [hC_eq]; ring
      · intro u hu
        have hC_gt_half : 1 / 2 < C_kr := by
          dsimp [C_kr, β]
          have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have h2 : (0 : ℝ) < 1 / ((bn : ℝ) / (bd : ℝ)) := by positivity
          linarith
        have hpole := pole_deriv_rem_bound A_kr hC_gt_half hu (by omega : 1 ≤ mCut)
        have hsum_cut :
            ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * g0 (m - 1) * u ^ (m - 1) =
            ∑ m ∈ Finset.Ico 1 mCut, (m : ℝ) * (A_kr * ((-1 : ℝ) ^ m / C_kr ^ (m + 1))) * u ^ (m - 1) := by
          have hsub : Finset.Ico 1 mCut ⊆ Finset.Ico 1 M := fun m hm => by
            simp only [Finset.mem_Ico] at hm ⊢; omega
          rw [← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl; intro m hm
            have hm1 : 1 ≤ m := (Finset.mem_Ico.1 hm).1
            have hmlt : m < mCut := (Finset.mem_Ico.1 hm).2
            dsimp [g0]; rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega]
            simp only [hmlt, ↓reduceIte]
          · intro m hm hnot
            simp only [Finset.mem_Ico] at hm hnot
            dsimp [g0]; rw [show m - 1 + 1 = m by omega]
            have hng : ¬ (m < mCut) := by omega
            simp only [hng, ↓reduceIte]; ring
        have hhead_eq : -(poleAlpha (a, bn, bd) * (((k - 1 : Nat) : ℝ) + 1 / poleBeta (a, bn, bd))) /
            ((1 / 2 + u) + (k : ℝ) + 1 / poleBeta (a, bn, bd)) ^ 2 = -A_kr / (C_kr + u) ^ 2 := by
          unfold poleAlpha poleBeta; dsimp [A_kr, C_kr, α, β]; ring_nf
        have hsum_split :
            ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * (g0 (m - 1) + G_rest (m - 1)) * u ^ (m - 1) =
            (∑ m ∈ Finset.Ico 1 mCut, (m : ℝ) * (A_kr * ((-1 : ℝ) ^ m / C_kr ^ (m + 1))) * u ^ (m - 1)) +
              ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G_rest (m - 1) * u ^ (m - 1) := by
          rw [← hsum_cut, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro m _; ring
        simp only [List.map_cons, List.sum_cons, hhead_eq, hsum_split]
        have htri := abs_add_le
          (-A_kr / (C_kr + u) ^ 2 - ∑ m ∈ Finset.Ico 1 mCut, (m : ℝ) * (A_kr * ((-1 : ℝ) ^ m / C_kr ^ (m + 1))) * u ^ (m - 1))
          ((rest.map fun e => -(poleAlpha e.2.1 * (((e.1 - 1 : Nat) : ℝ) + 1 / poleBeta e.2.1)) /
            ((1 / 2 + u) + (e.1 : ℝ) + 1 / poleBeta e.2.1) ^ 2).sum -
            ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G_rest (m - 1) * u ^ (m - 1))
        have herr_r := herr_rest u hu
        have hrew : -A_kr / (C_kr + u) ^ 2 +
            (List.map (fun e => -(poleAlpha e.2.1 * (((e.1 - 1 : Nat) : ℝ) + 1 / poleBeta e.2.1)) /
              (1 / 2 + u + (e.1 : ℝ) + 1 / poleBeta e.2.1) ^ 2) rest).sum -
            ((∑ m ∈ Finset.Ico 1 mCut, (m : ℝ) * (A_kr * ((-1 : ℝ) ^ m / C_kr ^ (m + 1))) * u ^ (m - 1)) +
              ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G_rest (m - 1) * u ^ (m - 1)) =
            (-A_kr / (C_kr + u) ^ 2 -
              ∑ m ∈ Finset.Ico 1 mCut, (m : ℝ) * (A_kr * ((-1 : ℝ) ^ m / C_kr ^ (m + 1))) * u ^ (m - 1)) +
            ((List.map (fun e => -(poleAlpha e.2.1 * (((e.1 - 1 : Nat) : ℝ) + 1 / poleBeta e.2.1)) /
              (1 / 2 + u + (e.1 : ℝ) + 1 / poleBeta e.2.1) ^ 2) rest).sum -
              ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G_rest (m - 1) * u ^ (m - 1)) := by ring
        rw [hrew]
        linarith

def checkPhiPos16Go (rev25 : List Iv) (phiTailHi lamInt : Int) : Nat → Bool
  | 0 => true
  | j + 1 =>
      let lo := (ivFrac (Int.ofNat j - 8) 16).1
      let hi := (ivFrac (Int.ofNat j - 7) 16).2
      let val := hornerDerivGo 25 rev25 (lo, hi) ivZero
      decide (7 * lamInt ≤ val.1 - phiTailHi) && checkPhiPos16Go rev25 phiTailHi lamInt j

def checkPhiPos16 (g1 : List Iv) (phiTailHi lamInt : Int) : Bool :=
  checkPhiPos16Go (g1.take 25).reverse phiTailHi lamInt 16

lemma checkPhiPos16_sound {g1 : List Iv} {G1 : Nat → ℝ} {phiTailHi lamInt : Int} {rem1 : ℝ} {M : Nat}
    (hM : 26 ≤ M) (hlen : g1.length = M - 1) (hg1 : IvListMem g1 G1) (hlam_pos : 0 < lamInt)
    (htail : (rem1 + ∑ j ∈ Finset.range (g1.drop 25).length,
      ((26 + j : Nat) : ℝ) * |G1 (25 + j)| / (2 : ℝ) ^ (26 + j - 1)) * scaleR ≤ (phiTailHi : ℝ))
    (hcheck : checkPhiPos16 g1 phiTailHi lamInt = true)
    {phi : ℝ → ℝ}
    (herr : ∀ u : ℝ, |u| ≤ 1 / 2 →
      |((lamInt : ℝ) / scaleR) * phi (1 / 2 + u) - ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)| ≤ rem1) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 7 ≤ phi x := by
  intro x hx
  set u : ℝ := x - 1 / 2
  have hu : |u| ≤ 1 / 2 := by dsimp only [u]; rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have h12u : 1 / 2 + u = x := by dsimp [u]; ring
  set j : Nat := min 15 (Nat.floor (16 * x))
  have hj_lt : j < 16 := by dsimp [j]; omega
  have hu_lo : ((Int.ofNat j - 8 : Int) : ℝ) / 16 ≤ u := by
    dsimp [j, u]
    have hfl : (Nat.floor (16 * x) : ℝ) ≤ 16 * x := Nat.floor_le (by linarith [hx.1])
    have hmin : ((min 15 (Nat.floor (16 * x)) : Nat) : ℝ) ≤ (Nat.floor (16 * x) : ℝ) := by
      exact_mod_cast min_le_right 15 (Nat.floor (16 * x))
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    linarith
  have hu_hi : u ≤ ((Int.ofNat j - 7 : Int) : ℝ) / 16 := by
    dsimp [j, u]
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    by_cases h15 : 15 ≤ Nat.floor (16 * x)
    · rw [min_eq_left h15]; push_cast; linarith [hx.2]
    · rw [min_eq_right (by omega)]
      have hlt : 16 * x < (Nat.floor (16 * x) : ℝ) + 1 := Nat.lt_floor_add_one (16 * x)
      linarith
  set uIv : Iv := ((ivFrac (Int.ofNat j - 8) 16).1, (ivFrac (Int.ofNat j - 7) 16).2)
  have hu_mem : IvMem uIv u := by
    have h1 := ivFrac_mem (Int.ofNat j - 8) (by decide : 0 < 16)
    have h2 := ivFrac_mem (Int.ofNat j - 7) (by decide : 0 < 16)
    have hs := scaleR_pos
    exact ⟨le_trans h1.1 (mul_le_mul_of_nonneg_right hu_lo hs.le),
           le_trans (mul_le_mul_of_nonneg_right hu_hi hs.le) h2.2⟩
  have hj_check : 7 * lamInt ≤ (hornerDerivGo 25 (g1.take 25).reverse uIv ivZero).1 - phiTailHi := by
    have hgo_sound : ∀ n : Nat, checkPhiPos16Go (g1.take 25).reverse phiTailHi lamInt n = true →
        ∀ k < n, 7 * lamInt ≤
          (hornerDerivGo 25 (g1.take 25).reverse
            ((ivFrac (Int.ofNat k - 8) 16).1, (ivFrac (Int.ofNat k - 7) 16).2) ivZero).1 - phiTailHi := by
      intro n
      induction n with
      | zero => intro _ k hk; omega
      | succ n' ihn =>
          intro h k hk
          simp only [checkPhiPos16Go, Bool.and_eq_true, decide_eq_true_eq] at h
          by_cases hkn : k = n'
          · subst hkn; exact h.1
          · exact ihn h.2 k (by omega)
    exact hgo_sound 16 hcheck j hj_lt
  have hrev_len : (g1.take 25).reverse.length = 25 := by
    rw [List.length_reverse, List.length_take]; omega
  have hrev_mem : ∀ i : Nat, i < (g1.take 25).reverse.length →
      IvMem ((g1.take 25).reverse.getD i ivZero) (G1 ((g1.take 25).reverse.length - 1 - i)) := by
    intro i hi
    rw [hrev_len] at hi ⊢
    have hget : (g1.take 25).reverse.getD i ivZero = g1.getD (25 - 1 - i) ivZero := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [List.length_take]; omega)]
      rw [List.length_take, min_eq_left (by omega)]
      have hidx : 25 - 1 - i < 25 := by omega
      rw [List.getElem?_take_of_lt hidx]
    rw [hget]
    exact hg1 (25 - 1 - i) (by omega)
  have hhorn := hornerDerivGo_mem uIv u hu_mem (g1.take 25).reverse G1 ivZero 0 hrev_mem ivZero_mem
  rw [hrev_len, zero_mul, zero_add] at hhorn
  have hsplit_sum :
      ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1) =
      (∑ m ∈ Finset.Ico (1 : Nat) 26, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)) +
        ∑ j ∈ Finset.range (g1.drop 25).length, ((26 + j : Nat) : ℝ) * G1 (25 + j) * u ^ (25 + j) := by
    have hIco : Finset.Ico 1 M = Finset.Ico 1 26 ∪ Finset.Ico 26 M := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico 1 26) (Finset.Ico 26 M) :=
      Finset.disjoint_left.2 fun m h1 h2 => by simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hIco, Finset.sum_union hdisj]
    congr 1
    have hdlen : (g1.drop 25).length = M - 26 := by rw [List.length_drop, hlen]; omega
    rw [hdlen]
    refine Finset.sum_bij (fun m _ => m - 26) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Ico] at hm; simp only [Finset.mem_range]; omega
    · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_Ico] at hm1 hm2; omega
    · intro k hk; simp only [Finset.mem_range] at hk; exact ⟨26 + k, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      simp only [Finset.mem_Ico] at hm
      rw [show 26 + (m - 26) = m by omega, show 25 + (m - 26) = m - 1 by omega]
  have htail_abs :
      |∑ j ∈ Finset.range (g1.drop 25).length, ((26 + j : Nat) : ℝ) * G1 (25 + j) * u ^ (25 + j)| ≤
      ∑ j ∈ Finset.range (g1.drop 25).length, ((26 + j : Nat) : ℝ) * |G1 (25 + j)| / (2 : ℝ) ^ (26 + j - 1) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    have hup : |u| ^ (25 + k) ≤ (1 / 2 : ℝ) ^ (25 + k) := pow_le_pow_left₀ (abs_nonneg _) hu _
    have hmul := mul_le_mul_of_nonneg_left hup (show 0 ≤ ((26 + k : Nat) : ℝ) * |G1 (25 + k)| by positivity)
    rw [one_div_pow] at hmul
    rw [show 26 + k - 1 = 25 + k by omega]
    linarith [show ((26 + k : Nat) : ℝ) * |G1 (25 + k)| * (1 / (2 : ℝ) ^ (25 + k)) =
      ((26 + k : Nat) : ℝ) * |G1 (25 + k)| / (2 : ℝ) ^ (25 + k) by ring]
  have herr_u := herr u hu
  rw [h12u, hsplit_sum] at herr_u
  have hlamR_pos : (0 : ℝ) < (lamInt : ℝ) := by exact_mod_cast hlam_pos
  have hscale := scaleR_pos
  have hj_R : 7 * (lamInt : ℝ) ≤ ((hornerDerivGo 25 (g1.take 25).reverse uIv ivZero).1 : ℝ) - (phiTailHi : ℝ) := by
    exact_mod_cast hj_check
  have hlo_phi : 7 * ((lamInt : ℝ) / scaleR) ≤ ((lamInt : ℝ) / scaleR) * phi x := by
    have h1 : (7 * (lamInt : ℝ)) ≤ ((lamInt : ℝ) / scaleR) * phi x * scaleR := by
      have h2 := (abs_le.1 herr_u).1
      have h3 := (abs_le.1 htail_abs).1
      nlinarith [hhorn.1, htail, hj_R, hscale]
    have h4 : (7 * ((lamInt : ℝ) / scaleR)) * scaleR = 7 * (lamInt : ℝ) := by field_simp [hscale.ne']
    nlinarith
  have hlam_div_pos : 0 < (lamInt : ℝ) / scaleR := div_pos hlamR_pos hscale
  nlinarith

theorem assemble_wirsing_enclosure {poles : List (Int × Nat × Nat)} (hval : polesValid poles)
    {lam eps : ℝ}
    (hphi_ge7 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 7 ≤ phiHat poles x)
    (herr : ∀ x ∈ Set.Icc (0 : ℝ) 1, |lam * phiHat poles x - wirsingOp (phiHat poles) x| ≤ eps)
    (hlo : wirsingLo < lam - eps / 7)
    (hhi : lam + eps / 7 < wirsingHi) :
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
  have hφc : ContinuousOn (phiHat poles) (Set.Icc 0 1) := continuousOn_phiHat hval
  have hφpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < phiHat poles x := fun x hx => by linarith [hphi_ge7 x hx]
  have hφ_lo : ∀ x ∈ Set.Icc (0 : ℝ) 1, (lam - eps / 7) * phiHat poles x ≤ wirsingOp (phiHat poles) x := by
    intro x hx
    have h1 := (abs_le.1 (herr x hx)).2
    have h7 := hphi_ge7 x hx
    have heps : 0 ≤ eps := le_trans (abs_nonneg _) (herr x hx)
    nlinarith
  have hφ_hi : ∀ x ∈ Set.Icc (0 : ℝ) 1, wirsingOp (phiHat poles) x ≤ (lam + eps / 7) * phiHat poles x := by
    intro x hx
    have h1 := (abs_le.1 (herr x hx)).1
    have h7 := hphi_ge7 x hx
    have heps : 0 ≤ eps := le_trans (abs_nonneg _) (herr x hx)
    nlinarith
  constructor
  · intro f h eigLam hhc hFd heig_f hhnn hhpos
    have heig_h : ∀ x ∈ Set.Icc (0 : ℝ) 1, wirsingOp h x = eigLam * h x := by
      intro x hx
      have hd1 := hasDerivAt_one_add_mul_gkwOp hhc hFd hx
      have hd1w : HasDerivWithinAt (fun t => (1 + t) * gkwOp f t) (-wirsingOp h x) (Set.Icc 0 1) x :=
        hd1.hasDerivWithinAt
      have hd2w : HasDerivWithinAt (fun t => -eigLam * ((1 + t) * f t)) (-eigLam * h x) (Set.Icc 0 1) x :=
        ((hFd x hx).const_mul (-eigLam)).hasDerivWithinAt
      have heq_on : Set.EqOn (fun t => (1 + t) * gkwOp f t) (fun t => -eigLam * ((1 + t) * f t)) (Set.Icc 0 1) := by
        intro t ht; dsimp only; rw [heig_f t ht]; ring
      have hd1w' : HasDerivWithinAt (fun t => -eigLam * ((1 + t) * f t)) (-wirsingOp h x) (Set.Icc 0 1) x :=
        hd1w.congr heq_on.symm (heq_on hx).symm
      have huniq := UniqueDiffWithinAt.eq_deriv (Set.Icc 0 1) (uniqueDiffOn_Icc zero_lt_one x hx) hd1w' hd2w
      linarith
    obtain ⟨h1, h2⟩ := collatz_wielandt_eigenvalue hφc hφpos hφ_lo hφ_hi hhc hhnn hhpos heig_h
    exact ⟨lt_of_lt_of_le hlo h1, lt_of_le_of_lt h2 hhi⟩
  · obtain ⟨cHi, hcHi⟩ := isCompact_Icc.exists_bound_of_continuousOn hφc
    have hφ_bdd : ∀ x ∈ Set.Icc (0 : ℝ) 1, 7 ≤ phiHat poles x ∧ phiHat poles x ≤ cHi := by
      intro x hx
      refine ⟨hphi_ge7 x hx, ?_⟩
      have h := hcHi x hx
      rw [Real.norm_eq_abs, abs_of_pos (hφpos x hx)] at h
      exact h
    have hwLo_pos : 0 < wirsingLo := by unfold wirsingLo; positivity
    have hw_le : wirsingLo ≤ wirsingHi := by
      have heps : 0 ≤ eps := le_trans (abs_nonneg _) (herr 0 ⟨le_rfl, zero_le_one⟩)
      linarith
    exact gaussKuzminErr_rate_sandwich hφc (by norm_num : (0 : ℝ) < 7) hwLo_pos hw_le hφ_bdd
      (fun x hx => le_trans (mul_le_mul_of_nonneg_right hlo.le (hφpos x hx).le) (hφ_lo x hx))
      (fun x hx => le_trans (hφ_hi x hx) (mul_le_mul_of_nonneg_right hhi.le (hφpos x hx).le))

end ErdosC83a
