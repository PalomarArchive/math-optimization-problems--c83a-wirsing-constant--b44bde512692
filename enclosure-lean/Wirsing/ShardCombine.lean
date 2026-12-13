module

public import Wirsing.TailAssembly

@[expose] public section

namespace ErdosC83a


def ivPP (a b : Nat) : Iv := (Int.ofNat a, Int.ofNat b)
def ivPM (a b : Nat) : Iv := (Int.ofNat a, Int.negOfNat b)
def ivMP (a b : Nat) : Iv := (Int.negOfNat a, Int.ofNat b)
def ivMM (a b : Nat) : Iv := (Int.negOfNat a, Int.negOfNat b)

def mkPoleP (a bn bd : Nat) : Int × Nat × Nat := (Int.ofNat a, bn, bd)
def mkPoleM (a bn bd : Nat) : Int × Nat × Nat := (Int.negOfNat a, bn, bd)

def mkP1P (a bn bd mc : Nat) : (Int × Nat × Nat) × Nat := ((Int.ofNat a, bn, bd), mc)
def mkP1M (a bn bd mc : Nat) : (Int × Nat × Nat) × Nat := ((Int.negOfNat a, bn, bd), mc)

def mkP2bP (k a bn bd mc : Nat) : Nat × (Int × Nat × Nat) × Nat := (k, (Int.ofNat a, bn, bd), mc)
def mkP2bM (k a bn bd mc : Nat) : Nat × (Int × Nat × Nat) × Nat := (k, (Int.negOfNat a, bn, bd), mc)


def checkPolesValid (poles : List (Int × Nat × Nat)) : Bool :=
  poles.all fun p => decide (0 < p.2.2) && decide (p.2.2 < p.2.1)

lemma checkPolesValid_sound {poles : List (Int × Nat × Nat)} (h : checkPolesValid poles = true) :
    polesValid poles := by
  intro p hp
  unfold checkPolesValid at h
  rw [List.all_eq_true] at h
  have h1 := h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1

lemma polesValid_append {a b : List (Int × Nat × Nat)} (ha : polesValid a) (hb : polesValid b) :
    polesValid (a ++ b) := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · exact ha p h
  · exact hb p h

lemma sumAlpha_eq_of_fst_sum {poles : List (Int × Nat × Nat)} {s : Int}
    (h : (poles.map Prod.fst).sum = s) :
    (poles.map poleAlpha).sum = (s : ℝ) / scaleR := by
  subst h
  induction poles with
  | nil => simp
  | cons q rest ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, poleAlpha]
      rw [ih]

lemma ivListZero_spec (n : Nat) :
    (List.replicate n ivZero).length = n ∧ IvListMem (List.replicate n ivZero) (fun _ => 0) := by
  refine ⟨List.length_replicate, fun j hj => ?_⟩
  rw [List.length_replicate] at hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  simp only [hj, ↓reduceIte]
  exact ivZero_mem


lemma zetaAppend_mem {f : Nat → ℝ} {sLo : Nat} {a b : List Iv}
    (ha : ∀ j : Nat, j < a.length → IvMem (a.getD j ivZero) (f (sLo + j)))
    (hb : ∀ j : Nat, j < b.length → IvMem (b.getD j ivZero) (f (sLo + a.length + j))) :
    ∀ j : Nat, j < (a ++ b).length → IvMem ((a ++ b).getD j ivZero) (f (sLo + j)) := by
  intro j hj
  rw [List.length_append] at hj
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : j < a.length
  · rw [List.getElem?_append_left hlt]
    simpa [List.getD_eq_getElem?_getD] using ha j hlt
  · rw [List.getElem?_append_right (by omega)]
    have h1 := hb (j - a.length) (by omega)
    have hidx : sLo + a.length + (j - a.length) = sLo + j := by omega
    rw [hidx] at h1
    simpa [List.getD_eq_getElem?_getD] using h1


lemma macCombine_step {P : Nat} {p1 p2 : List (Int × Nat × Nat)}
    {acc1 acc2 : List Iv} {tail1 tail2 : Int}
    (hl1 : acc1.length = P) (hl2 : acc2.length = P)
    (hm1 : IvListMem acc1 (fun p => (p1.map fun q => poleAlpha q * ((-1 : ℝ) ^ p / poleBeta q ^ (p + 1))).sum))
    (hm2 : IvListMem acc2 (fun p => (p2.map fun q => poleAlpha q * ((-1 : ℝ) ^ p / poleBeta q ^ (p + 1))).sum))
    (ht1 : (p1.map fun q => |poleAlpha q| / poleBeta q ^ (P + 1)).sum * scaleR ≤ (tail1 : ℝ))
    (ht2 : (p2.map fun q => |poleAlpha q| / poleBeta q ^ (P + 1)).sum * scaleR ≤ (tail2 : ℝ)) :
    (ivListAdd acc1 acc2).length = P ∧
    IvListMem (ivListAdd acc1 acc2)
      (fun p => ((p1 ++ p2).map fun q => poleAlpha q * ((-1 : ℝ) ^ p / poleBeta q ^ (p + 1))).sum) ∧
    ((p1 ++ p2).map fun q => |poleAlpha q| / poleBeta q ^ (P + 1)).sum * scaleR ≤ ((tail1 + tail2 : Int) : ℝ) := by
  have hlen := ivListAdd_length acc1 acc2 (by omega)
  have hadd := ivListAdd_mem (by omega : acc1.length = acc2.length) hm1 hm2
  refine ⟨by rw [hlen, hl1], fun p hp => ?_, ?_⟩
  · have h := hadd p hp
    convert h using 1
    simp only [List.map_append, List.sum_append]
  · simp only [List.map_append, List.sum_append, add_mul, Int.cast_add]
    linarith


def checkPiece1Valid (M : Nat) (sl : List ((Int × Nat × Nat) × Nat)) : Bool :=
  sl.all fun e =>
    decide (0 < e.1.2.2) && decide (e.1.2.2 < e.1.2.1) && decide (2 ≤ e.2) && decide (e.2 - 1 ≤ M - 1)

lemma checkPiece1Valid_sound {M : Nat} {sl : List ((Int × Nat × Nat) × Nat)}
    (h : checkPiece1Valid M sl = true) :
    ∀ e ∈ sl, 0 < e.1.2.2 ∧ e.1.2.2 < e.1.2.1 ∧ 2 ≤ e.2 ∧ e.2 - 1 ≤ M - 1 := by
  intro e he
  unfold checkPiece1Valid at h
  rw [List.all_eq_true] at h
  have h1 := h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

lemma piece1Combine_step {lam : ℝ} {M : Nat} {p1 p2 : List (Int × Nat × Nat)}
    {acc1 acc2 : List Iv} {remHi1 remHi2 : Int} {G1 G2 : Nat → ℝ} {rem1 rem2 : ℝ}
    (hl1 : acc1.length = M - 1) (hl2 : acc2.length = M - 1)
    (hm1 : IvListMem acc1 G1) (hm2 : IvListMem acc2 G2)
    (hr1 : rem1 * scaleR ≤ (remHi1 : ℝ)) (hr2 : rem2 * scaleR ≤ (remHi2 : ℝ))
    (he1 : ∀ u : ℝ, |u| ≤ 1 / 2 → |lam * phiHat p1 (1 / 2 + u) - ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)| ≤ rem1)
    (he2 : ∀ u : ℝ, |u| ≤ 1 / 2 → |lam * phiHat p2 (1 / 2 + u) - ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2 (m - 1) * u ^ (m - 1)| ≤ rem2) :
    (ivListAdd acc1 acc2).length = M - 1 ∧
    IvListMem (ivListAdd acc1 acc2) (fun i => G1 i + G2 i) ∧
    (rem1 + rem2) * scaleR ≤ ((remHi1 + remHi2 : Int) : ℝ) ∧
    ∀ u : ℝ, |u| ≤ 1 / 2 →
      |lam * phiHat (p1 ++ p2) (1 / 2 + u) -
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * (G1 (m - 1) + G2 (m - 1)) * u ^ (m - 1)| ≤ rem1 + rem2 := by
  have hlen := ivListAdd_length acc1 acc2 (by omega)
  have hadd := ivListAdd_mem (by omega : acc1.length = acc2.length) hm1 hm2
  refine ⟨by rw [hlen, hl1], hadd, by simp only [add_mul, Int.cast_add]; linarith, fun u hu => ?_⟩
  have hphi : lam * phiHat (p1 ++ p2) (1 / 2 + u) = lam * phiHat p1 (1 / 2 + u) + lam * phiHat p2 (1 / 2 + u) := by
    unfold phiHat; simp only [List.map_append, List.sum_append, mul_add]
  have hsum : ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * (G1 (m - 1) + G2 (m - 1)) * u ^ (m - 1) =
      (∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)) +
      (∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2 (m - 1) * u ^ (m - 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _; ring
  rw [hphi, hsum]
  have htri := abs_add_le
    (lam * phiHat p1 (1 / 2 + u) - ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1))
    (lam * phiHat p2 (1 / 2 + u) - ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2 (m - 1) * u ^ (m - 1))
  have hrew : lam * phiHat p1 (1 / 2 + u) + lam * phiHat p2 (1 / 2 + u) -
      ((∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)) +
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2 (m - 1) * u ^ (m - 1)) =
      (lam * phiHat p1 (1 / 2 + u) - ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)) +
      (lam * phiHat p2 (1 / 2 + u) - ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2 (m - 1) * u ^ (m - 1)) := by ring
  rw [hrew]
  linarith [he1 u hu, he2 u hu]


def checkPiece2AValid (M : Nat) (sl : List (Nat × Nat)) : Bool :=
  sl.all fun e => decide (1 ≤ e.1) && decide (2 ≤ e.2) && decide (e.2 - 1 ≤ M - 1)

lemma checkPiece2AValid_sound {M : Nat} {sl : List (Nat × Nat)} (h : checkPiece2AValid M sl = true) :
    ∀ e ∈ sl, 1 ≤ e.1 ∧ 2 ≤ e.2 ∧ e.2 - 1 ≤ M - 1 := by
  intro e he
  unfold checkPiece2AValid at h
  rw [List.all_eq_true] at h
  have h1 := h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

lemma piece2A_sum_eq (sAlpha u : ℝ) (mc2 mc3 mc4 : Nat) :
    (([(2, mc2), (3, mc3), (4, mc4)] : List (Nat × Nat)).map fun e =>
      (((e.1 - 1 : Nat) : ℝ) * sAlpha) / ((1 / 2 + u) + (e.1 : ℝ)) ^ 2).sum =
    ∑ k ∈ Finset.Icc 1 4, (((k - 1 : Nat) : ℝ) * sAlpha) / ((1 / 2 + u) + (k : ℝ)) ^ 2 := by
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.sub_self, Nat.cast_zero,
    zero_mul, zero_div, zero_add, add_zero]

def checkPiece2BValid (M : Nat) (sl : List (Nat × (Int × Nat × Nat) × Nat)) : Bool :=
  sl.all fun e =>
    decide (1 ≤ e.1) && decide (0 < e.2.1.2.2) && decide (e.2.1.2.2 < e.2.1.2.1) &&
      decide (2 ≤ e.2.2) && decide (e.2.2 - 1 ≤ M - 1)

lemma checkPiece2BValid_sound {M : Nat} {sl : List (Nat × (Int × Nat × Nat) × Nat)}
    (h : checkPiece2BValid M sl = true) :
    ∀ e ∈ sl, 1 ≤ e.1 ∧ 0 < e.2.1.2.2 ∧ e.2.1.2.2 < e.2.1.2.1 ∧ 2 ≤ e.2.2 ∧ e.2.2 - 1 ≤ M - 1 := by
  intro e he
  unfold checkPiece2BValid at h
  rw [List.all_eq_true] at h
  have h1 := h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩

lemma piece2BCombine_step {M : Nat} {sl1 sl2 : List (Nat × (Int × Nat × Nat) × Nat)}
    {acc1 acc2 : List Iv} {remHi1 remHi2 : Int} {G1 G2 : Nat → ℝ} {rem1 rem2 : ℝ}
    (hl1 : acc1.length = M - 1) (hl2 : acc2.length = M - 1)
    (hm1 : IvListMem acc1 G1) (hm2 : IvListMem acc2 G2)
    (hr1 : rem1 * scaleR ≤ (remHi1 : ℝ)) (hr2 : rem2 * scaleR ≤ (remHi2 : ℝ))
    (he1 : ∀ u : ℝ, |u| ≤ 1 / 2 →
      |(sl1.map fun e => -(poleAlpha e.2.1 * (((e.1 - 1 : Nat) : ℝ) + 1 / poleBeta e.2.1)) /
          ((1 / 2 + u) + (e.1 : ℝ) + 1 / poleBeta e.2.1) ^ 2).sum -
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)| ≤ rem1)
    (he2 : ∀ u : ℝ, |u| ≤ 1 / 2 →
      |(sl2.map fun e => -(poleAlpha e.2.1 * (((e.1 - 1 : Nat) : ℝ) + 1 / poleBeta e.2.1)) /
          ((1 / 2 + u) + (e.1 : ℝ) + 1 / poleBeta e.2.1) ^ 2).sum -
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2 (m - 1) * u ^ (m - 1)| ≤ rem2) :
    (ivListAdd acc1 acc2).length = M - 1 ∧
    IvListMem (ivListAdd acc1 acc2) (fun i => G1 i + G2 i) ∧
    (rem1 + rem2) * scaleR ≤ ((remHi1 + remHi2 : Int) : ℝ) ∧
    ∀ u : ℝ, |u| ≤ 1 / 2 →
      |((sl1 ++ sl2).map fun e => -(poleAlpha e.2.1 * (((e.1 - 1 : Nat) : ℝ) + 1 / poleBeta e.2.1)) /
          ((1 / 2 + u) + (e.1 : ℝ) + 1 / poleBeta e.2.1) ^ 2).sum -
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * (G1 (m - 1) + G2 (m - 1)) * u ^ (m - 1)| ≤ rem1 + rem2 := by
  have hlen := ivListAdd_length acc1 acc2 (by omega)
  have hadd := ivListAdd_mem (by omega : acc1.length = acc2.length) hm1 hm2
  refine ⟨by rw [hlen, hl1], hadd, by simp only [add_mul, Int.cast_add]; linarith, fun u hu => ?_⟩
  have hsum : ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * (G1 (m - 1) + G2 (m - 1)) * u ^ (m - 1) =
      (∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)) +
      (∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2 (m - 1) * u ^ (m - 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _; ring
  rw [List.map_append, List.sum_append, hsum]
  have htri := abs_add_le
    ((sl1.map fun e => -(poleAlpha e.2.1 * (((e.1 - 1 : Nat) : ℝ) + 1 / poleBeta e.2.1)) /
        ((1 / 2 + u) + (e.1 : ℝ) + 1 / poleBeta e.2.1) ^ 2).sum -
      ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1))
    ((sl2.map fun e => -(poleAlpha e.2.1 * (((e.1 - 1 : Nat) : ℝ) + 1 / poleBeta e.2.1)) /
        ((1 / 2 + u) + (e.1 : ℝ) + 1 / poleBeta e.2.1) ^ 2).sum -
      ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2 (m - 1) * u ^ (m - 1))
  have hrew :
      (List.map (fun e => -(poleAlpha e.2.1 * (((e.1 - 1 : Nat) : ℝ) + 1 / poleBeta e.2.1)) /
          (1 / 2 + u + (e.1 : ℝ) + 1 / poleBeta e.2.1) ^ 2) sl1).sum +
        (List.map (fun e => -(poleAlpha e.2.1 * (((e.1 - 1 : Nat) : ℝ) + 1 / poleBeta e.2.1)) /
          (1 / 2 + u + (e.1 : ℝ) + 1 / poleBeta e.2.1) ^ 2) sl2).sum -
        ((∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)) +
          ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2 (m - 1) * u ^ (m - 1)) =
      ((List.map (fun e => -(poleAlpha e.2.1 * (((e.1 - 1 : Nat) : ℝ) + 1 / poleBeta e.2.1)) /
          (1 / 2 + u + (e.1 : ℝ) + 1 / poleBeta e.2.1) ^ 2) sl1).sum -
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G1 (m - 1) * u ^ (m - 1)) +
      ((List.map (fun e => -(poleAlpha e.2.1 * (((e.1 - 1 : Nat) : ℝ) + 1 / poleBeta e.2.1)) /
          (1 / 2 + u + (e.1 : ℝ) + 1 / poleBeta e.2.1) ^ 2) sl2).sum -
        ∑ m ∈ Finset.Ico 1 M, (m : ℝ) * G2 (m - 1) * u ^ (m - 1)) := by ring
  rw [hrew]
  linarith [he1 u hu, he2 u hu]

lemma piece2B_flatMap_eq {sl : List (Nat × (Int × Nat × Nat) × Nat)} {poles : List (Int × Nat × Nat)}
    (heq : sl.map (fun e => (e.1, e.2.1)) = [1, 2, 3, 4].flatMap (fun k => poles.map (fun q => (k, q))))
    (u : ℝ) :
    (sl.map fun e => -(poleAlpha e.2.1 * (((e.1 - 1 : Nat) : ℝ) + 1 / poleBeta e.2.1)) /
        ((1 / 2 + u) + (e.1 : ℝ) + 1 / poleBeta e.2.1) ^ 2).sum =
    ∑ k ∈ Finset.Icc 1 4,
      (poles.map fun q => -(poleAlpha q * (((k - 1 : Nat) : ℝ) + 1 / poleBeta q)) /
        ((1 / 2 + u) + (k : ℝ) + 1 / poleBeta q) ^ 2).sum := by
  let g : Nat × (Int × Nat × Nat) → ℝ := fun p =>
    -(poleAlpha p.2 * (((p.1 - 1 : Nat) : ℝ) + 1 / poleBeta p.2)) /
      ((1 / 2 + u) + (p.1 : ℝ) + 1 / poleBeta p.2) ^ 2
  have h1 : (sl.map fun e => g (e.1, e.2.1)) = (sl.map fun e => (e.1, e.2.1)).map g := by
    rw [List.map_map]; rfl
  change (sl.map fun e => g (e.1, e.2.1)).sum = _
  rw [h1, heq, List.map_flatMap]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.sum_append, List.map_map,
    Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  rfl


lemma tailCombine_step {mTail pLo n1 n2 : Nat} {dCoeff : Nat → ℝ}
    {acc1 acc2 : List Iv} {rem1 rem2 : Int}
    (hl1 : acc1.length = mTail) (hl2 : acc2.length = mTail)
    (hm1 : IvListMem acc1 (fun m => ∑ i ∈ Finset.range n1, dCoeff (pLo + i) *
      ((-1 : ℝ) ^ m * ((Nat.choose (pLo + i + 2 + m - 1) m : Nat) : ℝ) * hurwitzZeta (pLo + i + 2 + m) (11 / 2))))
    (hm2 : IvListMem acc2 (fun m => ∑ i ∈ Finset.range n2, dCoeff (pLo + n1 + i) *
      ((-1 : ℝ) ^ m * ((Nat.choose (pLo + n1 + i + 2 + m - 1) m : Nat) : ℝ) * hurwitzZeta (pLo + n1 + i + 2 + m) (11 / 2))))
    (hr1 : (∑ i ∈ Finset.range n1, |dCoeff (pLo + i)| *
      (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (pLo + i + 2 + mTail - 1) mTail : Nat) : ℝ) /
        ((5 : ℝ) ^ (pLo + i + 2 + mTail) * (2 : ℝ) ^ (mTail - 1)))) * scaleR ≤ (rem1 : ℝ))
    (hr2 : (∑ i ∈ Finset.range n2, |dCoeff (pLo + n1 + i)| *
      (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (pLo + n1 + i + 2 + mTail - 1) mTail : Nat) : ℝ) /
        ((5 : ℝ) ^ (pLo + n1 + i + 2 + mTail) * (2 : ℝ) ^ (mTail - 1)))) * scaleR ≤ (rem2 : ℝ)) :
    (ivListAdd acc1 acc2).length = mTail ∧
    IvListMem (ivListAdd acc1 acc2) (fun m => ∑ i ∈ Finset.range (n1 + n2), dCoeff (pLo + i) *
      ((-1 : ℝ) ^ m * ((Nat.choose (pLo + i + 2 + m - 1) m : Nat) : ℝ) * hurwitzZeta (pLo + i + 2 + m) (11 / 2))) ∧
    (∑ i ∈ Finset.range (n1 + n2), |dCoeff (pLo + i)| *
      (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (pLo + i + 2 + mTail - 1) mTail : Nat) : ℝ) /
        ((5 : ℝ) ^ (pLo + i + 2 + mTail) * (2 : ℝ) ^ (mTail - 1)))) * scaleR ≤ ((rem1 + rem2 : Int) : ℝ) := by
  have hlen := ivListAdd_length acc1 acc2 (by omega)
  have hadd := ivListAdd_mem (by omega : acc1.length = acc2.length) hm1 hm2
  refine ⟨by rw [hlen, hl1], fun m hm => ?_, ?_⟩
  · have h := hadd m hm
    convert h using 1
    dsimp only
    rw [Finset.sum_range_add]
    congr 1; apply Finset.sum_congr rfl; intro i _
    have hidx : pLo + (n1 + i) = pLo + n1 + i := by omega
    rw [hidx]
  · rw [Finset.sum_range_add, add_mul, Int.cast_add]
    have hcongr :
        ∑ i ∈ Finset.range n2, |dCoeff (pLo + (n1 + i))| *
          (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (pLo + (n1 + i) + 2 + mTail - 1) mTail : Nat) : ℝ) /
            ((5 : ℝ) ^ (pLo + (n1 + i) + 2 + mTail) * (2 : ℝ) ^ (mTail - 1))) =
        ∑ i ∈ Finset.range n2, |dCoeff (pLo + n1 + i)| *
          (((4 * mTail + 1 : Nat) : ℝ) * ((Nat.choose (pLo + n1 + i + 2 + mTail - 1) mTail : Nat) : ℝ) /
            ((5 : ℝ) ^ (pLo + n1 + i + 2 + mTail) * (2 : ℝ) ^ (mTail - 1))) := by
      apply Finset.sum_congr rfl; intro i _
      have hidx : pLo + (n1 + i) = pLo + n1 + i := by omega
      rw [hidx]
    rw [hcongr]; linarith

lemma tailToG3_spec {mTail M : Nat} (hmM : mTail < M) {tailAll : List Iv} {tailA : Nat → ℝ}
    (hlen : tailAll.length = mTail) (htail : IvListMem tailAll tailA) :
    let g3 := mulThreeHalvesPlusU tailAll ++ List.replicate (M - 1 - mTail) ivZero
    g3.length = M - 1 ∧
    IvListMem g3 (fun j => if j < mTail then (if j + 1 < mTail then (3 / 2 : ℝ) * tailA (j + 1) else 0) + tailA j else 0) := by
  have hmul := mulThreeHalvesPlusU_spec tailAll tailA htail
  have hmlen : (mulThreeHalvesPlusU tailAll).length = mTail := by rw [hmul.1, hlen]
  refine ⟨by rw [List.length_append, hmlen, List.length_replicate]; omega, fun j hj => ?_⟩
  rw [List.length_append, hmlen, List.length_replicate] at hj
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : j < mTail
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem?_append_left (by omega)]
    have h1 := hmul.2 j (by omega)
    rw [hlen] at h1
    simpa [List.getD_eq_getElem?_getD] using h1
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem?_append_right (by omega), hmlen, List.getElem?_replicate]
    have hlt2 : j - mTail < M - 1 - mTail := by omega
    simp only [hlt2, ↓reduceIte]
    exact ivZero_mem

end ErdosC83a
