module

public import Wirsing.Cert.Zeta0
public import Wirsing.Cert.Zeta1
public import Wirsing.Cert.Zeta2
public import Wirsing.Cert.Zeta3
public import Wirsing.Cert.Zeta4
public import Wirsing.Cert.Zeta5
public import Wirsing.Cert.Zeta6
public import Wirsing.Cert.Zeta7
public import Wirsing.Cert.Zeta8
public import Wirsing.Cert.Zeta9
public import Wirsing.Cert.Zeta10
public import Wirsing.Cert.Zeta11
public import Wirsing.Cert.Zeta12
public import Wirsing.Cert.Zeta13

@[expose] public section

namespace ErdosC83a.Cert

def z5All : List Iv :=
  (((((((((((((zetaSlice0) ++ zetaSlice1) ++ zetaSlice2) ++ zetaSlice3) ++ zetaSlice4) ++ zetaSlice5) ++ zetaSlice6) ++ zetaSlice7) ++ zetaSlice8) ++ zetaSlice9) ++ zetaSlice10) ++ zetaSlice11) ++ zetaSlice12) ++ zetaSlice13

theorem z5All_len : z5All.length = 632 := by
  simp only [z5All, List.length_append, zetaSlice0_len, zetaSlice1_len, zetaSlice2_len,
    zetaSlice3_len, zetaSlice4_len, zetaSlice5_len, zetaSlice6_len, zetaSlice7_len,
    zetaSlice8_len, zetaSlice9_len, zetaSlice10_len, zetaSlice11_len, zetaSlice12_len,
    zetaSlice13_len]

theorem z5All_mem :
    ∀ j : Nat, j < z5All.length →
      IvMem (z5All.getD j ivZero) ((5 : ℝ) ^ (2 + j) * hurwitzZeta (2 + j) (11 / 2)) := by
  have h0 := zetaSlice0_mem
  have hlen_0 : zetaSlice0.length = 15 := zetaSlice0_len
  have h1 := zetaAppend_mem (f := fun q => (5 : ℝ) ^ q * hurwitzZeta q (11 / 2)) (sLo := 2) (b := zetaSlice1)
    h0 (by rw [hlen_0]; exact zetaSlice1_mem)
  have hlen_1 : (zetaSlice0 ++ zetaSlice1).length = 30 := by
    simp only [List.length_append, hlen_0, zetaSlice1_len]
  have h2 := zetaAppend_mem (f := fun q => (5 : ℝ) ^ q * hurwitzZeta q (11 / 2)) (sLo := 2) (b := zetaSlice2)
    h1 (by rw [hlen_1]; exact zetaSlice2_mem)
  have hlen_2 : ((zetaSlice0 ++ zetaSlice1) ++ zetaSlice2).length = 45 := by
    simp only [List.length_append, hlen_1, zetaSlice2_len]
  have h3 := zetaAppend_mem (f := fun q => (5 : ℝ) ^ q * hurwitzZeta q (11 / 2)) (sLo := 2) (b := zetaSlice3)
    h2 (by rw [hlen_2]; exact zetaSlice3_mem)
  have hlen_3 : (((zetaSlice0 ++ zetaSlice1) ++ zetaSlice2) ++ zetaSlice3).length = 60 := by
    simp only [List.length_append, hlen_2, zetaSlice3_len]
  have h4 := zetaAppend_mem (f := fun q => (5 : ℝ) ^ q * hurwitzZeta q (11 / 2)) (sLo := 2) (b := zetaSlice4)
    h3 (by rw [hlen_3]; exact zetaSlice4_mem)
  have hlen_4 : ((((zetaSlice0 ++ zetaSlice1) ++ zetaSlice2) ++ zetaSlice3) ++ zetaSlice4).length = 75 := by
    simp only [List.length_append, hlen_3, zetaSlice4_len]
  have h5 := zetaAppend_mem (f := fun q => (5 : ℝ) ^ q * hurwitzZeta q (11 / 2)) (sLo := 2) (b := zetaSlice5)
    h4 (by rw [hlen_4]; exact zetaSlice5_mem)
  have hlen_5 : (((((zetaSlice0 ++ zetaSlice1) ++ zetaSlice2) ++ zetaSlice3) ++ zetaSlice4) ++ zetaSlice5).length = 90 := by
    simp only [List.length_append, hlen_4, zetaSlice5_len]
  have h6 := zetaAppend_mem (f := fun q => (5 : ℝ) ^ q * hurwitzZeta q (11 / 2)) (sLo := 2) (b := zetaSlice6)
    h5 (by rw [hlen_5]; exact zetaSlice6_mem)
  have hlen_6 : ((((((zetaSlice0 ++ zetaSlice1) ++ zetaSlice2) ++ zetaSlice3) ++ zetaSlice4) ++ zetaSlice5) ++ zetaSlice6).length = 105 := by
    simp only [List.length_append, hlen_5, zetaSlice6_len]
  have h7 := zetaAppend_mem (f := fun q => (5 : ℝ) ^ q * hurwitzZeta q (11 / 2)) (sLo := 2) (b := zetaSlice7)
    h6 (by rw [hlen_6]; exact zetaSlice7_mem)
  have hlen_7 : (((((((zetaSlice0 ++ zetaSlice1) ++ zetaSlice2) ++ zetaSlice3) ++ zetaSlice4) ++ zetaSlice5) ++ zetaSlice6) ++ zetaSlice7).length = 119 := by
    simp only [List.length_append, hlen_6, zetaSlice7_len]
  have h8 := zetaAppend_mem (f := fun q => (5 : ℝ) ^ q * hurwitzZeta q (11 / 2)) (sLo := 2) (b := zetaSlice8)
    h7 (by rw [hlen_7]; exact zetaSlice8_mem)
  have hlen_8 : ((((((((zetaSlice0 ++ zetaSlice1) ++ zetaSlice2) ++ zetaSlice3) ++ zetaSlice4) ++ zetaSlice5) ++ zetaSlice6) ++ zetaSlice7) ++ zetaSlice8).length = 154 := by
    simp only [List.length_append, hlen_7, zetaSlice8_len]
  have h9 := zetaAppend_mem (f := fun q => (5 : ℝ) ^ q * hurwitzZeta q (11 / 2)) (sLo := 2) (b := zetaSlice9)
    h8 (by rw [hlen_8]; exact zetaSlice9_mem)
  have hlen_9 : (((((((((zetaSlice0 ++ zetaSlice1) ++ zetaSlice2) ++ zetaSlice3) ++ zetaSlice4) ++ zetaSlice5) ++ zetaSlice6) ++ zetaSlice7) ++ zetaSlice8) ++ zetaSlice9).length = 189 := by
    simp only [List.length_append, hlen_8, zetaSlice9_len]
  have h10 := zetaAppend_mem (f := fun q => (5 : ℝ) ^ q * hurwitzZeta q (11 / 2)) (sLo := 2) (b := zetaSlice10)
    h9 (by rw [hlen_9]; exact zetaSlice10_mem)
  have hlen_10 : ((((((((((zetaSlice0 ++ zetaSlice1) ++ zetaSlice2) ++ zetaSlice3) ++ zetaSlice4) ++ zetaSlice5) ++ zetaSlice6) ++ zetaSlice7) ++ zetaSlice8) ++ zetaSlice9) ++ zetaSlice10).length = 224 := by
    simp only [List.length_append, hlen_9, zetaSlice10_len]
  have h11 := zetaAppend_mem (f := fun q => (5 : ℝ) ^ q * hurwitzZeta q (11 / 2)) (sLo := 2) (b := zetaSlice11)
    h10 (by rw [hlen_10]; exact zetaSlice11_mem)
  have hlen_11 : (((((((((((zetaSlice0 ++ zetaSlice1) ++ zetaSlice2) ++ zetaSlice3) ++ zetaSlice4) ++ zetaSlice5) ++ zetaSlice6) ++ zetaSlice7) ++ zetaSlice8) ++ zetaSlice9) ++ zetaSlice10) ++ zetaSlice11).length = 259 := by
    simp only [List.length_append, hlen_10, zetaSlice11_len]
  have h12 := zetaAppend_mem (f := fun q => (5 : ℝ) ^ q * hurwitzZeta q (11 / 2)) (sLo := 2) (b := zetaSlice12)
    h11 (by rw [hlen_11]; exact zetaSlice12_mem)
  have hlen_12 : ((((((((((((zetaSlice0 ++ zetaSlice1) ++ zetaSlice2) ++ zetaSlice3) ++ zetaSlice4) ++ zetaSlice5) ++ zetaSlice6) ++ zetaSlice7) ++ zetaSlice8) ++ zetaSlice9) ++ zetaSlice10) ++ zetaSlice11) ++ zetaSlice12).length = 446 := by
    simp only [List.length_append, hlen_11, zetaSlice12_len]
  have h13 := zetaAppend_mem (f := fun q => (5 : ℝ) ^ q * hurwitzZeta q (11 / 2)) (sLo := 2) (b := zetaSlice13)
    h12 (by rw [hlen_12]; exact zetaSlice13_mem)
  exact h13

end ErdosC83a.Cert
