module

public import Wirsing.Cert.Data
import Wirsing.Cert.PhiPoles3

@[expose] public section

namespace ErdosC83a.Cert

theorem bern_table_ok : checkBernTable bernDen 90 bernEven = true := by decide +kernel

theorem bernEven_len : bernEven.length = 91 := by decide +kernel

theorem em_coeffs_ok : checkEmCoeffs bernDen bernEven emCoeffs90 = true := by decide +kernel

theorem c110_num_ok : bernTriangleNum bernDen 55 bernEven = cNum110 := by decide +kernel

theorem c110_den_ok : bernDen * Nat.factorial 110 = cDen110 := by decide +kernel

theorem c180_num_ok : bernTriangleNum bernDen 90 bernEven = cNum180 := by decide +kernel

theorem c180_den_ok : bernDen * Nat.factorial 180 = cDen180 := by decide +kernel

theorem c110_den_pos : 0 < cDen110 := by decide +kernel

theorem c180_den_pos : 0 < cDen180 := by decide +kernel

theorem em_coeffs_sound :
    emCoeffs90.length = 90 ∧
    ∀ r : Nat, 1 ≤ r → r ≤ emCoeffs90.length →
      IvMem (emCoeffs90.getD (r - 1) ivZero) (bernNumR (2 * r) / (Nat.factorial (2 * r) : ℝ)) :=
  checkEmCoeffs_sound bern_table_ok bernEven_len em_coeffs_ok

theorem c110_eq :
    bernTriangleBound 110 / (Nat.factorial 110 : ℝ) = (cNum110 : ℝ) / (cDen110 : ℝ) := by
  have hb := bernTriangleBound_eq_div bern_table_ok (R := 55) (by decide) (by decide)
  rw [show 2 * 55 = 110 by rfl] at hb
  rw [hb, c110_num_ok, div_div, ← Nat.cast_mul, c110_den_ok]

theorem c180_eq :
    bernTriangleBound 180 / (Nat.factorial 180 : ℝ) = (cNum180 : ℝ) / (cDen180 : ℝ) := by
  have hb := bernTriangleBound_eq_div bern_table_ok (R := 90) (by decide) (by decide)
  rw [show 2 * 90 = 180 by rfl] at hb
  rw [hb, c180_num_ok, div_div, ← Nat.cast_mul, c180_den_ok]

end ErdosC83a.Cert
