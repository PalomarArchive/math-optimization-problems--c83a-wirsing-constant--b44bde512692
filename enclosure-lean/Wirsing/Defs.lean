module

public import Mathlib
import Wirsing.FixedPointIv

@[expose] public section

namespace ErdosC83a

noncomputable def wirsingLo : ℝ :=
  (30366300289873265859744812190155623311087735225365789518824548146722699529424691098434081193436363681109827226371061693847461485974580131606526538181823787913244613989647642974095044629375949048702977287725110583351759220 : ℝ) /
    (10 : ℝ) ^ 221

noncomputable def wirsingHi : ℝ :=
  (30366300289873265859744812190155623311087735225365789518824548146722699529424691098434081193436363681109827226371061693847461485974580131606526538181823787913244613989647642974095044629375949048702977287725110583351759221 : ℝ) /
    (10 : ℝ) ^ 221

noncomputable def gkwOp (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (1 / (x + (k : ℝ) + 1) ^ 2) * f (1 / (x + (k : ℝ) + 1))

noncomputable def gaussKuzminDist : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x =>
      ∑' k : ℕ, (gaussKuzminDist n (1 / ((k : ℝ) + 1)) - gaussKuzminDist n (1 / ((k : ℝ) + 1 + x)))

noncomputable def gaussKuzminErr (n : ℕ) (x : ℝ) : ℝ :=
  gaussKuzminDist n x - Real.log (1 + x) / Real.log 2

noncomputable def wirsingOp (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ,
    ((x + 1) / ((x + (k : ℝ) + 1) ^ 3 * (x + (k : ℝ) + 2)) * h (1 / (x + (k : ℝ) + 1)) +
      ((k : ℝ) + 1) / (x + (k : ℝ) + 2) ^ 2 *
        ∫ t in (1 / (x + (k : ℝ) + 2))..(1 / (x + (k : ℝ) + 1)), h t)

end ErdosC83a
