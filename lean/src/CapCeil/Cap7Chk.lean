import CapCeil.Cap7Data
import CapCeil.Cap7Box
import CapCeil.Cap55Core

/-! # Covering radius 53.25°–55° (w7): computational checks (native_decide; emit7.py) -/

namespace Thomson.Cap7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Thomson.Cap55 (legS)

theorem sc7 : SC7 sc where
  ng := rfl
  isG := rfl
  pa := rfl
  pb := rfl
  sy := rfl
  D := by native_decide
  mA := by native_decide
  pos := by native_decide
  keys := by native_decide

theorem cst0 : cstOK2 sc 0 (22943 / 40000 : ℚ) (299163 / 500000 : ℚ) := by native_decide
theorem cst1 : cstOK2 sc 1 (-1) (299163 / 500000 : ℚ) := by native_decide
theorem cst2 : cstOK2 sc 2 (-1) (283449 / 500000 : ℚ) := by native_decide
theorem cst3 : cstOK2 sc 3 (-1) (283449 / 500000 : ℚ) := by native_decide
theorem lim1 : (1 : ℚ) ≤ limT := by native_decide
theorem hw_box : ∀ g < 4, 0 < (sc.cst g).2.2.2 ∧ 0 < (sc.cst g).2.2.1 - (sc.cst g).2.2.2 ∧
    1 / ((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ≤ limT := by native_decide
theorem lim_eq : lim = (List.range (4 * sc.BLK)).map (fun j => if j % sc.BLK ≤ sc.A then limT else 1) := rfl
theorem obj_eq : obj = (List.range (4 * sc.BLK)).map
    (fun j => if j = 2 * sc.BLK then (10 : ℚ) else if j = 3 * sc.BLK then 45 else 0) := rfl
theorem claim_eq : cert.claim = 8119562640943 / 200000000000 := by native_decide
theorem wone : W.getD 0 [] = one3 := by native_decide
theorem wch_p : W.getD 1 [] = [((0, 0, 0), 1), ((1, 0, 0), 1)] := by native_decide
theorem wch_m : W.getD 2 [] = [((0, 0, 0), 1), ((1, 0, 0), -1)] := by native_decide
theorem wdB_0 : W.getD 0 [] = powN (uvt sc 0 1 2).su 0 := by native_decide
theorem wqB_0 : W.getD 0 [] = (uvt sc 0 1 2).q 0 := by native_decide
theorem wqO_0 : W.getD 0 [] = (uvt sc 1 1 3).q 0 := by native_decide
theorem wdO_0 : W.getD 0 [] = powN (uvt sc 1 1 3).su 0 := by native_decide
theorem wdB_1 : W.getD 15 [] = powN (uvt sc 0 1 2).su 1 := by native_decide
theorem wqB_1 : W.getD 3 [] = (uvt sc 0 1 2).q 1 := by native_decide
theorem wqO_1 : W.getD 9 [] = (uvt sc 1 1 3).q 1 := by native_decide
theorem wdO_1 : W.getD 21 [] = powN (uvt sc 1 1 3).su 1 := by native_decide
theorem wdB_2 : W.getD 16 [] = powN (uvt sc 0 1 2).su 2 := by native_decide
theorem wqB_2 : W.getD 4 [] = (uvt sc 0 1 2).q 2 := by native_decide
theorem wqO_2 : W.getD 10 [] = (uvt sc 1 1 3).q 2 := by native_decide
theorem wdO_2 : W.getD 22 [] = powN (uvt sc 1 1 3).su 2 := by native_decide
theorem wdB_3 : W.getD 17 [] = powN (uvt sc 0 1 2).su 3 := by native_decide
theorem wqB_3 : W.getD 5 [] = (uvt sc 0 1 2).q 3 := by native_decide
theorem wqO_3 : W.getD 11 [] = (uvt sc 1 1 3).q 3 := by native_decide
theorem wdO_3 : W.getD 23 [] = powN (uvt sc 1 1 3).su 3 := by native_decide
theorem wdB_4 : W.getD 18 [] = powN (uvt sc 0 1 2).su 4 := by native_decide
theorem wqB_4 : W.getD 6 [] = (uvt sc 0 1 2).q 4 := by native_decide
theorem wqO_4 : W.getD 12 [] = (uvt sc 1 1 3).q 4 := by native_decide
theorem wdO_4 : W.getD 24 [] = powN (uvt sc 1 1 3).su 4 := by native_decide
theorem wdB_5 : W.getD 19 [] = powN (uvt sc 0 1 2).su 5 := by native_decide
theorem wqB_5 : W.getD 7 [] = (uvt sc 0 1 2).q 5 := by native_decide
theorem wqO_5 : W.getD 13 [] = (uvt sc 1 1 3).q 5 := by native_decide
theorem wdO_5 : W.getD 25 [] = powN (uvt sc 1 1 3).su 5 := by native_decide
theorem wdB_6 : W.getD 20 [] = powN (uvt sc 0 1 2).su 6 := by native_decide
theorem wqB_6 : W.getD 8 [] = (uvt sc 0 1 2).q 6 := by native_decide
theorem wqO_6 : W.getD 14 [] = (uvt sc 1 1 3).q 6 := by native_decide
theorem wdO_6 : W.getD 26 [] = powN (uvt sc 1 1 3).su 6 := by native_decide
theorem wdetB : W.getD 27 [] = (uvt sc 0 1 2).det := by native_decide
theorem wdetO : W.getD 28 [] = (uvt sc 1 1 3).det := by native_decide
theorem wint0 : W.getD 29 [] = [((0, 0, 0), 1 / 2), ((2, 0, 0), -1 / 2)] := by native_decide
theorem wint1 : W.getD 30 [] = [((0, 0, 0), 1 / 2), ((0, 2, 0), -1 / 2)] := by native_decide
theorem wint2 : W.getD 31 [] = [((0, 0, 0), 1 / 2), ((0, 0, 2), -1 / 2)] := by native_decide
theorem wout : ∀ x y z : ℝ, ev3 (W.getD 32 []) x y z = ev3 (uvt sc 0 1 2).u x y z - ev3 (uvt sc 0 1 2).v x y z := by
  intro x y z
  rw [show W.getD 32 [] = linN [(1, (uvt sc 0 1 2).u), (-1, (uvt sc 0 1 2).v)] from by native_decide]
  rw [ev3_linN]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
theorem wlat_mm : ∀ x y z : ℝ, ev3 (W.getD 33 []) x y z = (1 + ((-1 : ℚ) : ℝ) * x) * (1 + ((-1 : ℚ) : ℝ) * y) := by
  intro x y z
  rw [show W.getD 33 [] = [((0, 0, 0), (1 : ℚ)), ((0, 1, 0), ((-1) : ℚ)), ((1, 0, 0), ((-1) : ℚ)), ((1, 1, 0), (1 : ℚ))] from by native_decide]
  simp only [ev3, m3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cheb_zero, cheb_one]
  push_cast; ring
theorem wlat_mp : ∀ x y z : ℝ, ev3 (W.getD 34 []) x y z = (1 + ((-1 : ℚ) : ℝ) * x) * (1 + ((1 : ℚ) : ℝ) * y) := by
  intro x y z
  rw [show W.getD 34 [] = [((0, 0, 0), (1 : ℚ)), ((0, 1, 0), (1 : ℚ)), ((1, 0, 0), ((-1) : ℚ)), ((1, 1, 0), ((-1) : ℚ))] from by native_decide]
  simp only [ev3, m3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cheb_zero, cheb_one]
  push_cast; ring
theorem wlat_pm : ∀ x y z : ℝ, ev3 (W.getD 35 []) x y z = (1 + ((1 : ℚ) : ℝ) * x) * (1 + ((-1 : ℚ) : ℝ) * y) := by
  intro x y z
  rw [show W.getD 35 [] = [((0, 0, 0), (1 : ℚ)), ((0, 1, 0), ((-1) : ℚ)), ((1, 0, 0), (1 : ℚ)), ((1, 1, 0), ((-1) : ℚ))] from by native_decide]
  simp only [ev3, m3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cheb_zero, cheb_one]
  push_cast; ring
theorem wlat_pp : ∀ x y z : ℝ, ev3 (W.getD 36 []) x y z = (1 + ((1 : ℚ) : ℝ) * x) * (1 + ((1 : ℚ) : ℝ) * y) := by
  intro x y z
  rw [show W.getD 36 [] = [((0, 0, 0), (1 : ℚ)), ((0, 1, 0), (1 : ℚ)), ((1, 0, 0), (1 : ℚ)), ((1, 1, 0), (1 : ℚ))] from by native_decide]
  simp only [ev3, m3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cheb_zero, cheb_one]
  push_cast; ring

end Thomson.Cap7
