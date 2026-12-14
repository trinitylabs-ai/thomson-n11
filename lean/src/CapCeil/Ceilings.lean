import RadiusCover
import CapCeil.CapHigh
import CapCeil.CapW0Win
import CapCeil.CapW1Win
import CapCeil.CapW2Win
import CapCeil.CapW3Win
import CapCeil.CapW4Win
import CapCeil.CapW5Win
import CapCeil.CapW6Win
import CapCeil.Cap7Win
import CapCeil.Cap55Win

/-!
# Covering-Radius Ceiling Closure (`[51.50°, 180°]`)

Discharges `CoveringRadius.PhysicalRows comparisonU` across all nine covering-radius
windows `w0 .. w8` covering `r ∈ [103/2, 180]` under pair cap `283449 / 500000`:
* `w8` (`[55°, 180°]`): `Thomson.Cap55.w8_row` (`pure_kernel`, empty `55°` cap);
* `w7` (`[53.25°, 55°]`): `Thomson.Cap7.w7_row` (`stage1_native_decide`, `(1, 10)` marked cap);
* `w6 .. w3` (`[52.25°, 53.25°]`): `Thomson.CapW{6..3}.w{6..3}_row` (`stage1_native_decide`, universal `(3, 8)` circumcircle cap);
* `w2 .. w0` (`[51.50°, 52.25°]`): `Thomson.CapW{2..0}.w{2..0}_row` (`stage1_native_decide`, stationary `(3, 8)` circumcircle cap).

Also imports `CapCeil.CapHigh` (`Thomson.CapHigh.high_dot`, `pure_kernel` closure of `caps` window `w13`).
-/

namespace Thomson.CapCeil

theorem physical_rows : Thomson.CoveringRadius.PhysicalRows Thomson.DelaunayHandoff.comparisonU := by
  intro p r hs _hc hr hM
  exact
    { w0 := Thomson.CapW0.w0_row p r hs hr hM
      w1 := Thomson.CapW1.w1_row p r hs hr hM
      w2 := Thomson.CapW2.w2_row p r hs hr hM
      w3 := Thomson.CapW3.w3_row p r hs hr hM
      w4 := Thomson.CapW4.w4_row p r hs hr hM
      w5 := Thomson.CapW5.w5_row p r hs hr hM
      w6 := Thomson.CapW6.w6_row p r hs hr hM
      w7 := Thomson.Cap7.w7_row p r hs hr hM
      w8 := Thomson.Cap55.w8_row p r hs hr hM }

end Thomson.CapCeil
