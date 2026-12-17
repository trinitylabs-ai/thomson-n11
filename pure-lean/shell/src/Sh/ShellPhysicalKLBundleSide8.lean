import ShellPhysicalKLBundleSide7
import ShellPhysicalKLReserve
import ShellPhysicalKLMenuInterval
import ShellPhysicalKLI00Rows
import ShellPhysicalKLI00Checks
import ShellPhysicalKLI19Rows
import ShellPhysicalKLI19Checks

-- Begin ShellPhysicalKLI00Seal
namespace Thomson.PackedShell.I00
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Sparse Convolution
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
theorem fitP : FitsBank P := foldAnd_ok boundedP
theorem fitM : FitsBank M := foldAnd_ok boundedM
theorem fitP0 : FitsBank R0.P := foldAnd_ok boundedP0
theorem fitM0 : FitsBank R0.M := foldAnd_ok boundedM0
theorem step0 : Reserve.Shift P M R0.P R0.M :=
  Reserve.from_stencil (valid_pick 0) exact_angles reg0 fitP fitM fitP0 fitM0 lo0 hi0 rows0
theorem fitP1 : FitsBank R1.P := foldAnd_ok boundedP1
theorem fitM1 : FitsBank R1.M := foldAnd_ok boundedM1
theorem step1 : Reserve.Shift P M R1.P R1.M :=
  Reserve.from_stencil (valid_pick 0) exact_angles reg1 fitP fitM fitP1 fitM1 lo1 hi1 rows1
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Reserve.Shift P M R2.P R2.M :=
  Reserve.from_stencil (valid_pick 0) exact_angles reg2 fitP fitM fitP2 fitM2 lo2 hi2 rows2
theorem fitP3 : FitsBank R3.P := foldAnd_ok boundedP3
theorem fitM3 : FitsBank R3.M := foldAnd_ok boundedM3
theorem step3 : Reserve.Shift P M R3.P R3.M :=
  Reserve.from_stencil (valid_pick 0) exact_angles reg3 fitP fitM fitP3 fitM3 lo3 hi3 rows3
theorem fitP4 : FitsBank R4.P := foldAnd_ok boundedP4
theorem fitM4 : FitsBank R4.M := foldAnd_ok boundedM4
theorem step4 : Reserve.Shift P M R4.P R4.M :=
  Reserve.from_stencil (valid_pick 0) exact_angles reg4 fitP fitM fitP4 fitM4 lo4 hi4 rows4
theorem fitP5 : FitsBank R5.P := foldAnd_ok boundedP5
theorem fitM5 : FitsBank R5.M := foldAnd_ok boundedM5
theorem step5 : Reserve.Shift P M R5.P R5.M :=
  Reserve.from_stencil (valid_pick 0) exact_angles reg5 fitP fitM fitP5 fitM5 lo5 hi5 rows5
theorem fitP6 : FitsBank R6.P := foldAnd_ok boundedP6
theorem fitM6 : FitsBank R6.M := foldAnd_ok boundedM6
theorem step6 : Reserve.Shift P M R6.P R6.M :=
  Reserve.from_stencil (valid_pick 0) exact_angles reg6 fitP fitM fitP6 fitM6 lo6 hi6 rows6
theorem fitP7 : FitsBank R7.P := foldAnd_ok boundedP7
theorem fitM7 : FitsBank R7.M := foldAnd_ok boundedM7
theorem step7 : Reserve.Shift P M R7.P R7.M :=
  Reserve.from_stencil (valid_pick 0) exact_angles reg7 fitP fitM fitP7 fitM7 lo7 hi7 rows7
theorem fitP8 : FitsBank R8.P := foldAnd_ok boundedP8
theorem fitM8 : FitsBank R8.M := foldAnd_ok boundedM8
theorem step8 : Reserve.Shift P M R8.P R8.M :=
  Reserve.from_stencil (valid_pick 0) exact_angles reg8 fitP fitM fitP8 fitM8 lo8 hi8 rows8
theorem fitP9 : FitsBank R9.P := foldAnd_ok boundedP9
theorem fitM9 : FitsBank R9.M := foldAnd_ok boundedM9
theorem step9 : Reserve.Shift P M R9.P R9.M :=
  Reserve.from_stencil (valid_pick 0) exact_angles reg9 fitP fitM fitP9 fitM9 lo9 hi9 rows9
theorem fitP10 : FitsBank R10.P := foldAnd_ok boundedP10
theorem fitM10 : FitsBank R10.M := foldAnd_ok boundedM10
theorem step10 : Reserve.Shift P M R10.P R10.M :=
  Reserve.from_stencil (valid_pick 0) exact_angles reg10 fitP fitM fitP10 fitM10 lo10 hi10 rows10
theorem fitP11 : FitsBank R11.P := foldAnd_ok boundedP11
theorem fitM11 : FitsBank R11.M := foldAnd_ok boundedM11
theorem step11 : Reserve.Shift P M R11.P R11.M :=
  Reserve.from_stencil (valid_pick 0) exact_angles reg11 fitP fitM fitP11 fitM11 lo11 hi11 rows11
theorem dir0 : Reserve.Sign P M 0 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Reserve.Sign P M 1 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP2 fitM2 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Reserve.Sign P M 2 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht⟩
theorem dir3 : Reserve.Sign P M 3 guard :=
  ⟨R3.P,R3.M,step3, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP3 fitM3 3) row3 scalar1 hx hy hz ht⟩
theorem dir4 : Reserve.Sign P M 4 guard :=
  ⟨R4.P,R4.M,step4, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP4 fitM4 4) row4 scalar12 hx hy hz ht⟩
theorem dir5 : Reserve.Sign P M 5 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 5) row5 scalar5 hx hy hz ht⟩
theorem dir6 : Reserve.Sign P M 6 guard :=
  ⟨R5.P,R5.M,step5, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP5 fitM5 6) row6 scalar6 hx hy hz ht⟩
theorem dir7 : Reserve.Sign P M 7 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP1 fitM1 7) row7 scalar7 hx hy hz ht⟩
theorem dir8 : Reserve.Sign P M 8 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht⟩
theorem dir9 : Reserve.Sign P M 9 guard :=
  ⟨R6.P,R6.M,step6, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP6 fitM6 9) row9 scalar9 hx hy hz ht⟩
theorem dir10 : Reserve.Sign P M 10 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht⟩
theorem dir11 : Reserve.Sign P M 11 guard :=
  ⟨R7.P,R7.M,step7, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP7 fitM7 11) row11 scalar1 hx hy hz ht⟩
theorem dir12 : Reserve.Sign P M 12 guard :=
  ⟨R8.P,R8.M,step8, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP8 fitM8 12) row12 scalar12 hx hy hz ht⟩
theorem dir13 : Reserve.Sign P M 13 guard :=
  ⟨R11.P,R11.M,step11, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP11 fitM11 13) row13 scalar13 hx hy hz ht⟩
theorem dir14 : Reserve.Sign P M 14 guard :=
  ⟨R9.P,R9.M,step9, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP9 fitM9 14) row14 scalar6 hx hy hz ht⟩
theorem dir15 : Reserve.Sign P M 15 guard :=
  ⟨R11.P,R11.M,step11, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP11 fitM11 15) row15 scalar15 hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Reserve.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)
theorem exact_guard : boundedAt P M guard := Reserve.all_signs all_signs
open Stencil
theorem exact_price : sourceInside (pick 0) (Horizon.H 10737420) P M (Q (pick 0) Broad00.source) :=
  Horizon.check_price (by decide : 0 < 10737420) (valid_pick 0) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : IntervalOne 0 :=
  at_32 (n:=0) (by decide +kernel) exact_price exact_guard
end
end Thomson.PackedShell.I00
#print axioms Thomson.PackedShell.I00.pair_bound

-- Begin ShellPhysicalKLI19Seal
namespace Thomson.PackedShell.I19
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Sparse Convolution
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
theorem fitP : FitsBank P := foldAnd_ok boundedP
theorem fitM : FitsBank M := foldAnd_ok boundedM
theorem fitP0 : FitsBank R0.P := foldAnd_ok boundedP0
theorem fitM0 : FitsBank R0.M := foldAnd_ok boundedM0
theorem step0 : Reserve.Shift P M R0.P R0.M :=
  Reserve.from_stencil (valid_pick 19) exact_angles reg0 fitP fitM fitP0 fitM0 lo0 hi0 rows0
theorem fitP1 : FitsBank R1.P := foldAnd_ok boundedP1
theorem fitM1 : FitsBank R1.M := foldAnd_ok boundedM1
theorem step1 : Reserve.Shift P M R1.P R1.M :=
  Reserve.from_stencil (valid_pick 19) exact_angles reg1 fitP fitM fitP1 fitM1 lo1 hi1 rows1
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Reserve.Shift P M R2.P R2.M :=
  Reserve.from_stencil (valid_pick 19) exact_angles reg2 fitP fitM fitP2 fitM2 lo2 hi2 rows2
theorem fitP3 : FitsBank R3.P := foldAnd_ok boundedP3
theorem fitM3 : FitsBank R3.M := foldAnd_ok boundedM3
theorem step3 : Reserve.Shift P M R3.P R3.M :=
  Reserve.from_stencil (valid_pick 19) exact_angles reg3 fitP fitM fitP3 fitM3 lo3 hi3 rows3
theorem fitP4 : FitsBank R4.P := foldAnd_ok boundedP4
theorem fitM4 : FitsBank R4.M := foldAnd_ok boundedM4
theorem step4 : Reserve.Shift P M R4.P R4.M :=
  Reserve.from_stencil (valid_pick 19) exact_angles reg4 fitP fitM fitP4 fitM4 lo4 hi4 rows4
theorem fitP5 : FitsBank R5.P := foldAnd_ok boundedP5
theorem fitM5 : FitsBank R5.M := foldAnd_ok boundedM5
theorem step5 : Reserve.Shift P M R5.P R5.M :=
  Reserve.from_stencil (valid_pick 19) exact_angles reg5 fitP fitM fitP5 fitM5 lo5 hi5 rows5
theorem fitP6 : FitsBank R6.P := foldAnd_ok boundedP6
theorem fitM6 : FitsBank R6.M := foldAnd_ok boundedM6
theorem step6 : Reserve.Shift P M R6.P R6.M :=
  Reserve.from_stencil (valid_pick 19) exact_angles reg6 fitP fitM fitP6 fitM6 lo6 hi6 rows6
theorem fitP7 : FitsBank R7.P := foldAnd_ok boundedP7
theorem fitM7 : FitsBank R7.M := foldAnd_ok boundedM7
theorem step7 : Reserve.Shift P M R7.P R7.M :=
  Reserve.from_stencil (valid_pick 19) exact_angles reg7 fitP fitM fitP7 fitM7 lo7 hi7 rows7
theorem fitP8 : FitsBank R8.P := foldAnd_ok boundedP8
theorem fitM8 : FitsBank R8.M := foldAnd_ok boundedM8
theorem step8 : Reserve.Shift P M R8.P R8.M :=
  Reserve.from_stencil (valid_pick 19) exact_angles reg8 fitP fitM fitP8 fitM8 lo8 hi8 rows8
theorem fitP9 : FitsBank R9.P := foldAnd_ok boundedP9
theorem fitM9 : FitsBank R9.M := foldAnd_ok boundedM9
theorem step9 : Reserve.Shift P M R9.P R9.M :=
  Reserve.from_stencil (valid_pick 19) exact_angles reg9 fitP fitM fitP9 fitM9 lo9 hi9 rows9
theorem fitP10 : FitsBank R10.P := foldAnd_ok boundedP10
theorem fitM10 : FitsBank R10.M := foldAnd_ok boundedM10
theorem step10 : Reserve.Shift P M R10.P R10.M :=
  Reserve.from_stencil (valid_pick 19) exact_angles reg10 fitP fitM fitP10 fitM10 lo10 hi10 rows10
theorem fitP11 : FitsBank R11.P := foldAnd_ok boundedP11
theorem fitM11 : FitsBank R11.M := foldAnd_ok boundedM11
theorem step11 : Reserve.Shift P M R11.P R11.M :=
  Reserve.thenShift step10 (Reserve.from_stencil (valid_pick 19) exact_angles reg11 fitP10 fitM10 fitP11 fitM11 lo11 hi11 rows11)
theorem fitP12 : FitsBank R12.P := foldAnd_ok boundedP12
theorem fitM12 : FitsBank R12.M := foldAnd_ok boundedM12
theorem step12 : Reserve.Shift P M R12.P R12.M :=
  Reserve.thenShift step11 (Reserve.from_stencil (valid_pick 19) exact_angles reg12 fitP11 fitM11 fitP12 fitM12 lo12 hi12 rows12)
theorem fitP13 : FitsBank R13.P := foldAnd_ok boundedP13
theorem fitM13 : FitsBank R13.M := foldAnd_ok boundedM13
theorem step13 : Reserve.Shift P M R13.P R13.M :=
  Reserve.from_stencil (valid_pick 19) exact_angles reg13 fitP fitM fitP13 fitM13 lo13 hi13 rows13
theorem fitP14 : FitsBank R14.P := foldAnd_ok boundedP14
theorem fitM14 : FitsBank R14.M := foldAnd_ok boundedM14
theorem step14 : Reserve.Shift P M R14.P R14.M :=
  Reserve.thenShift step13 (Reserve.from_stencil (valid_pick 19) exact_angles reg14 fitP13 fitM13 fitP14 fitM14 lo14 hi14 rows14)
theorem fitP15 : FitsBank R15.P := foldAnd_ok boundedP15
theorem fitM15 : FitsBank R15.M := foldAnd_ok boundedM15
theorem step15 : Reserve.Shift P M R15.P R15.M :=
  Reserve.thenShift step14 (Reserve.from_stencil (valid_pick 19) exact_angles reg15 fitP14 fitM14 fitP15 fitM15 lo15 hi15 rows15)
theorem dir0 : Reserve.Sign P M 0 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 0) row0 scalar0 hx hy hz ht⟩
theorem dir1 : Reserve.Sign P M 1 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP1 fitM1 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Reserve.Sign P M 2 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 2) row2 scalar2 hx hy hz ht⟩
theorem dir3 : Reserve.Sign P M 3 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP2 fitM2 3) row3 scalar3 hx hy hz ht⟩
theorem dir4 : Reserve.Sign P M 4 guard :=
  ⟨R3.P,R3.M,step3, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP3 fitM3 4) row4 scalar6 hx hy hz ht⟩
theorem dir5 : Reserve.Sign P M 5 guard :=
  ⟨R12.P,R12.M,step12, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP12 fitM12 5) row5 scalar5 hx hy hz ht⟩
theorem dir6 : Reserve.Sign P M 6 guard :=
  ⟨R4.P,R4.M,step4, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP4 fitM4 6) row6 scalar6 hx hy hz ht⟩
theorem dir7 : Reserve.Sign P M 7 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 7) row7 scalar0 hx hy hz ht⟩
theorem dir8 : Reserve.Sign P M 8 guard :=
  ⟨R5.P,R5.M,step5, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP5 fitM5 8) row8 scalar2 hx hy hz ht⟩
theorem dir9 : Reserve.Sign P M 9 guard :=
  ⟨R6.P,R6.M,step6, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP6 fitM6 9) row9 scalar3 hx hy hz ht⟩
theorem dir10 : Reserve.Sign P M 10 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 10) row10 scalar0 hx hy hz ht⟩
theorem dir11 : Reserve.Sign P M 11 guard :=
  ⟨R7.P,R7.M,step7, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP7 fitM7 11) row11 scalar1 hx hy hz ht⟩
theorem dir12 : Reserve.Sign P M 12 guard :=
  ⟨R8.P,R8.M,step8, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP8 fitM8 12) row12 scalar6 hx hy hz ht⟩
theorem dir13 : Reserve.Sign P M 13 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 13) row13 scalar0 hx hy hz ht⟩
theorem dir14 : Reserve.Sign P M 14 guard :=
  ⟨R9.P,R9.M,step9, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP9 fitM9 14) row14 scalar6 hx hy hz ht⟩
theorem dir15 : Reserve.Sign P M 15 guard :=
  ⟨R15.P,R15.M,step15, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP15 fitM15 15) row15 scalar15 hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Reserve.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)
theorem exact_guard : boundedAt P M guard := Reserve.all_signs all_signs
open Stencil
theorem exact_price : sourceInside (pick 19) (Horizon.H 10737420) P M (Q (pick 19) Broad19.source) :=
  Horizon.check_price (by decide : 0 < 10737420) (valid_pick 19) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : IntervalOne 19 :=
  at_32 (n:=19) (by decide +kernel) exact_price exact_guard
end
end Thomson.PackedShell.I19
#print axioms Thomson.PackedShell.I19.pair_bound

namespace Thomson.PackedShell.Stencil.IntervalPool
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000

def sSide8 : Finset (Fin 55) := (insert 19 (insert 0 sSide7))
theorem hSide8 : Covers sSide8 := (extend (i:=19) I19.pair_bound
    (extend (i:=0) I00.pair_bound
    hSide7))
#print axioms hSide8
end
end Thomson.PackedShell.Stencil.IntervalPool
