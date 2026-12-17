import ShellPhysicalKLBundleSide9
import ShellPhysicalKLReserve
import ShellPhysicalKLMenuInterval
import ShellPhysicalKLI10Rows
import ShellPhysicalKLI10Checks
import ShellPhysicalKLI21Rows
import ShellPhysicalKLI21Checks
import ShellPhysicalKLI25Rows
import ShellPhysicalKLI25Checks

-- Begin ShellPhysicalKLI10Seal
namespace Thomson.PackedShell.I10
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
  Reserve.from_stencil (valid_pick 10) exact_angles reg0 fitP fitM fitP0 fitM0 lo0 hi0 rows0
theorem fitP1 : FitsBank R1.P := foldAnd_ok boundedP1
theorem fitM1 : FitsBank R1.M := foldAnd_ok boundedM1
theorem step1 : Reserve.Shift P M R1.P R1.M :=
  Reserve.from_stencil (valid_pick 10) exact_angles reg1 fitP fitM fitP1 fitM1 lo1 hi1 rows1
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Reserve.Shift P M R2.P R2.M :=
  Reserve.thenShift step1 (Reserve.from_stencil (valid_pick 10) exact_angles reg2 fitP1 fitM1 fitP2 fitM2 lo2 hi2 rows2)
theorem fitP3 : FitsBank R3.P := foldAnd_ok boundedP3
theorem fitM3 : FitsBank R3.M := foldAnd_ok boundedM3
theorem step3 : Reserve.Shift P M R3.P R3.M :=
  Reserve.thenShift step2 (Reserve.from_stencil (valid_pick 10) exact_angles reg3 fitP2 fitM2 fitP3 fitM3 lo3 hi3 rows3)
theorem fitP4 : FitsBank R4.P := foldAnd_ok boundedP4
theorem fitM4 : FitsBank R4.M := foldAnd_ok boundedM4
theorem step4 : Reserve.Shift P M R4.P R4.M :=
  Reserve.from_stencil (valid_pick 10) exact_angles reg4 fitP fitM fitP4 fitM4 lo4 hi4 rows4
theorem fitP5 : FitsBank R5.P := foldAnd_ok boundedP5
theorem fitM5 : FitsBank R5.M := foldAnd_ok boundedM5
theorem step5 : Reserve.Shift P M R5.P R5.M :=
  Reserve.from_stencil (valid_pick 10) exact_angles reg5 fitP fitM fitP5 fitM5 lo5 hi5 rows5
theorem fitP6 : FitsBank R6.P := foldAnd_ok boundedP6
theorem fitM6 : FitsBank R6.M := foldAnd_ok boundedM6
theorem step6 : Reserve.Shift P M R6.P R6.M :=
  Reserve.from_stencil (valid_pick 10) exact_angles reg6 fitP fitM fitP6 fitM6 lo6 hi6 rows6
theorem fitP7 : FitsBank R7.P := foldAnd_ok boundedP7
theorem fitM7 : FitsBank R7.M := foldAnd_ok boundedM7
theorem step7 : Reserve.Shift P M R7.P R7.M :=
  Reserve.thenShift step6 (Reserve.from_stencil (valid_pick 10) exact_angles reg7 fitP6 fitM6 fitP7 fitM7 lo7 hi7 rows7)
theorem fitP8 : FitsBank R8.P := foldAnd_ok boundedP8
theorem fitM8 : FitsBank R8.M := foldAnd_ok boundedM8
theorem step8 : Reserve.Shift P M R8.P R8.M :=
  Reserve.from_stencil (valid_pick 10) exact_angles reg8 fitP fitM fitP8 fitM8 lo8 hi8 rows8
theorem dir0 : Reserve.Sign P M 0 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Reserve.Sign P M 1 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Reserve.Sign P M 2 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht⟩
theorem dir3 : Reserve.Sign P M 3 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 3) row3 scalar3 hx hy hz ht⟩
theorem dir4 : Reserve.Sign P M 4 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 4) row4 scalar4 hx hy hz ht⟩
theorem dir5 : Reserve.Sign P M 5 guard :=
  ⟨R3.P,R3.M,step3, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP3 fitM3 5) row5 scalar5 hx hy hz ht⟩
theorem dir6 : Reserve.Sign P M 6 guard :=
  ⟨R4.P,R4.M,step4, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP4 fitM4 6) row6 scalar6 hx hy hz ht⟩
theorem dir7 : Reserve.Sign P M 7 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 7) row7 scalar7 hx hy hz ht⟩
theorem dir8 : Reserve.Sign P M 8 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht⟩
theorem dir9 : Reserve.Sign P M 9 guard :=
  ⟨R5.P,R5.M,step5, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP5 fitM5 9) row9 scalar9 hx hy hz ht⟩
theorem dir10 : Reserve.Sign P M 10 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht⟩
theorem dir11 : Reserve.Sign P M 11 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 11) row11 scalar11 hx hy hz ht⟩
theorem dir12 : Reserve.Sign P M 12 guard :=
  ⟨R7.P,R7.M,step7, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP7 fitM7 12) row12 scalar12 hx hy hz ht⟩
theorem dir13 : Reserve.Sign P M 13 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 13) row13 scalar7 hx hy hz ht⟩
theorem dir14 : Reserve.Sign P M 14 guard :=
  ⟨R8.P,R8.M,step8, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP8 fitM8 14) row14 scalar14 hx hy hz ht⟩
theorem dir15 : Reserve.Sign P M 15 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 15) row15 scalar15 hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Reserve.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)
theorem exact_guard : boundedAt P M guard := Reserve.all_signs all_signs
open Stencil
theorem exact_price : sourceInside (pick 10) (Horizon.H 10737420) P M (Q (pick 10) Broad10.source) :=
  Horizon.check_price (by decide : 0 < 10737420) (valid_pick 10) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : IntervalOne 10 :=
  at_32 (n:=10) (by decide +kernel) exact_price exact_guard
end
end Thomson.PackedShell.I10
#print axioms Thomson.PackedShell.I10.pair_bound

-- Begin ShellPhysicalKLI21Seal
namespace Thomson.PackedShell.I21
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
  Reserve.from_stencil (valid_pick 21) exact_angles reg0 fitP fitM fitP0 fitM0 lo0 hi0 rows0
theorem fitP1 : FitsBank R1.P := foldAnd_ok boundedP1
theorem fitM1 : FitsBank R1.M := foldAnd_ok boundedM1
theorem step1 : Reserve.Shift P M R1.P R1.M :=
  Reserve.from_stencil (valid_pick 21) exact_angles reg1 fitP fitM fitP1 fitM1 lo1 hi1 rows1
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Reserve.Shift P M R2.P R2.M :=
  Reserve.from_stencil (valid_pick 21) exact_angles reg2 fitP fitM fitP2 fitM2 lo2 hi2 rows2
theorem fitP3 : FitsBank R3.P := foldAnd_ok boundedP3
theorem fitM3 : FitsBank R3.M := foldAnd_ok boundedM3
theorem step3 : Reserve.Shift P M R3.P R3.M :=
  Reserve.from_stencil (valid_pick 21) exact_angles reg3 fitP fitM fitP3 fitM3 lo3 hi3 rows3
theorem fitP4 : FitsBank R4.P := foldAnd_ok boundedP4
theorem fitM4 : FitsBank R4.M := foldAnd_ok boundedM4
theorem step4 : Reserve.Shift P M R4.P R4.M :=
  Reserve.from_stencil (valid_pick 21) exact_angles reg4 fitP fitM fitP4 fitM4 lo4 hi4 rows4
theorem dir0 : Reserve.Sign P M 0 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Reserve.Sign P M 1 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Reserve.Sign P M 2 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 2) row2 scalar2 hx hy hz ht⟩
theorem dir3 : Reserve.Sign P M 3 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 3) (by decide +kernel) (foldAnd_ok row3) hx hy hz ht⟩
theorem dir4 : Reserve.Sign P M 4 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP1 fitM1 4) row4 scalar1 hx hy hz ht⟩
theorem dir5 : Reserve.Sign P M 5 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP2 fitM2 5) row5 scalar5 hx hy hz ht⟩
theorem dir6 : Reserve.Sign P M 6 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 6) (by decide +kernel) (foldAnd_ok row6) hx hy hz ht⟩
theorem dir7 : Reserve.Sign P M 7 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 7) row7 scalar2 hx hy hz ht⟩
theorem dir8 : Reserve.Sign P M 8 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 8) row8 scalar2 hx hy hz ht⟩
theorem dir9 : Reserve.Sign P M 9 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 9) (by decide +kernel) (foldAnd_ok row9) hx hy hz ht⟩
theorem dir10 : Reserve.Sign P M 10 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht⟩
theorem dir11 : Reserve.Sign P M 11 guard :=
  ⟨R3.P,R3.M,step3, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP3 fitM3 11) row11 scalar11 hx hy hz ht⟩
theorem dir12 : Reserve.Sign P M 12 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 12) (by decide +kernel) (foldAnd_ok row12) hx hy hz ht⟩
theorem dir13 : Reserve.Sign P M 13 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 13) row13 scalar2 hx hy hz ht⟩
theorem dir14 : Reserve.Sign P M 14 guard :=
  ⟨R4.P,R4.M,step4, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP4 fitM4 14) row14 scalar1 hx hy hz ht⟩
theorem dir15 : Reserve.Sign P M 15 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 15) row15 scalar15 hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Reserve.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)
theorem exact_guard : boundedAt P M guard := Reserve.all_signs all_signs
open Stencil
theorem exact_price : sourceInside (pick 21) (Horizon.H 10737420) P M (Q (pick 21) Broad21.source) :=
  Horizon.check_price (by decide : 0 < 10737420) (valid_pick 21) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : IntervalOne 21 :=
  at_32 (n:=21) (by decide +kernel) exact_price exact_guard
end
end Thomson.PackedShell.I21
#print axioms Thomson.PackedShell.I21.pair_bound

-- Begin ShellPhysicalKLI25Seal
namespace Thomson.PackedShell.I25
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
  Reserve.from_stencil (valid_pick 25) exact_angles reg0 fitP fitM fitP0 fitM0 lo0 hi0 rows0
theorem fitP1 : FitsBank R1.P := foldAnd_ok boundedP1
theorem fitM1 : FitsBank R1.M := foldAnd_ok boundedM1
theorem step1 : Reserve.Shift P M R1.P R1.M :=
  Reserve.from_stencil (valid_pick 25) exact_angles reg1 fitP fitM fitP1 fitM1 lo1 hi1 rows1
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Reserve.Shift P M R2.P R2.M :=
  Reserve.from_stencil (valid_pick 25) exact_angles reg2 fitP fitM fitP2 fitM2 lo2 hi2 rows2
theorem fitP3 : FitsBank R3.P := foldAnd_ok boundedP3
theorem fitM3 : FitsBank R3.M := foldAnd_ok boundedM3
theorem step3 : Reserve.Shift P M R3.P R3.M :=
  Reserve.from_stencil (valid_pick 25) exact_angles reg3 fitP fitM fitP3 fitM3 lo3 hi3 rows3
theorem dir0 : Reserve.Sign P M 0 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Reserve.Sign P M 1 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 1) (by decide +kernel) (foldAnd_ok row1) hx hy hz ht⟩
theorem dir2 : Reserve.Sign P M 2 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 2) row2 scalar8 hx hy hz ht⟩
theorem dir3 : Reserve.Sign P M 3 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 3) (by decide +kernel) (foldAnd_ok row3) hx hy hz ht⟩
theorem dir4 : Reserve.Sign P M 4 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 4) (by decide +kernel) (foldAnd_ok row4) hx hy hz ht⟩
theorem dir5 : Reserve.Sign P M 5 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 5) row5 scalar5 hx hy hz ht⟩
theorem dir6 : Reserve.Sign P M 6 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 6) (by decide +kernel) (foldAnd_ok row6) hx hy hz ht⟩
theorem dir7 : Reserve.Sign P M 7 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 7) row7 scalar8 hx hy hz ht⟩
theorem dir8 : Reserve.Sign P M 8 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 8) row8 scalar8 hx hy hz ht⟩
theorem dir9 : Reserve.Sign P M 9 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 9) (by decide +kernel) (foldAnd_ok row9) hx hy hz ht⟩
theorem dir10 : Reserve.Sign P M 10 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht⟩
theorem dir11 : Reserve.Sign P M 11 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP2 fitM2 11) (by decide +kernel) (foldAnd_ok row11) hx hy hz ht⟩
theorem dir12 : Reserve.Sign P M 12 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 12) (by decide +kernel) (foldAnd_ok row12) hx hy hz ht⟩
theorem dir13 : Reserve.Sign P M 13 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 13) row13 scalar8 hx hy hz ht⟩
theorem dir14 : Reserve.Sign P M 14 guard :=
  ⟨R3.P,R3.M,step3, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP3 fitM3 14) (by decide +kernel) (foldAnd_ok row14) hx hy hz ht⟩
theorem dir15 : Reserve.Sign P M 15 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 15) row15 scalar5 hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Reserve.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)
theorem exact_guard : boundedAt P M guard := Reserve.all_signs all_signs
open Stencil
theorem exact_price : sourceInside (pick 25) (Horizon.H 10737420) P M (Q (pick 25) Broad25.source) :=
  Horizon.check_price (by decide : 0 < 10737420) (valid_pick 25) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : IntervalOne 25 :=
  at_32 (n:=25) (by decide +kernel) exact_price exact_guard
end
end Thomson.PackedShell.I25
#print axioms Thomson.PackedShell.I25.pair_bound

namespace Thomson.PackedShell.Stencil.IntervalPool
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000

def sSide10 : Finset (Fin 55) := (insert 25 (insert 21 (insert 10 sSide9)))
theorem hSide10 : Covers sSide10 := (extend (i:=25) I25.pair_bound
    (extend (i:=21) I21.pair_bound
    (extend (i:=10) I10.pair_bound
    hSide9)))
#print axioms hSide10
end
end Thomson.PackedShell.Stencil.IntervalPool
