import ShellPhysicalKLBundleSide8
import ShellPhysicalKLReserve
import ShellPhysicalKLMenuInterval
import ShellPhysicalKLI04Rows
import ShellPhysicalKLI04Checks
import ShellPhysicalKLI06Rows
import ShellPhysicalKLI06Checks
import ShellPhysicalKLI08Rows
import ShellPhysicalKLI08Checks

-- Begin ShellPhysicalKLI04Seal
namespace Thomson.PackedShell.I04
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
  Reserve.from_stencil (valid_pick 4) exact_angles reg0 fitP fitM fitP0 fitM0 lo0 hi0 rows0
theorem fitP1 : FitsBank R1.P := foldAnd_ok boundedP1
theorem fitM1 : FitsBank R1.M := foldAnd_ok boundedM1
theorem step1 : Reserve.Shift P M R1.P R1.M :=
  Reserve.from_stencil (valid_pick 4) exact_angles reg1 fitP fitM fitP1 fitM1 lo1 hi1 rows1
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Reserve.Shift P M R2.P R2.M :=
  Reserve.from_stencil (valid_pick 4) exact_angles reg2 fitP fitM fitP2 fitM2 lo2 hi2 rows2
theorem fitP3 : FitsBank R3.P := foldAnd_ok boundedP3
theorem fitM3 : FitsBank R3.M := foldAnd_ok boundedM3
theorem step3 : Reserve.Shift P M R3.P R3.M :=
  Reserve.from_stencil (valid_pick 4) exact_angles reg3 fitP fitM fitP3 fitM3 lo3 hi3 rows3
theorem fitP4 : FitsBank R4.P := foldAnd_ok boundedP4
theorem fitM4 : FitsBank R4.M := foldAnd_ok boundedM4
theorem step4 : Reserve.Shift P M R4.P R4.M :=
  Reserve.from_stencil (valid_pick 4) exact_angles reg4 fitP fitM fitP4 fitM4 lo4 hi4 rows4
theorem dir0 : Reserve.Sign P M 0 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Reserve.Sign P M 1 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 1) (by decide +kernel) (foldAnd_ok row1) hx hy hz ht⟩
theorem dir2 : Reserve.Sign P M 2 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht⟩
theorem dir3 : Reserve.Sign P M 3 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 3) (by decide +kernel) (foldAnd_ok row3) hx hy hz ht⟩
theorem dir4 : Reserve.Sign P M 4 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP2 fitM2 4) (by decide +kernel) (foldAnd_ok row4) hx hy hz ht⟩
theorem dir5 : Reserve.Sign P M 5 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 5) row5 scalar5 hx hy hz ht⟩
theorem dir6 : Reserve.Sign P M 6 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 6) (by decide +kernel) (foldAnd_ok row6) hx hy hz ht⟩
theorem dir7 : Reserve.Sign P M 7 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 7) row7 scalar5 hx hy hz ht⟩
theorem dir8 : Reserve.Sign P M 8 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht⟩
theorem dir9 : Reserve.Sign P M 9 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 9) (by decide +kernel) (foldAnd_ok row9) hx hy hz ht⟩
theorem dir10 : Reserve.Sign P M 10 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht⟩
theorem dir11 : Reserve.Sign P M 11 guard :=
  ⟨R3.P,R3.M,step3, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP3 fitM3 11) (by decide +kernel) (foldAnd_ok row11) hx hy hz ht⟩
theorem dir12 : Reserve.Sign P M 12 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 12) (by decide +kernel) (foldAnd_ok row12) hx hy hz ht⟩
theorem dir13 : Reserve.Sign P M 13 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 13) row13 scalar5 hx hy hz ht⟩
theorem dir14 : Reserve.Sign P M 14 guard :=
  ⟨R4.P,R4.M,step4, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP4 fitM4 14) (by decide +kernel) (foldAnd_ok row14) hx hy hz ht⟩
theorem dir15 : Reserve.Sign P M 15 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 15) row15 scalar5 hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Reserve.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)
theorem exact_guard : boundedAt P M guard := Reserve.all_signs all_signs
open Stencil
theorem exact_price : sourceInside (pick 4) (Horizon.H 10737420) P M (Q (pick 4) Broad04.source) :=
  Horizon.check_price (by decide : 0 < 10737420) (valid_pick 4) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : IntervalOne 4 :=
  at_32 (n:=4) (by decide +kernel) exact_price exact_guard
end
end Thomson.PackedShell.I04
#print axioms Thomson.PackedShell.I04.pair_bound

-- Begin ShellPhysicalKLI06Seal
namespace Thomson.PackedShell.I06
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
  Reserve.from_stencil (valid_pick 6) exact_angles reg0 fitP fitM fitP0 fitM0 lo0 hi0 rows0
theorem fitP1 : FitsBank R1.P := foldAnd_ok boundedP1
theorem fitM1 : FitsBank R1.M := foldAnd_ok boundedM1
theorem step1 : Reserve.Shift P M R1.P R1.M :=
  Reserve.from_stencil (valid_pick 6) exact_angles reg1 fitP fitM fitP1 fitM1 lo1 hi1 rows1
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Reserve.Shift P M R2.P R2.M :=
  Reserve.from_stencil (valid_pick 6) exact_angles reg2 fitP fitM fitP2 fitM2 lo2 hi2 rows2
theorem fitP3 : FitsBank R3.P := foldAnd_ok boundedP3
theorem fitM3 : FitsBank R3.M := foldAnd_ok boundedM3
theorem step3 : Reserve.Shift P M R3.P R3.M :=
  Reserve.from_stencil (valid_pick 6) exact_angles reg3 fitP fitM fitP3 fitM3 lo3 hi3 rows3
theorem fitP4 : FitsBank R4.P := foldAnd_ok boundedP4
theorem fitM4 : FitsBank R4.M := foldAnd_ok boundedM4
theorem step4 : Reserve.Shift P M R4.P R4.M :=
  Reserve.from_stencil (valid_pick 6) exact_angles reg4 fitP fitM fitP4 fitM4 lo4 hi4 rows4
theorem dir0 : Reserve.Sign P M 0 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Reserve.Sign P M 1 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Reserve.Sign P M 2 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht⟩
theorem dir3 : Reserve.Sign P M 3 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP2 fitM2 3) row3 scalar9 hx hy hz ht⟩
theorem dir4 : Reserve.Sign P M 4 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP1 fitM1 4) row4 scalar4 hx hy hz ht⟩
theorem dir5 : Reserve.Sign P M 5 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 5) (by decide +kernel) (foldAnd_ok row5) hx hy hz ht⟩
theorem dir6 : Reserve.Sign P M 6 guard :=
  ⟨R3.P,R3.M,step3, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP3 fitM3 6) row6 scalar12 hx hy hz ht⟩
theorem dir7 : Reserve.Sign P M 7 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 7) (by decide +kernel) (foldAnd_ok row7) hx hy hz ht⟩
theorem dir8 : Reserve.Sign P M 8 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht⟩
theorem dir9 : Reserve.Sign P M 9 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP2 fitM2 9) row9 scalar9 hx hy hz ht⟩
theorem dir10 : Reserve.Sign P M 10 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht⟩
theorem dir11 : Reserve.Sign P M 11 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 11) row11 scalar11 hx hy hz ht⟩
theorem dir12 : Reserve.Sign P M 12 guard :=
  ⟨R3.P,R3.M,step3, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP3 fitM3 12) row12 scalar12 hx hy hz ht⟩
theorem dir13 : Reserve.Sign P M 13 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 13) (by decide +kernel) (foldAnd_ok row13) hx hy hz ht⟩
theorem dir14 : Reserve.Sign P M 14 guard :=
  ⟨R4.P,R4.M,step4, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP4 fitM4 14) row14 scalar4 hx hy hz ht⟩
theorem dir15 : Reserve.Sign P M 15 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 15) (by decide +kernel) (foldAnd_ok row15) hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Reserve.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)
theorem exact_guard : boundedAt P M guard := Reserve.all_signs all_signs
open Stencil
theorem exact_price : sourceInside (pick 6) (Horizon.H 10737420) P M (Q (pick 6) Broad06.source) :=
  Horizon.check_price (by decide : 0 < 10737420) (valid_pick 6) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : IntervalOne 6 :=
  at_32 (n:=6) (by decide +kernel) exact_price exact_guard
end
end Thomson.PackedShell.I06
#print axioms Thomson.PackedShell.I06.pair_bound

-- Begin ShellPhysicalKLI08Seal
namespace Thomson.PackedShell.I08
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
  Reserve.from_stencil (valid_pick 8) exact_angles reg0 fitP fitM fitP0 fitM0 lo0 hi0 rows0
theorem fitP1 : FitsBank R1.P := foldAnd_ok boundedP1
theorem fitM1 : FitsBank R1.M := foldAnd_ok boundedM1
theorem step1 : Reserve.Shift P M R1.P R1.M :=
  Reserve.from_stencil (valid_pick 8) exact_angles reg1 fitP fitM fitP1 fitM1 lo1 hi1 rows1
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Reserve.Shift P M R2.P R2.M :=
  Reserve.from_stencil (valid_pick 8) exact_angles reg2 fitP fitM fitP2 fitM2 lo2 hi2 rows2
theorem fitP3 : FitsBank R3.P := foldAnd_ok boundedP3
theorem fitM3 : FitsBank R3.M := foldAnd_ok boundedM3
theorem step3 : Reserve.Shift P M R3.P R3.M :=
  Reserve.from_stencil (valid_pick 8) exact_angles reg3 fitP fitM fitP3 fitM3 lo3 hi3 rows3
theorem dir0 : Reserve.Sign P M 0 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Reserve.Sign P M 1 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 1) (by decide +kernel) (foldAnd_ok row1) hx hy hz ht⟩
theorem dir2 : Reserve.Sign P M 2 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht⟩
theorem dir3 : Reserve.Sign P M 3 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 3) (by decide +kernel) (foldAnd_ok row3) hx hy hz ht⟩
theorem dir4 : Reserve.Sign P M 4 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 4) (by decide +kernel) (foldAnd_ok row4) hx hy hz ht⟩
theorem dir5 : Reserve.Sign P M 5 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 5) row5 scalar5 hx hy hz ht⟩
theorem dir6 : Reserve.Sign P M 6 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 6) (by decide +kernel) (foldAnd_ok row6) hx hy hz ht⟩
theorem dir7 : Reserve.Sign P M 7 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 7) row7 scalar5 hx hy hz ht⟩
theorem dir8 : Reserve.Sign P M 8 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht⟩
theorem dir9 : Reserve.Sign P M 9 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 9) (by decide +kernel) (foldAnd_ok row9) hx hy hz ht⟩
theorem dir10 : Reserve.Sign P M 10 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht⟩
theorem dir11 : Reserve.Sign P M 11 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP2 fitM2 11) (by decide +kernel) (foldAnd_ok row11) hx hy hz ht⟩
theorem dir12 : Reserve.Sign P M 12 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 12) (by decide +kernel) (foldAnd_ok row12) hx hy hz ht⟩
theorem dir13 : Reserve.Sign P M 13 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 13) row13 scalar5 hx hy hz ht⟩
theorem dir14 : Reserve.Sign P M 14 guard :=
  ⟨R3.P,R3.M,step3, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP3 fitM3 14) (by decide +kernel) (foldAnd_ok row14) hx hy hz ht⟩
theorem dir15 : Reserve.Sign P M 15 guard :=
  ⟨P,M,Reserve.unchanged P M, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 15) row15 scalar5 hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Reserve.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)
theorem exact_guard : boundedAt P M guard := Reserve.all_signs all_signs
open Stencil
theorem exact_price : sourceInside (pick 8) (Horizon.H 10737420) P M (Q (pick 8) Broad08.source) :=
  Horizon.check_price (by decide : 0 < 10737420) (valid_pick 8) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : IntervalOne 8 :=
  at_32 (n:=8) (by decide +kernel) exact_price exact_guard
end
end Thomson.PackedShell.I08
#print axioms Thomson.PackedShell.I08.pair_bound

namespace Thomson.PackedShell.Stencil.IntervalPool
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000

def sSide9 : Finset (Fin 55) := (insert 8 (insert 6 (insert 4 sSide8)))
theorem hSide9 : Covers sSide9 := (extend (i:=8) I08.pair_bound
    (extend (i:=6) I06.pair_bound
    (extend (i:=4) I04.pair_bound
    hSide8)))
#print axioms hSide9
end
end Thomson.PackedShell.Stencil.IntervalPool
