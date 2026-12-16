import CapPSDs
import BatchPairLocal3
import BatchPairKron
import BatchPairSmallPort
namespace Thomson.Radix
open Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6
open Collection Collection.B6 Thomson.DelaunayHandoff
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 15000

structure EdgeSigns : Prop where
  kernel : ∀ {p : Config} {m : ℝ} {e : Edge}, Support loose p m e → 0 ≤ price (DX p e) Collection.B6.kernel
  local4 : ∀ {p : Config} {m : ℝ} {e : Edge}, Support loose p m e → 0 ≤ price (DX p e) B6Arm.tetra
  other : ∀ {p : Config} {m : ℝ} {e : Edge}, Support loose p m e → 0 ≤ price (TX p e) B6Arm.young

theorem support6 (g : EdgeSigns) : Expanded := by
  intro p e m hs hc _ hm hlo hhi he hg hE
  have hp := support_wide hs hc hm hlo hhi he hg hE
  exact Collection.B6.project p e (Mixed.shared_zero hs hc e) (constant_zero p e)
    (chord_zero hs hc e) (Ideal.det_zero hs e) (g.kernel hp)
    (B6Arm.d_bound hp (g.local4 hp)) (B6Arm.t_bound hp (g.other hp))

namespace U7
structure Signs : Prop where
  harmonic : Nonneg DX kernel
  sites4 : Nonneg DX local4
  sos : Nonneg Y base
  gram : Nonneg Y triangle
  strengthened : Nonneg Y strong

theorem filled (h : Signs) : Blocks :=
  ⟨h.harmonic, fun t => Kron.Sites7.nonneg t, h.sites4, h.sos, fun t => Port.pos7 t, h.gram,
   h.strengthened, fun t => Rest.rest7 t, fun t => Rest.free7 t⟩
end U7

namespace U8
structure Signs : Prop where
  harmonic : Nonneg DX kernel
  sites4 : Nonneg DX local4
  sos : Nonneg Y base
  gram : Nonneg Y triangle
  strengthened : Nonneg Y strong

theorem filled (h : Signs) : Blocks :=
  ⟨h.harmonic, fun t => Kron.Sites8.nonneg t, h.sites4, h.sos, fun t => Port.pos8 t, h.gram,
   h.strengthened, fun t => Rest.rest8 t, fun t => Rest.free8 t⟩
end U8

namespace U9
structure Signs : Prop where
  harmonic : Nonneg DX kernel
  sites4 : Nonneg DX local4
  sos : Nonneg Y base
  gram : Nonneg Y triangle
  strengthened : Nonneg Y strong

theorem filled (h : Signs) : Blocks :=
  ⟨h.harmonic, fun t => Kron.Sites9.nonneg t, h.sites4, h.sos, fun t => Port.pos9 t, h.gram,
   h.strengthened, fun t => Rest.rest9 t, fun t => Rest.free9 t⟩
end U9

namespace U10
structure Signs : Prop where
  harmonic : Nonneg DX kernel
  sites4 : Nonneg DX local4
  sos : Nonneg Y base
  gram : Nonneg Y triangle
  strengthened : Nonneg Y strong

theorem filled (h : Signs) : Blocks :=
  ⟨h.harmonic, fun t => Kron.Sites10.nonneg t, h.sites4, h.sos, fun t => Port.pos10 t, h.gram,
   h.strengthened, fun t => Rest.rest10 t, fun t => Rest.free10 t⟩
end U10

namespace U11
structure Signs : Prop where
  harmonic : Nonneg DX kernel
  sites4 : Nonneg DX local4
  sos : Nonneg Y base
  gram : Nonneg Y triangle
  strengthened : Nonneg Y strong

theorem filled (h : Signs) : Blocks :=
  ⟨h.harmonic, fun t => Kron.Sites11.nonneg t, h.sites4, h.sos, fun t => Port.pos11 t, h.gram,
   h.strengthened, fun t => Rest.rest11 t, fun t => Rest.free11 t⟩
end U11

namespace U12
structure Signs : Prop where
  harmonic : Nonneg DX kernel
  sites4 : Nonneg DX local4
  sos : Nonneg Y base
  gram : Nonneg Y triangle
  strengthened : Nonneg Y strong

theorem filled (h : Signs) : Blocks :=
  ⟨h.harmonic, fun t => Kron.Sites12.nonneg t, h.sites4, h.sos, fun t => Port.pos12 t, h.gram,
   h.strengthened, fun t => Rest.rest12 t, fun t => Rest.free12 t⟩
end U12

theorem cap_of_signs (e : EdgeSigns) (b7 : U7.Signs) (b8 : U8.Signs) (b9 : U9.Signs) (b10 : U10.Signs) (b11 : U11.Signs) (b12 : U12.Signs) :
    CapChain.PhysicalPrices comparisonU :=
  assembleNonnegative (support6 e)
    (U7.filled b7) (U8.filled b8) (U9.filled b9) (U10.filled b10) (U11.filled b11) (U12.filled b12)
end
end Thomson.Radix
#print axioms Thomson.Radix.cap_of_signs
