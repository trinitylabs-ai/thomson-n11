import R7Pack0
import R7Pack4
import R7Pack8
import R7PaidTail
import CapCeil.CapW7Chk
import FoldKernel
import CapCeil.CapW7TableWT
import CapCeil.CapW7TableUni
namespace Thomson.CapW7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async true
local notation "ctx" => (Fold.Env.mk sc nt (max sc.maxd (2*sc.h)) W S_uni D_w D_row savedch saveduni savedwt savedsw)

theorem complete : Fold.ticket ctx specBlks [totals] :=
  Fold.compactRows (Fold.combine (Fold.combine (Fold.combine bundle0 (Fold.combine bundle10 bundle14)) (Fold.combine bundle18 (Fold.combine bundle24 bundle28))) (Fold.combine (Fold.combine bundle32 (Fold.combine bundle37 bundle41)) (Fold.combine bundle44 (Fold.combine bundle52 bundle61)))) (by decide +kernel)
theorem cert_ok : check cert = true :=
  W05Span.finishFold sc3 nt W D_w S_tb S_w S_ch S_uni D_row D_lim S_W specBlks specNNs cert rfl
    all_blks_ok all_nn_ok gotGuard gotUni gotWT complete gotNN gotTail
end Thomson.CapW7
