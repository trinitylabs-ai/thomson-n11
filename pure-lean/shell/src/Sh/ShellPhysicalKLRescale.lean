import ShellPhysicalKLRescaleInt
import ShellPhysicalKLSparseCore

/-! Preserve the physical polynomial while narrowing the projected box
from 24830281/33554432 to 24159193/33554432. For the Taylor expression
only, adjust the radius multiplying the eighth-order norm remainder. -/
namespace Thomson.PackedShell.Stencil.Short
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Convolution
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000
def horizon : ℝ := 24159193 / 33554432
def factor : ℝ := (numScale:ℝ) / denScale
theorem positive : 0 < factor := by norm_num [factor,numScale,denScale]
theorem factor_radius : factor * radius = horizon := by
  norm_num [factor,numScale,denScale,radius,top,bot,horizon]

theorem row_scale (s : Bool) (p : Row) (c u v : ℝ) :
    value c u v (scaledRow s p) =
      value c u (if s then v*factor else v) p * factor^deg p := by
  have hd : (denScale:ℝ) ≠ 0 := by norm_num [denScale]
  by_cases hp : (p.d:ℝ) = 0
  · simp [value,scaledRow,hp]
  cases s <;> simp only [value,scaledRow,Int.cast_mul,Int.cast_pow,
    Bool.false_eq_true,if_false,if_true,factor,div_pow] <;> field_simp <;> ring

theorem tree_scale (s : Bool) (t : Tree) (c u v : ℝ) (y : Fin 4 → ℝ) :
    treeValue c u v (fun i => y i / factor) (lowerTree s t) =
      treeValue c u (if s then v*factor else v) y t := by
  induction t with
  | tip p =>
    have hf := positive.ne'
    rw [lowerTree,treeValue,row_scale,treeValue]
    simp only [deg,scaledRow,pow_add,div_pow]
    field_simp
  | fork l r hl hr => rw [lowerTree,treeValue,treeValue,hl,hr]

def drift (y : Fin 4 → ℝ) : Tree → ℝ
  | .tip p => ((p.r:ℝ)/p.d) * (y 0 ^ p.i * y 1 ^ p.j * y 2 ^ p.k * y 3 ^ p.l)
  | .fork l r => drift y l + drift y r

theorem drift_formula (y : Fin 4 → ℝ) (t : Tree) (c s v w : ℝ) :
    treeValue c s v y t = treeValue c s w y t + (v-w)*radius*drift y t := by
  induction t with
  | tip p => rw [treeValue,treeValue,drift,value,value]; ring
  | fork l r hl hr => rw [treeValue,treeValue,drift,hl,hr,mul_add]; ring

#time theorem drift_jet (y : Fin 4 → ℝ) :
    drift y jet = -16/362880 * localNorm y^4 := by
  norm_num [drift,jet,jet0,jet1,jet2,jet3,jet4,jet5,jet6,jet7,jet8,
    localNorm,Fin.sum_univ_four] <;> ring

theorem actual_jet (e : Entry) (y : Fin 4 → ℝ) :
    treeValue (cosine e) (sine e) (Real.sqrt 2*factor) y jet =
      dotMinorant e horizon y - 1 := by
  rw [drift_formula y jet _ _ _ (Real.sqrt 2),jet_formula,drift_jet,
    dotMinorant,dotMinorant,← factor_radius]
  ring

theorem same_vector {n : ℕ} {u : Bin} {t : Tree} {s : Bool} (e : Entry)
    (hn : n ≤ 8) (ht : good n u (lowerTree s t) = true) :
    scales (vector e (lowerTree s t)) horizon
      (fun y => treeValue (cosine e) (sine e) (if s then Real.sqrt 2*factor else Real.sqrt 2) y t) := by
  intro y
  have hy : (fun i => y i / horizon) = fun i => (y i / factor) / radius := by
    funext i
    rw [← factor_radius,div_div]
  unfold vector valueVector
  rw [hy,tree_eval hn ht,tree_scale]

theorem source_short {u : Bin} {n : ℕ} {t : Tree} (e : Entry)
    (hn : n ≤ 8) (ht : good n u (lowerTree false t) = true) :
    scales (vector e (lowerTree false t)) horizon (Q e t) :=
  same_vector e hn ht

theorem jet_short {u : Bin} (e : Entry)
    (ht : good 8 u (lowerTree true jet) = true) :
    scales (vector e (lowerTree true jet)) horizon (fun y => dotMinorant e horizon y - 1) := by
  have he := same_vector e le_rfl ht
  intro y; simpa only [if_true,actual_jet] using he y

theorem narrow_price {e : Entry} {u : Bin} {b d : Bank} {f : Tree}
    {x y z : Ends}
    (he : KL.valid e) (hb : FitsBank b) (hd : FitsBank d)
    (hx : Convolution.valid x = true) (hy : Convolution.valid y = true) (hz : Convolution.valid z = true)
    (ha : squareLo x y = true) (hc : squareHi x y = true)
    (hp : lowPrice y z b = true) (hm : highPrice y z d = true)
    (hu : verified e u) (hs : replay 6 u x (lowerTree false f))
    (hj : replay 8 u z (lowerTree true jet)) :
    sourceInside e horizon b d (Q e f) :=
  physical (certified hx) (certified hy) (certified hz) hb hd ha hc hp hm
    (inside he hu (by decide : 6 ≤ 8) (certified hx) hs)
    (inside he hu le_rfl (certified hz) hj)
    (tree_fits (by decide : 6 ≤ 8) hs.2.1 _)
    (tree_fits le_rfl hj.2.1 _)
    (source_short e (by decide : 6 ≤ 8) hs.2.1)
    (jet_short e hj.2.1)

end
end Thomson.PackedShell.Stencil.Short
#print axioms Thomson.PackedShell.Stencil.Short.narrow_price
