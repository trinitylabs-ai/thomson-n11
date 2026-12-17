import ShellPhysicalKLHorizonInt
import ShellPhysicalKLRescale

/-! Use the same broad-domain arithmetic and chart transfer with any
positive integer h, corresponding to the horizon h/2^25. -/
namespace Thomson.PackedShell.Stencil.Horizon
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Convolution
noncomputable section
set_option maxHeartbeats 1600000
def H (h : ℕ) : ℝ := (h:ℝ) / 33554432
def factor (h : ℕ) : ℝ := (h:ℝ) / top
theorem positive {h : ℕ} (hh : 0 < h) : 0 < factor h :=
  div_pos (by exact_mod_cast hh) top_pos

theorem factor_radius (h : ℕ) : factor h * radius = H h := by
  norm_num [factor,radius,H,top,bot] <;> ring

theorem row_scale (h : ℕ) (s : Bool) (p : Row) (c u v : ℝ) :
    value c u v (scaledRow h s p) =
      value c u (if s then v*factor h else v) p * factor h^deg p := by
  have hd := top_pos.ne'
  by_cases hp : (p.d:ℝ) = 0
  · simp [value,scaledRow,hp]
  cases s <;> simp only [value,scaledRow,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Bool.false_eq_true,if_false,if_true,factor,div_pow] <;> field_simp <;> ring

theorem tree_scale {h : ℕ} (hh : 0 < h) (s : Bool) (t : Tree) (c u v : ℝ) (y : Fin 4 → ℝ) :
    treeValue c u v (fun i => y i / factor h) (lowerTree h s t) =
      treeValue c u (if s then v*factor h else v) y t := by
  induction t with
  | tip p =>
    have hf := (positive hh).ne'
    rw [lowerTree,treeValue,row_scale,treeValue]
    simp only [deg,scaledRow,pow_add,div_pow]
    field_simp
  | fork l r hl hr => rw [lowerTree,treeValue,treeValue,hl,hr]

theorem actual_jet (h : ℕ) (e : Entry) (y : Fin 4 → ℝ) :
    treeValue (cosine e) (sine e) (Real.sqrt 2 * factor h) y jet =
      dotMinorant e (H h) y - 1 := by
  rw [Short.drift_formula y jet _ _ _ (Real.sqrt 2),jet_formula,Short.drift_jet,
    dotMinorant,dotMinorant,← factor_radius]
  ring

theorem same_vector {h n : ℕ} {u : Bin} {t : Tree} {s : Bool} (e : Entry)
    (hh : 0 < h) (hn : n ≤ 8) (ht : good n u (lowerTree h s t) = true) :
    scales (vector e (lowerTree h s t)) (H h)
      (fun y => treeValue (cosine e) (sine e)
        (if s then Real.sqrt 2 * factor h else Real.sqrt 2) y t) := by
  intro y
  have hy : (fun i => y i / H h) = fun i => (y i / factor h) / radius := by
    funext i
    rw [← factor_radius,div_div]
  unfold vector valueVector
  rw [hy,tree_eval hn ht,tree_scale hh]

theorem source_short {h n : ℕ} {u : Bin} {t : Tree} (e : Entry)
    (hh : 0 < h) (hn : n ≤ 8) (ht : good n u (lowerTree h false t) = true) :
    scales (vector e (lowerTree h false t)) (H h) (Q e t) :=
  same_vector e hh hn ht

theorem jet_short {h : ℕ} {u : Bin} (e : Entry)
    (hh : 0 < h) (ht : good 8 u (lowerTree h true jet) = true) :
    scales (vector e (lowerTree h true jet)) (H h) (fun y => dotMinorant e (H h) y - 1) := by
  have he := same_vector e hh le_rfl ht
  intro y; simpa only [if_true,actual_jet] using he y

theorem check_price {h : ℕ} {e : Entry} {u : Bin} {b d : Bank} {f : Tree}
    {x y z : Ends} (hh : 0 < h)
    (he : KL.valid e) (hb : FitsBank b) (hd : FitsBank d)
    (hx : Convolution.valid x = true) (hy : Convolution.valid y = true) (hz : Convolution.valid z = true)
    (ha : squareLo x y = true) (hc : squareHi x y = true)
    (hp : lowPrice y z b = true) (hm : highPrice y z d = true)
    (hu : verified e u) (hs : replay 6 u x (lowerTree h false f))
    (hj : replay 8 u z (lowerTree h true jet)) :
    sourceInside e (H h) b d (Q e f) :=
  physical (certified hx) (certified hy) (certified hz) hb hd ha hc hp hm
    (inside he hu (by decide : 6 ≤ 8) (certified hx) hs)
    (inside he hu le_rfl (certified hz) hj)
    (tree_fits (by decide : 6 ≤ 8) hs.2.1 _)
    (tree_fits le_rfl hj.2.1 _)
    (source_short e hh (by decide : 6 ≤ 8) hs.2.1)
    (jet_short e hh hj.2.1)

theorem transfer {b d : Bank} {n : Fin 55} {f : Tree}
    {g h : ℕ} (hh : 0 < h) (hg : g ≤ 2^40)
    (hc : sourceInside (pick n) (H h) b d (Q (pick n) f)) (ht : boundedAt b d g)
    {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 1)
    (hcap : Cap (N11Shell.shellChart r v) (5668513/10000000))
    (hs : (1 + 2/10^12) * r^2 ≤ (H h)^2) :
    Q (pick n) f (project (pick n) (fun j => r*v j)) + (g:ℝ)/2^42 ≤
      Native.cost (dot (Archive.chart r v (pick n).i) (Archive.chart r v (pick n).j)) := by
  have he := (Archive.endpoint hv hr hu hcap).2.2.1 _ _
    (show (pick n).i < (pick n).j from (valid_pick n).1).ne
  have hy := projection_op (valid_pick n) (fun j => r * v j)
  rw [radial_sq hv] at hy
  rw [radial_pair (valid_pick n)] at he ⊢
  rw [show (g:ℝ)/2^42 = (g:ℝ) / 2^40 / 4 by ring]
  exact apply_guard (valid_pick n) (show 0 < H h by unfold H;positivity)
    (Nat.cast_nonneg _) (by exact_mod_cast hg) ht hc (hy.trans hs) he
end
end Thomson.PackedShell.Stencil.Horizon
#print axioms Thomson.PackedShell.Stencil.Horizon.check_price
#print axioms Thomson.PackedShell.Stencil.Horizon.transfer
