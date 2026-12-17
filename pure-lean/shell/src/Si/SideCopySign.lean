import BatchShellPhysical

/- The 5 intervals share the same 4 pose indices. This lemma is valid for
arbitrary (even rounded) linear factors d and any nonnegative weight. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Literal.SideCopy
open Thomson.Frame33 Thomson.Frame33.PoseData
noncomputable section
set_option maxHeartbeats 1800000

def slot (k : Fin 5) (j : Fin 4) : Fin 20 := ⟨4*k.val+j.val, by omega⟩
theorem wherePose (k : Fin 5) (j : Fin 4) :
    tightIdx (slot k j) = (⟨j.val, by omega⟩ : Fin 8) := by
  apply Fin.ext
  simp only [tightIdx,slot]
  omega
theorem whereEdge (k : Fin 5) (j : Fin 4) :
    tightEdge (slot k j) = RootCover.grid 50 16 k.val := by
  have h : tightLo (slot k j) = 32 + 2*k.val := by
    simp only [tightLo,slot]
    omega
  rw [tightEdge,h,RootCover.grid]
  push_cast
  ring

abbrev Dir := Fin 19 → ℝ
def lin (a v : Dir) := ∑ i, a i * v i
def offset (k : Fin 5) (j : Fin 4) (v : Dir) :=
  lin (vec (pose ⟨j.val,by omega⟩)) v - tightThreshold (slot k j)

theorem nonpos {r : ℝ} {v : Dir} (hc : Cone r v) (k : Fin 5)
    (hl : RootCover.grid 50 16 k.val ≤ r)
    (hr : r ≤ RootCover.grid 50 16 (k.val+1)) (j : Fin 4) :
    offset k j v ≤ 0 := by
  have h : r ≤ 21/50 := by
    have hh : (k.val:ℝ) ≤ 4 := by exact_mod_cast (show k.val ≤ 4 by omega)
    unfold RootCover.grid at hr
    push_cast at hr
    linarith only [hh,hr]
  have h1 := hc.early (slot k j) (by rw [whereEdge]; exact hl) h
  rw [wherePose] at h1
  exact sub_nonpos.mpr h1

def signed (k : Fin 5) (d : Fin 4 → Dir) (a b w : ℝ) (v : Dir) :=
  ∑ j : Fin 4, w * ((lin (d j) v - a) * (lin (d j) v - b))^2 * offset k j v

theorem signed_nonpos {r : ℝ} {v : Dir} (hc : Cone r v) (k : Fin 5)
    (hl : RootCover.grid 50 16 k.val ≤ r)
    (hr : r ≤ RootCover.grid 50 16 (k.val+1))
    (d : Fin 4 → Dir) (a b : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    signed k d a b w v ≤ 0 := by
  exact Finset.sum_nonpos fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw (sq_nonneg _)) (nonpos hc k hl hr j)

theorem remove_signed {r : ℝ} {v : Dir} (hc : Cone r v) (k : Fin 5)
    (hl : RootCover.grid 50 16 k.val ≤ r)
    (hr : r ≤ RootCover.grid 50 16 (k.val+1))
    (d : Fin 4 → Dir) (a b : ℝ) {w : ℝ} (hw : 0 ≤ w) {L p : ℝ}
    (hp : L ≤ p + signed k d a b w v) : L ≤ p :=
  hp.trans (add_le_of_nonpos_right (signed_nonpos hc k hl hr d a b hw))
#print axioms remove_signed
end
end Thomson.DelaunayHandoff.ShellPhysical.Literal.SideCopy
