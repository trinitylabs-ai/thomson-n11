import ShellPhysicalKLStencil02
import ShellPhysicalKLStencilSeven
namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7400000
set_option maxRecDepth 12000
#time theorem homogeneous8 (e : Entry) (y : Fin 4 → ℝ) :
    treeValue (cosine e) (sine e) (Real.sqrt 2) y jet8 =
      deriv e y 8 / 40320 - 16 * Real.sqrt 2 * radius / 362880 * localNorm y ^ 4 := by
  unfold Domain.deriv
  rw [coeff8]
  norm_num [jet8,treeValue,value,normL,normR,localNorm,Fin.sum_univ_four] <;> ring
end
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.homogeneous8

/-! The first literal sextic Coulomb pair bound of the final shell. -/
namespace Thomson.PackedShell.Stencil
open Finset Convolution
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain
noncomputable section
set_option maxHeartbeats 1200000

theorem jet_formula (p : Entry) (y : Fin 4 → ℝ) :
    treeValue (cosine p) (sine p) (Real.sqrt 2) y jet = dotMinorant p radius y - 1 := by
  simp only [jet,treeValue,homogeneous0,homogeneous1,homogeneous2,homogeneous3,
    homogeneous4,homogeneous5,homogeneous6,homogeneous7,homogeneous8]
  norm_num [dotMinorant,PairDot.T,Finset.sum_range_succ,Nat.factorial] <;> ring

theorem radius_eq : radius = full := by norm_num [radius,top,bot,full]

def Q (e : Entry) (t : Tree) (y : Fin 4 → ℝ) :=
  treeValue (cosine e) (sine e) (Real.sqrt 2) y t

def vector (e : Entry) (t : Tree) :=
  valueVector (cosine e) (sine e) (Real.sqrt 2) t

theorem scaled_tree {e : Entry} {u : Bin} {n : ℕ} {t : Tree}
    (hn : n ≤ 8) (ht : good n u t = true) : scales (vector e t) full (Q e t) := by
  rw [← radius_eq]
  exact tree_eval hn ht _ _ _

theorem scaled_jet {e : Entry} {u : Bin} (ht : good 8 u jet = true) :
    scales (vector e jet) full (fun y => dotMinorant e full y - 1) := by
  have h : Q e jet = fun y => dotMinorant e full y - 1 := by
    funext y
    rw [Q,jet_formula,radius_eq]
  rw [← h]
  exact scaled_tree le_rfl ht

end
end Thomson.PackedShell.Stencil

namespace Thomson.PackedShell.P02
open Convolution Stencil
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 2000000

def pairPolynomial := Q (pick 2) source

theorem exact_price : sourceInside (pick 2) full P M pairPolynomial :=
  from_source (inside (valid_pick 2) exact_angles (by decide : 6 ≤ 8) (certified good_q) exact_source)
    (inside (valid_pick 2) exact_angles le_rfl (certified good_neg) exact_jet)
    (tree_fits (by decide : 6 ≤ 8) exact_source.2.1 _)
    (tree_fits le_rfl exact_jet.2.1 _)
    (scaled_tree (e:=pick 2) (by decide : 6 ≤ 8) exact_source.2.1)
    (scaled_jet (e:=pick 2) exact_jet.2.1)

theorem pair_bound {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    pairPolynomial (project (pick 2) (fun j => r*v j)) + (238647:ℝ)/2^42 ≤
      Native.cost (dot (Archive.chart r v (pick 2).i) (Archive.chart r v (pick 2).j)) :=
  price exact_price hv hr hu hc

end
end Thomson.PackedShell.P02
#print axioms Thomson.PackedShell.P02.exact_price
#print axioms Thomson.PackedShell.P02.pair_bound
