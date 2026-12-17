import ShellPhysicalKLSeal09
import ShellPhysicalKLSeal31
import ShellPhysicalKLProfile
import ShellPhysicalKLP32Rows
import ShellPhysicalKLChecks32
import ShellPhysicalKLP44Rows
import ShellPhysicalKLChecks44
namespace Thomson.PackedShell.P32
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Sparse Convolution Stencil
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

theorem fitP : FitsBank P := foldAnd_ok boundedP
theorem fitM : FitsBank M := foldAnd_ok boundedM
theorem signs : ∀ f < 16, Profile.profile (signed P M f) (lanes f) = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15)
theorem guards : ∀ f < 16, Profile.good (lanes f) guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit scalar0) scalar1) scalar2) scalar3) scalar4) scalar5) scalar6) scalar7) scalar8) scalar9) scalar10) scalar11) scalar12) scalar13) scalar14) scalar15)

theorem exact_guard : boundedAt P M guard := by
  intro v hv x y z t hx hy hz ht
  exact polynomial_guard hv (fun f hf _ _ _ _ hx' hy' hz' ht' =>
    Profile.on_orthant (signed_fit fitP fitM f) (signs f hf) (guards f hf)
      hx' hy' hz' ht') hx hy hz ht

def pairPolynomial := Q (pick 32) source

theorem exact_price : sourceInside (pick 32) full P M pairPolynomial :=
  of_source (valid_pick 32) fitP fitM good_q good_sq good_neg sq_low sq_high
    price_low price_high exact_angles exact_source exact_jet
    (scaled_tree (e:=pick 32) (by decide : 6 ≤ 8) exact_source.2.1)
    (scaled_jet (e:=pick 32) exact_jet.2.1)

theorem pair_bound {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    pairPolynomial (project (pick 32) (fun j => r*v j)) + (guard:ℝ)/2^42 ≤
      Native.cost (dot (Archive.chart r v (pick 32).i) (Archive.chart r v (pick 32).j)) :=
  broad (n:=32) (f:=source) (g:=guard) (by decide +kernel) exact_price exact_guard hv hr hu hc
end
end Thomson.PackedShell.P32
#print axioms Thomson.PackedShell.P32.exact_guard
#print axioms Thomson.PackedShell.P32.exact_price
#print axioms Thomson.PackedShell.P32.pair_bound
namespace Thomson.PackedShell.P44
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Sparse Convolution Stencil
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

theorem fitP : FitsBank P := foldAnd_ok boundedP
theorem fitM : FitsBank M := foldAnd_ok boundedM
theorem signs : ∀ f < 16, Profile.profile (signed P M f) (lanes f) = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15)
theorem guards : ∀ f < 16, Profile.good (lanes f) guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit scalar0) scalar1) scalar2) scalar3) scalar4) scalar5) scalar6) scalar7) scalar8) scalar9) scalar10) scalar11) scalar12) scalar13) scalar14) scalar15)

theorem exact_guard : boundedAt P M guard := by
  intro v hv x y z t hx hy hz ht
  exact polynomial_guard hv (fun f hf _ _ _ _ hx' hy' hz' ht' =>
    Profile.on_orthant (signed_fit fitP fitM f) (signs f hf) (guards f hf)
      hx' hy' hz' ht') hx hy hz ht

def pairPolynomial := Q (pick 44) source

theorem exact_price : sourceInside (pick 44) full P M pairPolynomial :=
  of_source (valid_pick 44) fitP fitM good_q good_sq good_neg sq_low sq_high
    price_low price_high exact_angles exact_source exact_jet
    (scaled_tree (e:=pick 44) (by decide : 6 ≤ 8) exact_source.2.1)
    (scaled_jet (e:=pick 44) exact_jet.2.1)

theorem pair_bound {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    pairPolynomial (project (pick 44) (fun j => r*v j)) + (guard:ℝ)/2^42 ≤
      Native.cost (dot (Archive.chart r v (pick 44).i) (Archive.chart r v (pick 44).j)) :=
  broad (n:=44) (f:=source) (g:=guard) (by decide +kernel) exact_price exact_guard hv hr hu hc
end
end Thomson.PackedShell.P44
#print axioms Thomson.PackedShell.P44.exact_guard
#print axioms Thomson.PackedShell.P44.exact_price
#print axioms Thomson.PackedShell.P44.pair_bound

namespace Thomson.PackedShell.Cover
open Finset
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 1800000

def covered : Finset (Fin 55) := {2,9,31,32,44}
def term (v : Fin 19 → ℝ) (r : ℝ) (i : Fin 55) :=
  Native.cost (dot (Archive.chart r v (pick i).i) (Archive.chart r v (pick i).j))
def coupon (v : Fin 19 → ℝ) (r : ℝ) (i : Fin 55) :=
  let y := project (pick i) (fun j => r*v j)
  if i = 2 then P02.pairPolynomial y + (238647:ℝ)/2^42
  else if i = 9 then P09.pairPolynomial y + (P09.guard:ℝ)/2^42
  else if i = 31 then P31.pairPolynomial y + (P31.guard:ℝ)/2^42
  else if i = 32 then P32.pairPolynomial y + (P32.guard:ℝ)/2^42
  else P44.pairPolynomial y + (P44.guard:ℝ)/2^42

theorem each {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    ∀ i ∈ covered, coupon v r i ≤ term v r i := by
  intro i hi
  simp only [covered,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact P02.pair_bound hv hr hu hc
  · exact P09.pair_bound hv hr hu hc
  · exact P31.pair_bound hv hr hu hc
  · exact P32.pair_bound hv hr hu hc
  · exact P44.pair_bound hv hr hu hc

theorem physical {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    (∑ i ∈ covered, coupon v r i) + (∑ i ∈ coveredᶜ, term v r i) ≤
      energy (N11Shell.shellChart r v) + 33/10^11 := by
  refine (add_le_add (sum_le_sum (each hv hr hu hc)) (le_refl _)).trans ?_
  rw [sum_add_sum_compl]
  exact price_transfer hv hr (hu.trans (by norm_num)) hc (fun i => by
    rw [term,radial_pair (valid_pick i)])
end
end Thomson.PackedShell.Cover
#print axioms Thomson.PackedShell.Cover.each
#print axioms Thomson.PackedShell.Cover.physical
