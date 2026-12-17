import ShellPhysicalKLMinorant
import ShellPhysicalKLInterval
import ShellPhysicalKLP02Glue

/-! A coefficientwise real interval statement, valid throughout the closed
signed cube. The final theorem isolates the remaining input obligation:
the 4D polynomial coefficients must agree with the actual scaled price. -/
namespace Thomson.PackedShell
open Finset
noncomputable section
set_option maxHeartbeats 1600000

def boundedAt (p q : Bank) (goal : ℝ) :=
  ∀ v, bounds p q v → ∀ x y z t : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → |t| ≤ 1 →
    goal ≤ poly v x y z t

theorem P02.exact_guard : boundedAt P02.P P02.M 238647 := by
  intro v h x y z t hx hy hz ht
  refine polynomial_guard h (fun f hf _ _ _ _ ha hb hc hd => ?_) hx hy hz ht
  exact P02.directed hf ha hb hc hd

open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove

def scaled (v : Tensor) (H : ℝ) (y : Fin 4 → ℝ) :=
  poly v (y 0 / H) (y 1 / H) (y 2 / H) (y 3 / H)

def sourceInside (p : Entry) (H : ℝ) (a b : Bank) (q : (Fin 4 → ℝ) → ℝ) :=
  ∃ v : Tensor, bounds a b v ∧ ∀ y,
    scaled v H y = 2^40 * (1 - 2*(1-dotMinorant p H y)*q y^2)

theorem apply_guard {p : Entry} (hp : KL.valid p) {H guard : ℝ} (hH : 0 < H)
    (hg : 0 ≤ guard) (hh : guard ≤ 2^40)
    {a b : Bank} {q : (Fin 4 → ℝ) → ℝ}
    (ok : boundedAt a b guard) (src : sourceInside p H a b q)
    {y : Fin 4 → ℝ} (hy : localNorm y ≤ H^2) (hc : pairDot p y ≤ 566898/1000000) :
    q y + guard / 2^40 / 4 ≤ Native.cost (pairDot p y) := by
  obtain ⟨v,hv,he⟩ := src
  have h (i : Fin 4) : |y i / H| ≤ 1 := by
    have hi := single_le_sum (s:=univ) (f:=fun i => y i^2) (fun j _ => sq_nonneg _) (mem_univ i)
    rw [abs_div,abs_of_pos hH,div_le_iff₀ hH,one_mul]
    exact le_of_sq_le_sq (by rw [sq_abs];exact hi.trans hy) hH.le
  refine pay hp hH.le hy (div_nonneg hg (by norm_num)) ((div_le_iff₀ (by norm_num)).mpr ?_) hc ?_
  · simpa using hh
  · rw [div_le_iff₀' (by norm_num),← he]
    exact ok _ hv _ _ _ _ (h 0) (h 1) (h 2) (h 3)

def full : ℝ := 24830281/33554432

theorem full_domain {p : Entry} (hp : KL.valid p) {v : Fin 19 → ℝ}
    (hv : lengthSq v = 1) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12) :
    localNorm (project p (fun j => r*v j)) ≤ full^2 := by
  refine (projection_op hp (fun j => r*v j)).trans ?_
  rw [radial_sq hv,full]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 2)
    (by norm_num : (0:ℝ) ≤ 1 + 2/10^12)).trans (by norm_num)

theorem P02.price {q : (Fin 4 → ℝ) → ℝ}
    (src : sourceInside (pick 2) full P02.P P02.M q)
    {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    q (project (pick 2) (fun j => r*v j)) + (238647:ℝ)/2^42 ≤
      Native.cost (dot (Archive.chart r v (pick 2).i) (Archive.chart r v (pick 2).j)) := by
  have he := (Archive.endpoint hv hr (hu.trans (by norm_num)) hc).2.2.1 _ _
    (show (pick 2).i < (pick 2).j from (valid_pick 2).1).ne
  rw [radial_pair (valid_pick 2)] at he ⊢
  rw [show (238647:ℝ)/2^42 = 238647 / 2^40 / 4 by norm_num]
  exact apply_guard (valid_pick 2) (by norm_num [full]) (by norm_num) (by norm_num)
    P02.exact_guard src (full_domain (valid_pick 2) hv hr hu) he

end
end Thomson.PackedShell
#print axioms Thomson.PackedShell.P02.exact_guard
#print axioms Thomson.PackedShell.P02.price
