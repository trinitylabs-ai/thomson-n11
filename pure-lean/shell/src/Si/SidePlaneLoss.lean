import ShellPhysicalKLGeometry

namespace Thomson.DelaunayHandoff.ShellPhysical.Domain
open Finset Frame33 Frame33.KL Transfer
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

def costPlane (p : Entry) (c y : Fin 4 → ℝ) : ℝ :=
  ∑ a, (2 * y a - c a) * (∑ b, K p a b * c b)

theorem completion_identity {p : Entry} (hp : KL.valid p)
    (c : Fin 4 → ℝ) (x : Fin 19 → ℝ) :
    costPlane p c (project p x) + lengthSq (fun i => x i - complete p c i) = lengthSq x := by
  simp only [lengthSq, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, norm_complete hp]
  have h : (∑ i, 2*x i*complete p c i) =
      2*(∑ a, project p x a * (∑ b, K p a b*c b)) := by
    rw [← inner_cost p c x, Finset.mul_sum]
    exact sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [h]
  unfold costPlane price
  simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum]
  ring

def displacement (p : Entry) (c : Fin 4 → ℝ) (x : Fin 19 → ℝ) (i : Fin 11) : ℝ :=
  angle (Archive.chart 1 x i) (completed p c i)

theorem angled_plane {p : Entry} (hp : KL.valid p)
    (c : Fin 4 → ℝ) (x : Fin 19 → ℝ) (hx : lengthSq x ≤ 1)
    (hc : ∀ i, speed (Archive.tangent (complete p c) i) ≤ 2) :
    costPlane p c (project p x) + lambda * (∑ i, displacement p c x i ^ 2) ≤ lengthSq x := by
  let y := fun j => x j - complete p c j
  have hi (i : Fin 11) : displacement p c x i ^ 2 ≤ ∑ k, Archive.tangent y i k ^ 2 := by
    have h := angle_chart x (complete p c) i (speed_bound hx i) (hc i)
    simpa only [displacement,completed,y,Archive.tangent,mul_sub,Finset.sum_sub_distrib] using h
  have ht := (Finset.sum_le_sum (s:=univ) fun i _ => hi i).trans (archive_op y)
  have hn : 0 ≤ lengthSq y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh : costPlane p c (project p x) + lengthSq y = lengthSq x :=
    completion_identity hp c x
  unfold lambda
  linarith only [ht,hn,hh]

theorem four_lost {m : Fin 11 → ℝ} {a b c d : Fin 11}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h1 : r ≤ m a + m b) (h2 : s ≤ m c + m d) :
    (r^2+s^2)/2 ≤ ∑ i, m i ^ 2 := by
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => m i ^ 2)
    (Finset.subset_univ ({a,b,c,d} : Finset (Fin 11)))
    (fun _ _ _ => sq_nonneg _)
  simp [hab,hac,had,hbc,hbd,hcd] at hh
  linarith only [hh, pow_le_pow_left₀ hr h1 2, pow_le_pow_left₀ hs h2 2,
    sq_nonneg (m a-m b),sq_nonneg (m c-m d)]
end
end Thomson.DelaunayHandoff.ShellPhysical.Domain
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.angled_plane
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.four_lost
