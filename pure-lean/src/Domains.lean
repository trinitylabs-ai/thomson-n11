import Wide
import Deg78.Core7
namespace Thomson.Price13
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 0
set_option maxRecDepth 15000

def outsideFaces (m : Chart) : Prop := ∀ e ∈ m.others, node e.u ≠ node e.v ∧
  node e.v ∉ neighbors (m.faces.map asFace) (node e.u)

instance (m : Chart) : Decidable (outsideFaces m) := by unfold outsideFaces; infer_instance
theorem outside_all (g : ℕ) (hg : g ∈ chosen) : outsideFaces (chart g) := by
  simp only [chosen,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def extra (m : Chart) := m.others.filter fun e => decide (e.kind ∈ Poly.narrow)
theorem incidence_count :
    (chosen.map (fun g => (chart g).others.length)).sum = 364 ∧
    (chosen.map (fun g => (extra (chart g)).length)).sum = 35 ∧
    (List.range 97 |>.filter fun i => decide (i ∈ Poly.narrow)).length = 8 := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem standard_other (g : ℕ) (hg : g ∈ chosen) (x : Configuration 11)
    (hp : physical x ((chart g).faces.map asFace)) {e : Side} (he : e ∈ (chart g).others) :
    -(Poly.den:ℝ) ≤ (Poly.den:ℝ)*xy x e.u e.v ∧ (Poly.den:ℝ)*xy x e.u e.v ≤ 1334526 := by
  have cap (i j : Fin 11) (hne : i ≠ j) : dot (x i) (x j) ≤ 5667263/10000000 := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact hp.2.2.2.2.2.1 i j h
    · rw [Thomson.dot_comm]; exact hp.2.2.2.2.2.1 j i h
  obtain ⟨h₁,h₂⟩ := outside_all g hg e he
  have hm := StarBridge.nonneighbor_dot hp (5667263/10000000) (by norm_num) (by norm_num)
    cap _ _ h₁ h₂
  have hl := (dot_bounds (hp.1 (node e.u)) (hp.1 (node e.v))).1
  norm_num [Poly.den,xy]
  constructor <;> linarith only [hm,hl]
end Thomson.Price13
#print axioms Thomson.Price13.outside_all
#print axioms Thomson.Price13.incidence_count
#print axioms Thomson.Price13.standard_other
