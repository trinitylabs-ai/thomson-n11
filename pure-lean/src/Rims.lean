import Midpoint
import RimCap
namespace Thomson.Price13.Mid
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable StarBridge
open Thomson.Sectors Thomson.Frame3D Thomson.G260 Real
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000
def canonical (i j : Fin 11) := (min i j, max i j)

def link (fs : List Face) (c : Fin 11) :=
  (fs.filter (fun g => hasVertex g c)).map (fun g =>
    canonical (others g c).1 (others g c).2)
local instance triDecision (fs : List Face) (i j k : Fin 11) : Decidable (tri fs i j k) := by
  unfold tri
  infer_instance
def rim (fs : List Face) (i j : Fin 11) : Prop :=
  ∃ c : Fin 11, tri fs c i j ∧ ∃ d : Fin 11,
    tri fs c i d ∧ tri fs c j d ∧
    (link fs c).isPerm [canonical i j,canonical i d,canonical j d] = true
instance (fs : List Face) (i j : Fin 11) : Decidable (rim fs i j) := by
  unfold rim
  infer_instance
def mesh (fs : List Face) : Prop :=
  fs.Nodup ∧ ∀ f ∈ fs, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2
instance (fs : List Face) : Decidable (mesh fs) := by unfold mesh; infer_instance

variable {p : Configuration 11} {fs : List Face}
theorem rim_bound (hp : physical p fs) (hm : mesh fs) {i j : Fin 11} (h : rim fs i j) :
    dot (p i) (p j) ≤ 22/100 := by
  obtain ⟨c,h₁,d,h₂,h₃,per⟩ := h
  apply trivalent_dot hp h₁ h₂ h₃
  let w (e : Fin 11 × Fin 11) := ang p c e.1 e.2
  have wc (u v : Fin 11) : w (canonical u v) = ang p c u v := by
    rcases le_total u v with huv|hvu
    · simp [w,canonical,min_eq_left huv,max_eq_right huv]
    · simp only [w,canonical,min_eq_right hvu,max_eq_left hvu]
      exact ang_comm _ _ _ _
  have hw := ((List.isPerm_iff.mp per).map w).sum_eq
  have ht := Turn18.angle_sum_list hp hm.2 hm.1 c
  simp only [link,List.map_map,Function.comp_def,wc,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,←add_assoc] at hw
  exact hw.symm.trans ht

def wheels (fs : List Face) (i j : Fin 11) : Prop :=
  ∀ m, m ∈ neighbors fs i → m ∈ neighbors fs j → (rim fs i m ∨ rim fs j m)
instance (fs : List Face) (i j : Fin 11) : Decidable (wheels fs i j) := by
  unfold wheels; infer_instance
theorem via_rims (hp : physical p fs) (hm : mesh fs)
    (i j : Fin 11) (hij : i ≠ j) (hn : j ∉ neighbors fs i) (hw : wheels fs i j) :
    dot (p i) (p j) ≤ -2132737/10000000 := by
  have weak (u m : Fin 11) (hne : u ≠ m) (h : m ∉ neighbors fs u) :
      dot (p u) (p m) ≤ 22/100 := by
    have h' := nonneighbor_dot hp (5667263/10000000) (by norm_num) (by norm_num)
      (direct hp) u m hne h
    linarith only [h']
  have h3 : ∀ m, m ≠ i → m ≠ j → dot (p i) (p m) + dot (p j) (p m) ≤ 7867263/10000000 := by
    intro m hi hj
    have hlow : dot (p i) (p m) ≤ 22/100 ∨ dot (p j) (p m) ≤ 22/100 := by
      by_cases h1 : m ∈ neighbors fs i
      · by_cases h2 : m ∈ neighbors fs j
        · exact (hw m h1 h2).imp (rim_bound hp hm) (rim_bound hp hm)
        · exact Or.inr (weak j m hj.symm h2)
      · exact Or.inl (weak i m hi.symm h1)
    rcases hlow with h|h
    · linarith only [direct hp j m hj.symm,h]
    · linarith only [direct hp i m hi.symm,h]
  linarith only [expose hp i j hij hn (7867263/10000000) (by norm_num) h3]
end Thomson.Price13.Mid
#print axioms Thomson.Price13.Mid.via_rims
