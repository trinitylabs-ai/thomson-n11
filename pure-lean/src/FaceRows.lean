import PriceFive
import Routes

/-! One function per shared face row. Only the exact physical image of the
three opposite dots is used. A bounding prism must still contain that image. -/
namespace Thomson.Price13.Rows
open Thomson.DelaunayHandoff ThreePhysicalGraphs Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section

def used : Finset ℕ := (chosen.flatMap (fun g => (chart g).faces.map Triangle.kind)).toFinset

theorem count : used.card = 46 := Mid.routingCount.2.2

def corner (a b c : ℝ) := arccos ((a-b*c)/(√(1-b^2)*√(1-c^2)))

def term (i code : ℕ) (a b c : ℝ) : Entry :=
  let e := rates.edges.getD code default
  let sign : ℝ := if e.rims = 1 then (if i = 0 then 1 else -1) else 0
  let base := (10:ℝ)^20
  { amount := unitScale * (1 / √(2-2*a)) / 2
    turn := 2 * base * (rates.alpha.getD i 0 : ℝ) * corner a b c
    bend := 2 * base * (e.beta : ℝ) * ((corner b c a + corner c a b - corner a b c)/2)
    transfer := 2 * base * sign * series e.transfer a
    legendre := base * series (globalRow rates e.a e.b) a
    spoke := base * radiusPrice rates e a }

def form (k : ℕ) (a b c : ℝ) : Entry :=
  let r := rates.faces.getD k default
  addThree (term r.a r.x a b c) (term r.b r.y b c a) (term r.c r.z c a b)

theorem gamma3 (x : Configuration 11) (i j k : ℕ) :
    gamma x i j k = corner (xy x j k) (xy x k i) (xy x i j) := by
  have h : xy x k i = xy x i k := Thomson.dot_comm _ _
  rw [h];rfl

theorem term3 (x : Configuration 11) (hs : OnUnitSphere x) (m : Chart)
    (i j k code : ℕ) :
    edgeValue rates m x i j k code =
    term (label m i) code (xy x j k) (xy x k i) (xy x i j) := by
  have h : sqDistance (x (node j)) (x (node k)) = 2-2*xy x j k :=
    sqDistance_eq_two_sub_dot (hs _) (hs _)
  simp only [edgeValue,gamma3,term,coulomb,h]

theorem form3 (x : Configuration 11) (hs : OnUnitSphere x) (g : ℕ) (hg : g ∈ chosen)
    (f : Triangle) (hf : f ∈ (chart g).faces) :
    faceValue rates (chart g) x f =
      form f.kind (xy x f.j f.k) (xy x f.k f.i) (xy x f.i f.j) := by
  have hi := incidence_all g hg
  simp only [incidence,Bool.and_eq_true] at hi
  have ht := List.all_eq_true.mp hi.1.1.2 f hf
  simp only [typed,Bool.and_eq_true,beq_iff_eq] at ht
  simp only [faceValue,form,term3 x hs,ht.1.1.2,ht.1.2,ht.2]

def image (k : ℕ) (a b c : ℝ) : Prop :=
  ∃ g ∈ chosen, ∃ f ∈ (chart g).faces, f.kind = k ∧
  ∃ x : Configuration 11, physical x ((chart g).faces.map asFace) ∧
    a = xy x f.j f.k ∧ b = xy x f.k f.i ∧ c = xy x f.i f.j

def support (k : ℕ) : Prop := ∀ a b c : ℝ, image k a b c →
  (charge (rates.faces.getD k default).target:ℝ) ≤ residual (form k a b c)

theorem applyRows (h : ∀ k ∈ used, support k) (g : ℕ) (hg : g ∈ chosen)
    (x : Configuration 11) (hp : physical x ((chart g).faces.map asFace))
    (f : Triangle) (hf : f ∈ (chart g).faces) :
    (faceCredit rates f:ℝ) ≤ residual (faceValue rates (chart g) x f) := by
  have kn : f.kind ∈ used :=
    List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f,hf,rfl⟩⟩)
  rw [form3 x hp.1 g hg f hf]
  exact h _ kn _ _ _ ⟨g,hg,f,hf,rfl,x,hp,rfl,rfl,rfl⟩
end
end Thomson.Price13.Rows
#print axioms Thomson.Price13.Rows.count
#print axioms Thomson.Price13.Rows.form3
#print axioms Thomson.Price13.Rows.applyRows
