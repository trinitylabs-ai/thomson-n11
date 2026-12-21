import MeshReuse

/- Coverage of a finite tree of real dot cuts. During reuse a permutation must
   preserve every incoming bound and the mesh. The tree contains no witnesses
   for the per-leaf energies or for the initial reduction of the parent box. -/
namespace Thomson.Graph18.Joined.CompactRoute
open Thomson.DelaunayHandoff ThreePhysicalGraphs FaceRelabel CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

structure Plane where
  i : Fin 11
  j : Fin 11
  n : ℤ
  d : ℕ
  deriving DecidableEq

def Plane.pose (e : Plane) (σ : Reuse.Pose) : Plane :=
  if σ e.i ≤ σ e.j then ⟨σ e.i,σ e.j,e.n,e.d⟩ else ⟨σ e.j,σ e.i,e.n,e.d⟩

noncomputable def Plane.atSite (e : Plane) (x : Configuration 11) : ℝ :=
  dot (x e.i) (x e.j) - (e.n : ℝ) / e.d

theorem Plane.moved (e : Plane) (σ : Reuse.Pose) (x : Configuration 11) :
    (e.pose σ).atSite x = e.atSite (x ∘ σ) := by
  unfold pose
  split
  · rfl
  · simp only [atSite, Function.comp_apply]
    rw [dot_comm' (x (σ e.j)) (x (σ e.i))]

abbrev Clause := Plane × Bool
abbrev Box := List Clause
def Sat (x : Configuration 11) (c : Clause) : Prop :=
  if c.2 then 0 ≤ c.1.atSite x else c.1.atSite x ≤ 0
def Inside (x : Configuration 11) (b : Box) : Prop := ∀ c ∈ b, Sat x c

theorem extendsBox {x : Configuration 11} {b : Box} {e : Plane}
    (hb : Inside x b) (he : e.atSite x ≤ 0) : Inside x ((e,false)::b) := by
  intro c hc
  rcases List.mem_cons.mp hc with r | r
  · subst c; exact he
  · exact hb c r

def permutes (b : Box) (σ : Reuse.Pose) : Bool :=
  b.all fun c => decide ((c.1.pose σ,c.2) ∈ b)

theorem movedBox {x : Configuration 11} {b : Box} {σ : Reuse.Pose}
    (hb : Inside x b) (hp : permutes b σ = true) : Inside (x ∘ σ) b := by
  intro c hc
  have hi : (c.1.pose σ,c.2) ∈ b := of_decide_eq_true
    (List.all_eq_true.mp (show b.all (fun c => decide ((c.1.pose σ,c.2) ∈ b)) = true from hp) c hc)
  have a := hb _ hi
  simpa only [Sat,Plane.moved] using a

inductive Plan where
  | tip (tag : ℕ)
  | branch (e : Plane) (poses : List Reuse.Pose) (l r : Plan)

def rightBox (b : Box) (e : Plane) (poses : List Reuse.Pose) : Box :=
  (e,true)::((poses.map fun σ => (e.pose σ,true)) ++ b)

def valid (fs : List Face) : Plan → Box → Bool
  | .tip _, _ => true
  | .branch e ps l r, b =>
    decide (e.i < e.j ∧ 0 < e.d) &&
    ps.all (fun σ => Reuse.check fs σ && permutes b σ) &&
    valid fs l ((e,false)::b) && valid fs r (rightBox b e ps)

def routes : Plan → Box → List (ℕ × Box)
  | .tip t, b => [(t,b)]
  | .branch e ps l r, b => routes l ((e,false)::b) ++ routes r (rightBox b e ps)

def Reaches (fs : List Face) (tr : Plan) (b : Box) (x : Configuration 11) : Prop :=
  ∃ u ∈ routes tr b, ∃ σ : Reuse.Pose, physical (x ∘ σ) fs ∧ Inside (x ∘ σ) u.2

theorem covers {fs : List Face} (tr : Plan) {b : Box} {x : Configuration 11}
    (ok : valid fs tr b = true) (hx : physical x fs) (hb : Inside x b) :
    Reaches fs tr b x := by
  induction tr generalizing b x with
  | tip t => exact ⟨(t,b),by simp [routes],Equiv.refl _,hx,hb⟩
  | branch e ps l r ih jh =>
    simp only [valid,Bool.and_eq_true] at ok
    rcases le_total (e.atSite x) 0 with h|h
    · obtain ⟨u,hu,tail⟩ := ih ok.1.2 hx (extendsBox hb h)
      exact ⟨u,by rw [routes]; exact List.mem_append_left _ hu,tail⟩
    by_cases all : ∀ σ ∈ ps, 0 ≤ (e.pose σ).atSite x
    · have a : Inside x (rightBox b e ps) := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl|hc
        · exact h
        rcases List.mem_append.mp hc with hc|hc
        · obtain ⟨σ,hσ,rfl⟩ := List.mem_map.mp hc
          exact all σ hσ
        · exact hb c hc
      obtain ⟨u,hu,tail⟩ := jh ok.2 hx a
      exact ⟨u,by rw [routes]; exact List.mem_append_right _ hu,tail⟩
    push Not at all
    obtain ⟨σ,hσ,h⟩ := all
    have hk : Reuse.check fs σ = true ∧ permutes b σ = true :=
      by simpa only [Bool.and_eq_true] using (List.all_eq_true.mp ok.1.1.2 σ hσ)
    have hm := physical_transport (Reuse.correspondence hk.1) hx
    rw [Plane.moved] at h
    obtain ⟨u,hu,τ,ht,ha⟩ := ih ok.1.2 hm (extendsBox (movedBox hb hk.2) h.le)
    exact ⟨u,by rw [routes];exact List.mem_append_left _ hu,τ.trans σ,ht,ha⟩

theorem register {g : ℕ} {fs : List Face} {tr : Plan}
    (link : ∀ t : Fin 1249, t.val = g → fs = faces t) (ok : valid fs tr [] = true)
    {p : Configuration 11} (hc : Registered.Cell g p) : Reaches fs tr [] p := by
  obtain ⟨t,ht,σ,hp⟩ := hc
  rw [← link t ht] at hp
  obtain ⟨u,hu,τ,hh,ha⟩ := covers tr ok hp (by simp [Inside])
  exact ⟨u,hu,τ.trans σ,hh,ha⟩

theorem discharge {fs : List Face} {tr : Plan} {p : Configuration 11}
    (hit : Reaches fs tr [] p)
    (paid : ∀ u ∈ routes tr [], ∀ x : Configuration 11, physical x fs →
      Inside x u.2 → comparisonU < energy x) : comparisonU < energy p := by
  obtain ⟨u,hu,σ,hp,ha⟩ := hit
  rw [← energy_reindex p σ]
  exact paid u hu _ hp ha
end Thomson.Graph18.Joined.CompactRoute
#print axioms Thomson.Graph18.Joined.CompactRoute.covers
#print axioms Thomson.Graph18.Joined.CompactRoute.register
#print axioms Thomson.Graph18.Joined.CompactRoute.discharge
