import Bounds725
import Num725
/- Typed objectives. Each physical bound has to be supplied on the actual
   input box. The price table alone proves none of the physical bounds. -/
namespace Thomson.Graph18.Joined.CorridorQ
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open CompactRoute
open Thomson.Price725
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000

abbrev Face725 := Archived725.mesh
abbrev rho725 := Archived725.p1
def mirror (f : Bool) : Reuse.Pose := if f then rho725 else Equiv.refl _
theorem permitted (f : Bool) : Reuse.check Face725 (mirror f) = true := by
  cases f <;> decide +kernel
def pose (f : Bool) (a : Fact) : Fact :=
  let b := mirror f a.i
  let c := mirror f a.j
  if b ≤ c then ⟨b,c,a.dir,a.n⟩ else ⟨c,b,a.dir,a.n⟩
theorem holds_move (p : Configuration 11) (f : Bool) (a : Fact) :
    Holds p (pose f a) ↔ Holds (p ∘ mirror f) a := by
  simp only [pose]
  split
  · rfl
  · simp only [Holds,Function.comp_apply]
    rw [Thomson.dot_comm (p (mirror f a.j)) (p (mirror f a.i))]

def atEntry (i : ℕ) : Thomson.Price725.Row := records[i]?.getD ⟨9,0,0,0,[],0⟩
theorem known {i : ℕ} (h : i < 402) : ok (atEntry i) = true := by
  have hi : i < records.length := by rw [Thomson.Price725.counts.1]; exact h
  simp only [atEntry,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.all_eq_true.mp Thomson.Price725.paid _ (List.getElem_mem hi)

def site (i : ℕ) : Fin 11 := ⟨i%11,Nat.mod_lt _ (by decide)⟩
def direction (r : Thomson.Price725.Row) : ℤ := if r.role = 2 then 1 else -1
def impossible : Fact := ⟨0,0,0,1⟩
def result (r : Thomson.Price725.Row) : Fact :=
  if r.role < 2 then impossible
  else ⟨site r.i, site r.j, direction r, r.bound * 4722366482869645213696⟩

noncomputable def objective (r : Thomson.Price725.Row) (p : Configuration 11) : ℝ :=
  if r.role = 0 then energy p else if r.role = 1 then 0
  else (direction r:ℝ) * dot (p (site r.i)) (p (site r.j))
def Supports (x : Configuration 11) (fs : List Fact) : Prop :=
  ∀ v ∈ fs, Holds x v
structure Packet where
  domain : List Fact
  rows : List ℕ

def RealPrices (d : Packet) : Prop :=
  ∀ x : Configuration 11, physical x Face725 → energy x ≤ comparisonU →
    Supports x d.domain → ∀ i ∈ d.rows,
    (payment (atEntry i):ℝ) ≤ (Thomson.Price725.unit:ℝ) * objective (atEntry i) x

theorem price_ok {p : Configuration 11} (he : energy p ≤ comparisonU)
    (r : Thomson.Price725.Row) (ho : ok r = true)
    (h : (payment r:ℝ) ≤ (Thomson.Price725.unit:ℝ) * objective r p) :
    Holds p (result r) := by
  have base : r.bound ≤ payment r :=
    (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ho).1 : r.ps.length = 55 ∧ r.bound ≤ payment r).2
  have b := le_trans (show (r.bound:ℝ) ≤ payment r by exact_mod_cast base) h
  unfold result
  split
  · rename_i ht
    exfalso
    have rh : r.role = 0 ∨ r.role = 1 := by omega
    rcases rh with l|l
    · have hu : Thomson.Price725.upper < r.bound := by simpa [ok,l] using (Bool.and_eq_true _ _ |>.mp ho).2
      have hh : (40596450508190617000:ℝ) < r.bound := by norm_num [Thomson.Price725.upper] at hu; exact_mod_cast hu
      simp only [objective,l,ite_true] at b
      norm_num [Thomson.Price725.unit,comparisonU] at b he
      linarith only [b,hh,he]
    · have hu : 0 < r.bound := by simpa [ok,l] using (Bool.and_eq_true _ _ |>.mp ho).2
      simp [objective,l] at b
      exact not_lt_of_ge b hu
  · rename_i ht
    have h0 : r.role ≠ 0 := by omega
    have h1 : r.role ≠ 1 := by omega
    simp only [objective,if_neg h0,if_neg h1] at b
    unfold Holds
    norm_num [scaleN,Thomson.Price725.unit] at b ⊢
    linarith only [b]

def produces (d : Packet) (f : Bool) := d.rows.map fun i => pose f (result (atEntry i))
theorem charge (d : Packet) (f : Bool)
    (hi : d.rows.all (fun i => decide (i < 402)) = true)
    (h : RealPrices d) {x : Configuration 11} (hp : physical x Face725)
    (he : energy x ≤ comparisonU) (hx : Supports x (d.domain.map (pose f))) :
    Supports x (produces d f) := by
  have pm : physical (x ∘ mirror f) Face725 :=
    FaceRelabel.physical_transport (Reuse.correspondence (permitted f)) hp
  have em : energy (x ∘ mirror f) ≤ comparisonU := by
    rw [energy_reindex]
    exact he
  have hd : Supports (x ∘ mirror f) d.domain := by
    intro v hv
    exact (holds_move _ _ _).mp (hx _ (List.mem_map.mpr ⟨v,hv,rfl⟩))
  intro v hv
  obtain ⟨i,hmem,rfl⟩ := List.mem_map.mp hv
  apply (holds_move _ _ _).mpr
  exact price_ok em _ (known (of_decide_eq_true (List.all_eq_true.mp hi _ hmem))) (h _ pm em hd _ hmem)

theorem impossible_out (x : Configuration 11) (h : Holds x impossible) : False := by
  norm_num [Holds,impossible] at h
end Thomson.Graph18.Joined.CorridorQ
#print axioms Thomson.Graph18.Joined.CorridorQ.permitted
#print axioms Thomson.Graph18.Joined.CorridorQ.known
#print axioms Thomson.Graph18.Joined.CorridorQ.price_ok
#print axioms Thomson.Graph18.Joined.CorridorQ.charge
