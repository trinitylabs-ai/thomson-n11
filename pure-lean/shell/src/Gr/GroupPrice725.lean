import ChordBox725
import AllCharge725
namespace Thomson.Graph18.Joined.CorridorQ.ChordPrice
open Thomson.DelaunayHandoff ThreePhysicalGraphs Input725
set_option maxHeartbeats 18000000
set_option maxRecDepth 36000
set_option Elab.async false
noncomputable section

def checkBox : List Fact → List (ℤ × ℤ) → Bool
  | [], [] => true
  | a::b::fs, c::cs => tagged a b c.1 c.2 && checkBox fs cs
  | _,_ => false
theorem check_equiv (cs : List Laurent725.Pair) (fs : List Fact) :
    checkBox fs (cs.map Array725.spanOf) = fit fs cs := by
  induction cs generalizing fs with
  | nil => cases fs with
    | nil => rfl
    | cons a fs => cases fs <;> rfl
  | cons x cs ih =>
    cases fs with
    | nil => rfl
    | cons a fs =>
      cases fs with
      | nil => rfl
      | cons b fs => rw [List.map_cons,checkBox,ih fs,fit];rfl

def validate (k : Nat) : Bool :=
  checkBox (source k).domain (Array725.spans[k]?.getD [])
theorem boxes : (List.range 76).all validate = true := by decide +kernel
def demand := (List.range 76).flatMap (fun k => (source k).rows.map fun i => (k,i))
theorem layout : Array725.data.map Array725.request = demand := by
  rw [Array725.all_ok.1]
  decide +kernel

theorem member {k i : ℕ} (hk : k < 76) (hi : i ∈ (source k).rows) :
    ∃ r ∈ Array725.data, r.k = k ∧ r.i = i := by
  have hm : (k,i) ∈ Array725.data.map Array725.request := by
    rw [layout]
    exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,List.mem_map.mpr ⟨i,hi,rfl⟩⟩
  obtain ⟨r,hr,h⟩ := List.mem_map.mp hm
  exact ⟨r,hr,congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem every (k : ℕ) (hk : k < 76) (i : ℕ) (hi : i ∈ (source k).rows) :
    ∃ r ∈ Array725.data, r.k = k ∧ r.i = i ∧
      ∀ p, physical p Face725 → Supports p (source k).domain →
        (Thomson.Price725.payment (atEntry i) : ℝ) ≤
          ((atEntry i).const : ℝ) + paid p (source k).domain r.ps := by
  obtain ⟨r,hr,rk,ri⟩ := member hk hi
  have w := List.all_eq_true.mp boxes k (List.mem_range.mpr hk)
  have e := r.same
  rw [rk] at e
  rw [validate,e,Option.getD_some,check_equiv] at w
  have q := r.matched
  rw [ri] at q
  have v : r.ps.map Laurent725.Pair.given = (atEntry i).ps := by
    unfold atEntry
    cases m : Thomson.Price725.records[i]? with
    | none => simp [m] at q
    | some a =>
      simp only [m,Option.map_some,Option.some.injEq] at q
      exact q.symm
  exact ⟨r,hr,rk,ri,fun p hs hd => payment _ p hs.1 hd _ _ r.tested v w⟩
end
end Thomson.Graph18.Joined.CorridorQ.ChordPrice
#print axioms Thomson.Graph18.Joined.CorridorQ.ChordPrice.boxes
#print axioms Thomson.Graph18.Joined.CorridorQ.ChordPrice.layout
#print axioms Thomson.Graph18.Joined.CorridorQ.ChordPrice.every
