import GraphStarDegrees
import BatchPairProj
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Graph18 CorridorQ
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
open Thomson.Label725
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false


namespace Trio
open Thomson.Radix.Four
/-- The two integer encodings agree on the same ordered average. -/
theorem common (p : Config) (a b c : ℕ) (h : a+b+c ≤ 16) :
    sample p (tag24 a b c) = Thomson.Radix.Mixed.arg p (Mixed.tag a b c) := by
  have general (i j k : ℕ) (hj : j ≤ 12) (hk : k ≤ 16) :
      sample p ((13*i+j)*25+k) = Mixed.arg p (34+(i*17+j)*17+k) := by
    rw [Mixed.arg_pack p i j k (by omega) hk]
    simp only [sample,tr24, show ((13*i+j)*25+k)/325 = i by omega,
      show ((13*i+j)*25+k)/25%13 = j by omega, show ((13*i+j)*25+k)%25 = k by omega]
  unfold tag24 Mixed.tag Mixed.asc
  split_ifs <;> apply general <;> omega

def recordT (v : Series) := v.map fun a => (tag24 a.1.1 a.1.2.1 a.1.2.2,a.2)

theorem readT (p : Config) (v : Series) (h : small v 16) :
    Thomson.Radix.value (sample p) (recordT v) = Thomson.Radix.value (Mixed.arg p) (record v) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have ht := h a (List.mem_cons_self ..)
    have rest : small v 16 := fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [recordT, record, List.map_cons, Thomson.Radix.value, common p _ _ _ ht]
    exact congrArg (_ + ·) (ih rest)

def cellT (i j k : ℕ) := onePass (recordT (both (Global.fam i) (get i) j k))

theorem cellTCol {p : Config} (hp : physical p Face725) (i : ℕ) (hi : i ∈ indices) :
    Columns (fun j k => Thomson.Radix.value (sample p) (cellT i j k)) := by
  apply (cellCol hp i hi).transport
  intro j k
  rw [cellT,one_val,readT]
  · rfl
  · intro t ht
    exact le_trans (prodBound (maxCost (Global.fam i))
      (prodBound (getBound hi j) (getBound hi k)) t ht) (fits i hi)

def coneT (i : ℕ) (b : GlobalGram.Block) (num den : ℕ) :=
  contract (readGlobal b) (cellT i) num (32000000*den)

theorem sosT {p : Config} (hp : physical p Face725) (i : ℕ) (hi : i ∈ indices)
    (b : GlobalGram.Block) (h : GlobalGram.check b = true) (num den : ℕ) :
    0 ≤ Thomson.Radix.Collection.price (sample p) (coneT i b num den) :=
  contracted _ _ _ _ _ (certGlobal h) (cellTCol hp i hi)

end Trio
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Trio.sosT
