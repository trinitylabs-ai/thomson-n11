import GraphStarGeometry
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725 Concrete725
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false

open Thomson.Label725

def faceBasis (f k i : ℕ) : Word :=
  let a := pairCode (face f).1 (face f).2.1
  let b := pairCode (face f).1 (face f).2.2
  let c := pairCode (face f).2.1 (face f).2.2
  if k = 3 then ([[],[c],[c,c],[b],[b,c],[b,b],[a],[a,c],[a,b],[a,a]] : List Word)[i]?.getD []
  else ([[],[a],[b],[c]] : List Word)[i]?.getD []

def boxB (d : Packet) (f k : ℕ) :=
  let e := triple (face f) k
  pairWord d e.1 e.2 (if k = 3 then .unit else .both)
def faceV (d : Packet) (f k i j : ℕ) :=
  post (pref (faceBasis f k i ++ faceBasis f k j) 1 (boxB d f k))

theorem faceCol {d : Packet} {p : Config} {n : ℕ → Dir} (hp : physical p Face725)
    (hd : Supports p d.domain) (s : Scale) (f k : ℕ) :
    Columns (fun i j => Thomson.Radix.value (applySlot (routed s) p n) (faceV d f k i j)) := by
  have hp' : 0 ≤ readPoly p n (boxB d f k) := by
    simp only [boxB,pair_read]
    exact mul_nonneg (sq_nonneg _) (pairSign_nonneg hp hd _ _ _)
  refine ((Columns.vec (fun i => wordValue p n (faceBasis f k i))).times hp').transport ?_
  intro i j
  rw [faceV,post_ok,pref_read,words_append]
  push_cast
  ring

def innerW (i j : Vertex) : Word := if i = j then [] else [pairCode i j]
theorem iv {p : Config} (hp : physical p Face725) (n : ℕ → Dir) (i j : Vertex) :
    wordValue p n (innerW i j) = dot (p i) (p j) := by
  by_cases h : i = j
  · subst j
    simpa [innerW,wordValue,Thomson.dot,pow_two] using (hp.1 i).symm
  · simp [innerW,h,wordValue,atPair]

def basis0 (a i : ℕ) : Word :=
  if i = 0 then [] else List.replicate ((i-1)/10+1) (pairCode (ix a) (opp a ((i-1)%10)))
def firstB (a i : ℕ) := List.replicate (i%2) (pairCode (ix a) (opp a (i/2)))
def poleW (a i : ℕ) := pairCode (ix a) (opp a i)
def pole1 (a i j : ℕ) : Poly :=
  pref (firstB a i ++ firstB a j) 1
    [(innerW (opp a (i/2)) (opp a (j/2)),1),([poleW a (i/2),poleW a (j/2)],-1)]
def pole2 (a i j : ℕ) : Poly :=
  let u := poleW a i
  let v := poleW a j
  let t := innerW (opp a i) (opp a j)
  [([],-1),([u,u],1),([v,v],1),(t++t,3),([u,v]++t,-6),([u,u,v,v],2)]
def poleV (a : ℕ) : ℕ → ℕ → ℕ → Vec
  | 0,i,j => [(key (basis0 a i ++ basis0 a j),1)]
  | 1,i,j => post (pole1 a i j)
  | _+2,i,j => post (pole2 a i j)

theorem pole1val {p : Config} (hp : physical p Face725) (n : ℕ → Dir) (a i j : ℕ) :
    readPoly p n (pole1 a i j) =
    wordValue p n (firstB a i) * wordValue p n (firstB a j) *
      (dot (p (opp a (i/2))) (p (opp a (j/2))) -
       dot (p (ix a)) (p (opp a (i/2))) * dot (p (ix a)) (p (opp a (j/2)))) := by
  have v : wordValue p n [poleW a (i/2),poleW a (j/2)] =
      dot (p (ix a)) (p (opp a (i/2))) * dot (p (ix a)) (p (opp a (j/2))) := by
    simp [wordValue,poleW,atPair]
  simp only [pole1,pref_read,words_append,readPoly,iv hp,v]
  push_cast
  ring

theorem pole2val {p : Config} (hp : physical p Face725) (n : ℕ → Dir) (a i j : ℕ) :
    readPoly p n (pole2 a i j) =
      2 * second (dot (p (ix a)) (p (opp a i))) (dot (p (ix a)) (p (opp a j)))
        (dot (p (opp a i)) (p (opp a j))) := by
  simp only [pole2,readPoly,words_append,iv hp]
  simp only [second,wordValue,poleW,List.map_nil,List.map_cons,List.prod_nil,List.prod_cons,atPair]
  push_cast
  ring

theorem siteOne {p : Config} (hp : physical p Face725) (i : Vertex) :
    Thomson.StarInst.dot3 (p i) (p i) = 1 := by
  change dot (p i) (p i) = 1
  simpa only [Thomson.dot,pow_two] using hp.1 i

theorem poleCol {p : Config} (hp : physical p Face725) (s : Scale) (n : ℕ → Dir) (a k : ℕ) :
    Columns (fun i j => Thomson.Radix.value (applySlot (routed s) p n) (poleV a k i j)) := by
  match k with
  | 0 =>
    refine (Columns.vec (fun i => wordValue p n (basis0 a i))).transport ?_
    intro i j
    simp [poleV,Thomson.Radix.value,read_key,words_append]
  | 1 =>
    have z := poles (p (ix a)) (siteOne hp _) (fun i => p (opp a (i/2)))
      (fun _ => siteOne hp _) 1
    refine (z.weight (fun i => wordValue p n (firstB a i))).transport ?_
    intro i j
    rw [poleV,post_ok,pole1val hp]
    rfl
  | _+2 =>
    have z := poleTwo (p (ix a)) (siteOne hp _) (fun i => p (opp a i)) (fun _ => siteOne hp _)
    refine (z.times (by norm_num : (0:ℝ) ≤ 2)).transport ?_
    intro i j
    rw [poleV,post_ok,pole2val hp]
    rfl

end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.faceCol
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.poleCol
