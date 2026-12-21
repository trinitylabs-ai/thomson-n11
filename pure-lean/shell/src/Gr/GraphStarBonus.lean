import GraphStarNormal
import GraphStarLaurent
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

open Thomson.Label725 Normals
namespace Overlay
inductive Boost where
  | edge (i : Vertex) (k : FaceId)
  | faceAt (k : FaceId)
  | areaAt (i j k : Vertex)
  | product (i j k l : Vertex) (h : i < j) (g : k < l)
def Boost.words : Boost → Poly
  | .edge i k => [([htD k],1),([sn i k],-1)]
  | .faceAt k => surface (face k.val).1 (face k.val).2.1 (face k.val).2.2 true
  | .areaAt i j k => surface i j k false
  | .product i j k l _ _ =>
    let a := pairCode i j
    let b := pairCode k l
    [([],566898^2),([a],-566898*1000000),([b],-566898*1000000),([a,b],1000000000000)]
def Boost.base : Boost → ℕ
  | .edge .. => 1
  | .product .. => 10^12
  | _ => 2^72
theorem charge_pos {p : Config} {n : ℕ → Dir}
    (hp : physical p Face725) (hn : fit p n) (u : Boost) :
    0 ≤ readPoly p n u.words := by
  cases u with
  | edge i k =>
    simp only [Boost.words,readPoly,wordValue,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,readH,readSN]
    push_cast
    have hz : dot (n k.val) (p i) ≤ ht p n k.val := (hn _).2.2.2.2 i
    linarith only [hz]
  | faceAt k =>
    rw [Boost.words,surface_read]
    exact mul_nonneg (by norm_num) (lower_face hp _ _)
  | areaAt i j k =>
    rw [Boost.words,surface_read]
    refine mul_nonneg (by norm_num) ?_
    rw [value_face]
    exact gram_bounds hp.1 i j k
  | product i j k l ij kl =>
    have z := product_cap hp ij kl (m:=566898/1000000) (by norm_num)
    simp only [Boost.words,readPoly,wordValue,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,atPair]
    push_cast
    linarith only [z]
def contribute (v : ℕ × Boost) : Arm :=
  (2^64*v.2.base,post (multiples (v.1:ℤ) v.2.words))
theorem gifts {i : ℕ} (t : Tables i) (r : Array725.Line)
    (g : List (ℕ × Boost)) : bonus t r (g.map contribute) := by
  intro p hp he hd n hn x hx
  refine nonnegative_list x g contribute ?_
  intro a
  unfold Thomson.Radix.Collection.price contribute
  dsimp only [x]
  rw [post_ok,mul_read]
  exact div_nonneg (mul_nonneg (by positivity) (charge_pos hp hn _)) (by positivity)
end Overlay
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Overlay.gifts
