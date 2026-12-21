import GraphStarWords
import AngleRoute725

/- The coefficients of the very same quartic stored with the proven Taylor
   enclosure are reindexed into the common, commutative dot product ledger.
   The sign of its fee is read from the actual mode on the request. -/
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 9800000
set_option Elab.async false

def tripleWord (i j k : Vertex) (a b c : ℕ) :=
  List.replicate a (pairCode i j) ++ List.replicate b (pairCode i k) ++
    List.replicate c (pairCode j k)

theorem repeat_power (p : Config) (n : ℕ → Dir) (i j : Vertex) (a : ℕ) :
    wordValue p n (List.replicate a (pairCode i j)) = dot (p i) (p j) ^ a := by
  induction a with
  | zero => simp [wordValue]
  | succ a ih =>
    unfold wordValue at *
    rw [List.replicate_succ,List.map_cons,List.prod_cons,atPair,ih,pow_succ']

theorem triple_value (p : Config) (n : ℕ → Dir) (i j k : Vertex) (a b c : ℕ) :
    wordValue p n (tripleWord i j k a b c) =
      (dot (p i) (p j))^a * (dot (p i) (p k))^b * (dot (p j) (p k))^c := by
  simp only [tripleWord,words_append,repeat_power]

def terms (a : Anchor725.A) (i j k : Vertex) : Poly :=
  [(tripleWord i j k 0 0 0, Anchor725.coef a.poly 0),
   (tripleWord i j k 0 0 1, Anchor725.coef a.poly 1),
   (tripleWord i j k 0 0 2, Anchor725.coef a.poly 2),
   (tripleWord i j k 0 0 3, Anchor725.coef a.poly 3),
   (tripleWord i j k 0 0 4, Anchor725.coef a.poly 4),
   (tripleWord i j k 0 1 0, Anchor725.coef a.poly 5),
   (tripleWord i j k 0 1 1, Anchor725.coef a.poly 6),
   (tripleWord i j k 0 1 2, Anchor725.coef a.poly 7),
   (tripleWord i j k 0 1 3, Anchor725.coef a.poly 8),
   (tripleWord i j k 0 2 0, Anchor725.coef a.poly 9),
   (tripleWord i j k 0 2 1, Anchor725.coef a.poly 10),
   (tripleWord i j k 0 2 2, Anchor725.coef a.poly 11),
   (tripleWord i j k 0 3 0, Anchor725.coef a.poly 12),
   (tripleWord i j k 0 3 1, Anchor725.coef a.poly 13),
   (tripleWord i j k 0 4 0, Anchor725.coef a.poly 14),
   (tripleWord i j k 1 0 0, Anchor725.coef a.poly 15),
   (tripleWord i j k 1 0 1, Anchor725.coef a.poly 16),
   (tripleWord i j k 1 0 2, Anchor725.coef a.poly 17),
   (tripleWord i j k 1 0 3, Anchor725.coef a.poly 18),
   (tripleWord i j k 1 1 0, Anchor725.coef a.poly 19),
   (tripleWord i j k 1 1 1, Anchor725.coef a.poly 20),
   (tripleWord i j k 1 1 2, Anchor725.coef a.poly 21),
   (tripleWord i j k 1 2 0, Anchor725.coef a.poly 22),
   (tripleWord i j k 1 2 1, Anchor725.coef a.poly 23),
   (tripleWord i j k 1 3 0, Anchor725.coef a.poly 24),
   (tripleWord i j k 2 0 0, Anchor725.coef a.poly 25),
   (tripleWord i j k 2 0 1, Anchor725.coef a.poly 26),
   (tripleWord i j k 2 0 2, Anchor725.coef a.poly 27),
   (tripleWord i j k 2 1 0, Anchor725.coef a.poly 28),
   (tripleWord i j k 2 1 1, Anchor725.coef a.poly 29),
   (tripleWord i j k 2 2 0, Anchor725.coef a.poly 30),
   (tripleWord i j k 3 0 0, Anchor725.coef a.poly 31),
   (tripleWord i j k 3 0 1, Anchor725.coef a.poly 32),
   (tripleWord i j k 3 1 0, Anchor725.coef a.poly 33),
   (tripleWord i j k 4 0 0, Anchor725.coef a.poly 34)]

theorem read_terms (p : Config) (n : ℕ → Dir) (a : Anchor725.A) (i j k : Vertex) :
    readPoly p n (terms a i j k) =
    2^72 * quartic a.poly (dot (p i) (p j)) (dot (p i) (p k)) (dot (p j) (p k)) := by
  simp only [terms,readPoly,triple_value,quartic,pow_zero,pow_one,mul_one,one_mul,add_zero]
  ring

def faceD : ℕ := 2^72*10000000
def correction (a : Anchor725.A) : ℤ := if a.mode = 1 then a.fee else -a.fee
def facePoly (a : Anchor725.A) (i j k : Vertex) : Poly :=
  ([], correction a * 2^72)::multiples 10000000 (terms a i j k)

theorem face_read (p : Config) (n : ℕ → Dir) {m : ℕ} (b : Bound m) (i j k : Vertex) :
    readPoly p n (facePoly b.a i j k) = (faceD:ℝ) * approx p b i j k := by
  rw [facePoly,readPoly,mul_read,read_terms]
  by_cases h : b.a.mode = 1 <;>
    simp only [wordValue,List.map_nil,List.prod_nil,approx,Envelope725.model,signOf,
      allowance,faceD,correction,h,if_true,if_false] <;> push_cast <;> ring

def orient {m : ℕ} (r : Request m) (i j k : Site) :=
  if r.flip then facePoly r.b.a i k j else facePoly r.b.a i j k

theorem orient_read (p : Config) (n : ℕ → Dir) {m : ℕ} (r : Request m) (i j k : Site) :
    readPoly p n (orient r i j k) = (faceD:ℝ) * Route725.val p r i j k := by
  unfold orient Route725.val
  split <;> apply face_read

end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.orient_read
