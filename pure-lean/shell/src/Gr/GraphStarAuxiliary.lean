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

def hank (w : Which) (b : Bool) (i j : ℕ) : Vec :=
  let r := w.digit
  let t := List.replicate (i+j) r
  if b then post [(t,-w.l*w.h),(r::t,(w.l+w.h)*U0),(r::r::t,-((U0:ℤ)^2))]
  else post [(t,(U0:ℤ)^2)]
theorem prepend (p : Config) (n : ℕ → Dir) (d : Digit) (t : Word) :
    wordValue p n (d::t) = atDigit p n d * wordValue p n t := by simp [wordValue]
theorem hank_good {p : Config} {n : ℕ → Dir}
    (hp : physical p Face725) (hn : fit p n) (s : Scale) (w : Which) (b : Bool) :
    Columns (fun i j => Thomson.Radix.value (applySlot (routed s) p n) (hank w b i j)) := by
  have h := hankel_good (interval hp hn w) b
  refine (h.times (sq_nonneg (U0:ℝ))).transport ?_
  intro i j
  cases b <;> simp only [hank, Bool.false_eq_true, if_false, if_true,post_ok,readPoly,prepend,
    power,pow_add,hankel,oneline,wall, U0] <;> push_cast <;> ring

def loop (i : ℕ) : Fin 2 := ⟨i%2,Nat.mod_lt _ (by decide)⟩
def charge (k : FaceId) (u : Vertex) (t : ℤ) (i j : ℕ) :=
  let v := (loop i).val+(loop j).val
  let g := htD k
  let l := sn u k
  let a : ℤ := 12/((v:ℤ)+1)
  let b : ℤ := 12/((v:ℤ)+2)*t
  post [(List.replicate (v+1) g,a),(List.replicate (v+1) l,-a),
    (List.replicate (v+2) g,b),(List.replicate (v+2) l,-b)]

theorem pull2 {f : Kernel} (h : Columns f) :
    Columns (fun i j => f (loop i).val (loop j).val) := by
  induction h with
  | vec v => exact Columns.vec (fun i => v (loop i).val)
  | plus _ _ a b => exact a.plus b
  | times hc _ a => exact a.times hc

theorem charge_good {p : Config} {n : ℕ → Dir} (hp : physical p Face725) (hn : fit p n)
    (s : Scale) (k : FaceId) (u : Vertex) (t : ℤ) (hs : -1 ≤ t ∧ t ≤ 1) :
    Columns (fun i j => Thomson.Radix.value (applySlot (routed s) p n) (charge k u t i j)) := by
  have h := empty_good hp hn k.val k.isLt u (s:=(t:ℝ)) (by exact_mod_cast hs)
  refine ((pull2 h).times (by norm_num : (0:ℝ) ≤ 12)).transport ?_
  intro i j
  rw [formula _ _ _ (loop i) (loop j)]
  simp only [charge,post_ok,readPoly,power,readH,readSN,integ]
  generalize loop i = a
  generalize loop j = b
  fin_cases a <;> fin_cases b <;> norm_num <;> ring

inductive Mode where
  | normal (w : Which) (b : Bool)
  | empty (k : FaceId) (u : Vertex) (t : ℤ) (sign : -1 ≤ t ∧ t ≤ 1)
def extra (b : GlobalGram.Block) (v : ℕ) : Mode → Arm
  | .normal w t => contract (readGlobal b) (hank w t) v (blockUnit*U0^2)
  | .empty k u t _ => contract (readGlobal b) (charge k u t) v (blockUnit*12)
def reserve (b : GlobalGram.Bundle) (f : ℕ → ℕ × Mode) :=
  (List.finRange b.blocks.length).map fun j =>
    extra b.blocks[j] (f j.val).1 (f j.val).2

theorem reserve_bonus {i : ℕ} (t : Tables i) (r : Array725.Line) (b : GlobalGram.Bundle)
    (f : ℕ → ℕ × Mode) : bonus t r (reserve b f) := by
  intro p hp he hd n hn x hx
  refine nonnegative_list x _ _ ?_
  intro j
  have h := certGlobal (List.all_eq_true.mp b.checked _ (List.getElem_mem j.isLt))
  cases (f j.val).2 with
  | normal w a => exact contracted _ _ _ _ _ h (hank_good hp hn _ w a)
  | empty k u v hv => exact contracted _ _ _ _ _ h (charge_good hp hn _ k u v hv)
end Overlay
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Overlay.reserve_bonus
