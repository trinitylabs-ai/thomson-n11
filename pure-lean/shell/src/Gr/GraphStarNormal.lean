import GraphStarBook
import Empty725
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
abbrev FaceId := Fin 18
def byN (k : FaceId) : Pin := ⟨11+k.val,by omega⟩
def byX (i : Vertex) : Pin := ⟨i.val,by omega⟩
def sn (i : Vertex) (k : FaceId) : Digit := link (byX i) (byN k)
def htD (k : FaceId) := sn (face k.val).1 k
def nn (k l : FaceId) := link (byN k) (byN l)

theorem readSN (p : Config) (n : ℕ → Dir) (i : Vertex) (k : FaceId) :
    atDigit p n (sn i k) = dot (n k.val) (p i) := by
  have h : ¬ 11+k.val < 11 := by omega
  rw [sn,read_link,Thomson.dot_comm (n _)]
  simp [rail,byX,byN,axisOf,point,h]
theorem readNN (p : Config) (n : ℕ → Dir) (k l : FaceId) :
    atDigit p n (nn k l) = dot (n k.val) (n l.val) := by
  have h : ¬ 11+k.val < 11 := by omega
  have g : ¬ 11+l.val < 11 := by omega
  rw [nn,read_link]
  simp [rail,byN,axisOf,point,h,g]
theorem readH (p : Config) (n : ℕ → Dir) (k : FaceId) :
    atDigit p n (htD k) = ht p n k.val := readSN _ _ _ _
theorem power (p : Config) (n : ℕ → Dir) (e : Digit) (m : ℕ) :
    wordValue p n (List.replicate m e) = (atDigit p n e)^m := by
  simp [wordValue]

def belong (k : FaceId) (i : Vertex) : Prop :=
  i = (face k.val).1 ∨ i = (face k.val).2.1 ∨ i = (face k.val).2.2
instance (k : FaceId) (i : Vertex) : Decidable (belong k i) := by unfold belong; infer_instance
theorem on {p : Config} {n : ℕ → Dir} (hn : fit p n) {k : FaceId} {i : Vertex}
    (h : belong k i) : dot (n k.val) (p i) = ht p n k.val := by
  rcases h with h|h|h <;> subst i
  · rfl
  · exact (hn _).2.2.1
  · exact (hn _).2.2.2.1

inductive Which where
  | height (k : FaceId)
  | off (i : Vertex) (k : FaceId)
  | across (k l : FaceId) (a : Option Vertex)
def Which.digit : Which → Digit
  | .height k => htD k
  | .off i k => sn i k
  | .across k l _ => nn k l
def U0 : ℕ := 10^16
def Which.l : Which → ℤ
  | .height _ => 6225146365376195
  | .across k l (some i) => if belong k i ∧ belong l i then -6502241243317570 else -10000000000000000
  | _ => -10000000000000000
def Which.h : Which → ℤ
  | .across _ _ _ => 10000000000000000
  | _ => 8433654803832124

theorem interval {p : Config} {n : ℕ → Dir} (hp : physical p Face725) (hn : fit p n) (w : Which) :
    (w.l:ℝ)/U0 ≤ atDigit p n w.digit ∧ atDigit p n w.digit ≤ (w.h:ℝ)/U0 := by
  cases w with
  | height k =>
    rw [Which.digit,readH]
    exact ⟨le_trans (by norm_num [hmin,Which.l,U0]) (ht_lower hp hn _),
      (ht_upper hp hn k.val k.isLt).trans (by norm_num [hmax,Which.h,U0])⟩
  | off i k =>
    rw [Which.digit,readSN]
    have z := sn_range hp hn k.val k.isLt i
    exact ⟨le_trans (by norm_num [Which.l,U0]) z.1,z.2.trans (by norm_num [Which.h,hmax,U0])⟩
  | across k l a =>
    rw [Which.digit,readNN]
    have hu (j : FaceId) : ∑ i, n j.val i ^ 2 = 1 := by simpa only [dot,sq] using (hn j.val).1
    have z := Thomson.dot_bounds (hu k) (hu l)
    refine ⟨?_,z.2.trans (by norm_num [Which.h,U0])⟩
    cases a with
    | none => exact le_trans (by norm_num [Which.l,U0]) z.1
    | some i =>
      rw [Which.l]
      split
      next h =>
        have b := shared_edge hp hn k.val l.val i i (on hn h.1) (on hn h.1) (on hn h.2)
          (on hn h.2) (Sectors.unit_dot hp.1 i).le (by norm_num)
        exact le_trans (by norm_num [normalFloor,U0]) b
      next => exact le_trans (by norm_num [U0]) z.1

end Overlay
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Overlay.interval
