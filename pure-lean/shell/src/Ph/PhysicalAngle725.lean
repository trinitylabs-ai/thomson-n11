import WBridge
import Precise725
import AngleCharge725
namespace Thomson.Graph18.Joined.PhysicalAngle725
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725
set_option maxHeartbeats 4200000
set_option maxRecDepth 17000
noncomputable section
abbrev Corner (f : Face) (i : Site) := i=f.1 ∨ i=f.2.1 ∨ i=f.2.2
variable {p : Points} {fs : List Face} {i j k : Site}
def onFace (fs : List Face) (i j k : Site) : Prop :=
  ∃ f ∈ fs, Corner f i ∧ Corner f j ∧ Corner f k
theorem admissible (hp : physical p fs) (h : onFace fs i j k) :
    Box725.feasible (dot (p i) (p j)) (dot (p i) (p k)) (dot (p j) (p k)) := by
  obtain ⟨f,hf,hi,hj,hk⟩ := h
  have h1 := (CorridorQ.sharp_face hp hf (i:=i) (j:=j) (k:=k) hi hj hk).2
  have h0 := gram_bounds hp.1 i j k
  unfold shifted at h0 h1
  norm_num [Box725.feasible, Box725.gap0, Box725.lowh, Anchor725.D, top, bottom]
  linarith only [h0,h1]

structure Bound (mode : ℕ) where
  a : Anchor725.A
  box : PFrame.Domain
  side : a.mode = mode
  checked : Wide.Checked a box

def inside {mode : ℕ} (p : Points) (b : Bound mode) (i j k : Site) :=
  b.box.has (dot (p i) (p j)) (dot (p i) (p k)) (dot (p j) (p k))
def approx {mode : ℕ} (p : Points) (b : Bound mode) (i j k : Site) :=
  model b.a (dot (p i) (p j)) (dot (p i) (p k)) (dot (p j) (p k))

theorem paid {mode : ℕ} (hp : physical p fs) (h : onFace fs i j k)
    (b : Bound mode) (hh : inside p b i j k) :
    0 ≤ signOf b.a * (ang (top (b.a.mode == 2) (dot (p i) (p j)) (dot (p i) (p k)) (dot (p j) (p k)))
      (bottom (b.a.mode == 2) (dot (p i) (p j)) (dot (p i) (p k))) - approx p b i j k) := by
  have h0 := b.checked _ _ _ hh (admissible hp h)
  rw [align] at h0
  exact h0

theorem sphere (hp : physical p fs) (i j k : Site) :
    ang (top false (dot (p i) (p j)) (dot (p i) (p k)) (dot (p j) (p k)))
      (bottom false (dot (p i) (p j)) (dot (p i) (p k))) =
    arccos (cosGap p i j k) := by
  have a := Thomson.dot_bounds (hp.1 i) (hp.1 j)
  have b : 0 ≤ 1-dot (p i) (p j)^2 := by nlinarith [a.1,a.2]
  simp only [Envelope725.ang,top,bottom, Bool.false_eq_true, if_false, cosGap,Real.sqrt_mul b]

theorem lo (hp : physical p fs) (h : onFace fs i j k) (b : Bound 0) (hh : inside p b i j k) :
    approx p b i j k ≤ arccos (cosGap p i j k) := by
  have t := paid hp h b hh
  norm_num [signOf,b.side] at t
  rw [←sphere hp i j k]
  exact t
theorem hi (hp : physical p fs) (h : onFace fs i j k) (b : Bound 1) (hh : inside p b i j k) :
    arccos (cosGap p i j k) ≤ approx p b i j k := by
  have t := paid hp h b hh
  norm_num [signOf,b.side] at t
  rw [←sphere hp i j k]
  exact t
theorem ch (hp : physical p fs) (h : onFace fs i j k) (b : Bound 2) (hh : inside p b i j k) :
    approx p b i j k ≤ gamma p j k i := by
  have t := paid hp h b hh
  norm_num [signOf,b.side] at t
  unfold gamma chordCos
  rw [Thomson.dot_comm (p j) (p i),Thomson.dot_comm (p k) (p i)]
  exact t
end
end Thomson.Graph18.Joined.PhysicalAngle725
#print axioms Thomson.Graph18.Joined.PhysicalAngle725.admissible
#print axioms Thomson.Graph18.Joined.PhysicalAngle725.lo
#print axioms Thomson.Graph18.Joined.PhysicalAngle725.hi
#print axioms Thomson.Graph18.Joined.PhysicalAngle725.ch
