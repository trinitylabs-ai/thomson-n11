import EarlyJetLocal
import EarlyJetStencilSound
namespace Thomson.EarlyJet.Kro
open Finset
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

theorem agg {α : Type} (l : List α) (f : α → Word) (v : α → ℝ)
    {y : Point} {w m : ℕ} (h : ∀ i, Has w y m (f i) (v i)) :
    Has w y m (aggregate f l) (∑ i : Fin l.length, v (l.get i)) := by
  induction l with
  | nil =>
    simp only [List.length_nil,Finset.univ_eq_empty,Finset.sum_empty]
    exact .nil
  | cons a l ih =>
    change Has w y m (aggregate f (a::l)) (∑ i : Fin (l.length+1), v ((a::l).get i))
    rw [Fin.sum_univ_succ]
    rw [add_comm (v _) (∑ i : Fin l.length, _)]
    exact ih.add (h a)

def A (y : Point) (t : Hints) (i : Fin t.ab.length) := form y 2 support2 (t.ab.get i).1
def B (y : Point) (t : Hints) (i : Fin t.ab.length) := form y 3 support3 (t.ab.get i).2
def D (y : Point) (t : Hints) (i : Fin t.d.length) := form y 2 support2 (t.d.get i)
def G (y : Point) (t : Hints) :=
  ∑ i : Fin t.g.length, ((t.g.get i).1:ℝ) * (form y 2 support2 (t.g.get i).2)^2

theorem V2_has (w : ℕ) (y : Point) (v : Vec) :
    Has w y 2 (V2 w v) (form y 2 support2 v) :=
  entry_spec w y v (Bool.and_eq_true_iff.mp trust2).1
theorem V3_has (w : ℕ) (y : Point) (v : Vec) :
    Has w y 3 (V3 w v) (form y 3 support3 v) :=
  entry_spec w y v (Bool.and_eq_true_iff.mp trust3).1

theorem AA_has (w : ℕ) (y : Point) (t : Hints) :
    Has w y 4 (AA w t) (∑ i, A y t i ^ 2) :=
  agg t.ab (fun p => (V2 w p.1).sq) (fun p => (form y 2 support2 p.1)^2)
    fun a => (V2_has w y _).sq (by decide)
theorem AB_has (w : ℕ) (y : Point) (t : Hints) :
    Has w y 5 (AB w t) (∑ i, A y t i * B y t i) :=
  agg t.ab (fun p => (V2 w p.1).mul (V3 w p.2))
    (fun p => form y 2 support2 p.1 * form y 3 support3 p.2)
      fun a => (V2_has w y _).mul (V3_has w y _) (by decide)
theorem BB_has (w : ℕ) (y : Point) (t : Hints) :
    Has w y 6 (BB w t) (∑ i, B y t i ^ 2) :=
  agg t.ab (fun p => (V3 w p.2).sq) (fun p => (form y 3 support3 p.2)^2)
    fun a => (V3_has w y _).sq (by decide)
theorem DD_has (w : ℕ) (y : Point) (t : Hints) :
    Has w y 4 (DD w t) (∑ i, D y t i ^ 2) :=
  agg t.d (fun p => (V2 w p).sq) (fun p => (form y 2 support2 p)^2)
    fun a => (V2_has w y _).sq (by decide)
theorem GG_has (w : ℕ) (y : Point) (t : Hints) :
    Has w y 4 (GG w t) (G y t) :=
  agg t.g (fun p => (V2 w p.2).sq.scale p.1)
    (fun p => (p.1:ℝ)*(form y 2 support2 p.2)^2)
      fun a => ((V2_has w y _).sq (by decide)).scale _

end
end Thomson.EarlyJet.Kro
