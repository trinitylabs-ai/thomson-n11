import EarlyJetJointMat
import EarlyJetLocalSix

namespace Thomson.EarlyJet.Kro.Joint
open Finset Packet Packed
noncomputable section
set_option maxHeartbeats 1200000

structure Link (u : Dir) (i j : S) (y : Point) : Prop where
  a : run u (row i j 0) = (dd i j:ℝ)^2 * y.a
  b : run u (row i j 1) = (dd i j:ℝ)^2 * y.b
  c : run u (row i j 2) = (dd i j:ℝ)^2 * y.c
  d : run u (row i j 3) = (dd i j:ℝ)^2 * y.d

variable {i j : S} {u : Dir} {y : Point}

def Rel (u : Dir) (i j : S) (y : Point) (t : ℕ × ℕ) (z : Term) :=
  run u (row i j t.1) * run u (row i j t.2) = (dd i j:ℝ)^4 * val y 2 z.idx

theorem Link.all (h : Link u i j y) :
    List.Forall₂ (Rel u i j y) slots support2 := by
  unfold slots support2
  repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil
  all_goals norm_num [Rel,val,deg,h.a,h.b,h.c,h.d] <;> ring

theorem priced_many {l : List (ℕ × ℕ)} {d : Stencil} (w : ℕ)
    (h : List.Forall₂ (Rel u i j y) l d) (v : Kro.Vec) :
    Priced w u (aggregate (fun a => (ww2 w i j a.1.1 a.1.2).scale a.2) (l.zip v))
      (2 * (dd i j:ℝ)^4 * form y 2 d v) := by
  induction h generalizing v with
  | nil =>
    simp only [form,eval,List.zip_nil_left,List.foldr_nil,mul_zero]
    exact Priced.zero
  | @cons a b l d ht _ ih =>
    cases v with
    | nil =>
      simp only [form,eval,List.zip_nil_right,List.foldr_nil,mul_zero]
      exact Priced.zero
    | cons c v =>
      have h1 := (ih v).add ((lifted w u i j a.1 a.2).scale c)
      unfold Rel at ht
      rw [ht] at h1
      refine Eq.mp (congrArg (Priced w u _) ?_) h1
      simp only [form,eval,List.zip_cons_cons,List.foldr_cons]
      ring

theorem priced (w : ℕ) (h : Link u i j y) (v : Kro.Vec) :
    Priced w u (term w i j v) (2 * (dd i j:ℝ)^4 * form y 2 support2 v) :=
  priced_many w h.all v

end
end Thomson.EarlyJet.Kro.Joint
