import ChordRule725
import Charge725
import Input725

/- Dot support implies the interval used in the ratio-of-controls test.
   Both endpoints in each packet come from the same unordered pair. -/
namespace Thomson.Graph18.Joined.CorridorQ
open Thomson.DelaunayHandoff ThreePhysicalGraphs
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000
set_option Elab.async true
noncomputable section
namespace ChordPrice
open Laurent725

def tagged (a b : Fact) (l h : ℤ) := decide
  (a.i = b.i ∧ a.j = b.j ∧ a.i < a.j ∧ a.dir = 1 ∧ b.dir = -1 ∧
   l^2*scaleN ≤ 2*(scaleN+b.n)*Q^2 ∧ 2*(scaleN-a.n)*Q^2 ≤ h^2*scaleN)
def distance (p : Configuration 11) (a : Fact) := Real.sqrt (sqDistance (p a.i) (p a.j))

theorem endpoints {a b : Fact} {l h : ℤ} (tag : tagged a b l h = true)
    (hl : 0 < l) (hh : l < h) {p : Configuration 11}
    (hs : OnUnitSphere p) (ha : Holds p a) (hb : Holds p b) :
    (l:ℝ) ≤ Q * distance p a ∧ (Q:ℝ)*distance p a ≤ h := by
  obtain ⟨i,j,_,d1,d2,lo,hi⟩ := of_decide_eq_true tag
  unfold Holds at ha hb
  rw [d1,Int.cast_one,one_mul] at ha
  rw [d2,←i,←j] at hb
  push_cast at hb
  have z : distance p a ^2 = 2 - 2*dot (p a.i) (p a.j) := by
    rw [distance,Real.sq_sqrt (sqDistance_nonneg _ _),sqDistance_eq_two_sub_dot (hs _) (hs _)]
  have q : (0:ℝ) < Q := by norm_num [Q]
  have w : (0:ℝ) < scaleN := by norm_num [scaleN]
  have d0 : 0 ≤ distance p a := Real.sqrt_nonneg _
  have low : (l:ℝ)^2 * scaleN ≤ 2*((scaleN:ℝ)+b.n)*Q^2 := by exact_mod_cast lo
  have high : 2*((scaleN:ℝ)-a.n)*Q^2 ≤ (h:ℝ)^2 * scaleN := by exact_mod_cast hi
  have sqlo : (l:ℝ)^2 ≤ ((Q:ℝ)*distance p a)^2 := by
    apply le_of_mul_le_mul_right _ w
    rw [mul_pow,z]
    linarith only [low,mul_le_mul_of_nonneg_right hb (sq_nonneg (Q:ℝ))]
  have sqhi : ((Q:ℝ)*distance p a)^2 ≤ (h:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ w
    rw [mul_pow,z]
    linarith only [high,mul_le_mul_of_nonneg_right ha (sq_nonneg (Q:ℝ))]
  have nn := mul_nonneg q.le d0
  have nh := (Int.cast_pos (R:=ℝ)).mpr (hl.trans hh)
  exact ⟨le_of_sq_le_sq sqlo nn, le_of_sq_le_sq sqhi nh.le⟩

def fit : List Fact → List Laurent725.Pair → Bool
  | [], [] => true
  | a::b::fs, c::cs => tagged a b c.l c.h && fit fs cs
  | _,_ => false
def paid (p : Configuration 11) : List Fact → List Laurent725.Pair → ℝ
  | a::_::fs,c::cs => Laurent725.price c (distance p a) + paid p fs cs
  | _, _ => 0

theorem whole (p : Configuration 11) (hs : OnUnitSphere p) (cs : List Laurent725.Pair)
    (ok : cs.all Laurent725.pass = true)
    (fs : List Fact) (hd : Supports p fs) (m : fit fs cs = true) :
    (((cs.map Laurent725.Pair.given).sum : ℤ) : ℝ) ≤ paid p fs cs := by
  induction cs generalizing fs with
  | nil => cases fs with
    | nil => simp [paid]
    | cons a fs => cases fs <;> simp [fit] at m
  | cons c cs ih =>
    cases fs with
    | nil => simp [fit] at m
    | cons a fs =>
      cases fs with
      | nil => simp [fit] at m
      | cons b fs =>
        rw [fit,Bool.and_eq_true] at m
        rw [List.all_cons,Bool.and_eq_true] at ok
        have s := ok.1
        simp only [Laurent725.pass,Bool.and_eq_true,decide_eq_true_eq] at s
        have e := endpoints m.1 s.1.2.1 s.1.2.2.1 hs (hd a List.mem_cons_self)
          (hd b (List.mem_cons_of_mem _ List.mem_cons_self))
        have t : Supports p fs := fun v hv => hd v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
        rw [List.map_cons,List.sum_cons,Int.cast_add,paid]
        exact add_le_add (Laurent725.valid c ok.1 e.1 e.2) (ih ok.2 _ t m.2)

theorem payment (d : Packet) (p : Configuration 11) (hs : OnUnitSphere p)
    (hd : Supports p d.domain) (r : Thomson.Price725.Row) (cs : List Laurent725.Pair)
    (ok : cs.all Laurent725.pass = true) (align : cs.map Laurent725.Pair.given = r.ps)
    (m : fit d.domain cs = true) :
    (Thomson.Price725.payment r : ℝ) ≤ (r.const:ℝ) + paid p d.domain cs := by
  rw [Thomson.Price725.payment,←align,Int.cast_add]
  exact add_le_add (le_refl _) (whole p hs cs ok _ hd m)
end ChordPrice
end
end Thomson.Graph18.Joined.CorridorQ
#print axioms Thomson.Graph18.Joined.CorridorQ.ChordPrice.payment
#print axioms Thomson.Graph18.Joined.CorridorQ.ChordPrice.endpoints
