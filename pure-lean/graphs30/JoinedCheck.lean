import ScalarBank
import EdgePrice

namespace Thomson.Graph18.Joined
open Real Thomson.Price13.Poly Thomson.Graph18.Fixed
set_option maxHeartbeats 3800000
set_option maxRecDepth 8000

def adjusted (q : Price) (a b c : Line) : Price :=
  { q with need := q.need-a.base-b.base-c.base
           u := q.u+a.slope
           v := q.v+b.slope
           w := q.w+c.slope }

def run (q : Price) (X Y Z : I) (a b c : Bank) : Trace → Bool
  | .cut => decide ((shift q.H X Y Z).b < 0)
  | .pay m i j k s t r =>
    match a.item,b.item,c.item with
    | some u,some v,some w => check (adjusted q u v w) X Y Z m i j k s t r
    | _,_,_ => false
  | .x u v => run q (lo X) Y Z a.l b c u && run q (hi X) Y Z a.r b c v
  | .y u v => run q X (lo Y) Z a b.l c u && run q X (hi Y) Z a b.r c v
  | .z u v => run q X Y (lo Z) a b c.l u && run q X Y (hi Z) a b c.r v

def supports (q : Price) (p r s : P) (x y z : ℝ) : Prop :=
  (q.need:ℝ) ≤ (q.a:ℝ)*θ x y z+(q.b:ℝ)*θ y x z+(q.c:ℝ)*θ z x y+
    (q.u:ℝ)*x+(q.v:ℝ)*y+(q.w:ℝ)*z+cutPay p x+cutPay r y+cutPay s z

theorem run_ok {q : Price} {X Y Z : I} {x y z : ℝ} {p r s : P} {a b c : Bank}
    (t : Trace) (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z)
    (hp : 0 ≤ shifted q.h x y z) (hn : q.rim = false)
    (va : Bank.valid p X a = true) (vb : Bank.valid r Y b = true)
    (vc : Bank.valid s Z c = true) (ok : run q X Y Z a b c t = true) :
    supports q p r s x y z := by
  induction t generalizing X Y Z a b c with
  | cut =>
    have dh := shift_ok (height_ok q) hx hy hz
    rw [run,decide_eq_true_eq] at ok
    have bad : (((shift q.H X Y Z).b:ℤ):ℝ) < 0 := by exact_mod_cast ok
    exact (not_lt_of_ge (mul_nonneg hp (by positivity : (0:ℝ) ≤ 2^72)) (dh.2.trans_lt bad)).elim
  | pay m i j k l n f =>
    rw [run] at ok
    cases ea : a.item with
    | none => simp [ea] at ok
    | some u =>
      cases eb : b.item with
      | none => simp [ea,eb] at ok
      | some v =>
        cases ec : c.item with
        | none => simp [ea,eb,ec] at ok
        | some w =>
          simp only [ea,eb,ec] at ok
          have hh : (adjusted q u v w).ok x y z := by
            change q.ok x y z
            simpa only [Price.ok,hn,Bool.false_eq_true,if_false] using hp
          have pay := price_ok hx hy hz hh ok
          simp only [Price.claim,adjusted,Int.cast_sub,Int.cast_add] at pay
          unfold supports
          linarith only [pay,item_ok va ea hx,item_ok vb eb hy,item_ok vc ec hz]
  | x _ _ ih jh =>
    rw [run,Bool.and_eq_true] at ok
    exact (halves hx).elim
      (fun h => ih h hy hz (subbank va).2.1 vb vc ok.1)
      (fun h => jh h hy hz (subbank va).2.2 vb vc ok.2)
  | y _ _ ih jh =>
    rw [run,Bool.and_eq_true] at ok
    exact (halves hy).elim
      (fun h => ih hx h hz va (subbank vb).2.1 vc ok.1)
      (fun h => jh hx h hz va (subbank vb).2.2 vc ok.2)
  | z _ _ ih jh =>
    rw [run,Bool.and_eq_true] at ok
    exact (halves hz).elim
      (fun h => ih hx hy h va vb (subbank vc).2.1 ok.1)
      (fun h => jh hx hy h va vb (subbank vc).2.2 ok.2)
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.run_ok
