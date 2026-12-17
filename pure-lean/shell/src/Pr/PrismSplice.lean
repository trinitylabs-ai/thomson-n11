import PrismReduce
/-! The sum is defined on the original signed polynomial data. The picked
natural residues on the right can be obtained in chunks of arbitrary size,
including unequally sized chunks. No leaf depends on an off-kernel oracle. -/
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74 Thomson.DigitRoute

def stage (i : I) (s : Fin 4) (p : Local) := Fold.evaluate i s p 0 30
def packet (i : I) (p : Local) :=
  stage i 0 p + stage i 1 p + stage i 2 p + stage i 3 p
def cost (d : Fin 55 → Local) (i : I) (l : List (Fin 55)) :=
  (l.map fun j => packet i (d j)).sum

theorem combine {x y : Int} {u v w : Nat}
    (hx : Same x (u:Int)) (hy : Same y (v:Int))
    (h : wrapNat (384*23557) (u+v) = w) : Same (x+y) (w:Int) := by
  rw [← h,wrap_correct]
  exact (hx.add hy).trans (residue (u+v)).symm

theorem take_prefix {α : Type} (xs : List α) (l k : Nat) :
    xs.take (l+k) = xs.take l ++ (xs.drop l).take k := by
  induction l generalizing xs with
  | zero => simp
  | succ l ih => cases xs <;> simp [Nat.succ_add,ih]

theorem join {i : I} {s : Fin 4} {p : Local} {l k u v w : Nat}
    (hl : Same (Fold.evaluate i s p 0 l) (u:Int))
    (hr : Same (Fold.evaluate i s p l k) (v:Int))
    (h : wrapNat (384*23557) (u+v) = w) :
    Same (Fold.evaluate i s p 0 (l+k)) (w:Int) := by
  have hx : Fold.evaluate i s p 0 (l+k) =
      Fold.evaluate i s p 0 l + Fold.evaluate i s p l k := by
    simp only [Fold.evaluate, List.drop_zero, take_prefix, Fold.bill, List.map_append,
      List.sum_append]
  rw [hx]
  exact combine hl hr h

theorem point {d : Fin 55 → Local} {i : I} {n : Fin 55} {a b c e w : Nat}
    (h0 : Same (stage i 0 (d n)) (a:Int)) (h1 : Same (stage i 1 (d n)) (b:Int))
    (h2 : Same (stage i 2 (d n)) (c:Int)) (h3 : Same (stage i 3 (d n)) (e:Int))
    (h : wrapNat (384*23557) (a+b+c+e) = w) : Same (cost d i [n]) (w:Int) := by
  have hj := ((h0.add h1).add h2).add h3
  rw [← h,wrap_correct]
  have hs : cost d i [n] = packet i (d n) := by simp [cost]
  rw [hs]
  exact hj.trans (residue (a+b+c+e)).symm

theorem span {d : Fin 55 → Local} {i : I} {l r : List (Fin 55)} {u v w : Nat}
    (hl : Same (cost d i l) (u:Int)) (hr : Same (cost d i r) (v:Int))
    (h : wrapNat (384*23557) (u+v) = w) :
    Same (cost d i (l++r)) (w:Int) := by
  have hx : cost d i (l++r) = cost d i l + cost d i r := by
    simp only [cost,List.map_append,List.sum_append]
  rw [hx]
  exact combine hl hr h

end Thomson.Prism.Route.Fold.U
#print axioms Thomson.Prism.Route.Fold.U.join
#print axioms Thomson.Prism.Route.Fold.U.point
#print axioms Thomson.Prism.Route.Fold.U.span
