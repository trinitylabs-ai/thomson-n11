import PrismFast
import PrismBook
import PrismLiteral

namespace Thomson.Prism.Route.Spin42
open Thomson.Radix

def orient (a j : Nat) : Int := if ((a >>> j) % 2 == 1) then -1 else 1
def axes (m : Basis) (s : Fin 4) (a : Nat) :=
  (List.range m.n).all fun j =>
    orient a j == (-1 : Int)^((s.val%2)*ev (key m j) fst + (s.val/2)*ev (key m j) snd)
def regular (m : Basis) :=
  decide (m.n ≤ 400) && (List.range m.n).all (slim m)

def one (m : Basis) (a x y : Nat) :=
  (List.range m.n).all fun j =>
    Panel.read 64 58 y j == orient a j * Panel.read 64 58 x j
def aligned (m : Basis) (a : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | x::xs, y::ys => one m a x y && aligned m a xs ys
  | _,_ => false

theorem join {m : Basis} {a : Nat} {x y u v : List Nat}
    (h : aligned m a x y = true) (g : aligned m a u v = true) :
    aligned m a (x++u) (y++v) = true := by
  induction x generalizing y with
  | nil => cases y with
    | nil => exact g
    | cons => contradiction
  | cons x xs ih =>
    cases y with
    | nil => contradiction
    | cons y ys =>
      rw [aligned,Bool.and_eq_true] at h
      rw [List.cons_append,List.cons_append,aligned,Bool.and_eq_true]
      exact ⟨h.1,ih h.2⟩
end Thomson.Prism.Route.Spin42
#print axioms Thomson.Prism.Route.Spin42.join
