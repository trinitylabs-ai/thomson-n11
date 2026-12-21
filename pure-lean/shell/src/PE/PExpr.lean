import PCode
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open Finset
namespace PCode
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
structure Atom where
  x : ℕ
  y : ℕ
  z : ℕ
  c : ℤ
def Atom.prod (a b : Atom) : Atom := ⟨a.x+b.x,a.y+b.y,a.z+b.z,a.c*b.c⟩
def Atom.ix (a : Atom) := a.x + 16*a.y + 256*a.z
def Atom.dx (a : Atom) (j : ℕ) := if j=0 then a.x else if j=1 then a.y else a.z
def cross (l m : List Atom) := l.flatMap fun a => m.map (a.prod)
def terms : E → List Atom
  | .const c => [⟨0,0,0,c⟩]
  | .x => [⟨1,0,0,1⟩]
  | .y => [⟨0,1,0,1⟩]
  | .z => [⟨0,0,1,1⟩]
  | .add a b => terms a ++ terms b
  | .mul a b => cross (terms a) (terms b)
def tot {R : Type} [AddCommMonoid R] (f : Atom → R) (l : List Atom) := (l.map f).sum
theorem tot_nil {R : Type} [AddCommMonoid R] (f : Atom → R) : tot f [] = 0 := rfl
theorem tot_cons {R : Type} [AddCommMonoid R] (f : Atom → R) (a : Atom) (l : List Atom) :
  tot f (a::l) = f a + tot f l := by simp [tot]
theorem tot_add {R : Type} [AddCommMonoid R] (f : Atom → R) (l m : List Atom) :
  tot f (l++m) = tot f l + tot f m := by simp [tot]
theorem tot_cross {R : Type} [CommSemiring R] (f : Atom → R)
    (h : ∀ a b, f (a.prod b) = f a * f b) (l m : List Atom) :
    tot f (cross l m) = tot f l * tot f m := by
  have aux (a : Atom) : tot f (m.map a.prod) = f a * tot f m := by
    induction m with
    | nil => simp [tot]
    | cons b m ih => rw [List.map_cons,tot_cons,tot_cons,ih,h,mul_add]
  induction l with
  | nil => simp [cross,tot]
  | cons a l ih =>
    change tot f (m.map a.prod ++ cross l m) = _
    rw [tot_add,aux,ih,tot_cons,add_mul]

theorem mass_terms (e : E) : tot (fun a => a.c.natAbs) (terms e) = mass e := by
  induction e with
  | add a b ia ib => rw [terms, tot_add, ia, ib, mass]
  | mul a b ia ib =>
    rw [terms,tot_cross _ (by intro i j; exact Int.natAbs_mul i.c j.c),ia,ib,mass]
  | _ => simp [terms,mass,tot]
theorem deg_terms (e : E) (j : ℕ) (hj : j ≤ 2) (t : Atom) (ht : t ∈ terms e) :
    t.dx j ≤ deg j e := by
  induction e generalizing t with
  | add a b ia ib =>
    rw [terms,List.mem_append] at ht
    rw [deg]
    exact ht.elim (fun h => le_max_of_le_left (ia _ h)) (fun h => le_max_of_le_right (ib _ h))
  | mul a b ia ib =>
    rw [terms,cross,List.mem_flatMap] at ht
    obtain ⟨s,hs,ht⟩ := ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    have hh := Nat.add_le_add (ia _ hs) (ib _ hr)
    rw [deg]
    rw [show (s.prod r).dx j = s.dx j + r.dx j by unfold Atom.dx; split_ifs <;> rfl]
    exact hh  | _ =>
    simp only [terms,List.mem_singleton] at ht
    subst t
    simp only [Atom.dx,deg]
    split_ifs <;> simp_all <;> omega

def val {R : Type} [CommRing R] (x y z : R) (a : Atom) : R :=
  a.c * x^a.x * y^a.y * z^a.z
def ev {R : Type} [CommRing R] (x y z : R) : E → R
  | .const c => c
  | .x => x
  | .y => y
  | .z => z
  | .add a b => ev x y z a + ev x y z b
  | .mul a b => ev x y z a * ev x y z b
theorem ev_eq {R : Type} [CommRing R] (x y z : R) (e : E) :
    ev x y z e = tot (val x y z) (terms e) := by
  induction e with
  | add a b ia ib => rw [terms,tot_add,← ia,← ib,ev]
  | mul a b ia ib =>
    rw [terms, tot_cross _ (by intros; simp only [Atom.prod,val, Int.cast_mul,pow_add]; ring),← ia,← ib,ev]
  | _ => simp [terms,ev,tot,val]
theorem ev_z (x y z : ℤ) (e : E) : evInt x y z e = ev x y z e := by
  induction e <;> simp_all only [evInt,ev,Int.cast_id]
end PCode
#print axioms PCode.ev_eq
