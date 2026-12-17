import SideSharpBill
import ScatterFastCheck

namespace Thomson.Prism.Route.Cash73.PackedPixel
open Thomson.Scatter Thomson.EarlyJet.Price74
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option Elab.async false

def balance (v : Nat → Int) : Tree → Int
 | .one i => v i
 | .join d a b => balance v a + (balance v b <<< (384*d))

theorem ordered {t : Tree} {s : Nat} {f : Nat → Nat}
    (h : matchesAt f s t = true) (v : Nat → Int) :
    balance v t <<< (384*s) = ((order t).map fun j => v j <<< (384*f j)).sum := by
  induction t generalizing s with
  | one i =>
    simp only [matchesAt,beq_iff_eq] at h
    simp only [order,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,balance,h]
  | join d a b ha hb =>
    rw [matchesAt,Bool.and_eq_true] at h
    rw [order,List.map_append,List.sum_append,← ha h.1,← hb h.2,balance]
    rw [show 384*(s+d) = 384*d + 384*s from by rw [Nat.mul_add,Nat.add_comm]]
    rw [Int.shiftLeft_add]
    simp only [Int.shiftLeft_eq,Int.add_mul]

theorem perm_sum {l r : List Int} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [List.sum_cons,ih]
  | swap x y t => simp only [List.sum_cons]; omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

def pack {α : Type} (g : Plan) (xs : List α) (d : α) (v : α → Int) :=
  balance (fun j => v (xs.getD j d)) g.t <<< (384*g.offset)

def layout {α : Type} (g : Plan) (xs : List α) (d : α) (f : α → Nat) :=
  fast xs.length g (fun j => f (xs.getD j d))

theorem packing {α : Type} {g : Plan} {xs : List α} {d : α} {f : α → Nat}
    (hg : layout g xs d f = true) (v : α → Int) :
    pack g xs d v = (xs.map fun z => v z <<< (384*f z)).sum := by
  simp only [layout,fast,Bool.and_eq_true,beq_iff_eq] at hg
  let a := fun j => xs.getD j d
  let b := fun z => v z <<< (384*f z)
  have h : (List.range xs.length).map a = xs := by
    apply List.ext_getElem (by simp)
    intro j _ hj
    rw [List.getElem_map,List.getElem_range]
    exact (List.getElem_eq_getD (h:=hj) d).symm
  have k : (order g.t).Perm (List.range xs.length) := by
    apply List.Perm.symm
    refine permutation List.nodup_range ?_ (by rw [List.length_range,counted,hg.1.2])
    intro j hj
    rw [← listed,hg.2,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact List.mem_range.mp hj
  rw [pack,ordered hg.1.1]
  refine (perm_sum (k.map (b ∘ a))).trans ?_
  rw [← List.map_map,h]

def blank : Element := ⟨0,0,0⟩
def addr (i : I) (z : Element) : Nat := frozen.w i z.l.val + frozen.w i z.r.val
def coeff (s : Fin 4) (z : Element) : Int := z.v * Fold.signed s z.l.val * Fold.signed s z.r.val
def spot (i : I) (j : Fin 19) := frozen.w i (j.val+1)
def weight (s : Fin 4) (p : Local) (k : Fin 4) (j : Fin 19) :=
  p.coeff k j * Fold.signed s (j.val+1)

def short (g h : Plan) (i : I) (p : Panel) (s : Fin 4) :=
  let y := fun k => pack h (List.finRange 19) 0 (weight s (all p.pole.pole.n) k)
  quadAt p.pole (y 0) (y 1) (y 2) (y 3) * (pack g p.terms blank (coeff s))^2
def together (g h : Plan) (i : I) (p : Panel) :=
  short g h i p 0 + short g h i p 1 + short g h i p 2 + short g h i p 3

theorem folded_pack {g h : Plan} {i : I} {p : Panel}
    (hg : layout g p.terms blank (addr i) = true)
    (hh : layout h (List.finRange 19) 0 (spot i) = true) :
    folded i p = together g h i p := by
  have eq (s : Fin 4) : short g h i p s = single i s p := by
    simp only [short,packing hg,packing hh]
    rfl
  rw [together,eq,eq,eq,eq]; rfl

theorem paid {g h : Plan} {i : I} {p : Panel} {n : Int}
    (hg : layout g p.terms blank (addr i) = true)
    (hh : layout h (List.finRange 19) 0 (spot i) = true)
    (hp : together g h i p % Fold.modulus = n) : value i [p] n := by
  simp only [value,tallyAt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Int.add_zero,folded_pack hg hh,hp]
end Thomson.Prism.Route.Cash73.PackedPixel
#print axioms Thomson.Prism.Route.Cash73.PackedPixel.paid
