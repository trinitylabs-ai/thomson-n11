import SideCashInt73
import BatchPrismEnd
import PrismSeal
import SideSharp

namespace Thomson.Prism.Route.Cash73
open Finset Thomson.EarlyJet.Price74 Thomson.Frame33 Thomson.Frame33.Collar
noncomputable section
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

def fixed (k : Int) : Poly := [([],k)]
def slotP (p : Contact) (j : Fin 4) := linear (all p.pole.n) j
def dotP (m n : ℤ) (x y : Poly) := amplify (m*8) x ++ amplify (n*8) y
def normP (x y : Poly) := pw (amplify 8 x) 2 ++ pw (amplify 8 y) 2
def legP (a d j : ℤ) (m n : Poly) :=
  amplify (-(2^40*gauge)) m ++ amplify ((a-2*d)*2^39) n ++
    amplify j (pw (m ++ fixed (6*d*gauge)) 2)
def cutP (p : Contact) :=
  fixed (p.pole.k*gauge^2*2^40) ++
  legP p.pole.a p.d p.j (dotP p.pole.b p.pole.w (slotP p 0) (slotP p 1))
    (normP (slotP p 0) (slotP p 1)) ++
  legP p.pole.e p.e p.k (dotP p.pole.t p.pole.w (slotP p 2) (slotP p 3))
    (normP (slotP p 2) (slotP p 3))
def elemP (t : Element) : Poly := [([t.l,t.r],t.v)]
def tilt (p : Panel) : Poly := sumP elemP p.terms
def sliceP (p : Panel) := mul (cutP p.pole) (mul (tilt p) (tilt p))
def shot : Poly := sumP sliceP collection

theorem fixedDeg (k : Int) (n : ℕ) : degree (fixed k) n := by simp [fixed,degree]
theorem slotDeg (p : Contact) (j : Fin 4) : degree (slotP p j) 1 := deg_linear _ _
theorem legDeg (a d j b w : ℤ) {x y : Poly} (hx : degree x 1) (hy : degree y 1) :
    degree (legP a d j (dotP b w x y) (normP x y)) 2 := by
  have hm : degree (dotP b w x y) 1 := deg_plus (deg_scale _ hx) (deg_scale _ hy)
  have hn : degree (normP x y) 2 :=
    deg_plus (deg_pw (deg_scale 8 hx) 2) (deg_pw (deg_scale 8 hy) 2)
  exact deg_plus (deg_plus (deg_scale _ (deg_weaken hm (by decide))) (deg_scale _ hn))
    (deg_scale _ (deg_pw (deg_plus hm (fixedDeg _ 1)) 2))
theorem cutDeg (p : Contact) : degree (cutP p) 2 :=
  deg_plus (deg_plus (fixedDeg _ 2) (legDeg _ _ _ _ _ (slotDeg p 0) (slotDeg p 1)))
    (legDeg _ _ _ _ _ (slotDeg p 2) (slotDeg p 3))
theorem tiltDeg (p : Panel) : degree (tilt p) 2 :=
  deg_all fun t _ => by simp [elemP,degree]
theorem shotDeg : degree shot 6 :=
  deg_all fun t _ => deg_mul (cutDeg t.pole) (deg_mul (tiltDeg t) (tiltDeg t))

theorem fixedSize (k : Int) : size (fixed k) = k.natAbs := by simp [fixed,size]
theorem cutSize (p : Contact) : size (cutP p) = quadMass p := by
  simp only [cutP,legP,dotP,normP,size_plus,amplify,size_shift,size_pw,slotP,lin_size,
    fixedSize,quadMass,legMass]
  <;> rfl
theorem tiltSize (p : Panel) : size (tilt p) = (p.terms.map fun t => t.v.natAbs).sum := by
  simp only [tilt,plus_size,elemP,size,Nat.add_zero]
theorem sliceSize (p : Panel) (h : meets p) : size (sliceP p) ≤ 2^171*(2^60)^2 := by
  rw [sliceP,size_mul,size_mul,cutSize,tiltSize,pow_two]
  exact Nat.mul_le_mul h.2.1 (Nat.mul_le_mul h.2.2 h.2.2)
private theorem groupSize (L : List Panel) (hh : ∀ p ∈ L, meets p) :
    size (sumP sliceP L) ≤ L.length*(2^171*(2^60)^2) := by
  induction L with
  | nil => simp [sumP,size]
  | cons p t ih =>
    rw [show sumP sliceP (p::t) = sliceP p ++ sumP sliceP t from List.flatMap_cons,
      size_plus,List.length_cons,Nat.succ_mul,Nat.add_comm (size _)]
    exact Nat.add_le_add (ih fun a ha => hh a (List.mem_cons_of_mem _ ha))
      (sliceSize p (hh p List.mem_cons_self))
theorem shotSize : size shot ≤ 32*(2^171*(2^60)^2) :=
  (groupSize collection covered).trans (Nat.mul_le_mul_right _ count)

theorem fixedEval {K : Type} [CommRing K] (x : Letter → K) (k : ℤ) :
    evl x (fixed k) = (k:K) := by simp [fixed,evl,weigh,atWord]
theorem pixelEval (i : I) (s : Fin 4) (t : Element) :
    evl (alt s (stamp i)) (elemP t) = pixel i s t := by
  simp only [elemP,evl,weigh,atWord,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,add_zero,stamp,χ,bits,scalar,alt,Fold.signed,pixel,
    Int.shiftLeft_eq,Fold.huge,Int.cast_id,Nat.cast_pow,Nat.cast_ofNat,pow_mul,pow_add]
  ring
theorem entryEval (i : I) (s : Fin 4) (p : Contact) (j : Fin 4) :
    evl (alt s (stamp i)) (slotP p j) = Fold.coord i s (all p.pole.n) j := by
  rw [slotP,linear_eval,Fold.coord,List.finRange,List.map_ofFn,List.sum_ofFn]
  apply sum_congr rfl
  intro k _
  simp only [stamp,Int.shiftLeft_eq,Function.comp_apply,Fin.val_succ,Fold.huge,alt,
    χ,scalar,bits,Fold.signed,Int.cast_id,Nat.cast_pow,Nat.cast_ofNat,pow_mul,mul_assoc]
theorem singleEval (i : I) (s : Fin 4) (p : Panel) :
    evl (alt s (stamp i)) (sliceP p) = single i s p := by
  simp only [sliceP,times_ev,tilt,sumP_eval,pixelEval,cutP,legP,normP,dotP,plus,scalar_ev,
    entryEval,powers,fixedEval,Int.cast_id,single,quadAt,linCharge]
  simp only [pow_two,mul_assoc]
def billAt (i : I) (s : Fin 4) := bill i s collection
theorem stampShot (i : I) (s : Fin 4) : evl (alt s (stamp i)) shot = billAt i s := by
  simp only [shot,sumP_eval,singleEval,billAt,bill]
theorem realCut (u : Dir) (p : Contact) :
    evl (pluck u) (cutP p) =
      (gauge:ℝ)^2 * 2^40 * sharp p (fun j => (8/25:ℝ)*(all p.pole.n).y u j) := by
  simp only [cutP,legP,dotP,normP,plus,scalar_ev,slotP,powers,linear_real,fixedEval,sharp,
    Thomson.Frame33.Collar.debit,gauge]
  push_cast
  ring
theorem shotOK (u : Dir)
    (h : ∀ t ∈ collection, 0 ≤ sharp t.pole (fun j => (8/25:ℝ)*(all t.pole.pole.n).y u j)) :
    0 ≤ evl (pluck u) shot := by
  rw [shot,sumP_eval]
  apply List.sum_nonneg
  intro y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  rw [sliceP,times_ev,times_ev,realCut]
  exact mul_nonneg (mul_nonneg (by positivity) (h z hz)) (mul_self_nonneg _)
end
end Thomson.Prism.Route.Cash73
#print axioms Thomson.Prism.Route.Cash73.shotDeg
#print axioms Thomson.Prism.Route.Cash73.shotSize
#print axioms Thomson.Prism.Route.Cash73.stampShot
#print axioms Thomson.Prism.Route.Cash73.shotOK
