import PairModelMixedRaw
import PairModelUntouchedRaw

/-! Conversion of one unmarked marginal and one marked marginal to
the signed reciprocal coordinates of any T24 window.  Integer identities
are checked before specializing the polynomial to an actual chord. -/
namespace Thomson.Radix.Wire
open Collection

def Q : Nat := 10^24
def S : Nat := 32 * Q^2

structure Data where
  L : Nat
  H : Nat
  mark : Nat → Vec

def Data.line (u : Data) : Vec :=
  [(0,(u.L:Int)+u.H),(1,(u.H:Int)-u.L)]
def mul2 (x y : Vec) : Vec :=
  x.flatMap fun a => y.flatMap fun c => scale (a.2*c.2) (Curve.products a.1 c.1)
def Data.sq (u : Data) : Vec :=
  (0,((16*Q^2:Nat):Int)) :: scale (-1) (mul2 u.line u.line)

def Data.step (u : Data) (k : Nat) : Vec :=
  scale 2 (mul2 u.sq (u.mark (k+1))) ++ scale (-((S^2:Nat):Int)) (u.mark k)

def valid (u : Data) : Prop :=
  0 < u.L ∧ u.L < u.H ∧ u.mark 0 = u.line ∧
  certificate (2^1200) (mul2 u.sq u.line) (u.mark 1) ∧
  ∀ i : Fin 3, certificate (2^1200) (u.step i.val) (u.mark (i.val+2))
instance (u : Data) : Decidable (valid u) := by unfold valid; infer_instance

def Data.factor (u : Data) := ((u.H+u.L)*2*u.L:Nat)
def Data.recode (u : Data) (i : Nat) : Vec :=
  if i = 0 then [(0,2*(u.L:Int)), (600,(u.L:Int)-u.H)] else [(599+i,(u.H:Int)+u.L)]
def Data.marked (u : Data) (k : Nat) : Vec :=
  scale ((S^(4-k):Nat):Int) (Mixed.push u.recode (u.mark k))

def glob (k : Nat) : Vec :=
  (Curve.pivot (Mixed.polar k)).map fun a => (if a.1 = 0 then 0 else 550+a.1,a.2)
def Data.width (u : Data) : Nat := (8^4)*S^4*u.factor
def Data.margin (u : Data) (k : Nat) : Vec :=
  scale ((8^(4-k)*S^4*u.factor:Nat):Int) (glob k)
def incident (k : Nat) : Nat := if k = 0 then 0 else 648+k
def Data.row (u : Data) (k : Nat) : Vec :=
  scale 55 (u.margin k) ++ scale (-(8:Int)^4) (u.marked k) ++
  [(incident k,-18*(u.width:Int))]

def sort : Vec → Vec
  | [] => []
  | a::v => join 2000 [a] (sort v)
def same (a b : Vec) :=
  (join 2000 (sort a) (sort (scale (-1) b))).all (fun t => t.2 == 0) = true
instance (a b : Vec) : Decidable (same a b) := by unfold same; infer_instance

def covered (u : Data) :=
  ∀ k : Fin 5, ((u.mark k.val).all (fun a => decide (a.1 ≤ 49)) = true ∧
    (Curve.pivot (Mixed.polar k.val)).all (fun a => decide (a.1 ≤ 49)) = true)
instance (u : Data) : Decidable (covered u) := by unfold covered; infer_instance

def matched (u : Data) (f : Factor) (c : Vec) (a : Arm) : Prop :=
  0 < a.1 ∧ c.all (fun t => decide (t.1 ≤ 4)) = true ∧
    same (scale (a.1:Int) (Mixed.push u.row c))
      (scale ((110 * f.den^2 * u.width:Nat):Int) a.2)
instance (u : Data) (f : Factor) (c : Vec) (a : Arm) : Decidable (matched u f c a) := by
  unfold matched; infer_instance
end Thomson.Radix.Wire
