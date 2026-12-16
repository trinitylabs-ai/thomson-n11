import PriceScalar
import JointData
namespace Thomson.Radix.Small
open Thomson.GridPoly Thomson.MarkedChord Thomson.FixedRows.B6.Bank Collection
structure Site where
  den : Nat
  base : Int
  mark : Poly
  coeff : Poly
  offset : Joint.R
def Site.row (a : Site) : Vec := (0,a.base) :: (seq mapM 1 a.mark ++ seq id 649 a.coeff)
def Site.offsetForm (a : Site) (l h : Nat) :=
  plus (prod (C a.base a.den) edgeVar)
    (prod (C l Q) (atFrac (powerCoeffs (0::a.mark)) a.den (phase l h)))
def dotGrid := minus (C 1) (prod (C 1 2) (prod edgeVar edgeVar))
def Site.ok (a : Site) (l h : Nat) (t : Arm) :=
  0 < a.den ∧ 0 < a.offset.d ∧ a.mark.length ≤ 49 ∧ a.coeff.length ≤ 17 ∧
  test (a.den*t.1) [t,(a.den,Radix.scale (-1) a.row)] ∧
  zero (minus (a.offsetForm l h) (prod edgeVar (atFrac a.offset.p a.offset.d dotGrid))) = true
instance (a : Site) (l h : Nat) (t : Arm) : Decidable (a.ok l h t) := by unfold Site.ok;infer_instance

structure Normal where
  a0 : Joint.R
  a1 : Joint.R
  a2 : Joint.R
  a3 : Joint.R
  a4 : Joint.R
  b0 : Joint.R
  b1 : Joint.R
  b2 : Joint.R
  c0 : Joint.R

def Normal.stable (n : Normal) (l h : Int) :=
  Joint.lb n.a0 100 l h [h] && Joint.lb n.a1 (-49) l h [h] && Joint.ub n.a1 (-41) l h [h] &&
  Joint.lb n.a2 (-98) l h [h] && Joint.lb n.a3 274 l h [h] && Joint.ub n.a3 294 l h [h] &&
  Joint.lb n.a4 414 l h [h] && Joint.lb n.b0 (-103) l h [h] && Joint.lb n.b1 720 l h [h] &&
  Joint.ub n.b1 760 l h [h] && Joint.lb n.b2 2250 l h [h] && Joint.lb n.c0 390 l h [h]

def ref : Joint.R := ⟨[30,-45,-98,284,414],1⟩
theorem ref_ok : Joint.lb ref 0 (-10000000) 10000001
    [-8750000,-7500000,-6250000,-5000000,0,2500000,5000000,10000001] = true := by decide +kernel
end Thomson.Radix.Small
