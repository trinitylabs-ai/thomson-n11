import ShellPhysicalEntries
/- This check gives the 19 by 19 frame norm, using intervals with an
integer floor for each of the 33 terms.  There is no floating-point
rounding here.  The additive 33 in cost is charged before taking abs. -/
namespace Thomson.Frame33.Norm
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def grid : Int := 1000000000000000000000
def val (r : Row) (j : Fin 19) := r.a.getD j.val 0
def piece (r : Row) (j k : Fin 19) :=
  grid * val r j * val r k / (r.d * r.d)
def total {n : Nat} (f : Fin n → Int) := ((List.finRange n).map f).sum
def fit (j k : Fin 19) :=
  total fun i : Fin 11 => total fun a : Fin 3 => piece (atRow i a) j k
def loss (j k : Fin 19) := fit j k - if j = k then grid else 0
def cost (j k : Fin 19) : Int := max (-(loss j k)) (loss j k + 33)
def costRow (j : Fin 19) := total (cost j)

theorem bound : ∀ j, costRow j ≤ 73796064 := by decide +kernel

theorem sharp : ¬ (costRow 9 ≤ 73796063) := by decide +kernel
end Thomson.Frame33.Norm
#print axioms Thomson.Frame33.Norm.bound
#print axioms Thomson.Frame33.Norm.sharp
