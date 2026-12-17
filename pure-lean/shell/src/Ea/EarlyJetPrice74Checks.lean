import EarlyJetPrice74Int
import ShellPhysicalKLMenuInt
import ParityMap
import ShellPhysicalKLTable

namespace Thomson.EarlyJet.Price74
open Frame33 Frame33.KL PackedShell.Stencil
set_option maxRecDepth 25000
set_option maxHeartbeats 32000000

def Term.axis (t : Term) : Fin 4 :=
  if t.a=1 then 0 else if t.b=1 then 1 else if t.c=1 then 2 else 3
def Term.rho (t : Term) : Int := if t.deg = 0 then 64 else 1
def Term.fixed (t : Term) := if t.deg=0 then t.q else 0
def Term.first (t : Term) (p : Local) (j : Fin 19) :=
  if t.deg=1 then t.q * p.coeff t.axis j else 0
def Term.loss (t : Term) : Int :=
  t.rho * B + (t.q.natAbs:Int) * t.deg * 19
def Local.fixed (p : Local) := (p.terms.map Term.fixed).sum
def Local.first (p : Local) (j : Fin 19) :=
  (p.terms.map fun t => t.first p j).sum
def Local.loss (p : Local) := (p.terms.map Term.loss).sum

def fixed (d : Fin 55 → Local) := Frame33.Norm.total fun n => (d n).fixed
def grad (d : Fin 55 → Local) (j : Fin 19) :=
  Frame33.Norm.total fun n => (d n).first j
def totalLoss (d : Fin 55 → Local) := Frame33.Norm.total fun n => (d n).loss
def linear (d : Fin 55 → Local) : Int :=
  Frame33.Norm.total fun j => ((grad d j).natAbs:Int)
def Fees (d : Fin 55 → Local) : Prop :=
  (40596450508190617 + 33*10^4 - 138*10^9) * B^2 ≤
    (fixed d * B - linear d - totalLoss d) * 10^15
instance (d : Fin 55 → Local) : Decidable (Fees d) := by unfold Fees;infer_instance

def Accept (t : Term) (s : PackedShell.Stencil.Row) :=
  t.a = s.i ∧ t.b = s.j ∧ t.c = s.k ∧ t.d = s.l ∧
  ((t.q*s.d - s.c*B).natAbs : Int) ≤ t.rho * s.d
instance (t : Term) (s : PackedShell.Stencil.Row) : Decidable (Accept t s) :=
  by unfold Accept;infer_instance

def align : List Term → List PackedShell.Stencil.Row → Bool
  | [],[] => true
  | t::ts,s::ss => decide (Accept t s) && align ts ss
  | _,_ => false

def mix (e : Entry) (m : Frame33.Parity.Map) (i : Fin 4) (j : Fin 19) :=
 Frame33.Norm.total fun k => mZ e i k * Frame33.Parity.coefficient m k j

def Pass (e : Entry) (m : Frame33.Parity.Map) (p : Local) :=
  ∀ (i : Fin 4) (j : Fin 19),
    encl (4 * mix e m i j) m.den (dW e i) (nW e i) 1 0 (2*p.coeff i j-1)
instance (e : Entry) (m : Frame33.Parity.Map) (p : Local) : Decidable (Pass e m p) :=
  by unfold Pass;infer_instance
end Thomson.EarlyJet.Price74
