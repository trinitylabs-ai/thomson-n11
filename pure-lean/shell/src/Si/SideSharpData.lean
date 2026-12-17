import SidePrefixPlaneData

namespace Thomson.Frame33.Collar

structure Contact where
  pole : Pole
  d : Int
  e : Int
  j : Int
  k : Int

def coeffCheck (a u d j : Int) : Prop :=
  0 < j ∧ j ≤ 2^17 ∧ 144*j * (2451*a - 500*(u+1)) ≥ 2^40*60000 ∧
  d.natAbs ≤ 2^21 ∧ a ≤ 2^24
instance (a u d j : Int) : Decidable (coeffCheck a u d j) := by
  unfold coeffCheck
  infer_instance
def proper (p : Contact) : Prop :=
  good p.pole ∧ coeffCheck p.pole.a p.pole.u p.d p.j ∧
  coeffCheck p.pole.e p.pole.v p.e p.k
instance (p : Contact) : Decidable (proper p) := by
  unfold proper
  infer_instance
theorem pole_good {p : Contact} (h : proper p) : good p.pole := h.1
end Thomson.Frame33.Collar
#print axioms Thomson.Frame33.Collar.pole_good
