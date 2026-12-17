import ShellPhysicalKLMenuInt
import ShellPhysicalKLStencilBound

namespace Thomson.PackedShell.Stencil

open Finset
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

/-- Local exponents in physical order. Slots k and l were transposed
only for the packed power conversion. This sum uses standard order. -/
def summand (y : Fin 4 → ℝ) (p : Row) :=
  (p.c : ℝ)/p.d * (y 0 ^ p.i * y 1 ^ p.j * y 2 ^ p.k * y 3 ^ p.l)

theorem rows_sum (e : Entry) (y : Fin 4 → ℝ) {t : Tree}
    (ht : (rows t).all rational6 = true) :
    Q e t y = ((rows t).map (summand y)).sum := by
  unfold Q
  induction t with
  | tip p =>
    have h : deg p ≤ 6 ∧ 0 < p.d ∧ p.a = 0 ∧ p.b = 0 ∧ p.r = 0 := by
      rw [rows,List.all_cons,Bool.and_eq_true] at ht
      exact of_decide_eq_true ht.1
    simp [rows,treeValue,value,summand,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
  | fork l r hl hr =>
    rw [rows,List.all_append,Bool.and_eq_true] at ht
    rw [treeValue,rows,List.map_append,List.sum_append,hl ht.1,hr ht.2]

def Packet.price (p : Packet) (y : Fin 4 → ℝ) :=
  ((rows p.source).map (summand y)).sum + (p.guard:ℝ)/2^42

theorem Packet.degrees {p : Packet} (hp : p.test = true) :
    ∀t∈rows p.source, deg t ≤ 6 ∧ 0 < t.d ∧ t.a = 0 ∧ t.b = 0 ∧ t.r = 0 := by
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp hp t ht)

theorem Packet.price_eq {p : Packet} (hp : p.test = true)
    (e : Entry) (y : Fin 4 → ℝ) : p.price y = Q e p.source y + (p.guard:ℝ)/2^42 := by
  rw [Packet.price,rows_sum e y hp]

def term (n : Fin 55) (v : Fin 19 → ℝ) (r : ℝ) :=
  Native.cost (dot (Archive.chart r v (pick n).i) (Archive.chart r v (pick n).j))
def Packet.localPrice (p : Packet) (n : Fin 55) (v : Fin 19 → ℝ) (r : ℝ) :=
  p.price (project (pick n) (fun j => r*v j))

structure Packet.Paid (p : Packet) (n : Fin 55) : Prop where
  rational : p.test = true
  physical : ∀ {v : Fin 19 → ℝ}, lengthSq v = 1 → ∀ {r : ℝ}, 0 ≤ r →
    r ≤ 740000000002/10^12 → Cap (N11Shell.shellChart r v) (5668513/10000000) →
    Q (pick n) p.source (project (pick n) (fun j => r*v j)) + (p.guard:ℝ)/2^42 ≤ term n v r

theorem Packet.bound {p : Packet} {n : Fin 55} (hp : p.Paid n)
    {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ} (hr : 0 ≤ r)
    (hu : r ≤ 740000000002/10^12) (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    p.localPrice n v r ≤ term n v r := by
  rw [localPrice,p.price_eq hp.rational (pick n)]
  exact hp.physical hv hr hu hc

theorem listed {m : Fin 55 → Packet} {active : Finset (Fin 55)}
    (hm : ∀i∈active, (m i).Paid i)
    {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ} (hr : 0 ≤ r)
    (hu : r ≤ 740000000002/10^12) (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    (∑ i ∈ active, (m i).localPrice i v r) + (∑ i ∈ activeᶜ, term i v r) ≤
        energy (N11Shell.shellChart r v) + 33/10^11 := by
  have h := sum_le_sum (s:=active) (fun i hi => Packet.bound (hm i hi) hv hr hu hc)
  refine (add_le_add h (le_refl _)).trans ?_
  rw [sum_add_sum_compl]
  exact price_transfer hv hr (hu.trans (by norm_num)) hc (fun i => by
    rw [term,radial_pair (valid_pick i)])

theorem complete {m : Fin 55 → Packet} (hm : ∀ i, (m i).Paid i)
    {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ} (hr : 0 ≤ r)
    (hu : r ≤ 740000000002/10^12) (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    (∑ i, (m i).localPrice i v r) ≤ energy (N11Shell.shellChart r v) + 33/10^11 := by
  simpa only [compl_univ,sum_empty,add_zero] using listed (active:=univ) (m:=m) (fun i _ => hm i) hv hr hu hc

end
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.Packet.degrees
#print axioms Thomson.PackedShell.Stencil.complete
