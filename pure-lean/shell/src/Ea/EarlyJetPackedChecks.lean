import EarlyJetCompactData
namespace Thomson.EarlyJet.Packed
open Packet
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def pairs := (List.finRange 11).flatMap (fun i =>
  ((List.finRange 11).filter fun j => decide (i < j)).map (Prod.mk i))

theorem typing : data.map (fun e => (e.i,e.j)) = pairs ∧ data.length = 55 :=
  by decide +kernel

theorem denom : (∀ i : S, 0 < den i ∧ ∀ k : V,
    mul i k * (Thomson.Frame33.atRow i k).d = den i) ∧
    ∀ i : C, 39*Ω ≤ 1000*weight i ∧ weight i ≤ 4*Ω := by decide +kernel

theorem floor0 : g0 = 4059645050819062077228 := by decide +kernel

theorem lin : small (10^108) g1data = true ∧ horner radix g1data = send linear ∧
    (g1data.map fun a => a^2).sum * 10^18 ≤ 216^2*scale^4 :=
  by decide +kernel

def el (i j : C) := (g2data.getD i.val []).getD j.val 0

theorem tax : taxes.sum ≤ 361*m ∧ ∀ i : S, fourths.getD i.val 0 ≤ 103*m :=
  by decide +kernel

theorem row : ∀ i : C, (∀ j : C, el i j = el j i) ∧
    (el i i - isum (fun j : C => if i=j then 0 else ((el i j).natAbs:Int)))*Ω ≥
      weight i * (2 * scale^4) := by decide +kernel

theorem part2 : valid g2data = true ∧ flat g2data = send (quad sites) :=
  by decide +kernel

end Thomson.EarlyJet.Packed
