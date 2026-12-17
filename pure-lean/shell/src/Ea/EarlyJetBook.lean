import EarlyJetDigits
import EarlyJetPackedChecks
namespace Thomson.EarlyJet.Packed
open Packet
set_option maxHeartbeats 1200000

structure Register : Prop where
  site : ∀ i, checkSite i (sites i)
  pair : ∀ e ∈ data, validPair e ∧ -2*scale ≤ e.c ∧ e.c ≤ 2*scale
  pay : ∀ i, g4 i ≤ 103*m

theorem Register.siteOK (h : Register) (i : S) : siteSmall (sites i) :=
  fun k => (h.site i k).1
theorem Register.pairOK (h : Register) (e : PairRow) (he : e ∈ data) : ok e := by
  obtain ⟨⟨_,hl,hr,_,_,_,_,a,b,c,d,f,g,_⟩,hc,hd⟩ := h.pair e he
  exact ⟨hl,hr,abs_le.mpr ⟨hc,hd⟩,by rw [abs_of_pos (by omega)];exact b,
    by rw [abs_of_pos (by omega)];exact d, by rw [abs_of_pos (by omega)];exact g⟩

def lineEntry (e : PairRow) (p : C) := e.k₁ * TL e p

theorem lineEq (h : Register) :
    item g1data = fun p => send (fun e => lineEntry e p) := by
  apply recover1 lin.1
  · intro p
    have b := sizeSum (l:=data) (fun e => lineEntry e p) (10^42)
      (fun e he => (sizes p p p h.siteOK (h.pairOK _ he)).1)
    rw [typing.2] at b
    exact b.trans (by decide +kernel)
  · unfold send
    rw [lin.2.1,matchSum1]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    rw [linear, ← matchTL e (h.pairOK _ he)]
    simp only [code,lineEntry,mul_assoc,← Finset.mul_sum]

theorem quadEq (h : Register) :
    entry g2data = fun p q => send (fun e => quadM e sites p q) := by
  apply recover part2.1
  · intro p q
    have b := sizeSum (l:=data) (fun e => quadM e sites p q) (10^84)
      (fun e he => (sizes p p q h.siteOK (h.pairOK _ he)).2.1)
    rw [typing.2] at b
    exact b.trans (by decide +kernel)
  · unfold send
    rw [part2.2,matchSum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    exact (matchAll e sites h.siteOK (h.pairOK _ he)).1.symm

theorem cubEq (h : Register) (p : C) (m3 : List (List ℤ))
    (hl : valid m3 = true) (he : flat m3 = send (cubic sites p)) :
    entry m3 = fun q r => send (fun e => cubicM e sites p q r) := by
  apply recover hl
  · intro q r
    have b := sizeSum (l:=data) (fun e => cubicM e sites p q r) (10^105)
      (fun e he => (sizes p q r h.siteOK (h.pairOK _ he)).2.2)
    rw [typing.2] at b
    exact b.trans (by decide +kernel)
  · unfold send
    rw [he,matchSum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    exact ((matchAll e sites h.siteOK (h.pairOK _ he)).2 p).symm

end Thomson.EarlyJet.Packed
