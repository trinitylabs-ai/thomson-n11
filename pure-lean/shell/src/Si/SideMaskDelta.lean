import SideMaskProof42
import SideMaskDeltaInt

namespace Thomson.PackedShell.SideMask6
open Convolution

theorem exchange {a b c d : Nat} (hab : compareRaw a b = true)
    (same : a + d = c + b) : compareRaw c d = true := by
  simp only [compareRaw, Bool.and_eq_true, beq_iff_eq] at hab ⊢
  have e : c - d = a - b := by omega
  rw [e]
  exact ⟨by omega, hab.2⟩

theorem gapSq (a b : Nat) :
    gapWord a b * gapWord a b + 2 * (a * b) = a*a + b*b := by
  rcases le_total a b with l|l
  · have e : gapWord a b + a = b := by unfold gapWord; omega
    nlinarith only [congrArg (fun t : Nat => t*t) e,
      congrArg (fun t : Nat => a*t) e]
  · have e : gapWord a b + b = a := by unfold gapWord; omega
    nlinarith only [congrArg (fun t : Nat => t*t) e,
      congrArg (fun t : Nat => b*t) e]

theorem singleSquare {x : Ends} {b d p q : Bank} (hc : valid x = true)
    (hb : FitsBank b) (hd : FitsBank d) (hp : FitsBank p) (hq : FitsBank q)
    (hs : paired x b d p q = true) (ht : accepts x = true) : Reserve.Shift b d p q := by
  have h := ht
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨ep,en⟩,_⟩ := h
  obtain ⟨l,r⟩ := paired_ok hs
  have g := gapSq x.lp x.ln
  refine packedShift hc hb hd hp hq ?_ ?_ ht
  · unfold Reserve.lo
    rw [←ep,←en]
    exact exchange l (by omega)
  · unfold Reserve.hi
    rw [←ep,←en]
    exact exchange r (by omega)
end Thomson.PackedShell.SideMask6
#print axioms Thomson.PackedShell.SideMask6.singleSquare
