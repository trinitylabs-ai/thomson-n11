import EarlyJetJointPanel

namespace Thomson.EarlyJet.Kro.Joint.Bank
open Thomson.Radix.Panel (tile)

def stripe (w h v : Nat) : Int :=
  let k := w * 379
  let s := w * 380
  let z := (v &&& (2^(w*h)-1)) * tile k h
  (((z &&& ((2^w-1)*tile s h)):Nat):Int) - (2^bits*tile s h : Nat)

def dilate (i h : Nat) (x : Col) :=
  let v := if i < 19 then x.2.1 >>> (lane*i) else x.2.2 >>> (lane*(i-19))
  x.1 * stripe lane h v * padded x

def quick (l : List Col) (i : Nat) (g : List Nat) : Prop :=
  g.length = 19 ∧ i+19 ≤ 380 ∧ (i=0 ∨ 19≤i) ∧
  g.all (Thomson.Radix.Panel.fits lane cb 380) = true ∧
  (l.map (dilate i 19)).sum = target g
instance (l : List Col) (i : Nat) (g : List Nat) : Decidable (quick l i g) := by
  unfold quick;infer_instance

end Thomson.EarlyJet.Kro.Joint.Bank
