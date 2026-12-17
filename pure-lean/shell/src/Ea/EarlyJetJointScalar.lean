import EarlyJetJointPanel
import EarlyJetX16

namespace Thomson.EarlyJet.Kro.Joint.Bank
open Packet Packed
def atIdx (p q : C) := 19 + (19*p.val + q.val)
def ink (x : List (List Int)) (p q : C) := (x.getD p.val []).getD q.val 0
def m3 (p : C) : List (List Int) :=
    ([Packed.m0,Packed.m1,Packed.m2,Packed.m3,Packed.m4,Packed.m5,Packed.m6,Packed.m7,
      Packed.m8,Packed.m9,Packed.m10,Packed.m11,Packed.m12,Packed.m13,Packed.m14,Packed.m15,
      Packed.m16,Packed.m17,Packed.m18] : List (List (List Int))).getD p.val []
def pol2 (p q : C) := (ink g2data p q * R^2)/(4 * scale^4)
def pol3 (p q r : C) := (ink (m3 p) q r * R^2 * 2200001)/(60000000 * scale^5)
def dead (p q : C) : Int := if p=q then 1 else 0
def funds : Int := 200000000000000000000000000
def tax (p q : C) := pol2 p q - funds*dead p q

def τ : Int := 10000000000000000000
def err2 (g : List Nat) (p q : C) :=
  fetch g p.val q.val + pol2 p q
def err3 (g : List Nat) (p q r : C) :=
  2*fetch g p.val (atIdx q r) + pol3 p q r
def cyc3 (g : List Nat) (p q r : C) :=
  err3 g p q r + err3 g q r p + err3 g r p q
def err4 (g : List Nat) (p q r s : C) :=
  2 * fetch g (atIdx p q) (atIdx r s) + (tax p q * dead r s + tax r s * dead p q)
def cyc4 (g : List Nat) (p q r s : C) :=
  err4 g p q r s + err4 g p r q s + err4 g q r p s
def ok2 (g : List Nat) := ∀ p q : C, -τ ≤ err2 g p q ∧ err2 g p q ≤ τ
def ok3 (g : List Nat) (p : C) := ∀ q r : C, -τ ≤ cyc3 g p q r ∧ cyc3 g p q r ≤ τ
def ok4 (g : List Nat) (p q : C) := ∀ r s : C, -τ ≤ cyc4 g p q r s ∧ cyc4 g p q r s ≤ τ
instance (g) : Decidable (ok2 g) := by unfold ok2;infer_instance
instance (g p) : Decidable (ok3 g p) := by unfold ok3;infer_instance
instance (g p q) : Decidable (ok4 g p q) := by unfold ok4;infer_instance
end Thomson.EarlyJet.Kro.Joint.Bank
