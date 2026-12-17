import EarlyJetJointScalar
namespace Thomson.EarlyJet.Kro.Joint.Bank
open Packet Packed
open Thomson.Radix.Panel (centered)
def part (z a n : Nat) :=
  centered lane cb n ((z >>> (lane*a)) &&& (2^(lane*n)-1))

def slice4 (g : List Nat) (p q : C) :=
  part (g.getD (atIdx p q) 0) 19 361

def pack2 (f : C → Int) :=
  Packed.horner ((src:Int)^19) (List.ofFn f)
def pack1 (f : C → Int) :=
  Packed.horner (src:Int) (List.ofFn f)

def turn (g : List Nat) (p q : C) :=
  pack2 fun r => part (g.getD (atIdx p r) 0) (atIdx q 0) 19
def cost (p q : C) :=
  tax p q * pack2 (fun r => pack1 (dead r)) +
  pack2 (tax p) * pack1 (dead q) +
  pack2 (tax q) * pack1 (dead p) +
  dead p q * pack2 (fun r => pack1 (tax r)) +
  pack2 (dead p) * pack1 (tax q) +
  pack2 (dead q) * pack1 (tax p)

def check4 (g : List Nat) (p q : C) : Bool :=
  bounded 127 361
    ⟨2*(slice4 g p q + turn g p q + turn g q p) + cost p q,2^126⟩ τ.toNat

theorem tax_limited : ∀ p q : C, -(2^119) ≤ tax p q ∧ tax p q ≤ 2^119 := by decide +kernel

end Thomson.EarlyJet.Kro.Joint.Bank
