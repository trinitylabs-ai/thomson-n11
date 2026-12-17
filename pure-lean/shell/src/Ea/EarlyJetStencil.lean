import EarlyJetBin
namespace Thomson.EarlyJet.Kro

/-- A slot with a positive integer multiplicity. The projections onto
all monomials and all squares share the same slot list. -/
structure Term where
  idx : Nat
  mul : Int

abbrev Stencil := List Term

def support (d : Nat) (l : Stencil) :=
  l.all fun h => decide (h.idx%9 + h.idx/9%9 + h.idx/81 ≤ d ∧ 0 < h.mul)

def weighted (w : Nat) (l : Stencil) : Word :=
  l.foldr (fun h r => r.sum (mono w h.mul h.idx)) Word.zero

def entry (w : Nat) (l : Stencil) (z : List Int) : Word :=
  (l.zip z).foldr (fun h r => r.sum (mono w h.2 h.1.idx)) Word.zero

def norm (l : Stencil) (z : List Int) : Int :=
  (l.zip z).foldr (fun h r => r + (40320 * h.2 ^ 2 + h.1.mul - 1)/h.1.mul) 0

def normWord (w : Nat) : Word :=
  (((b00 w).sq.sum (b01 w).sq).sum (b02 w).sq).sum (b03 w).sq

def sumWord (w : Nat) : Word :=
  (((b00 w).sum (b01 w)).sum (b02 w)).sum (b03 w)

def fromOne (w : Nat) : Nat → Word
  | 0 => .one 1
  | m+1 => (fromOne w m).mul (sumWord w)

def stencilTrust (d : Nat) (l : Stencil) :=
  support d l && bounded 32 649 ((weighted 32 l).sub (fromOne 32 d)) 0

end Thomson.EarlyJet.Kro
