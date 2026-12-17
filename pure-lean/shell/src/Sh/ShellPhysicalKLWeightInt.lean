import ShellPhysicalKLStencil

/-! Orthant-independent subtraction of (1 - |z|²) times a sparse
polynomial in even powers with nonnegative coefficients. -/
namespace Thomson.PackedShell.Weight
open Convolution Stencil

def lo (x y : Ends) (b p : Bank) : Bool :=
  compareRaw (grid*join b + x.lp*y.ln + x.ln*y.lp)
    (grid*join p + x.hp*y.hp + x.hn*y.hn)

def hi (x y : Ends) (d q : Bank) : Bool :=
  compareRaw (grid*join d + x.lp*y.lp + x.ln*y.ln)
    (grid*join q + x.hp*y.hn + x.hn*y.hp)

def positive : Tree → Bool
  | .tip p => decide (p.a = 0 ∧ p.b = 0 ∧ p.r = 0 ∧ 0 ≤ p.c ∧ 0 < p.d ∧
      2 ∣ p.i ∧ 2 ∣ p.j ∧ 2 ∣ p.k ∧ 2 ∣ p.l)
  | .fork l r => positive l && positive r

def disk : Tree :=
  .fork (.tip ⟨0,0,0,0,0,0,1,0,1⟩)
    (.fork
      (.fork (.tip ⟨2,0,0,0,0,0,-(bot^2),0,top^2⟩)
             (.tip ⟨0,2,0,0,0,0,-(bot^2),0,top^2⟩))
      (.fork (.tip ⟨0,0,2,0,0,0,-(bot^2),0,top^2⟩)
             (.tip ⟨0,0,0,2,0,0,-(bot^2),0,top^2⟩)))

end Thomson.PackedShell.Weight
