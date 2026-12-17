import EarlyJetBin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Pointwise form of ShellPhysicalKLPackProof.tile_at with no
Mathlib umbrella import. Both checkers use PackedShell.tile. -/
namespace Thomson.EarlyJet.Kro
open PackedShell

theorem tiles {m : ℕ} (hm : 0 < m) (n x : ℕ) :
    tile m (n+1) x = 2^m * tile m n x + x := by
  have hp : 2 ≤ (2:ℕ)^m := Nat.le_self_pow (by omega) _
  simp only [tile,pow_mul,← Nat.geomSum_eq hp,geom_sum_succ]
  ring

theorem test {m n x k r : ℕ} (hk : k < n) (hr : r < m) (hx : x < 2^m) :
    (tile m n x).testBit (m*k+r) = x.testBit r := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [tiles (by omega),Nat.testBit_two_pow_mul_add _ hx]
    cases k with
    | zero => simp [hr]
    | succ k =>
      rw [Nat.mul_succ,if_neg (by omega),show m*k+m+r-m=m*k+r by omega,ih (by omega)]
end Thomson.EarlyJet.Kro
