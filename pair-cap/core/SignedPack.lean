import FixedRows
namespace Thomson.FixedRows

/-- Small packed vectors of signed integer coefficients. The low bit is
the sign. Magnitude and order are preserved. -/
def unpack (width : Nat) : Nat → Nat → Chunk
  | 0, _ => []
  | n+1, word =>
    let d := word % (2^width)
    let mag : Int := (d / 2 : Nat)
    (if d % 2 == 1 then -mag else mag) :: unpack width n (word / (2^width))

theorem unpack_length (width n w : Nat) : (unpack width n w).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [unpack, List.length_cons, ih]

theorem convention : unpack 6 5 (2 + 5*64 + 0*64^2 + 7*64^3 + 62*64^4) =
    [1, -2, 0, -3, 31] := by decide +kernel
end Thomson.FixedRows
