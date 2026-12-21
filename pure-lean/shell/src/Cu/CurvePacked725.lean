import CurveCode725

/- The encoding is only a hint generator. Any decoded 4th-degree Gram
   factor must still pass Curve725.check on the full original domain. -/
namespace CurvePacked725
def decode (w z : Nat) : Square725.Atom :=
  (z % 8, (z >>> 3) % 8, (z >>> 6) % 8,
   (Int.ofNat ((z >>> 9) % (2^w))) - Int.ofNat (2^(w-1)))

def atoms (w : Nat) : Nat → Nat → List Square725.Atom
  | 0, _ => []
  | n+1, a => decode w a :: atoms w n (a >>> (w+9))

def rows (w : Nat) : List Nat → List (List Square725.Atom)
  | [] => []
  | a::as0 => atoms w (a%64) (a >>> 6) :: rows w as0

def hint (d w : Nat) (a b : List Nat) : Square725.Hint :=
  (d, rows w a, rows w b)
end CurvePacked725
