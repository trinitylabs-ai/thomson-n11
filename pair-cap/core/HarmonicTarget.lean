import HarmonicRecord
namespace Thomson.Radix.Fan
open Ideal Collection
def dead (rs : List Raw) (m : Nat) (d : Patch) :=
  let k := m - order4 d.2.2.2.1
  (rs.getD (k * 6 + d.1) []).isEmpty
def quiet (rs : List Raw) (top : Nat) :=
  (List.range 20).all (fun m => (m < top) || pats.all (dead rs m))
def due (a : Arm) (w : List Nat) (f : Nat) (r : Vec) :=
   (0 < a.1) && (0 < f) && a.2.all (fun t => check w t.1) &&
   (join 8192 r (sorted 16 (scale (-(f:Int)) (lower w a.2)))).all (fun q => q.2 == 0)
end Thomson.Radix.Fan
