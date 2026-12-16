import PairModelRouteLanes
import PairModelRouteLayout

/-! A checkerboard interface for splitting table checks at any offset.
The outer uses only 'all indices below n'; a later group can extend an
existing verified prefix without touching its proof. -/
namespace Thomson.DigitRoute
open Thomson.Radix.Sieve

def portion (P : Nat → Bool) (lo n : Nat) :=
  (List.range n).all (fun j => P (lo+j))

def Holds (P : Nat → Bool) (n : Nat) := ∀ j < n, P j = true

theorem Holds.empty (P : Nat → Bool) : Holds P 0 := by
  intro j hj
  omega

theorem Holds.more {P : Nat → Bool} {i n : Nat} (h : Holds P i)
    (hh : portion P i n = true) : Holds P (i+n) := by
  intro j hj
  by_cases hi : j < i
  · exact h j hi
  · have hz : P (i+(j-i)) = true :=
      List.all_eq_true.mp hh (j-i) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt hi)] at hz
    exact hz

theorem Holds.short {P : Nat → Bool} {i n : Nat} (h : Holds P i) (hn : n ≤ i) :
    Holds P n := fun j hj => h j (Nat.lt_of_lt_of_le hj hn)

theorem sound_empty (w : Nat) : sound w [] := by
  intro g h
  contradiction

theorem sound_more {w : Nat} {g : Gate} {r : Plan} {n : Nat}
    (h : smooth w n g = true) (hs : sound w r) : sound w (g::r) := by
  intro k hk
  cases List.mem_cons.mp hk with
  | inl e => subst k; exact ⟨n,h⟩
  | inr h' => exact hs k h'

structure Triple where
  a : Int
  b : Int
  c : Int

structure Directions where
  a : Image
  b : Image
  c : Image

structure Origin (s : Settings) (u : Directions) (x : Triple) : Prop where
  a : run s.w u.a.g (zeroPack s) = x.a.toNat
  b : run s.w u.b.g (zeroPack s) = x.b.toNat
  c : run s.w u.c.g (zeroPack s) = x.c.toNat

structure PricePart (s : Settings) (u : Directions) (x : Triple)
    (n : Nat) (r : Triple) (data : List Nat) : Prop where
  length : data.length = n
  fit : data.all (fits s) = true
  a : paid s.w u.a x.a.toNat data = r.a
  b : paid s.w u.b x.b.toNat data = r.b
  c : paid s.w u.c x.c.toNat data = r.c

end Thomson.DigitRoute
