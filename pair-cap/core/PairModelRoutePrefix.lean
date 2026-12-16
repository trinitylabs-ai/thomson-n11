import PairModelRouteTags
import PairModelRouteFast
namespace Thomson.DigitRoute.Compact.Swift
open Thomson.Radix.Sieve
set_option maxHeartbeats 1600000
def Tracks (w : Nat) (s : Settings) (p : Plane) (g : Plan) :=
  sound w g ∧ (∀ i<s.n, path w g i = address p (mon s.keys i)) ∧
    ∀ i<s.n, ∀ j<s.n, path w g i = path w g j → i=j

def right (s : Settings) (p : Plane) (rev : Nat) (i : Nat) :=
  inv rev (address p (mon s.keys i)) == i

theorem track {w rev : Nat} {s : Settings} {t : Map} {g : Plan}
    (hs : sound w g) (hw : s.n < 2^w) (hf : fitsMap s t = true)
    (hb : Holds (right s t.p rev) s.n)
    (he : run w g (pile w id Tags.mark (List.range s.n)) =
          Scatter.gather w t.a Tags.mark) :
    Tracks w s t.p g := by
  have hi : ∀ i<s.n, ∀ j<s.n, address t.p (mon s.keys i) = address t.p (mon s.keys j) → i=j := by
    intro i h j k eq
    have hv := hb i h
    have hw' := hb j k
    simp only [right,beq_iff_eq] at hv hw'
    exact hv.symm.trans ((congrArg (inv rev) eq).trans hw')
  have h := Tags.paths hs hw hf hi he
  refine ⟨hs,h,?_⟩
  intro i q j r e
  rw [h i q,h j r] at e
  exact hi i q j r e

def agree (s t : Settings) (i : Nat) := decide (mon s.keys i = mon t.keys i)

theorem restrict {w : Nat} {s t : Settings} {p : Plane} {g : Plan}
    (h : Tracks w s p g) (hn : t.n ≤ s.n) (he : Holds (agree s t) t.n) :
    Tracks w t p g := by
  refine ⟨h.1,?_,fun i a j b => h.2.2 i (Nat.lt_of_lt_of_le a hn) j (Nat.lt_of_lt_of_le b hn)⟩
  intro i a
  exact (h.2.1 i (Nat.lt_of_lt_of_le a hn)).trans
    (congrArg (address p) (of_decide_eq_true (he i a)))

#print axioms track
#print axioms restrict
end Thomson.DigitRoute.Compact.Swift
