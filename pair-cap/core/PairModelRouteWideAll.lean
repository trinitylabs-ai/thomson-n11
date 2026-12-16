import PairModelRouteShort8
import PairModelRouteShort7
import PairModelRouteShort6
import PairModelRouteShort5
import PairModelRouteShort4
import PairModelRouteFast
import BatchPairRouteMap

namespace Thomson.DigitRoute.Compact.Swift
open Thomson.Radix Thomson.Radix.Sieve
set_option maxHeartbeats 2000000

theorem next_digit (w x i : Nat) :
    Panel.digit w x (i+1) = Panel.digit w (x/2^w) i := by
  simp only [Panel.digit,Nat.shiftRight_eq_div_pow,Nat.mul_succ,Nat.pow_add,
    Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm (2^(w*i))]

theorem fits_head {a v n y d : Nat}
    (hv : a < v) (hy : Panel.fits v a n y = true) (hd : d < 2^(a+1)) :
    Panel.fits v a (n+1) (d + 2^v*y) = true := by
  have hl := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show a+1 ≤ v from hv)
  have lo : d < 2^v := hd.trans_le hl
  have hm : 2^(a+1)-1 < (2:Nat)^v := by omega
  have ha : d &&& (2^(a+1)-1) = d := by
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hd]
  rw [Panel.fits,beq_iff_eq] at hy
  rw [Panel.fits,beq_iff_eq,Panel.tile_step,Nat.mul_add,Nat.mul_one,
      Nat.mul_left_comm (2^(a+1)-1) (2^v)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.add_comm d,Nat.add_comm (2^(a+1)-1),
      Nat.testBit_two_pow_mul_add _ lo,Nat.testBit_two_pow_mul_add _ hm]
  split
  · simpa only [Nat.testBit_and] using congrArg (fun z : Nat => z.testBit i) ha
  · simpa only [Nat.testBit_and] using congrArg (fun z : Nat => z.testBit (i-v)) hy

/-- A *single* narrow column has the digits of the wide column on all arms. -/
theorem repack {v w n a x : Nat} (hv : a < v) (hw : a < w)
    (hx : Panel.fits w a n x = true) :
    ∃ y, Panel.fits v a n y = true ∧
      ∀ i<n, Panel.digit w x i = Panel.digit v y i := by
  induction n generalizing x with
  | zero => exact ⟨0,by simp [Panel.fits],by omega⟩
  | succ n ih =>
    obtain ⟨hd,ht⟩ := Panel.fits_step hw hx
    obtain ⟨y,hy,he⟩ := ih ht
    have hl : x%2^w < 2^v :=
      hd.trans_le (Nat.pow_le_pow_right (by decide) (show a+1 ≤ v from hv))
    refine ⟨_,fits_head hv hy hd,?_⟩
    intro i hi
    cases i with
    | zero =>
      simp only [Panel.digit,Nat.mul_zero,Nat.shiftRight_zero,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hl]
    | succ i =>
      rw [next_digit,next_digit,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hl, Nat.zero_add]
      exact he i (Nat.lt_of_succ_lt_succ hi)

def Match (w : Nat) (s : Settings) (t : Map) (g : Plan) :=
  sound w g ∧ (∀ i<s.n, path w g i = address t.p (mon s.keys i)) ∧
    ∀ i<s.n, ∀ j<s.n, path w g i = path w g j → i=j

theorem one {w x y : Nat} {s : Settings} {t : Map} {g : Plan}
    (hw : s.a < w) (hx : Panel.fits w s.a s.n x = true)
    (he : ∀ i<s.n, Panel.digit w x i = Panel.digit s.w y i)
    (hm : Match w s t g) (hf : fitsMap s t = true) :
    reads w s g t x y := by
  obtain ⟨hs,hd,hi⟩ := hm
  unfold reads Scatter.apply
  rw [run_eq_sum hw hx hs hd (fun i hi' j hj hij => hi i hi' j hj
       (by rw [hd i hi',hd j hj,hij])), Scatter.fast_realize hf]
  exact congrArg List.sum (List.map_congr_left fun i hi' => by
    rw [he i (List.mem_range.mp hi')]; rfl)

theorem correct_of_layout {w : Nat} {s : Settings} {v : Triplet}
    {d : Deck} {ht : Atlas} {z : Triple} (h : Layout ht w s v z)
    (hw : s.a < w) (ha : Match w s v.a d.a) (hb : Match w s v.b d.b)
    (hc : Match w s v.c d.c) : Correct w s v d := by
  intro x hx
  rw [fits_as_panel (s:=wide w s) hw] at hx
  obtain ⟨y,hy,he⟩ := repack h.safe hw hx
  exact ⟨y,(fits_as_panel h.safe _).trans hy,one hw hx he ha h.a,
     one hw hx he hb h.b,one hw hx he hc h.c⟩

#print axioms correct_of_layout
end Thomson.DigitRoute.Compact.Swift

namespace Thomson.DigitRoute.Compact.Swift
namespace D8
theorem correct : Correct 240 Staging.D8.s Staging.D8.arms decks :=
  correct_of_layout Staging.D8.ok (by decide +kernel) readya readyb readyc
#print axioms correct
end D8
namespace D7
theorem correct : Correct 240 Staging.D7.s Staging.D7.arms decks :=
  correct_of_layout Staging.D7.ok (by decide +kernel) readya readyb readyc
#print axioms correct
end D7
namespace D6
theorem correct : Correct 240 Staging.D6.s Staging.D6.arms decks :=
  correct_of_layout Staging.D6.ok (by decide +kernel) readya readyb readyc
#print axioms correct
end D6
namespace D5
theorem correct : Correct 240 Staging.D5.s Staging.D5.arms decks :=
  correct_of_layout Staging.D5.ok (by decide +kernel) readya readyb readyc
#print axioms correct
end D5
namespace D4
theorem correct : Correct 240 Staging.D4.s Staging.D4.arms decks :=
  correct_of_layout Staging.D4.ok (by decide +kernel) readya readyb readyc
#print axioms correct
end D4
end Thomson.DigitRoute.Compact.Swift
