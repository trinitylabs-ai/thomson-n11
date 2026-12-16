import PairModelRouteSum
import PairModelRouteLayout
import BatchPairPanels
import PrismDigit
import PairModelRoutePass

-- Begin PairModelRouteMap.lean

namespace Thomson.DigitRoute
open Thomson.Radix Thomson.Radix.Sieve
noncomputable section
set_option maxHeartbeats 2000000

theorem uniform_tile {w : ℕ} (hw : 0 < w) (n : ℕ) : uniform w n = Panel.tile w n := by
  simpa only [uniform,Thomson.Prism.Cycle.rep,Thomson.Prism.Cycle.modulus,Nat.one_shiftLeft] using
    Thomson.Prism.Cycle.rep_eq hw n

theorem fits_as_panel {s : Settings} (ha : s.a < s.w) (x : ℕ) :
    fits s x = Panel.fits s.w s.a s.n x := by
  rw [fits,Panel.fits,Nat.one_shiftLeft,uniform_tile (by omega)]

theorem digit_low (w x i : ℕ) : Panel.digit w x i < 2^w :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem pile_of_data {w a n x : ℕ} (ha : a < w)
    (hx : Panel.fits w a n x = true) :
    pile w id (Panel.digit w x) (List.range n) = x := by
  rw [pile_sum (v:=Panel.digit w x) (f:=id) (L:=List.range n) (fun i _ => digit_low w x i) (by rw [List.map_id]; exact List.nodup_range)]
  induction n generalizing x with
  | zero => simp [Panel.fits,Panel.tile] at hx; simp only [List.range_zero,List.map_nil,List.sum_nil]; exact hx
  | succ n ih =>
    have ht := ih (Panel.fits_step ha hx).2
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    have he : ∀ i, Panel.digit w x (i+1) = Panel.digit w (x/2^w) i := by
      intro i
      have h := Panel.read_succ w a x i
      unfold Panel.read at h
      omega
    have hh : ∀ i, packet w (id i.succ) (Panel.digit w x i.succ) =
        packet w (id i) (Panel.digit w (x/2^w) i) * 2^w := by
      intro i
      rw [he]
      simp only [id_eq,packet,Nat.shiftLeft_eq,Nat.mul_succ,pow_add,← mul_assoc]
    simp only [Function.comp_def,hh]
    rw [List.sum_map_mul_right,ht]
    simp only [id_eq,packet,Panel.digit,Nat.mul_zero,Nat.shiftRight_zero,Nat.shiftLeft_zero]
    rw [mul_comm _ (2^w),Nat.mod_add_div]

theorem digit_of_zero {w a n i : ℕ} (ha : a < w) (hi : i < n) :
    Panel.digit w (2^a * Panel.tile w n) i = 2^a := by
  have hh := Nat.pow_lt_pow_right (show 1 < (2:ℕ) from by decide) ha
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [Panel.tile_step,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^a) (2^w)]
    cases i with
    | zero =>
      simp only [Panel.digit,Nat.mul_zero,Nat.shiftRight_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh]
    | succ i =>
      rw [Panel.digit,Nat.mul_succ,Nat.add_comm _ w,Nat.shiftRight_eq_div_pow,Nat.pow_add,
        ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),Nat.div_eq_of_lt hh,
        Nat.zero_add,← Nat.shiftRight_eq_div_pow]
      exact ih (by omega)

theorem panel_zero {w a n : ℕ} (ha : a < w) :
    Panel.fits w a n (2^a * Panel.tile w n) = true := by
  rw [Panel.fits,beq_iff_eq]
  induction n with
  | zero => simp [Panel.tile]
  | succ n ih =>
    have hp : 2^a < (2:ℕ)^w := Nat.pow_lt_pow_right (by decide) ha
    have hq : 2^(a+1)-1 < (2:ℕ)^w :=
      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
        (Nat.pow_le_pow_right (by decide) ha)
    rw [Panel.tile_step,Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one,
      Nat.mul_left_comm (2^a) (2^w),Nat.mul_left_comm (2^(a+1)-1) (2^w)]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.add_comm (2^a),Nat.add_comm (2^(a+1)-1),
      Nat.testBit_two_pow_mul_add _ hp,Nat.testBit_two_pow_mul_add _ hq]
    split
    · rw [Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one]
      by_cases h : a=j
      · simp [h]
      · simp [h]
    · simpa only [Nat.testBit_and] using congrArg (fun z : ℕ => z.testBit (j-w)) ih


/-- A sound, injective digit routing arrives at the specified exponents.
This statement is independent of the choice of polynomial hash. -/
theorem run_eq_sum {w a n x : ℕ} {g : Plan} {f : ℕ → ℕ}
    (ha : a < w) (hx : Panel.fits w a n x = true)
    (hs : sound w g) (hd : ∀ i<n, path w g i = f i)
    (hi : ∀ i<n, ∀ j<n, f i = f j → i = j) :
    run w g x = ((List.range n).map fun i =>
      packet w (f i) (Panel.digit w x i)).sum := by
  have hn : ((List.range n).map (path w g)).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi' j hj' he
    have hi0 := List.mem_range.mp hi'
    have hj0 := List.mem_range.mp hj'
    rw [hd i hi0,hd j hj0] at he
    exact hi i hi0 j hj0 he
  conv => lhs; arg 3; rw [← pile_of_data ha hx]
  rw [run_pile hs (fun i _ => digit_low w x i),pile_sum (fun i _ => digit_low w x i) hn]
  exact congrArg List.sum (List.map_congr_left fun i hi' => by rw [hd i (List.mem_range.mp hi')])

end
end Thomson.DigitRoute
