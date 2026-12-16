import PairModelRouteLanes

namespace Thomson.DigitRoute
set_option maxHeartbeats 1600000

theorem xor_add {x y : Nat} (h : x &&& y = 0) : x ^^^ y = x+y := by
  suffices ∀ t : Nat, x < 2^t → x ^^^ y = x+y from this x (Nat.lt_two_pow_self)
  intro t
  induction t generalizing x y with
  | zero => intro hx; simp only [Nat.pow_zero] at hx; simp [show x=0 from by omega]
  | succ t ih =>
    intro hx
    have hx' : x/2 < 2^t := by rw [Nat.pow_succ] at hx; omega
    have hd : x/2 &&& y/2 = 0 := by
      have hh := congrArg (· / (2^1)) h
      simp only [Nat.and_div_two_pow] at hh
      simpa using hh
    have hr := ih hd hx'
    rw [← Nat.xor_div_two] at hr
    have hm := congrArg (· % (2^1)) h
    simp only [Nat.and_mod_two_pow] at hm
    simp only [Nat.pow_one,Nat.zero_mod] at hm
    have hk : x%2 ≠ 1 ∨ y%2 ≠ 1 := by
      by_cases he : x%2 = 1
      · exact Or.inr (fun hy => by rw [he,hy] at hm; contradiction)
      · exact Or.inl he
    have hz := Nat.xor_mod_two_eq_one (a:=x) (b:=y)
    omega

theorem packet_test {w v i j : Nat} (hv : v < 2^w)
    (h : (packet w i v).testBit j = true) : w*i ≤ j ∧ j < w*(i+1) := by
  simp only [packet,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1,?_⟩
  rw [Nat.mul_succ]
  apply Nat.lt_of_not_ge
  intro hh
  have t := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
    (Nat.pow_le_pow_right (by decide) (show w ≤ j-w*i by omega)))
  exact Bool.false_ne_true (t.symm.trans h.2)

theorem packet_and {w a b i j : Nat} (ha : a < 2^w) (hb : b < 2^w) (h : i ≠ j) :
    packet w i a &&& packet w j b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_and,Nat.zero_testBit,Bool.eq_false_iff]
  intro hzero
  simp only [Bool.and_eq_true] at hzero
  obtain ⟨hi,hj⟩ := hzero
  have aa := packet_test ha hi
  have bb := packet_test hb hj
  cases Nat.lt_or_gt_of_ne h with
  | inl lo => exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left w lo) bb.1) aa.2
  | inr lo => exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left w lo) aa.1) bb.2

def pile (w : Nat) (f : Nat → Nat) (v : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i::xs => packet w (f i) (v i) ^^^ pile w f v xs

theorem pile_sum {w : Nat} {f v : Nat → Nat} {L : List Nat}
    (hv : ∀ i ∈ L, v i < 2^w) (hf : (L.map f).Nodup) :
    pile w f v L = (L.map fun i => packet w (f i) (v i)).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons,List.nodup_cons] at hf
    have hv' := fun j hj => hv j (List.mem_cons_of_mem i hj)
    suffices packet w (f i) (v i) &&& pile w f v L = 0 by
      rw [pile,List.map_cons,List.sum_cons,xor_add this,ih hv' hf.2]
    have src := hv i List.mem_cons_self
    have nod := hf.1
    clear ih hf hv
    induction L with
    | nil => simp [pile]
    | cons j L ih =>
      have ne : f i ≠ f j := fun he => nod (List.mem_map.mpr ⟨j,List.mem_cons_self,he.symm⟩)
      rw [pile,Nat.and_xor_distrib_left,packet_and src (hv' j List.mem_cons_self) ne,Nat.zero_xor]
      exact ih (fun k hk => hv' k (List.mem_cons_of_mem j hk))
        (fun hk => nod (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hk))

theorem run_pile {w : Nat} {g : Plan} (hs : sound w g)
    {v : Nat → Nat} {L : List Nat} (hv : ∀ i ∈ L, v i < 2^w) :
    run w g (pile w id v L) = pile w (path w g) v L := by
  induction L with
  | nil =>
    clear hv hs
    induction g with
    | nil => rfl
    | cons t ts ih =>
      simp only [pile,run,transfer,Nat.zero_shiftRight,Nat.xor_self,
        ite_self,Nat.zero_and,Nat.zero_shiftLeft] at ih ⊢
      exact ih
  | cons i L ih =>
    rw [pile,pile,run_xor,run_packet hs (hv i List.mem_cons_self)]
    exact congrArg (_ ^^^ ·) (ih fun j hj => hv j (List.mem_cons_of_mem _ hj))

end Thomson.DigitRoute
