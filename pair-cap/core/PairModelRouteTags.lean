import PairModelRouteSum
import PairModelRouteInvoice

/- Verify all lanes in parallel. A collision could erase some labels under xor.
   Every one of n distinct target positions must however have a nonzero label.
   Having only n sources forces a bijection, after which labels identify it. -/
namespace Thomson.DigitRoute.Tags
open Thomson.Scatter
set_option maxHeartbeats 1800000

def readAt (w i x : Nat) := (x >>> (w*i)) % 2^w
theorem read_xor (w i x y : Nat) :
    readAt w i (x ^^^ y) = readAt w i x ^^^ readAt w i y := by
  simp only [readAt, Nat.shiftRight_eq_div_pow, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]

theorem read_packet (w i j v : Nat) (hv : v < 2^w) :
    readAt w i (packet w j v) = if j = i then v else 0 := by
  by_cases e : j=i
  · subst j
    rw [readAt,packet, Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mod_eq_of_lt hv, if_pos rfl]
  · rw [if_neg e]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.zero_testBit]
    apply Classical.byContradiction
    intro hk
    have h : (readAt w i (packet w j v)).testBit k = true := by simpa using hk
    simp only [readAt,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Bool.and_eq_true,
      decide_eq_true_eq] at h
    have t := packet_test hv h.2
    rcases Nat.lt_or_gt_of_ne e with lt|gt
    · have a : w*(j+1) ≤ w*i := Nat.mul_le_mul_left w lt
      omega
    · have a := Nat.mul_le_mul_left w gt
      rw [Nat.mul_succ] at a
      omega

theorem read_absent {w i : Nat} {a v : Nat → Nat} {L : List Nat}
    (hv : ∀ j ∈ L, v j < 2^w) (ha : i ∉ L.map a) :
    readAt w i (pile w a v L) = 0 := by
  induction L with
  | nil => simp [pile,readAt]
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at ha
    rw [pile, read_xor, read_packet _ _ _ _ (hv x List.mem_cons_self),
        if_neg (Ne.symm ha.1), Nat.zero_xor]
    exact ih (fun j hj => hv j (List.mem_cons_of_mem x hj)) ha.2

theorem read_present {w i : Nat} {a v : Nat → Nat} {L : List Nat}
    (hv : ∀ j ∈ L, v j < 2^w) (ha : (L.map a).Nodup) (hi : i ∈ L) :
    readAt w (a i) (pile w a v L) = v i := by
  induction L with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at ha
    have h' := fun j hj => hv j (List.mem_cons_of_mem x hj)
    rw [pile, read_xor, read_packet _ _ _ _ (hv x List.mem_cons_self)]
    rcases List.mem_cons.mp hi with rfl|ht
    · rw [if_pos rfl, read_absent h' ha.1,Nat.xor_zero]
    · have hne : a x ≠ a i :=
        fun he => ha.1 (List.mem_map.mpr ⟨i,ht,he.symm⟩)
      rw [if_neg hne, Nat.zero_xor, ih h' ha.2 ht]

def mark (i : Nat) := i+1

theorem identify {w n : Nat} {a b : Nat → Nat} (hw : n < 2^w)
    (hb : ((List.range n).map b).Nodup)
    (he : pile w a mark (List.range n) = pile w b mark (List.range n)) :
    ∀ i<n, a i = b i := by
  have hv : ∀ j ∈ List.range n, mark j < 2^w :=
    fun j hj => Nat.lt_of_le_of_lt (List.mem_range.mp hj) hw
  have sub : (List.range n).map b ⊆ (List.range n).map a := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    apply Classical.byContradiction
    intro hn
    have h := read_absent hv hn
    rw [he, read_present hv hb hj] at h
    exact Nat.succ_ne_zero _ h
  have perm := Thomson.Scatter.permutation hb sub (by simp)
  have ha := perm.nodup_iff.mp hb
  intro i hi
  have hm := List.mem_range.mpr hi
  obtain ⟨j,hj,hji⟩ := List.mem_map.mp (sub (List.mem_map.mpr ⟨i,hm,rfl⟩))
  have ht := read_present hv ha hj
  rw [he,hji,read_present hv hb hm] at ht
  have e : i=j := Nat.succ.inj ht
  exact (congrArg a e).trans hji

theorem mapped {f : Nat → Nat} {n} (hi : ∀ i<n, ∀ j<n, f i = f j → i=j)
    (L : List Nat) (hn : L.Nodup) (hl : ∀ i ∈ L, i<n) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hn.2 (fun j h => hl j (List.mem_cons_of_mem i h))⟩
    intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    have eq := hi j (hl j (List.mem_cons_of_mem _ hj)) i (hl i List.mem_cons_self) he
    exact hn.1 (eq ▸ hj)

theorem paths {w n : Nat} {g : Thomson.DigitRoute.Plan} {f : Nat → Nat} {u : Thomson.Scatter.Plan}
    (hs : sound w g) (hw : n < 2^w)
    (hg : fast n u f = true)
    (hi : ∀ i<n, ∀ j<n, f i = f j → i=j)
    (he : run w g (pile w id mark (List.range n)) = gather w u mark) :
    ∀ i<n, path w g i = f i := by
  have hn : ((List.range n).map f).Nodup :=
    mapped hi _ List.nodup_range (fun _ h => List.mem_range.mp h)
  have hv : ∀ j ∈ List.range n, mark j < 2^w :=
    fun j hj => Nat.lt_of_le_of_lt (List.mem_range.mp hj) hw
  apply identify hw hn
  rw [← run_pile hs hv,pile_sum hv hn,he,fast_realize hg]
  rfl
#print axioms paths
end Thomson.DigitRoute.Tags
