import PairModelSievePacked
import BatchPairSieve
import BatchPairKron

-- Begin PairModelSieveFrames.lean

namespace Thomson.Radix.Sieve
open Ideal Panel
set_option maxHeartbeats 1600000
noncomputable section

def zero : Powers := (0,0,0,0,0,0)
def varX : Powers := (1,0,0,0,0,0)
def varY : Powers := (0,1,0,0,0,0)
def varZ : Powers := (0,0,1,0,0,0)

def seg (w a : ℕ) : ℕ → ℕ → Poly
  | 0,_ => []
  | n+1,x => (zero,read w a x 0)::tx varX 1 (seg w a n (x / 2^w))
def strip (w a : ℕ) : ℕ → List ℕ → Poly
  | _,[] => []
  | n,x::xs => seg w a n x ++ tx varY 1 (strip w a (n-1) xs)
def box (w a : ℕ) : ℕ → Kron.Crop → Poly
  | _,[] => []
  | n,x::xs => strip w a n x ++ tx varZ 1 (box w a (n-1) xs)
def small (n : ℕ) (v : Poly) := ∀ t ∈ v, deg t.1 < n

theorem small_nil (n : ℕ) : small n [] := by simp [small]
theorem small_plus {u v : Poly} {n : ℕ} (ha : small n u) (hb : small n v) :
    small n (u++v) := fun t ht => (List.mem_append.mp ht).elim (ha t) (hb t)
theorem small_move {s : Powers} {u : Poly} {n : ℕ} (hx : small n u) (hs : deg s = 1) :
    small (n+1) (tx s 1 u) := by
  intro t ht
  obtain ⟨⟨y,c⟩,hy,rfl⟩ := List.mem_map.mp ht
  change deg (times s y) < n+1
  rw [deg_mul,hs,add_comm]
  exact Nat.succ_lt_succ (hx (y,c) hy)

theorem seg_correct {w a n x : Nat} (ha : a < w) (hk : fits w a n x = true)
    (p : Plane) : small n (seg w a n x) ∧ amount (seg w a n x) ≤ n*2^a ∧
    raw p (2^w) (seg w a n x) = centered w a n x := by
  induction n generalizing x with
  | zero =>
    simp [fits,tile] at hk
    subst x
    simp [seg,small,amount,raw,centered,tile]
  | succ n ih =>
    have ⟨hd,hm,hc⟩ := ih (fits_step ha hk).2
    rw [seg]
    refine ⟨?_,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · simp [deg,zero]
      · exact small_move hd (rfl : deg varX=1) t ht
    · have h0 : (read w a x 0).natAbs ≤ 2^a := by
        have h := read_bound ha hk (i:=0) (by omega)
        have hh : ((read w a x 0).natAbs:ℤ) ≤ ((2^a:Nat):ℤ) := by simpa using h
        exact_mod_cast hh
      simp only [amount,amount_tx,Int.natAbs_one,Nat.one_mul,Nat.succ_mul]
      omega
    · rw [raw,raw_tx,hc,centered_step]
      simp only [lin,varX,zero,mul_zero,add_zero,pow_zero,pow_one,mul_one,one_mul]
      ring

theorem strip_correct {w a n : Nat} {x : List Nat} (ha : a < w)
    (hk : Kron.lineOk w a n x = true) (p : Plane) :
    small n (strip w a n x) ∧ amount (strip w a n x) ≤ n^2*2^a ∧
    raw p (2^w) (strip w a n x) = lane w a n x := by
  induction x generalizing n with
  | nil => exact ⟨small_nil _,Nat.zero_le _,rfl⟩
  | cons x xs ih =>
    cases n with
    | zero => simp [Kron.lineOk] at hk
    | succ n =>
      rw [Kron.lineOk,Bool.and_eq_true] at hk
      have ⟨hd,hm,hc⟩ := seg_correct ha hk.1 p
      have ⟨ht,hu,hv⟩ := ih hk.2
      rw [strip,Nat.add_sub_cancel]
      refine ⟨small_plus hd (small_move ht rfl),?_,?_⟩
      · simp only [amount_add,amount_tx,Int.natAbs_one,Nat.one_mul]
        apply le_trans (Nat.add_le_add hm hu)
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by nlinarith)
      · rw [raw_add,raw_tx,hc,hv,lane,Nat.add_sub_cancel,
          Nat.shiftLeft_eq,Nat.one_mul,pow_mul]
        simp only [lin,varY,mul_zero,add_zero,zero_add,mul_one,one_mul,Nat.cast_pow]
        rw [mul_comm]

theorem box_correct {w a n : Nat} {x : Kron.Crop} (ha : a < w)
    (hk : Kron.cropOk w a n x = true) (p : Plane) :
    small n (box w a n x) ∧ amount (box w a n x) ≤ n^3*2^a ∧
    raw p (2^w) (box w a n x) = layer w a n x := by
  induction x generalizing n with
  | nil => exact ⟨small_nil _,Nat.zero_le _,rfl⟩
  | cons x xs ih =>
    cases n with
    | zero => simp [Kron.cropOk] at hk
    | succ n =>
      rw [Kron.cropOk,Bool.and_eq_true] at hk
      have ⟨hd,hm,hc⟩ := strip_correct ha hk.1 p
      have ⟨ht,hu,hv⟩ := ih hk.2
      rw [box,Nat.add_sub_cancel]
      refine ⟨small_plus hd (small_move ht rfl),?_,?_⟩
      · simp only [amount_add,amount_tx,Int.natAbs_one,Nat.one_mul]
        apply le_trans (Nat.add_le_add hm hu)
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by nlinarith [Nat.zero_le (n^2)])
      · rw [raw_add,raw_tx,hc,hv,layer,Nat.add_sub_cancel,
          Nat.shiftLeft_eq,Nat.one_mul,pow_mul]
        simp only [lin,varZ,mul_zero,add_zero,zero_add,mul_one,one_mul,Nat.cast_pow]
        change _ + (_ : ℤ)^289 * _ = _
        rw [mul_comm]

def patch (s : Job) (t : Patch) := tx t.1 1 (box s.w s.a (width s t.1) t.2)
def sheet (s : Job) (u : Sheet) : Poly := u.flatMap (patch s)
theorem sheet_correct {s : Job} (p : Plane) (ha : s.a < s.w)
    {u : Sheet} (h : admissible s u = true) :
    small s.n (sheet s u) ∧ amount (sheet s u) ≤ u.length*(s.n^3*2^s.a) ∧
      raw p (2^s.w) (sheet s u) ≡ amountSheet p s u [ZMOD modulus p (2^s.w)] := by
  induction u with
  | nil => simp [sheet,small,amount,raw,amountSheet,Int.ModEq]
  | cons t u ih =>
    rw [admissible,List.all_cons,Bool.and_eq_true] at h
    obtain ⟨hd,hm,hc⟩ := box_correct ha h.1 p
    obtain ⟨he,hi,hv⟩ := ih h.2
    rw [show sheet s (t::u) = patch s t ++ sheet s u from rfl,patch]
    refine ⟨small_plus ?_ he,?_,?_⟩
    · intro r hr
      obtain ⟨⟨x,k⟩,hx,rfl⟩ := List.mem_map.mp hr
      change deg (times t.1 x)<s.n
      rw [deg_mul]
      have hh : deg x < s.n-deg t.1 := hd (x,k) hx
      omega
    · simp only [amount_add,amount_tx,Int.natAbs_one,List.length_cons,Nat.succ_mul,Nat.zero_mul,Nat.zero_add]
      rw [Nat.add_comm _ (amount _)]
      exact Nat.add_le_add hi (hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)))
    · rw [raw_add,raw_tx,hc,one_mul,amountSheet,List.map_cons,List.sum_cons]
      apply Int.ModEq.add _ hv
      rw [shift,Nat.shiftLeft_eq,Nat.one_mul,pow_mul,mul_comm _ (layer _ _ _ _)]
      simp only [Nat.cast_pow]
      simpa only [Nat.cast_pow,address] using (cyclic p (2^s.w) (lin p t.1)).mul_left (layer s.w s.a (width s t.1) t.2)

end
end Thomson.Radix.Sieve
#print axioms Thomson.Radix.Sieve.sheet_correct
