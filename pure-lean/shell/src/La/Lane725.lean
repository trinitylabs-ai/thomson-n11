import Init
/- A carry-safe central coefficient of a product of two packed natural numbers.
   The two factors store aligned sequences in opposite orders. -/
set_option Elab.async false
namespace Kronecker

def pack (B : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, a => pack B n a + a n * B^n

def revPack (B : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, z => B * revPack B n z + z n

def dot : Nat → (Nat → Nat) → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | n+1, a, z => dot n a z + a n * z n

-- One new low coefficient x uses strictly less than C of a base-B lane.
private theorem step_bound {x C B u s t : Nat} (hx : x < C) (hc : C ≤ B)
    (hu : u * B + C * s ≤ C * t) :
    (u * B + x * s) * B + C * s ≤ C * (t * B) := by
  have hxs : x * B + C ≤ C * B := by
    have h := Nat.mul_le_mul_right B hx
    rw [Nat.succ_mul] at h
    exact Nat.le_trans (Nat.add_le_add_left hc _) h
  calc
    _ = u * B * B + (x * B + C) * s := by simp only [Nat.add_mul]; ac_rfl
    _ ≤ u * B * B + C * B * s := Nat.add_le_add_left (Nat.mul_le_mul_right s hxs) _
    _ = (u * B + C * s) * B := by simp only [Nat.add_mul]; ac_rfl
    _ ≤ _ := by rw [← Nat.mul_assoc C t B]; exact Nat.mul_le_mul_right B hu

-- For a single row the aligned term is x*z_i. Later z digits produce the
-- low remainder u, and earlier z digits produce the irrelevant high part v.
private theorem split_row {B C x i n : Nat} {z : Nat → Nat}
    (hi : i < n) (hc : C ≤ B) (hx : ∀ j, j < n → x * z j < C) :
    ∃ u v, x * B^i * revPack B n z = u + B^(n-1) * (x * z i + B * v) ∧
      u * B + C * B^i ≤ C * B^(n-1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [revPack, Nat.succ_sub_one]
    by_cases h : i = n
    · subst i
      refine ⟨0, x * revPack B n z, ?_, ?_⟩
      · simp only [Nat.zero_add, Nat.mul_add]; ac_rfl
      · simp
    · obtain ⟨u,v,he,hu⟩ := ih (by omega) (fun j hj => hx j (by omega))
      have hp : B^n = B^(n-1) * B := by
        rw [← Nat.pow_succ, show (n-1).succ = n by omega]
      refine ⟨u * B + x * z n * B^i, v, ?_, ?_⟩
      · calc
          _ = x * B^i * revPack B n z * B + x * z n * B^i := by rw [Nat.mul_add]; ac_rfl
          _ = _ := by rw [he, hp, Nat.add_mul]; ac_rfl
      · rw [hp]
        exact step_bound (hx n (by omega)) hc hu

-- Each of the first k rows contributes at least one unit of slack both
-- below the central digit and in its own diagonal bound.
private theorem split_rows {B C n : Nat} {a z : Nat → Nat}
    (hp : 0 < B) (hc : C ≤ B) (hx : ∀ i, i < n → ∀ j, j < n → a i * z j < C)
    (k : Nat) (hk : k ≤ n) :
    ∃ u v, pack B k a * revPack B n z = u + B^(n-1) * (dot k a z + B * v) ∧
      u * B + k ≤ k * C * B^(n-1) ∧ dot k a z + k ≤ k * C := by
  induction k with
  | zero => exact ⟨0,0,by simp [pack,dot]⟩
  | succ k ih =>
    obtain ⟨u,v,he,hu,hd⟩ := ih (by omega)
    obtain ⟨w,t,hw,hb⟩ := split_row (i:=k) (by omega : k<n) hc (hx k hk)
    refine ⟨u+w,v+t,?_,?_,?_⟩
    · rw [pack, Nat.add_mul, he, hw, dot]
      simp only [Nat.mul_add]; ac_rfl
    · have hcpos : 0 < C := Nat.zero_lt_of_lt (hx k hk k hk)
      have hs : 0 < C * B^k := Nat.mul_pos hcpos (Nat.pow_pos hp)
      rw [Nat.add_mul, Nat.succ_mul, Nat.add_mul]
      omega
    · have hi := hx k hk k hk
      rw [dot, Nat.succ_mul]
      omega

/-- Aligned dot product from the central digit. The headroom bound includes
the equality case. For empty sequences the result holds even at B=0. -/
theorem packed_dot (a z : Nat → Nat) (n A Z B : Nat)
    (ha : ∀ i, i < n → a i < A) (hz : ∀ i, i < n → z i < Z) (hB : n*A*Z ≤ B) :
    (pack B n a * revPack B n z / B^(n-1)) % B = dot n a z := by
  by_cases hn : n=0
  · subst n; simp [pack,dot]
  have hn' : 0<n := by omega
  rw [Nat.mul_assoc] at hB
  have hc : A*Z ≤ B := Nat.le_trans (Nat.le_mul_of_pos_left _ hn') hB
  have hx : ∀ i, i < n → ∀ j, j < n → a i * z j < A * Z :=
    fun i hi j hj => Nat.mul_lt_mul_of_lt_of_lt (ha i hi) (hz j hj)
  have hp : 0 < B := Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt (hx 0 hn' 0 hn')) hc
  obtain ⟨u,v,he,hu,hd⟩ := split_rows hp hc hx n (Nat.le_refl n)
  have hlu : u < B^(n-1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=B)
    rw [Nat.mul_comm (B^(n-1))]
    exact Nat.lt_of_lt_of_le (by omega : u*B < n*(A*Z)*B^(n-1))
      (Nat.mul_le_mul_right _ hB)
  rw [he, Nat.add_mul_div_left _ _ (Nat.pow_pos hp), Nat.div_eq_of_lt hlu,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : dot n a z < B)]
end Kronecker
#print axioms Kronecker.packed_dot
