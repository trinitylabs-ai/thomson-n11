import DenNativePack
namespace Thomson.G725.Bucket64
open Thomson.Radix Thomson.Radix.Collection Thomson.G725.DirectPack
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000

/- The root has 64 children represented as six levels of binary branches.
   Each bucket packs at most 64 signed radix digits.  No lookup table or
   precomputed sum is trusted: valid and check are inherited from DirectPack. -/
inductive Tree where
 | blank
 | leaf (z : Int)
 | branch (l r : Tree)

def left : Tree → Tree
 | .branch l _ => l
 | _ => .blank
def right : Tree → Tree
 | .branch _ r => r
 | _ => .blank
def tip : Tree → Int
 | .leaf z => z
 | _ => 0

def flatten : Nat → Tree → Int
 | 0,t => tip t
 | n+1,t => flatten n (left t) + put (flatten n (right t)) (64*2^n)

def addAt : Nat → Nat → Int → Tree → Tree
 | 0,_,v,t => .leaf (v + tip t)
 | n+1,i,v,t =>
    if i < 2^n then .branch (addAt n i v (left t)) (right t)
    else .branch (left t) (addAt n (i-2^n) v (right t))

theorem putSum (z w : ℤ) (i : ℕ) : put (z+w) i = put z i + put w i := by
  simp only [put_exact, add_mul]
theorem putPut (z : ℤ) (i j : ℕ) : put (put z i) j = put z (i+j) := by
  simp only [put_exact,pow_add,Nat.cast_mul,mul_assoc]
theorem flatZero (n : ℕ) : flatten n .blank = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [flatten,left,right,ih,put_exact,zero_mul,add_zero]

theorem step (n i : ℕ) (z : ℤ) (t : Tree) (hi : i < 2^n) :
    flatten n (addAt n i z t) = put z (64*i) + flatten n t := by
  induction n generalizing i t with
  | zero =>
    have : i = 0 := by simp at hi; exact hi
    simp only [this,addAt,flatten,tip,put_exact,Nat.mul_zero,pow_zero,Nat.cast_one,mul_one]
  | succ n ih =>
    rw [pow_succ] at hi
    rw [addAt]
    split
    · rename_i hl
      simp only [flatten,left,right,ih i _ hl,add_assoc]
    · rename_i hr
      have hs : i-2^n < 2^n := by omega
      simp only [flatten,left,right,ih _ _ hs,putSum,putPut]
      rw [show 64*(i-2^n)+64*2^n=64*i by omega]
      exact add_left_comm _ _ _

def insert (i : ℕ) (z : ℤ) (t : Tree) :=
  addAt 6 (i/64) (put z (i%64)) t
theorem insertEq (c : Table) (k : ℕ) (z : ℤ) (t : Tree) :
    flatten 6 (insert (address c k) z t) = put z (address c k) + flatten 6 t := by
  have ha : address c k < 4096 := Nat.mod_lt _ (by decide)
  have hi : address c k / 64 < 2^6 := by omega
  rw [insert,step _ _ _ _ hi,putPut,show address c k%64+64*(address c k/64)=address c k by omega]

def pushVec (c : Table) (m : Nat) : Vec → Tree → Tree
 | [],t => t
 | a::v,t => if a.2 == 0 then pushVec c m v t
   else pushVec c m v (insert (address c a.1) (Int.ofNat m*a.2) t)
def push (c : Table) (d : Nat) : List Arm → Tree → Tree
 | [],t => t
 | a::v,t => push c d v (pushVec c (d/a.1) a.2 t)

theorem pushVecEq (c : Table) (m : Nat) (v : Vec) (t : Tree) :
    flatten 6 (pushVec c m v t) = Int.ofNat m * word c v + flatten 6 t := by
  induction v generalizing t with
  | nil => simp only [pushVec,word,mul_zero,zero_add]
  | cons a v ih =>
    rw [pushVec,word]
    split
    · rename_i hz
      simp only [beq_iff_eq] at hz
      simp only [ih,hz,put_exact,zero_mul,zero_add]
    · rw [ih,insertEq,mul_add,add_assoc,add_left_comm]
      simp only [put_exact,mul_assoc]
theorem pushEq (c : Table) (d : Nat) (v : List Arm) (t : Tree) :
    flatten 6 (push c d v t) = pack c d v + flatten 6 t := by
  induction v generalizing t with
  | nil => simp only [push,pack,zero_add]
  | cons a v ih =>
    rw [push,ih,pushVecEq,pack,add_assoc,add_left_comm]

def verify (c : Table) (d : Nat) (v : List Arm) (z : Int) : Bool :=
  v.all (per d) && v.all (valid c) && decide (massOf d v ≤ limit) &&
  flatten 6 (push c d v .blank) == z
theorem bind {c : Table} {d : Nat} {v : List Arm} {z : Int}
    (h : verify c d v z = true) : Binds c d v z 1 := by
  apply fromCheck
  simpa only [verify,check,pushEq,flatZero,add_zero] using h
end
end Thomson.G725.Bucket64
#print axioms Thomson.G725.Bucket64.bind

namespace Thomson.G725.Bucket64
open Thomson.Radix Thomson.Radix.Collection Thomson.G725.DirectPack

/-- Each account is read once as a whole. Neither the digit values nor
    a separate sum for each slice are carried in the certificate. -/
def computed (c : Table) (d : ℕ) (v : List Arm) := flatten 6 (push c d v .blank)
def passAll (c : Table) (d : ℕ) (v w : List Arm) : Bool :=
  decide (0 < d) && v.all (per d) && w.all (per d) && v.all (valid c) && w.all (valid c) &&
  decide (massOf d v + massOf d w < base) && (computed c d v == computed c d w)

theorem agree {c : Table} {d : ℕ} {v w : List Arm} (h : passAll c d v w = true)
    (x : ℕ → ℝ) : Collection.total x v = Collection.total x w := by
  simp only [passAll,computed,pushEq,flatZero,add_zero,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨pos,vp⟩,wp⟩,vc⟩,wc⟩,nm⟩,ee⟩ := h
  have eq : Digits.same base ⟨pack c d v,massOf d v⟩ ⟨pack c d w,massOf d w⟩ = true :=
    decide_eq_true ⟨ee,nm⟩
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr pos.ne') ((ticket c x d v vp vc).eq (ticket c x d w wp wc) eq)
end Thomson.G725.Bucket64
#print axioms Thomson.G725.Bucket64.agree
