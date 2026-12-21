import GraphStarPacked
import BatchPairBridge
namespace Thomson.G725.DirectPack
open Thomson.Radix Thomson.Radix.Collection Thomson.G725.Digits
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36000

/-- Each original coefficient is routed once. Only the inverse lookup is
used to justify the index, so the displacement table need not be trusted. -/
structure Table where
 salt : Nat
 key : Nat
 pos : Nat
def address (c : Table) (k : Nat) :=
 let j := ((c.salt >>> (12*(k%1019))) % 4096 + k) % 4093
 (c.pos >>> (12*j)) % 4096
def readKey (c : Table) (i : Nat) := (c.key >>> (40*i)) % (2^40)
def prices (c : Table) (x : ℕ → ℝ) (i : ℕ) := x (readKey c i)
def width : Nat := 1056
def base : Nat := 2^width
def limit : Nat := 2^1042
def put (z : Int) (j : Nat) : Int :=
 match z with
 | .ofNat u => .ofNat (u <<< (width*j))
 | .negSucc u => -Int.ofNat ((u+1) <<< (width*j))
theorem put_exact (z : Int) (j : Nat) : put z j = z * ((base ^ j : Nat) : Int) := by
  unfold base
  rw [← Nat.pow_mul]
  cases z with
  | ofNat u => rw [put,Nat.shiftLeft_eq]; rfl
  | negSucc u =>
    rw [put,Nat.shiftLeft_eq]
    have h : Int.negSucc u = -Int.ofNat (u+1) := rfl
    rw [h,neg_mul]
    rfl

def valid (c : Table) (a : Arm) := a.2.all (fun p => p.2 == 0 || readKey c (address c p.1) == p.1)
def word (c : Table) : Vec → Int
 | [] => 0
 | a::v => put a.2 (address c a.1) + word c v
def weight : Vec → Nat
 | [] => 0
 | a::v => a.2.natAbs + weight v
def pack (c : Table) (d : ℕ) : List Arm → Int
 | [] => 0
 | a::v => Int.ofNat (d/a.1) * word c a.2 + pack c d v
def massOf (d : ℕ) : List Arm → Nat
 | [] => 0
 | a::v => (d/a.1) * weight a.2 + massOf d v

theorem single (c : Table) (x : ℕ → ℝ) (v : Vec)
    (ok : v.all (fun p => p.2 == 0 || readKey c (address c p.1) == p.1) = true) :
    Holds (prices c x) base ⟨word c v,weight v⟩ (Thomson.Radix.value x v) := by
  induction v with
  | nil => exact Holds.zero
  | cons a v ih =>
    obtain ⟨k,z⟩ := a
    simp only [List.all_cons,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    have amt : (z:ℝ) * x k = (z:ℝ) * prices c x (address c k) := by
      rcases ok.1 with h|h
      · simp [h]
      · rw [prices,h]
    have atom : Holds (prices c x) base (digit base (address c k)) (prices c x (address c k)) :=
      ⟨_, Enc.atom _ (Nat.lt_succ_self _)⟩
    have res := (atom.mul z).plus (ih ok.2)
    rw [word,weight,put_exact,Thomson.Radix.value,amt]
    simpa only [add,prod,digit,Nat.mul_one] using res

theorem ticket (c : Table) (x : ℕ → ℝ) (d : ℕ) (v : List Arm)
    (h : v.all (per d) = true) (hc : v.all (valid c) = true) :
    Holds (prices c x) base ⟨pack c d v,massOf d v⟩ ((d:ℝ)*Collection.total x v) := by
  induction v with
  | nil => simpa only [Collection.total,mul_zero] using (Holds.zero (x:=prices c x) (b:=base))
  | cons a v ih =>
    obtain ⟨m,w⟩ := a
    simp only [List.all_cons,Bool.and_eq_true] at h hc
    have div : ((↑(d/m:ℕ):ℤ):ℝ) * Thomson.Radix.value x w =
        d * Collection.price x (m,w) := by
      have h1 : [(m,w)].all (per d) = true := by simp [h.1]
      have hs := merge_eval x d [(m,w)] h1
      rw [merge,join_eval,value_scale,merge,Thomson.Radix.value,add_zero,
        Collection.total,Collection.total,add_zero] at hs
      exact hs
    rw [pack,massOf,Collection.total,mul_add,← div]
    have res := ((single c x w hc.1).mul (↑(d/m:ℕ):ℤ)).plus (ih h.2 hc.2)
    simpa only [add,prod,Int.natAbs_natCast,Int.ofNat_eq_natCast] using res

def check (c : Table) (d : Nat) (v : List Arm) (z : Int) : Bool :=
 v.all (per d) && v.all (valid c) && decide (massOf d v ≤ limit) && pack c d v == z

def Binds (c : Table) (d : Nat) (v : List Arm) (z : Int) (n : Nat) : Prop :=
 ∀ x, Holds (prices c x) base ⟨z,n*limit⟩ ((d:ℝ)*Collection.total x v)
theorem fromCheck {c : Table} {d : Nat} {v : List Arm} {z : Int}
    (h : check c d v z = true) : Binds c d v z 1 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  intro x
  have p := ticket c x d v h.1.1.1 h.1.1.2
  have q : Holds (prices c x) base ⟨0,limit - massOf d v⟩ 0 := ⟨0,.empty _⟩
  have r := p.plus q
  simpa only [add,h.2,Int.add_zero,Nat.add_sub_of_le h.1.2,add_zero,Nat.one_mul] using r

theorem finish {c : Table} {d : Nat} {v w : List Arm} {z z' : Int} {m n : Nat}
    (hv : Binds c d v z m) (hw : Binds c d w z' n)
    (h : 0 < d ∧ z = z' ∧ m*limit+n*limit < base) (x : ℕ → ℝ) :
    Collection.total x v = Collection.total x w := by
  have e : Digits.same base ⟨z,m*limit⟩ ⟨z',n*limit⟩ = true := decide_eq_true h.2
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr h.1.ne') ((hv x).eq (hw x) e)
end
end Thomson.G725.DirectPack
#print axioms Thomson.G725.DirectPack.fromCheck
#print axioms Thomson.G725.DirectPack.finish
