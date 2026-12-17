/-! Small, deterministic check for all symmetric monomials of degree ≤ 6.
An index 0 pads a shorter word. We append digits in nondecreasing order,
so the list in memory is nonincreasing. A lower-numbered round is earlier. -/
namespace Thomson.Prism.Route
abbrev Letter := Fin 20
abbrev Word := List Letter
abbrev I := Fin 3

def token : Word → Nat
  | [] => 0
  | j::t => 20*token t+j.val

def ev (x : Word) (f : Nat → Nat) := (x.map fun i => f i.val).sum

structure Book where
  q : Nat
  w : I → Nat → Nat
  tab : I → Nat
  rounds : Nat

def hash (a : Book) (i : I) (x : Word) := ev x (a.w i) % a.q
def get (a : Book) (i : I) (x : Word) :=
  (a.tab i >>> (30*hash a i x)) % 1073741824

def noCollision (r t u : Nat) := decide (r < u%16) || (u/16 == t)
def ok (a : Book) (t u v w : Nat) :=
  let r := min (u%16) (min (v%16) (w%16))
  decide (r < a.rounds) && noCollision r t u && noCollision r t v && noCollision r t w

def fst (i : Nat) := if 1 ≤ i ∧ i ≤ 9 then 1 else 0
def snd (i : Nat) := if (1 ≤ i ∧ i ≤ 4) ∨ (10 ≤ i ∧ i ≤ 14) then 1 else 0
def mask (x : Word) := ev x fst % 2 = 0 ∧ ev x snd % 2 = 0
def valid (x : Word) : Prop := x.length=6 ∧ x.Pairwise (· ≥ ·) ∧ mask x
def hit (a : Book) (x : Word) :=
  ok a (token x) (get a 0 x) (get a 1 x) (get a 2 x)

structure Acc where
  z : Nat
  c : Nat
  d : Nat
  l : Nat
  m : Nat
  n : Nat
def acc (a : Book) (x : Word) : Acc :=
  ⟨token x, ev x fst, ev x snd, ev x (a.w 0), ev x (a.w 1), ev x (a.w 2)⟩
def empty : Acc := ⟨0,0,0,0,0,0⟩
def add (a : Book) (s : Acc) (j : Nat) : Acc :=
  ⟨20*s.z+j, fst j+s.c, snd j+s.d, a.w 0 j+s.l, a.w 1 j+s.m, a.w 2 j+s.n⟩
def read (a : Book) (i : I) (s : Nat) :=
  (a.tab i >>> (30*(s % a.q))) % 1073741824
def finish (a : Book) (s : Acc) :=
  if s.c % 2 = 0 ∧ s.d % 2 = 0 then
    ok a s.z (read a 0 s.l) (read a 1 s.m) (read a 2 s.n)
  else true

def each (lo : Nat) (f : Nat → Bool) :=
  (List.range (20-lo)).all fun j => f (j+lo)
def walk (a : Book) : Nat → Nat → Acc → Bool
  | 0,_,s => finish a s
  | k+1,lo,s => each lo (fun j => walk a k j (add a s j))

def audit (a : Book) := walk a 6 0 empty

theorem each_ok {lo i : Nat} {f : Nat → Bool} (h : each lo f = true) (hi : lo ≤ i)
    (hi' : i < 20) : f i = true := by
  have h' := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hi] using h'

theorem add_acc (a : Book) (x : Word) (j : Letter) :
    add a (acc a x) j.val = acc a (j::x) := by
  simp [add,acc,ev,token]

theorem walk_ok {a : Book} {lo : Nat} {s w : Word}
    (h : walk a w.length lo (acc a s) = true)
    (hp : w.Pairwise (· ≤ ·)) (hl : ∀ i ∈ w, lo ≤ i.val) :
    finish a (acc a (w.reverse++s)) = true := by
  induction w generalizing s lo with
  | nil => exact h
  | cons i l ih =>
    rw [List.length_cons,walk] at h
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hp
    have h' : walk a l.length i.val (acc a (i::s)) = true := by
      rw [← add_acc]
      exact each_ok h (hl i List.mem_cons_self) i.isLt
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih h' ht (fun j hj => hh j hj)

theorem audit_ok {a : Book} (ha : audit a = true) {w : Word} (hw : valid w) :
    hit a w = true := by
  have hz : walk a w.reverse.length 0 (acc a []) = true := by
    rw [List.length_reverse,hw.1]
    exact ha
  have hs := walk_ok hz (by exact List.pairwise_reverse.mpr hw.2.1) (fun _ _ => Nat.zero_le _)
  rw [List.reverse_reverse,List.append_nil,finish,if_pos (show (acc a w).c % 2 = 0 ∧ (acc a w).d % 2 = 0 from hw.2.2)] at hs
  exact hs

theorem unique {x y : Word} (hlen : x.length=y.length) (ht : token x = token y) :
    x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons i l ih =>
    cases y with
    | nil => simp at hlen
    | cons j r =>
      simp only [List.length_cons,Nat.succ.injEq] at hlen
      rw [token,token] at ht
      have hi := i.isLt
      have hj := j.isLt
      rw [show i = j from Fin.ext (by omega), ih hlen (by omega)]
end Thomson.Prism.Route
