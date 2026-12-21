import GraphStarRadix
namespace Thomson.G725.Digits
noncomputable section
set_option maxHeartbeats 4200000
set_option Elab.async false
set_option maxRecDepth 28000

def Holds (x : ℕ → ℝ) (b : ℕ) (p : Sum) (r : ℝ) := ∃ n : ℕ, Enc x b n p r
variable {b n : ℕ} {x : ℕ → ℝ} {p q : Sum} {r s : ℝ}

theorem enlarge (h : Enc x b n p r) {m : ℕ} (hm : n ≤ m) : Enc x b m p r := by
  induction h with
  | empty w => exact .empty w
  | atom j hj => exact .atom j (lt_of_lt_of_le hj hm)
  | plus _ _ a c => exact .plus a c
  | times k _ a => exact .times k a
theorem Holds.zero : Holds x b none 0 := ⟨0, .empty 0⟩
theorem Holds.plus (h : Holds x b p r) (g : Holds x b q s) : Holds x b (add p q) (r+s) := by
  obtain ⟨i,a⟩ := h
  obtain ⟨j,c⟩ := g
  exact ⟨max i j, .plus (enlarge a (le_max_left i j)) (enlarge c (le_max_right i j))⟩
theorem Holds.mul (h : Holds x b p r) (a : ℤ) : Holds x b (prod a p) ((a:ℝ)*r) := by
  obtain ⟨i,e⟩ := h
  exact ⟨i, .times a e⟩
theorem Holds.eq (h : Holds x b p r) (g : Holds x b q s) (e : same b p q = true) : r = s := by
  obtain ⟨i,a⟩ := h
  obtain ⟨j,c⟩ := g
  exact identical (enlarge a (le_max_left i j)) (enlarge c (le_max_right i j)) e

/-- Two literal tables are only indexing hints. A wrong hint always falls back
    to a new key, without weakening the equality. -/
structure Code where
  bits : ℕ
  size : ℕ
  direct : ℕ
  inverse : ℕ
def Code.pos (c : Code) (i : ℕ) : ℕ :=
  let k := (c.direct >>> (c.bits*i)) % (2^c.bits)
  if k < c.size ∧ (c.inverse >>> (c.bits*k)) % (2^c.bits) = i then k else c.size+i
def Code.arg (c : Code) (x : ℕ → ℝ) (k : ℕ) :=
  x (if k < c.size then (c.inverse >>> (c.bits*k)) % (2^c.bits) else k-c.size)
theorem Code.left (c : Code) (i : ℕ) : c.arg x (c.pos i) = x i := by
  unfold Code.pos
  dsimp only
  split
  next h => simp only [Code.arg,if_pos h.1,h.2]
  next => simp [Code.arg]

abbrev Row := List (ℕ × ℤ)
def val (x : ℕ → ℝ) : Row → ℝ
 | [] => 0
 | t::ts => t.2 * x t.1 + val x ts
def line (c : Code) (b : ℕ) : Row → Sum
 | [] => none
 | t::ts => add (prod t.2 (digit b (c.pos t.1))) (line c b ts)
theorem line_ok (x : ℕ → ℝ) (c : Code) (b : ℕ) (v : Row) :
    Holds (c.arg x) b (line c b v) (val x v) := by
  induction v with
  | nil => exact .zero
  | cons t v ih =>
    rw [line,val,← c.left (x:=x) t.1]
    exact Holds.plus (Holds.mul ⟨_,Enc.atom _ (Nat.lt_succ_self _)⟩ _) ih

def accum {α : Type} (f : α → Sum) : List α → Sum
 | [] => none
 | a::as => add (f a) (accum f as)
theorem accum_ok {α : Type} (l : List α) (f : α → Sum) (g : α → ℝ)
    (h : ∀ i ∈ l, Holds x b (f i) (g i)) : Holds x b (accum f l) (l.map g).sum := by
  induction l with
  | nil => exact Holds.zero
  | cons a l ih =>
    rw [accum,List.map_cons,List.sum_cons]
    exact Holds.plus (h a List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

def linear {α : Type} (coeff : α → ℤ) (table : α → Sum) (l : List α) :=
  accum (fun i => prod (coeff i) (table i)) l
theorem linear_ok {α : Type} (l : List α) (coeff : α → ℤ) (table : α → Sum) (v : α → ℝ)
    (h : ∀ i ∈ l, Holds x b (table i) (v i)) :
    Holds x b (linear coeff table l) (l.map (fun i => (coeff i:ℝ)*v i)).sum :=
  accum_ok _ _ _ fun i hi => (h i hi).mul _

end
end Thomson.G725.Digits
#print axioms Thomson.G725.Digits.line_ok
#print axioms Thomson.G725.Digits.linear_ok
#print axioms Thomson.G725.Digits.Holds.eq
