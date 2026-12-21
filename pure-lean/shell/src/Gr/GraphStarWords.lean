import GraphStarMerge

/- Canonical slots for dot products.  Each factor has two 5-bit labels:
   0..10 for the original sites and 11..28 for face normals.  The remaining
   labels are harmless because the normal field is total.  The low 2048 slots
   remain available for the 55 Laurent rows. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev Digit := Fin 1024
abbrev Word := List Digit
def axisOf (i : ℕ) : Axis := if h : i < 11 then .site ⟨i,h⟩ else .normal (i-11)
def letter (k : Digit) : Factor := ⟨axisOf (k.val / 32), axisOf (k.val % 32),1⟩
def pairCode (i j : Vertex) : Digit :=
  ⟨32 * min i.val j.val + max i.val j.val, by omega⟩

def atDigit (p : Config) (n : ℕ → Dir) (k : Digit) : ℝ :=
  dot (point p n (letter k).a) (point p n (letter k).b)

theorem atPair (p : Config) (n : ℕ → Dir) (i j : Vertex) :
    atDigit p n (pairCode i j) = dot (p i) (p j) := by
  have e : (pairCode i j).val / 32 = min i.val j.val := by unfold pairCode; dsimp; omega
  have f : (pairCode i j).val % 32 = max i.val j.val := by unfold pairCode; dsimp; omega
  simp only [atDigit,letter,e,f]
  rcases le_total i.val j.val with h|h
  · simp [min_eq_left h,max_eq_right h,axisOf,point]
  · simp [min_eq_right h,max_eq_left h,axisOf,point,Thomson.dot_comm (p j) (p i)]

def wordValue (p : Config) (n : ℕ → Dir) (xs : Word) :=
  (xs.map (atDigit p n)).prod

theorem words_append (p : Config) (n : ℕ → Dir) (xs ys : Word) :
    wordValue p n (xs ++ ys) = wordValue p n xs * wordValue p n ys := by
  simp [wordValue]

def encode : Word → ℕ
  | [] => 0
  | k::ks => 1 + (k.val + 1024 * encode ks)

def decode : ℕ → List Factor
  | 0 => []
  | i+1 => letter ⟨i%1024,Nat.mod_lt _ (by decide)⟩ :: decode (i/1024)
termination_by k => k
decreasing_by omega

theorem round_trip (xs : Word) : decode (encode xs) = xs.map letter := by
  induction xs with
  | nil => rw [encode,decode,List.map_nil]
  | cons k ks ih =>
    have h : (k.val+1024*encode ks)/1024 = encode ks := by omega
    have hb : (⟨(k.val+1024*encode ks)%1024,Nat.mod_lt _ (by decide)⟩ : Digit) = k :=
      Fin.ext (by dsimp; omega)
    rw [encode,Nat.one_add,decode,h,hb,ih,List.map_cons]

theorem read_word (p : Config) (n : ℕ → Dir) (xs : Word) :
    monomial p n (xs.map letter) = wordValue p n xs := by
  induction xs with
  | nil => simp [monomial,wordValue]
  | cons k ks ih =>
    rw [List.map_cons,monomial,ih]
    simp only [letter,pow_one,wordValue,List.map_cons,List.prod_cons,atDigit]

def routed (s : Scale) : Scale :=
  { s with
    coord := fun i => if i < 2048 then s.coord i else .bounded (decode (i-2048))
    magnitude := fun i => if i < 2048 then s.magnitude i else s.width }

def canon (v : Word) := v.mergeSort fun i j => decide (i.val ≤ j.val)
def key (v : Word) := if v.isEmpty then 0 else 2048 + encode (canon v) + 1

theorem read_key (s : Scale) (p : Config) (n : ℕ → Dir) (v : Word) :
    applySlot (routed s) p n (key v) = wordValue p n v := by
  unfold key
  split
  · next h =>
      have e : v = [] := by cases v <;> simp_all
      simp [e,applySlot,wordValue]
  · rw [applySlot]
    have h : ¬(2048+encode (canon v)<2048) := by omega
    simp only [routed,if_neg h,Nat.add_sub_cancel_left,Slot.atPoint,round_trip,read_word]
    exact ((List.mergeSort_perm v (fun i j => decide (i.val ≤ j.val))).map (atDigit p n)).prod_eq

abbrev Poly := List (Word × ℤ)

def post : Poly → Vec
  | [] => []
  | (k,c)::xs => (key k,c)::post xs

def readPoly (p : Config) (n : ℕ → Dir) : Poly → ℝ
  | [] => 0
  | (k,c)::xs => (c:ℝ)*wordValue p n k + readPoly p n xs

theorem post_ok (s : Scale) (p : Config) (n : ℕ → Dir) (xs : Poly) :
    Thomson.Radix.value (applySlot (routed s) p n) (post xs) = readPoly p n xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨k,c⟩ := a
    rw [post,Thomson.Radix.value,read_key,ih,readPoly]

def multiples (b : ℤ) (xs : Poly) : Poly := xs.map fun t => (t.1,b*t.2)
theorem mul_read (b : ℤ) (p : Config) (n : ℕ → Dir) (xs : Poly) :
    readPoly p n (multiples b xs) = (b:ℝ)*readPoly p n xs := by
  induction xs with
  | nil => simp [multiples,readPoly]
  | cons a xs ih =>
    obtain ⟨k,c⟩ := a
    change readPoly p n ((k,b*c)::multiples b xs) = _
    rw [readPoly,readPoly,ih,Int.cast_mul,mul_add,mul_assoc]

theorem concat_read (p : Config) (n : ℕ → Dir) (a b : Poly) :
    readPoly p n (a++b) = readPoly p n a + readPoly p n b := by
  induction a with
  | nil => simp [readPoly]
  | cons a xs ih =>
    obtain ⟨k,c⟩ := a
    rw [List.cons_append,readPoly,ih,readPoly,add_assoc]

end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.post_ok
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.atPair
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.mul_read
