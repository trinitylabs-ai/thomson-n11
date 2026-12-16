import PairModelRouteInvoice

/- Arithmetic adapter. Each source column has a single narrow representation
   for all three arms. No evaluator or table generator is trusted. -/
namespace Thomson.DigitRoute.Compact.Swift
set_option maxHeartbeats 1500000

structure Deck where
  a : Plan
  b : Plan
  c : Plan

def wide (w : Nat) (s : Settings) : Settings := { s with w := w }
def reads (w : Nat) (s : Settings) (g : Plan) (t : Map) (x y : Nat) :=
  run w g x = Scatter.apply s.w w t.a y
def Correct (w : Nat) (s : Settings) (v : Triplet) (d : Deck) : Prop :=
  ∀ x, fits (wide w s) x = true → ∃ y, fits s y = true ∧
    reads w s d.a v.a x y ∧ reads w s d.b v.b x y ∧ reads w s d.c v.c x y

def squares (w : Nat) (g : Plan) (z : Nat) (xs : List Nat) :=
  (xs.map (fun x => ((run w g x : Int) - z)^2)).sum
def claim (w : Nat) (g : Plan) (t : Map) (z : Nat) (xs : List Nat) :=
  squares w g z xs % frame w t.p

private theorem below {w : Nat} {s : Settings} {v : Triplet} {d : Deck}
    (hc : Correct w s v d) (z : Triple) (xs : List Nat)
    (hf : xs.all (fits (wide w s)) = true) :
    ∃ ys, ys.length = xs.length ∧ ys.all (fits s) = true ∧
      Scatter.sumSq s.w w v.a.a z.a.toNat ys = squares w d.a z.a.toNat xs ∧
      Scatter.sumSq s.w w v.b.a z.b.toNat ys = squares w d.b z.b.toNat xs ∧
      Scatter.sumSq s.w w v.c.a z.c.toNat ys = squares w d.c z.c.toNat xs := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hf
    obtain ⟨ys,hl,hf',ha,hb,hc'⟩ := ih hf.2
    obtain ⟨y,hy,ay,by',cy⟩ := hc x hf.1
    refine ⟨y::ys,by simp [hl],by simp [hy,hf'],?_⟩
    unfold reads at ay by' cy
    simp only [Scatter.sumSq,squares] at ha hb hc'
    simp only [Scatter.sumSq,squares,List.map_cons,List.sum_cons,ha,hb,hc',ay,by',cy]
    exact ⟨rfl,rfl,rfl⟩

theorem invoice {w : Nat} {s : Settings} {v : Triplet} {d : Deck} {z r : Triple}
    {n : Nat} (hc : Correct w s v d) (xs : List Nat) (hn : xs.length = n)
    (hf : xs.all (fits (wide w s)) = true)
    (ha : claim w d.a v.a z.a.toNat xs = r.a)
    (hb : claim w d.b v.b z.b.toNat xs = r.b)
    (hd : claim w d.c v.c z.c.toNat xs = r.c) :
    Invoice w s v z n r := by
  obtain ⟨ys,hl,fy,ay,by',cy⟩ := below hc z xs hf
  refine .part ys ⟨hl.trans hn,fy,?_,?_,?_⟩
  · rw [total,ay]; exact ha
  · rw [total,by']; exact hb
  · rw [total,cy]; exact hd

#print axioms invoice
end Thomson.DigitRoute.Compact.Swift
