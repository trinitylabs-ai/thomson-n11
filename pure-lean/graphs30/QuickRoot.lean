import JoinedCheck

/- Avoid recursive bit length calculations in the kernel. The Newton guess is
   advisory. Both bounding squares are checked and failure falls back to sqrt. -/
namespace Thomson.Graph18.Joined.Fast
open Thomson.Graph18.Fixed
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

def step (n a : ℕ) := (a+n/a)/2
def fast (n : ℕ) : ℕ :=
  let r := step n
  let w := r (r (r (r (r (r (r (r (r (2^72)))))))))
  if w*w ≤ n ∧ n < (w+1)*(w+1) then w else Nat.sqrt n
theorem fast_eq (n : ℕ) : fast n = Nat.sqrt n := by
  unfold fast
  dsimp only
  split
  · exact Nat.eq_sqrt.mpr (by assumption)
  · rfl
def rootF (p : I) : I := ⟨fast (p.a*Q).toNat,(fast (p.b*Q).toNat:ℤ)+1⟩
def denF (x y z : I) := mul (unit x) (rootF (det x y z))
def readyF (x y z : I) : Bool := decide (0 < (unit x).a ∧ 0 < (det x y z).a ∧ 0 < (denF x y z).a)
def slopeF (A B C U m : ℤ) (h x y z : I) :=
  let n := add (add (mul (nt (-A)) (unit x)) (mul (nt B) (sub z (mul x y)))) (mul (nt C) (sub y (mul x z)))
  add (add (nt U) (mul n (inv (denF x y z))))
      (mul (nt m) (mul (nt 2) (add (mul (sub y h) (sub z h)) (mul (sub (nt 1) h) (sub h x)))))
def debitF (a b c u m : ℤ) (h X Y Z : I) (i : ℤ) :=
  (mul (slopeF a b c u m h X Y Z) (sub X (QPt i))).a
def checkF (p : Price) (X Y Z : I) (m i j k : ℤ) (s t r : ℕ) : Bool :=
  decide (X.a ≤ i ∧ i ≤ X.b) && decide (Y.a ≤ j ∧ j ≤ Y.b) && decide (Z.a ≤ k ∧ k ≤ Z.b) &&
  decide (if p.rim then 0 ≤ m else m ≤ 0) &&
  readyF X Y Z && readyF Y X Z && readyF Z X Y &&
  angleCheck p.a i j k s && angleCheck p.b j i k t && angleCheck p.c k i j r &&
  decide (p.need*Q ≤ (base p.a s).a + (base p.b t).a + (base p.c r).a + (credit p m i j k).a +
      debitF p.a p.b p.c p.u m p.H X Y Z i +
      debitF p.b p.a p.c p.v m p.H Y X Z j +
      debitF p.c p.a p.b p.w m p.H Z X Y k)

theorem den_eq (x y z : I) : denF x y z = denom x y z := by
  simp only [denF,denom,rootF,root,fast_eq]
theorem ready_eq (x y z : I) : readyF x y z = decide (ready x y z) := by
  apply Bool.eq_iff_iff.mpr
  simp only [readyF,decide_eq_true_eq,ready,den_eq]
theorem debit_eq (a b c u m : ℤ) (h X Y Z : I) (i : ℤ) :
    debitF a b c u m h X Y Z i = debit a b c u m h X Y Z i := by
  simp only [debitF,debit,slopeF,Fixed.slope,den_eq]
theorem check_eq (p : Price) (X Y Z : I) (m i j k : ℤ) (s t r : ℕ) :
    checkF p X Y Z m i j k s t r = check p X Y Z m i j k s t r := by
  simp only [checkF,check,ready_eq,debit_eq]

def replay (q : Price) (X Y Z : I) (a b c : Bank) : Trace → Bool
  | .cut => decide ((shift q.H X Y Z).b < 0)
  | .pay m i j k s t r =>
    match a.item,b.item,c.item with
    | some u,some v,some w => checkF (adjusted q u v w) X Y Z m i j k s t r
    | _,_,_ => false
  | .x u v => replay q (lo X) Y Z a.l b c u && replay q (hi X) Y Z a.r b c v
  | .y u v => replay q X (lo Y) Z a b.l c u && replay q X (hi Y) Z a b.r c v
  | .z u v => replay q X Y (lo Z) a b c.l u && replay q X Y (hi Z) a b c.r v

theorem agrees (q : Price) (X Y Z : I) (a b c : Bank) (w : Trace) :
    run q X Y Z a b c w = replay q X Y Z a b c w := by
  induction w generalizing X Y Z a b c with
  | cut => rfl
  | pay =>
    rw [run,replay]
    cases a.item <;> cases b.item <;> cases c.item <;> simp only [check_eq]
  | x _ _ l r => simp only [run,replay,l,r]
  | y _ _ l r => simp only [run,replay,l,r]
  | z _ _ l r => simp only [run,replay,l,r]

end Thomson.Graph18.Joined.Fast
#print axioms Thomson.Graph18.Joined.Fast.agrees
