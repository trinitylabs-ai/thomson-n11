/-!
# Interval jets up to third order: the computational core (step 7-5)

Everything here is plain, executable integer arithmetic; no mathematics is
asserted.  An integer `m` stands for the real number `m / 2^96`.

* `I`     : an interval with fixed-point integer end points;
* `Jet`   : value, gradient, Hessian and (optionally) third-derivative
            enclosures with respect to a short list of *active* variables;
* `Expr`  : arithmetic expressions with square roots and reciprocals;
* `eval`  : interval evaluation of an expression to a jet.

Soundness (every real value, first and second derivative lies in the computed
intervals) is proved separately in `IntervalJetSound.lean`.

The functions are written so that the Lean kernel can run them: every
intermediate jet is forced by `Jet.settle` before it is used again.

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace IJet

/-- Number of fractional bits. -/
def P : Nat := 96
/-- The fixed-point scale `2^96`. -/
def S : Int := 79228162514264337593543950336
/-- `S * S`. -/
def S2 : Int := S * S

structure I where
  lo : Int
  hi : Int

namespace I

def zero : I := ⟨0, 0⟩
def one : I := ⟨S, S⟩
def half : I := ⟨39614081257132168796771975168, 39614081257132168796771975168⟩
def quarter : I := ⟨19807040628566084398385987584, 19807040628566084398385987584⟩
def two : I := ⟨2 * S, 2 * S⟩
def six : I := ⟨6 * S, 6 * S⟩
/-- The exact constant `3/8`. -/
def c38 : I := ⟨29710560942849126597578981376, 29710560942849126597578981376⟩
def pt (n : Int) : I := ⟨n, n⟩

def isZero (a : I) : Bool := a.lo == 0 && a.hi == 0
def wf (a : I) : Bool := decide (a.lo ≤ a.hi)

def add (a b : I) : I := ⟨a.lo + b.lo, a.hi + b.hi⟩
def sub (a b : I) : I := ⟨a.lo - b.hi, a.hi - b.lo⟩
def neg (a : I) : I := ⟨-a.hi, -a.lo⟩

/-- Round a double-scale integer down / up to single scale. -/
def fdown (x : Int) : Int := x / S
def fup (x : Int) : Int := -((-x) / S)

def mul (a b : I) : I :=
  bif a.isZero || b.isZero then zero else
    let p1 := a.lo * b.lo
    let p2 := a.lo * b.hi
    let p3 := a.hi * b.lo
    let p4 := a.hi * b.hi
    ⟨fdown (min (min p1 p2) (min p3 p4)), fup (max (max p1 p2) (max p3 p4))⟩

/-- Multiply by an exact fixed-point constant. -/
def scale (c : Int) (a : I) : I :=
  bif a.isZero then zero else
    bif decide (0 ≤ c) then ⟨fdown (c * a.lo), fup (c * a.hi)⟩
    else ⟨fdown (c * a.hi), fup (c * a.lo)⟩

/-- Reciprocal of a positive interval (meaningful only if `0 < a.lo`). -/
def inv (a : I) : I := ⟨S2 / a.hi, -((-S2) / a.lo)⟩

/-- An upper bound for `|x| * 2^96` when `x` lies in the interval. -/
def absUpper (a : I) : Int := max (-a.lo) a.hi

/-- Inclusion test: `a ⊆ b`. -/
def within (a b : I) : Bool := decide (b.lo ≤ a.lo) && decide (a.hi ≤ b.hi)

end I

/-- Newton iteration for the integer square root, decreasing from `x`. -/
def sqrtIter (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x =>
      let y := (x + n / x) / 2
      bif Nat.blt y x then sqrtIter n k y else x

/-- A candidate for `⌊√n⌋` (correct for `n < 2^196`; its use is always checked). -/
def natSqrt (n : Nat) : Nat := sqrtIter n 64 316912650057057350374175801344

/-- Square root of a positive interval, with a validity flag. -/
def sqrtI (a : I) : Bool × I :=
  let nlo := (a.lo * S).toNat
  let nhi := (a.hi * S).toNat
  let l : Int := Int.ofNat (natSqrt nlo)
  let h : Int := Int.ofNat (natSqrt nhi) + 1
  (decide (0 < a.lo) && decide (l * l ≤ a.lo * S) && decide (a.hi * S ≤ h * h) && decide (0 < l), ⟨l, h⟩)

/-! ### Small list utilities with structural recursion -/

def tab {α : Type} : Nat → (Nat → α) → List α
  | 0, _ => []
  | m + 1, f => f 0 :: tab m (fun a => f (a + 1))

def nth {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, a + 1 => nth d xs a

def nthOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, a + 1 => nthOpt xs a

/-- Position of the first occurrence of `k`. -/
def posOf (k : Nat) : List Nat → Option Nat
  | [] => none
  | v :: vs => bif v == k then some 0 else
      match posOf k vs with
      | some a => some (a + 1)
      | none => none

def allWf : List I → Bool
  | [] => true
  | x :: xs => x.wf && allWf xs

def allWf2 : List (List I) → Bool
  | [] => true
  | r :: rs => allWf r && allWf2 rs

def allWf3 : List (List (List I)) → Bool
  | [] => true
  | r :: rs => allWf2 r && allWf3 rs

/-! ### Jets -/

structure Jet where
  ok : Bool
  v : I
  g : List I
  h : List (List I)
  t : List (List (List I))

namespace Jet

def bad : Jet := ⟨false, I.zero, [], [], []⟩
def gAt (J : Jet) (a : Nat) : I := nth I.zero J.g a
def hAt (J : Jet) (a b : Nat) : I := nth I.zero (nth [] J.h a) b
def tAt (J : Jet) (a b c : Nat) : I := nth I.zero (nth [] (nth [] J.t a) b) c

/-- Build a jet from entry functions.  The third-derivative layer is filled
only if `d3` is set. -/
def mk' (m : Nat) (d3 ok : Bool) (v : I) (G : Nat → I) (H : Nat → Nat → I)
    (T3 : Nat → Nat → Nat → I) : Jet :=
  ⟨ok, v, tab m G, tab m (fun a => tab m (H a)),
    bif d3 then tab m (fun a => tab m (fun b => tab m (T3 a b))) else []⟩

/-- Force every entry (this is what keeps kernel evaluation linear). -/
def settle (J : Jet) : Jet :=
  bif J.ok && J.v.wf && allWf J.g && allWf2 J.h && allWf3 J.t then J else bad

end Jet

def jconst (m : Nat) (d3 : Bool) (c : I) : Jet :=
  Jet.mk' m d3 true c (fun _ => I.zero) (fun _ _ => I.zero) (fun _ _ _ => I.zero)

def jvar (m : Nat) (d3 : Bool) (vs : List Nat) (k : Nat) (x : I) : Jet :=
  Jet.mk' m d3 true x (fun a => bif nth k.succ vs a == k then I.one else I.zero)
    (fun _ _ => I.zero) (fun _ _ _ => I.zero)

def jadd (m : Nat) (d3 : Bool) (f g : Jet) : Jet :=
  Jet.mk' m d3 (f.ok && g.ok) (f.v.add g.v)
    (fun a => (f.gAt a).add (g.gAt a))
    (fun a b => (f.hAt a b).add (g.hAt a b))
    (fun a b c => (f.tAt a b c).add (g.tAt a b c))

def jsub (m : Nat) (d3 : Bool) (f g : Jet) : Jet :=
  Jet.mk' m d3 (f.ok && g.ok) (f.v.sub g.v)
    (fun a => (f.gAt a).sub (g.gAt a))
    (fun a b => (f.hAt a b).sub (g.hAt a b))
    (fun a b c => (f.tAt a b c).sub (g.tAt a b c))

def jmul (m : Nat) (d3 : Bool) (f g : Jet) : Jet :=
  Jet.mk' m d3 (f.ok && g.ok) (f.v.mul g.v)
    (fun a => (f.v.mul (g.gAt a)).add (g.v.mul (f.gAt a)))
    (fun a b => ((f.v.mul (g.hAt a b)).add (g.v.mul (f.hAt a b))).add
      (((f.gAt a).mul (g.gAt b)).add ((f.gAt b).mul (g.gAt a))))
    (fun a b c =>
      (((f.v.mul (g.tAt a b c)).add (g.v.mul (f.tAt a b c))).add
        ((((f.gAt a).mul (g.hAt b c)).add ((f.gAt b).mul (g.hAt a c))).add
          ((f.gAt c).mul (g.hAt a b)))).add
        ((((g.gAt a).mul (f.hAt b c)).add ((g.gAt b).mul (f.hAt a c))).add
          ((g.gAt c).mul (f.hAt a b))))

def jsq (m : Nat) (d3 : Bool) (f : Jet) : Jet := jmul m d3 f f

/-- Composition with a scalar function whose value and first three
derivatives at the inner value are enclosed by `c0`, `c1`, `c2`, `c3`. -/
def jchain (m : Nat) (d3 : Bool) (f : Jet) (ok : Bool) (c0 c1 c2 c3 : I) : Jet :=
  Jet.mk' m d3 (f.ok && ok) c0
    (fun a => c1.mul (f.gAt a))
    (fun a b => (c1.mul (f.hAt a b)).add (c2.mul ((f.gAt a).mul (f.gAt b))))
    (fun a b c =>
      ((c1.mul (f.tAt a b c)).add
        (c2.mul ((((f.gAt a).mul (f.hAt b c)).add ((f.gAt b).mul (f.hAt a c))).add
          ((f.gAt c).mul (f.hAt a b))))).add
        (c3.mul ((f.gAt a).mul ((f.gAt b).mul (f.gAt c)))))

def jsqrt (m : Nat) (d3 : Bool) (f : Jet) : Jet :=
  let r := sqrtI f.v
  let w := r.2.inv
  jchain m d3 f r.1 r.2 (w.mul I.half) ((w.mul (w.mul w)).mul I.quarter).neg
    (((w.mul (w.mul w)).mul (w.mul w)).mul I.c38)

def jinv (m : Nat) (d3 : Bool) (f : Jet) : Jet :=
  let w := f.v.inv
  jchain m d3 f (decide (0 < f.v.lo)) w (w.mul w).neg ((w.mul (w.mul w)).mul I.two)
    ((((w.mul w).mul (w.mul w)).mul I.six).neg)

/-! ### Expressions -/

inductive Expr where
  | const (n : Int)
  | atom (k : Nat)
  | var (k : Nat)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | sq (a : Expr)
  | sqrt (a : Expr)
  | inv (a : Expr)

/-- Evaluation context: whether third derivatives are computed, active
variables, their intervals, and the table of enclosures of the named
constants (`atom`s). -/
structure Ctx where
  d3 : Bool
  vs : List Nat
  X : List I
  T : List I

def lookupVar (k : Nat) : List Nat → List I → Option I
  | v :: vs, x :: xs => bif v == k then some x else lookupVar k vs xs
  | _, _ => none

def eval (c : Ctx) : Expr → Jet
  | .const n => jconst c.vs.length c.d3 (I.pt n)
  | .atom k =>
      match nthOpt c.T k with
      | some t => jconst c.vs.length c.d3 t
      | none => Jet.bad
  | .var k =>
      match lookupVar k c.vs c.X with
      | some x => jvar c.vs.length c.d3 c.vs k x
      | none => Jet.bad
  | .add a b => (jadd c.vs.length c.d3 (eval c a) (eval c b)).settle
  | .sub a b => (jsub c.vs.length c.d3 (eval c a) (eval c b)).settle
  | .mul a b => (jmul c.vs.length c.d3 (eval c a) (eval c b)).settle
  | .sq a => (jsq c.vs.length c.d3 (eval c a)).settle
  | .sqrt a => (jsqrt c.vs.length c.d3 (eval c a)).settle
  | .inv a => (jinv c.vs.length c.d3 (eval c a)).settle

/-! ### Assembly of a sum of terms with different active variables -/

structure Term where
  e : Expr
  vs : List Nat

def evalTerm (d3 : Bool) (T box : List I) (t : Term) : Jet :=
  eval ⟨d3, t.vs, t.vs.map (nth I.zero box), T⟩ t.e

/-- Gradient entry `i` of the sum. -/
def sumG (i : Nat) : List Term → List Jet → I
  | t :: ts, J :: Js =>
      match posOf i t.vs with
      | some a => (J.gAt a).add (sumG i ts Js)
      | none => sumG i ts Js
  | _, _ => I.zero

/-- Hessian entry `(i, j)` of the sum. -/
def sumH (i j : Nat) : List Term → List Jet → I
  | t :: ts, J :: Js =>
      match posOf i t.vs, posOf j t.vs with
      | some a, some b => (J.hAt a b).add (sumH i j ts Js)
      | _, _ => sumH i j ts Js
  | _, _ => I.zero

/-- Third-derivative entry `(i, j, k)` of the sum. -/
def sumT (i j k : Nat) : List Term → List Jet → I
  | t :: ts, J :: Js =>
      match posOf i t.vs, posOf j t.vs, posOf k t.vs with
      | some a, some b, some c => (J.tAt a b c).add (sumT i j k ts Js)
      | _, _, _ => sumT i j k ts Js
  | _, _ => I.zero

def sumV : List Jet → I
  | [] => I.zero
  | J :: Js => J.v.add (sumV Js)

/-! ### Comparison of computed jets with literal jets -/

def withinList : List I → List I → Bool
  | [], [] => true
  | a :: as, b :: bs => a.within b && withinList as bs
  | _, _ => false

def withinMat : List (List I) → List (List I) → Bool
  | [], [] => true
  | a :: as, b :: bs => withinList a b && withinMat as bs
  | _, _ => false

def withinTen : List (List (List I)) → List (List (List I)) → Bool
  | [], [] => true
  | a :: as, b :: bs => withinMat a b && withinTen as bs
  | _, _ => false

/-- The computed jet is valid and lies entrywise inside the literal jet. -/
def jetIn (J L : Jet) : Bool :=
  J.ok && J.v.within L.v && withinList J.g L.g && withinMat J.h L.h && withinTen J.t L.t

/-- Every term, evaluated over the box, lies inside its literal jet. -/
def checkTerms (d3 : Bool) (T box : List I) : List Term → List Jet → Bool
  | [], [] => true
  | t :: ts, L :: Ls => jetIn (evalTerm d3 T box t) L && checkTerms d3 T box ts Ls
  | _, _ => false

/-! ### Generic checks -/

def sumRange : Nat → (Nat → I) → I
  | 0, _ => I.zero
  | n + 1, f => (sumRange n f).add (f n)

def sumRangeInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRangeInt n f + f n

def allRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allRange n p && p n

/-- Every closed expression evaluates inside the corresponding literal interval. -/
def checkTable : List Expr → List I → Bool
  | [], [] => true
  | e :: es, t :: ts =>
      ((eval ⟨false, [], [], []⟩ e).ok && (eval ⟨false, [], [], []⟩ e).v.within t)
        && checkTable es ts
  | _, _ => false

def matI (H : List (List I)) (i j : Nat) : I := nth I.zero (nth [] H i) j
def matZ (R : List (List Int)) (i j : Nat) : Int := nth 0 (nth [] R i) j

/-- Global gradient, Hessian and third-derivative slice from literal jets. -/
def gradOf (N : Nat) (ts : List Term) (Ls : List Jet) : List I :=
  tab N (fun i => sumG i ts Ls)
def hessOf (N : Nat) (ts : List Term) (Ls : List Jet) : List (List I) :=
  tab N (fun i => tab N (fun j => sumH i j ts Ls))
def sliceOf (N k : Nat) (ts : List Term) (Ls : List Jet) : List (List I) :=
  tab N (fun i => tab N (fun j => sumT i j k ts Ls))

/-- A point-interval matrix from an exact fixed-point matrix. -/
def ptMat (N : Nat) (V : List (List Int)) : List (List I) :=
  tab N (fun i => tab N (fun j => I.pt (matZ V i j)))

/-- Enclosure of `δ_ij - Σ_k R_ik H_kj`. -/
def newtonEntry (N : Nat) (R : List (List Int)) (H : List (List I)) (i j : Nat) : I :=
  (bif i == j then I.one else I.zero).sub
    (sumRange N (fun k => I.scale (matZ R i k) (matI H k j)))

/-- Every absolute row sum of `1 - R H` is at most `K` (fixed point). -/
def checkContraction (N : Nat) (R : List (List Int)) (H : List (List I)) (K : Int) : Bool :=
  allRange N (fun i =>
    decide (sumRangeInt N (fun j => (newtonEntry N R H i j).absUpper) ≤ K))

/-- Every entry of `R g` is at most `eta` in absolute value (fixed point). -/
def checkShift (N : Nat) (R : List (List Int)) (G : List I) (eta : Int) : Bool :=
  allRange N (fun i =>
    decide ((sumRange N (fun j => I.scale (matZ R i j) (nth I.zero G j))).absUpper ≤ eta))

/-- `(H U)_aj = Σ_b H_ab U_bj`. -/
def congP (N : Nat) (U : List (List Int)) (H : List (List I)) : List (List I) :=
  tab N (fun a => tab N (fun j => sumRange N (fun b => I.scale (matZ U b j) (matI H a b))))

def congOfP (N : Nat) (U : List (List Int)) (Pm : List (List I)) (i j : Nat) : I :=
  sumRange N (fun a => I.scale (matZ U a i) (matI Pm a j))

/-- Enclosure of the congruence entry `(Uᵀ H U)_ij`. -/
def congEntry (N : Nat) (U : List (List Int)) (H : List (List I)) (i j : Nat) : I :=
  congOfP N U (congP N U H) i j

/-- `|(Uᵀ T U)_ij| ≤ W_ij` for all `i, j` (fixed point). -/
def checkVar (N : Nat) (U : List (List Int)) (T : List (List I)) (W : List (List Int)) : Bool :=
  allRange N (fun i => allRange N (fun j =>
    decide ((congEntry N U T i j).absUpper ≤ matZ W i j)))

def varSum (N : Nat) (Ws : List (List (List Int))) (i j : Nat) : Int :=
  sumRangeInt N (fun k => matZ (nth [] Ws k) i j)

/-- Diagonal-dominance margins of `Uᵀ Hess U` over the cube of radius
`rnum / rden`: for every row,
`m ≤ M_ii(c).lo - r W_ii - Σ_{j ≠ i} (|M_ij(c)| + r W_ij)`,
where `W = Σ_k W_k` bounds the variation of `Uᵀ Hess U` per unit radius. -/
def checkMargins (N : Nat) (U : List (List Int)) (Hc : List (List I))
    (Ws : List (List (List Int))) (rnum rden m : Int) : Bool :=
  allRange N (fun i =>
    decide (m * rden + rnum * varSum N Ws i i
      + sumRangeInt N (fun j => bif j == i then 0 else
          (congEntry N U Hc i j).absUpper * rden + rnum * varSum N Ws i j)
      ≤ (congEntry N U Hc i i).lo * rden))

/-- `Σ_ij U_ij² ≤ F` (fixed point). -/
def checkFrob (N : Nat) (U : List (List Int)) (F : Int) : Bool :=
  decide (sumRangeInt N (fun i => sumRangeInt N (fun j => matZ U i j * matZ U i j)) ≤ F * S)

end IJet
