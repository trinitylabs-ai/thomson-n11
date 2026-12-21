import BoxFirst537
namespace T537
open Box725 Anchor725
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
structure Six (α : Type) where
  xx : α
  xy : α
  xz : α
  yy : α
  yz : α
  zz : α

def sqI (x : I) : I := ⟨max 0 (times x x).l, (times x x).h⟩
def dotI (a b : B) : I :=
  plus (plus (times a.x b.x) (times a.y b.y)) (times a.z b.z)
def mul2 (x y : I) : I := byNat (times x y) 2
def qformI (h : Six I) (d : B) : I :=
  plus (plus (plus (times h.xx (sqI d.x)) (times h.xy (mul2 d.x d.y)))
    (plus (times h.xz (mul2 d.x d.z)) (times h.yy (sqI d.y))))
    (plus (times h.yz (mul2 d.y d.z)) (times h.zz (sqI d.z)))

def cbox (a : A) : B := ⟨scalar a.x,scalar a.y,scalar a.z⟩
def del (a : A) (b : B) : B :=
  ⟨minus b.x (scalar a.x), minus b.y (scalar a.y), minus b.z (scalar a.z)⟩
def grd (b : B) (r : I) : B :=
  ⟨gx false r b.x b.y b.z,gx false r b.y b.x b.z,minus (scalar 0) r⟩
def diagI (x g c f : I) :=
  quot (minus (byNat (times x g) (2 * 262144^5)) (times c f)) (den false x)
def hes (b : B) (r : I) : Six I :=
  let t := times (times r r) r
  let g := grd b r
  let c := numerator false b.x b.z b.y
  let f := times (den false b.z) t
  ⟨diagI b.x g.x c f, f,
    times (minus (scalar 0) (numerator false b.y b.x b.z)) t,
    diagI b.y g.y c f,
    times (minus (scalar 0) (numerator false b.x b.y b.z)) t,
    times (minus (scalar 0) c) t⟩
def linI (x : I) (c : Int) := byNat (plus (plus x (scalar c)) (scalar c)) 2
def crossI (x y : I) (c d : Int) :=
  plus (scalar (2*c*d)) (times (plus x (scalar c)) (plus y (scalar d)))
def factor (p i m d : Nat) := scalar (coef p i * m * q^d)

def polG (a : A) : B :=
  ⟨(plus (plus (plus (plus (factor a.poly 15 1 3) (times (factor a.poly 16 1 2) (scalar a.z))) (plus (times (times (factor a.poly 17 1 1) (scalar a.z)) (scalar a.z)) (plus (times (times (times (factor a.poly 18 1 0) (scalar a.z)) (scalar a.z)) (scalar a.z)) (times (factor a.poly 19 1 2) (scalar a.y))))) (plus (plus (times (times (factor a.poly 20 1 1) (scalar a.y)) (scalar a.z)) (times (times (times (factor a.poly 21 1 0) (scalar a.y)) (scalar a.z)) (scalar a.z))) (plus (times (times (factor a.poly 22 1 1) (scalar a.y)) (scalar a.y)) (plus (times (times (times (factor a.poly 23 1 0) (scalar a.y)) (scalar a.y)) (scalar a.z)) (times (times (times (factor a.poly 24 1 0) (scalar a.y)) (scalar a.y)) (scalar a.y)))))) (plus (plus (plus (times (factor a.poly 25 2 2) (scalar a.x)) (times (times (factor a.poly 26 2 1) (scalar a.x)) (scalar a.z))) (plus (times (times (times (factor a.poly 27 2 0) (scalar a.x)) (scalar a.z)) (scalar a.z)) (plus (times (times (factor a.poly 28 2 1) (scalar a.x)) (scalar a.y)) (times (times (times (factor a.poly 29 2 0) (scalar a.x)) (scalar a.y)) (scalar a.z))))) (plus (plus (times (times (times (factor a.poly 30 2 0) (scalar a.x)) (scalar a.y)) (scalar a.y)) (times (times (factor a.poly 31 3 1) (scalar a.x)) (scalar a.x))) (plus (times (times (times (factor a.poly 32 3 0) (scalar a.x)) (scalar a.x)) (scalar a.z)) (plus (times (times (times (factor a.poly 33 3 0) (scalar a.x)) (scalar a.x)) (scalar a.y)) (times (times (times (factor a.poly 34 4 0) (scalar a.x)) (scalar a.x)) (scalar a.x))))))),
  (plus (plus (plus (plus (factor a.poly 5 1 3) (times (factor a.poly 6 1 2) (scalar a.z))) (plus (times (times (factor a.poly 7 1 1) (scalar a.z)) (scalar a.z)) (plus (times (times (times (factor a.poly 8 1 0) (scalar a.z)) (scalar a.z)) (scalar a.z)) (times (factor a.poly 9 2 2) (scalar a.y))))) (plus (plus (times (times (factor a.poly 10 2 1) (scalar a.y)) (scalar a.z)) (times (times (times (factor a.poly 11 2 0) (scalar a.y)) (scalar a.z)) (scalar a.z))) (plus (times (times (factor a.poly 12 3 1) (scalar a.y)) (scalar a.y)) (plus (times (times (times (factor a.poly 13 3 0) (scalar a.y)) (scalar a.y)) (scalar a.z)) (times (times (times (factor a.poly 14 4 0) (scalar a.y)) (scalar a.y)) (scalar a.y)))))) (plus (plus (plus (times (factor a.poly 19 1 2) (scalar a.x)) (times (times (factor a.poly 20 1 1) (scalar a.x)) (scalar a.z))) (plus (times (times (times (factor a.poly 21 1 0) (scalar a.x)) (scalar a.z)) (scalar a.z)) (plus (times (times (factor a.poly 22 2 1) (scalar a.x)) (scalar a.y)) (times (times (times (factor a.poly 23 2 0) (scalar a.x)) (scalar a.y)) (scalar a.z))))) (plus (plus (times (times (times (factor a.poly 24 3 0) (scalar a.x)) (scalar a.y)) (scalar a.y)) (times (times (factor a.poly 28 1 1) (scalar a.x)) (scalar a.x))) (plus (times (times (times (factor a.poly 29 1 0) (scalar a.x)) (scalar a.x)) (scalar a.z)) (plus (times (times (times (factor a.poly 30 2 0) (scalar a.x)) (scalar a.x)) (scalar a.y)) (times (times (times (factor a.poly 33 1 0) (scalar a.x)) (scalar a.x)) (scalar a.x))))))),
  (plus (plus (plus (plus (factor a.poly 1 1 3) (times (factor a.poly 2 2 2) (scalar a.z))) (plus (times (times (factor a.poly 3 3 1) (scalar a.z)) (scalar a.z)) (plus (times (times (times (factor a.poly 4 4 0) (scalar a.z)) (scalar a.z)) (scalar a.z)) (times (factor a.poly 6 1 2) (scalar a.y))))) (plus (plus (times (times (factor a.poly 7 2 1) (scalar a.y)) (scalar a.z)) (times (times (times (factor a.poly 8 3 0) (scalar a.y)) (scalar a.z)) (scalar a.z))) (plus (times (times (factor a.poly 10 1 1) (scalar a.y)) (scalar a.y)) (plus (times (times (times (factor a.poly 11 2 0) (scalar a.y)) (scalar a.y)) (scalar a.z)) (times (times (times (factor a.poly 13 1 0) (scalar a.y)) (scalar a.y)) (scalar a.y)))))) (plus (plus (plus (times (factor a.poly 16 1 2) (scalar a.x)) (times (times (factor a.poly 17 2 1) (scalar a.x)) (scalar a.z))) (plus (times (times (times (factor a.poly 18 3 0) (scalar a.x)) (scalar a.z)) (scalar a.z)) (plus (times (times (factor a.poly 20 1 1) (scalar a.x)) (scalar a.y)) (times (times (times (factor a.poly 21 2 0) (scalar a.x)) (scalar a.y)) (scalar a.z))))) (plus (plus (times (times (times (factor a.poly 23 1 0) (scalar a.x)) (scalar a.y)) (scalar a.y)) (times (times (factor a.poly 26 1 1) (scalar a.x)) (scalar a.x))) (plus (times (times (times (factor a.poly 27 2 0) (scalar a.x)) (scalar a.x)) (scalar a.z)) (plus (times (times (times (factor a.poly 29 1 0) (scalar a.x)) (scalar a.x)) (scalar a.y)) (times (times (times (factor a.poly 32 1 0) (scalar a.x)) (scalar a.x)) (scalar a.x)))))))⟩
def polH (a : A) (b : B) : Six I :=
  ⟨(plus (plus (plus (times (factor a.poly 25 2 2) (scalar 6)) (times (factor a.poly 26 2 1) (linI b.z a.z))) (plus (times (factor a.poly 27 2 0) (crossI b.z b.z a.z a.z)) (plus (times (factor a.poly 28 2 1) (linI b.y a.y)) (times (factor a.poly 29 2 0) (crossI b.y b.z a.y a.z))))) (plus (plus (times (factor a.poly 30 2 0) (crossI b.y b.y a.y a.y)) (times (factor a.poly 31 6 1) (linI b.x a.x))) (plus (times (factor a.poly 32 6 0) (crossI b.x b.z a.x a.z)) (plus (times (factor a.poly 33 6 0) (crossI b.x b.y a.x a.y)) (times (factor a.poly 34 12 0) (crossI b.x b.x a.x a.x)))))),
  (plus (plus (plus (times (factor a.poly 19 1 2) (scalar 6)) (times (factor a.poly 20 1 1) (linI b.z a.z))) (plus (times (factor a.poly 21 1 0) (crossI b.z b.z a.z a.z)) (plus (times (factor a.poly 22 2 1) (linI b.y a.y)) (times (factor a.poly 23 2 0) (crossI b.y b.z a.y a.z))))) (plus (plus (times (factor a.poly 24 3 0) (crossI b.y b.y a.y a.y)) (times (factor a.poly 28 2 1) (linI b.x a.x))) (plus (times (factor a.poly 29 2 0) (crossI b.x b.z a.x a.z)) (plus (times (factor a.poly 30 4 0) (crossI b.x b.y a.x a.y)) (times (factor a.poly 33 3 0) (crossI b.x b.x a.x a.x)))))),
  (plus (plus (plus (times (factor a.poly 16 1 2) (scalar 6)) (times (factor a.poly 17 2 1) (linI b.z a.z))) (plus (times (factor a.poly 18 3 0) (crossI b.z b.z a.z a.z)) (plus (times (factor a.poly 20 1 1) (linI b.y a.y)) (times (factor a.poly 21 2 0) (crossI b.y b.z a.y a.z))))) (plus (plus (times (factor a.poly 23 1 0) (crossI b.y b.y a.y a.y)) (times (factor a.poly 26 2 1) (linI b.x a.x))) (plus (times (factor a.poly 27 4 0) (crossI b.x b.z a.x a.z)) (plus (times (factor a.poly 29 2 0) (crossI b.x b.y a.x a.y)) (times (factor a.poly 32 3 0) (crossI b.x b.x a.x a.x)))))),
  (plus (plus (plus (times (factor a.poly 9 2 2) (scalar 6)) (times (factor a.poly 10 2 1) (linI b.z a.z))) (plus (times (factor a.poly 11 2 0) (crossI b.z b.z a.z a.z)) (plus (times (factor a.poly 12 6 1) (linI b.y a.y)) (times (factor a.poly 13 6 0) (crossI b.y b.z a.y a.z))))) (plus (plus (times (factor a.poly 14 12 0) (crossI b.y b.y a.y a.y)) (times (factor a.poly 22 2 1) (linI b.x a.x))) (plus (times (factor a.poly 23 2 0) (crossI b.x b.z a.x a.z)) (plus (times (factor a.poly 24 6 0) (crossI b.x b.y a.x a.y)) (times (factor a.poly 30 2 0) (crossI b.x b.x a.x a.x)))))),
  (plus (plus (plus (times (factor a.poly 6 1 2) (scalar 6)) (times (factor a.poly 7 2 1) (linI b.z a.z))) (plus (times (factor a.poly 8 3 0) (crossI b.z b.z a.z a.z)) (plus (times (factor a.poly 10 2 1) (linI b.y a.y)) (times (factor a.poly 11 4 0) (crossI b.y b.z a.y a.z))))) (plus (plus (times (factor a.poly 13 3 0) (crossI b.y b.y a.y a.y)) (times (factor a.poly 20 1 1) (linI b.x a.x))) (plus (times (factor a.poly 21 2 0) (crossI b.x b.z a.x a.z)) (plus (times (factor a.poly 23 2 0) (crossI b.x b.y a.x a.y)) (times (factor a.poly 29 1 0) (crossI b.x b.x a.x a.x)))))),
  (plus (plus (plus (times (factor a.poly 2 2 2) (scalar 6)) (times (factor a.poly 3 6 1) (linI b.z a.z))) (plus (times (factor a.poly 4 12 0) (crossI b.z b.z a.z a.z)) (plus (times (factor a.poly 7 2 1) (linI b.y a.y)) (times (factor a.poly 8 6 0) (crossI b.y b.z a.y a.z))))) (plus (plus (times (factor a.poly 11 2 0) (crossI b.y b.y a.y a.y)) (times (factor a.poly 17 2 1) (linI b.x a.x))) (plus (times (factor a.poly 18 6 0) (crossI b.x b.z a.x a.z)) (plus (times (factor a.poly 21 2 0) (crossI b.x b.y a.x a.y)) (times (factor a.poly 27 2 0) (crossI b.x b.x a.x a.x))))))⟩
def rg (u v : I) := minus (byNat u (262144^6)) v
def rh (u v : I) := minus (byNat u (6 * 262144)) v
def gd (g d : B) : B := ⟨rg g.x d.x,rg g.y d.y,rg g.z d.z⟩
def hd (h e : Six I) : Six I :=
  ⟨rh h.xx e.xx,rh h.xy e.xy,rh h.xz e.xz,rh h.yy e.yy,rh h.yz e.yz,rh h.zz e.zz⟩
def priceL (a : A) (b : B) (r : I) : I :=
  dotI (gd (grd (cbox a) r) (polG a)) (del a b)
def priceQ (a : A) (b : B) (s : I) : I :=
  qformI (hd (hes b s) (polH a b)) (del a b)
def bill (a : A) (b : B) (r s : I) :=
  plus (byNat (priceL a b r) 12) (priceQ a b s)

def safeD (b : B) := decide (0 < (den false b.x).l ∧ 0 < (den false b.y).l)
def leaf (a : A) (b : B) (r s : I) : Bool :=
  decide (a.mode = 0) && check a && safeD (cbox a) && safeD b &&
  rtest r (rad false (cbox a)) && rtest s (rad false b) &&
    decide (0 ≤ 12 * credit a + U * (bill a b r s).l)
inductive Tree where
  | tip (k i j l h : Nat)
  | x (L R : Tree)
  | y (L R : Tree)
  | z (L R : Tree)
def covers (a : A) (b : B) : Tree → Bool
  | .tip k i j l h => leaf (mid a b k) b ⟨i,j⟩ ⟨l,h⟩
  | .x L R => covers a {b with x:=halfL b.x} L && covers a {b with x:=halfH b.x} R
  | .y L R => covers a {b with y:=halfL b.y} L && covers a {b with y:=halfH b.y} R
  | .z L R => covers a {b with z:=halfL b.z} L && covers a {b with z:=halfH b.z} R
def size : Tree → Nat
  | .tip _ _ _ _ _ => 1
  | .x l r | .y l r | .z l r => size l + size r

theorem both {l r : Bool} (hl : l = true) (hr : r = true) : (l && r) = true := by
  rw [hl,hr];rfl
end T537
#print axioms T537.covers

