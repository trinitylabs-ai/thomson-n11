import PairModelIdeal

/-! Lossless sparse address maps on six powers.  The auxiliary data
provide a peeling order. For every exponent and every address of
minimum cost, the table has to identify the exponent uniquely.  A
collision with any other exponent at that address therefore points
strictly down the order. This is a deterministic injectivity test. -/

namespace Thomson.Radix.Sieve
open Ideal

def deg (x : Powers) := let (a,b,c,d,e,f) := x; a+b+c+d+e+f
def serial (x : Powers) :=
  let (a,b,c,d,e,f) := x
  a + 17*(b + 17*(c + 17*(d + 17*(e + 17*f))))

structure Plane where
  q : Nat
  d : Nat
  e : Nat
  f : Nat
  hint : Nat
def lin (p : Plane) (x : Powers) :=
  let (a,b,c,d,e,f) := x
  a + 17*(b + 17*c) + p.d*d + p.e*e + p.f*f
def address (p : Plane) (x : Powers) := lin p x % p.q
def trace (p : Plane) (x : Powers) := (p.hint >>> (30 * address p x)) % 2^30
def price (p : Plane) (x : Powers) := trace p x % 32
def hit (p : Plane) (x : Powers) (v : Nat) :=
  (price p x > v) || ((trace p x / 32) == serial x)

structure Atlas where
  a : Plane
  b : Plane
  c : Plane

def rank (h : Atlas) (x : Powers) :=
  min (price h.a x) (min (price h.b x) (price h.c x))
def clear (h : Atlas) (x : Powers) :=
  hit h.a x (rank h x) && hit h.b x (rank h x) && hit h.c x (rank h x)

def up (n : Nat) (P : Nat → Bool) := (List.range (n+1)).all P
theorem up_ok {n : Nat} {P : Nat → Bool} (h : up n P = true)
    {a : Nat} (ha : a ≤ n) : P a = true :=
  List.all_eq_true.mp h a (List.mem_range.mpr (Nat.lt_add_one_of_le ha))

def avenue (h : Atlas) (d e f : Nat) :=
  up (16-f-e-d) fun c =>
  up (16-f-e-d-c) fun b =>
  up (16-f-e-d-c-b) fun a => clear h (a,b,c,d,e,f)
def district (h : Atlas) (e f : Nat) :=
  up (16-f-e) fun d => avenue h d e f
def districtGroup (h : Atlas) (f : Nat) :=
  up (16-f) fun e => district h e f
def approved (h : Atlas) := up 16 (districtGroup h)

theorem exhaustive {h : Atlas} (hs : approved h = true)
    {x : Powers} (hx : deg x ≤ 16) : clear h x = true := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  change a+b+c+d+e+f ≤ 16 at hx
  have h1 := up_ok hs (a:=f) (by omega)
  have h2 := up_ok h1 (a:=e) (by omega)
  have h3 := up_ok h2 (a:=d) (by omega)
  have h4 := up_ok h3 (a:=c) (by omega)
  have h5 := up_ok h4 (a:=b) (by omega)
  exact up_ok h5 (a:=a) (by omega)

theorem serial_step (u v a b : Nat) (hu : u ≤ 16) (hv : v ≤ 16)
    (he : u+17*a=v+17*b) : u=v ∧ a=b := by omega

theorem serial_inj {x y : Powers} (hx : deg x ≤ 16) (hy : deg y ≤ 16)
    (he : serial x = serial y) : x=y := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  obtain ⟨i,j,k,l,s,t⟩ := y
  change a+b+c+d+e+f ≤ 16 at hx
  change i+j+k+l+s+t ≤ 16 at hy
  simp only [serial] at he
  have h1 := serial_step a i _ _ (by omega) (by omega) he
  have h2 := serial_step b j _ _ (by omega) (by omega) h1.2
  have h3 := serial_step c k _ _ (by omega) (by omega) h2.2
  have h4 := serial_step d l _ _ (by omega) (by omega) h3.2
  have h5 := serial_step e s _ _ (by omega) (by omega) h4.2
  simp only [h1.1,h2.1,h3.1,h4.1,h5.1,h5.2]

def Member (h : Atlas) (p : Plane) := p=h.a ∨ p=h.b ∨ p=h.c
theorem minimum (h : Atlas) (x : Powers) :
    ∃ p, Member h p ∧ price p x = rank h x := by
  unfold rank
  rcases Nat.le_total (price h.a x) (min (price h.b x) (price h.c x)) with ha|ha
  · exact ⟨h.a,.inl rfl,(Nat.min_eq_left ha).symm⟩
  rw [Nat.min_eq_right ha]
  rcases Nat.le_total (price h.b x) (price h.c x) with hb|hb
  · exact ⟨h.b,.inr (.inl rfl),(Nat.min_eq_left hb).symm⟩
  · exact ⟨h.c,.inr (.inr rfl),(Nat.min_eq_right hb).symm⟩

theorem selected {h : Atlas} (hs : approved h = true)
    {x : Powers} (hx : deg x ≤ 16) {p : Plane} (hp : Member h p)
    (hc : price p x ≤ rank h x) : trace p x / 32 = serial x := by
  have hh := exhaustive hs hx
  simp only [clear,Bool.and_eq_true] at hh
  have hm : hit p x (rank h x) = true := by
    rcases hp with rfl|rfl|rfl
    · exact hh.1.1
    · exact hh.1.2
    · exact hh.2
  simpa [hit,Nat.not_lt.mpr hc] using hm

theorem strictly_lower {h : Atlas} (hs : approved h = true)
    {x : Powers} (hx : deg x ≤ 16) {p : Plane} (hp : Member h p)
    (hc : price p x = rank h x) {y : Powers} (hy : deg y ≤ 16)
    (hsame : address p y = address p x) (hne : y ≠ x) : rank h y < rank h x := by
  have he : trace p y = trace p x := by simp only [trace,hsame]
  by_cases hl : rank h y < rank h x
  · exact hl
  exfalso
  have hq : price p y ≤ rank h y := by
    rw [show price p y = price p x from congrArg (·%32) he,hc]
    exact Nat.le_of_not_lt hl
  exact hne (serial_inj hy hx ((selected hs hy hp hq).symm.trans
    ((congrArg (·/32) he).trans (selected hs hx hp (Nat.le_of_eq hc)))))

end Thomson.Radix.Sieve
#print axioms Thomson.Radix.Sieve.strictly_lower
