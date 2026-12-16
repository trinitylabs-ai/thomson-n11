import PairModelPeel
/-! Compact access to blocks of 256 lookup digits.
No runtime commitment from code generation is trusted. -/
namespace Thomson.Radix.Sieve.Compact
open Ideal
set_option maxHeartbeats 1800000

abbrev Tiles := Nat → Nat
def trim (x i : Nat) := (x >>> (7680*i)) % 2^7680
def read (t : Tiles) (i : Nat) := (t (i/256) >>> (30*(i%256))) % 2^30

theorem extract {z j : Nat} (hj : j+30 ≤ 7680) :
    ((z % (2^7680)) >>> j) % 2^30 = (z >>> j) % 2^30 := by
  have hd : 2^j*2^30 ∣ (2:Nat)^7680 := by
    rw [← Nat.pow_add]
    exact Nat.pow_dvd_pow 2 hj
  simp only [Nat.shiftRight_eq_div_pow,← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd]

theorem recover (x i : Nat) : read (trim x) i = (x >>> (30*i)) % 2^30 := by
  have he : 7680*(i/256)+30*(i%256)=30*i := by omega
  rw [read,trim,extract (by omega)]
  simp only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← Nat.pow_add,he]

def linked (p : Plane) (t : Tiles) :=
  0 < p.q && up (p.q/256) fun i => t i == trim p.hint i

def val (p : Plane) (t : Tiles) (x : Powers) := read t (address p x)
theorem val_eq {p : Plane} {t : Tiles} (h : linked p t = true) (x : Powers) :
    val p t x = trace p x := by
  simp only [linked,Bool.and_eq_true,decide_eq_true_eq] at h
  have hl : address p x ≤ p.q := Nat.le_of_lt (Nat.mod_lt _ h.1)
  have he := beq_iff_eq.mp (up_ok h.2 (Nat.div_le_div_right hl))
  rw [val,trace,← recover,read,read,he]

def alone (k a b : Nat) := k%32 > a || k/32 == b
def localTest (i j k m : Nat) :=
  let v := min (i%32) (min (j%32) (k%32))
  alone i v m && alone j v m && alone k v m

structure Cache where
  a : Tiles
  b : Tiles
  c : Tiles

def good (h : Atlas) (c : Cache) (x : Powers) :=
  localTest (val h.a c.a x) (val h.b c.b x) (val h.c c.c x) (serial x)
theorem good_eq {h : Atlas} {c : Cache} (ha : linked h.a c.a = true)
    (hb : linked h.b c.b = true) (hc : linked h.c c.c = true) :
    good h c = clear h := by
  funext x
  rw [good,val_eq ha,val_eq hb,val_eq hc]
  rfl

def slab (h : Atlas) (c : Cache) (d e f : Nat) :=
  up (16-f-e-d) fun j =>
  up (16-f-e-d-j) fun b =>
  up (16-f-e-d-j-b) fun a => good h c (a,b,j,d,e,f)
theorem full {h : Atlas} {c : Cache} (ha : linked h.a c.a = true)
    (hb : linked h.b c.b = true) (hc : linked h.c c.c = true)
    (d e f : Nat) (hs : slab h c d e f = true) :
    avenue h d e f = true := by
  unfold slab at hs
  rw [good_eq ha hb hc] at hs
  exact hs
end Thomson.Radix.Sieve.Compact
