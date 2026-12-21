import GraphStarPhysical
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex
open Finset Thomson.Solid Thomson.Solid.Jet
open Thomson.Solid.Filter (point coeff moments)
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option Elab.async false

/-- Dual formulation of a polynomial with prescribed leading term.
    No coefficient array of the lower degree terms is needed. -/
def van (n : ℕ) (w : ℕ → ℝ) := ∀ i < n, mass w (fun x => x^i) = 0
def top (n : ℕ) (f : ℝ → ℝ) (a : ℝ) := ∀ w, van n w →
  mass w f = a * mass w (fun x => x^n)
variable {m n : ℕ} {f g : ℝ → ℝ} {a b : ℝ} {w : ℕ → ℝ}

theorem shifted (h : top n f a) (j : ℕ) (hw : van (n+j) w) :
    mass (fun i => w i * f (point i)) (fun x => x^j) = a * mass w (fun x => x^(n+j)) := by
  have hw' : van n (fun i => w i * point i ^ j) := by
    intro k hk
    rw [show mass (fun i => w i * point i ^ j) (fun x => x^k) =
      mass w (fun x => x^(k+j)) by
        simp only [mass,pow_add]; exact sum_congr rfl fun i _ => by ring]
    exact hw _ (by omega)
  rw [show mass (fun i => w i * f (point i)) (fun x => x^j) =
       mass (fun i => w i * point i ^ j) f by
       exact sum_congr rfl fun i _ => by ring, h _ hw']
  simp only [mass,pow_add]
  exact congrArg (a * ·) (sum_congr rfl fun i _ => by ring)

theorem top.mul (hf : top n f a) (hg : top m g b) :
    top (n+m) (fun x => f x * g x) (a*b) := by
  intro w hw
  have hh : van m (fun i => w i * f (point i)) := by
    intro k hk
    rw [shifted hf k (fun j hj => hw j (by omega)),hw (n+k) (by omega),mul_zero]
  rw [show mass w (fun x => f x * g x) = mass (fun i => w i * f (point i)) g by
    simp only [mass,mul_assoc],hg _ hh,shifted hf m hw]
  ring

theorem top.pow (hf : top n f a) (k : ℕ) : top (n*k) (fun x => f x ^ k) (a^k) := by
  induction k with
  | zero => intro w _;simp
  | succ k ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul hf

theorem applyTop (hn : n ≤ 16) (hf : top n f a) : mass (coeff n) f = a := by
  have hz : van n (coeff n) := by
    intro i hi
    exact (moments hn i (by omega)).trans (if_neg (by omega))
  have ht : mass (coeff n) (fun x => x^n) = 1 := (moments hn n hn).trans (if_pos rfl)
  rw [hf _ hz,ht,mul_one]

theorem headX (z : Six) (y : ℝ) :
    top 1 (fun x => z.cross x y) (y*z.p+z.q) := by
  intro w hw
  have hh := hw 0 (by decide)
  simp only [mass,pow_zero,mul_one] at hh
  simp only [Six.cross,mass,pow_one]
  conv_lhs =>
    arg 2
    ext i
    rw [show w i * (point i*y*z.p + point i*z.q + y*z.r + z.s) =
      (y*z.p+z.q)*(w i*point i) + (y*z.r+z.s)*w i by ring]
  rw [sum_add_distrib,← mul_sum,← mul_sum,hh,mul_zero,add_zero]

theorem headN (t : ℝ) : top 2 (fun x => Jet.length x t) 1 := by
  intro w hw
  have hh := hw 0 (by decide)
  have hh1 := hw 1 (by decide)
  simp only [mass,pow_zero,pow_one,mul_one] at hh hh1
  simp only [mass,Jet.length]
  conv_lhs =>
    arg 2
    ext i
    rw [show w i * (point i^2 + 1 + 2*point i*t) =
      (w i * point i^2 + w i) + (2*t)*(w i * point i) by ring]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,hh1,hh]
  ring

def slice (z : Six) (l : ℕ) (y : ℝ) :=
  ∑ k ∈ range (l/2+1), signK k * coeffMag l k *
    ((y*z.p+z.q)^(l-2*k) * Jet.length y z.v^k)

theorem extract (z : Six) (l : ℕ) (hl : l ≤ 16) (y : ℝ) :
    mass (coeff l) (fun x => z.op false l x y) = slice z l y := by
  simp only [mass,Six.op,Six.part,Bool.false_eq_true,if_false,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have h1 := ((headX z y).pow (l-2*k)).mul ((headN z.u).pow k)
  rw [show 1*(l-2*k)+2*k=l from by have := mem_range.mp hk; omega,one_pow,mul_one] at h1
  have h2 := applyTop hl h1
  rw [← h2]
  simp only [mass,mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => by ring
end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex.extract
