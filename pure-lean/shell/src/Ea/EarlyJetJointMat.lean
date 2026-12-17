import EarlyJetJointBits
import EarlyJetPoly
namespace Thomson.EarlyJet.Kro.Joint
open Finset Packet Packed
set_option maxHeartbeats 1200000
noncomputable section

def Priced (w : ℕ) (u : Dir) (v : Word) (a : ℝ) : Prop :=
  ∃ m : Mat, v.val = enc w m ∧ (∀ i j, |m i j| ≤ v.mass) ∧ flat2 u m = a

variable {w : ℕ} {u : Dir} {v t : Word} {x y : ℝ}

theorem Priced.zero : Priced w u Word.zero 0 := by
  exact ⟨fun _ _ => 0,by simp [Word.zero,enc,code],by simp [Word.zero],by simp [flat2]⟩

theorem Priced.add (hx : Priced w u v x) (hy : Priced w u t y) :
    Priced w u (v.sum t) (x+y) := by
  obtain ⟨a,ha,ca,rfl⟩ := hx
  obtain ⟨b,hb,cb,rfl⟩ := hy
  exact ⟨fun i j => a i j + b i j,
    by simp only [Word.sum,ha,hb,enc,code,add_mul,sum_add_distrib],
    fun i j => (abs_add_le _ _).trans (add_le_add (ca i j) (cb i j)),fl_add _ _ _⟩

theorem Priced.scale (hx : Priced w u v x) (a : ℤ) :
    Priced w u (v.scale a) (a*x) := by
  obtain ⟨b,hb,cb,rfl⟩ := hx
  refine ⟨fun i j => a*b i j,?_,?_,fl_mul _ _ _⟩
  · simp only [Word.scale,hb,enc,code,mul_assoc,←sum_mul,←mul_sum]
  intro i j
  simp only [Word.scale,Int.natCast_natAbs,abs_mul]
  exact mul_le_mul_of_nonneg_left (cb i j) (abs_nonneg _)

theorem Priced.sub (hx : Priced w u v x) (hy : Priced w u t y) :
    Priced w u (v.sub t) (x-y) := by
  simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,←sub_eq_add_neg] using hx.add (hy.scale (-1))

theorem product (w : ℕ) (u : Dir) (f g : Packed.Vec) :
    Priced w u ((line ((base w)^19) f).mul (line (base w) g)) (run u f * run u g) := by
  refine ⟨outer f g,?_,?_,fl_outer _ _ _⟩
  · simp only [Word.mul,line_val,enc,code,outer]
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  intro i j
  rw [outer,abs_mul]
  exact mul_le_mul (line_mass _ _ i) (line_mass _ _ j) (abs_nonneg _)
    ((abs_nonneg _).trans (line_mass _ _ i))

theorem lifted (w : ℕ) (u : Dir) (i j : S) (k l : ℕ) :
    Priced w u (ww2 w i j k l) (2 * (run u (row i j k) * run u (row i j l))) := by
  rw [two_mul, show ∀ a b : ℝ, a*b + a*b = a*b + b*a from by intros;ring]
  exact (product w u (row i j k) (row i j l)).add (product w u _ _)

theorem packed_price {z : ℕ} (hx : Thomson.Radix.Panel.fits lane bits 361 z = true) :
    Priced w u (expand w z) (flat2 u (slot z)) :=
  ⟨_,exp_val w z,exp_mass hx w,rfl⟩
end
end Thomson.EarlyJet.Kro.Joint
