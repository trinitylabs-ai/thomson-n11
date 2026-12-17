import ShellPhysicalKLBernstein
import ShellPhysicalKLSlab

namespace Thomson.PackedShell
open Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

abbrev weights := ℕ → ℝ
def line (w f : weights) : ℝ := ∑ i ∈ range 21, w i * f i

theorem line_congr (w : weights) {f g : weights} (h : ∀ i < 21, f i = g i) :
    line w f = line w g := sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem line_mul (w : weights) (f : weights) (c : ℝ) :
    line w (fun i => c * f i) = c * line w f := by
  simp only [line,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem line_flip (u v : weights) (f : ℕ → ℕ → ℝ) :
    line u (fun i => line v (f i)) = line v (fun j => line u (fun i => f i j)) := by
  simp only [line,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem line_extend {u v : weights} (t : weights) {f g : ℕ → ℕ → ℝ} {b : ℝ}
    (h : ∀ j < 21, line u (fun i => f i j) = b * line v (fun i => g i j)) :
    line u (fun i => line t (f i)) = b * line v (fun i => line t (g i)) := by
  rw [line_flip,line_flip v,← line_mul]
  exact line_congr t h

theorem line_extend' {u v : weights} (t : weights) {f g : ℕ → ℕ → ℝ} {b : ℝ}
    (h : ∀ j < 21, line u (f j) = b * line v (g j)) :
    line t (fun j => line u (f j)) = b * line t (fun j => line v (g j)) := by
  rw [← line_mul]
  exact line_congr t h

theorem line_cost (a : ℕ → ℝ) {t : ℝ} (h : t ∈ Set.Icc 0 1)
    {b : ℝ} (ha : ∀ i < 21, b ≤ a i) : b ≤ line (basis 20 t) a :=
  basis_lower h ha

theorem slab_slot {m v i l : ℕ} (hl : l < 441) :
    slot m (slab m v i) l = slot m v (441*i+l) := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [slot_bits,slot_bits,slab,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight]
  by_cases hr : r < m
  · have hs := Nat.mul_le_mul_left m (show l+1 ≤ 441 from hl)
    rw [Nat.mul_succ] at hs
    rw [decide_eq_true (show m*l+r < m*441 by omega),
      show m*(441*i+l)+r = m*441*i+(m*l+r) by ring]
    simp
  · simp [hr]

theorem fits_slab {m b i : ℕ} {v : Bank} (hv : Fits m 9261 b v) (hi : i < 21) :
    Fits m 441 b (slab m (v i)) := by
  intro j hj l hl
  rw [slab_slot hl]
  exact hv i hi _ (by omega)

theorem transpose1 {m b : ℕ} (a : Bank) {i j k : ℕ} (hj : j < 21) (hk : k < 21) :
    val m b (transpose m 21 1 21 a) i (21*k+j) = val m b a j (21*k+i) := by
  unfold val
  have h := transpose_slot (m:=m) (s:=1) hj hk (show 0 < 1 by decide) a i
  simpa only [one_mul,add_zero] using congrArg (fun x : ℕ => (x:ℝ)-b) h

theorem transpose2 {m b : ℕ} (a : Bank) {i j k : ℕ} (hj : j < 21) (hk : k < 21) :
    val m b (transpose m 21 21 1 a) i (21*k+j) = val m b a k (21*i+j) := by
  unfold val
  have h := transpose_slot (m:=m) hk (show 0 < 1 by decide) hj a i
  simpa only [mul_zero,zero_add] using congrArg (fun x : ℕ => (x:ℝ)-b) h

def B (x : ℝ) := basis 20 x
def P (x : ℝ) : weights := fun i => x^i

def initial (a : Bank) := power 166 9261 (2^50) U a
def level1 (a : Bank) (i : ℕ) :=
  power 166 441 (2^78) U (slab 166 (initial a i))
def level2 (a : Bank) (i : ℕ) :=
  power 166 441 (2^106) U (transpose 166 21 1 21 (level1 a i))
def level3 (a : Bank) (i : ℕ) :=
  power 166 441 (2^134) U (transpose 166 21 21 1 (level2 a i))

theorem fit0 {a : Bank} (h : Fits 166 9261 (2^50) a) :
    Fits 166 9261 (2^78) (initial a) := by
  exact fits_power (by decide) (by decide) h

theorem fit1 {a : Bank} (h : Fits 166 9261 (2^50) a) {i : ℕ} (hi : i < 21) :
    Fits 166 441 (2^106) (level1 a i) := by
  exact fits_power (by decide) (by decide) (fits_slab (fit0 h) hi)

theorem fit2 {a : Bank} (h : Fits 166 9261 (2^50) a) {i : ℕ} (hi : i < 21) :
    Fits 166 441 (2^134) (level2 a i) := by
  exact fits_power (by decide) (by decide)
    (fits_transpose (s:=1) (t:=21) (fit1 h hi))

theorem fit3 {a : Bank} (h : Fits 166 9261 (2^50) a) {i : ℕ} (hi : i < 21) :
    Fits 166 441 (2^162) (level3 a i) := by
  exact fits_power (by decide) (by decide)
    (fits_transpose (s:=21) (t:=1) (fit2 h hi))

def read0 (a : Bank) (i j k l : ℕ) := val 166 (2^50) a i (441*j+(21*l+k))
def read1 (a : Bank) (i j k l : ℕ) := val 166 (2^78) (initial a) i (441*j+(21*l+k))
def read2 (a : Bank) (i j k l : ℕ) := val 166 (2^106) (level1 a i) j (21*l+k)
def read3 (a : Bank) (i j k l : ℕ) := val 166 (2^134) (level2 a i) k (21*l+j)
def read4 (a : Bank) (i j k l : ℕ) := val 166 (2^162) (level3 a i) l (21*k+j)

theorem step1 {a : Bank} (h : Fits 166 9261 (2^50) a)
    {j k l : ℕ} (hj : j < 21) (hk : k < 21) (hl : l < 21) (t : ℝ) :
    line (B t) (fun i => read1 a i j k l) = scale * line (P t) (fun i => read0 a i j k l) :=
  line_id (by decide) (by decide) h (l:=441*j+(21*l+k)) (by omega) t

theorem step2 {a : Bank} (h : Fits 166 9261 (2^50) a)
    {i k l : ℕ} (hi : i < 21) (hk : k < 21) (hl : l < 21) (t : ℝ) :
    line (B t) (fun j => read2 a i j k l) = scale * line (P t) (fun j => read1 a i j k l) := by
  refine Eq.trans (line_id (by decide) (by decide) (fits_slab (fit0 h) hi)
    (l:=21*l+k) (by omega) t) ?_
  refine congrArg (fun r : ℝ => (scale:ℝ)*r) (line_congr (P t) ?_)
  intro j _
  unfold read1 val
  rw [slab_slot (by omega : 21*l+k < 441)]

theorem step3 {a : Bank} (h : Fits 166 9261 (2^50) a)
    {i j l : ℕ} (hi : i < 21) (hj : j < 21) (hl : l < 21) (t : ℝ) :
    line (B t) (fun k => read3 a i j k l) = scale * line (P t) (fun k => read2 a i j k l) := by
  refine Eq.trans (line_id (by decide) (by decide)
    (fits_transpose (s:=1) (t:=21) (fit1 h hi)) (l:=21*l+j) (by omega) t) ?_
  exact congrArg (fun r : ℝ => (scale:ℝ)*r)
    (line_congr (P t) fun k _ => transpose1 (i:=k) (b:=2^106) (level1 a i) hj hl)

theorem step4 {a : Bank} (h : Fits 166 9261 (2^50) a)
    {i j k : ℕ} (hi : i < 21) (hj : j < 21) (hk : k < 21) (t : ℝ) :
    line (B t) (fun l => read4 a i j k l) = scale * line (P t) (fun l => read3 a i j k l) := by
  refine Eq.trans (line_id (by decide) (by decide)
    (fits_transpose (s:=21) (t:=1) (fit2 h hi)) (l:=21*k+j) (by omega) t) ?_
  exact congrArg (fun r : ℝ => (scale:ℝ)*r)
    (line_congr (P t) fun l _ => transpose2 (i:=l) (b:=2^134) (level2 a i) hj hk)

end
end Thomson.PackedShell
#print axioms Thomson.PackedShell.step1
#print axioms Thomson.PackedShell.step4
