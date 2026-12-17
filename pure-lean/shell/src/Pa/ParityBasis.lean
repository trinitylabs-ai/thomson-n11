import ParityMap
import BatchShellPhysical
namespace Thomson.Frame33.Parity
open Finset Norm Thomson.DelaunayHandoff.ShellPhysical N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7600
abbrev V19 := C → ℝ

def sign (m : Map) (d : D) (x : V19) : V19 :=
  fun j => (delta d (m.parity j):ℝ) * x j

def A (m : Map) (i j : C) := (coefficient m i j : ℝ) / m.den
def rot (o : Move) (i j : K) := (o.b i j : ℝ) / o.z
def T (m : Map) (i : S) (k : K) (j : C) :=
   ∑ l, Link.T (i,k) l * A m l j

theorem normsign (m : Map) (d : D) (x : V19) : lengthSq (sign m d x) = lengthSq x := by
  unfold lengthSq sign
  apply sum_congr rfl
  intro i _
  have h : (delta d (m.parity i):ℝ)^2 = 1 := by exact_mod_cast signs d (m.parity i)
  rw [mul_pow,h,one_mul]

theorem sign_zero (m : Map) (x : V19) : sign m 0 x = x := by
  funext j
  have h : ∀ a, delta 0 a = 1 := by decide +kernel
  rw [sign,h,Int.cast_one,one_mul]

theorem push_pull (B : C → C → ℝ)
    (h : ∀ j k, ∑ i, B i j * B i k = if j=k then (1:ℝ) else 0) (x : V19) :
    Frame.pull B (Frame.push B x) = x := by
  funext j
  simp only [Frame.push,Frame.pull,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,h]
  simp [ite_mul]

theorem normpush (B : C → C → ℝ)
    (h : ∀ j k, ∑ i, B i j * B i k = if j=k then (1:ℝ) else 0) (x : V19) :
    lengthSq (Frame.push B x) = lengthSq x := by
  simp only [lengthSq,pow_two]
  calc
    _ = ∑ j, x j * Frame.pull B (Frame.push B x) j := by
      simp only [Frame.pull,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [show ∑ j, x j * (B i j * Frame.push B x i) =
        (∑ j, B i j * x j) * Frame.push B x i by
          rw [sum_mul]
          exact sum_congr rfl fun j _ => by ring]
      rfl
    _ = _ := by rw [push_pull B h]

theorem orth {m : Map} (h : Normal m) (j k : C) :
    ∑ i, A m i j * A m i k = if j=k then (1:ℝ) else 0 := by
  have hh : 0 < (m.den:ℝ) := by exact_mod_cast h.1
  simp only [A,coefficient,div_mul_div_comm,← sum_div]
  rw [← Link.dot_cast 19 (m.col j) (m.col k) (h.2.1 j) (h.2.1 k),h.2.2.1]
  split <;> simp [pow_two,hh.ne']

theorem roworth {m : Map} (h : Normal m) (i k : C) :
    ∑ j, A m i j * A m k j = if i=k then (1:ℝ) else 0 := by
  have hh : 0 < (m.den:ℝ) := by exact_mod_cast h.1
  simp only [A,div_mul_div_comm,← sum_div,← Int.cast_mul,← Link.sum_cast]
  rw [h.2.2.2]
  split <;> simp [pow_two,hh.ne']

theorem rotations {o : Move} (h : Valid o) : ColumnsOrthonormal (rot o) := by
  have hh : 0 < (o.z:ℝ) := by exact_mod_cast h.1
  intro j k
  simp only [rot,div_mul_div_comm,← sum_div,← Int.cast_mul,← Link.sum_cast]
  rw [h.2.2]
  split <;> simp [pow_two,hh.ne']

theorem push_surj {m : Map} (h : Normal m) {x : V19} (hx : lengthSq x = 1) :
    ∃ y, lengthSq y = 1 ∧ Frame.push (A m) y = x :=
  ⟨Frame.pull (A m) x,(normpush (fun i j => A m j i) (roworth h) x).trans hx,
    push_pull (fun i j => A m j i) (roworth h) x⟩

theorem linear (m : Map) (x : V19) (i : S) (k : K) :
    N11Shell.tang (Frame.push (A m) x) i k = ∑ j, T m i k j * x j := by
  rw [← Link.tang_eq]
  simp only [Frame.push,T,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem c_scaled (i : S) (k : K) :
    (C0 i k:ℝ) = D0 i * Link.C i k := by
  have h := Link.positive' i k
  have hc : (↑(D0 i / (atRow i k).d) : ℝ) * (atRow i k).d = D0 i := by
    exact_mod_cast divisible i k
  rw [C0,Int.cast_mul,Link.C,← hc]
  field_simp
theorem t_scaled {m : Map} (h : Normal m) (i : S) (k : K) (j : C) :
    (T0 m i k j:ℝ) = D0 i * m.den * T m i k j := by
  have hp := Link.positive' i k
  have hq : 0 < (m.den:ℝ) := by exact_mod_cast h.1
  have hc : (↑(D0 i / (atRow i k).d) : ℝ) * (atRow i k).d = D0 i := by
    exact_mod_cast divisible i k
  rw [T0,Int.cast_mul,Link.dot_cast 19 _ _ (atRow_valid i k).2.1 (h.2.1 j)]
  simp only [T,A,coefficient,Link.T,Link.row,div_mul_div_comm,← sum_div]
  rw [← hc]
  field_simp
end
end Thomson.Frame33.Parity
#print axioms Thomson.Frame33.Parity.t_scaled
