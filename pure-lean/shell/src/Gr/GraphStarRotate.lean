import GraphStarMu
import PairModel
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Graph18 CorridorQ
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
open Thomson.Label725
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false

namespace Average
open Finset
/- Convert the archived unmarked chord basis T_j(w−1) into T_i(Z).
   All arithmetic in the recurrence is integral, normalized by 2^(63*j).
   The reverse change of basis amplifies residuals near the cap. -/
def V : ℤ := 9223372036854775808
def R : ℤ := 4292099918428511643
def J : ℤ := V-R

theorem zz (p : Config) (a b : Vertex) :
    (R:ℝ) + J * Z p a b = V * (W p a b - 1) := by
  norm_num [Z,cMin,J,R,V]
  <;> ring

def nextT (v : Vec) := v.flatMap (fun z =>
    [(z.1, 2*R*z.2), (gap 1 z.1, J*z.2), (1+z.1, J*z.2)])
theorem nextT_val {z : ℝ} (hz : -1 ≤ z ∧ z ≤ 1) (v : Vec) :
    Thomson.Radix.value (T z) (nextT v) = 2*((R:ℝ)+J*z)*Thomson.Radix.value (T z) v := by
  induction v with
  | nil => simp [nextT,Thomson.Radix.value]
  | cons a v ih =>
    obtain ⟨i,c⟩ := a
    have h := mulT hz 1 i
    rw [show T z 1 = z by rfl] at h
    unfold nextT at ih ⊢
    rw [List.flatMap_cons,eval_app,ih]
    simp only [Thomson.Radix.value,Int.cast_mul,Int.cast_ofNat]
    linear_combination (J:ℝ)*c*h

def roll (a b : Vec) := onePass (nextT b ++ scaleVec (-(V^2)) a)
def frame0 : Vec := [(0,1)]
def frame1 : Vec := [(0,R),(1,J)]
def stream : ℕ → Vec × Vec
  | 0 => (frame0,frame1)
  | n+1 => let r := stream n; (r.2,roll r.1 r.2)

theorem stream_val {p : Config} (hp : physical p Face725)
    {a b : Vertex} (hne : a ≠ b) (n : ℕ) :
    Thomson.Radix.value (T (Z p a b)) (stream n).1 =
      (V:ℝ)^n * Thomson.Sem.cheb n (W p a b-1) := by
  have hz := (normalized hp hne).2
  induction n using Nat.twoStepInduction with
  | zero => simp [stream,frame0,Thomson.Radix.value,T,Global.cheb,Thomson.Sem.cheb]
  | one =>
    simp only [stream,frame1,Thomson.Radix.value,add_zero,T,Global.cheb,pow_one,mul_one]
    exact zz p a b
  | more k f g =>
    change Thomson.Radix.value _ (roll (stream k).1 (stream (k+1)).1) = _
    rw [roll,one_val,eval_app,scaleRead,nextT_val hz,g,f,zz,Thomson.Sem.cheb_succ_succ]
    push_cast
    ring

theorem old_mu {p : Config} (hp : physical p Face725) (n : ℕ) :
    Thomson.Radix.value (μ p) (stream n).1 = (V:ℝ)^n * Thomson.PairModel.nu p n := by
  rw [readMean,mean,Thomson.PairModel.nu,Thomson.PairModel.edges,
    Finset.sum_filter, Fintype.sum_prod_type,← mul_div_assoc]
  simp only [Finset.mul_sum]
  refine congrArg (fun x : ℝ => x / 55)
    (Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_)))
  by_cases h : a < b
  · simp only [if_pos h]
    have divValue (v : Vec) : Thomson.Radix.value (fun m => T (Z p a b) m / W p a b) v =
        Thomson.Radix.value (T (Z p a b)) v / W p a b := by
      induction v with
      | nil => simp [Thomson.Radix.value]
      | cons y v ih =>
        obtain ⟨i,c⟩ := y
        rw [Thomson.Radix.value,Thomson.Radix.value,ih,add_div,mul_div_assoc]
    rw [divValue,stream_val hp h.ne,mul_div_assoc]
    rfl
  · simp [h]
end Average
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Average.old_mu
