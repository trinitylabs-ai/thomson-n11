import GraphStarTie
import GraphStarRotate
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

def pulled (v : Vec) : List Arm := v.map (fun z => (V.toNat^z.1,scaleVec z.2 (stream z.1).1))

theorem pull_eval {p : Config} (hp : physical p Face725) (v : Vec) :
    Collection.total (μ p) (pulled v) = Thomson.Radix.value (Thomson.PairModel.nu p) v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨i,c⟩ := a
    change Collection.total (μ p) ((V.toNat^i,scaleVec c (stream i).1)::pulled v) = _
    rw [Collection.total,ih,Thomson.Radix.value,Thomson.Radix.Collection.price]
    congr 1
    have ep : (V.toNat:ℝ) = (V:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by decide : 0 ≤ V)
    have hn : (V:ℝ) ≠ 0 := by norm_num [V]
    change Thomson.Radix.value _ (scaleVec c (stream i).1) / (↑(V.toNat^i : ℕ):ℝ) = _
    rw [Nat.cast_pow,ep,scaleRead,old_mu hp]
    field_simp

theorem pivot {p : Config} (hp : physical p Face725) :
    (C:ℝ)*μ p 0 + (B:ℝ)*μ p 1 = (A:ℝ) := by
  have q (a b : Vertex) (h : a < b) :
      (C:ℝ)*(T (Z p a b) 0 / W p a b) + (B:ℝ)*(T (Z p a b) 1 / W p a b) = (A:ℝ) := by
    change (C:ℝ)*(1 / W p a b) + (B:ℝ)*(Z p a b / W p a b) = _
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,← zRead]
    have e := (normalized hp h.ne).1
    field_simp
    ring
  have c : (∑ a : Vertex, ∑ b : Vertex, if a < b then (1:ℕ) else 0) = 55 := by decide +kernel
  have e : (∑ a : Vertex, ∑ b : Vertex, if a < b then (1:ℝ) else 0) = 55 := by
    exact_mod_cast c
  simp only [μ,mean,← mul_div_assoc,← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
  refine (div_eq_iff (by norm_num : (55:ℝ) ≠ 0)).mpr ?_
  rw [← e]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  by_cases h : a < b
  · simpa only [if_pos h,mul_one] using q a b h
  · simp [h]

def mass : Vec → ℕ
 | [] => 0
 | (_,w)::v => w.natAbs + mass v

theorem control {p : Config} (hp : physical p Face725) (he : energy p ≤ comparisonU) (v : Vec) :
    Thomson.Radix.value (μ p) v * 55 ≤ (mass v:ℝ)*comparisonU := by
  induction v with
  | nil => simp [mass,Thomson.Radix.value]
  | cons e v ih =>
    obtain ⟨i,a⟩ := e
    rw [Thomson.Radix.value,mass,Nat.cast_add,add_mul,add_mul]
    refine add_le_add ?_ ih
    have h := mul_le_mul_of_nonneg_left (scaledMu hp he i) (abs_nonneg (a:ℝ))
    rw [← mul_assoc,← abs_mul] at h
    rw [Nat.cast_natAbs,Int.cast_abs]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by norm_num : (0:ℝ) ≤ 55)).trans h

def plusArm (b : GlobalGram.Block) (sign : Bool) (num den : ℕ) :=
    contract (readGlobal b) (muCols sign) num (4*den)
theorem pairNonneg {p : Config} (hp : physical p Face725) (b : GlobalGram.Block)
    (h : GlobalGram.check b = true) (s : Bool) (num den : ℕ) :
    0 ≤ Thomson.Radix.Collection.price (μ p) (plusArm b s num den) :=
  contracted _ _ _ _ _ (certGlobal h) (muPositive hp s)
def charge (d : ℕ) (v : List Arm) := (40596450508191 * mass (complete d v) : ℕ)
def clearance (d : ℕ) (v : List Arm) (q : ℕ) (w : ℕ) :=
    decide (0 < d ∧ 0 < w) && v.all (per d) &&
      decide (charge d v * w ≤ d * q * (55 * 1000000000000))

theorem overhead {p : Config} (hp : physical p Face725) (he : energy p ≤ comparisonU)
    {d q w : ℕ} {v : List Arm} (hc : clearance d v q w = true) :
    Collection.total (μ p) v ≤ (q:ℝ)/w := by
  simp only [clearance,Bool.and_eq_true,decide_eq_true_eq,charge] at hc
  obtain ⟨⟨⟨hd,hw⟩,hv⟩,hk⟩ := hc
  have hm := control hp he (complete d v)
  rw [complete_val _ d v hv] at hm
  have up : comparisonU ≤ (40596450508191:ℝ)/1000000000000 := by norm_num [comparisonU]
  have hs := hm.trans (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _))
  have limit : 40596450508191 * (mass (complete d v):ℝ) * w ≤
      (d:ℝ) * q * (55 * 1000000000000) := by exact_mod_cast hk
  refine (le_div_iff₀ (by exact_mod_cast hw : (0:ℝ)<w)).mpr ?_
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hd : (0:ℝ)<d)
  linarith only [limit,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) w)]

end Average
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Average.pivot
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Average.pairNonneg
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Average.pull_eval
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Average.control
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Average.overhead
