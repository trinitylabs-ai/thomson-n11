import GraphStarPivot
import GraphStarRates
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

namespace Market
open Thomson.R731.Sq.Cold725
open Thomson.PairModel Thomson.Sem Thomson.FixedRows.B6 Thomson.Radix.Collection.B6

def acceptable (d : ℕ) (v : List Arm) (q : ℕ) (w : ℕ) :=
  decide (0 < d ∧ 0 < w) && v.all (per d) &&
      decide (Average.mass (complete d v) * w ≤ d * q)

theorem cap {x : ℕ → ℝ} (h : ∀ i, |x i| ≤ 1) (v : Vec) :
    Thomson.Radix.value x v ≤ (Average.mass v : ℝ) := by
  induction v with
  | nil => simp [Thomson.Radix.value,Average.mass]
  | cons t v ih =>
    obtain ⟨j,u⟩ := t
    rw [Thomson.Radix.value,Average.mass,Nat.cast_add]
    refine add_le_add ?_ ih
    exact (le_abs_self _).trans (by rw [abs_mul,Nat.cast_natAbs,Int.cast_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (h j))

theorem fee {p : Config} (hp : OnUnitSphere p)
    {d q w : ℕ} {v : List Arm} (hc : acceptable d v q w = true) :
    Collection.total (Four.sample p) v ≤ (q:ℝ)/w := by
  simp only [acceptable,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hd,hw⟩,hv⟩,hk⟩ := hc
  have hval : ∀ i, |Four.sample p i| ≤ 1 := Thomson.R731.Sq.sample_bound hp
  have h := cap hval (complete d v)
  rw [complete_val _ _ _ hv] at h
  have hh : (Average.mass (complete d v) : ℝ) * w ≤ (d:ℝ)*q := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : (0:ℝ)<d)
  rw [← mul_div_assoc]
  exact h.trans ((le_div_iff₀ (Nat.cast_pos.mpr hw : (0:ℝ)<w)).mpr hh)

end Market
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Market.fee
