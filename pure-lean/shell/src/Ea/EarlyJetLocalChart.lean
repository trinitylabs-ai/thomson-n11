import EarlyJetLocalSigned
import EarlyJetKroChart
import EarlyJetCollarBand

namespace Thomson.EarlyJet.Kro
open Finset Four Packet Packed
noncomputable section
set_option maxHeartbeats 880000
set_option maxRecDepth 10000

def localFee (get : S → S → Hints) (u : Dir) (e : PairRow) :=
  charge (channels4 u e.i e.j) (get e.i e.j)

theorem localPrices (get : S → S → Hints)
    (ok : ∀ e ∈ data, e.i < e.j ∧ Good width (source e.i e.j) (get e.i e.j)) :
    Collar.LocalPrices (localFee get) := by
  intro u hu r hr hh e he
  obtain ⟨ht,hg⟩ := ok e he
  obtain ⟨h,g⟩ := literal u ht
  have ha := add_nonneg (hess_nonneg u e.i) (hess_nonneg u e.j)
  have hb : hess u e.i + hess u e.j ≤ 1+74/10^15 := by
    have hl := sum_le_sum_of_subset_of_nonneg (f := hess u)
      (subset_univ ({e.i,e.j} : Finset S)) (fun _ _ _ => hess_nonneg _ _)
    rw [sum_pair (ne_of_lt ht)] at hl
    exact hl.trans (hess_sum hu)
  have ha₂ := Real.sq_sqrt ha
  rw [Collar.higher,jet,flow_eq]
  exact hg.signed (f:=cost e.i e.j) h g (zz_pos ht) (dd_pos _ _)
    (Real.sqrt_nonneg _) ha₂ (ha₂.le.trans hb) hr hh

end
end Thomson.EarlyJet.Kro
