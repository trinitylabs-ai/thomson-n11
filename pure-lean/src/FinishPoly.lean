import ScalarProof
import Routes
namespace Thomson.Price13
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Mid Real
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000

theorem codeBound (g : ℕ) (hg : g ∈ chosen) :
    ∀ e ∈ (chart g).others, e.kind < 97 := by
  simp only [chosen,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem nonedge_wide {g : ℕ} (hg : g ∈ chosen) {x : Configuration 11}
    (hp : physical x ((chart g).faces.map asFace))
    {e : Side} (he : e ∈ (chart g).others) {w : Poly.Tree} (cert : Poly.valid e.kind w = true) :
    (nonCredit rates e:ℝ) ≤ residual (otherValue rates x e) := by
  let r := rates.others.getD e.kind default
  let y := xy x e.u e.v
  let z := (Poly.den:ℝ)*y
  obtain ⟨hl,hu⟩ := standard_other g hg x hp he
  have hv := cert
  simp only [Poly.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨left,right⟩ := Poly.wider e.kind (codeBound g hg e he)
  have hc : 0 ≤ Poly.val z (Poly.clear (Poly.surplus r)) := by
    rcases lt_or_ge z (r.low:ℝ) with hlt|hge
    · rcases left with h0|hex
      · have eq : (r.low:ℝ) = -(Poly.den:ℝ) := by exact_mod_cast h0
        exact (not_lt_of_ge hl (hlt.trans_eq eq)).elim
      · exact Poly.checkVal z _ _ hex.2 (by simpa only [Int.cast_neg] using hl) hlt.le
    rcases le_or_gt z (r.high:ℝ) with hle|hgt
    · exact Poly.checkVal z _ _ hv.2 hge hle
    rcases right with h0|h0|hex
    · have hh := (routes g hg).2 e (List.mem_filter.mpr ⟨he,decide_eq_true h0⟩)
      obtain ⟨hne,hnb⟩ := outside_all g hg e he
      unfold pathOK at hh
      by_cases hw : byWheel e.kind
      · rw [if_pos hw] at hh
        have hb := via_rims hp (routes g hg).1 _ _ hne hnb hh
        have hb' : z ≤ ((-2132737:ℤ):ℝ) := by
          change xy x e.u e.v ≤ _ at hb
          dsimp only [z,y,Poly.den]
          push_cast
          linarith only [hb]
        exact Poly.checkVal z _ _ (extensions _ hw) hgt.le hb'
      · rw [if_neg hw] at hh
        have hb := apart hp _ _ hne hnb hh.2
        have hz' : z ≤ (r.high:ℝ) := by
          change xy x e.u e.v ≤ _ at hb
          dsimp only [z,y,r,Poly.den]
          rw [hh.1]
          push_cast
          linarith only [hb]
        exact (not_lt_of_ge hz' hgt).elim
    · have eq : (r.high:ℝ) = 1334526 := by exact_mod_cast h0
      exact (not_lt_of_ge hu (eq.symm.trans_lt hgt)).elim
    · exact Poly.checkVal z _ _ hex hgt.le (by simpa only [Int.cast_ofNat] using hu)
  have hz : z < Poly.den := lt_of_le_of_lt hu (by norm_num [Poly.den])
  have bound := Poly.flex y (e:=r) hv.1.2 hc hz
  have eq : sqDistance (x (node e.u)) (x (node e.v)) = 2-2*xy x e.u e.v :=
    sqDistance_eq_two_sub_dot (hp.1 _) (hp.1 _)
  simp only [otherValue,residual,nonCredit,coulomb,eq,sub_zero]
  exact bound

end Thomson.Price13
#print axioms Thomson.Price13.nonedge_wide
