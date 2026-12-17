import SideModel48
import SideCover48
import PrismSeal

namespace Thomson.Prism.Route.Cash48
open Finset Thomson.EarlyJet.Price74
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 11000

def spin (i : I) (s : Fin 4) (w : List Poly) :=
  evl (alt s (stamp i)) (sqsum w)
def tested (b : Bars) (w : List Poly) (i : I) : Prop :=
  ∃ t, evl (stamp i) (diff48 b w) ≡ t [ZMOD Fold.modulus] ∧
    Cycle.checked 384 285 23557 t = true

theorem fourfold {b : Bars} (hb : Stable b) (i : I) (w : List Poly) :
    4*evl (stamp i) (diff48 b w) = 441*sun i +
     4*charge48 (evl (stamp i) radial) (evl (stamp i) (sqsum b.cubic))
      (evl (stamp i) (sqsum b.quadratic)) +
      (-copyScale)*share48 i (spin i 0 w) (spin i 1 w) (spin i 2 w) (spin i 3 w) := by
  rw [diff48,observe]
  have one (s : Fin 4) : evl (alt s (stamp i)) (offer48 b w) =
      441 * evl (alt s (stamp i)) (totalP all) +
      charge48 (evl (stamp i) radial) (evl (stamp i) (sqsum b.cubic))
        (evl (stamp i) (sqsum b.quadratic)) +
      (-copyScale) * (planeNum i s * spin i s w) := by
    simp only [offer48,plus,scalar_ev,times_ev,radial_fixed,planeEvalZ,Int.cast_id,
      group.sign hb.1 s (stamp i),group.sign hb.2.1 s (stamp i),spin,charge48,add_assoc]
  simp_rw [one]
  simp only [sun,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  rw [Fin.sum_univ_four (f:=fun s => planeNum i s * spin i s w)]
  rfl

theorem pass {i : I} {p : ℕ} {l r w : List Poly} {x y a b c d : ℤ}
    (hp : Fold.U.Same (Fold.U.cost all i (List.finRange 55)) (p:ℤ))
    (hl : Share i false l x) (hr : Share i true r y)
    (ha : spin i 0 w ≡ a [ZMOD Fold.modulus])
    (hb : spin i 1 w ≡ b [ZMOD Fold.modulus])
    (hc : spin i 2 w ≡ c [ZMOD Fold.modulus])
    (hd : spin i 3 w ≡ d [ZMOD Fold.modulus])
    (hs : Stable ⟨l,r⟩)
    (ht : check48 i p x y a b c d = true) : tested ⟨l,r⟩ w i := by
  rw [check48,receipt48,Bool.and_eq_true,beq_iff_eq] at ht
  refine ⟨_,reduce_four ?_,ht.2⟩
  rw [fourfold hs]
  have hn := normPaid i
  have hh := paidSun (l:=List.finRange 55) rfl hp
  refine Int.ModEq.trans ?_ (show total48 i p x y a b c d ≡
    4*quotient48 (total48 i p x y a b c d) [ZMOD Fold.modulus] from ht.1)
  have hz := ((hn.mul_left (-linearFee)).add ((hn.mul hn).mul_left quartic)).add
    (((hl.pay.add hr.pay).mul_left (-mainScale)).add ((hn.mul hr.pay).mul_left innerScale))
  have hg := (((ha.mul_left (planeNum i 0)).add (hb.mul_left (planeNum i 1))).add
    (hc.mul_left (planeNum i 2))).add (hd.mul_left (planeNum i 3))
  exact ((hh.mul_left 441).add (hz.mul_left 4)).add (hg.mul_left (-copyScale))

def toll48 : ℕ := 12 * (3 * (23557 * (2^285 * (2^8-1))))
theorem covered48 {b : Bars} {w : List Poly} (hg : Good b w)
    (ht : ∀ i, tested b w i) (x : Letter → ℝ) (hx : x 0 = 1)
    (hm : ∀ j, |x j| ≤ 3/2) : |evl x (diff48 b w)| ≤ (toll48:ℝ) := by
  have hn : 0 < frozen.q := by decide +kernel
  have hz : ∀ i, frozen.w i 0 = 0 := by decide +kernel
  have he (i : I) : ∀ j, |counts (addr frozen hn i) (diff48 b w) j| ≤ (2:ℤ)^285 := by
    obtain ⟨t,hs,hc⟩ := ht i
    exact slot_bound hn (by decide : 285+1 < 384) _ (small48 hg) i hc hs
  have h := bandCover48 complete hn hz _ (shape hg) he x hx hm
  have eq : (toll48:ℝ) = 12*(3*((frozen.q:ℝ)*(2^285*(2^frozen.rounds-1)))) := by
    change ((12*(3 * (23557 * (2 ^ 285 * (2 ^ 8 - 1)))):ℕ):ℝ) =
      12*(3*((23557:ℝ)*(2^285*(2^8-1))))
    norm_num
  rw [eq]
  exact h
end
end Thomson.Prism.Route.Cash48
#print axioms Thomson.Prism.Route.Cash48.pass
#print axioms Thomson.Prism.Route.Cash48.covered48
