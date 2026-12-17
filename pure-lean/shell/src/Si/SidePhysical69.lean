import SideMidFrame

namespace Thomson.Frame33.Parity
open Finset Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical Thomson.BridgeMove
open Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.PackedShell.Stencil
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

def compulsory (r : ℝ) (x : V19) : Prop :=
  ∀ s : D, 0 ≤ SideMid.quad (fun j => r*(all 37).y (sign change s x) j)

/-- Only the original nearest pose is required to satisfy the copy inequalities.
The other three poses contribute energy and cap bounds via transport. -/
theorem liveBand69 {a b L : ℝ} (ha0 : 1/4 ≤ a) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 69/100)
    (hL : b ≤ L) (cap : CapChain.PhysicalPrices comparisonU)
    (hp : ∀ n, SideOne L n)
    (h : ∀ (r : ℝ) (x : V19), a ≤ r → r ≤ b → lengthSq x = 1 →
      Live r (Frame.push (A change) x) → compulsory r x →
      4*(139/10^6) < r^2*(∑ s, Blossom.normalized (c all (sign change s x)) r)) :
    RootCover.Band a b := by
  intro p hmin hlo hhi
  obtain ⟨r,hr,ht,⟨w⟩⟩ := registration_interval hmin.1 ha (hb.trans (by norm_num)) hlo hhi (ha.le.trans hab)
  obtain ⟨x,hx,hw⟩ := push_surj normal (x:=w.unitDirection) w.unitDirection_unit
  have hc : Live r (Frame.push (A change) x) := by
    rw [hw]
    exact livePhysical w (ha0.trans hr)
  have each (s : D) :
      0 ≤ SideMid.quad (fun j => r*(all 37).y (sign change s x) j) ∧
      r^2 * Blossom.normalized (c all (sign change s x)) r ≤
        (1/1000000:ℝ) + 138/10^6 := by
    obtain ⟨o,ho,hd⟩ := four s
    have nc := nearby normal ho hd hx w.pos.le (ht.trans (hb.trans (by norm_num)))
    rw [hw] at nc
    obtain ⟨hcap,he⟩ := (act ho).transported cap hmin w nc
    have hy := (normsign change s x).trans hx
    have hv := (normpush _ (orth normal) _).trans hy
    have tr := transfer_at hy w.pos.le (ht.trans (hb.trans (by norm_num))) hcap
      (fun n => hp n w.pos.le (ht.trans hL) hv hcap)
    exact ⟨SideMid.usable37 hy w.pos.le (ht.trans hb) hcap,
      tr.trans (add_le_add_left (sub_le_iff_le_add'.mpr he) _)⟩
  have total := sum_le_sum (s:=univ) fun s _ => (each s).2
  rw [← mul_sum] at total
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,D] at total
  exact False.elim ((not_le_of_gt (h r x hr ht hx hc (fun s => (each s).1))) (total.trans (by norm_num)))

end
end Thomson.Frame33.Parity
#print axioms Thomson.Frame33.Parity.liveBand69

namespace Thomson.Prism.Route.Cash69
open Finset Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.EarlyJet.Solo
open Thomson.DelaunayHandoff.ShellPhysical
open Thomson.Frame33
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 11000

theorem realPlane (u : Dir) :
    evl (pluck u) plane = linearDen * Parity.SideHalf.livePlane 69 u := by
  rw [planeEval,Parity.SideHalf.livePlane,Literal.SideCopy.lin,mul_sub,← mul_assoc,mul_sum]
  simp only [pluckS]
  rw [sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · norm_num [intercept,linearDen]
  · apply sum_congr rfl
    intro j _
    simp only [slope,Parity.SideHalf.price,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
    norm_num [linearDen]
    ring

theorem realPlaneB (u : Dir) :
    evl (pluck u) planeB = linearDen * Parity.SideExtra.livePlane 69 u := by
  rw [planeEvalB,Parity.SideExtra.livePlane,Literal.SideCopy.lin,mul_sub,← mul_assoc,mul_sum]
  simp only [pluckS]
  rw [sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · norm_num [interceptB,linearDen]
  · apply sum_congr rfl
    intro j _
    simp only [slopeB,Parity.SideExtra.price,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
    norm_num [linearDen]
    ring

def debit69 (q : ℝ) := (139/10^6:ℝ)*((1/(67/100:ℝ)^2 + 1/(69/100:ℝ)^2)*q -
  (8/25:ℝ)^2/((67/100:ℝ)^2*(69/100:ℝ)^2)*q^2)

theorem dominates {r : ℝ} (hr : 67/100 ≤ r) (ht : r ≤ 69/100) :
    (139/10^6:ℝ) ≤ (8/25:ℝ)^2 * debit69 ((r/(8/25))^2) := by
  have hp := mul_nonneg
    (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 67/100) hr 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 67/100).trans hr) ht 2))
  have hm : (8/25:ℝ)^2 * debit69 ((r/(8/25))^2) - 139/10^6 =
      (139/10^6:ℝ)*((r^2-(67/100)^2)*((69/100)^2-r^2))/((67/100)^2*(69/100)^2) := by
    unfold debit69
    ring
  rw [← sub_nonneg,hm]
  exact div_nonneg (mul_nonneg (by norm_num) hp) (by norm_num)

theorem reserve {q : ℝ} (hq : 1 ≤ q) :
    (toll69:ℝ) < 81*C * (q/2^15) := by
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hq (show (0:ℝ) ≤ 2^15 by norm_num))
    (mul_nonneg (by norm_num) cp.le))
  rw [show toll69 = 1767956524395194138073899513101525959647444560513473692749996465248494743785966949072361226240 by decide +kernel]
  norm_num [C,B]

theorem debitIdentity (q e : ℝ) (hq0 : 0 ≤ q) :
    81*(C*e)+((-linearFee:ℝ)*q+quartic*(q*q)) ≤
      81*C*(e-debit69 q-q/2^15) := by
  have hm : (quartic:ℝ) ≤ 81 * 139 * 1024 * C / 2137212900 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2137212900)).mpr
    exact_mod_cast (show quartic * 2137212900 ≤ 81 * 139 * 1024 * C by decide +kernel)
  have hfee : -(linearFee:ℝ) ≤ -(81 * 139 * C / 448900 + 81 * 139 * C / 476100 + 81 * C / 2^15) := by
    norm_num [linearFee,C,B]
  refine (add_le_add (le_refl _) (add_le_add
    (mul_le_mul_of_nonneg_right hfee hq0)
    (mul_le_mul_of_nonneg_right hm (mul_self_nonneg q)))).trans_eq ?_
  unfold debit69
  ring

theorem prices {x : Letter → ℝ} (b : Bars) (w z : List Poly)
    (hq : evl x radial ≤ 4761/1024) (hl : 0 ≤ evl x plane) (hlB : 0 ≤ evl x planeB)
    (hs : 0 ≤ evl x shot) :
    evl x (offer69 b w z) ≤ 81*evl x (totalP all) +
    ((-linearFee:ℝ)*evl x radial + quartic*(evl x radial * evl x radial)) := by
  have hp : (0:ℝ) ≤ copyScale := by exact_mod_cast positive.1.le
  have hm : (0:ℝ) ≤ mainScale := by exact_mod_cast positive.2.1.le
  have hi : (innerScale:ℝ) * 4761 ≤ 1024 * mainScale := by exact_mod_cast positive.2.2.2
  have hi0 : (0:ℝ) ≤ innerScale := by exact_mod_cast positive.2.2.1
  have hc := mul_nonneg hp (mul_nonneg hl (s_value x w))
  have hcB := mul_nonneg hp (mul_nonneg hlB (s_value x z))
  have hn := mul_nonneg hm (s_value x b.cubic)
  have hh : 0 ≤ (mainScale:ℝ) - innerScale * evl x radial := by
    apply sub_nonneg.mpr
    exact (mul_le_mul_of_nonneg_left hq hi0).trans (by linarith only [hi])
  have hb := mul_nonneg hh (s_value x b.quadratic)
  simp only [offer69,plus,scalar_ev,times_ev,Int.cast_neg,Int.cast_ofNat]
  have hs0 : 0 ≤ (payScale:ℝ) := by exact_mod_cast exactScale.1.le
  linarith only [hn,hb,hc,hcB,mul_nonneg hs0 hs]

theorem taken (b : Bars) (w z : List Poly) (u : Dir)
    (hq0 : 0 ≤ evl (pluck u) radial) (hq : evl (pluck u) radial ≤ 4761/1024) (hl : 0 ≤ Parity.SideHalf.livePlane 69 u)
    (hlB : 0 ≤ Parity.SideExtra.livePlane 69 u)
    (hs : 0 ≤ SideMid.quad (fun j => (8/25:ℝ)*(all 37).y u j)) :
    evl (pluck u) (offer69 b w z) ≤ 81*C*
      (Blossom.normalized (c all u) (8/25) -
       debit69 (evl (pluck u) radial) - (evl (pluck u) radial)/2^15) := by
  have p : 0 ≤ evl (pluck u) plane := by
    rw [realPlane]
    exact mul_nonneg (by norm_num [linearDen]) hl
  have pB : 0 ≤ evl (pluck u) planeB := by
    rw [realPlaneB]
    exact mul_nonneg (by norm_num [linearDen]) hlB
  refine le_trans (prices b w z hq p pB (shotOK u hs)) ?_
  rw [total_real]
  exact debitIdentity _ _ hq0
end
end Thomson.Prism.Route.Cash69
#print axioms Thomson.Prism.Route.Cash69.taken
#print axioms Thomson.Prism.Route.Cash69.reserve
#print axioms Thomson.Prism.Route.Cash69.dominates

namespace Thomson.Prism.Route.Cash69
open Finset Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.EarlyJet.Solo
open Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
open Thomson.Frame33 Thomson.PackedShell.Stencil
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem priceAll {b : Bars} {w z : List Poly}
    {x : Letter → ℝ} {q : ℝ} (hl : 1 ≤ q) (hu : q ≤ 4761/1024)
    (ha : |evl x (diff69 b w z)| ≤ (toll69:ℝ)) (u : Fin 4 → Dir)
    (hv : ∀ s, alt s x = pluck (u s))
    (hq : ∀ s, evl (pluck (u s)) radial = q)
    (hp : ∀ s, 0 ≤ Parity.SideHalf.livePlane 69 (u s))
    (hpB : ∀ s, 0 ≤ Parity.SideExtra.livePlane 69 (u s))
    (hpC : ∀ s, 0 ≤ SideMid.quad (fun j => (8/25:ℝ)*(all 37).y (u s) j)) :
    4 * debit69 q < ∑ s, Blossom.normalized (c all (u s)) (8/25) := by
  have he (s : Fin 4) : evl (alt s x) (offer69 b w z) ≤
      81*C * (Blossom.normalized (c all (u s)) (8/25) - debit69 q - q/2^15) := by
    rw [hv]
    simpa only [hq s] using taken b w z (u s) ((zero_le_one.trans hl).trans_eq (hq s).symm) ((hq s).trans_le hu) (hp s) (hpB s) (hpC s)
  have h₁ := sum_le_sum (s:=univ) (fun s _ => he s)
  rw [← observe] at h₁
  have h₂ := (abs_le.mp ha).1
  unfold diff69 at h₂
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib] at h₁
  norm_num only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h₁
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 81*C from mul_nonneg (by norm_num) cp.le)
  linarith only [h₁,h₂,reserve hl]

def Goal69 : Prop := ∀ (r : ℝ) (x : Dir),
    67/100 ≤ r → r ≤ 69/100 →
    lengthSq x = 1 → Parity.Live r (Frame.push (Parity.A Parity.change) x) →
    Parity.compulsory r x →
    4*(139/10^6) < r^2*(∑ s, Blossom.normalized (c all (Parity.sign Parity.change s x)) r)

theorem harvest69 {b : Bars} {w z : List Poly} (hg : Good b w z)
    (ht : ∀ i, tested b w z i) : Goal69 := by
  intro r x hr hu hx hc hs
  let a := r / (8/25)
  have ha : 1 ≤ a := by dsimp [a]; linarith only [hr]
  have hd : a ≤ 69/32 := by dsimp [a]; linarith only [hu]
  have ha0 := zero_le_one.trans ha
  have h1 : 1 ≤ a^2 := one_le_pow₀ ha
  have h2 : a^2 ≤ 4761/1024 :=
    (pow_le_pow_left₀ ha0 hd 2).trans (by norm_num)
  have hb (j : Letter) : |pluck (dil a x) j| ≤ 69/32 := by
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [pluck0,abs_one]; norm_num
    · rw [pluckS,dil,abs_mul,abs_of_nonneg ha0]
      exact (mul_le_of_le_one_right ha0 (le_of_sq_le_sq
        (by rw [sq_abs,one_pow]; exact (single_le_sum (fun k _ => sq_nonneg (x k))
          (mem_univ i)).trans_eq hx) zero_le_one)).trans (hd.trans (by norm_num))
  have hp (s : Fin 4) : 0 ≤ Parity.SideHalf.livePlane 69 (dil a (Parity.sign Parity.change s x)) := by
    have e : dil a (Parity.sign Parity.change s x) =
        Parity.sign Parity.change s (fun j => r/(8/25)*x j) := by
      funext j
      unfold a dil Parity.sign
      ring
    rw [e]
    exact Parity.SideHalf.liveNonneg (by norm_num : (0:ℝ) < 69) hx hc ((by norm_num : (0:ℝ) ≤ 67/100).trans hr) s
  have hpB (s : Fin 4) : 0 ≤ Parity.SideExtra.livePlane 69 (dil a (Parity.sign Parity.change s x)) := by
    have e : dil a (Parity.sign Parity.change s x) =
        Parity.sign Parity.change s (fun j => r/(8/25)*x j) := by
      funext j
      unfold a dil Parity.sign
      ring
    rw [e]
    exact Parity.SideExtra.liveNonneg (by norm_num : (0:ℝ) < 69) hx hc ((by norm_num : (0:ℝ) ≤ 67/100).trans hr) s
  have hpC (s : Fin 4) :
      0 ≤ SideMid.quad (fun j => (8/25:ℝ)*(all 37).y (dil a (Parity.sign Parity.change s x)) j) := by
    let t := Parity.sign Parity.change s x
    have eq : (fun j => (8/25:ℝ)*(all 37).y (dil a t) j) =
        (fun j => r*(all 37).y t j) := by
      unfold dil
      rw [scale_y]
      funext j
      unfold a
      ring
    rw [eq]
    exact hs s
  have hh := priceAll h1 h2 (covered69 hg ht _ (pluck0 _) hb)
    (fun s => dil a (Parity.sign Parity.change s x)) (select a x)
    (fun s => radial_dil ((Parity.normsign _ s x).trans hx) a) hp hpB hpC
  have he (s : Fin 4) : (8/25:ℝ)^2 *
      Blossom.normalized (c all (dil a (Parity.sign Parity.change s x))) (8/25) =
      r^2 * Blossom.normalized (c all (Parity.sign Parity.change s x)) r := by
    rw [show c all (dil a (Parity.sign Parity.change s x)) =
      amp (c all (Parity.sign Parity.change s x)) a from funext (scale_c all _ a)]
    exact Solo.convert (by norm_num)
  rw [mul_sum]
  simp_rw [← he]
  rw [← mul_sum]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hh (by norm_num))
  unfold a
  linarith only [dominates hr hu]

theorem physical69 {a b L : ℝ} (h : Goal69) (cap : CapChain.PhysicalPrices comparisonU)
    (hp : ∀ n, SideOne L n) (ha : 67/100 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 69/100) (hL : b ≤ L) : RootCover.Band a b := by
  exact Parity.liveBand69 ((by norm_num : (1/4:ℝ) ≤ 67/100).trans ha) ((by norm_num : (0:ℝ) < 67/100).trans_le ha) hab
    hb hL cap hp (fun r x hr hu => h r x (ha.trans hr) (hu.trans hb))
end
end Thomson.Prism.Route.Cash69
#print axioms Thomson.Prism.Route.Cash69.harvest69
#print axioms Thomson.Prism.Route.Cash69.physical69
