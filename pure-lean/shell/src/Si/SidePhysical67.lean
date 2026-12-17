import SideCashInt67
import BatchPrismEnd
import BatchPrismTravel
import PrismSeal
import SideWindows67
import SideBridge42

namespace Thomson.Prism.Route.Cash67
open Finset Thomson.EarlyJet.Price74
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

def plane : Poly := [([],intercept)] ++
  sumP (fun j => amplify (slope j) (variableAt j)) (List.finRange 19)
def planeB : Poly := [([],interceptB)] ++
  sumP (fun j => amplify (slopeB j) (variableAt j)) (List.finRange 19)
def offer67 (b : Bars) (w z : List Poly) :=
  amplify 81 (totalP all) ++
  (amplify (-linearFee) radial ++ amplify quartic (mul radial radial)) ++
  (amplify (-mainScale) (sqsum b.cubic ++ sqsum b.quadratic) ++
    amplify innerScale (mul radial (sqsum b.quadratic))) ++
  amplify (-copyScale) (mul plane (sqsum w)) ++
  amplify (-copyScale) (mul planeB (sqsum z))
def diff67 (b : Bars) (w z : List Poly) := part (offer67 b w z)

structure Good (b : Bars) (w z : List Poly) : Prop where
  frames : Stable b
  short : degree (sqsum w) 4
  mass : size (sqsum w) ≤ 209 * 2^134
  shortB : degree (sqsum z) 4
  massB : size (sqsum z) ≤ 209 * 2^134

theorem planeEval {K : Type} [CommRing K] (x : Letter → K) :
    evl x plane = intercept + ∑ j, (slope j:K) * x j.succ := by
  simp only [plane,plus,finP_eval,scalar_ev,variable_eval]
  congr 1
  simp [evl,weigh,atWord]

theorem planeEvalZ (i : I) (s : Fin 4) :
    evl (alt s (stamp i)) plane = planeNum i s := by
  rw [planeEval,planeNum,List.finRange,List.map_ofFn,List.sum_ofFn]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [stamp,Int.shiftLeft_eq,Function.comp_apply,Fin.val_succ,Fold.huge,alt,
    χ,scalar,bits,Fold.signed,Int.cast_id,Nat.cast_pow,Nat.cast_ofNat,pow_mul,mul_assoc]

theorem planeDeg : degree plane 1 := by
  apply deg_plus
  · simp [degree]
  · exact deg_all fun j _ => deg_scale _ (deg_var j)
theorem planeMass : size plane ≤ 2^40 := by
  simp only [plane,size_plus,plus_size,amplify,size_shift,var_size,Nat.mul_one]
  decide +kernel

theorem planeEvalB {K : Type} [CommRing K] (x : Letter → K) :
    evl x planeB = interceptB + ∑ j, (slopeB j:K) * x j.succ := by
  simp only [planeB,plus,finP_eval,scalar_ev,variable_eval]
  congr 1
  simp [evl,weigh,atWord]

theorem planeEvalZB (i : I) (s : Fin 4) :
    evl (alt s (stamp i)) planeB = planeNumB i s := by
  rw [planeEvalB,planeNumB,List.finRange,List.map_ofFn,List.sum_ofFn]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [stamp,Int.shiftLeft_eq,Function.comp_apply,Fin.val_succ,Fold.huge,alt,
    χ,scalar,bits,Fold.signed,Int.cast_id,Nat.cast_pow,Nat.cast_ofNat,pow_mul,mul_assoc]

theorem planeDegB : degree planeB 1 := by
  apply deg_plus
  · simp [degree]
  · exact deg_all fun j _ => deg_scale _ (deg_var j)
theorem planeMassB : size planeB ≤ 2^40 := by
  simp only [planeB,size_plus,plus_size,amplify,size_shift,var_size,Nat.mul_one]
  decide +kernel

theorem shape {b : Bars} {w z : List Poly} (h : Good b w z) : okay (diff67 b w z) := by
  have hc : degree (sqsum b.cubic) 6 := group.bound h.frames.1
  have hq : degree (sqsum b.quadratic) 4 := group.bound h.frames.2.1
  have hd : degree (totalP all) 6 := deg_all fun n _ => deg_all fun t _ => deg_offer (all n) t
  apply good_part
  exact deg_plus (deg_plus (deg_plus (deg_plus (deg_scale _ hd)
    (deg_plus (deg_scale _ (deg_weaken deg_radial (by decide)))
      (deg_scale _ (deg_weaken (deg_mul deg_radial deg_radial) (by decide)))))
    (deg_plus (deg_scale _ (deg_plus hc (deg_weaken hq (by decide))))
      (deg_scale _ (deg_mul deg_radial hq))))
    (deg_scale _ (deg_weaken (deg_mul planeDeg h.short) (by decide))))
    (deg_scale _ (deg_weaken (deg_mul planeDegB h.shortB) (by decide)))

theorem small67 {b : Bars} {w z : List Poly} (h : Good b w z) :
    2*size (diff67 b w z) < 2^384 := by
  have u := (group.mass h.frames.1).trans (Nat.mul_le_mul_right _ h.frames.2.2.1)
  have v := (group.mass h.frames.2.1).trans (Nat.mul_le_mul_right _ h.frames.2.2.2)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (size_part _))
  simp only [offer67,size_plus,amplify,size_shift,size_mul,mass,weight_radial]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ charge_limit) (le_refl _))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add u v))
         (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v))))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul planeMass h.mass)))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul planeMassB h.massB)))) room
end
end Thomson.Prism.Route.Cash67
#print axioms Thomson.Prism.Route.Cash67.shape
#print axioms Thomson.Prism.Route.Cash67.small67
#print axioms Thomson.Prism.Route.Cash67.planeEvalZ

namespace Thomson.Prism.Route
open Finset Thomson.EarlyJet.Packed
noncomputable section
set_option maxHeartbeats 1600000

theorem bandWordTail67 (u : Letter → ℝ) (hu : ∀ j, |u j| ≤ 67/32) (t : Word) :
    |atWord u t| ≤ (67/32:ℝ)^t.length := by
  induction t with
  | nil => simp [atWord]
  | cons j t ih =>
    rw [show atWord u (j::t) = u j * atWord u t by simp [atWord],abs_mul,List.length_cons,pow_succ']
    exact mul_le_mul (hu j) ih (abs_nonneg _) (by norm_num)

theorem bandCoverTail67 {a : Book} (ha : audit a = true) (h : 0 < a.q)
    (hz : ∀ i, a.w i 0 = 0) (l : Poly) (hl : okay l)
    {b : ℕ} (hb : ∀ i j, |counts (addr a h i) l j| ≤ (2:ℤ)^b)
    (u : Letter → ℝ) (hu : u 0=1) (h1 : ∀ i, |u i| ≤ 67/32) :
    |evl u l| ≤ 85*(3*((a.q:ℝ)*(2^b*(2^a.rounds-1)))) := by
  have hot (x : X) : |atWord u x.val / 85| ≤ 1 := by
    have ht := bandWordTail67 u h1 x.val
    rw [x.property.1] at ht
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 85)]
    exact (div_le_one (by norm_num)).mpr (ht.trans (by norm_num))
  obtain ⟨g,hg,hf⟩ := decompose ha (fun x => atWord u x.val / 85) hot
  have hr : evl u l = 85 * ∑ i, weigh (fun t => g i (addr a h i t).val) l := by
    rw [← weigh_sum]
    have mulBy (f : Word → ℝ) (m : Poly) :
        85 * weigh f m = weigh (fun t => 85*f t) m := by
      induction m with
      | nil => simp [weigh]
      | cons t m ih => rw [weigh,weigh,mul_add,ih]; ring
    rw [mulBy]
    apply congr_weigh
    intro t ht
    have hc := hf ⟨canon t.1,canon_valid _ (hl t ht).1 (hl t ht).2⟩
    have hm (i : I) : hash a i (canon t.1) = (addr a h i t.1).val := by
      unfold hash
      rw [ev_canon (hz i)]
      rfl
    change (∑ i, g i (hash a i (canon t.1))) = atWord u (canon t.1)/85 at hc
    simp only [hm,value_canon u hu] at hc
    rw [hc]
    ring
  rw [hr,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 85)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  apply (abs_sum_le_sum_abs _ _).trans
  have hs (i : I) : |weigh (fun t => g i (addr a h i t).val) l| ≤
      (a.q:ℝ)*(2^b*(2^a.rounds-1)) := by
    rw [regroup (addr a h i) l (fun j => g i j.val)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hj (j : Fin a.q) : |(counts (addr a h i) l j : ℝ) * g i j.val| ≤
        (2:ℝ)^b * (2^a.rounds-1) := by
      rw [abs_mul]
      exact mul_le_mul (by exact_mod_cast hb i j) (hg i j.val) (abs_nonneg _) (by positivity)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun j _ => hj j)
  simpa only [I,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
    sum_le_sum (s:=univ) (fun i _ => hs i)
end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.bandCoverTail67

namespace Thomson.Prism.Route.Cash67
open Finset Thomson.EarlyJet.Price74
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 11000

def spin (i : I) (s : Fin 4) (w : List Poly) :=
  evl (alt s (stamp i)) (sqsum w)
def tested (b : Bars) (w z : List Poly) (i : I) : Prop :=
  ∃ t, evl (stamp i) (diff67 b w z) ≡ t [ZMOD Fold.modulus] ∧
    Cycle.checked 384 279 23557 t = true

theorem fourfold {b : Bars} (hb : Stable b) (i : I) (w z : List Poly) :
    4*evl (stamp i) (diff67 b w z) = 81*sun i +
     4*charge67 (evl (stamp i) radial) (evl (stamp i) (sqsum b.cubic))
      (evl (stamp i) (sqsum b.quadratic)) +
      (-copyScale)*share67 i (spin i 0 w) (spin i 1 w) (spin i 2 w) (spin i 3 w) +
      (-copyScale)*shareB67 i (spin i 0 z) (spin i 1 z) (spin i 2 z) (spin i 3 z) := by
  rw [diff67,observe]
  have one (s : Fin 4) : evl (alt s (stamp i)) (offer67 b w z) =
      81 * evl (alt s (stamp i)) (totalP all) +
      charge67 (evl (stamp i) radial) (evl (stamp i) (sqsum b.cubic))
        (evl (stamp i) (sqsum b.quadratic)) +
      (-copyScale) * (planeNum i s * spin i s w) +
      (-copyScale) * (planeNumB i s * spin i s z) := by
    simp only [offer67,plus,scalar_ev,times_ev,radial_fixed,planeEvalZ,planeEvalZB,Int.cast_id,
      group.sign hb.1 s (stamp i),group.sign hb.2.1 s (stamp i),spin,charge67,add_assoc]
  simp_rw [one]
  simp only [sun,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  rw [Fin.sum_univ_four (f:=fun s => planeNum i s * spin i s w),
    Fin.sum_univ_four (f:=fun s => planeNumB i s * spin i s z)]
  rfl

theorem pass {i : I} {p : ℕ} {l r w z : List Poly} {x y a b c d e f g k : ℤ}
    (hp : Fold.U.Same (Fold.U.cost all i (List.finRange 55)) (p:ℤ))
    (hl : Share i false l x) (hr : Share i true r y)
    (ha : spin i 0 w ≡ a [ZMOD Fold.modulus])
    (hb : spin i 1 w ≡ b [ZMOD Fold.modulus])
    (hc : spin i 2 w ≡ c [ZMOD Fold.modulus])
    (hd : spin i 3 w ≡ d [ZMOD Fold.modulus])
    (he : spin i 0 z ≡ e [ZMOD Fold.modulus])
    (hf : spin i 1 z ≡ f [ZMOD Fold.modulus])
    (hg : spin i 2 z ≡ g [ZMOD Fold.modulus])
    (hk : spin i 3 z ≡ k [ZMOD Fold.modulus])
    (hs : Stable ⟨l,r⟩)
    (ht : check67 i p x y a b c d e f g k = true) : tested ⟨l,r⟩ w z i := by
  rw [check67,receipt67,Bool.and_eq_true,beq_iff_eq] at ht
  refine ⟨_,reduce_four ?_,ht.2⟩
  rw [fourfold hs]
  have hn := normPaid i
  have hh := paidSun (l:=List.finRange 55) rfl hp
  refine Int.ModEq.trans ?_ (show total67 i p x y a b c d e f g k ≡
    4*quotient67 (total67 i p x y a b c d e f g k) [ZMOD Fold.modulus] from ht.1)
  have hz := ((hn.mul_left (-linearFee)).add ((hn.mul hn).mul_left quartic)).add
    (((hl.pay.add hr.pay).mul_left (-mainScale)).add ((hn.mul hr.pay).mul_left innerScale))
  have hA := (((ha.mul_left (planeNum i 0)).add (hb.mul_left (planeNum i 1))).add
    (hc.mul_left (planeNum i 2))).add (hd.mul_left (planeNum i 3))
  have hB := (((he.mul_left (planeNumB i 0)).add (hf.mul_left (planeNumB i 1))).add
    (hg.mul_left (planeNumB i 2))).add (hk.mul_left (planeNumB i 3))
  exact (((hh.mul_left 81).add (hz.mul_left 4)).add (hA.mul_left (-copyScale))).add
    (hB.mul_left (-copyScale))

def toll67 : ℕ := 85 * (3 * (23557 * (2^279 * (2^8-1))))
theorem covered67 {b : Bars} {w z : List Poly} (hg : Good b w z)
    (ht : ∀ i, tested b w z i) (x : Letter → ℝ) (hx : x 0 = 1)
    (hm : ∀ j, |x j| ≤ 67/32) : |evl x (diff67 b w z)| ≤ (toll67:ℝ) := by
  have hn : 0 < frozen.q := by decide +kernel
  have hz : ∀ i, frozen.w i 0 = 0 := by decide +kernel
  have he (i : I) : ∀ j, |counts (addr frozen hn i) (diff67 b w z) j| ≤ (2:ℤ)^279 := by
    obtain ⟨t,hs,hc⟩ := ht i
    exact slot_bound hn (by decide : 279+1 < 384) _ (small67 hg) i hc hs
  have h := bandCoverTail67 complete hn hz _ (shape hg) he x hx hm
  have eq : (toll67:ℝ) = 85*(3*((frozen.q:ℝ)*(2^279*(2^frozen.rounds-1)))) := by
    change ((85*(3 * (23557 * (2 ^ 279 * (2 ^ 8 - 1)))):ℕ):ℝ) =
      85*(3*((23557:ℝ)*(2^279*(2^8-1))))
    norm_num
  rw [eq]
  exact h
end
end Thomson.Prism.Route.Cash67
#print axioms Thomson.Prism.Route.Cash67.pass
#print axioms Thomson.Prism.Route.Cash67.covered67

namespace Thomson.Prism.Route.Cash67
open Finset Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.EarlyJet.Solo
open Thomson.DelaunayHandoff.ShellPhysical
open Thomson.Frame33
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 11000

theorem realPlane (u : Dir) :
    evl (pluck u) plane = linearDen * Parity.SideHalf.outerPlane67 67 u := by
  rw [planeEval,Parity.SideHalf.outerPlane67,Literal.SideCopy.lin,mul_sub,← mul_assoc,mul_sum]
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
    evl (pluck u) planeB = linearDen * Parity.SideExtra.outerPlane67 67 u := by
  rw [planeEvalB,Parity.SideExtra.outerPlane67,Literal.SideCopy.lin,mul_sub,← mul_assoc,mul_sum]
  simp only [pluckS]
  rw [sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · norm_num [interceptB,linearDen]
  · apply sum_congr rfl
    intro j _
    simp only [slopeB,Parity.SideExtra.price,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
    norm_num [linearDen]
    ring

def debit67 (q : ℝ) := (139/10^6:ℝ)*((1/(16/25:ℝ)^2 + 1/(67/100:ℝ)^2)*q -
  (8/25:ℝ)^2/((16/25:ℝ)^2*(67/100:ℝ)^2)*q^2)

theorem dominates {r : ℝ} (hr : 16/25 ≤ r) (ht : r ≤ 67/100) :
    (139/10^6:ℝ) ≤ (8/25:ℝ)^2 * debit67 ((r/(8/25))^2) := by
  have hp := mul_nonneg
    (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16/25) hr 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 16/25).trans hr) ht 2))
  have hm : (8/25:ℝ)^2 * debit67 ((r/(8/25))^2) - 139/10^6 =
      (139/10^6:ℝ)*((r^2-(16/25)^2)*((67/100)^2-r^2))/((16/25)^2*(67/100)^2) := by
    unfold debit67
    ring
  rw [← sub_nonneg,hm]
  exact div_nonneg (mul_nonneg (by norm_num) hp) (by norm_num)

theorem reserve {q : ℝ} (hq : 1 ≤ q) :
    (toll67:ℝ) < 81*C * (q/2^15) := by
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hq (show (0:ℝ) ≤ 2^15 by norm_num))
    (mul_nonneg (by norm_num) cp.le))
  rw [show toll67 = 1487884203698925759765162956570591154158740471719260038452967322238832210116902877932185190400 by decide +kernel]
  norm_num [C,B]

theorem debitIdentity (q e : ℝ) (hq0 : 0 ≤ q) :
    81*(C*e)+((-linearFee:ℝ)*q+quartic*(q*q)) ≤
      81*C*(e-debit67 q-q/2^15) := by
  have hm : (quartic:ℝ) ≤ 81 * 139 * 1024 * C / 1838694400 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 1838694400)).mpr
    exact_mod_cast (show quartic * 1838694400 ≤ 81 * 139 * 1024 * C by decide +kernel)
  have hfee : -(linearFee:ℝ) ≤ -(81 * 139 * C / 409600 + 81 * 139 * C / 448900 + 81 * C / 2^15) := by
    norm_num [linearFee,C,B]
  refine (add_le_add (le_refl _) (add_le_add
    (mul_le_mul_of_nonneg_right hfee hq0)
    (mul_le_mul_of_nonneg_right hm (mul_self_nonneg q)))).trans_eq ?_
  unfold debit67
  ring

theorem prices {x : Letter → ℝ} (b : Bars) (w z : List Poly)
    (hq : evl x radial ≤ 4489/1024) (hl : 0 ≤ evl x plane) (hlB : 0 ≤ evl x planeB) :
    evl x (offer67 b w z) ≤ 81*evl x (totalP all) +
    ((-linearFee:ℝ)*evl x radial + quartic*(evl x radial * evl x radial)) := by
  have hp : (0:ℝ) ≤ copyScale := by exact_mod_cast positive.1.le
  have hm : (0:ℝ) ≤ mainScale := by exact_mod_cast positive.2.1.le
  have hi : (innerScale:ℝ) * 4489 ≤ 1024 * mainScale := by exact_mod_cast positive.2.2.2
  have hi0 : (0:ℝ) ≤ innerScale := by exact_mod_cast positive.2.2.1
  have hc := mul_nonneg hp (mul_nonneg hl (s_value x w))
  have hcB := mul_nonneg hp (mul_nonneg hlB (s_value x z))
  have hn := mul_nonneg hm (s_value x b.cubic)
  have hh : 0 ≤ (mainScale:ℝ) - innerScale * evl x radial := by
    apply sub_nonneg.mpr
    exact (mul_le_mul_of_nonneg_left hq hi0).trans (by linarith only [hi])
  have hb := mul_nonneg hh (s_value x b.quadratic)
  simp only [offer67,plus,scalar_ev,times_ev,Int.cast_neg,Int.cast_ofNat]
  linarith only [hn,hb,hc,hcB]

theorem taken (b : Bars) (w z : List Poly) (u : Dir)
    (hq0 : 0 ≤ evl (pluck u) radial) (hq : evl (pluck u) radial ≤ 4489/1024) (hl : 0 ≤ Parity.SideHalf.outerPlane67 67 u)
    (hlB : 0 ≤ Parity.SideExtra.outerPlane67 67 u) :
    evl (pluck u) (offer67 b w z) ≤ 81*C*
      (Blossom.normalized (c all u) (8/25) -
       debit67 (evl (pluck u) radial) - (evl (pluck u) radial)/2^15) := by
  have p : 0 ≤ evl (pluck u) plane := by
    rw [realPlane]
    exact mul_nonneg (by norm_num [linearDen]) hl
  have pB : 0 ≤ evl (pluck u) planeB := by
    rw [realPlaneB]
    exact mul_nonneg (by norm_num [linearDen]) hlB
  refine le_trans (prices b w z hq p pB) ?_
  rw [total_real]
  exact debitIdentity _ _ hq0
end
end Thomson.Prism.Route.Cash67
#print axioms Thomson.Prism.Route.Cash67.taken
#print axioms Thomson.Prism.Route.Cash67.reserve
#print axioms Thomson.Prism.Route.Cash67.dominates

namespace Thomson.Prism.Route.Cash67
open Finset Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.EarlyJet.Solo
open Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
open Thomson.Frame33 Thomson.PackedShell.Stencil
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem priceAll {b : Bars} {w z : List Poly}
    {x : Letter → ℝ} {q : ℝ} (hl : 1 ≤ q) (hu : q ≤ 4489/1024)
    (ha : |evl x (diff67 b w z)| ≤ (toll67:ℝ)) (u : Fin 4 → Dir)
    (hv : ∀ s, alt s x = pluck (u s))
    (hq : ∀ s, evl (pluck (u s)) radial = q)
    (hp : ∀ s, 0 ≤ Parity.SideHalf.outerPlane67 67 (u s))
    (hpB : ∀ s, 0 ≤ Parity.SideExtra.outerPlane67 67 (u s)) :
    4 * debit67 q < ∑ s, Blossom.normalized (c all (u s)) (8/25) := by
  have he (s : Fin 4) : evl (alt s x) (offer67 b w z) ≤
      81*C * (Blossom.normalized (c all (u s)) (8/25) - debit67 q - q/2^15) := by
    rw [hv]
    simpa only [hq s] using taken b w z (u s) ((zero_le_one.trans hl).trans_eq (hq s).symm) ((hq s).trans_le hu) (hp s) (hpB s)
  have h₁ := sum_le_sum (s:=univ) (fun s _ => he s)
  rw [← observe] at h₁
  have h₂ := (abs_le.mp ha).1
  unfold diff67 at h₂
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib] at h₁
  norm_num only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h₁
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 81*C from mul_nonneg (by norm_num) cp.le)
  linarith only [h₁,h₂,reserve hl]

def Goal67 : Prop := ∀ (r : ℝ) (x : Dir),
    16/25 ≤ r → r ≤ 67/100 →
    lengthSq x = 1 → Literal.Cone r (Frame.push (Parity.A Parity.change) x) →
    4*(139/10^6) < r^2*(∑ s, Blossom.normalized (c all (Parity.sign Parity.change s x)) r)

theorem harvest67 {b : Bars} {w z : List Poly} (hg : Good b w z)
    (ht : ∀ i, tested b w z i) : Goal67 := by
  intro r x hr hu hx hc
  let a := r / (8/25)
  have ha : 1 ≤ a := by dsimp [a]; linarith only [hr]
  have hd : a ≤ 67/32 := by dsimp [a]; linarith only [hu]
  have ha0 := zero_le_one.trans ha
  have h1 : 1 ≤ a^2 := one_le_pow₀ ha
  have h2 : a^2 ≤ 4489/1024 :=
    (pow_le_pow_left₀ ha0 hd 2).trans (by norm_num)
  have hb (j : Letter) : |pluck (dil a x) j| ≤ 67/32 := by
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [pluck0,abs_one]; norm_num
    · rw [pluckS,dil,abs_mul,abs_of_nonneg ha0]
      exact (mul_le_of_le_one_right ha0 (le_of_sq_le_sq
        (by rw [sq_abs,one_pow]; exact (single_le_sum (fun k _ => sq_nonneg (x k))
          (mem_univ i)).trans_eq hx) zero_le_one)).trans (hd.trans (by norm_num))
  have hp (s : Fin 4) : 0 ≤ Parity.SideHalf.outerPlane67 67 (dil a (Parity.sign Parity.change s x)) := by
    have e : dil a (Parity.sign Parity.change s x) =
        Parity.sign Parity.change s (fun j => r/(8/25)*x j) := by
      funext j
      unfold a dil Parity.sign
      ring
    rw [e]
    exact Parity.SideHalf.lateNonnegative67 (by norm_num : (0:ℝ) < 67) hx hc hr (hu.trans (by norm_num)) s
  have hpB (s : Fin 4) : 0 ≤ Parity.SideExtra.outerPlane67 67 (dil a (Parity.sign Parity.change s x)) := by
    have e : dil a (Parity.sign Parity.change s x) =
        Parity.sign Parity.change s (fun j => r/(8/25)*x j) := by
      funext j
      unfold a dil Parity.sign
      ring
    rw [e]
    exact Parity.SideExtra.lateNonnegative67 (by norm_num : (0:ℝ) < 67) hx hc hr (hu.trans (by norm_num)) s
  have hh := priceAll h1 h2 (covered67 hg ht _ (pluck0 _) hb)
    (fun s => dil a (Parity.sign Parity.change s x)) (select a x)
    (fun s => radial_dil ((Parity.normsign _ s x).trans hx) a) hp hpB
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

theorem physical67 {a b L : ℝ} (h : Goal67) (cap : CapChain.PhysicalPrices comparisonU)
    (hp : ∀ n, SideOne L n) (ha : 16/25 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 67/100) (hL : b ≤ L) : RootCover.Band a b := by
  exact Parity.coneBand ((by norm_num : (0:ℝ) < 16/25).trans_le ha) hab
    (hb.trans (by norm_num)) hL cap hp (fun r x hr hu => h r x (ha.trans hr) (hu.trans hb))
end
end Thomson.Prism.Route.Cash67
#print axioms Thomson.Prism.Route.Cash67.harvest67
#print axioms Thomson.Prism.Route.Cash67.physical67
