import SideSharpStamp
import SideSharpBill
import BatchPrismEnd
import BatchPrismTravel
import PrismSeal
import SideLive
import SideBridge42

namespace Thomson.Prism.Route.Cash73
open Finset Thomson.EarlyJet.Price74
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

def plane : Poly := [([],intercept)] ++
  sumP (fun j => amplify (slope j) (variableAt j)) (List.finRange 19)
def planeB : Poly := [([],interceptB)] ++
  sumP (fun j => amplify (slopeB j) (variableAt j)) (List.finRange 19)
def offer73 (b : Bars) (w z : List Poly) :=
  amplify 81 (totalP all) ++
  (amplify (-linearFee) radial ++ amplify quartic (mul radial radial)) ++
  (amplify (-mainScale) (sqsum b.cubic ++ sqsum b.quadratic) ++
    amplify innerScale (mul radial (sqsum b.quadratic))) ++
  amplify (-copyScale) (mul plane (sqsum w)) ++
  amplify (-copyScale) (mul planeB (sqsum z)) ++
  amplify (-payScale) shot
def diff73 (b : Bars) (w z : List Poly) := part (offer73 b w z)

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

theorem shape {b : Bars} {w z : List Poly} (h : Good b w z) : okay (diff73 b w z) := by
  have hc : degree (sqsum b.cubic) 6 := group.bound h.frames.1
  have hq : degree (sqsum b.quadratic) 4 := group.bound h.frames.2.1
  have hd : degree (totalP all) 6 := deg_all fun n _ => deg_all fun t _ => deg_offer (all n) t
  apply good_part
  refine deg_plus ?_ (deg_scale _ shotDeg)
  exact deg_plus (deg_plus (deg_plus (deg_plus (deg_scale _ hd)
    (deg_plus (deg_scale _ (deg_weaken deg_radial (by decide)))
      (deg_scale _ (deg_weaken (deg_mul deg_radial deg_radial) (by decide)))))
    (deg_plus (deg_scale _ (deg_plus hc (deg_weaken hq (by decide))))
      (deg_scale _ (deg_mul deg_radial hq))))
    (deg_scale _ (deg_weaken (deg_mul planeDeg h.short) (by decide))))
    (deg_scale _ (deg_weaken (deg_mul planeDegB h.shortB) (by decide)))

theorem small73 {b : Bars} {w z : List Poly} (h : Good b w z) :
    2*size (diff73 b w z) < 2^384 := by
  have u := (group.mass h.frames.1).trans (Nat.mul_le_mul_right _ h.frames.2.2.1)
  have v := (group.mass h.frames.2.1).trans (Nat.mul_le_mul_right _ h.frames.2.2.2)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (size_part _))
  simp only [offer73,size_plus,amplify,size_shift,size_mul,mass,weight_radial]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ shotSize))) room
  exact (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ charge_limit) (le_refl _))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add u v))
         (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v))))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul planeMass h.mass)))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul planeMassB h.massB)))
end
end Thomson.Prism.Route.Cash73
#print axioms Thomson.Prism.Route.Cash73.shape
#print axioms Thomson.Prism.Route.Cash73.small73
#print axioms Thomson.Prism.Route.Cash73.planeEvalZ

namespace Thomson.Prism.Route
open Finset Thomson.EarlyJet.Packed
noncomputable section
set_option maxHeartbeats 1600000

theorem bandWordTail73 (u : Letter → ℝ) (hu : ∀ j, |u j| ≤ 14631/6400) (t : Word) :
    |atWord u t| ≤ (14631/6400:ℝ)^t.length := by
  induction t with
  | nil => simp [atWord]
  | cons j t ih =>
    rw [show atWord u (j::t) = u j * atWord u t by simp [atWord],abs_mul,List.length_cons,pow_succ']
    exact mul_le_mul (hu j) ih (abs_nonneg _) (by norm_num)

theorem bandCoverTail73 {a : Book} (ha : audit a = true) (h : 0 < a.q)
    (hz : ∀ i, a.w i 0 = 0) (l : Poly) (hl : okay l)
    {b : ℕ} (hb : ∀ i j, |counts (addr a h i) l j| ≤ (2:ℤ)^b)
    (u : Letter → ℝ) (hu : u 0=1) (h1 : ∀ i, |u i| ≤ 14631/6400) :
    |evl u l| ≤ 143*(3*((a.q:ℝ)*(2^b*(2^a.rounds-1)))) := by
  have hot (x : X) : |atWord u x.val / 143| ≤ 1 := by
    have ht := bandWordTail73 u h1 x.val
    rw [x.property.1] at ht
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 143)]
    exact (div_le_one (by norm_num)).mpr (ht.trans (by norm_num))
  obtain ⟨g,hg,hf⟩ := decompose ha (fun x => atWord u x.val / 143) hot
  have hr : evl u l = 143 * ∑ i, weigh (fun t => g i (addr a h i t).val) l := by
    rw [← weigh_sum]
    have mulBy (f : Word → ℝ) (m : Poly) :
        143 * weigh f m = weigh (fun t => 143*f t) m := by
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
    change (∑ i, g i (hash a i (canon t.1))) = atWord u (canon t.1)/143 at hc
    simp only [hm,value_canon u hu] at hc
    rw [hc]
    ring
  rw [hr,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 143)]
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
#print axioms Thomson.Prism.Route.bandCoverTail73

namespace Thomson.Prism.Route.Cash73
open Finset Thomson.EarlyJet.Price74
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 11000

def spin (i : I) (s : Fin 4) (w : List Poly) :=
  evl (alt s (stamp i)) (sqsum w)
def tested (b : Bars) (w z : List Poly) (i : I) : Prop :=
  ∃ t, evl (stamp i) (diff73 b w z) ≡ t [ZMOD Fold.modulus] ∧
    Cycle.checked 384 279 23557 t = true

theorem fourfold {b : Bars} (hb : Stable b) (i : I) (w z : List Poly) :
    4*evl (stamp i) (diff73 b w z) = 81*sun i +
     4*charge73 (evl (stamp i) radial) (evl (stamp i) (sqsum b.cubic))
      (evl (stamp i) (sqsum b.quadratic)) +
      (-copyScale)*share73 i (spin i 0 w) (spin i 1 w) (spin i 2 w) (spin i 3 w) +
      (-copyScale)*shareB73 i (spin i 0 z) (spin i 1 z) (spin i 2 z) (spin i 3 z) + (-payScale)*shots i := by
  rw [diff73,observe]
  have one (s : Fin 4) : evl (alt s (stamp i)) (offer73 b w z) =
      81 * evl (alt s (stamp i)) (totalP all) +
      charge73 (evl (stamp i) radial) (evl (stamp i) (sqsum b.cubic))
        (evl (stamp i) (sqsum b.quadratic)) +
      (-copyScale) * (planeNum i s * spin i s w) +
      (-copyScale) * (planeNumB i s * spin i s z) + (-payScale) * billAt i s := by
    simp only [offer73,plus,scalar_ev,stampShot,times_ev,radial_fixed,planeEvalZ,planeEvalZB,Int.cast_id,
      group.sign hb.1 s (stamp i),group.sign hb.2.1 s (stamp i),spin,charge73,add_assoc]
  simp_rw [one]
  simp only [sun,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  rw [Fin.sum_univ_four (f:=fun s => planeNum i s * spin i s w),
    Fin.sum_univ_four (f:=fun s => planeNumB i s * spin i s z), Fin.sum_univ_four (f:=billAt i)]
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
    {reduced : Int} (hshots : value i collection reduced)
    (ht : ready i reduced p x y a b c d e f g k = true) : tested ⟨l,r⟩ w z i := by
  rw [ready,receipt73,Bool.and_eq_true,beq_iff_eq] at ht
  refine ⟨_,reduce_four ?_,ht.2⟩
  rw [fourfold hs]
  have hn := normPaid i
  have hh := paidSun (l:=List.finRange 55) rfl hp
  refine Int.ModEq.trans ?_ (show totalPaid i reduced p x y a b c d e f g k ≡
    4*quotient73 (totalPaid i reduced p x y a b c d e f g k) [ZMOD Fold.modulus] from ht.1)
  have hz := ((hn.mul_left (-linearFee)).add ((hn.mul hn).mul_left quartic)).add
    (((hl.pay.add hr.pay).mul_left (-mainScale)).add ((hn.mul hr.pay).mul_left innerScale))
  have hA := (((ha.mul_left (planeNum i 0)).add (hb.mul_left (planeNum i 1))).add
    (hc.mul_left (planeNum i 2))).add (hd.mul_left (planeNum i 3))
  have hB := (((he.mul_left (planeNumB i 0)).add (hf.mul_left (planeNumB i 1))).add
    (hg.mul_left (planeNumB i 2))).add (hk.mul_left (planeNumB i 3))
  have hshot : shots i ≡ reduced [ZMOD Fold.modulus] := converted hshots
  exact ((((hh.mul_left 81).add (hz.mul_left 4)).add (hA.mul_left (-copyScale))).add
    (hB.mul_left (-copyScale))).add (hshot.mul_left (-payScale))

def toll73 : ℕ := 143 * (3 * (23557 * (2^279 * (2^8-1))))
theorem covered73 {b : Bars} {w z : List Poly} (hg : Good b w z)
    (ht : ∀ i, tested b w z i) (x : Letter → ℝ) (hx : x 0 = 1)
    (hm : ∀ j, |x j| ≤ 14631/6400) : |evl x (diff73 b w z)| ≤ (toll73:ℝ) := by
  have hn : 0 < frozen.q := by decide +kernel
  have hz : ∀ i, frozen.w i 0 = 0 := by decide +kernel
  have he (i : I) : ∀ j, |counts (addr frozen hn i) (diff73 b w z) j| ≤ (2:ℤ)^279 := by
    obtain ⟨t,hs,hc⟩ := ht i
    exact slot_bound hn (by decide : 279+1 < 384) _ (small73 hg) i hc hs
  have h := bandCoverTail73 complete hn hz _ (shape hg) he x hx hm
  have eq : (toll73:ℝ) = 143*(3*((frozen.q:ℝ)*(2^279*(2^frozen.rounds-1)))) := by
    change ((143*(3 * (23557 * (2 ^ 279 * (2 ^ 8 - 1)))):ℕ):ℝ) =
      143*(3*((23557:ℝ)*(2^279*(2^8-1))))
    norm_num
  rw [eq]
  exact h
end
end Thomson.Prism.Route.Cash73
#print axioms Thomson.Prism.Route.Cash73.pass
#print axioms Thomson.Prism.Route.Cash73.covered73
