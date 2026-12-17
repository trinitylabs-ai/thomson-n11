import BatchPrismMath
import PrismFast
import BatchPairRouteMap
import BatchPrismTravel
import PrismWalk113
import EarlyJetPrice74Bridge
import PrismMint
import PrismSplice
import PrismLaneSizes

-- PrismHot
namespace Thomson.Prism.Route
open Thomson.Radix Thomson.EarlyJet.Packed
noncomputable section
set_option maxHeartbeats 1650000

abbrev radix : ℤ := ((2^384:ℕ):ℤ)
def M (a : Book) : ℤ := Cycle.modulus 384 a.q

theorem powered {a : Book} (ha : 0 < a.q) (i : I) (v : Poly) :
    evl (scalar a i radix) v ≡ weigh (fun w => radix^(hash a i w)) v [ZMOD M a] := by
  have hm : M a = radix^a.q-1 := (Cycle.wrap (w:=384) (by decide) ha).2
  rw [hm]
  exact reduce_code a ha i _ _

theorem zero_lane (m : Basis) {j : ℕ} (hj : j < m.n) :
    Scatter.pick 64 (zeros m) j = 2^58 := by
  unfold zeros
  rw [Cycle.rep_eq (by decide)]
  exact DigitRoute.digit_of_zero (by decide) hj

def staged (m : Basis) (a : Book) (i : I) (x : ℕ) (l : List ℕ) :=
  (l.map fun j => Scatter.pick 64 x j <<< (384*hash a i (key m j))).sum
theorem gather_right {a : Book} {m : Basis} {i : I} {g : Scatter.Plan}
    (h : fastAim a m i g = true) (x : ℕ) :
    trace g x = staged m a i x (List.range m.n) :=
  Scatter.fast_realize h _ _

theorem pay_list (m : Basis) (a : Book) (i : I) (x : ℕ) (l : List ℕ)
    (h : ∀ j ∈ l, j < m.n) :
    weigh (fun w => radix^(hash a i w)) (l.map fun j => (key m j,Panel.read 64 58 x j))
    = (staged m a i x l:ℤ) - staged m a i (zeros m) l := by
  induction l with
  | nil => simp [weigh,staged]
  | cons j l ih =>
    have hh := ih (fun k hk => h k (List.mem_cons_of_mem j hk))
    unfold staged at *
    simp only [List.map_cons,weigh,hh,List.sum_cons,zero_lane m (h j List.mem_cons_self)]
    simp only [Panel.read,Panel.digit,Scatter.pick,Nat.shiftLeft_eq,pow_mul,Nat.cast_add,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,radix,Int.cast_id]
    ring

theorem projected {a : Book} (ha : 0 < a.q) {m : Basis} {i : I} {g : Scatter.Plan}
    (h : fastAim a m i g = true) (x : ℕ) :
    evl (scalar a i radix) (bar m x) ≡ (trace g x:ℤ) - trace g (zeros m) [ZMOD M a] := by
  apply (powered ha i _).trans
  apply congrArg (fun j : ℤ => j % M a)
  rw [gather_right h,gather_right h]
  exact pay_list m a i x _ fun j hj => List.mem_range.mp hj

theorem sum_cost {a : Book} (ha : 0 < a.q) {m : Basis} {i : I} {g : Scatter.Plan}
    (h : fastAim a m i g = true) (xs : List ℕ) :
    evl (scalar a i radix) (sqsum (xs.map (bar m))) ≡
      sqtr g (trace g (zeros m)) xs [ZMOD M a] := by
  induction xs with
  | nil => simp [sqtr,Scatter.sumSq,sqsum,sumP,evl,weigh]
  | cons x xs ih =>
    change evl _ (mul (bar m x) (bar m x) ++ sqsum (xs.map (bar m))) ≡
        ((trace g x:ℤ)-trace g (zeros m))^2 + sqtr g (trace g (zeros m)) xs [ZMOD M a]
    rw [plus,times_ev,← pow_two]
    exact ((projected ha h x).pow 2).add ih

theorem charged {a : Book} (ha : a.q = 23557) {m : Basis} {i : I} {g : Scatter.Plan}
    (h : fastAim a m i g = true) {xs : List ℕ} {z : ℤ}
    (hc : Run g (trace g (zeros m)) m xs z) :
    evl (scalar a i radix) (sqsum (xs.map (bar m))) ≡ z [ZMOD M a] := by
  apply (sum_cost (by omega) h xs).trans
  have he := hc.sum
  rw [← he, M,ha]
  exact (Int.emod_emod _ _).symm
end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.charged

-- PrismVerdict
namespace Thomson.Prism.Route
open Finset Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.EarlyJet.Solo
open Thomson.DelaunayHandoff.ShellPhysical
open Thomson.Frame33
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700

abbrev stamp (i : I) := scalar frozen i Fold.huge
def sun (i : I) := ∑ s, evl (alt s (stamp i)) (totalP all)
def moon (r v w : ℤ) := ((-d2)*r + d4*(r*r)) +
    (-factor)*(v + w + -1*(r*w))

structure Sums (b : Bars) (i : I) (p r v w : ℤ) : Prop where
  price : sun i ≡ p [ZMOD Fold.modulus]
  norm : evl (stamp i) radial ≡ r [ZMOD Fold.modulus]
  main : evl (stamp i) (sqsum b.cubic) ≡ v [ZMOD Fold.modulus]
  side : evl (stamp i) (sqsum b.quadratic) ≡ w [ZMOD Fold.modulus]

def computed (p r v w t : ℤ) : Prop :=
  p + 4*moon r v w ≡ 4*t [ZMOD Fold.modulus] ∧
    Cycle.checked 384 278 23557 t = true

theorem four (b : Bars) (hb : Stable b) (i : I) :
    4*evl (stamp i) (discrepancy all b) = sun i +
    4*moon (evl (stamp i) radial) (evl (stamp i) (sqsum b.cubic))
      (evl (stamp i) (sqsum b.quadratic)) := by
  rw [discrepancy,observe]
  have one (s : Fin 4) : evl (alt s (stamp i)) (budget all b) =
      evl (alt s (stamp i)) (totalP all) +
        moon (evl (stamp i) radial) (evl (stamp i) (sqsum b.cubic))
        (evl (stamp i) (sqsum b.quadratic)) := by
    simp only [budget,plus,scalar_ev,times_ev,same hb,radial_fixed,Int.cast_id]
    simp only [moon,lift,plus,scalar_ev,times_ev,Int.cast_id,add_assoc]
  simp_rw [one]
  simp only [sun,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat]

theorem reduce_four {x y : ℤ} (h : 4*x ≡ 4*y [ZMOD Fold.modulus]) :
    x ≡ y [ZMOD Fold.modulus] := by
  have hp : 0 < Fold.modulus := by decide +kernel
  have hg : Int.gcd Fold.modulus 4 = 1 := by decide +kernel
  simpa only [hg,Nat.cast_one,Int.ediv_one] using Int.ModEq.cancel_left_div_gcd hp h

theorem weight {b : Bars} (hb : Stable b) {i : I} {p r v w t : ℤ}
    (h : Sums b i p r v w) (hm : computed p r v w t) :
    evl (stamp i) (discrepancy all b) ≡ t [ZMOD Fold.modulus] := by
  apply reduce_four
  rw [four b hb]
  apply Int.ModEq.trans _ hm.1
  exact h.price.add ((((h.norm.mul_left (-d2)).add
    ((h.norm.mul h.norm).mul_left d4)).add
    (((h.main.add h.side).add ((h.norm.mul h.side).mul_left (-1))).mul_left (-factor))).mul_left 4)

def Tested (b : Bars) (i : I) : Prop :=
  ∃ p r v w t, Sums b i p r v w ∧ computed p r v w t

theorem covered {b : Bars} (hb : Stable b) (hm : ∀ i, Tested b i)
    (x : Letter → ℝ) (hx : x 0=1) (hw : ∀ j, |x j| ≤ 1) :
    |evl x (discrepancy all b)| ≤ (toll:ℝ) := by
  have hn : 0 < frozen.q := by decide +kernel
  have hz : ∀ i, frozen.w i 0 = 0 := by decide +kernel
  have he (i : I) : ∀ j, |counts (addr frozen hn i) (discrepancy all b) j| ≤ (2:ℤ)^278 := by
    obtain ⟨p,r,v,w,t,hs,hc⟩ := hm i
    exact slot_bound hn (by decide : 278+1 < 384) _ (small hb.shape.2) i hc.2 (weight hb hs hc)
  have h := cover complete hn hz _ (whole_degree hb.shape.1) he x hx hw
  have eq : (toll:ℝ) = 3*((frozen.q:ℝ)*(2^278*(2^frozen.rounds-1))) := by
    change ((3 * (23557 * (2 ^ 278 * (2 ^ 8 - 1))):ℕ):ℝ) =
      3*((23557:ℝ)*(2^278*(2^8-1)))
    norm_num
  rw [eq]
  exact h

theorem harvest {b : Bars} (hb : Stable b) (hm : ∀ i, Tested b i)
    (r : ℝ) (x : Dir) (hr : 11/50 ≤ r) (ht : r ≤ 8/25) (hx : lengthSq x = 1) :
    4*(139/10^6) < r^2 * ∑ s, Blossom.normalized (c all (Parity.sign Parity.change s x)) r := by
  exact outcome (covered hb hm) (fun u a => funext (scale_c all u a)) r x hr ht hx

end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.harvest

-- PrismBlend
namespace Thomson.Prism.Route
open Finset Thomson.EarlyJet.Price74
noncomputable section
set_option maxHeartbeats 1600000

def partRow (i : I) (n : Fin 55) (s : Fin 4) : ℤ :=
  evl (alt s (stamp i)) (sumP (offer (all n)) (all n).terms)
def perRow (i : I) (n : Fin 55) := ∑ s, partRow i n s
def series (i : I) (l : List (Fin 55)) := (l.map (perRow i)).sum
theorem quad {i : I} {n : Fin 55} {x y z w t : ℤ}
    (hx : partRow i n 0 ≡ x [ZMOD Fold.modulus])
    (hy : partRow i n 1 ≡ y [ZMOD Fold.modulus])
    (hz : partRow i n 2 ≡ z [ZMOD Fold.modulus])
    (hw : partRow i n 3 ≡ w [ZMOD Fold.modulus])
    (ht : (x+y+z+w)%Fold.modulus = t) :
    perRow i n ≡ t [ZMOD Fold.modulus] := by
  rw [perRow,Fin.sum_univ_four,← ht]
  exact (((hx.add hy).add hz).add hw).trans (Int.emod_emod _ _).symm

theorem foldPart {i : I} {l r : List (Fin 55)} {x y t : ℤ}
    (hx : series i l ≡ x [ZMOD Fold.modulus])
    (hy : series i r ≡ y [ZMOD Fold.modulus])
    (ht : (x+y)%Fold.modulus = t) :
    series i (l++r) ≡ t [ZMOD Fold.modulus] := by
  rw [series,List.map_append,List.sum_append,← ht]
  exact (hx.add hy).trans (Int.emod_emod _ _).symm

theorem deliver {i : I} {l : List (Fin 55)} (h : l = List.finRange 55)
    {u : ℤ} (hu : series i l ≡ u [ZMOD Fold.modulus]) : sun i ≡ u [ZMOD Fold.modulus] := by
  rw [h,series,List.finRange,List.map_ofFn,List.sum_ofFn] at hu
  simp only [sun,totalP,finP_eval]
  rw [sum_comm]
  exact hu

structure Share (i : I) (short : Bool) (l : List Poly) (t : ℤ) : Prop where
  ok : group short l
  pay : evl (stamp i) (sqsum l) ≡ t [ZMOD Fold.modulus]

theorem share {m : Basis} {short : Bool} {i : I} {g : Scatter.Plan}
    (ht : test m short = true) (ha : fastAim frozen m i g = true)
    {xs : List ℕ} {t : ℤ} (hc : Run g (trace g (zeros m)) m xs t) :
    Share i short (xs.map (bar m)) t :=
  ⟨onGroup ht hc.fit, charged (by rfl) ha hc⟩

theorem sumsquare (x : Letter → ℤ) (l r : List Poly) :
    evl x (sqsum (l++r)) = evl x (sqsum l) + evl x (sqsum r) := by
  simp only [sqsum,sumP,List.flatMap_append,plus]

theorem Share.join {i : I} {k : Bool} {l r : List Poly} {x y t : ℤ}
    (hx : Share i k l x) (hy : Share i k r y)
    (ht : (x+y)%Fold.modulus = t) : Share i k (l++r) t := by
  refine ⟨hx.ok.join hy.ok,?_⟩
  rw [sumsquare,← ht]
  exact (hx.pay.add hy.pay).trans (Int.emod_emod _ _).symm

theorem normPaid (i : I) : evl (stamp i) radial ≡ (normNum i:ℤ) [ZMOD Fold.modulus] := by
  have hn : (normCode i:ℤ) = evl (stamp i) radial := by
    rw [normCode,List.finRange,List.map_ofFn,List.sum_ofFn,Nat.cast_sum,radial_eval]
    apply sum_congr rfl
    intro j _
    simp only [Nat.shiftLeft_eq,Nat.one_mul,Nat.cast_pow,Nat.cast_ofNat,Function.comp_apply,
      stamp,scalar,Fold.huge,Fin.val_succ]
    rw [← pow_mul,← pow_mul,mul_comm 2]
  rw [← hn,normNum,Int.natCast_emod]
  exact (Int.emod_emod _ _).symm

theorem ready {i : I} {l r : List Poly} {p x y v t : ℤ}
    (h : sun i ≡ p [ZMOD Fold.modulus]) (hx : Share i false l x)
    (hy : Share i true r y) (hr : evl (stamp i) radial ≡ v [ZMOD Fold.modulus])
    (hw : computed p v x y t) : Tested ⟨l,r⟩ i :=
  ⟨p,v,x,y,t,⟨h,hr,hx.pay,hy.pay⟩,hw⟩
theorem approved {i : I} {l r : List Poly} {p x y t : ℤ}
    (h : sun i ≡ p [ZMOD Fold.modulus]) (hx : Share i false l x)
    (hy : Share i true r y) (hw : receipt i p x y t = true) : Tested ⟨l,r⟩ i := by
  rw [receipt,Bool.and_eq_true,beq_iff_eq] at hw
  exact ready h hx hy (normPaid i) (t:=t) ⟨hw.1,hw.2⟩
end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.ready

-- PrismFixedCurve
/-! Radius-independent calibration. Project the original 55 packets only
once, at b₀=8/25. Bounds outside b₀ use bigger coordinates; the loss
from transporting a signed error is at most (ρ/b₀)^6, for ρ ≥ b₀.
Any proposed sector or multiplier price is subtracted as a separate Poly.
Its positivity and its coefficients have to be proved independently. -/
namespace Thomson.Prism.Route
open Finset Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.EarlyJet.Solo
open Thomson.DelaunayHandoff.ShellPhysical Thomson.Frame33
noncomputable section
set_option maxHeartbeats 2000000

def mainPrice := part (totalP all)
def shellDir (r : ℝ) (x : Dir) := pluck (dil (r/(8/25)) x)
def net (r : ℝ) (x : Dir) := r^2 *
    ∑ s, Blossom.normalized (c all (Parity.sign Parity.change s x)) r

theorem calibrated (r : ℝ) (x : Dir) :
    4 * evl (shellDir r x) mainPrice * (8/25)^2 = C * net r x := by
  have he (u : Dir) : Blossom.normalized (c all (dil (r/(8/25)) u)) (8/25) * (8/25)^2 =
      r^2 * Blossom.normalized (c all u) r := by
    rw [mul_comm,show c all (dil (r/(8/25)) u) = amp (c all u) (r/(8/25)) from
      funext (scale_c all u _)]
    exact Solo.convert (by norm_num)
  rw [mainPrice,observe,net,sum_mul,mul_sum,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [shellDir,select,total_real,mul_assoc,he]

theorem on_ball (x : Dir) (hx : lengthSq x = 1) (r : ℝ)
    (hr : 0 ≤ r) : ∀ j, |shellDir r x j| ≤ max 1 (r/(8/25)) := by
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [shellDir]
  · have hh : x k ^ 2 ≤ 1 :=
      (single_le_sum (s:=univ) (f:=fun i => x i ^ 2) (fun i _ => sq_nonneg _)
        (mem_univ k)).trans (le_of_eq hx)
    have hz : |x k| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hs : 0 ≤ (r:ℝ)/(8/25) := by positivity
    rw [shellDir,pluckS,dil,abs_mul,abs_of_nonneg hs]
    exact (mul_le_of_le_one_right hs hz).trans (le_max_right _ _)

def diff (payment : Poly) : Poly := mainPrice ++ amplify (-1) payment
theorem price_left {p : Poly} {r D e : ℝ} {x : Dir}
    (h : C*D + (8/25:ℝ)^2 * e < (8/25:ℝ)^2 * evl (shellDir r x) p)
    (hc : |evl (shellDir r x) (diff p)| ≤ e) :
    4*D < net r x := by
  have hlo := (abs_le.mp hc).1
  rw [diff,plus,scalar_ev,Int.cast_neg,Int.cast_one,neg_one_mul] at hlo
  apply lt_of_mul_lt_mul_left _ cp.le
  linarith only [calibrated r x,h,hlo]

theorem calibrated_total {a : Book} (ha : audit a = true) (hn : 0 < a.q)
    (hz : ∀ i, a.w i 0 = 0)
    {p : Poly} (hp : okay (diff p)) (L : I → ℕ)
    (hc : ∀ i, ∑ j, |counts (addr a hn i) (diff p) j| ≤ (L i:ℤ))
    {r D : ℝ} {x : Dir} (hx : lengthSq x = 1) (hr : 0 ≤ r)
    (h : C*D + (8/25:ℝ)^2 * ((max 1 (r/(8/25)))^6 * ((∑ i, (L i:ℝ)) * (2^a.rounds-1))) <
             (8/25:ℝ)^2 * evl (shellDir r x) p) : 4*D < net r x :=
  price_left h (travel ha hn hz _ hp L hc ((zero_lt_one).trans_le (le_max_left _ _))
    _ (pluck0 _) (on_ball x hx r hr))

end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.calibrated_total

-- PrismLink

/-! Every price is tied to the fixed physical 55-packet list. The order of
arithmetic here is inherited from the independently checked natural folds. -/
namespace Thomson.Prism.Route
open Finset Thomson.EarlyJet.Price74
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5100

theorem oneInvoice (i : I) (n : Fin 55) (s : Fin 4) :
    evl (alt s (stamp i)) (sumP (offer (all n)) (all n).terms) ≡
      Fold.U.stage i s (all n) [ZMOD Fold.modulus] :=
  Fold.finish (i:=i) (s:=s) (Fold.lanes (all n)) (Int.ModEq.refl _)

theorem costInvoice (i : I) (l : List (Fin 55)) :
    (l.map (fun n => ∑ s : Fin 4, evl (alt s (stamp i))
      (sumP (offer (all n)) (all n).terms))).sum ≡
        Fold.U.cost all i l [ZMOD Fold.modulus] := by
  induction l with
  | nil => exact Int.ModEq.refl _
  | cons n l ih =>
    unfold Fold.U.cost at *
    rw [List.map_cons,List.sum_cons,Fin.sum_univ_four,List.map_cons,List.sum_cons]
    exact ((((oneInvoice i n 0).add (oneInvoice i n 1)).add (oneInvoice i n 2)).add
      (oneInvoice i n 3)).add ih

theorem paidSun {i : I} {l : List (Fin 55)} {t : ℕ}
    (hl : l = List.finRange 55) (hp : Fold.U.Same (Fold.U.cost all i l) (t:ℤ)) :
    sun i ≡ (t:ℤ) [ZMOD Fold.modulus] := by
  have h := (costInvoice i l).trans (show Fold.U.cost all i l ≡ (t:ℤ) [ZMOD Fold.modulus] from hp)
  rw [hl,List.finRange,List.map_ofFn,List.sum_ofFn] at h
  simp only [sun,totalP,finP_eval]
  rw [sum_comm]
  exact h
end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.paidSun
