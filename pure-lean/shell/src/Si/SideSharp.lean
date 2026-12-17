import SideSharpData
import SidePrefixPlane
import SidePrefixTangent

namespace Thomson.Frame33.Collar
open Finset Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
open Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.BridgeMove
open Thomson.PackedShell.Stencil SideMid KL Domain
noncomputable section
set_option maxHeartbeats 7100000
set_option maxRecDepth 18000
set_option Elab.async false

/-- q is squared movement, z the projected movement. The same expression covers both points. -/
def debit (a d j z q : ℝ) : ℝ := -z + (a/2-d)*q + j*(z+6*d)^2/2^40
def sharp (p : Contact) (y : Fin 4 → ℝ) : ℝ :=
  p.pole.k + debit p.pole.a p.d p.j (p.pole.b*y 0+p.pole.w*y 1) ((y 0)^2+(y 1)^2)
     + debit p.pole.e p.e p.k (p.pole.t*y 2+p.pole.w*y 3) ((y 2)^2+(y 3)^2)

theorem leg {a u d j : Int} (hc : coeffCheck a u d j) (ha : 0 ≤ (a:ℝ))
    (hu : 0 ≤ (u:ℝ)) {t z v q : ℝ} (ht : 0 ≤ t) (ht2 : t^2 ≤ (74/100:ℝ)^2)
    (hz : - (u:ℝ) ≤ v) (he : |z-v| ≤ 1/4) (hq : |q-t^2| ≤ 4/10^9) :
    (a:ℝ) - debit a d j z q - 1/2 ≤ a * Real.cos t + v * Real.sinc t := by
  obtain ⟨hj,_,h,h1,h2⟩ := hc
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  let c : ℝ := 2^40 / (144*(j:ℝ))
  have hc' : c ≤ 817*a/20000-((u:ℝ)+1)/120 := by
    have hh : (2:ℝ)^40*60000 ≤ 144*(j:ℝ)*(2451*a-500*((u:ℝ)+1)) := by exact_mod_cast h
    unfold c
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 144*(j:ℝ))]
    linarith only [hh]
  have low := tangent_minorant ht ht2 ha
    (show -((u:ℝ)+1) ≤ z by linarith only [hz,(abs_le.mp he).1])
    (by linarith only [hu]) hc' (by unfold c; positivity) (d:ℝ)
  have rt : (z+6*d)^2/(144*c) = (j:ℝ)*(z+6*d)^2/2^40 := by
    unfold c
    field_simp
  rw [rt] at low
  have hv : (z-v)*Real.sinc t ≤ 1/4 := by
    have h0 : 0 ≤ Real.sinc t := by linarith only [ht2,sinc_floor ht]
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp he).2 h0,Real.sinc_le_one t]
  have hd' : |(d:ℝ)| ≤ 2^21 := by
    have h' : |d| ≤ 2^21 := by rw [← Int.natCast_natAbs]; exact_mod_cast h1
    exact_mod_cast h'
  have ha' : (a:ℝ) ≤ 2^24 := by exact_mod_cast h2
  have hb : |(d:ℝ)-a/2| ≤ 2^25 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hd').1,(abs_le.mp hd').2,ha,ha']
  have hy := mul_le_mul hb hq (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hy
  unfold debit
  linarith only [low,hv,(abs_le.mp hy).2]

theorem transferLeg {a u d j : Int} (hc : coeffCheck a u d j) (ha : 0 ≤ (a:ℝ))
    (hu : 0 ≤ (u:ℝ)) {m n X Y x y : ℝ}
    (hm : |m| ≤ 2^25) (hn : |n| ≤ 2^25)
    (hb : (m^2+n^2)*74^2 ≤ (u:ℝ)^2*10000) (hr : x^2+y^2 ≤ (74/100:ℝ)^2)
    (hx : |X-x| ≤ 1/1000000000 ∧ |X^2-x^2| ≤ 2/1000000000)
    (hy : |Y-y| ≤ 1/1000000000 ∧ |Y^2-y^2| ≤ 2/1000000000) :
    (a:ℝ) - debit a d j (m*X+n*Y) (X^2+Y^2) - 1/2 ≤
    a * Real.cos (Real.sqrt (x^2+y^2)) + (m*x+n*y)*Real.sinc (Real.sqrt (x^2+y^2)) := by
  have rt := Real.sq_sqrt (show 0 ≤ x^2+y^2 by positivity)
  refine leg hc ha hu (Real.sqrt_nonneg _) (rt.le.trans hr) ?_ ?_ ?_
  · rw [neg_le]
    apply le_of_sq_le_sq _ hu
    linarith only [sq_nonneg (m*y-n*x),hb,
      mul_le_mul_of_nonneg_left hr (show 0 ≤ m^2+n^2 by positivity)]
  · have v := mul_le_mul hm hx.1 (abs_nonneg _) (by norm_num)
    have w := mul_le_mul hn hy.1 (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at v w
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp v).1,(abs_le.mp v).2,(abs_le.mp w).1,(abs_le.mp w).2]
  · rw [rt,abs_le]
    constructor <;> linarith only [(abs_le.mp hx.2).1,(abs_le.mp hx.2).2,
      (abs_le.mp hy.2).1,(abs_le.mp hy.2).2]

theorem compare {z : Contact} (hp : proper z) (Y y : Fin 4 → ℝ)
    (hy : ∀ i, |Y i| ≤ 1) (hx : ∀ i, |y i| ≤ 1)
    (heq : ∀ i, |Y i - y i| ≤ 19/(Thomson.EarlyJet.Price74.B:ℝ))
    (hv : ∑ i, (y i)^2 ≤ (74/100:ℝ)^2)
    (hc : pairDot (pick z.pole.n) y ≤ (5668513/10000000 + 4/10^12)) :
    0 ≤ sharp z Y := by
  let p := z.pole
  let c := cosine (pick p.n)
  let s := sine (pick p.n)
  let e := c*p.a+s*p.b
  let t := s*p.a-c*p.b
  let a := Real.sqrt ((y 0)^2+(y 1)^2)
  let b := Real.sqrt ((y 2)^2+(y 3)^2)
  obtain ⟨he,he',ht,ht'⟩ := orient hp.1
  change (p.e:ℝ) ≤ e at he
  change (p.t:ℝ) ≤ t at ht
  change t ≤ (p.t:ℝ)+1 at ht'
  have goodp : good p := hp.1
  obtain ⟨_,_,_,_,_,ha,hb,hu,hv0,h1,h2,_,_,h5,h6⟩ := goodp
  rw [Fin.sum_univ_four] at hv
  have hv1 : (y 0)^2+(y 1)^2 ≤ (74/100:ℝ)^2 :=
    by linarith only [hv,sq_nonneg (y 2),sq_nonneg (y 3)]
  have hv2 : (y 2)^2+(y 3)^2 ≤ (74/100:ℝ)^2 :=
    by linarith only [hv,sq_nonneg (y 0),sq_nonneg (y 1)]
  have h1' : ((p.b:ℝ)^2 + (p.w:ℝ)^2)*74^2 ≤ (p.u:ℝ)^2*10000 :=
    by exact_mod_cast h1
  have h2' : ((p.t:ℝ)^2 + (p.t+1:ℝ)^2 -
      min ((p.t:ℝ)^2) ((p.t+1:ℝ)^2) + (p.w:ℝ)^2)*74^2 ≤ (p.v:ℝ)^2*10000 :=
    by exact_mod_cast h2
  have h5' : (9479127:ℝ)^2 * 3133702600008 +
      ((p.a:ℝ)^2+(p.b:ℝ)^2+(p.w:ℝ)^2)*10^12 ≤
        2*9479127*((p.k:ℝ)+p.a+p.e-2)*10^12 := by exact_mod_cast h5
  have coeff (z : ℤ) (hz : z ∈ [p.b,p.w,p.t,p.f,p.g]) : |(z:ℝ)| ≤ 2^25 := by
    exact_mod_cast (show |z| ≤ 2^25 from by
      rw [← Int.natCast_natAbs]; exact_mod_cast h6 z hz)
  have clos (i) := shift _ _ (hy i) (hx i) (heq i)
  have u := transferLeg hp.2.1 (by exact_mod_cast ha) (by exact_mod_cast hu)
      (coeff p.b (by simp)) (coeff p.w (by simp)) h1' hv1 (clos 0) (clos 1)
  have v := transferLeg hp.2.2 (by exact_mod_cast hb) (by exact_mod_cast hv0)
      (coeff p.t (by simp)) (coeff p.w (by simp))
      (by linarith only [h2',min_le_right ((p.t:ℝ)^2) ((p.t+1:ℝ)^2)]) hv2 (clos 2) (clos 3)
  have n := chartSum c s (Real.cos a) (y 0*Real.sinc a) (y 1*Real.sinc a) (Real.cos b)
    (y 2*Real.sinc b) (y 3*Real.sinc b) (sine_sq (valid_pick p.n))
    (norm_row (y 0) (y 1)) (norm_row (y 2) (y 3)) (by
      unfold c s a b p
      unfold pairDot at hc
      dsimp only at hc
      linarith only [hc])
  have m := chartSupport _ _ _ p.a p.b p.w ((p.k:ℝ)+p.a+p.e-2) n (by linarith only [h5'])
  have hb2 : b^2 ≤ (74/100:ℝ)^2 := (Real.sq_sqrt (by positivity)).le.trans hv2
  have ec := mul_le_mul_of_nonneg_right he (show 0 ≤ Real.cos b by
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=b),hb2])
  have lz : ((p.t:ℝ)-t)*(y 2*Real.sinc b) ≤ 1 := by
    have hz : (y 2*Real.sinc b)^2 ≤ 1 := by
      have hm := norm_row (y 2) (y 3)
      dsimp only at hm
      unfold b
      linarith only [hm,sq_nonneg (Real.cos (Real.sqrt ((y 2)^2+(y 3)^2))),
        sq_nonneg (y 3 * Real.sinc (Real.sqrt ((y 2)^2+(y 3)^2)))]
    have hm : ((p.t:ℝ)-t)^2 ≤ 1 := by
      linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht'),ht']
    linarith only [hm,hz,sq_nonneg ((p.t:ℝ)-t-y 2*Real.sinc b)]
  unfold t at lz
  unfold e at ec
  unfold a b at m
  unfold b at ec lz
  unfold sharp
  simp only [p] at u v m ec lz
  linarith only [m,u,v,ec,lz]

theorem positive {p : Contact} (h : proper p) {x : Dir} (hx : lengthSq x = 1) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 14631/20000)
    (hc : Cap (N11Shell.shellChart r (Frame.push (Parity.A Parity.change) x))
      (5668513/10000000)) :
    0 ≤ sharp p (fun i => r*(all p.pole.n).y x i) := by
  have hp := valid_pick p.pole.n
  have hv := (Parity.normpush _ (Parity.orth Parity.normal) x).trans hx
  have hy := close_unit hp Parity.normal (audited p.pole.n).2.2 hx hr (hu.trans (by norm_num))
  refine compare h _ _ hy.1 hy.2
    (maps_close hp Parity.normal (audited p.pole.n).2.2 (xs hx) hr (hu.trans (by norm_num))) ?_ ?_
  · have hh := projection_op hp (fun i => r * (Frame.push (Parity.A Parity.change) x) i)
    rw [radial_sq hv] at hh
    exact hh.trans (by linarith only [pow_le_pow_left₀ hr hu 2])
  · have neq : (pick p.pole.n).i ≠ (pick p.pole.n).j :=
      fun he => (ne_of_lt hp.1) (congrArg Fin.val he)
    have he := Archive.cap_change hv hr (hu.trans (by norm_num)) hc _ _ neq
    rw [radial_pair hp] at he
    exact he
end
end Thomson.Frame33.Collar
#print axioms Thomson.Frame33.Collar.positive
