import SidePrefixPlaneData
import SideMidMove

namespace Thomson.Frame33.Collar
open Finset Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
open Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.BridgeMove
open Thomson.PackedShell.Stencil SideMid KL Domain
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 12000
set_option Elab.async false

def charge (p : Pole) (y : Fin 4 → ℝ) : ℝ :=
  p.k - (p.b * y 0 + p.w * y 1 + p.t * y 2 + p.w * y 3) +
    p.f * ((y 0)^2+(y 1)^2) + p.g * ((y 2)^2+(y 3)^2)

theorem orient {p : Pole} (h : good p) :
    let c := cosine (pick p.n)
    let s := sine (pick p.n)
    p.e ≤ c*p.a+s*p.b ∧ c*p.a+s*p.b ≤ p.e+1 ∧
    p.t ≤ s*p.a-c*p.b ∧ s*p.a-c*p.b ≤ p.t+1 := by
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := h
  obtain ⟨hc,hs,_⟩ := angleBound (valid_pick p.n) h0
  have aa := mult_encloses hc p.a
  have ab := mult_encloses hs p.b
  have ac := mult_encloses hs p.a
  have ad := mult_encloses hc p.b
  dsimp only
  have w1 : (p.e:ℝ)*Thomson.PackedShell.Stencil.scale ≤ (left p.a p.bin.c:ℝ) + left p.b p.bin.s := by exact_mod_cast h1
  have w2 : (right p.a p.bin.c:ℝ) + right p.b p.bin.s ≤ (p.e+1:ℝ)*Thomson.PackedShell.Stencil.scale := by exact_mod_cast h2
  have w3 : (p.t:ℝ)*Thomson.PackedShell.Stencil.scale ≤ (left p.a p.bin.s:ℝ) - right p.b p.bin.c := by exact_mod_cast h3
  have w4 : (right p.a p.bin.s:ℝ) - left p.b p.bin.c ≤ (p.t+1:ℝ)*Thomson.PackedShell.Stencil.scale := by exact_mod_cast h4
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_mul_le_mul_right _ scale_pos <;>
    linarith only [w1,w2,w3,w4,aa.1,aa.2,ab.1,ab.2,ac.1,ac.2,ad.1,ad.2]

theorem bound {p : Pole} (hp : good p) (y : Fin 4 → ℝ)
    (hv : ∑ i, (y i)^2 ≤ (74/100:ℝ)^2)
    (hc : pairDot (pick p.n) y ≤ (5668513/10000000 + 4/10^12)) :
    1 ≤ charge p y := by
  let c := cosine (pick p.n)
  let s := sine (pick p.n)
  let e := c*p.a+s*p.b
  let t := s*p.a-c*p.b
  let a := Real.sqrt ((y 0)^2+(y 1)^2)
  let b := Real.sqrt ((y 2)^2+(y 3)^2)
  obtain ⟨he,he',ht,ht'⟩ := orient hp
  change (p.e:ℝ) ≤ e at he
  change e ≤ (p.e:ℝ)+1 at he'
  change (p.t:ℝ) ≤ t at ht
  change t ≤ (p.t:ℝ)+1 at ht'
  obtain ⟨_,_,_,_,_,ha,hb,hu,hv0,h1,h2,h3,h4,h5,_⟩ := hp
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
  have h3' : 3*(p.a:ℝ) + p.u ≤ 6*p.f := by exact_mod_cast h3
  have h4' : 3*((p.e:ℝ)+1) + p.v ≤ 6*p.g := by exact_mod_cast h4
  have h5' : (9479127:ℝ)^2 * 3133702600008 +
      ((p.a:ℝ)^2+(p.b:ℝ)^2+(p.w:ℝ)^2)*10^12 ≤
        2*9479127*((p.k:ℝ)+p.a+p.e-2)*10^12 := by exact_mod_cast h5
  have hb' : 0 ≤ e := le_trans (by exact_mod_cast hb : (0:ℝ) ≤ p.e) he
  have mt : t^2 ≤ (p.t:ℝ)^2 + (p.t+1:ℝ)^2 - min ((p.t:ℝ)^2) ((p.t+1:ℝ)^2) := by
    rcases le_total 0 t with hz|hz
    · linarith only [pow_le_pow_left₀ hz ht' 2,min_le_left ((p.t:ℝ)^2) ((p.t+1:ℝ)^2)]
    · linarith only [pow_le_pow_left₀ (neg_nonneg.mpr hz) (neg_le_neg ht) 2,
        min_le_right ((p.t:ℝ)^2) ((p.t+1:ℝ)^2)]
  have u := local_bound p.b p.w (y 0) (y 1) p.a p.f p.u
    (by exact_mod_cast ha) (by exact_mod_cast hu) hv1 (by linarith only [h1'])
    (by linarith only [h3'])
  have v := local_bound t p.w (y 2) (y 3) e p.g p.v hb' (by exact_mod_cast hv0) hv2
    (by linarith only [mt,h2']) (by linarith only [h4',he'])
  have n := chartSum c s (Real.cos a) (y 0*Real.sinc a) (y 1*Real.sinc a) (Real.cos b)
    (y 2*Real.sinc b) (y 3*Real.sinc b) (sine_sq (valid_pick p.n))
    (norm_row (y 0) (y 1)) (norm_row (y 2) (y 3)) (by
      unfold c s a b
      unfold pairDot at hc
      dsimp only at hc
      linarith only [hc])
  have m := chartSupport _ _ _ p.a p.b p.w ((p.k:ℝ)+p.a+p.e-2) n (by linarith only [h5'])
  have lz : ((p.t:ℝ)-t)*y 2 ≤ 1 := by
    have hz : (y 2)^2 ≤ 1 := by linarith only [hv2,sq_nonneg (y 3)]
    have hm : ((p.t:ℝ)-t)^2 ≤ 1 := by
      linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht'),ht']
    linarith only [hm,hz,sq_nonneg ((p.t:ℝ)-t-y 2)]
  unfold a b at m
  unfold e t at v
  unfold t at lz
  unfold e at he
  unfold charge
  linarith only [m,u,v,he,lz]

theorem shiftPole {p : Pole} (hp : good p)
    (u v : Fin 4 → ℝ) (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1)
    (hd : ∀ i, |u i - v i| ≤ 19/(Thomson.EarlyJet.Price74.B:ℝ))
    (h : 1 ≤ charge p v) : 0 ≤ charge p u := by
  have e := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have H (i) := shift _ _ (hu i) (hv i) (hd i)
  have coeff (z : ℤ) (hz : z ∈ [p.b,p.w,p.t,p.f,p.g]) : |(z:ℝ)| ≤ 2^25 := by
    exact_mod_cast (show |z| ≤ 2^25 from by
      rw [← Int.natCast_natAbs]; exact_mod_cast e z hz)
  have lin (z : ℤ) (hz : z ∈ [p.b,p.w,p.t,p.f,p.g]) (i : Fin 4) :
      |(z:ℝ) * (u i-v i)| ≤ 2^25 * (1/1000000000) := by
    rw [abs_mul]
    exact mul_le_mul (coeff z hz) (H i).1 (abs_nonneg _) (by norm_num)
  have sq (z : ℤ) (hz : z ∈ [p.b,p.w,p.t,p.f,p.g]) (i : Fin 4) :
      |(z:ℝ) * ((u i)^2-(v i)^2)| ≤ 2^25 * (2/1000000000) := by
    rw [abs_mul]
    exact mul_le_mul (coeff z hz) (H i).2 (abs_nonneg _) (by norm_num)
  unfold charge at h ⊢
  linarith only [h, (abs_le.mp (lin p.b (by simp) 0)).2,(abs_le.mp (lin p.w (by simp) 1)).2,
    (abs_le.mp (lin p.t (by simp) 2)).2,(abs_le.mp (lin p.w (by simp) 3)).2,
    (abs_le.mp (sq p.f (by simp) 0)).1,(abs_le.mp (sq p.f (by simp) 1)).1,
    (abs_le.mp (sq p.g (by simp) 2)).1,(abs_le.mp (sq p.g (by simp) 3)).1]

theorem usable {p : Pole} (h : good p) {x : Dir} (hx : lengthSq x = 1) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 14631/20000)
    (hc : Cap (N11Shell.shellChart r (Frame.push (Parity.A Parity.change) x))
      (5668513/10000000)) :
    0 ≤ charge p (fun i => r*(all p.n).y x i) := by
  have hp := valid_pick p.n
  have hv := (Parity.normpush _ (Parity.orth Parity.normal) x).trans hx
  have hy := close_unit hp Parity.normal (audited p.n).2.2 hx hr (hu.trans (by norm_num))
  refine shiftPole h _ _ hy.1 hy.2
    (maps_close hp Parity.normal (audited p.n).2.2 (xs hx) hr (hu.trans (by norm_num))) ?_
  apply bound h
  · have hh := projection_op hp (fun i => r * (Frame.push (Parity.A Parity.change) x) i)
    rw [radial_sq hv] at hh
    exact hh.trans (by linarith only [pow_le_pow_left₀ hr hu 2])
  · have neq : (pick p.n).i ≠ (pick p.n).j := fun he => (ne_of_lt hp.1) (congrArg Fin.val he)
    have he := Archive.cap_change hv hr (hu.trans (by norm_num)) hc _ _ neq
    rw [radial_pair hp] at he
    exact he
end
end Thomson.Frame33.Collar
#print axioms Thomson.Frame33.Collar.orient
#print axioms Thomson.Frame33.Collar.bound
#print axioms Thomson.Frame33.Collar.shiftPole
#print axioms Thomson.Frame33.Collar.usable
