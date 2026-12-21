import BoxFirst537
import BoxPoly725
import BoxBasic725
namespace Box725
open Real Anchor725 Thomson.Graph18.Joined.Envelope725
set_option maxHeartbeats 5800000
set_option maxRecDepth 22000
set_option Elab.async true
noncomputable section
def diam (ch : Bool) (x : ℝ) : ℝ := if ch then 2*(1-x) else 1-x^2
def invScale (ch : Bool) : ℝ := if ch then 262144 else 262144^2
def coefX (ch : Bool) (x y z : ℝ) : ℝ := if ch then 1+y-x-z else y-x*z
def gap0 (ch : Bool) (x y z : ℝ) : ℝ := bottom ch x y - top ch x y z ^ 2
def diffX (ch : Bool) (x y z r : ℝ) : ℝ := coefX ch x y z * r / diam ch x
variable {b : B} {a r i j k : I} {x y z g : ℝ}

theorem I.eq {u v : ℝ} (ha : a.has u) (e : u = v) : a.has v := e ▸ ha
theorem den_ok (ch : Bool) (hx : i.has (x*262144)) :
    (den ch i).has (diam ch x * invScale ch) := by
  cases ch
  · apply I.eq (minus_ok (scalar_ok (q^2)) (times_ok hx hx))
    norm_num [diam,q,invScale];ring
  · apply I.eq (byNat_ok 2 (minus_ok (scalar_ok q) hx))
    norm_num [diam,q,invScale];ring

theorem num_ok (ch : Bool) (hx : i.has (x*262144)) (hy : j.has (y*262144))
    (hz : k.has (z*262144)) : (numerator ch i j k).has (coefX ch x y z * invScale ch) := by
  cases ch
  · apply I.eq (minus_ok (byNat_ok 262144 hy) (times_ok hx hz))
    norm_num [coefX,invScale];ring
  · apply I.eq (minus_ok (minus_ok (plus_ok (scalar_ok q) hy) hx) hz)
    norm_num [coefX,invScale,q];ring

theorem rad_ok (ch : Bool) (hx : b.x.has (x*262144)) (hy : b.y.has (y*262144))
    (hz : b.z.has (z*262144)) :
    (rad ch b).has (gap0 ch x y z * 2^72) := by
  have nf := num_ok (i := b.x) (j := b.z) (k := b.y) false hx hz hy
  have nt := num_ok (i := b.x) (j := b.z) (k := b.y) true hx hz hy
  cases ch
  · apply I.eq (minus_ok (times_ok (den_ok false hx) (den_ok false hy)) (times_ok nf nf))
    norm_num [diam,coefX,invScale,gap0,bottom,top];ring
  · apply I.eq (byNat_ok (2^36) (minus_ok (times_ok (den_ok true hx) (den_ok true hy)) (times_ok nt nt)))
    norm_num [diam,coefX,invScale,gap0,bottom,top];ring

theorem inv_ok (h : rtest r i = true) (hg : 0 < g) (hb : i.has (g*2^72)) :
    r.has (262144/√g) := by
  unfold rtest at h
  obtain ⟨_,hl,hu,low,high⟩ := of_decide_eq_true h
  have a : (r.l:ℝ)^2*i.h ≤ 262144^6 := by unfold q at low; exact_mod_cast low
  have c : (262144:ℝ)^6 ≤ (r.h:ℝ)^2*i.l := by unfold q at high; exact_mod_cast high
  have l := (mul_le_mul_of_nonneg_left hb.2 (sq_nonneg (r.l:ℝ))).trans a
  have u := c.trans (mul_le_mul_of_nonneg_left hb.1 (sq_nonneg (r.h:ℝ)))
  have sp := Real.sqrt_pos.mpr hg
  have pos : (0:ℝ) ≤ r.h := by exact_mod_cast hu
  constructor
  · rw [le_div_iff₀ sp]
    have k : ((r.l:ℝ)*√g)^2 ≤ 262144^2 := by
      rw [mul_pow,Real.sq_sqrt hg.le]; linarith only [l]
    nlinarith only [k]
  · rw [div_le_iff₀ sp]
    have k : (262144:ℝ)^2 ≤ ((r.h:ℝ)*√g)^2 := by
      rw [mul_pow,Real.sq_sqrt hg.le]; linarith only [u]
    nlinarith only [k,mul_nonneg pos sp.le]

theorem gx_ok (ch : Bool) (hx : i.has (x*262144)) (hy : j.has (y*262144))
    (hz : k.has (z*262144)) (hr : r.has (262144/√g)) (hd : 0 < (den ch i).l) :
    (gx ch r i j k).has (diffX ch x y z (1/√g)*262144) := by
  apply I.eq (quot_ok (times_ok (num_ok ch hx hy hz) hr) (den_ok ch hx) hd)
  unfold diffX
  have hp : invScale ch ≠ 0 := by cases ch <;> norm_num [invScale]
  rw [show coefX ch x y z * invScale ch * (262144/√g) =
    coefX ch x y z * (1/√g) * 262144 * invScale ch by ring, mul_div_mul_right _ _ hp]
  ring

theorem coeff_eq (ch : Bool) (hx : frame x) (hy : frame y) (hz : frame z)
    (u v w : ℝ) :
    speed (top ch x y z) (bottom ch x y) (dN ch x y u v w) (dV ch x y u v) =
      diffX ch x y z (1/√(gap0 ch x y z)) * u + diffX ch y x z (1/√(gap0 ch x y z)) * v +
        (0-1/√(gap0 ch x y z))*w := by
  have sq : 0 < √(gap0 ch x y z) :=
    Real.sqrt_pos.mpr ((by norm_num : (0:ℝ)<4/25).trans_le (margin ch hx hy hz))
  have h (a : ℝ) (ha : frame a) : 0 < 1 - a^2 := by
    have lo : -1 < a := by linarith only [ha.1]
    have hi : a < 1 := by linarith only [ha.2]
    nlinarith only [mul_pos (sub_pos.mpr hi) (sub_pos.mpr lo)]
  have ax : 0 < 1-x := by linarith only [hx.2]
  have ay : 0 < 1-y := by linarith only [hy.2]
  have sx := h x hx
  have sy := h y hy
  unfold speed
  rw [← show gap0 ch x y z = bottom ch x y - top ch x y z ^ 2 from rfl]
  cases ch <;> simp only [top,bottom,diam,coefX,diffX,dN,dV,Bool.false_eq_true,if_false,if_true] <;>
    field_simp <;> ring
end
end Box725
#print axioms Box725.coeff_eq
#print axioms Box725.rad_ok


namespace Box725
open Real Anchor725 Thomson.Graph18.Joined.Envelope725 Thomson.Graph18.FaceMVT Set
set_option maxHeartbeats 4600000
set_option maxRecDepth 18000
set_option Elab.async true
noncomputable section
variable {b : B} {i j u r : I} {a : A} {x y z t : ℝ}
theorem basic (hv : valid i = true) (ha : i.has (x*262144)) : frame x := by
  unfold valid q at hv
  obtain ⟨l,h⟩ := of_decide_eq_true hv
  have lo : (-225:ℝ)*262144 ≤ 1000*i.l := by exact_mod_cast l
  have hi : (1000:ℝ)*i.h ≤ 567*262144 := by exact_mod_cast h
  unfold frame
  constructor <;> linarith only [lo,hi,ha.1,ha.2]
theorem center (h : i.has x) : i.has (coord (cut i)*262144) := by
  have p : i.l ≤ i.h := by exact_mod_cast h.1.trans h.2
  have a : i.l ≤ cut i ∧ cut i ≤ i.h := by unfold cut;omega
  rw [coord,div_mul_cancel₀ _ (by norm_num : (262144:ℝ) ≠ 0)]
  exact ⟨by exact_mod_cast a.1,by exact_mod_cast a.2⟩
theorem seg (hx : i.has (x*262144)) (hy : i.has (y*262144)) (ht : t ∈ Icc (0:ℝ) 1) :
    i.has (path x y t * 262144) := by
  have z := sub_nonneg.mpr ht.2
  unfold I.has path
  constructor
  · linarith only [mul_nonneg z (sub_nonneg.mpr hx.1), mul_nonneg ht.1 (sub_nonneg.mpr hy.1)]
  · linarith only [mul_nonneg z (sub_nonneg.mpr hx.2), mul_nonneg ht.1 (sub_nonneg.mpr hy.2)]
theorem term_ok {f h : ℝ} (c : ℤ) (hf : u.has (f*262144)) (hh : j.has h) (hx : i.has (x*262144)) :
    (term u j i c).has (f*(x-coord c)*2^144 - h*(x*262144-c)) := by
  apply I.eq (times_ok (minus_ok (byNat_ok (2^108) hf) hh) (minus_ok hx (scalar_ok c)))
  norm_num [coord];ring
theorem total_ok (hx : b.x.has (x*262144)) (hy : b.y.has (y*262144)) (hz : b.z.has (z*262144))
    (hx' : b.x.has (coord a.x * 262144)) (hy' : b.y.has (coord a.y * 262144))
    (hz' : b.z.has (coord a.z * 262144))
    (vx : valid b.x = true) (vy : valid b.y = true) (vz : valid b.z = true)
    (hr : rtest r (rad (a.mode == 2) b) = true)
    (dx : 0 < (den (a.mode == 2) b.x).l) (dy : 0 < (den (a.mode == 2) b.y).l)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (total a b r).has ((slope a x y z t - (quartic a.poly x y z - val0 a))*2^144) := by
  have u := seg hx' hx ht
  have v := seg hy' hy ht
  have w := seg hz' hz ht
  let ch := a.mode == 2
  let g := gap0 ch (path (coord a.x) x t) (path (coord a.y) y t) (path (coord a.z) z t)
  have hg : 0 < g := (by norm_num : (0:ℝ)<4/25).trans_le (margin ch (basic vx u) (basic vy v) (basic vz w))
  have hh := inv_ok hr hg (rad_ok (b:=b) ch u v w)
  have xx := gx_ok ch u v w hh dx
  have yy := gx_ok ch v u w hh dy
  have zz : (minus (scalar 0) r).has ((0-1/√g)*262144) := by
    apply I.eq (minus_ok (scalar_ok 0) hh)
    push_cast;ring
  apply I.eq (plus_ok (plus_ok
    (term_ok a.x xx (m0_ok (b:=b) a hx hy hz) hx)
    (term_ok a.y yy (m1_ok (b:=b) a hx hy hz) hy))
    (term_ok a.z zz (m2_ok (b:=b) a hx hy hz) hz))
  have poly := polynomial a (x*262144) (y*262144) (z*262144)
  simp only [mul_div_cancel_right₀ _ (by norm_num : (262144:ℝ) ≠ 0)] at poly
  rw [sub_mul (slope a x y z t),poly]
  dsimp only [Thomson.Graph18.Joined.Envelope725.slope, alongN, alongV]
  rw [coeff_eq (a.mode == 2) (basic vx u) (basic vy v) (basic vz w)]
  try dsimp only [g,ch]
  ring

theorem paid_lower {j : I} (h : 0 ≤ credit a + U * (if a.mode = 1 then -j.h else j.l))
    (hi : j.has (x*2^144)) : -amount a ≤ signOf a * x := by
  unfold amount signOf
  by_cases ha : a.mode = 1
  · simp only [ha,if_true,U] at h ⊢
    have hh : (0:ℝ) ≤ (credit a:ℝ) + 10000000 * (-(j.h:ℝ)) := by exact_mod_cast h
    linarith only [hh,hi.2]
  · simp only [ha,if_false,U] at h ⊢
    have hh : (0:ℝ) ≤ (credit a:ℝ) + 10000000 * (j.l:ℝ) := by exact_mod_cast h
    linarith only [hh,hi.1]

theorem paid (h : pay a b r = true)
    (vx : valid b.x = true) (vy : valid b.y = true) (vz : valid b.z = true)
    (hx : b.x.has (x*262144)) (hy : b.y.has (y*262144)) (hz : b.z.has (z*262144))
    (hx' : b.x.has (coord a.x * 262144)) (hy' : b.y.has (coord a.y * 262144))
    (hz' : b.z.has (coord a.z * 262144)) : 0 ≤ Delta a x y z := by
  simp only [pay,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hr⟩,dx,dy⟩,hc⟩ := h
  apply change_path ha (basic vx hx) (basic vy hy) (basic vz hz) (basic vx hx') (basic vy hy') (basic vz hz')
    0 (fun _ => 0)
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have hc' := paid_lower (a:=a) (j:=total a b r) hc (total_ok hx hy hz hx' hy' hz' vx vy vz hr dx dy ht')
  simpa only [rateB,model,quartic0,sub_sub_sub_cancel_right] using hc'

theorem subdiv (hv : valid i = true) (hi : i.has x) :
    (valid (halfL i) = true ∧ (halfL i).has x) ∨ (valid (halfH i) = true ∧ (halfH i).has x) := by
  have p : i.l ≤ i.h := by exact_mod_cast hi.1.trans hi.2
  simp only [valid,halfL,halfH,q,decide_eq_true_eq] at hv ⊢
  rcases le_total x (cut i : ℝ) with l|r
  · exact .inl ⟨by unfold cut; omega, hi.1,l⟩
  · exact .inr ⟨by unfold cut; omega, r,hi.2⟩

def feasible (x y z : ℝ) := (lowh:ℝ)*gap0 true x y z ≤ gap0 false x y z * (D:ℝ)
theorem covered {tr : T} (h : cover a b tr = true)
    (vx : valid b.x = true) (vy : valid b.y = true) (vz : valid b.z = true)
    (hx : b.x.has (x*262144)) (hy : b.y.has (y*262144)) (hz : b.z.has (z*262144))
    (hf : feasible x y z) : 0 ≤ Delta a x y z := by
  induction tr generalizing b with
  | empty =>
    have e := of_decide_eq_true (show decide ((rad false b).h * D < lowh * (rad true b).l) = true by
      exact h)
    have et : ((rad false b).h:ℝ)*D < (lowh:ℝ)*(rad true b).l := by exact_mod_cast e
    have p := (rad_ok (b:=b) false hx hy hz).2
    have q0 := (rad_ok (b:=b) true hx hy hz).1
    unfold feasible at hf
    unfold D lowh at hf et
    push_cast at hf et
    exfalso
    linarith only [et,p,q0,hf]
  | tip k l u =>
    exact paid (a:=mid a b k) (r:=⟨l,u⟩) h vx vy vz hx hy hz (center hx) (center hy) (center hz)
  | x l r hl hr =>
    rw [cover,Bool.and_eq_true] at h
    rcases subdiv vx hx with ⟨v,q⟩|⟨v,q⟩
    · exact hl (b:={b with x:=halfL b.x}) h.1 v vy vz q hy hz
    · exact hr (b:={b with x:=halfH b.x}) h.2 v vy vz q hy hz
  | y l r hl hr =>
    rw [cover,Bool.and_eq_true] at h
    rcases subdiv vy hy with ⟨v,q⟩|⟨v,q⟩
    · exact hl (b:={b with y:=halfL b.y}) h.1 vx v vz hx q hz
    · exact hr (b:={b with y:=halfH b.y}) h.2 vx v vz hx q hz
  | z l r hl hr =>
    rw [cover,Bool.and_eq_true] at h
    rcases subdiv vz hz with ⟨v,q⟩|⟨v,q⟩
    · exact hl (b:={b with z:=halfL b.z}) h.1 vx vy v hx hy q
    · exact hr (b:={b with z:=halfH b.z}) h.2 vx vy v hx hy q

theorem sound {tr : T} (h : run a b tr = true)
    (hx : b.x.has (x*262144)) (hy : b.y.has (y*262144)) (hz : b.z.has (z*262144))
    (hf : feasible x y z) : 0 ≤ Delta a x y z := by
  simp only [run, Bool.and_eq_true] at h
  exact covered h.2 h.1.1.1 h.1.1.2 h.1.2 hx hy hz hf
end
end Box725
#print axioms Box725.sound

namespace BoxFirst537
open Box725 Thomson.Graph18.Joined.Envelope725
noncomputable section
theorem subregion {x y z : ℝ}
    (hx : domain.x.has (x*262144)) (hy : domain.y.has (y*262144))
    (hz : domain.z.has (z*262144)) (hf : feasible x y z) :
    0 ≤ Delta row x y z := Box725.sound interval hx hy hz hf
end
end BoxFirst537
#print axioms BoxFirst537.subregion
