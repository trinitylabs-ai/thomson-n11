import PolarRatio
import PolarDet

/- Unchanged angular witnesses and bank supports. A common inverse square
   root and three rational controls replace separate interval quotients. -/
namespace Thomson.Graph18.Joined.Polar
open Thomson.Graph18.Fixed Thomson.Graph18.FaceMVT Real Set
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000

def divRoot (X Y Z : I) : I := inv (Fast.rootF (band X Y Z))
def adjust (m : ℤ) (h X Y Z : I) : I :=
  if m = 0 then nt 0 else
    fac (2*m) (add (mul (sub Y h) (sub Z h)) (mul (sub (nt 1) h) (sub h X)))
def charge (U V W m i j k : ℤ) (h : I) : ℤ :=
  U*i+V*j+W*k + if m = 0 then 0 else (fac m (shift h (QPt i) (QPt j) (QPt k))).a
def bound (a b c u m : ℤ) (H X Y Z R : I) : I :=
  add (add (nt u) (mul (sub (ratio b c X Y Z) (nt a)) R)) (adjust m H X Y Z)
def fee (a b c u m : ℤ) (H X Y Z R : I) (i : ℤ) : ℤ :=
  (mul (bound a b c u m H X Y Z R) (sub X (QPt i))).a

variable {X Y Z H R : I} {x y z h : ℝ} {p : Price}

private theorem times_ok (k : ℤ) (hy : Y.ok y) : (fac k Y).ok (k*y) := by
  unfold I.ok Inside fac
  simp only [Int.cast_min,Int.cast_max,Int.cast_mul,mul_assoc]
  exact span (u:=(k:ℝ)) hy

theorem adjust_ok (m : ℤ) (hh : H.ok h) (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z) :
    (adjust m H X Y Z).ok ((m:ℝ)*(2*((y-h)*(z-h)+(1-h)*(h-x)))) := by
  unfold adjust
  split
  · rename_i hm; subst m; simpa using nt_ok 0
  · have t := times_ok (2*m) (add_ok (mul_ok (sub_ok hy hh) (sub_ok hz hh))
      (mul_ok (sub_ok one_ok hh) (sub_ok hh hx)))
    rw [Int.cast_mul,Int.cast_ofNat,mul_comm (2:ℝ),mul_assoc] at t
    exact t

theorem charge_ok (p : Price) (m i j k : ℤ) :
    atQ (charge p.u p.v p.w m i j k p.H) ≤
      (p.u:ℝ)*atQ i + (p.v:ℝ)*atQ j + (p.w:ℝ)*atQ k +
      (m:ℝ)*shifted p.h (atQ i) (atQ j) (atQ k) := by
  have t := lower (times_ok m (shift_ok (height_ok p) (pt_ok i) (pt_ok j) (pt_ok k)))
  unfold charge
  split
  · rename_i hm; subst m; simp only [atQ,Int.cast_add,Int.cast_mul,Int.cast_zero]; apply le_of_eq; ring
  · apply le_trans _ (add_le_add (le_refl _) t)
    simp only [atQ,Int.cast_add,Int.cast_mul]
    apply le_of_eq
    ring

theorem inverse_ok (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z) (py : 0 < 1-y^2)
    (hd : 0 < (band X Y Z).a) (hr : 0 < (Fast.rootF (band X Y Z)).a) :
    0 < gram x y z ∧ (divRoot X Y Z).ok ((√(gram x y z))⁻¹) := by
  have b := band_ok hx hy hz py
  have e : Fast.rootF (band X Y Z) = root (band X Y Z) := by
    simp only [Fast.rootF,root,Fast.fast_eq]
  unfold divRoot
  rw [e] at hr ⊢
  exact ⟨pos b hd, inv_ok (root_ok b hd) hr⟩

theorem fee_ok (a b c u m : ℤ) (hh : H.ok h) (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z)
    (hv : valid X = true) (hr : R.ok ((√(gram x y z))⁻¹)) {x' : ℝ}
    (hx' : X.ok x') (i : ℤ) :
    atQ (fee a b c u m H X Y Z R i) ≤ slopeX a b c u h m x y z * (x'-atQ i) := by
  obtain ⟨pp,qq⟩ := ratio_ok b c hx hy hz hv
  have eq : slopeX a b c u h m x y z =
      (u:ℝ) + ((((b:ℝ)*(z-x*y)+(c:ℝ)*(y-x*z))/(1-x^2) - a) * (√(gram x y z))⁻¹) +
        (m:ℝ)*(2*((y-h)*(z-h)+(1-h)*(h-x))) := by
    unfold slopeX
    rw [div_mul_eq_div_div,div_eq_mul_inv _ (√_)]
    have v : (-(a:ℝ)*(1-x^2)+(b:ℝ)*(z-x*y)+(c:ℝ)*(y-x*z))/(1-x^2) =
        ((b:ℝ)*(z-x*y)+(c:ℝ)*(y-x*z))/(1-x^2) - a := by
      field_simp
      ring
    rw [v]
  rw [eq]
  exact lower (mul_ok (add_ok (add_ok (nt_ok u) (mul_ok (sub_ok qq (nt_ok a)) hr))
    (adjust_ok m hh hx hy hz)) (sub_ok hx' (pt_ok i)))

def test (p : Price) (X Y Z : I) (m i j k : ℤ) (s t r : ℕ) : Bool :=
  let R := divRoot X Y Z
  decide (X.a ≤ i ∧ i ≤ X.b) && decide (Y.a ≤ j ∧ j ≤ Y.b) && decide (Z.a ≤ k ∧ k ≤ Z.b) &&
  decide (if p.rim then 0 ≤ m else m ≤ 0) &&
  valid X && valid Y && valid Z &&
  decide (0 < (band X Y Z).a ∧ 0 < (Fast.rootF (band X Y Z)).a) &&
  Fine.angleCheck p.a i j k s && Fine.angleCheck p.b j i k t && Fine.angleCheck p.c k i j r &&
  decide (p.need*Q ≤ (Fine.base p.a s).a + (Fine.base p.b t).a + (Fine.base p.c r).a +
      charge p.u p.v p.w m i j k p.H +
      fee p.a p.b p.c p.u m p.H X Y Z R i +
      fee p.b p.a p.c p.v m p.H Y X Z R j +
      fee p.c p.a p.b p.w m p.H Z X Y R k)
private theorem num_pay {n a b c d e f g : ℤ} (h : n*Q ≤ a+b+c+d+e+f+g) :
    (n:ℝ) ≤ atQ a+atQ b+atQ c+atQ d+atQ e+atQ f+atQ g := by
  unfold atQ
  simp only [←add_div]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^72)).mpr
  rw [←qeq]
  exact_mod_cast h

theorem price_ok (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z) (hp : p.ok x y z)
    {m i j k : ℤ} {s t r : ℕ} (hv : test p X Y Z m i j k s t r = true) : p.claim x y z := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi,hj⟩,hk⟩,hm⟩,rx⟩,ry⟩,rz⟩,hd⟩,hs⟩,ht⟩,hr⟩,ha⟩ := hv
  have hx0 : X.ok (atQ i) := base_ok hi
  have hy0 : Y.ok (atQ j) := base_ok hj
  have hz0 : Z.ok (atQ k) := base_ok hk
  have ha1 := Fine.base_lower (a:=p.a) (k:=s) (pt_ok i) (pt_ok j) (pt_ok k) hs
  have ha2 := Fine.base_lower (a:=p.b) (k:=t) (pt_ok j) (pt_ok i) (pt_ok k) ht
  have ha3 := Fine.base_lower (a:=p.c) (k:=r) (pt_ok k) (pt_ok i) (pt_ok j) hr
  have center := add_le_add (add_le_add (add_le_add ha1 ha2) ha3) (charge_ok p m i j k)
  simp only [←add_assoc] at center
  apply expose hp hm
  refine (num_pay ha).trans ((add_le_add (add_le_add (add_le_add center (le_refl _)) (le_refl _)) (le_refl _)).trans ?_)
  apply price_mvt
  · intro a h
    have sx := segment hx0 hx h
    have sy := segment hy0 hy h
    have sz := segment hz0 hz h
    have py := (ratio_ok 0 0 sy sx sz ry).1
    exact ⟨(ratio_ok 0 0 sx sy sz rx).1, py, (ratio_ok 0 0 sz sx sy rz).1,
      (inverse_ok sx sy sz py hd.1 hd.2).1⟩
  · intro a h
    have sx := segment hx0 hx h
    have sy := segment hy0 hy h
    have sz := segment hz0 hz h
    have py := (ratio_ok 0 0 sy sx sz ry).1
    have t0 := (inverse_ok sx sy sz py hd.1 hd.2).2
    have t1 := t0
    have t2 := t0
    rw [swap] at t1
    rw [←rot] at t2
    exact ⟨fee_ok _ _ _ _ _ (height_ok p) sx sy sz rx t0 hx i,
      fee_ok _ _ _ _ _ (height_ok p) sy sx sz ry t1 hy j,
      fee_ok _ _ _ _ _ (height_ok p) sz sx sy rz t2 hz k⟩

open Thomson.Price13.Poly
def replay (q : Price) (X Y Z : I) (a b c : Bank) : Trace → Bool
  | .cut => decide ((shift q.H X Y Z).b < 0)
  | .pay m i j k s t r =>
    match a.item,b.item,c.item with
    | some u,some v,some w => test (adjusted q u v w) X Y Z m i j k s t r
    | _,_,_ => false
  | .x u v => replay q (lo X) Y Z a.l b c u && replay q (hi X) Y Z a.r b c v
  | .y u v => replay q X (lo Y) Z a b.l c u && replay q X (hi Y) Z a b.r c v
  | .z u v => replay q X Y (lo Z) a b c.l u && replay q X Y (hi Z) a b c.r v

theorem replay_ok {q : Price} {X Y Z : I} {x y z : ℝ} {p r s : P} {a b c : Bank}
    (t : Trace) (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z)
    (hp : 0 ≤ shifted q.h x y z) (hn : q.rim = false)
    (va : Bank.valid p X a = true) (vb : Bank.valid r Y b = true)
    (vc : Bank.valid s Z c = true) (ok : replay q X Y Z a b c t = true) :
    supports q p r s x y z := by
  induction t generalizing X Y Z a b c with
  | cut =>
    have dh := shift_ok (height_ok q) hx hy hz
    rw [replay,decide_eq_true_eq] at ok
    have bad : (((shift q.H X Y Z).b:ℤ):ℝ) < 0 := by exact_mod_cast ok
    exact (not_lt_of_ge (mul_nonneg hp (by positivity : (0:ℝ) ≤ 2^72)) (dh.2.trans_lt bad)).elim
  | pay m i j k l n f =>
    rw [replay] at ok
    cases ea : a.item with
    | none => simp [ea] at ok
    | some u =>
      cases eb : b.item with
      | none => simp [ea,eb] at ok
      | some v =>
        cases ec : c.item with
        | none => simp [ea,eb,ec] at ok
        | some w =>
          simp only [ea,eb,ec] at ok
          have hh : (adjusted q u v w).ok x y z := by
            change q.ok x y z
            simpa only [Price.ok,hn,Bool.false_eq_true,if_false] using hp
          have pay := price_ok hx hy hz hh ok
          simp only [Price.claim,adjusted,Int.cast_sub,Int.cast_add] at pay
          unfold supports
          linarith only [pay,item_ok va ea hx,item_ok vb eb hy,item_ok vc ec hz]
  | x _ _ ih jh =>
    rw [replay,Bool.and_eq_true] at ok
    exact (halves hx).elim
      (fun h => ih h hy hz (subbank va).2.1 vb vc ok.1)
      (fun h => jh h hy hz (subbank va).2.2 vb vc ok.2)
  | y _ _ ih jh =>
    rw [replay,Bool.and_eq_true] at ok
    exact (halves hy).elim
      (fun h => ih hx h hz va (subbank vb).2.1 vc ok.1)
      (fun h => jh hx h hz va (subbank vb).2.2 vc ok.2)
  | z _ _ ih jh =>
    rw [replay,Bool.and_eq_true] at ok
    exact (halves hz).elim
      (fun h => ih hx hy h va vb (subbank vc).2.1 ok.1)
      (fun h => jh hx hy h va vb (subbank vc).2.2 ok.2)
open Thomson.Graph18.EdgePrice Thomson.Price13.Poly
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13
open Thomson.Graph18.Fixed
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

private theorem vertex (p : Configuration 11) (i a b : Idx) :
    θ (dot (p a) (p b)) (dot (p i) (p b)) (dot (p i) (p a)) = ang p i a b := by
  unfold θ ang cosGap
  rw [mul_comm (dot (p i) (p b)) (dot (p i) (p a)),
      mul_comm (√(1-dot (p i) (p b)^2)) (√(1-dot (p i) (p a)^2))]

/-- A single checked trace can be applied to any number of physical
triangles, with freely permuted vertex indices and any physical chart. -/
theorem face {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {i j k : Idx} (e : tri fs i j k) {q : Price} {w : Trace} {a b c : I}
    {A B C : Bank} {u v r : P}
    (he : replay q a b c A B C w = true) (hq : q.rim = false)
    (va : Bank.valid u a A = true) (vb : Bank.valid v b B = true) (vc : Bank.valid r c C = true)
    (hx : Bounds a (dot (p j) (p k))) (hy : Bounds b (dot (p i) (p k)))
    (hz : Bounds c (dot (p i) (p j))) :
    (q.need : ℝ) ≤ (q.a:ℝ)*ang p i j k + (q.b:ℝ)*ang p j i k + (q.c:ℝ)*ang p k i j +
      (q.u:ℝ)*dot (p j) (p k) + (q.v:ℝ)*dot (p i) (p k) + (q.w:ℝ)*dot (p i) (p j) +
      cutPay u (dot (p j) (p k)) + cutPay v (dot (p i) (p k)) + cutPay r (dot (p i) (p j)) := by
  obtain ⟨ij,ik,jk,-⟩ := e.info hp
  obtain ⟨t,ht,hi,hj,hk,-⟩ := e
  obtain ⟨l,hg⟩ := face_bounds hp ht hi hj hk
  have H : 0 ≤ shifted h18 (dot (p j) (p k)) (dot (p i) (p k)) (dot (p i) (p j)) := by
    unfold shifted at hg ⊢
    linear_combination hg
  have h := replay_ok w (q:=q) (X:=a) (Y:=b) (Z:=c)
    (x:=dot (p j) (p k)) (y:=dot (p i) (p k)) (z:=dot (p i) (p j))
    (axis (face_bounds hp ht hj hk hi).1 jk.2 hx)
    (axis (face_bounds hp ht hi hk hj).1 ik.2 hy) (axis l ij.2 hz)
    (by simpa [Price.h,hq] using H) hq va vb vc he
  have hj' := vertex p j i k
  have hk' := vertex p k i j
  rw [dot_comm' (p j) (p i)] at hj'
  rw [dot_comm' (p k) (p j),dot_comm' (p k) (p i)] at hk'
  unfold supports at h
  rw [vertex p i j k,hj',hk'] at h
  exact h

end Thomson.Graph18.Joined.Polar
#print axioms Thomson.Graph18.Joined.Polar.face
