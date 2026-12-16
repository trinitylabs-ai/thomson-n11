import BatchJetD
import BatchPairIdealDone

-- SolidChart

/-! Six dot coordinates in order AB, AC, AD, BC, BD, CD. No denominators
depend on these products, so the formula includes coincident sites. -/
namespace Thomson.Solid.Jet
open Finset Thomson.PairModel
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
structure Six where
  u : ℝ
  p : ℝ
  q : ℝ
  r : ℝ
  s : ℝ
  v : ℝ

def six (a b c d : R3) : Six :=
  ⟨dot3 a b,dot3 a c,dot3 a d,dot3 b c,dot3 b d,dot3 c d⟩

def Six.cross (z : Six) (x y : ℝ) :=
  x*y*z.p + x*z.q + y*z.r + z.s
def length (x u : ℝ) := x^2 + 1 + 2*x*u
def Six.nn (z : Six) := z.p*z.s - z.q*z.r

def det (a b c d e f g h i : ℝ) :=
  a*(e*i - f*h) - b*(d*i - f*g) + c*(d*h - e*g)
def Six.dd (z : Six) (x y : ℝ) :=
  x*y*det 1 z.p z.q z.u z.r z.s z.p 1 z.v +
  y*det z.u z.p z.q 1 z.r z.s z.r 1 z.v +
  x*det 1 z.p z.q z.u z.r z.s z.q z.v 1 +
    det z.u z.p z.q 1 z.r z.s z.s z.v 1

def Six.part (z : Six) (o : Bool) (m : ℕ) (x y : ℝ) :=
  if o then (m:ℝ) * (z.cross x y)^(m-1) * z.nn +
    (m:ℝ) * (m-1:ℕ) * (z.cross x y)^(m-2) * z.dd x y
  else (z.cross x y)^m

def Six.op (z : Six) (o : Bool) (l : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ range (l/2+1), signK k * coeffMag l k *
    (z.part o (l-2*k) x y * length x z.u^k * length y z.v^k)

theorem dots {a b c d : R3}
    (ha : dot3 a a = 1) (hb : dot3 b b = 1)
    (hc : dot3 c c = 1) (hd : dot3 d d = 1)
    (o : Bool) (l : ℕ) (x y : ℝ) :
    reduced o l (combination x 1 a b) (normal a b) (combination y 1 c d) (normal c d) =
    (six a b c d).op o l x y := by
  have hdd : dot3 (normal a b) (combination y 1 c d) *
      dot3 (combination x 1 a b) (normal c d) = (six a b c d).dd x y := by
    rw [volume_terms]
    simp only [Six.dd,detDots,det,six,ha,hb,hc,hd,dot_rev b a,dot_rev c a,dot_rev d a,
      dot_rev c b,dot_rev d b,dot_rev d c,mul_one,one_mul]
  have hxy : dot3 (combination x 1 a b) (combination y 1 c d) =
      (six a b c d).cross x y := by rw [combination_dot];simp [Six.cross,six]
  have hxx := combination_norm x 1 a b ha hb
  have hyy := combination_norm y 1 c d hc hd
  unfold reduced Six.op
  refine sum_congr rfl fun k _ => ?_
  cases o <;> simp only [normalPart,head,both,if_true,Bool.false_eq_true,if_false,
    hdd,hxy,hxx,hyy,normals,Six.part,Six.nn,length,six,one_pow,mul_one,one_mul]

def edgeQuad (p : Configuration 11) (i j k l : Site) :=
  six (points p i) (points p j) (points p k) (points p l)

def foldPair (o : Bool) (l : ℕ) (w : ℝ → ℕ → ℝ) (z : Six) :=
  ∑ i ∈ range 17, ∑ j ∈ range 17, w z.u i *
    z.op o l (Filter.point i) (Filter.point j) * w z.v j

def physical (p : Configuration 11) (f : Six → ℝ) :=
  ∑ x ∈ duo, ∑ y ∈ duo, f (edgeQuad p x.1 x.2 y.1 y.2)

theorem full_price {l : ℕ} (hl : l ≤ 16) (o : Bool)
    {p : Configuration 11} (hs : OnUnitSphere p) (w : ℝ → ℕ → ℝ) :
    0 ≤ physical p (foldPair o l w) := by
  have hu : ∀ i, dot3 (points p i) (points p i) = 1 := by
    intro i
    rw [dot_points]
    simpa only [dt,dot,← sq] using hs i
  have h := strip_psd hl o p (fun i => w (dot3 (points p i.1.1) (points p i.1.2)) i.2)
  apply le_trans h
  apply le_of_eq
  simp only [whereAt,sum_product,physical]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  unfold foldPair
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [strip,dots (hu _) (hu _) (hu _) (hu _),edgeQuad,six]
end
end Thomson.Solid.Jet
#print axioms Thomson.Solid.Jet.full_price

-- SolidOrbit
namespace Thomson.Solid.Jet
open Finset Thomson.PairModel Thomson.Radix.Ideal
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200

def mon (t : Powers) (z : Six) := ev t (z.u,z.p,z.q,z.r,z.s,z.v)

theorem orbit_add {n : ℕ} (f g : Inj n → ℝ) :
    orbit (fun u => f u + g u) = orbit f + orbit g := by
  rw [orbit,orbit,orbit,sum_add_distrib,add_div]

def avg3 (p : Configuration 11) (r s t : ℕ) :=
  orbit (fun x : Inj 3 => dt p (x 0,x 1)^r * dt p (x 0,x 2)^s * dt p (x 1,x 2)^t)
def avg2 (p : Configuration 11) (r : ℕ) :=
  orbit (fun x : Inj 2 => dt p (x 0,x 1)^r)

theorem up3 (p : Configuration 11) (r s t : ℕ) :
    avg3 p r s t = avg p (0,0,0,r,s,t) := by
  unfold avg3 avg
  rw [← orbit_tail (by decide : 3 < 11)]
  apply congrArg orbit
  funext x
  simp only [ev,angles,pow_zero,one_mul]
  rfl

theorem up2 (p : Configuration 11) (r : ℕ) :
    avg2 p r = avg p (0,0,0,0,0,r) := by
  rw [← up3]
  unfold avg2 avg3
  rw [← orbit_tail (by decide : 2 < 11)]
  apply congrArg orbit
  funext x
  simp only [pow_zero,one_mul]
  rfl

def map4 (p : Configuration 11) (t : Powers) :=
  fun i j k l => mon t (edgeQuad p i j k l)

theorem fold4 (p : Configuration 11) (t : Powers) :
    orbit (fun x : Inj 4 => orient (map4 p t) (x 0) (x 1) (x 2) (x 3)) =
      4 * avg p t := by
  obtain ⟨a,b,c,d,e,f⟩ := t
  have swap1 (i j k l : Site) :
      map4 p (a,b,c,d,e,f) j i k l = map4 p (a,d,e,b,c,f) i j k l := by
    simp only [map4,mon,edgeQuad,six,ev,dot_rev (points p j) (points p i)]
    ring
  have swap2 (h i j k l m : ℕ) (x y z t : Site) :
      map4 p (h,i,j,k,l,m) x y t z = map4 p (h,j,i,l,k,m) x y z t := by
    simp only [map4,mon,edgeQuad,six,ev,dot_rev (points p t) (points p z)]
    ring
  have g (v : Powers) :
      orbit (fun x : Inj 4 => map4 p v (x 0) (x 1) (x 2) (x 3)) = avg p v := by
    simp only [map4,mon,edgeQuad,six,avg,angles,dot_points]
  have key (x : Inj 4) : orient (map4 p (a,b,c,d,e,f)) (x 0) (x 1) (x 2) (x 3) =
      map4 p (a,b,c,d,e,f) (x 0) (x 1) (x 2) (x 3) +
      map4 p (a,c,b,e,d,f) (x 0) (x 1) (x 2) (x 3) +
      (map4 p (a,d,e,b,c,f) (x 0) (x 1) (x 2) (x 3) +
      map4 p (a,e,d,c,b,f) (x 0) (x 1) (x 2) (x 3)) := by
    unfold orient
    rw [swap1 (x 0) (x 1) (x 2) (x 3),swap1 (x 0) (x 1) (x 3) (x 2),
      swap2 _ _ _ _ _ _ _ _ (x 2) (x 3),swap2 _ _ _ _ _ _ _ _ (x 2) (x 3)]
  simp_rw [key,orbit_add,g]
  rw [third_rotate p a b c d e f,third_rotate p a d e b c f,first_rotate]
  ring

theorem fold3 (p : Configuration 11) (hs : OnUnitSphere p) (a b c d e f : ℕ) :
    orbit (fun x : Inj 3 => orient (map4 p (a,b,c,d,e,f)) (x 0) (x 1) (x 1) (x 2)) =
      avg3 p (a+b) c (e+f) + avg3 p (a+c) b (d+f) +
      (avg3 p (a+d) e (c+f) + avg3 p (a+e) d (b+f)) := by
  have one (i : Site) : dt p (i,i) = 1 := by simpa only [dt,dot,← sq] using hs i
  unfold avg3
  simp only [← orbit_add]
  apply congrArg orbit
  funext x
  have rev (i j : Site) : dt p (i,j) = dt p (j,i) := dot_comm _ _
  simp only [orient,map4,mon,ev,edgeQuad,six,dot_points,one,rev (x 1) (x 0),rev (x 2) (x 1),
    one_pow,pow_add]
  ring

theorem fold2 (p : Configuration 11) (hs : OnUnitSphere p) (a b c d e f : ℕ) :
    orbit (fun x : Inj 2 => orient (map4 p (a,b,c,d,e,f)) (x 0) (x 1) (x 0) (x 1)) =
      (avg2 p (a+c+d+f) + avg2 p (a+b+e+f)) +
      (avg2 p (a+b+e+f) + avg2 p (a+c+d+f)) := by
  have one (i : Site) : dt p (i,i) = 1 := by simpa only [dt,dot,← sq] using hs i
  unfold avg2
  simp only [← orbit_add]
  apply congrArg orbit
  funext x
  have rev (i j : Site) : dt p (i,j) = dt p (j,i) := dot_comm _ _
  simp only [orient,map4,mon,ev,edgeQuad,six,dot_points,one,rev (x 1) (x 0),one_pow,pow_add]
  ring

theorem folded (p : Configuration 11) (hs : OnUnitSphere p) (a b c d e f : ℕ) :
    physical p (mon (a,b,c,d,e,f)) =
      110 * (avg2 p (a+c+d+f) + avg2 p (a+b+e+f)) +
      990 * (avg3 p (a+b) c (e+f) + avg3 p (a+c) b (d+f) +
      (avg3 p (a+d) e (c+f) + avg3 p (a+e) d (b+f))) +
      7920 * avg p (a,b,c,d,e,f) := by
  apply (ordered (map4 p (a,b,c,d,e,f))).trans
  rw [fold2 p hs,fold3 p hs,fold4]
  ring
end
end Thomson.Solid.Jet
#print axioms Thomson.Solid.Jet.folded
