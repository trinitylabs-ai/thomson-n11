import BatchPairSolid

-- SolidJet
/-! Exact coefficients in the two normal variables.
A weight with moments 0 outside indices 0 and 1 acts as a two-component jet.
No differentiability assumptions and no numerical interpolation oracle. -/
namespace Thomson.Solid.Jet
open Finset Filter
noncomputable section
set_option maxHeartbeats 1800000
def tag (a b : ℝ) (i : ℕ) : ℝ := if i = 0 then a else if i = 1 then b else 0
def mass (w : ℕ → ℝ) (f : ℝ → ℝ) := ∑ i ∈ range 17, w i * f (point i)
def Fit (n : ℕ) (w : ℕ → ℝ) (u v : ℝ) :=
  ∀ j ≤ n, mass w (fun x => x^j) = tag u v j
def Has (n : ℕ) (f : ℝ → ℝ) (a b : ℝ) :=
  ∀ (w : ℕ → ℝ) (u v : ℝ), Fit n w u v → mass w f = u*a + v*b
variable {n m : ℕ} {f g : ℝ → ℝ} {a b c d u v : ℝ} {w : ℕ → ℝ}
theorem Fit.shrink (h : Fit n w u v) (hm : m ≤ n) : Fit m w u v :=
  fun j hj => h j (hj.trans hm)
theorem Has.weaken (h : Has n f a b) (hm : n ≤ m) : Has m f a b :=
  fun t s r e => h t s r (e.shrink hm)
theorem con (x : ℝ) : Has 0 (fun _ => x) x 0 := by
  intro w u v h
  have hr := h 0 le_rfl
  simp only [mass,tag,pow_zero,mul_one,if_true] at hr
  simp [mass,← sum_mul,hr]
theorem var : Has 1 (fun x => x) 0 1 := by
  intro w u v h
  simpa [tag] using h 1 le_rfl
theorem Has.add (p : Has n f a b) (q : Has m g c d) :
    Has (max n m) (fun x => f x + g x) (a+c) (b+d) := by
  intro w u v h
  have hr : mass w (fun x => f x + g x) = mass w f + mass w g := by
    simp only [mass,mul_add,sum_add_distrib]
  rw [hr,p w u v (h.shrink (le_max_left _ _)),q w u v (h.shrink (le_max_right _ _))]
  ring
theorem Fit.shift (h : Fit (n+m) w u v) {j : ℕ} (hj : j ≤ m) :
    Fit n (fun i => w i * point i ^ j) (tag u v j) (tag u v (j+1)) := by
  intro k hk
  have hh := h (j+k) (by omega)
  simp only [mass,mul_assoc,← pow_add]
  unfold mass at hh
  rw [hh]
  unfold tag; split_ifs <;> first | rfl | contradiction | omega
theorem Has.tilt (p : Has n f a b) (h : Fit (n+m) w u v) :
    Fit m (fun i => w i * f (point i)) (u*a+v*b) (v*a) := by
  intro j hj
  have hr := p _ _ _ (h.shift hj)
  rw [show mass (fun i => w i * f (point i)) (fun x => x^j) =
      mass (fun i => w i * point i ^ j) f by
    unfold mass; exact sum_congr rfl (fun _ _ => by ring),hr]
  unfold tag
  split_ifs <;> first | contradiction | omega | ring
theorem Has.mul (p : Has n f a b) (q : Has m g c d) :
    Has (n+m) (fun x => f x * g x) (a*c) (b*c + a*d) := by
  intro w u v h
  rw [show mass w (fun x => f x * g x) = mass (fun i => w i * f (point i)) g by
    simp only [mass,mul_assoc], q _ _ _ (p.tilt h)]
  ring
theorem Has.pow (p : Has n f a b) (k : ℕ) :
    Has (n*k) (fun x => f x ^ k) (a^k) (k*a^(k-1)*b) := by
  induction k with
  | zero => simpa using con 1
  | succ k ih =>
    simp only [pow_succ,Nat.mul_succ,Nat.add_sub_cancel,Nat.cast_succ]
    convert ih.mul p using 1
    cases k <;> simp [pow_succ] <;> ring
theorem Has.zero (p : Has n f a b) (hn : n ≤ 16) :
    mass (coeff 0) f = a := by
  have h : Fit n (coeff 0) 1 0 := by
    intro j hj
    simpa [mass,tag] using moments (a:=0) (by decide) j (hj.trans hn)
  simpa using p _ _ _ h
theorem Has.one (p : Has n f a b) (hn : n ≤ 16) :
    mass (coeff 1) f = b := by
  have h : Fit n (coeff 1) 0 1 := by
    intro j hj
    have ht := moments (a:=1) (by decide) j (hj.trans hn)
    change mass (coeff 1) (fun x => x^j) = _ at ht
    rw [ht];unfold tag;split_ifs <;> first | rfl | contradiction | omega
  simpa using p _ _ _ h
end
end Thomson.Solid.Jet
#print axioms Thomson.Solid.Jet.Has.mul

-- SolidNormal
namespace Thomson.Solid.Jet
open Finset Filter
noncomputable section
set_option maxHeartbeats 2300000

theorem dot_rev (x y : R3) : dot3 x y = dot3 y x := by unfold dot3;ring

theorem tilted (a b z : R3) (t : ℝ) :
    Has 1 (fun x => dot3 (atPair a b t x) z)
      (dot3 (combination t 1 a b) z) (dot3 (normal a b) z) := by
  simp only [atPair,dot_left,one_mul]
  convert (con (t*dot3 a z + dot3 b z)).add (var.mul (con (dot3 (normal a b) z))) using 1 <;> norm_num

theorem tilted_right (z a b : R3) (t : ℝ) :
    Has 1 (fun x => dot3 z (atPair a b t x))
      (dot3 z (combination t 1 a b)) (dot3 z (normal a b)) := by
  simp only [atPair,dot_right,one_mul]
  convert (con (t*dot3 z a + dot3 z b)).add (var.mul (con (dot3 z (normal a b)))) using 1 <;> norm_num

theorem normT (a b : R3) (t : ℝ) :
    Has 2 (fun x => dot3 (atPair a b t x) (atPair a b t x))
      (dot3 (combination t 1 a b) (combination t 1 a b)) 0 := by
  let u := combination t 1 a b
  let z := normal a b
  have h0 : dot3 u z = 0 := orthogonal .. 
  have h1 : dot3 z u = 0 := (dot_rev ..).trans h0
  have hfun : (fun x => dot3 (atPair a b t x) (atPair a b t x)) =
      (fun x : ℝ => dot3 u u + x^2 * dot3 z z) := by
    funext x
    change dot3 (combination 1 x u z) (combination 1 x u z) = _
    rw [combination_dot,h0,h1]
    ring
  rw [hfun]
  convert (con (dot3 u u)).add ((var.pow 2).mul (con (dot3 z z))) using 1 <;> norm_num [u]

def head (m k : ℕ) (a b : R3) := dot3 a b ^ m * dot3 a a ^ k * dot3 b b ^ k
def hand (m k : ℕ) (a na b : R3) :=
  (m:ℝ) * dot3 a b ^ (m-1) * dot3 na b * dot3 a a ^ k * dot3 b b ^ k

def both (m k : ℕ) (a na b nb : R3) :=
  ((m:ℝ)*dot3 a b^(m-1)*dot3 na nb +
   (m:ℝ)*(m-1:ℕ)*dot3 a b^(m-2)*(dot3 na b * dot3 a nb)) *
    dot3 a a ^ k * dot3 b b ^ k

theorem jetL (a b z : R3) (t : ℝ) (m k : ℕ) :
    Has (m+2*k) (fun x => head m k (atPair a b t x) z)
      (head m k (combination t 1 a b) z)
      (hand m k (combination t 1 a b) (normal a b) z) := by
  have h := (((tilted a b z t).pow m).mul ((normT a b t).pow k)).mul (con (dot3 z z ^ k))
  simpa only [Nat.one_mul,Nat.add_zero,mul_zero,add_zero,head,hand] using h

theorem jetR (a na b d : R3) (t : ℝ) (m k : ℕ) :
    Has (m+2*k) (fun x => hand m k a na (atPair b d t x))
      (hand m k a na (combination t 1 b d))
      (both m k a na (combination t 1 b d) (normal b d)) := by
  by_cases hm : m = 0
  · subst m
    simpa only [hand,both,Nat.cast_zero,zero_mul,add_zero] using
      (con 0).weaken (Nat.zero_le (0+2*k))
  have h := ((((con (m:ℝ)).mul ((tilted_right a b d t).pow (m-1))).mul
    (tilted_right na b d t)).mul (con (dot3 a a ^ k))).mul ((normT b d t).pow k)
  simp only [Nat.one_mul,Nat.zero_add,Nat.add_zero,Nat.sub_add_cancel (by omega : 1 ≤ m),
    mul_zero,zero_mul,zero_add,add_zero,Nat.sub_sub] at h
  unfold hand both
  convert h using 1
  ring

theorem zeroBoth (a b c d : R3) (t u : ℝ) (m k : ℕ) (hn : m + 2*k ≤ 16) :
    mass (coeff 0) (fun y => mass (coeff 0)
      (fun x => head m k (atPair a b t x) (atPair c d u y))) =
        head m k (combination t 1 a b) (combination u 1 c d) := by
  simp_rw [(jetL _ _ _ _ _ _).zero hn]
  have hs (r s : R3) : head m k r s = head m k s r := by
    unfold head;rw [dot_rev r s];ring
  conv_lhs => arg 2; ext; rw [hs]
  rw [(jetL c d (combination t 1 a b) u m k).zero hn,hs]

theorem oneBoth (a b c d : R3) (t u : ℝ) (m k : ℕ) (hn : m + 2*k ≤ 16) :
    mass (coeff 1) (fun y => mass (coeff 1)
      (fun x => head m k (atPair a b t x) (atPair c d u y))) =
        both m k (combination t 1 a b) (normal a b) (combination u 1 c d) (normal c d) := by
  simp_rw [(jetL _ _ _ _ _ _).one hn]
  exact (jetR _ _ _ _ _ m k).one hn

end
end Thomson.Solid.Jet
#print axioms Thomson.Solid.Jet.oneBoth

-- SolidFold
/-! A common physical positive pencil. Singletons and the degree-zero channel
can also be put into this pencil by repeating each point on the ten ordered
pairs starting there. This formulation needs neither disjointness of supports
nor any hypotheses on the weights of individual pairs. -/
namespace Thomson.Solid.Jet
open Finset Filter Thomson.PairModel
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

def normalPart (o : Bool) (m k : ℕ) (a na b nb : R3) :=
  if o then both m k a na b nb else head m k a b

def reduced (o : Bool) (l : ℕ) (a na b nb : R3) : ℝ :=
  ∑ k ∈ range (l/2+1), signK k * coeffMag l k * normalPart o (l-2*k) k a na b nb

theorem integral {ι : Type*} (s : Finset ι) (w : ℕ → ℝ) (v : ι → ℝ) (f : ι → ℝ → ℝ) :
    mass w (fun x => ∑ k ∈ s, v k * f k x) =
      ∑ k ∈ s, v k * mass w (f k) := by
  simp only [mass,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

theorem reduce {l : ℕ} (hl : l ≤ 16) (o : Bool) (a b c d : R3) (t u : ℝ) :
    mass (coeff o.toNat) (fun y => mass (coeff o.toNat)
      (fun x => solid l (atPair a b t x) (atPair c d u y))) =
    reduced o l (combination t 1 a b) (normal a b) (combination u 1 c d) (normal c d) := by
  let f (k : ℕ) (y x : ℝ) := head (l-2*k) k (atPair a b t x) (atPair c d u y)
  let v := fun k => signK k * coeffMag l k
  have he (x y : ℝ) : solid l (atPair a b t x) (atPair c d u y) =
      ∑ k ∈ range (l/2+1), v k * f k y x := by
    unfold solid
    exact sum_congr rfl fun k _ => by simp only [v,f,head];ring
  have hi (y : ℝ) := integral (range (l/2+1)) (coeff o.toNat) v (fun k => f k y)
  simp_rw [he,hi]
  rw [integral _ _ v (fun k y => mass (coeff o.toNat) (f k y))]
  refine sum_congr rfl fun k hk => congrArg (_ * ·) ?_
  have h := mem_range.mp hk
  dsimp only [f,normalPart]
  cases o
  · exact zeroBoth a b c d t u _ _ (by omega)
  · exact oneBoth a b c d t u _ _ (by omega)

abbrev Pos := Edge × ℕ
def whereAt : Finset Pos := duo ×ˢ range 17
def vector (p : Configuration 11) (i : Pos) (s : ℕ) :=
  atPair (points p i.1.1) (points p i.1.2) (point i.2) (point s)

def strip (p : Configuration 11) (o : Bool) (l : ℕ) (i j : Pos) :=
  let a := points p i.1.1
  let b := points p i.1.2
  let c := points p j.1.1
  let d := points p j.1.2
  reduced o l (combination (point i.2) 1 a b) (normal a b)
    (combination (point j.2) 1 c d) (normal c d)

theorem strip_psd {l : ℕ} (hl : l ≤ 16) (o : Bool)
    (p : Configuration 11) (w : Pos → ℝ) :
    0 ≤ ∑ i ∈ whereAt, ∑ j ∈ whereAt, w i * strip p o l i j * w j := by
  have h := map_solid (all_degrees (by omega : l ≤ 24)) whereAt (range 17)
    (vector p) (fun _ => coeff o.toNat) w
  apply le_trans h
  apply le_of_eq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h1 := reduce hl o (points p i.1.1) (points p i.1.2) (points p j.1.1)
    (points p j.1.2) (point i.2) (point j.2)
  unfold strip
  dsimp only
  rw [← h1]
  refine congrArg (fun z : ℝ => w i * z * w j) ?_
  unfold mass vector
  rw [sum_comm]
  simp only [mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun r _ => by ring
end
end Thomson.Solid.Jet
#print axioms Thomson.Solid.Jet.strip_psd

-- SolidEdges
/-! An arbitrary function of ordered pairs can be evaluated on three
collision patterns. This form avoids parity and orientation case splits. -/
namespace Thomson.Solid.Jet
open Finset Thomson.PairModel
noncomputable section
set_option maxHeartbeats 1600000

abbrev Quad := Site → Site → Site → Site → ℝ
def orient (F : Quad) (a b c d : Site) :=
  F a b c d + F a b d c + (F b a c d + F b a d c)

theorem order {F : Site → Site → ℝ} :
    ∑ e ∈ duo, F e.1 e.2 = ∑ e ∈ edges, (F e.1 e.2 + F e.2 e.1) := by
  let G (a b : Site) := F a b + F b a
  have h := duo_symm G (fun _ _ => add_comm ..)
  unfold G at h
  conv_lhs at h => rw [sum_add_distrib,← flip_duo F]
  linarith only [h]

theorem ordered (F : Quad) :
    ∑ e ∈ duo, ∑ t ∈ duo, F e.1 e.2 t.1 t.2 =
      55 * orbit (fun v : Inj 2 => orient F (v 0) (v 1) (v 0) (v 1)) +
      990 * orbit (fun v : Inj 3 => orient F (v 0) (v 1) (v 1) (v 2)) +
      1980 * orbit (fun v : Inj 4 => orient F (v 0) (v 1) (v 2) (v 3)) := by
  have hx := edge_product (orient F) (fun _ _ _ _ => add_comm ..)
    (fun _ _ _ _ => by unfold orient;ring)
  rw [order (F:=fun a b => ∑ t ∈ duo, F a b t.1 t.2)]
  have h : ∀ a b : Site, ∑ t ∈ duo, F a b t.1 t.2 =
      ∑ t ∈ edges, (F a b t.1 t.2 + F a b t.2 t.1) :=
    fun a b => order (F:=F a b)
  simp_rw [h,← sum_add_distrib]
  norm_num only [show (6:ℝ)*165=990 by norm_num,show (6:ℝ)*330=1980 by norm_num] at hx
  exact hx
end
end Thomson.Solid.Jet
#print axioms Thomson.Solid.Jet.ordered
