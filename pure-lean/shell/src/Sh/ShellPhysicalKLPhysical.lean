import ShellPhysicalKLSigned

/-! Common geometric meaning of the completion tables. The matrix labeled
K need only satisfy the indicated inverse equation, which is proved here.
It is not supplied as an inverse hypothesis. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Domain
open Frame33 Frame33.KL
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def T (p : Entry) (a : Fin 4) (j : Fin 19) := (mZ p a j:ℝ)/scale p a
def Lcol (p : Entry) (j : Fin 19) (a : Fin 4) := ∑ b, T p b j*K p b a
def project (p : Entry) (x : Fin 19 → ℝ) (a : Fin 4) := ∑ j, T p a j*x j
def complete (p : Entry) (y : Fin 4 → ℝ) (j : Fin 19) := ∑ a, Lcol p j a*y a
def price (p : Entry) (y : Fin 4 → ℝ) := ∑ a, y a*(∑ b, K p a b*y b)

theorem product_real {p : Entry} (hp : KL.valid p) (a b : Fin 4) :
    (∑ l, (∑ j, (mZ p a j:ℝ)*(mZ p l j:ℝ))*(H p l b:ℝ)) =
      if a=b then (p.z:ℝ) else 0 := by
  have he := congrArg (fun x : Int => (x:ℝ)) (hp.2.2.2.1 a b)
  simpa only [product,gram,Link.sum_cast,Int.cast_mul,apply_ite,Int.cast_zero] using he

theorem right_inverse {p : Entry} (hp : KL.valid p) (a b : Fin 4) :
    (∑ j, T p a j * Lcol p j b) = if a=b then 1 else 0 := by
  simp only [Lcol,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = (∑ l, (∑ j, (mZ p a j:ℝ)*(mZ p l j:ℝ))*(H p l b:ℝ)) *
        (scale p b / (scale p a * p.z)) := by
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
      have ha := scale_pos hp a
      have hl := scale_pos hp l
      have hz := Z_pos hp
      unfold T K
      field_simp
    _ = _ := by
      rw [product_real hp]
      split
      · subst b
        have ha := scale_pos hp a
        have hz := Z_pos hp
        field_simp
      · rw [zero_mul]

theorem lift_real (p : Entry) (i : Fin 11) (k : Fin 3) (a : Fin 4) :
    (liftZ p i k a:ℝ) =
      ∑ l, (∑ j, (ArchiveData.V i k j:ℝ)*(mZ p l j:ℝ))*(H p l a:ℝ) := by
  simp only [liftZ,intermediateZ,Link.sum_cast,Int.cast_mul]

theorem lift_semantics {p : Entry} (hp : KL.valid p) (i : Fin 11) (k : Fin 3) (a : Fin 4) :
    (∑ j, Archive.V i k j * Lcol p j a) = lift p i k a := by
  rw [lift,lift_real]
  simp only [Lcol,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  have hl := scale_pos hp l
  have hd := Archive.dpos i
  have hz := Z_pos hp
  unfold Archive.V T K
  field_simp

theorem project_complete {p : Entry} (hp : KL.valid p) (y : Fin 4 → ℝ) :
    project p (complete p y) = y := by
  funext a
  simp only [project,complete,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,right_inverse hp]
  simp

theorem lift_complete {p : Entry} (hp : KL.valid p) (y : Fin 4 → ℝ)
    (i : Fin 11) (k : Fin 3) :
    Archive.tangent (complete p y) i k = ∑ a, lift p i k a*y a := by
  simp only [Archive.tangent,complete,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,lift_semantics hp]

theorem complete_row (p : Entry) (y : Fin 4 → ℝ) (j : Fin 19) :
    complete p y j = ∑ a, T p a j * (∑ b, K p a b*y b) := by
  simp only [complete,Lcol,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem inner_cost (p : Entry) (y : Fin 4 → ℝ) (x : Fin 19 → ℝ) :
    (∑ j, x j*complete p y j) =
      ∑ a, project p x a * (∑ b, K p a b*y b) := by
  simp only [complete_row,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [project,Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem norm_complete {p : Entry} (hp : KL.valid p) (y : Fin 4 → ℝ) :
    (∑ j, complete p y j ^ 2) = price p y := by
  have h := inner_cost p y (complete p y)
  simpa only [sq,project_complete hp,price] using h

theorem cost_decomposition {p : Entry} (hp : KL.valid p) {x : Fin 19 → ℝ}
    {y : Fin 4 → ℝ} (he : project p x = y) :
    (∑ j, x j^2) = price p y + ∑ j, (x j-complete p y j)^2 := by
  have h := inner_cost p y x
  rw [he] at h
  change (∑ j, x j*complete p y j) = price p y at h
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,norm_complete hp]
  simp only [mul_assoc,← Finset.mul_sum,h]
  ring

theorem minimal {p : Entry} (hp : KL.valid p) (x : Fin 19 → ℝ) :
    price p (project p x) ≤ ∑ j, x j^2 :=
  (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
    (cost_decomposition hp (x:=x) rfl).symm

end
end Thomson.DelaunayHandoff.ShellPhysical.Domain
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.lift_complete
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.minimal

/-! The factorization used in the Q40 check is really the orthogonal
pair-coordinate map. The two in-plane rows may use the opposite site
directly because every projected local speed is tangent. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Domain
open Frame33 Frame33.KL
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

def cosine (p : Entry) := dot (Archive.P p.i) (Archive.P p.j)
def sine (p : Entry) := Real.sqrt (1 - cosine p ^ 2)
def wedge (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ArchiveData.vec (x 1*y 2 - x 2*y 1) (x 2*y 0 - x 0*y 2) (x 0*y 1 - x 1*y 0)

def arm (p : Entry) (a : Fin 4) (k : Fin 3) :=
  (pole p a k:ℝ) * Real.sqrt (dW p a) /
    (Real.sqrt (N p.i)*Real.sqrt (N p.j))

theorem cos_formula (p : Entry) :
    cosine p = (rawDot p.i p.j:ℝ)/(Real.sqrt (N p.i)*Real.sqrt (N p.j)) := by
  simp only [cosine,dot,center_formula,div_mul_div_comm,← Finset.sum_div,
    rawDot,Link.sum_cast,Int.cast_mul]

theorem sin_square (p : Entry) :
    1 - cosine p ^ 2 = (KL.area p.i p.j:ℝ) / ((N p.i:ℝ)*N p.j) := by
  rw [cos_formula,div_pow,mul_pow,Real.sq_sqrt (N_pos _).le,Real.sq_sqrt (N_pos _).le]
  rw [KL.area,Int.cast_sub,Int.cast_pow,Int.cast_mul,sub_div,div_self (mul_pos (N_pos _) (N_pos _)).ne']

theorem sine_pos {p : Entry} (hp : KL.valid p) : 0 < sine p := by
  rw [sine,sin_square]
  exact Real.sqrt_pos.mpr (div_pos (area_pos hp) (mul_pos (N_pos _) (N_pos _)))

theorem sine_sq {p : Entry} (hp : KL.valid p) : sine p ^ 2 = 1 - cosine p ^ 2 := by
  exact Real.sq_sqrt (by rw [sin_square];exact
    (div_pos (area_pos hp) (mul_pos (N_pos _) (N_pos _))).le)

theorem sin_formula {p : Entry} (hp : KL.valid p) :
    sine p = Real.sqrt (KL.area p.i p.j) / (Real.sqrt (N p.i)*Real.sqrt (N p.j)) := by
  rw [sine,sin_square,Real.sqrt_div (area_pos hp).le,Real.sqrt_mul (N_pos _).le]

theorem scale_formula {p : Entry} (hp : KL.valid p) (a : Fin 4) :
    scale p a = Real.sqrt (KL.area p.i p.j) * ArchiveData.D (active p a) /
      Real.sqrt (dW p a) := by
  rw [scale,nW,Int.cast_mul,Int.cast_pow,Real.sqrt_mul (area_pos hp).le,
    Real.sqrt_sq (Archive.dpos _).le]

theorem arm0 (p : Entry) : arm p 0 = Archive.P p.j := by
  funext k
  rw [arm,center_formula]
  change (ArchiveData.C p.j k:ℝ) * Real.sqrt (N p.i) / _ = _
  have h := Real.sqrt_pos.mpr (N_pos p.i)
  field_simp

theorem arm2 (p : Entry) : arm p 2 = Archive.P p.i := by
  funext k
  rw [arm,center_formula]
  change (ArchiveData.C p.i k:ℝ) * Real.sqrt (N p.j) / _ = _
  have h := Real.sqrt_pos.mpr (N_pos p.j)
  field_simp

theorem arm1 (p : Entry) : arm p 1 = wedge (Archive.P p.i) (Archive.P p.j) := by
  funext k
  rw [arm]
  change (threeZ (ArchiveData.C p.i) (ArchiveData.C p.j) k:ℝ) * Real.sqrt (1:Int) / _ = _
  rw [Int.cast_one,Real.sqrt_one,mul_one]
  fin_cases k <;> norm_num [threeZ,wedge,ArchiveData.vec,center_formula] <;> ring

theorem arm3 (p : Entry) : arm p 3 = wedge (Archive.P p.i) (Archive.P p.j) := arm1 p

theorem T_action {p : Entry} (hp : KL.valid p) (a : Fin 4) (h : Fin 19) :
    sine p * T p a h = ∑ k, arm p a k * Archive.V (active p a) k h := by
  rw [T,scale_formula hp, sin_formula hp,mZ,Link.sum_cast]
  simp only [Int.cast_mul,Finset.sum_div,Finset.mul_sum,arm,Archive.V]
  refine Finset.sum_congr rfl fun k _ => ?_
  have ha := Real.sqrt_pos.mpr (area_pos hp)
  have hb := Real.sqrt_pos.mpr (dW_pos p a)
  have hc := Archive.dpos (active p a)
  have hi := Real.sqrt_pos.mpr (N_pos p.i)
  have hj := Real.sqrt_pos.mpr (N_pos p.j)
  field_simp

theorem action {p : Entry} (hp : KL.valid p) (x : Fin 19 → ℝ) (a : Fin 4) :
    sine p * project p x a = dot (arm p a) (Archive.tangent x (active p a)) := by
  rw [project,Finset.mul_sum,dot]
  simp only [← mul_assoc,T_action hp,Finset.sum_mul,Archive.tangent,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem action0 {p : Entry} (hp : KL.valid p) (x : Fin 19 → ℝ) :
    sine p * project p x 0 = dot (Archive.P p.j) (Archive.tangent x p.i) := by
  rw [action hp,arm0];rfl

theorem action1 {p : Entry} (hp : KL.valid p) (x : Fin 19 → ℝ) :
    sine p * project p x 1 =
      dot (wedge (Archive.P p.i) (Archive.P p.j)) (Archive.tangent x p.i) := by
  rw [action hp,arm1];rfl

theorem action2 {p : Entry} (hp : KL.valid p) (x : Fin 19 → ℝ) :
    sine p * project p x 2 = dot (Archive.P p.i) (Archive.tangent x p.j) := by
  rw [action hp,arm2];rfl

theorem action3 {p : Entry} (hp : KL.valid p) (x : Fin 19 → ℝ) :
    sine p * project p x 3 =
      dot (wedge (Archive.P p.i) (Archive.P p.j)) (Archive.tangent x p.j) := by
  rw [action hp,arm3];rfl

end
end Thomson.DelaunayHandoff.ShellPhysical.Domain
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.action

/-! One pair exponential, valid for the entire azimuth range and including
zero endpoint speeds. Exact equality with the four real input coordinates. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Domain
open Frame33 Frame33.KL Transfer
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000

theorem wedge_inner (a b x y : Fin 3 → ℝ) :
    dot (wedge a b) x * dot (wedge a b) y =
      (dot a a*dot b b - dot a b^2)*dot x y -
      dot a a*(dot b x*dot b y) - dot b b*(dot a x*dot a y) +
      dot a b*(dot a x*dot b y + dot a y*dot b x) := by
  norm_num [dot,wedge,ArchiveData.vec,Fin.sum_univ_three]
  ring

theorem unit_dot (i : Fin 11) : dot (Archive.P i) (Archive.P i) = 1 := by
  simpa only [dot,sq] using Archive.P_unit i

theorem tangent_dot (v : Fin 19 → ℝ) (i : Fin 11) :
    dot (Archive.P i) (Archive.tangent v i) = 0 := by
  simpa only [one_mul] using Archive.orth 1 v i

theorem left_sq {p : Entry} (hp : KL.valid p) (x : Fin 19 → ℝ) :
    (∑ k, Archive.tangent x p.i k ^ 2) =
      project p x 0 ^ 2 + project p x 1 ^ 2 := by
  have h := wedge_inner (Archive.P p.i) (Archive.P p.j)
    (Archive.tangent x p.i) (Archive.tangent x p.i)
  rw [unit_dot,unit_dot,tangent_dot,← action0 hp,← action1 hp] at h
  rw [show (∑ k, Archive.tangent x p.i k ^ 2) =
      dot (Archive.tangent x p.i) (Archive.tangent x p.i) by simp only [dot,sq]]
  apply mul_left_cancel₀ (sq_pos_of_pos (sine_pos hp)).ne'
  have E := sine_sq hp
  unfold cosine at E
  linarith only [h,congrArg (fun v => v*dot (Archive.tangent x p.i) (Archive.tangent x p.i)) E]

theorem right_sq {p : Entry} (hp : KL.valid p) (x : Fin 19 → ℝ) :
    (∑ k, Archive.tangent x p.j k ^ 2) =
      project p x 2 ^ 2 + project p x 3 ^ 2 := by
  have h := wedge_inner (Archive.P p.i) (Archive.P p.j)
    (Archive.tangent x p.j) (Archive.tangent x p.j)
  rw [unit_dot,unit_dot,tangent_dot,← action2 hp,← action3 hp] at h
  rw [show (∑ k, Archive.tangent x p.j k ^ 2) =
      dot (Archive.tangent x p.j) (Archive.tangent x p.j) by simp only [dot,sq]]
  apply mul_left_cancel₀ (sq_pos_of_pos (sine_pos hp)).ne'
  have E := sine_sq hp
  unfold cosine at E
  linarith only [h,congrArg (fun v => v*dot (Archive.tangent x p.j) (Archive.tangent x p.j)) E]

theorem mixed_dot {p : Entry} (hp : KL.valid p) (x : Fin 19 → ℝ) :
    dot (Archive.tangent x p.i) (Archive.tangent x p.j) =
      project p x 1 * project p x 3 - cosine p * project p x 0 * project p x 2 := by
  have h := wedge_inner (Archive.P p.i) (Archive.P p.j)
    (Archive.tangent x p.i) (Archive.tangent x p.j)
  rw [unit_dot,unit_dot,tangent_dot,tangent_dot,← action0 hp,← action1 hp,
    ← action2 hp,← action3 hp] at h
  apply mul_left_cancel₀ (sq_pos_of_pos (sine_pos hp)).ne'
  have E := sine_sq hp
  unfold cosine at E ⊢
  linarith only [h,congrArg (fun v => v*dot (Archive.tangent x p.i) (Archive.tangent x p.j)) E]

def pairDot (p : Entry) (y : Fin 4 → ℝ) :=
  let s := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)
  let t := Real.sqrt (y 2 ^ 2 + y 3 ^ 2)
  cosine p * Real.cos s * Real.cos t +
    sine p * (y 0 * Real.sinc s * Real.cos t + y 2 * Real.cos s * Real.sinc t) +
    (y 1*y 3 - cosine p*y 0*y 2) * Real.sinc s * Real.sinc t

theorem dot_exp (a b x y : Fin 3 → ℝ) :
    dot (expRow a x) (expRow b y) =
      dot a b * Real.cos (speed x) * Real.cos (speed y) +
      dot b x * Real.sinc (speed x) * Real.cos (speed y) +
      dot a y * Real.cos (speed x) * Real.sinc (speed y) +
      dot x y * Real.sinc (speed x) * Real.sinc (speed y) := by
  simp only [dot,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by unfold expRow;ring

theorem pair_equation {p : Entry} (hp : KL.valid p) (x : Fin 19 → ℝ) :
    dot (Archive.chart 1 x p.i) (Archive.chart 1 x p.j) = pairDot p (project p x) := by
  simp only [Archive.chart,one_mul,dot_exp]
  rw [← action0 hp,← action2 hp,mixed_dot hp]
  simp only [speed,left_sq hp,right_sq hp,pairDot,cosine]
  ring

theorem physical_row (v : Fin 19 → ℝ) (r : ℝ) :
    Archive.chart r v = Archive.chart 1 (fun j => r*v j) := by
  have he (i : Fin 11) (k : Fin 3) : r * Archive.tangent v i k =
      Archive.tangent (fun j => r*v j) i k := by
    simp only [Archive.tangent,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  funext i
  simp only [Archive.chart,one_mul,he]

theorem radial_pair {p : Entry} (hp : KL.valid p) (v : Fin 19 → ℝ) (r : ℝ) :
    dot (Archive.chart r v p.i) (Archive.chart r v p.j) =
      pairDot p (project p (fun j => r*v j)) := by
  rw [physical_row,pair_equation hp]

end
end Thomson.DelaunayHandoff.ShellPhysical.Domain
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.radial_pair
