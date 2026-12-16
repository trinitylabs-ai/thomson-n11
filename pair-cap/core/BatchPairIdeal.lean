import PairModelIdeal
import BatchPairBridge
import BatchPairSolid

-- Begin PairModelIdealSound.lean

namespace Thomson.Radix.Ideal
open Thomson.PairModel Thomson.PairModel.Layout Thomson.Radix.Collection
open Thomson.Radix.Collection.B6 Thomson.FixedRows.B6 Thomson.PairEdge Finset
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

abbrev Angles := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
def angles (p : Config) (u : Inj 4) : Angles :=
  (dt p (u 0,u 1),dt p (u 0,u 2),dt p (u 0,u 3),
   dt p (u 1,u 2),dt p (u 1,u 3),dt p (u 2,u 3))

def ev (v : Powers) (x : Angles) : ℝ :=
  let (a,b,c,d,e,f) := v
  let (r,s,t,y,z,w) := x
  r^a * s^b * t^c * y^d * z^e * w^f

def avg (p : Config) (v : Powers) : ℝ := orbit fun u => ev v (angles p u)

theorem ev_mul (v w : Powers) (x : Angles) :
    ev (times v w) x = ev v x * ev w x := by
  obtain ⟨a,b,c,d,e,f⟩ := v
  obtain ⟨g,h,i,j,k,l⟩ := w
  obtain ⟨r,s,t,y,z,u⟩ := x
  simp only [ev,times,pow_add]
  ring

theorem dx_rep (p : Config) (e : Edge) {j : ℕ} (hj : j < 3679) :
    DX p e (222+j) = avg p (rep j) := by
  rw [DX,withOne,if_neg (by omega),Dval,d16Mode,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_pos (by omega),orbit4Mode,rawOrbit_eval,
    show 222+j-222=j by omega,coordinate,avg]
  apply congrArg orbit
  funext u
  simp only [onSites,ev,angles,rep,mul_assoc,mul_one]

theorem first_rotate (p : Config) (a b c d e f : ℕ) :
    avg p (a,d,e,b,c,f) = avg p (a,b,c,d,e,f) := by
  refine Eq.trans ?_ (permutation (Equiv.swap 0 1) (fun u : Inj 4 => ev (a,b,c,d,e,f) (angles p u)))
  apply congrArg orbit
  funext u
  change ev (a,d,e,b,c,f) (angles p u) =
    ev (a,b,c,d,e,f) (dt p (u 1,u 0),dt p (u 1,u 2),dt p (u 1,u 3),
      dt p (u 0,u 2),dt p (u 0,u 3),dt p (u 2,u 3))
  simp only [angles,ev,dt,dot_comm (p (u 1)) (p (u 0))]
  ring

theorem second_rotate (p : Config) (a b c d e f : ℕ) :
    avg p (b,a,c,d,f,e) = avg p (a,b,c,d,e,f) := by
  refine Eq.trans ?_ (permutation (Equiv.swap 1 2) (fun u : Inj 4 => ev (a,b,c,d,e,f) (angles p u)))
  apply congrArg orbit
  funext u
  change ev (b,a,c,d,f,e) (angles p u) =
    ev (a,b,c,d,e,f) (dt p (u 0,u 2),dt p (u 0,u 1),dt p (u 0,u 3),
      dt p (u 2,u 1),dt p (u 2,u 3),dt p (u 1,u 3))
  simp only [angles,ev,dt,dot_comm (p (u 2)) (p (u 1))]
  ring

theorem third_rotate (p : Config) (a b c d e f : ℕ) :
    avg p (a,c,b,e,d,f) = avg p (a,b,c,d,e,f) := by
  refine Eq.trans ?_ (permutation (Equiv.swap 2 3) (fun u : Inj 4 => ev (a,b,c,d,e,f) (angles p u)))
  apply congrArg orbit
  funext u
  change ev (a,c,b,e,d,f) (angles p u) =
    ev (a,b,c,d,e,f) (dt p (u 0,u 1),dt p (u 0,u 3),dt p (u 0,u 2),
      dt p (u 1,u 3),dt p (u 1,u 2),dt p (u 3,u 2))
  simp only [angles,ev,dt,dot_comm (p (u 3)) (p (u 2))]
  ring

theorem rotate_eval (p : Config) (n : ℕ) (k : Powers) :
    avg p (rotate n k) = avg p k := by
  obtain ⟨a,b,c,d,e,f⟩ := k
  simp only [rotate]
  split_ifs
  · exact first_rotate p _ _ _ _ _ _
  · exact second_rotate p _ _ _ _ _ _
  · exact third_rotate p _ _ _ _ _ _
  · rfl

theorem spin_eval (p : Config) (n r : ℕ) (k : Powers) :
    avg p (spin n r k) = avg p k := by
  induction n generalizing k r with
  | zero => rfl
  | succ n ih =>
    rw [spin]; split
    · rfl
    · rw [ih,rotate_eval]

theorem validated (p : Config) (e : Edge) (k : Powers) (w : ℕ) (h : valid k w = true) :
    DX p e (222+w%4096) = avg p k := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rw [dx_rep _ _ h.1,← h.2,spin_eval]

theorem sorted_eval (x : ℕ → ℝ) (n : ℕ) (v : Vec) :
    value x (sorted n v) = value x v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [sorted]; split
    · rfl
    · simp only [join_eval,ih,← value_append,List.take_append_drop]

end
end Thomson.Radix.Ideal

-- Begin PairModelIdealFour.lean

namespace Thomson.Radix.Ideal
open Thomson.PairModel Thomson.PairEdge Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

def mat (a b c d e f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,a,b,c; a,1,d,e; b,d,1,f; c,e,f,1]

def poly (v : List Delta) (x : Angles) :=
  (v.map fun t => (t.2.1:ℝ)*ev t.2.2 x).sum

theorem pattern_eq (a b c d e f : ℝ) :
    poly pattern (a,b,c,d,e,f) = (mat a b c d e f).det := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  change _ =
    (-1:ℝ)^0 * 1 * (1*1*1 - 1*f*f - d*d*1 + d*f*e + e*d*f - e*1*e) +
    (-1:ℝ)^1 * a * (a*1*1 - a*f*f - d*b*1 + d*f*c + e*b*f - e*1*c) +
    (-1:ℝ)^2 * b * (a*d*1 - a*f*e - 1*b*1 + 1*f*c + e*b*e - e*d*c) +
    (-1:ℝ)^3 * c * (a*d*f - a*1*e - 1*b*f + 1*1*c + d*b*e - d*d*c)
  simp only [poly,pattern,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ev,
    Int.cast_neg,Int.cast_one,Int.cast_ofNat]
  ring

theorem poly_zero {p : Config} (hp : OnUnitSphere p) (u : Inj 4) :
    poly pattern (angles p u) = 0 := by
  refine Eq.trans ?_ (gram4_zero p u)
  unfold angles
  rw [pattern_eq]
  congr 1
  have unit (i : Fin 4) : dot (p (u i)) (p (u i)) = 1 := by
    simpa only [dot,← sq] using hp (u i)
  ext i j
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (unit _).symm
    | exact dot_comm _ _

theorem cov_eval (p : Config) (e : Edge) (v : List Delta) (j : Job)
    (h : v.all (checked j) = true) :
    value (Thomson.Radix.Collection.B6.DX p e) (v.map (term j)) =
    (j.2.1:ℝ) * orbit (fun u : Inj 4 => ev (rep j.1) (angles p u) * poly v (angles p u)) := by
  induction v with
  | nil => simp [value,poly,orbit]
  | cons t v ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [List.map_cons,value,ih h.2]
    have hh := validated p e _ _ h.1
    simp only [term,hh,Int.cast_mul,avg,ev_mul,poly,List.map_cons,List.sum_cons,orbit,mul_add,
      show ∀ u : Inj 4,
        ev (rep j.1) (angles p u) * ((t.2.1:ℝ) * ev t.2.2 (angles p u)) =
        (t.2.1:ℝ) * (ev (rep j.1) (angles p u) * ev t.2.2 (angles p u)) from fun u => by ring,
      sum_add_distrib,← mul_sum]
    ring

theorem series_zero {p : Config} (hp : OnUnitSphere p) (e : Edge) (js : List Job)
    (h : validRows js = true) :
    value (Thomson.Radix.Collection.B6.DX p e) (rows js) = 0 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [validRows,List.all_cons,Bool.and_eq_true] at h
    unfold rows at ih ⊢
    rw [List.flatMap_cons,value_append,ih h.2,cov_eval p e pattern j h.1]
    simp [orbit,poly_zero hp]

end
end Thomson.Radix.Ideal
#print axioms Thomson.Radix.Ideal.series_zero
