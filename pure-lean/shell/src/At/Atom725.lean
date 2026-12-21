import Columns725

/- The block order is defined separately. All kernels here are functions
   of physical sites and auxiliary unit normals. No eigenvector or numerical
   feasibility test is assumed. -/
namespace Thomson.Label725
open Thomson.StarInst (V3 dot3 qreal)
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
set_option Elab.async true
noncomputable section

abbrev Triangle := Fin 11 × Fin 11 × Fin 11
structure Bounds where
  low : Fin 11 → Fin 11 → ℝ
  high : Fin 11 → Fin 11 → ℝ
  wideLow : Fin 11 → Fin 11 → ℝ
  wideHigh : Fin 11 → Fin 11 → ℝ

structure Model where
  x : Configuration 11
  fs : ℕ → Triangle
  normal : ℕ → V3
  box : Bounds

def Model.chord (m : Model) (i j : Fin 11) := Real.sqrt (sqDistance (m.x i) (m.x j))
def Model.inner (m : Model) (i j : Fin 11) := dot (m.x i) (m.x j)

def inside (m : Model) : Prop :=
  OnUnitSphere m.x ∧ (∀ k, dot3 (m.normal k) (m.normal k) = 1) ∧
  (∀ i j, i < j → m.box.low i j ≤ m.inner i j ∧ m.inner i j ≤ m.box.high i j ∧
   m.box.wideLow i j ≤ m.chord i j ∧ m.chord i j ≤ m.box.wideHigh i j) ∧
  (∀ k < 18, (m.fs k).1 < (m.fs k).2.1 ∧ (m.fs k).2.1 < (m.fs k).2.2)

def ix (i : ℕ) : Fin 11 := ⟨i%11,Nat.mod_lt _ (by decide)⟩
def frame (m : Model) (i : ℕ) := if i < 11 then m.x (ix i) else m.normal (i-11)
def opp (p a : ℕ) := ix (if a < p then a else a+1)
def triple (f : Triangle) (k : ℕ) : Fin 11 × Fin 11 :=
  match k with
  | 0 => (f.1,f.2.1)
  | 1 => (f.1,f.2.2)
  | _ => (f.2.1,f.2.2)
def edge (m : Model) (f k : ℕ) := m.inner (triple (m.fs f) k).1 (triple (m.fs f) k).2
def boxFactor (m : Model) (f k : ℕ) :=
  let p := triple (m.fs f) k
  (edge m f k - m.box.low p.1 p.2) * (m.box.high p.1 p.2 - edge m f k)

def basis (m : Model) (f k i : ℕ) : ℝ :=
  let a := edge m f 0
  let b := edge m f 1
  let c := edge m f 2
  if k = 3 then ([1,c,c^2,b,b*c,b^2,a,a*c,a*b,a^2] : List ℝ)[i]?.getD 0
  else ([1,a,b,c] : List ℝ)[i]?.getD 0

def window (m : Model) (i j : Fin 11) (tight : Bool) :=
  if tight then (Real.sqrt (2-2*m.box.high i j), Real.sqrt (2-2*m.box.low i j))
  else (m.box.wideLow i j,m.box.wideHigh i j)
def cost (m : Model) (i j : Fin 11) (tight : Bool) :=
  let w := window m i j tight
  (m.chord i j - w.1) * (w.2 - m.chord i j)
def moment (m : Model) (i j : Fin 11) (inv : Bool) :=
  if inv then (m.chord i j)⁻¹ else 1
def oneline (c : ℝ) (w : ℕ → ℝ) : Kernel := fun i j => c * (w i * w j)

def star0 (m : Model) (p i : ℕ) : ℝ :=
  if i = 0 then 1 else (m.inner (ix p) (opp p ((i-1)%10))) ^ ((i-1)/10+1)
def star1 (m : Model) (p i : ℕ) := m.inner (ix p) (opp p (i/2)) ^ (i%2)
def tap (m : Model) (p i : ℕ) := m.inner (ix p) (opp p i)
def row (m : Model) : Atom → Kernel
  | .loc i j inv t =>
    oneline (moment m (ix i) (ix j) inv * cost m (ix i) (ix j) t)
      (fun k => m.chord (ix i) (ix j) ^ k)
  | .hankel i j inv =>
    oneline (moment m (ix i) (ix j) inv) (fun k => m.chord (ix i) (ix j) ^ k)
  | .face f k =>
    oneline (if k = 3 then 1 else boxFactor m f k) (basis m f k)
  | .harmonic l => fun i j => (Thomson.Cap55.Pl (dot (frame m i) (frame m j)) l).1
  | .star p 0 => fun i j => star0 m p i * star0 m p j
  | .star p 1 => fun i j => star1 m p i * star1 m p j *
       (m.inner (opp p (i/2)) (opp p (j/2)) - tap m p (i/2) * tap m p (j/2))
  | .star p _ => fun i j => second (tap m p i) (tap m p j) (m.inner (opp p i) (opp p j))

theorem ok_ix {i j : ℕ} (hi : i < j) (hj : j < 11) : ix i < ix j := by
  show i%11 < j%11
  rw [Nat.mod_eq_of_lt (hi.trans hj), Nat.mod_eq_of_lt hj]
  exact hi

theorem pos_factor (m : Model) (hm : inside m) (i j : Fin 11) (hij : i < j) (t : Bool) :
    0 ≤ cost m i j t := by
  obtain ⟨l,h,a,b⟩ := hm.2.2.1 i j hij
  unfold cost
  cases t with
  | false => exact mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
  | true =>
    have eq : m.chord i j = Real.sqrt (2-2*m.inner i j) := by
      unfold Model.chord Model.inner
      rw [sqDistance_eq_two_sub_dot (hm.1 i) (hm.1 j)]
    dsimp only [window,if_true]
    rw [eq]
    exact mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith only [h])))
      (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith only [l])))

theorem face_factor (m : Model) (hm : inside m) (f k : ℕ) (hf : f < 18) :
    0 ≤ boxFactor m f k := by
  have hs := hm.2.2.2 f hf
  have e : (triple (m.fs f) k).1 < (triple (m.fs f) k).2 := by
    match k with
    | 0 => exact hs.1
    | 1 => exact hs.1.trans hs.2
    | i+2 => exact hs.2
  have t := hm.2.2.1 _ _ e
  exact mul_nonneg (sub_nonneg.mpr t.1) (sub_nonneg.mpr t.2.1)

theorem positive_price (m : Model) (i j : Fin 11) (v : Bool) : 0 ≤ moment m i j v := by
  cases v
  · exact zero_le_one
  · exact inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem sites (m : Model) (hm : inside m) (i : Fin 11) : dot3 (m.x i) (m.x i) = 1 := by
  simpa only [dot3, sq] using hm.1 i

theorem physical_columns (m : Model) (hm : inside m) (a : Atom) (h : okAtom a = true) :
    Columns (row m a) := by
  cases a with
  | loc i j v t =>
    obtain ⟨b,c⟩ := (of_decide_eq_true h : i < j ∧ j < 11)
    exact (Columns.vec (fun k => m.chord (ix i) (ix j) ^ k)).times
      (mul_nonneg (positive_price m _ _ v) (pos_factor m hm _ _ (ok_ix b c) t))
  | hankel i j v =>
    exact (Columns.vec (fun k => m.chord (ix i) (ix j) ^ k)).times (positive_price m _ _ v)
  | face f k =>
    obtain ⟨b,_⟩ := (of_decide_eq_true h : f < 18 ∧ k ≤ 3)
    refine (Columns.vec (basis m f k)).times (show 0 ≤ (if k = 3 then 1 else boxFactor m f k) from ?_)
    split
    · exact zero_le_one
    · exact face_factor m hm _ _ b
  | harmonic l =>
    obtain ⟨_,u⟩ := (of_decide_eq_true h : 1 ≤ l ∧ l ≤ 4)
    refine zonal l (by omega) (frame m) ?_
    intro i
    unfold frame
    split
    · exact sites m hm _
    · exact hm.2.1 _
  | star p k =>
    match k with
    | 0 => exact Columns.vec (star0 m p)
    | 1 =>
      have a := poles (m.x (ix p)) (sites m hm _) (fun i => m.x (opp p (i/2)))
        (fun i => sites m hm _) 1
      exact a.weight (star1 m p)
    | k+2 =>
      exact poleTwo (m.x (ix p)) (sites m hm _) (fun i => m.x (opp p i)) (fun i => sites m hm _)
end
end Thomson.Label725
#print axioms Thomson.Label725.physical_columns
#print axioms Thomson.Label725.pos_factor
#print axioms Thomson.Label725.face_factor

