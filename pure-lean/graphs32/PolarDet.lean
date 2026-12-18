import FineAngle
namespace Thomson.Graph18.Joined.Polar
open Thomson.Graph18.Fixed Thomson.Graph18.FaceMVT Real
set_option maxRecDepth 6000
set_option maxHeartbeats 2600000

/-- A separately concave function attains a lower bound on the entire
    box when the bound holds at every corner. The three uses below only
    require the univariate quadratic case. -/
private theorem chord {l r x a b t : ℝ} (hx : l ≤ x ∧ x ≤ r)
    (hl : t ≤ a+b*l-l^2) (hr : t ≤ a+b*r-r^2) : t ≤ a+b*x-x^2 := by
  rcases le_total (l+x) b with e|e
  · linarith only [hl,mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr e)]
  · have e2 : b ≤ r+x := e.trans (add_le_add_left (hx.1.trans hx.2) x)
    linarith only [hr,mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr e2)]

private theorem extend {l r x y z t : ℝ} (hx : l ≤ x ∧ x ≤ r)
    (hl : t ≤ gram l y z) (hr : t ≤ gram r y z) : t ≤ gram x y z := by
  unfold gram at *
  have v := chord (t:=t) (a:=1-y^2-z^2) (b:=2*y*z) hx
    (by linarith only [hl]) (by linarith only [hr])
  linarith only [v]

theorem rot (x y z : ℝ) : gram x y z = gram y z x := by unfold gram; ring
theorem swap (x y z : ℝ) : gram x y z = gram y x z := by unfold gram; ring

def g3 (i j k : ℤ) : ℤ := Q*Q*Q + 2*i*j*k - Q*(i*i+j*j+k*k)
def cornersZ (i j : ℤ) (Z : I) := min (g3 i j Z.a) (g3 i j Z.b)
def cornersY (i : ℤ) (Y Z : I) := min (cornersZ i Y.a Z) (cornersZ i Y.b Z)
def corners (X Y Z : I) := min (cornersY X.a Y Z) (cornersY X.b Y Z)
def band (X Y Z : I) : I := ⟨down (corners X Y Z) (Q*Q), min Q (det X Y Z).b⟩

variable {X Y Z : I} {x y z : ℝ}
private theorem bracket (hx : X.ok x) : atQ X.a ≤ x ∧ x ≤ atQ X.b :=
  ⟨lower hx,(le_div_iff₀ (by positivity : (0:ℝ) < 2^72)).mpr hx.2⟩

private theorem corner_ok {m i j k : ℤ} (h : m ≤ g3 i j k) :
    (m:ℝ) / ((Q:ℝ)*Q*Q) ≤ gram (atQ i) (atQ j) (atQ k) := by
  have hp : (0:ℝ) < Q := by exact_mod_cast qp
  apply (div_le_iff₀ (by positivity : (0:ℝ) < (Q:ℝ)*Q*Q)).mpr
  apply le_trans (show (m:ℝ) ≤ (g3 i j k:ℝ) by exact_mod_cast h)
  apply le_of_eq
  unfold gram atQ g3
  rw [←qeq]
  push_cast
  field_simp
  ring

private theorem edge_ok {m i j : ℤ} (hz : Z.ok z) (h : m ≤ cornersZ i j Z) :
    (m:ℝ) / ((Q:ℝ)*Q*Q) ≤ gram (atQ i) (atQ j) z := by
  rw [←rot z]
  apply extend (bracket hz)
  · rw [rot]; exact corner_ok (le_min_iff.mp h).1
  · rw [rot]; exact corner_ok (le_min_iff.mp h).2

private theorem strip_ok {m i : ℤ} (hy : Y.ok y) (hz : Z.ok z) (h : m ≤ cornersY i Y Z) :
    (m:ℝ) / ((Q:ℝ)*Q*Q) ≤ gram (atQ i) y z := by
  rw [swap]
  apply extend (bracket hy)
  · rw [swap]; exact edge_ok hz (le_min_iff.mp h).1
  · rw [swap]; exact edge_ok hz (le_min_iff.mp h).2

theorem band_ok (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z)
    (py : 0 < 1-y^2) : (band X Y Z).ok (gram x y z) := by
  have e := extend (t:=(corners X Y Z:ℝ) / ((Q:ℝ)*Q*Q)) (bracket hx)
    (strip_ok hy hz (min_le_left _ _)) (strip_ok hy hz (min_le_right _ _))
  have hp : (0:ℝ) < Q := by exact_mod_cast qp
  have e' := (div_le_iff₀ (by positivity : (0:ℝ) < (Q:ℝ)*Q*Q)).mp e
  have h1 := dp (a:=corners X Y Z) (mul_pos qp qp)
  rw [Int.cast_mul] at h1
  have small : gram x y z ≤ 1 := by
    unfold gram
    linarith only [sq_nonneg (x-y*z),sq_nonneg y,mul_nonneg py.le (sq_nonneg z)]
  constructor
  · change (↑(down (corners X Y Z) (Q*Q)):ℝ) ≤ gram x y z * 2^72
    rw [←qeq]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (Q:ℝ)*Q by positivity)
    linarith only [h1,e']
  · simp only [band,Int.cast_min]
    exact le_min (by rw [qeq]; exact mul_le_of_le_one_left (by positivity) small)
      (det_ok hx hy hz).2

end Thomson.Graph18.Joined.Polar
#print axioms Thomson.Graph18.Joined.Polar.band_ok
