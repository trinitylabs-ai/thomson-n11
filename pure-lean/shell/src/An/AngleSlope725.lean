import FaceMVT
import FineAngle
import Angular725

/- One derivative rule for both angular functions. Work with the
   difference along the *same* segment. The polynomial may already
   include any nonnegative fee and a multiple of the shifted determinant. -/
namespace Thomson.Graph18.Joined.Envelope725
open Real Set
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
set_option Elab.async true

def ang (n v : ℝ) : ℝ := arccos (n / √v)
def speed (n v dn dv : ℝ) : ℝ := (n * dv - 2 * dn * v) / (2 * v * √(v-n^2))

theorem diff {N V : ℝ → ℝ} {t a b : ℝ} (hn : HasDerivAt N a t)
    (hv : HasDerivAt V b t) (h : 0 < V t - N t ^ 2) :
    HasDerivAt (fun r => ang (N r) (V r)) (speed (N t) (V t) a b) t := by
  have hV : 0 < V t := lt_of_le_of_lt (sq_nonneg _) (sub_pos.mp h)
  have hd := Real.sqrt_pos.mpr hV
  have hD := Real.sqrt_pos.mpr h
  have hq := hn.fun_div (hv.sqrt hV.ne') hd.ne'
  let q := N t / √(V t)
  have eq : 1 - q^2 = (V t - N t ^ 2) / V t := by
    unfold q
    rw [div_pow, Real.sq_sqrt hV.le,sub_div,div_self hV.ne']
  have pos : 0 < 1 - q^2 := eq.symm ▸ div_pos h hV
  have hl : q ≠ -1 := by intro e;rw [e] at pos;norm_num at pos
  have hr : q ≠ 1 := by intro e;rw [e] at pos;norm_num at pos
  have hh := (Real.hasDerivAt_arccos hl hr).comp t hq
  rw [eq, Real.sqrt_div h.le] at hh
  convert hh using 1
  simp only [speed,Pi.mul_apply,Pi.sub_apply]
  field_simp
  simp only [Real.sq_sqrt hV.le]
  ring

/-- A reusable one-sided comparison. The sign is +1 for a lower
    spherical or chord model and -1 for an upper spherical model. -/
theorem along {N V P n v p : ℝ → ℝ} {σ e : ℝ}
    (hn : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt N (n t) t)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (v t) t)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt P (p t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, 0 < V t - N t ^ 2)
    (center : e ≤ σ * (ang (N 0) (V 0) - P 0))
    (bound : ∀ t ∈ Ioo (0:ℝ) 1,
      -e ≤ σ * (speed (N t) (V t) (n t) (v t) - p t)) :
    0 ≤ σ * (ang (N 1) (V 1) - P 1) := by
  let f := fun t => σ * (ang (N t) (V t) - P t)
  let d := fun t => σ * (speed (N t) (V t) (n t) (v t) - p t)
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (d t) t := by
    intro t ht
    exact ((diff (hn t ht) (hv t ht) (hg t ht)).sub (hp t ht)).const_mul σ
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  have hb : -e ≤ d t := bound t ht
  rw [h] at hb
  simp only [f,sub_zero,div_one] at hb
  linarith only [center,hb]

def top (chord : Bool) (x y z : ℝ) : ℝ :=
  if chord then 1 + z - x - y else z - x*y
def bottom (chord : Bool) (x y : ℝ) : ℝ :=
  if chord then 4*((1-x)*(1-y)) else (1-x^2)*(1-y^2)

theorem gram (x y z : ℝ) :
    bottom false x y - top false x y z ^ 2 = Thomson.Graph18.FaceMVT.gram x y z := by
  simp only [bottom,top,Bool.false_eq_true,if_false,Thomson.Graph18.FaceMVT.gram]
  ring

theorem chord (x y z : ℝ) :
    bottom true x y - top true x y z ^ 2 =
    Thomson.Graph18.FaceMVT.gram x y z + 2*(1-x)*(1-y)*(1-z) := by
  simp only [bottom,top,if_true,Thomson.Graph18.FaceMVT.gram]
  ring

theorem chordAngle (x y z : ℝ) : ang (top true x y z) (bottom true x y) =
    Real.arccos (Angular.chordCos z x y) := by
  simp [ang,top,bottom,Angular.chordCos]
  <;> ring_nf

theorem symmetric (b : Bool) (x y z : ℝ) :
    ang (top b x y z) (bottom b x y) = ang (top b y x z) (bottom b y x) := by
  cases b <;> simp [top,bottom] <;> congr 1 <;> ring
end
end Thomson.Graph18.Joined.Envelope725
#print axioms Thomson.Graph18.Joined.Envelope725.along
#print axioms Thomson.Graph18.Joined.Envelope725.chordAngle
#print axioms Thomson.Graph18.Joined.Envelope725.symmetric

