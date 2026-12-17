import SideSpot
namespace Thomson.PackedShell.Rail
open Finset Thomson.DelaunayHandoff.ShellPhysical Frame33 Frame33.KL Domain Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

def unitFrac (a b : Int) := small (raw (a*G)) b
theorem frac_ok (a : Int) {b : Int} (hb : 0 < (b:ℝ)) :
    fits (unitFrac a b) ((a:ℝ)/b) := by
  have h := divide (at_raw (a*G)) hb
  rw [Int.cast_mul,mul_div_cancel_right₀ _ posG.ne'] at h
  exact h
def lam := unitFrac 9999999999 10000000000
theorem lam_ok : fits lam lambda := by
  simpa only [Domain.lambda,Int.cast_ofNat] using
    frac_ok 9999999999 (by norm_num : 0 < ((10000000000:Int):ℝ))
def actualK (p : Entry) (i j : Fin 4) := if i=j then add (cell (kBin p i j)) lam else cell (kBin p i j)
def radialK (p : Entry) (c : Vec) (i : Fin 4) :=
  sum4 (fun j => times (actualK p i j) (raw (c j)))
noncomputable def axisK (p : Entry) (c : Vec) (i : Fin 4) := ∑ j, K p i j * mid c j
def massK (p : Entry) (c : Vec) := sum4 (fun i => times (raw (c i)) (radialK p c i))
theorem goodK {p : Entry} (hp : KL.valid p) (i j : Fin 4) :
    fits (actualK p i j) (K p i j) := by
  have h := at_bin (K_bounds hp i j)
  by_cases he : i=j
  · rw [actualK,if_pos he]
    rw [if_pos he] at h
    simpa only [sub_add_cancel] using plus h lam_ok
  · rw [actualK,if_neg he]
    simpa only [if_neg he,sub_zero] using h
theorem radial_ok {p : Entry} (hp : KL.valid p) (c : Vec) (i : Fin 4) :
    fits (radialK p c i) (axisK p c i) :=
  sum_4 (v:=fun j => times (actualK p i j) (raw (c j)))
    (x:=fun j => K p i j * mid c j) (fun j => product (goodK hp i j) (at_raw _))
theorem mass_ok {p : Entry} (hp : KL.valid p) (c : Vec) :
    fits (massK p c) (price p (mid c)) :=
  sum_4 (v:=fun i => times (raw (c i)) (radialK p c i))
    (x:=fun i => mid c i * axisK p c i) (fun i => product (at_raw _) (radial_ok hp c i))
def scaleH := unitFrac 24830280 33554432
noncomputable def rH : ℝ := 24830280/33554432
theorem h_ok : fits scaleH rH := by
  simpa only [rH,Int.cast_ofNat] using frac_ok 24830280 (by norm_num : 0 < ((33554432:Int):ℝ))
def sqH := times scaleH scaleH
def twice (a : Rg) := add a a
theorem doubles {a : Rg} {x : ℝ} (h : fits a x) : fits (twice a) (2*x) := by
  rw [two_mul]; exact plus h h
def lev (s : Int) := sample (968050-s)
noncomputable def drift (s : Int) := (968050 - (s:ℝ))/1000000
theorem lev_ok (s : Int) : fits (lev s) (drift s) := by
  simpa only [lev,sample,unitFrac,drift,Int.cast_sub,Int.cast_ofNat] using
    frac_ok (968050-s) (by norm_num : 0 < ((1000000:Int):ℝ))
def saved (s t : Int) :=
  times lam (small (add (times (lev s) (lev s)) (times (lev t) (lev t))) 2)
noncomputable def saving (s t : Int) := lambda * ((drift s ^ 2 + drift t ^ 2)/2)
theorem saving_ok (s t : Int) : fits (saved s t) (saving s t) := by
  have h := plus (square (lev_ok s)) (square (lev_ok t))
  have h' := divide h (by norm_num : 0 < ((2:Int):ℝ))
  rw [Int.cast_ofNat] at h'
  exact product lam_ok h'
def coeff (p : Entry) (c b : Vec) (i : Fin 4) :=
  twice (add (times sqH (raw (b i))) (times scaleH (radialK p c i)))
noncomputable def slope (p : Entry) (c b : Vec) (i : Fin 4) :=
  2*(rH^2 * mid b i + rH * axisK p c i)
theorem coeff_ok {p : Entry} (hp : KL.valid p) (c b : Vec) (i : Fin 4) :
    fits (coeff p c b i) (slope p c b i) :=
  doubles (plus (product (square h_ok) (at_raw _)) (product h_ok (radial_ok hp c i)))
def offsetBox (p : Entry) (c : Vec) (d s t : Int) :=
  add (add (add (twice (times sqH (raw d))) (neg sqH)) (neg (massK p c))) (saved s t)
noncomputable def fixedPart (p : Entry) (c : Vec) (d s t : Int) :=
  2*(rH^2*((d:ℝ)/G)) + -(rH^2) + -(price p (mid c)) + saving s t
theorem fixed_ok {p : Entry} (hp : KL.valid p) (c : Vec) (d s t : Int) :
    fits (offsetBox p c d s t) (fixedPart p c d s t) :=
  plus (plus (plus (doubles (product (square h_ok) (at_raw d))) (minus (square h_ok)))
    (minus (mass_ok hp c))) (saving_ok s t)
def norm1 (x : Rg) := max (-x.lo) x.hi
def feasible (p : Entry) (c b : Vec) (d s t : Int) : Prop :=
  (∑ i, norm1 (coeff p c b i)) ≤ (offsetBox p c d s t).lo
instance (p : Entry) (c b : Vec) (d s t : Int) : Decidable (feasible p c b d s t) := by
  unfold feasible; infer_instance
theorem allowance {a : Rg} {x y : ℝ} (hx : fits a x) (hy : |y| ≤ 1) :
    -(norm1 a:ℝ) ≤ x*y*G := by
  have hn : |x*G| ≤ (norm1 a:ℝ) := by
    simp only [norm1,Int.cast_max,Int.cast_neg]
    rw [abs_le]
    exact ⟨neg_le.mp (le_max_of_le_left (neg_le_neg hx.1)),le_max_of_le_right hx.2⟩
  have h := (mul_le_of_le_one_right (abs_nonneg (x*G)) hy).trans hn
  rw [← abs_mul,mul_right_comm] at h
  exact (abs_le.mp h).1

theorem fund {p : Entry} (hp : KL.valid p) {c b : Vec} {d s t : Int} (h : feasible p c b d s t)
    {u : Fin 4 → ℝ} (hu : ∀ i, |u i| ≤ 1) :
    0 ≤ fixedPart p c d s t + ∑ i, slope p c b i * u i := by
  have hm := Finset.sum_le_sum (s:=univ) (fun i _ => allowance (coeff_ok hp c b i) (hu i))
  rw [Finset.sum_neg_distrib,← Finset.sum_mul] at hm
  have hn := Int.cast_le (R:=ℝ) |>.mpr h
  rw [Int.cast_sum] at hn
  have h0 := (fixed_ok hp c d s t).1
  apply le_of_mul_le_mul_right _ posG
  rw [zero_mul,add_mul]
  linarith only [hm,hn,h0]
end Thomson.PackedShell.Rail
#print axioms Thomson.PackedShell.Rail.fund
