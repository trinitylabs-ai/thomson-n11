import SideTrigRail
namespace Thomson.PackedShell.Rail
open Finset Thomson.DelaunayHandoff.ShellPhysical Frame33 Frame33.KL Domain Transfer
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

abbrev Vec := Fin 4 → Int
def sum3 (v : Fin 3 → Rg) := add (add (v 0) (v 1)) (v 2)
def sum4 (v : Fin 4 → Rg) := add (add (add (v 0) (v 1)) (v 2)) (v 3)
noncomputable def mid (v : Vec) (k : Fin 4) := (v k:ℝ) / G
def pos (p : Entry) (a : Vec) (i : Fin 11) (k : Fin 3) :=
  sum4 (fun j => times (cell (lBin p i k j)) (raw (a j)))
def speed2 (p : Entry) (a : Vec) (i : Fin 11) :=
  sum3 (fun k => times (pos p a i k) (pos p a i k))
def spot (p : Entry) (a : Vec) (i : Fin 11) (k : Fin 3) :=
  let v := trig (speed2 p a i)
  add (times v.1 (cell (cBin i k))) (times v.2 (pos p a i k))
def dotAt (p : Entry) (a : Vec) (i j : Fin 11) :=
  sum3 (fun k => times (spot p a i k) (spot p a j k))
def ready (p : Entry) (a : Vec) : Prop := ∀ i, (speed2 p a i).hi ≤ 4*G
instance (p : Entry) (a : Vec) : Decidable (ready p a) := by unfold ready; infer_instance
theorem sum_3 {v : Fin 3 → Rg} {x : Fin 3 → ℝ} (h : ∀ k, fits (v k) (x k)) :
    fits (sum3 v) (∑ k, x k) := by
  rw [Fin.sum_univ_three]
  exact plus (plus (h 0) (h 1)) (h 2)
theorem sum_4 {v : Fin 4 → Rg} {x : Fin 4 → ℝ} (h : ∀ k, fits (v k) (x k)) :
    fits (sum4 v) (∑ k, x k) := by
  rw [Fin.sum_univ_four]
  exact plus (plus (plus (h 0) (h 1)) (h 2)) (h 3)
theorem position {p : Entry} (hp : KL.valid p) (a : Vec) (i : Fin 11) (k : Fin 3) :
    fits (pos p a i k) (Archive.tangent (complete p (mid a)) i k) := by
  rw [lift_complete hp]
  exact sum_4 (v:=fun j => times (cell (lBin p i k j)) (raw (a j)))
    (x:=fun j => lift p i k j*mid a j)
    (fun j => product (at_bin (lift_bounds hp i k j)) (at_raw (a j)))

theorem speed_ok {p : Entry} (hp : KL.valid p) (a : Vec) (i : Fin 11) :
    fits (speed2 p a i) (speed (Archive.tangent (complete p (mid a)) i) ^ 2) := by
  rw [speed_sq]
  exact sum_3 (v:=fun k => times (pos p a i k) (pos p a i k))
    (x:=fun k => Archive.tangent (complete p (mid a)) i k ^ 2)
    (fun k => square (position hp a i k))
theorem slow {p : Entry} (hp : KL.valid p) {a : Vec} (ha : ready p a) (i : Fin 11) :
    speed (Archive.tangent (complete p (mid a)) i) ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  apply le_of_mul_le_mul_right _ posG
  refine (speed_ok hp a i).2.trans ?_
  have h := Int.cast_le (R:=ℝ) |>.mpr (ha i)
  simpa only [Int.cast_mul,Int.cast_ofNat,show (2:ℝ)^2=4 by norm_num] using h
theorem actual {p : Entry} (hp : KL.valid p) {a : Vec} (ha : ready p a)
    (i : Fin 11) (k : Fin 3) : fits (spot p a i k) (completed p (mid a) i k) := by
  have h := trig_ok (speed_ok hp a i) (Real.sqrt_nonneg _) (slow hp ha i)
  simp only [completed,Archive.chart,one_mul,expRow]
  exact plus (product h.1 (at_bin (center_bounds i k))) (product h.2 (position hp a i k))
theorem point {p : Entry} (hp : KL.valid p) {a : Vec} (ha : ready p a)
    (i j : Fin 11) : fits (dotAt p a i j) (dot (completed p (mid a) i) (completed p (mid a) j)) :=
  sum_3 (v:=fun k => times (spot p a i k) (spot p a j k))
    (x:=fun k => completed p (mid a) i k * completed p (mid a) j k)
    (fun k => product (actual hp ha i k) (actual hp ha j k))

def sample (t : Int) := small (raw (t*G)) 1000000
def cosineAt (t : Int) := (trig (times (sample t) (sample t))).1
theorem cos_ok {t : Int} (ht : 0 ≤ t) (hu : t ≤ 1000000) :
    fits (cosineAt t) (Real.cos ((t:ℝ)/1000000)) := by
  have h : fits (sample t) ((t:ℝ)/1000000) := by
    have h' := divide (at_raw (t*G)) (by norm_num : 0 < ((1000000:Int):ℝ))
    rw [Int.cast_mul,mul_div_cancel_right₀ _ posG.ne',Int.cast_ofNat] at h'
    exact h'
  have hl : 0 ≤ (t:ℝ) := by exact_mod_cast ht
  have hh : (t:ℝ) ≤ 1000000 := by exact_mod_cast hu
  exact (trig_ok (square h) (by positivity) (by linarith)).1
def enough (p : Entry) (a : Vec) (i j : Fin 11) (t : Int) : Prop :=
   0 ≤ t ∧ t ≤ 968050 ∧ (cosineAt t).hi ≤ (dotAt p a i j).lo
instance (p : Entry) (a : Vec) (i j : Fin 11) (t : Int) :
    Decidable (enough p a i j t) := by unfold enough;infer_instance

theorem separation : 968050/1000000 ≤ Real.arccos (566898/1000000) := by
  have h : 566898*G ≤ 1000000*(cosineAt 968050).lo := by decide +kernel
  have h1 := Int.cast_le (R:=ℝ) |>.mpr h
  have h2 := (cos_ok (t:=968050) (by decide) (by decide)).1
  simp only [Int.cast_ofNat,Int.cast_mul] at h1 h2
  have h3 : (566898:ℝ)/1000000 ≤ Real.cos (968050/1000000) := by
    apply le_of_mul_le_mul_right _ posG
    linarith only [h1,h2]
  have h4 := Real.antitone_arccos h3
  rwa [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_d2])] at h4
theorem gap {p : Entry} (hp : KL.valid p) {a : Vec} (ha : ready p a)
    {i j : Fin 11} {t : Int} (ht : enough p a i j t) :
    (968050 - (t:ℝ))/1000000 + angle (completed p (mid a) i) (completed p (mid a) j) ≤
    Real.arccos (566898/1000000) := by
  have hl : 0 ≤ (t:ℝ) := by exact_mod_cast ht.1
  have hh : (t:ℝ) ≤ 968050 := by exact_mod_cast ht.2.1
  have h := cos_ok ht.1 (le_trans ht.2.1 (by decide))
  have h' := (h.2.trans (Int.cast_le (R:=ℝ) |>.mpr ht.2.2)).trans (point hp ha i j).1
  have hc := Real.antitone_arccos (le_of_mul_le_mul_right h' posG)
  rw [Real.arccos_cos (by positivity) (by linarith [Real.pi_gt_d2])] at hc
  unfold angle
  linarith only [hc,separation]
end Thomson.PackedShell.Rail
#print axioms Thomson.PackedShell.Rail.gap
#print axioms Thomson.PackedShell.Rail.slow
