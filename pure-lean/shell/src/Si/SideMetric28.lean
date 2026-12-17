import SideBandPrice

namespace Thomson.PackedShell.Ell28
open Finset Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 16000

def form (x : Fin 4 → ℝ) : ℝ :=
  (4095/4096)*localNorm x + (46/256)*(x 0-x 2)^2 +
  (38/256)*((x 1)^2+(x 3)^2) + (34/256)*x 1*x 3

def coarse : Fin 4 → Fin 4 → ℤ :=
  ![![1190750,2925,-190750,1736],
    ![2925,1161731,-2925,67188],
    ![-190750,-2925,1190750,-1736],
    ![1736,67188,-1736,1159447]]

theorem table : ∀ i j, let t := kBin (pick 28) i j
    let c := coarse i j - (if i = j then 1000000 else 0)
    (c - 1)*1099511627776 ≤ 1000000*loZ t ∧
    1000000*hiZ t ≤ (c + 1)*1099511627776 := by decide +kernel

theorem closeK (i j : Fin 4) :
    |K (pick 28) i j - (coarse i j:ℝ)/1000000| ≤ 2/1000000 := by
  have h := K_bounds (valid_pick 28) i j
  unfold Domain.bounds at h
  have h₁ := Int.cast_le (R:=ℝ) |>.mpr (table i j).1
  have h₂ := Int.cast_le (R:=ℝ) |>.mpr (table i j).2
  by_cases eq : i = j <;>
    simp only [eq, if_true, if_false, G, Domain.lambda] at h h₁ h₂ ⊢ <;>
    push_cast at h h₁ h₂ <;> rw [abs_le] <;> constructor <;> linarith only [h,h₁,h₂]

def rounded (x : Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, ((coarse i j:ℝ)/1000000*x i*x j - (x i^2+x j^2)/1000000)

theorem rounded_le (x : Fin 4 → ℝ) : rounded x ≤ Domain.price (pick 28) x := by
  unfold rounded Domain.price
  refine sum_le_sum (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine sum_le_sum (fun j _ => ?_)
  have h := mul_le_mul_of_nonneg_right (closeK i j) (abs_nonneg (x i*x j))
  rw [← abs_mul,abs_mul (x i) (x j)] at h
  have he := (abs_le.mp h).1
  have ha := sq_nonneg (|x i| - |x j|)
  rw [sub_sq,sq_abs,sq_abs] at ha
  linarith only [he,ha]

theorem form_le_rounded (x : Fin 4 → ℝ) : form x ≤ rounded x := by
  have z00 : coarse 0 0 = (1190750:ℤ) := by decide
  have z01 : coarse 0 1 = (2925:ℤ) := by decide
  have z02 : coarse 0 2 = (-190750:ℤ) := by decide
  have z03 : coarse 0 3 = (1736:ℤ) := by decide
  have z10 : coarse 1 0 = (2925:ℤ) := by decide
  have z11 : coarse 1 1 = (1161731:ℤ) := by decide
  have z12 : coarse 1 2 = (-2925:ℤ) := by decide
  have z13 : coarse 1 3 = (67188:ℤ) := by decide
  have z20 : coarse 2 0 = (-190750:ℤ) := by decide
  have z21 : coarse 2 1 = (-2925:ℤ) := by decide
  have z22 : coarse 2 2 = (1190750:ℤ) := by decide
  have z23 : coarse 2 3 = (-1736:ℤ) := by decide
  have z30 : coarse 3 0 = (1736:ℤ) := by decide
  have z31 : coarse 3 1 = (67188:ℤ) := by decide
  have z32 : coarse 3 2 = (-1736:ℤ) := by decide
  have z33 : coarse 3 3 = (1159447:ℤ) := by decide
  simp only [form,localNorm,rounded,Fin.sum_univ_four,z00,z01,z02,z03,z10,z11,z12,z13,z20,z21,z22,z23,z30,z31,z32,z33]
  push_cast
  linarith only [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3),
    sq_nonneg (x 0-x 2), sq_nonneg (x 0-x 2+x 1),sq_nonneg (x 0-x 2+x 3),
    sq_nonneg (x 1+x 3)]

theorem projected (v : Fin 19 → ℝ) :
    form (project (pick 28) v) ≤ ∑ i, v i^2 :=
  (form_le_rounded _).trans ((rounded_le _).trans (minimal (valid_pick 28) v))

theorem divided (v : Fin 19 → ℝ) {h : ℝ} (hh : 0 < h) (hb : (∑ i, v i^2) ≤ h^2) :
    form (fun i => project (pick 28) v i / h) ≤ 1 := by
  have hq := (div_le_one (by positivity : 0 < h^2)).mpr ((projected v).trans hb)
  refine le_trans (le_of_eq ?_) hq
  simp only [form,localNorm,Fin.sum_univ_four]
  field_simp
  <;> ring
end
end Thomson.PackedShell.Ell28
#print axioms Thomson.PackedShell.Ell28.divided
