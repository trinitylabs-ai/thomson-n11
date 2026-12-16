import GridSound
import SignedFitInt

/-! Simultaneously check both signs in the same physical coordinate, with
a single proof of the closed support. The positive chord assumption is
separate from the polynomial tests, so no squaring ambiguity can enter. -/
namespace Thomson.GridPoly.SignedFit
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

def q1 (x : ℝ) := val cs1 x / (den1:ℝ)
def q3 (x : ℝ) := val cs3 x / (den3:ℝ)
def e1 := ev eps1 0
def e3 := ev eps3 0

theorem box {y : ℝ} (lo : ((916500:Int):ℝ) < y) (hi : y ≤ ((2000000:Int):ℝ))
    {f : Form} {g : Int} {p : Poly} {ends : List Int} (hb : scaled f g p = true)
    (hc : chain p 2000000 916500 ends = true) : 0 ≤ ev f y :=
  scaled_sound _ _ _ hb y (chain_closed _ _ _ _ hc y lo hi)

theorem sandwich (x r e : ℝ) (hr : 0 < r)
    (u : 0 ≤ (x+e)*r-1) (l : 0 ≤ 1-(x-e)*r) : |x-1/r| ≤ e := by
  rw [abs_le]
  have hh : 1/r ≤ x+e := (div_le_iff₀ hr).mpr (sub_nonneg.mp u)
  have hl : x-e ≤ 1/r := (le_div_iff₀ hr).mpr (sub_nonneg.mp l)
  constructor <;> linarith only [hh,hl]

theorem both {x d : ℝ} (lo : -1 ≤ x) (hi : x ≤ 29/50)
    (hd : 0 < d) (h : d^2 = 2-2*x) :
    |q1 x - 1/d| ≤ e1 ∧ |q3 x - 1/d^3| ≤ e3 := by
  let y := d*1000000
  have hl : ((916500:Int):ℝ) < y := by
    dsimp [y];norm_num;nlinarith only [h,hi,hd]
  have hu : y ≤ ((2000000:Int):ℝ) := by
    dsimp [y];norm_num;nlinarith only [h,lo,hd]
  have hw : ev w y = d := by rw [w,ev_x _ (by decide)];dsimp [y];norm_num
  have ht : ev t y = x := by
    rw [t,ev_minus,ev_prod,ev_sq,hw,h,ev_c _ _ (by decide),ev_c _ _ (by decide)]
    push_cast;ring
  have hu1 := box hl hu Upper1.bind Upper1.passes
  have hl1 := box hl hu Lower1.bind Lower1.passes
  have hu3 := box hl hu Upper3.bind Upper3.passes
  have hl3 := box hl hu Lower3.bind Lower3.passes
  have hf1 : ev fit1 y = q1 x := by rw [fit1,ev_frac _ _ (by decide),ht];rfl
  have hf3 : ev fit3 y = q3 x := by rw [fit3,ev_frac _ _ (by decide),ht];rfl
  have he1 : ev eps1 y = e1 := by simp [ev,e1,eps1,C,val]
  have he3 : ev eps3 y = e3 := by simp [ev,e3,eps3,C,val]
  have one : ev (C 1) y = 1 := by rw [ev_c _ _ (by decide)]; norm_num
  simp only [Upper1.f,Lower1.f,Upper3.f,Lower3.f,power1,power3,ev_minus,ev_plus,
    ev_prod,ev_cube,hw,hf1,hf3,he1,he3,one] at hu1 hl1 hu3 hl3
  exact ⟨sandwich _ _ _ hd hu1 hl1,sandwich _ _ _ (pow_pos hd 3) hu3 hl3⟩

end
end Thomson.GridPoly.SignedFit
#print axioms Thomson.GridPoly.SignedFit.both
