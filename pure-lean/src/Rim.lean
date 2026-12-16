import FanComb

namespace Thomson.G260
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open Thomson.Sectors Thomson.Graph18 Real
open InnerProductGeometry RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

def cap : ℝ := 5667263/10000000

theorem form_nonpos (A B C D x y z : ℝ) (hA : 0 < A) (hB : 0 < A^2-B^2)
    (hn : 0 < x+y+z)
    (h : A*(x^2+y^2+z^2)+2*(B*x*y+C*x*z+D*y*z) ≤ 0) :
    A^3 + 2*B*C*D - A*(B^2+C^2+D^2) ≤ 0 := by
  by_contra! hp
  have sum : (A^2-B^2)*(A*x+B*y+C*z)^2 + ((A^2-B^2)*y+(A*D-B*C)*z)^2 +
      A*(A^3+2*B*C*D-A*(B^2+C^2+D^2))*z^2 ≤ 0 := by
    linear_combination (A*(A^2-B^2))*h
  have h1 := mul_nonneg hB.le (sq_nonneg (A*x+B*y+C*z))
  have h2 := sq_nonneg ((A^2-B^2)*y+(A*D-B*C)*z)
  have hz : z=0 := by
    by_contra nz
    linarith only [sum,h1,h2,mul_pos (mul_pos hA hp) (sq_pos_of_ne_zero nz)]
  subst z
  simp only [mul_zero,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at sum h1
  have hy : y=0 := by
    by_contra ny
    linarith only [sum,h1,sq_pos_of_ne_zero (mul_ne_zero hB.ne' ny)]
  subst y
  simp only [mul_zero,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at hn sum
  exact (mul_pos hB (sq_pos_of_ne_zero (mul_pos hA hn).ne')).not_ge sum

variable {p : Configuration 11} {a b c d : Idx}
def Rim (p : Configuration 11) (a b d : Idx) : Prop :=
  shifted (cap^2) (dot (p a) (p b)) (dot (p a) (p d)) (dot (p b) (p d)) ≤ 0

/-- Only the relevant shifted Gram test is needed for the virtual face.
The barycentric relation and the original cap suffice, without a lifted hull. -/
theorem PosComb.rim (h : PosComb p c a b d) (hs : OnUnitSphere p)
    (ca : Near p c a) (cb : Near p c b) (cd : Near p c d) (ab : Near p a b) :
    Rim p a b d := by
  obtain ⟨x,y,z,hx,hy,hz,eq⟩ := h
  have hi := congrArg (fun q => ⟪pt p c,q⟫) eq
  simp only [inner_add_right,real_inner_smul_right,pt_dot,unit_dot hs] at hi
  have hs1 : 1 ≤ cap * (x+y+z) := by
    unfold cap
    linarith only [hi,mul_le_mul_of_nonneg_left ca.2 hx,mul_le_mul_of_nonneg_left cb.2 hy,
      mul_le_mul_of_nonneg_left cd.2 hz]
  have hn : 0 < x+y+z := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hs1)
    (by norm_num [cap])
  have hw := congrArg (fun q => ⟪q,q⟫) eq
  simp only [inner_add_left,inner_add_right,real_inner_smul_right,real_inner_smul_left,
    pt_dot,unit_dot hs,dot_comm' (p b) (p a),dot_comm' (p d) (p a),dot_comm' (p d) (p b)] at hw
  have f := form_nonpos (1-cap^2) (dot (p a) (p b)-cap^2) (dot (p a) (p d)-cap^2)
    (dot (p b) (p d)-cap^2) x y z (by norm_num [cap]) (by
       unfold cap
       nlinarith only [ab.1,ab.2]) hn (by
    have h2 := pow_le_pow_left₀ zero_le_one hs1 2
    linear_combination h2 - hw)
  unfold Rim shifted
  linear_combination f

end
end Thomson.G260
#print axioms Thomson.G260.PosComb.rim
