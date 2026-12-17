import ShellPhysicalKLMinorant
namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7400000
set_option maxRecDepth 12000
theorem coeff0 (u v a b c e : ℝ) :
    (PairDot.coef u v a b c e 0).1 = (1)*u^0*v^0*a := by
  norm_num [PairDot.coef] <;> ring

theorem coeff1 (u v a b c e : ℝ) :
    (PairDot.coef u v a b c e 1).1 = (1)*u^0*v^0*c + (1)*u^0*v^0*b := by
  norm_num [PairDot.coef] <;> ring

theorem coeff2 (u v a b c e : ℝ) :
    (PairDot.coef u v a b c e 2).1 = (-1)*u^0*v^1*a + (2)*u^0*v^0*e + (-1)*u^1*v^0*a := by
  norm_num [PairDot.coef] <;> ring

theorem coeff3 (u v a b c e : ℝ) :
    (PairDot.coef u v a b c e 3).1 = (-1)*u^0*v^1*c + (-3)*u^0*v^1*b + (-3)*u^1*v^0*c + (-1)*u^1*v^0*b := by
  norm_num [PairDot.coef] <;> ring

theorem coeff4 (u v a b c e : ℝ) :
    (PairDot.coef u v a b c e 4).1 = (1)*u^0*v^2*a + (-4)*u^0*v^1*e + (6)*u^1*v^1*a + (-4)*u^1*v^0*e + (1)*u^2*v^0*a := by
  norm_num [PairDot.coef] <;> ring

theorem coeff5 (u v a b c e : ℝ) :
    (PairDot.coef u v a b c e 5).1 = (1)*u^0*v^2*c + (5)*u^0*v^2*b + (10)*u^1*v^1*c + (10)*u^1*v^1*b + (5)*u^2*v^0*c + (1)*u^2*v^0*b := by
  norm_num [PairDot.coef] <;> ring

theorem coeff6 (u v a b c e : ℝ) :
    (PairDot.coef u v a b c e 6).1 = (-1)*u^0*v^3*a + (6)*u^0*v^2*e + (-15)*u^1*v^2*a + (20)*u^1*v^1*e + (-15)*u^2*v^1*a + (6)*u^2*v^0*e + (-1)*u^3*v^0*a := by
  norm_num [PairDot.coef] <;> ring

theorem coeff7 (u v a b c e : ℝ) :
    (PairDot.coef u v a b c e 7).1 = (-1)*u^0*v^3*c + (-7)*u^0*v^3*b + (-21)*u^1*v^2*c + (-35)*u^1*v^2*b + (-35)*u^2*v^1*c + (-21)*u^2*v^1*b + (-7)*u^3*v^0*c + (-1)*u^3*v^0*b := by
  norm_num [PairDot.coef] <;> ring

theorem coeff8 (u v a b c e : ℝ) :
    (PairDot.coef u v a b c e 8).1 = (1)*u^0*v^4*a + (-8)*u^0*v^3*e + (28)*u^1*v^3*a + (-56)*u^1*v^2*e + (70)*u^2*v^2*a + (-56)*u^2*v^1*e + (28)*u^3*v^1*a + (-8)*u^3*v^0*e + (1)*u^4*v^0*a := by
  norm_num [PairDot.coef] <;> ring
end
end Thomson.PackedShell.Stencil
