import GraphSeven

/-! Angular prices on a single face, checked on the entire unshifted Gram-positive box.
Order of dots x,y,z = e_ij,e_ik,e_jk. A,B,C respectively charge corners k,j,i.
A signed multiple m of the shifted determinant can be used at both center and derivative. -/

namespace Thomson.Graph18.FaceMVT
noncomputable section
open Real Set

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def gram (x y z : ℝ) : ℝ := 1+2*x*y*z-x^2-y^2-z^2

def rate (A B C U V W h m x y z : ℝ) : ℝ :=
  A*θ x y z + B*θ y x z + C*θ z x y + U*x + V*y + W*z + m*shifted h x y z

def slopeX (A B C U h m x y z : ℝ) : ℝ :=
  U + (-A*(1-x^2)+B*(z-x*y)+C*(y-x*z))/((1-x^2)*√(gram x y z)) +
    m*(2*((y-h)*(z-h)+(1-h)*(h-x)))

def path (a b t : ℝ) : ℝ := a + t*(b-a)

def Good (x y z : ℝ) : Prop :=
  0 < 1-x^2 ∧ 0 < 1-y^2 ∧ 0 < 1-z^2 ∧ 0 < gram x y z

variable {A B C U V W h m x y z x₀ y₀ z₀ : ℝ}

end
end Thomson.Graph18.FaceMVT
