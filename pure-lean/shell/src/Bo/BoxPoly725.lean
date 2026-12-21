import BoxBasic725
import BoxRun725
namespace Box725
open Real Anchor725 Thomson.Graph18.Joined.Envelope725
set_option maxHeartbeats 11000000
set_option maxRecDepth 32000
set_option Elab.async true
noncomputable section
variable {b : B} {x y z : ℝ}
def f0 (a : A) (x y z : ℝ) : ℝ :=
  ((((((((coef a.poly 15 : ℤ) : ℝ)*262144^3)+((a.z:ℝ)*((((coef a.poly 16 : ℤ) : ℝ)*262144^2)+((a.z:ℝ)*((((coef a.poly 17 : ℤ) : ℝ)*262144^1)+((a.z:ℝ)*(((coef a.poly 18 : ℤ) : ℝ)*262144^0)))))))+((a.y:ℝ)*(((((coef a.poly 19 : ℤ) : ℝ)*262144^2)+((a.z:ℝ)*((((coef a.poly 20 : ℤ) : ℝ)*262144^1)+((a.z:ℝ)*(((coef a.poly 21 : ℤ) : ℝ)*262144^0)))))+((a.y:ℝ)*(((((coef a.poly 22 : ℤ) : ℝ)*262144^1)+((a.z:ℝ)*(((coef a.poly 23 : ℤ) : ℝ)*262144^0)))+((a.y:ℝ)*(((coef a.poly 24 : ℤ) : ℝ)*262144^0)))))))+((secR 1 x a.x)*(((((coef a.poly 25 : ℤ) : ℝ)*262144^2)+((a.z:ℝ)*((((coef a.poly 26 : ℤ) : ℝ)*262144^1)+((a.z:ℝ)*(((coef a.poly 27 : ℤ) : ℝ)*262144^0)))))+((a.y:ℝ)*(((((coef a.poly 28 : ℤ) : ℝ)*262144^1)+((a.z:ℝ)*(((coef a.poly 29 : ℤ) : ℝ)*262144^0)))+((a.y:ℝ)*(((coef a.poly 30 : ℤ) : ℝ)*262144^0)))))))+((secR 2 x a.x)*(((((coef a.poly 31 : ℤ) : ℝ)*262144^1)+((a.z:ℝ)*(((coef a.poly 32 : ℤ) : ℝ)*262144^0)))+((a.y:ℝ)*(((coef a.poly 33 : ℤ) : ℝ)*262144^0)))))+((secR 3 x a.x)*(((coef a.poly 34 : ℤ) : ℝ)*262144^0)))
theorem m0_ok (a : A) (hx : b.x.has x) (hy : b.y.has y) (hz : b.z.has z) :
    (m0 a b).has (f0 a x y z) :=
  (plus_ok (plus_ok (plus_ok (plus_ok (plus_ok (ca_ok a.poly 15 3) (times_ok (scalar_ok a.z) (plus_ok (ca_ok a.poly 16 2) (times_ok (scalar_ok a.z) (plus_ok (ca_ok a.poly 17 1) (times_ok (scalar_ok a.z) (ca_ok a.poly 18 0))))))) (times_ok (scalar_ok a.y) (plus_ok (plus_ok (ca_ok a.poly 19 2) (times_ok (scalar_ok a.z) (plus_ok (ca_ok a.poly 20 1) (times_ok (scalar_ok a.z) (ca_ok a.poly 21 0))))) (times_ok (scalar_ok a.y) (plus_ok (plus_ok (ca_ok a.poly 22 1) (times_ok (scalar_ok a.z) (ca_ok a.poly 23 0))) (times_ok (scalar_ok a.y) (ca_ok a.poly 24 0))))))) (times_ok (sec_ok 1 (a.x) hx) (plus_ok (plus_ok (ca_ok a.poly 25 2) (times_ok (scalar_ok a.z) (plus_ok (ca_ok a.poly 26 1) (times_ok (scalar_ok a.z) (ca_ok a.poly 27 0))))) (times_ok (scalar_ok a.y) (plus_ok (plus_ok (ca_ok a.poly 28 1) (times_ok (scalar_ok a.z) (ca_ok a.poly 29 0))) (times_ok (scalar_ok a.y) (ca_ok a.poly 30 0))))))) (times_ok (sec_ok 2 (a.x) hx) (plus_ok (plus_ok (ca_ok a.poly 31 1) (times_ok (scalar_ok a.z) (ca_ok a.poly 32 0))) (times_ok (scalar_ok a.y) (ca_ok a.poly 33 0))))) (times_ok (sec_ok 3 (a.x) hx) (ca_ok a.poly 34 0)))
def f1 (a : A) (x y z : ℝ) : ℝ :=
  ((((((((coef a.poly 5 : ℤ) : ℝ)*262144^3)+((a.z:ℝ)*((((coef a.poly 6 : ℤ) : ℝ)*262144^2)+((a.z:ℝ)*((((coef a.poly 7 : ℤ) : ℝ)*262144^1)+((a.z:ℝ)*(((coef a.poly 8 : ℤ) : ℝ)*262144^0)))))))+(x*(((((coef a.poly 19 : ℤ) : ℝ)*262144^2)+((a.z:ℝ)*((((coef a.poly 20 : ℤ) : ℝ)*262144^1)+((a.z:ℝ)*(((coef a.poly 21 : ℤ) : ℝ)*262144^0)))))+(x*(((((coef a.poly 28 : ℤ) : ℝ)*262144^1)+((a.z:ℝ)*(((coef a.poly 29 : ℤ) : ℝ)*262144^0)))+(x*(((coef a.poly 33 : ℤ) : ℝ)*262144^0)))))))+((secR 1 y a.y)*(((((coef a.poly 9 : ℤ) : ℝ)*262144^2)+((a.z:ℝ)*((((coef a.poly 10 : ℤ) : ℝ)*262144^1)+((a.z:ℝ)*(((coef a.poly 11 : ℤ) : ℝ)*262144^0)))))+(x*(((((coef a.poly 22 : ℤ) : ℝ)*262144^1)+((a.z:ℝ)*(((coef a.poly 23 : ℤ) : ℝ)*262144^0)))+(x*(((coef a.poly 30 : ℤ) : ℝ)*262144^0)))))))+((secR 2 y a.y)*(((((coef a.poly 12 : ℤ) : ℝ)*262144^1)+((a.z:ℝ)*(((coef a.poly 13 : ℤ) : ℝ)*262144^0)))+(x*(((coef a.poly 24 : ℤ) : ℝ)*262144^0)))))+((secR 3 y a.y)*(((coef a.poly 14 : ℤ) : ℝ)*262144^0)))
theorem m1_ok (a : A) (hx : b.x.has x) (hy : b.y.has y) (hz : b.z.has z) :
    (m1 a b).has (f1 a x y z) :=
  (plus_ok (plus_ok (plus_ok (plus_ok (plus_ok (ca_ok a.poly 5 3) (times_ok (scalar_ok a.z) (plus_ok (ca_ok a.poly 6 2) (times_ok (scalar_ok a.z) (plus_ok (ca_ok a.poly 7 1) (times_ok (scalar_ok a.z) (ca_ok a.poly 8 0))))))) (times_ok hx (plus_ok (plus_ok (ca_ok a.poly 19 2) (times_ok (scalar_ok a.z) (plus_ok (ca_ok a.poly 20 1) (times_ok (scalar_ok a.z) (ca_ok a.poly 21 0))))) (times_ok hx (plus_ok (plus_ok (ca_ok a.poly 28 1) (times_ok (scalar_ok a.z) (ca_ok a.poly 29 0))) (times_ok hx (ca_ok a.poly 33 0))))))) (times_ok (sec_ok 1 (a.y) hy) (plus_ok (plus_ok (ca_ok a.poly 9 2) (times_ok (scalar_ok a.z) (plus_ok (ca_ok a.poly 10 1) (times_ok (scalar_ok a.z) (ca_ok a.poly 11 0))))) (times_ok hx (plus_ok (plus_ok (ca_ok a.poly 22 1) (times_ok (scalar_ok a.z) (ca_ok a.poly 23 0))) (times_ok hx (ca_ok a.poly 30 0))))))) (times_ok (sec_ok 2 (a.y) hy) (plus_ok (plus_ok (ca_ok a.poly 12 1) (times_ok (scalar_ok a.z) (ca_ok a.poly 13 0))) (times_ok hx (ca_ok a.poly 24 0))))) (times_ok (sec_ok 3 (a.y) hy) (ca_ok a.poly 14 0)))
def f2 (a : A) (x y z : ℝ) : ℝ :=
  ((((((((coef a.poly 1 : ℤ) : ℝ)*262144^3)+(y*((((coef a.poly 6 : ℤ) : ℝ)*262144^2)+(y*((((coef a.poly 10 : ℤ) : ℝ)*262144^1)+(y*(((coef a.poly 13 : ℤ) : ℝ)*262144^0)))))))+(x*(((((coef a.poly 16 : ℤ) : ℝ)*262144^2)+(y*((((coef a.poly 20 : ℤ) : ℝ)*262144^1)+(y*(((coef a.poly 23 : ℤ) : ℝ)*262144^0)))))+(x*(((((coef a.poly 26 : ℤ) : ℝ)*262144^1)+(y*(((coef a.poly 29 : ℤ) : ℝ)*262144^0)))+(x*(((coef a.poly 32 : ℤ) : ℝ)*262144^0)))))))+((secR 1 z a.z)*(((((coef a.poly 2 : ℤ) : ℝ)*262144^2)+(y*((((coef a.poly 7 : ℤ) : ℝ)*262144^1)+(y*(((coef a.poly 11 : ℤ) : ℝ)*262144^0)))))+(x*(((((coef a.poly 17 : ℤ) : ℝ)*262144^1)+(y*(((coef a.poly 21 : ℤ) : ℝ)*262144^0)))+(x*(((coef a.poly 27 : ℤ) : ℝ)*262144^0)))))))+((secR 2 z a.z)*(((((coef a.poly 3 : ℤ) : ℝ)*262144^1)+(y*(((coef a.poly 8 : ℤ) : ℝ)*262144^0)))+(x*(((coef a.poly 18 : ℤ) : ℝ)*262144^0)))))+((secR 3 z a.z)*(((coef a.poly 4 : ℤ) : ℝ)*262144^0)))
theorem m2_ok (a : A) (hx : b.x.has x) (hy : b.y.has y) (hz : b.z.has z) :
    (m2 a b).has (f2 a x y z) :=
  (plus_ok (plus_ok (plus_ok (plus_ok (plus_ok (ca_ok a.poly 1 3) (times_ok hy (plus_ok (ca_ok a.poly 6 2) (times_ok hy (plus_ok (ca_ok a.poly 10 1) (times_ok hy (ca_ok a.poly 13 0))))))) (times_ok hx (plus_ok (plus_ok (ca_ok a.poly 16 2) (times_ok hy (plus_ok (ca_ok a.poly 20 1) (times_ok hy (ca_ok a.poly 23 0))))) (times_ok hx (plus_ok (plus_ok (ca_ok a.poly 26 1) (times_ok hy (ca_ok a.poly 29 0))) (times_ok hx (ca_ok a.poly 32 0))))))) (times_ok (sec_ok 1 (a.z) hz) (plus_ok (plus_ok (ca_ok a.poly 2 2) (times_ok hy (plus_ok (ca_ok a.poly 7 1) (times_ok hy (ca_ok a.poly 11 0))))) (times_ok hx (plus_ok (plus_ok (ca_ok a.poly 17 1) (times_ok hy (ca_ok a.poly 21 0))) (times_ok hx (ca_ok a.poly 27 0))))))) (times_ok (sec_ok 2 (a.z) hz) (plus_ok (plus_ok (ca_ok a.poly 3 1) (times_ok hy (ca_ok a.poly 8 0))) (times_ok hx (ca_ok a.poly 18 0))))) (times_ok (sec_ok 3 (a.z) hz) (ca_ok a.poly 4 0)))

theorem polynomial (a : A) (x y z : ℝ) :
    (quartic a.poly (x/262144) (y/262144) (z/262144) - val0 a) * 2^144 =
      f0 a x y z*(x-a.x) + f1 a x y z*(y-a.y) + f2 a x y z*(z-a.z) := by
  rw [←quartic0]
  unfold quartic coord f0 f1 f2
  simp only [secR]
  ring
end
end Box725
#print axioms Box725.polynomial
