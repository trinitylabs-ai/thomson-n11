import EarlyJetDomain
namespace Thomson.PackedShell.Rail
open Thomson.DelaunayHandoff.ShellPhysical Frame33 Frame33.KL Domain
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

structure Rg where
  lo : Int
  hi : Int
def fits (b : Rg) (x : ℝ) : Prop := (b.lo:ℝ) ≤ x*G ∧ x*G ≤ (b.hi:ℝ)
def raw (a : Int) : Rg := ⟨a,a⟩
def cell (a : Int) : Rg := ⟨loZ a,hiZ a⟩
def add (a b : Rg) : Rg := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : Rg) : Rg := ⟨-a.hi,-a.lo⟩
def small (a : Rg) (k : Int) : Rg := ⟨a.lo/k,-((-a.hi)/k)⟩
def times (a b : Rg) : Rg :=
  small ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
         max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩ G
def blur (a : Rg) : Rg := ⟨-a.hi,a.hi⟩
theorem at_raw (a : Int) : fits (raw a) ((a:ℝ)/G) := by
  rw [fits,div_mul_cancel₀ _ posG.ne']
  exact ⟨le_rfl,le_rfl⟩
theorem at_bin {t : Int} {x : ℝ} (h : bounds t x) : fits (cell t) x :=
  ⟨(div_le_iff₀ posG).mp h.1,(le_div_iff₀ posG).mp h.2⟩
theorem one : fits (raw G) 1 := by simpa only [div_self posG.ne'] using at_raw G
theorem plus {a b : Rg} {x y : ℝ} (hx : fits a x) (hy : fits b y) : fits (add a b) (x+y) := by
  simp only [fits,add,Int.cast_add,add_mul]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩
theorem minus {a : Rg} {x : ℝ} (hx : fits a x) : fits (neg a) (-x) := by
  simp only [fits,neg,Int.cast_neg,neg_mul]
  exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem round {u k : Int} {x : ℝ} (hk : 0 < (k:ℝ)) (h : (u:ℝ) ≤ x*k) :
    ((u/k:Int):ℝ) ≤ x := by
  apply le_of_mul_le_mul_right _ hk
  refine le_trans ?_ h
  exact_mod_cast Int.ediv_mul_le u (by exact_mod_cast hk.ne' : k ≠ 0)

theorem rescale {b : Rg} {x : ℝ} {k : Int} (hk : 0 < (k:ℝ))
    (l : (b.lo:ℝ) ≤ x*G*k) (h : x*G*k ≤ (b.hi:ℝ)) : fits (small b k) x := by
  refine ⟨round hk l,?_⟩
  have hh : ((-b.hi:Int):ℝ) ≤ -(x*G)*k := by rw [Int.cast_neg,neg_mul];exact neg_le_neg h
  simp only [small,Int.cast_neg]
  exact le_neg.mp (round hk hh)

theorem divide {b : Rg} {x : ℝ} (hb : fits b x) {k : Int} (hk : 0 < (k:ℝ)) :
    fits (small b k) (x/k) := by
  apply rescale hk
  · rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hk.ne'];exact hb.1
  · rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hk.ne'];exact hb.2

theorem product {a b : Rg} {x y : ℝ} (hx : fits a x) (hy : fits b y) :
    fits (times a b) (x*y) := by
  have lo := Gate.prod_limits hy.1 hy.2 (a.lo:ℝ)
  have hi := Gate.prod_limits hy.1 hy.2 (a.hi:ℝ)
  simp only [mul_comm _ (a.lo:ℝ)] at lo
  simp only [mul_comm _ (a.hi:ℝ)] at hi
  have w := Gate.prod_limits hx.1 hx.2 (y*G)
  have he : x*y*G*G=x*G*(y*G) := by ring
  unfold times
  apply rescale posG
  · simp only [Int.cast_min,Int.cast_mul,he]
    exact (min_le_min lo.1 hi.1).trans w.1
  · simp only [Int.cast_max,Int.cast_mul,he]
    exact w.2.trans (max_le_max lo.2 hi.2)

theorem square {a : Rg} {x : ℝ} (hx : fits a x) : fits (times a a) (x^2) := by
  rw [sq];exact product hx hx
theorem pad {a : Rg} {x y : ℝ} (hx : fits a x) (hy : |y| ≤ x) : fits (blur a) y := by
  have h := (mul_le_mul_of_nonneg_right hy posG.le).trans hx.2
  rw [←show |y * (G:ℝ)| = |y| * G by rw [abs_mul,abs_of_pos posG]] at h
  simpa only [fits,blur,Int.cast_neg] using abs_le.mp h
end Thomson.PackedShell.Rail
#print axioms Thomson.PackedShell.Rail.product
#print axioms Thomson.PackedShell.Rail.pad
