import FreePath725
import BoxRun725
import Fix
namespace Box725
open Real Anchor725 Thomson.Graph18.Joined.Envelope725
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option Elab.async true
noncomputable section

def I.has (u : I) (x : ℝ) : Prop := (u.l:ℝ) ≤ x ∧ x ≤ (u.h:ℝ)
def secR (n : ℕ) (x c : ℝ) : ℝ :=
  match n with
  | 0 => 1
  | k+1 => c^(k+1) + x * secR k x c
variable {a b : I} {x y : ℝ}

theorem scalar_ok (c : ℤ) : (scalar c).has c := ⟨le_rfl,le_rfl⟩
theorem ca_ok (p j d : ℕ) : (ca p j d).has (((coef p j:ℤ):ℝ)*262144^d) := by
  simp [ca, q, I.has, scalar]
theorem plus_ok (hx : a.has x) (hy : b.has y) : (plus a b).has (x+y) := by
  simpa only [plus,I.has,Int.cast_add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)
theorem minus_ok (hx : a.has x) (hy : b.has y) : (minus a b).has (x-y) := by
  simpa only [minus,I.has,Int.cast_sub] using And.intro (sub_le_sub hx.1 hy.2) (sub_le_sub hx.2 hy.1)
theorem times_ok (hx : a.has x) (hy : b.has y) : (times a b).has (x*y) := by
  have hi := Thomson.Graph18.Fixed.span (u := y) hx
  rw [mul_comm _ x, mul_comm _ (a.l:ℝ), mul_comm _ (a.h:ℝ)] at hi
  have ha := Thomson.Graph18.Fixed.span (u := (a.l:ℝ)) hy
  have hb := Thomson.Graph18.Fixed.span (u := (a.h:ℝ)) hy
  simp only [times, I.has, Int.cast_min, Int.cast_max, Int.cast_mul]
  exact ⟨(min_le_min ha.1 hb.1).trans hi.1, hi.2.trans (max_le_max ha.2 hb.2)⟩
theorem byNat_ok (n : ℕ) (hx : a.has x) : (byNat a n).has (x*n) := by
  simp only [byNat, I.has, Int.cast_mul, Int.cast_natCast]
  exact ⟨mul_le_mul_of_nonneg_right hx.1 (by positivity),mul_le_mul_of_nonneg_right hx.2 (by positivity)⟩
theorem sec_ok (n : ℕ) (c : ℤ) (hx : a.has x) : (sec n a c).has (secR n x c) := by
  induction n with
  | zero => simpa [sec,secR] using scalar_ok 1
  | succ n ih =>
    simpa only [sec,secR,Int.cast_pow] using plus_ok (scalar_ok (c^(n+1))) (times_ok hx ih)

theorem negD {n d e : ℝ} (hn : n ≤ 0) (hd : 0 < d) (hle : d ≤ e) :
    n/d ≤ n/e := by
  have he := hd.trans_le hle
  rw [div_le_div_iff₀ hd he]
  exact mul_le_mul_of_nonpos_left hle hn
theorem quot_ok (hx : a.has x) (hy : b.has y) (hp : 0 < b.l) : (quot a b).has (x/y) := by
  have hl : (0:ℝ) < b.l := by exact_mod_cast hp
  have yp := hl.trans_le hy.1
  have hb : 0 < b.h := by exact_mod_cast yp.trans_le hy.2
  simp only [quot,I.has]
  constructor
  · split
    next h =>
      refine le_trans ((le_div_iff₀ (show (0:ℝ) < b.h from yp.trans_le hy.2)).mpr
        (Thomson.Graph18.Fixed.dp (a := a.l) hb)) ?_
      exact (div_le_div_of_nonneg_left (by exact_mod_cast h) yp hy.2).trans
        (div_le_div_of_nonneg_right hx.1 yp.le)
    next h =>
      refine le_trans ((le_div_iff₀ hl).mpr (Thomson.Graph18.Fixed.dp (a := a.l) hp)) ?_
      exact (negD (by exact_mod_cast (le_of_not_ge h)) hl hy.1).trans
        (div_le_div_of_nonneg_right hx.1 yp.le)
  · split
    next h =>
      refine le_trans ?_ ((div_le_iff₀ hl).mpr (Thomson.Graph18.Fixed.upb (a := a.h) hp))
      exact (div_le_div_of_nonneg_right hx.2 yp.le).trans
        (div_le_div_of_nonneg_left (by exact_mod_cast h) hl hy.1)
    next h =>
      refine le_trans ?_ ((div_le_iff₀ (show (0:ℝ) < b.h from yp.trans_le hy.2)).mpr
          (Thomson.Graph18.Fixed.upb (a := a.h) hb))
      exact (div_le_div_of_nonneg_right hx.2 yp.le).trans
        (negD (by exact_mod_cast (le_of_not_ge h)) yp hy.2)

end
end Box725
#print axioms Box725.quot_ok

