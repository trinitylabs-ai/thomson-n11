import GridSound
import FixedSound
import MarkedChordData

/-! Convert the checked grid inequalities to bounds on the physical
chord ratio. Extension beyond z=1 is essential in the six donor windows.
No bound on the magnitude of a marked Chebyshev coordinate is used. -/

namespace Thomson.MarkedChord
open Thomson.GridPoly (Poly val val_add val_mul val_scale ev ev_x ev_neg ev_minus
  ev_prod ev_c ev_frac den_pos)
open Thomson.FixedRows (Marked units)
open Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 800000

def y (d : ℝ) := (L:ℝ) + H - 2*Q*d
def z (d : ℝ) := -(y d / ((H-L:ℕ):ℝ))
def grams (d : ℝ) := (val nativeP (z d) / (G:ℝ)) / d
def signed (d : ℝ) := (((L:ℝ)/Q)*(val residualP (z d) / (three.den:ℝ))) / d
def price (d : ℝ) := grams d + signed d

theorem z_eval (d : ℝ) : ev Z (y d) = z d := by
  rw [Z,ev_neg,ev_x _ (by decide +kernel)]
  rfl

theorem w_eval (d : ℝ) : ev W (y d) = d := by
  rw [W,ev_minus,ev_c _ _ (by decide +kernel),ev_x _ (by decide +kernel)]
  unfold y
  push_cast
  have h : (0:ℝ) < Q := Nat.cast_pos.mpr (by decide +kernel)
  field_simp
  ring

private theorem split_num (A B D u r s : ℝ) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) :
    (B*D*r+u*A*s)/(A*B*D) = r/A + (u/D)*(s/B) := by
  field_simp

theorem joint_eval (d : ℝ) :
    ev combined (y d) = val nativeP (z d) / (G:ℝ) +
      ((L:ℝ)/Q)*(val residualP (z d) / (three.den:ℝ)) := by
  have hG : 0 < G := by decide +kernel
  have hQ : 0 < Q := by decide +kernel
  have hD := pos.2
  rw [combined,ev_frac _ _ (by positivity),z_eval,jointP,val_add,val_scale,val_scale]
  push_cast
  exact split_num _ _ _ _ _ _ (by positivity) (by positivity) (by positivity)

/-- The integer bounds are outward, including both endpoints. -/
theorem between {l h a b : Nat} (hc : inside l h a b)
    {m d : ℝ} (hd : 0 < d) (hd2 : d^2 = 2-2*m)
    (hl : (l:ℝ)/10^7 ≤ m) (hu : m ≤ (h:ℝ)/10^7) :
    (start b : ℝ) ≤ y d ∧ y d ≤ (start a : ℝ) := by
  have ha : (a:ℝ)^2 + 2*h*10^41 ≤ 2*(Q:ℝ)^2 := by exact_mod_cast hc.2.2.1
  have hb : 2*(Q:ℝ)^2 ≤ (b:ℝ)^2 + 2*l*10^41 := by exact_mod_cast hc.2.2.2
  have ha' : (a:ℝ) ≤ Q*d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hd2]
    unfold Q at ha ⊢
    push_cast at ha ⊢
    linarith only [ha,hu]
  have hb' : (Q:ℝ)*d ≤ b := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hd2]
    unfold Q at hb ⊢
    push_cast at hb ⊢
    linarith only [hb,hl]
  unfold start y
  push_cast
  constructor <;> linarith only [ha',hb']

theorem window {l h a b : Nat} {r : Marked} (ok : claim r l h a b)
    {m d : ℝ} (hd : 0 < d) (hd2 : d^2 = 2-2*m)
    (hl : (l:ℝ)/10^7 ≤ m) (hu : m ≤ (h:ℝ)/10^7) :
    units r.chord ≤ price d := by
  obtain ⟨ht,hu'⟩ := between ok.1 hd hd2 hl hu
  have h0 := GridPoly.check_sound _ _ _ ok.2 _ ht hu'
  have h1 : 0 ≤ ev (target r) (y d) := div_nonneg h0 (den_pos _).le
  rw [target,ev_minus,ev_prod,ev_c _ _ (by decide), w_eval,joint_eval] at h1
  push_cast at h1
  unfold units price grams signed
  rw [← add_div, le_div_iff₀ hd]
  rw [show (10:ℝ)^25 = 10000000000000000000000000 by norm_num]
  exact sub_nonneg.mp h1

theorem native {m d : ℝ} (hd : 0 < d) (hd2 : d^2 = 2-2*m)
    (hl : 57/100 ≤ m) (hu : m ≤ 29/50) : 0 ≤ grams d := by
  have h1 : ((5700000:Nat):ℝ)/10^7 ≤ m := by norm_num; linarith only [hl]
  have h2 : m ≤ ((5800000:Nat):ℝ)/10^7 := by norm_num; linarith only [hu]
  obtain ⟨ha,hb⟩ := between ok6.1 hd hd2 h1 h2
  have h : 0 ≤ val unshifted.num (y d) := by
    rcases lt_or_eq_of_le ha with ha'|ha'
    · exact GridPoly.chain_closed _ _ _ _ ok6.2 _ ha' hb
    · have hz : (start H:ℝ) < start L := by
        exact_mod_cast (show start H < start L by decide +kernel)
      exact GridPoly.chain_sound _ _ _ _ ok6.2 _ ha (ha' ▸ hz)
  have h0 : 0 ≤ ev unshifted (y d) := div_nonneg h (den_pos _).le
  rw [unshifted,ev_frac _ _ (by decide +kernel),z_eval] at h0
  exact div_nonneg h0 hd.le

theorem band0 {m d : ℝ} (hd : 0 < d) (hd2 : d^2 = 2-2*m)
    (hl : 5667263/10000000 ≤ m) (hu : m ≤ 566727/1000000) : units m0.chord ≤ price d := by
  apply window ok0 hd hd2 <;> push_cast <;> linarith only [hl,hu]

theorem band1 {m d : ℝ} (hd : 0 < d) (hd2 : d^2 = 2-2*m)
    (hl : 566727/1000000 ≤ m) (hu : m ≤ 5667273/10000000) : units m1.chord ≤ price d := by
  apply window ok1 hd hd2 <;> push_cast <;> linarith only [hl,hu]

theorem band2 {m d : ℝ} (hd : 0 < d) (hd2 : d^2 = 2-2*m)
    (hl : 5667273/10000000 ≤ m) (hu : m ≤ 2267/4000) : units m2.chord ≤ price d := by
  apply window ok2 hd hd2 <;> push_cast <;> linarith only [hl,hu]

theorem band3 {m d : ℝ} (hd : 0 < d) (hd2 : d^2 = 2-2*m)
    (hl : 2267/4000 ≤ m) (hu : m ≤ 283449/500000) : units m3.chord ≤ price d := by
  apply window ok3 hd hd2 <;> push_cast <;> linarith only [hl,hu]

theorem band4 {m d : ℝ} (hd : 0 < d) (hd2 : d^2 = 2-2*m)
    (hl : 283449/500000 ≤ m) (hu : m ≤ 11339/20000) : units m4.chord ≤ price d := by
  apply window ok4 hd hd2 <;> push_cast <;> linarith only [hl,hu]

theorem band5 {m d : ℝ} (hd : 0 < d) (hd2 : d^2 = 2-2*m)
    (hl : 11339/20000 ≤ m) (hu : m ≤ 57/100) : units m5.chord ≤ price d := by
  apply window ok5 hd hd2 <;> push_cast <;> linarith only [hl,hu]

end
end Thomson.MarkedChord
#print axioms Thomson.MarkedChord.native
#print axioms Thomson.MarkedChord.band0
#print axioms Thomson.MarkedChord.band1
#print axioms Thomson.MarkedChord.band2
#print axioms Thomson.MarkedChord.band3
#print axioms Thomson.MarkedChord.band4
#print axioms Thomson.MarkedChord.band5
