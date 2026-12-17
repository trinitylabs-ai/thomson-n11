import EarlyJetGap
namespace Thomson.EarlyJet.Packed
open Finset Packet Four
noncomputable section
set_option maxHeartbeats 1200000

def run (u : Dir) (L : Vec) := ∑ p, (L p:ℝ)*u p
def flat2 (u : Dir) (M : Mat) := ∑ p, ∑ q, (M p q:ℝ)*u p*u q
def flat3 (u : Dir) (F : C → Mat) := ∑ p, ∑ q, ∑ r, (F p q r:ℝ)*(u p*u q*u r)
def channel (u : Dir) (a : SiteRow) (k : V) := run u (item (a.channel k)) / scale
def packedGram (u : Dir) (a b : SiteRow) := ∑ k, channel u a k * channel u b k
def rounded (u : Dir) (e : PairRow) : Raw :=
  ⟨(e.c:ℝ)/scale,run u e.L / scale,run u e.R / scale,
   packedGram u (sites e.i) (sites e.j),packedGram u (sites e.i) (sites e.i),
   packedGram u (sites e.j) (sites e.j)⟩
def short (e : PairRow) : Derivatives :=
  ⟨0,(e.k₁:ℝ)/scale,(e.k₂:ℝ)/scale,(e.k₃:ℝ)/scale⟩

theorem fl_add (u : Dir) (M N : Mat) :
    flat2 u (fun p q => M p q + N p q) = flat2 u M + flat2 u N := by
  simp only [flat2,Int.cast_add,add_mul,sum_add_distrib]
theorem fl_sub (u : Dir) (M N : Mat) :
    flat2 u (fun p q => M p q - N p q) = flat2 u M - flat2 u N := by
  simp only [flat2,Int.cast_sub,sub_mul,sum_sub_distrib]
theorem fl_mul (u : Dir) (a : ℤ) (M : Mat) :
    flat2 u (fun p q => a * M p q) = (a:ℝ) * flat2 u M := by
  simp only [flat2,Int.cast_mul,mul_assoc,← mul_sum]
theorem fl_outer (u : Dir) (L R : Vec) :
    flat2 u (outer L R) = run u L * run u R := by
  unfold flat2 outer run
  rw [sum_mul]
  exact sum_congr rfl fun p _ => by
    rw [mul_sum]
    exact sum_congr rfl fun q _ => by rw [Int.cast_mul]; ring

theorem fl_gram (u : Dir) (a b : SiteRow) :
    flat2 u (gramM a b) = (scale:ℝ)^2 * packedGram u a b := by
  have hp := sPos
  unfold gramM packedGram
  rw [fl_add,fl_add,fl_outer,fl_outer,fl_outer]
  simp [Fin.sum_univ_succ,channel]
  change _ = (scale:ℝ)^2 * (run u (item a.v0)/scale * (run u (item b.v0)/scale) +
    (run u (item a.v1)/scale * (run u (item b.v1)/scale) +
      run u (item a.v2)/scale * (run u (item b.v2)/scale)))
  field_simp
  ring

theorem fl_mix (u : Dir) (e : PairRow) :
    flat2 u (mixM e sites) = 2*(scale:ℝ)^3 * (rounded u e).dot2 := by
  have hs := sPos
  have h (a b : SiteRow) : packedGram u a b = packedGram u b a :=
    sum_congr rfl fun _ _ => mul_comm _ _
  unfold mixM Xmat Ymat
  rw [fl_sub,fl_mul,fl_add,fl_mul,fl_add,fl_gram,fl_gram,fl_gram,fl_gram,
    h (sites e.j) (sites e.i)]
  dsimp only [Raw.dot2,rounded]
  field_simp
  ring

theorem fl_sq (u : Dir) (e : PairRow) :
    flat2 u (sqM e) = (scale:ℝ)^2 * (rounded u e).dot1^2 := by
  have hs := sPos
  rw [sqM,fl_outer]
  have h : run u (TL e) = run u e.L + run u e.R := by
    simp only [run,TL,Int.cast_add,add_mul,sum_add_distrib]
  rw [h]
  dsimp only [Raw.dot1,rounded]
  field_simp

theorem fl_line (u : Dir) (e : PairRow) :
    run u (lineEntry e) / (scale:ℝ)^2 = eq01 (short e) (rounded u e) := by
  dsimp only [run,lineEntry,TL,eq01,Four.q1,short,rounded,Raw.dot1]
  simp only [Int.cast_add,Int.cast_mul,add_mul,mul_assoc,mul_add,← mul_sum,sum_add_distrib]
  ring

theorem fl_quad (u : Dir) (e : PairRow) :
    flat2 u (quadM e sites) / (2*(scale:ℝ)^4) = eq02 (short e) (rounded u e) := by
  have hs := sPos
  unfold quadM
  rw [fl_add,fl_mul,fl_mul,fl_mix,fl_sq]
  dsimp only [eq02,Four.q2,short]
  push_cast
  field_simp

theorem fl_cube (u : Dir) (e : PairRow) :
    flat3 u (cubicM e sites) / (6*(scale:ℝ)^5) = eq03 (short e) (rounded u e) := by
  have hs := sPos
  have step : flat3 u (cubicM e sites) =
      run u e.L * flat2 u (leftM e sites) + run u e.R * flat2 u (rightM e sites) := by
    unfold flat3 cubicM run
    rw [sum_mul,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold flat2
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun r _ => by push_cast; ring
  rw [step]
  have c : flat2 u (commonM e sites) =
      6*(e.k₂:ℝ) * (2*(scale:ℝ)^3 * (rounded u e).dot2) +
      6*(e.k₃:ℝ)*scale * ((scale:ℝ)^2 * (rounded u e).dot1^2) := by
    unfold commonM
    rw [fl_add,fl_mul,fl_mul,fl_mix,fl_sq]
    push_cast
    rfl
  unfold leftM rightM
  rw [fl_sub,fl_sub,c,fl_mul,fl_mul,fl_add,fl_add,fl_mul,fl_mul]
  unfold Xmat Ymat
  rw [fl_gram,fl_gram]
  dsimp only [eq03,Four.q3,short,Raw.dot3,Raw.dot1,rounded]
  push_cast
  field_simp
  ring

end
end Thomson.EarlyJet.Packed
