import ParityTravel
import ParityBasis
import ParityInputs

-- ParityMatch
namespace Thomson.Frame33.Parity
open Finset Norm Thomson.DelaunayHandoff.ShellPhysical N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200

def perm {o : Move} (h : Valid o) : Equiv.Perm S := ⟨o.σ,o.σ,h.2.1,h.2.1⟩
def act {o : Move} (h : Valid o) : Thomson.DelaunayHandoff.ShellPhysical.Parity.Action :=
  ⟨perm h,rot o,rotations h⟩
def coeff (m : Map) (o : Move) (d : D) (i : S) (k : K) (j : C) :=
  (∑ t, rot o k t * T m (o.σ i) t j) - T m i k j * (delta d (m.parity j):ℝ)

theorem wid (o : Move) (i : S) :
    (width o i : ℝ) = o.z * (D0 (o.σ i):ℝ) * D0 i := by simp [width]
theorem wid_pos {o : Move} (ho : Valid o) (i : S) : 0 < (width o i:ℝ) := by
  rw [wid]
  exact mul_pos (mul_pos (by exact_mod_cast ho.1) (Link.positive' _ _)) (Link.positive' _ _)
theorem ga {o : Move} (ho : Valid o) (i : S) (k : K) :
    (gap o i k : ℝ) = (width o i : ℝ) * (lin (rot o) (Link.C (o.σ i)) k - Link.C i k) := by
  have hp : 0 < (o.z:ℝ) := by exact_mod_cast ho.1
  simp only [gap,Int.cast_sub,Int.cast_mul,Link.sum_cast,lin,c_scaled,wid,rot,mul_sub,
    mul_sum,sum_mul]
  congr 1
  · exact sum_congr rfl fun t _ => by field_simp
  all_goals ring
theorem co {m : Map} (hm : Normal m) {o : Move} (ho : Valid o) (d : D)
    (i : S) (k : K) (j : C) :
    (row m o d i k j : ℝ) = (width o i:ℝ) * m.den * coeff m o d i k j := by
  have hp : 0 < (o.z:ℝ) := by exact_mod_cast ho.1
  simp only [row,Int.cast_sub,Int.cast_mul,Link.sum_cast,coeff,t_scaled hm,wid,rot,mul_sub,
    mul_sum,sum_mul]
  congr 1
  · exact sum_congr rfl fun t _ => by field_simp
  · ring
theorem abs_cast (x : Int) : (absZ x:ℝ) = |(x:ℝ)| := by
  rw [absZ,Int.cast_max,Int.cast_neg,abs_eq_max_neg]

theorem match_C {m : Map} {o : Move} (ho : Valid o) {d : D} (h : Close m o d)
    (i : S) (k : K) :
    |lin (rot o) (Link.C (o.σ i)) k - Link.C i k| ≤ 1/10^6 := by
  have hh : (absZ (gap o i k):ℝ)*10^6 ≤ width o i := by exact_mod_cast (h i k).1
  rw [abs_cast,ga ho,abs_mul,abs_of_pos (wid_pos ho i),mul_assoc] at hh
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 10^6)).mpr
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (wid_pos ho i)

theorem match_row {m : Map} (hm : Normal m) {o : Move} (ho : Valid o) {d : D}
    (h : Close m o d) (i : S) (k : K) :
    ∑ j, |coeff m o d i k j| ≤ 1/10^6 := by
  have hp : 0 < (width o i:ℝ) * m.den := mul_pos (wid_pos ho _) (by exact_mod_cast hm.1)
  have hh : (total (fun j => absZ (row m o d i k j)) : ℝ) * 10^6 ≤ (width o i:ℝ) * m.den :=
    by exact_mod_cast (h i k).2
  simp only [Link.sum_cast,abs_cast,co hm ho,abs_mul,abs_of_pos hp,← mul_sum] at hh
  rw [mul_assoc] at hh
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 10^6)).mpr
  exact le_of_mul_le_mul_left (by rwa [mul_one]) hp

theorem row_err (m : Map) (o : Move) (d : D) (i : S) (k : K) (x : V19) (r : ℝ) :
    lin (rot o) (fun l => r*N11Shell.tang (Frame.push (A m) x) (o.σ i) l) k -
    r*N11Shell.tang (Frame.push (A m) (sign m d x)) i k =
    r * ∑ j, coeff m o d i k j * x j := by
  simp only [lin,linear,mul_sum,sign]
  rw [sum_comm,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [coeff,sub_mul,mul_sub,sum_mul,mul_sum]
  congr 1
  · exact sum_congr rfl fun t _ => by ring
  · ring

theorem nearby {m : Map} (hm : Normal m) {o : Move} (ho : Valid o) {d : D}
    (h : Close m o d) {x : V19} (hx : lengthSq x = 1) {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 1) :
    (act ho).Near r (Frame.push (A m) x) (Frame.push (A m) (sign m d x)) := by
  refine ⟨match_C ho h,?_⟩
  intro i k
  change |lin (rot o) (fun l => r*N11Shell.tang (Frame.push (A m) x) (o.σ i) l) k - _| ≤ _
  rw [row_err,abs_mul,abs_of_nonneg hr]
  refine (mul_le_of_le_one_left (abs_nonneg _) hh).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (match_row hm ho h i k))
  intro j _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (le_of_sq_le_sq
    (by rw [sq_abs,one_pow]; exact (single_le_sum (fun k _ => sq_nonneg (x k))
      (mem_univ j)).trans_eq hx) zero_le_one)
end
end Thomson.Frame33.Parity
#print axioms Thomson.Frame33.Parity.nearby

-- ParityPhysical
namespace Thomson.Frame33.Parity
open Finset Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical Thomson.BridgeMove
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000

def Which (m : Map) (d : D) : Prop := ∃ o, Valid o ∧ Close m o d

theorem four : ∀ d, Which change d := by
  intro d
  fin_cases d
  · exact ⟨move0, valid0, close0⟩
  · exact ⟨move1, valid1, close1⟩
  · exact ⟨move2, valid2, close2⟩
  · exact ⟨move3, valid3, close3⟩

def point (m : Map) (r : ℝ) (x : V19) (s : D) :=
  N11Shell.shellChart r (Frame.push (A m) (sign m s x))

/-- An average suffices: none of the four transported points need be stationary. -/
def Cost (m : Map) (a b : ℝ) : Prop :=
  ∀ r x, a ≤ r → r ≤ b → lengthSq x = 1 →
    (∀ s, Cap (point m r x s) (5668513/10000000)) →
    4*(comparisonU+1/1000000) < ∑ s, energy (point m r x s)

theorem band {m : Map} (hn : Normal m) (hs : ∀ d, Which m d)
    (cap : CapChain.PhysicalPrices comparisonU) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b ≤ 37/50) (h : Cost m a b) : RootCover.Band a b := by
  intro p hp hlo hhi
  obtain ⟨r,hr,ht,⟨w⟩⟩ := registration_interval hp.1 ha hb hlo hhi (ha.le.trans hab)
  obtain ⟨x,hx,hw⟩ := push_surj hn (x:=w.unitDirection) w.unitDirection_unit
  have hh (s : D) : Cap (point m r x s) (5668513/10000000) ∧
      energy (point m r x s) ≤ comparisonU + 1/1000000 := by
    obtain ⟨o,ho,hd⟩ := hs s
    have nc := nearby hn ho hd hx w.pos.le (ht.trans (hb.trans (by norm_num)))
    rw [hw] at nc
    exact (act ho).transported cap hp w nc
  have hu := sum_le_sum (s:=univ) fun s _ => (hh s).2
  exact False.elim ((not_le_of_gt (h r x hr ht hx (fun s => (hh s).1)))
    (hu.trans (by simp [Thomson.Frame33.Parity.D, mul_add])))

theorem toLow (cap : CapChain.PhysicalPrices comparisonU) (h : Cost change (11/50) (8/25)) :
    ∀ k : ℕ, k ≤ 4 → RootCover.Band (RootCover.grid 50 11 k) (RootCover.grid 50 11 (k+1)) := by
  have large := band normal four cap (by norm_num) (by norm_num) (by norm_num) h
  intro k hk
  have hkr : (k:ℝ) ≤ 4 := by exact_mod_cast hk
  apply RootCover.band_mono large
  · norm_num
  all_goals unfold RootCover.grid; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) k,hkr]
end
end Thomson.Frame33.Parity
#print axioms Thomson.Frame33.Parity.toLow
