import SideLive
import SidePrefixClose

namespace Thomson.DelaunayHandoff.ShellPhysical.Parity
open N11ArchiveKernel BridgeMove Transfer
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 6700
namespace Action
variable (a : Action)
def TightNear (r : ℝ) (d v : Dir) : Prop :=
  (∀ i k, |lin a.M (Link.C (a.perm i)) k - Link.C i k| ≤ 1/5000000) ∧
  ∀ i k, |lin a.M (fun j => r*N11Shell.tang d (a.perm i) j) k -
        r*N11Shell.tang v i k| ≤ 1/4000000

theorem tight_compare {r : ℝ} {d v : Dir} (hr : 0 ≤ r) (hn : a.TightNear r d v) (i : Site) :
    chord (N11Shell.shellChart r d (a.perm i))
      (a.undo (N11Shell.shellChart r v) (a.perm i)) ≤ 390/100000000 := by
  rw [a.dist,← archive_exp d hr,← archive_exp v hr,Native.rotate_exp _ a.orth]
  have hb (k : Axis) : |Link.C i k| ≤ 1 := by
    simpa only [Link.radial,if_true] using Link.radial_le (i,k) i
  refine (chord_le (by norm_num : (0:ℝ) ≤ 195/100000000) ?_).trans (by norm_num)
  intro k
  exact (exp_error (by norm_num : (0:ℝ) ≤ 1/4000000) hb (hn.1 i) (hn.2 i) k).trans (by norm_num)

theorem tight_move {p : Configuration 11} {r : ℝ} (h : Registered p r)
    {v : Dir} (hn : a.TightNear r h.unitDirection v) :
    move p (h.undo (a.undo (N11Shell.shellChart r v))) ≤ (13/1000000 : ℝ)^2 := by
  rw [h.undo_move]
  let x := a.undo (N11Shell.shellChart r v)
  have hh (i : Site) : D h.q x i ≤ (391/100000000 : ℝ)^2 := by
    have h1 : chord (h.q i) (h.shadow i) ≤ 374/10^14 :=
      (h.shadow_error i).trans (by unfold debit; linarith only [h.upper])
    have h2 : chord (h.shadow i) (x i) ≤ 390/100000000 := by
      simpa only [Equiv.apply_symm_apply] using a.tight_compare h.pos.le hn (a.perm.symm i)
    have h3 : chord (h.q i) (x i) ≤ 391/100000000 := (chord_triangle _ (h.shadow i) _).trans
      (by linarith only [h1,h2])
    exact (chord_sq _ _).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2)
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)).trans (by norm_num [Site])


theorem combine {p y z : X} (ha : move p y ≤ (1170599/1600000 - 14631/20000 : ℝ)^2)
    (hb : move y z ≤ (13/1000000:ℝ)^2) :
    move p z ≤ (3521/40000000:ℝ)^2 := by
  have hstep (i : Site) :
      D p z i ≤ (7/6:ℝ) * D p y i + 7 * D y z i := by
    unfold D
    rw [← chord_sq, ← chord_sq, ← chord_sq]
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (chord_triangle _ (y i) _) 2).trans ?_
    nlinarith only [sq_nonneg (chord (p i) (y i) - 6 * chord (y i) (z i))]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hstep i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
  refine hsum.trans ?_
  change (7/6:ℝ) * move p y + 7 * move y z ≤ _
  linarith only [ha,hb]

theorem tightTransport (prices : CapChain.PhysicalPrices comparisonU)
    {p : Configuration 11} {r : ℝ} (hp : Competitive p) {y : Configuration 11} (ha : move p y ≤ (1170599/1600000 - 14631/20000 : ℝ)^2) (h : Registered y r)
    {v : Dir} (hn : a.TightNear r h.unitDirection v) :
    Cap (N11Shell.shellChart r v) (5668513/10000000) ∧
    energy (N11Shell.shellChart r v) ≤ comparisonU + 1/1000000 := by
  let x := a.undo (N11Shell.shellChart r v)
  obtain ⟨hc,he⟩ := bridge_chord hp
    (h.undo_unit (a.unit (N11Shell.shellChart_unit r v)))
    (cap_of_prices prices hp) (combine ha (a.tight_move h hn))
  rw [h.undo_energy,a.cost] at he
  refine ⟨a.cap_push _ ?_,he⟩
  intro i j hij
  have h1 := hc (h.σ i) (h.σ j) (h.σ.injective.ne hij)
  have hi : lin h.B (h.undo x (h.σ i)) = x i := congrFun (h.undo_pose x) i
  have hj : lin h.B (h.undo x (h.σ j)) = x j := congrFun (h.undo_pose x) j
  change dot (x i) (x j) ≤ _
  rw [← hi,← hj]
  simp only [dot,N11Shell.dot_lin _ h.orth]
  exact h1
end Action
end
end Thomson.DelaunayHandoff.ShellPhysical.Parity
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Parity.Action.tightTransport

namespace Thomson.Frame33.Parity
open Finset Norm Thomson.DelaunayHandoff.ShellPhysical N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200

theorem tight_C {m : Map} {o : Move} (ho : Valid o) {d : D} (h : TightMatch m o d)
    (i : S) (k : K) :
    |lin (rot o) (Link.C (o.σ i)) k - Link.C i k| ≤ 1/5000000 := by
  have hh : (absZ (gap o i k):ℝ)*5000000 ≤ width o i := by exact_mod_cast (h i k).1
  rw [abs_cast,ga ho,abs_mul,abs_of_pos (wid_pos ho i),mul_assoc] at hh
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 5000000)).mpr
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (wid_pos ho i)


theorem tight_row {m : Map} (hm : Normal m) {o : Move} (ho : Valid o) {d : D}
    (h : TightMatch m o d) (i : S) (k : K) :
    ∑ j, (coeff m o d i k j)^2 ≤ (1/3000000:ℝ)^2 := by
  have hp : 0 < ((width o i:ℝ) * m.den)^2 :=
    pow_pos (mul_pos (wid_pos ho _) (by exact_mod_cast hm.1)) _
  have hh : (total (fun j => (row m o d i k j)^2) : ℝ) * 3000000^2 ≤
      ((width o i:ℝ) * m.den)^2 := by exact_mod_cast (h i k).2
  simp only [Link.sum_cast,Int.cast_pow,co hm ho,mul_pow,← mul_sum] at hh
  rw [← mul_pow (width o i:ℝ) (m.den:ℝ),mul_assoc] at hh
  rw [div_pow, one_pow]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 3000000^2)).mpr
  exact le_of_mul_le_mul_left (by rwa [mul_one]) hp

theorem tight_near {m : Map} (hm : Normal m) {o : Move} (ho : Valid o) {d : D}
    (h : TightMatch m o d) {x : V19} (hx : lengthSq x = 1) {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 3/4) :
    (act ho).TightNear r (Frame.push (A m) x) (Frame.push (A m) (sign m d x)) := by
  refine ⟨tight_C ho h,?_⟩
  intro i k
  change |lin (rot o) (fun l => r*N11Shell.tang (Frame.push (A m) x) (o.σ i) l) k - _| ≤ _
  rw [row_err,abs_mul,abs_of_nonneg hr]
  have ha := sum_mul_sq_le_sq_mul_sq univ (coeff m o d i k) x
  change (∑ j, coeff m o d i k j * x j)^2 ≤ _ * lengthSq x at ha
  rw [hx,mul_one] at ha
  have hz : |∑ j, coeff m o d i k j * x j| ≤ (1/3000000:ℝ) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    exact ha.trans (tight_row hm ho h i k)
  exact (mul_le_mul hh hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
theorem tight_four (d : D) : ∃ o, Valid o ∧ TightMatch change o d := by
  fin_cases d
  · exact ⟨move0,valid0,tightMatch0⟩
  · exact ⟨move1,valid1,tightMatch1⟩
  · exact ⟨move2,valid2,tightMatch2⟩
  · exact ⟨move3,valid3,tightMatch3⟩
end
end Thomson.Frame33.Parity
#print axioms Thomson.Frame33.Parity.tight_near
#print axioms Thomson.Frame33.Parity.tight_four
