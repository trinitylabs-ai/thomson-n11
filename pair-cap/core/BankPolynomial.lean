import BankData
import EdgeLinear

namespace Thomson.FixedRows.B6.Bank
open GridPoly MarkedChord
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

theorem zero_val (p : Poly) (h : p.all (· == (0:Int)) = true) (x : ℝ) :
    val p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [val,eq_of_beq h.1,ih h.2];simp

theorem zeros (p q : Form) (hz : zero (minus p q) = true) (x : ℝ) : ev p x = ev q x := by
  apply sub_eq_zero.mp
  rw [← ev_minus,ev,zero_val _ hz,zero_div]

def total (d : ℝ) := Fuse.amount Fuse.ordinaryA Fuse.ordinaryD d
def chosen (d : ℝ) := Fuse.amount Fuse.selectedA Fuse.selectedD d
def pivot := ev share 0
def trig0 (x : ℝ) := fun k : ℕ => Sem.cheb k x

theorem tok (x : ℝ) : Cheb x (trig0 x) := by
  refine ⟨rfl,rfl,?_⟩
  intro k
  simp only [trig0,Sem.cheb_succ_succ]

theorem basic_eval (cs : Poly) (b : Nat) (hb : 0 < b) (x : ℝ) :
    ev (basic cs b) x = evalChunk (trig0 x) 0 cs / b := by
  rw [basic,ev_frac _ _ hb,ev_x _ (by decide),Nat.cast_one,div_one,power_eval (tok x)]

theorem one_d (d : ℝ) : ev onePlus (d-1) = d := by
  rw [onePlus,ev_plus,ev_x _ (by decide),ev_c _ _ (by decide)];norm_num

theorem z_d (d : ℝ) : ev zShift (d-1) = z d := by
  rw [zShift,ev_prod,ev_minus,ev_prod,one_d,ev_c _ _ (by decide +kernel),
    ev_c _ _ (by decide),ev_c _ _ (by decide)]
  unfold z y
  push_cast
  ring

theorem pivot_eq (x : ℝ) : ev share x = pivot := Combined.constant _ _ _

theorem all_at (d : ℝ) (hd : 0 < d) :
    (evalChunk (trig0 (d-1)) 0 da / d) / db +
    (evalChunk (trig0 (d-1)) 0 ta / d) / tb + pivot = total d := by
  have hh := zeros _ _ ordinaryOK (d-1)
  rw [left,ev_plus,ev_plus,ev_prod,one_d,pivot_eq,basic_eval _ _ shape.2.2.2.1,
    basic_eval _ _ shape.2.2.2.2.1,ord,ev_frac _ _ (by decide +kernel),
    ev_x _ (by decide),Nat.cast_one,div_one] at hh
  rw [total,Fuse.amount,← hh]
  rw [add_div,add_div,mul_div_cancel_right₀ _ hd.ne']
  ring

theorem selection (d : ℝ) (hd : 0 < d) :
    ((k0:ℝ) + (L:ℝ)/Q / d * evalChunk (Cseq d) 0 ma)/tb - pivot =
      grams d + (chosen d - total d)/55 := by
  have hh := zeros _ _ markedOK (d-1)
  rw [right,ev_plus,ev_prod,ev_prod,ev_minus,one_d,pivot_eq,ev_c _ _ (by decide +kernel),
    ev_c _ _ shape.2.2.2.2.1, ev_frac _ _ shape.2.2.2.2.1,z_d,power_eval (CseqOK d),
    delta,ev_plus,ev_frac _ _ (by decide +kernel),z_d,ev_prod,ev_c _ _ (by decide),
    ev_minus,sel,ord,ev_frac _ _ (by decide +kernel),ev_frac _ _ (by decide +kernel),
    ev_x _ (by decide),Nat.cast_one,div_one] at hh
  push_cast at hh
  have ha := congrArg (fun x : ℝ => x/d) hh
  dsimp only at ha
  rw [add_div,mul_div_cancel_right₀ _ hd.ne'] at ha
  unfold chosen total Fuse.amount grams
  linear_combination ha

end
end Thomson.FixedRows.B6.Bank
#print axioms Thomson.FixedRows.B6.Bank.all_at
#print axioms Thomson.FixedRows.B6.Bank.selection
