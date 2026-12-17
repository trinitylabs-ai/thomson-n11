import EarlyJetClamp
import EarlyJetMix
import EarlyJetStencils
namespace Thomson.EarlyJet.Kro

open Finset
noncomputable section
set_option maxHeartbeats 900000

def form (y : Point) (m : ℕ) := eval (val y m)
theorem entry_spec {l : Stencil} {d : ℕ} (w : ℕ) (y : Point) (z : List ℤ)
    (h : support d l = true) :
    Has w y d (entry w l z) (form y d l z) := by
  induction l generalizing z with
  | nil => exact .nil
  | cons t l ih =>
    simp only [support,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    cases z with
    | nil => exact .nil
    | cons a z =>
      exact .cons (ih z h.2) a h.1.1

theorem norm_spec (w : ℕ) (y : Point) :
    Has w y 2 (normWord w) y.square :=
  (((Has.first w y).sq (by decide)).add ((Has.second w y).sq (by decide)) |>.add
    ((Has.third w y).sq (by decide))).add ((Has.fourth w y).sq (by decide))

def squares (y : Point) : Point := ⟨y.a^2,y.b^2,y.c^2,y.d^2⟩

theorem val_squares (y : Point) (m i : ℕ) : val (squares y) m i = (val y m i)^2 := by
  simp only [val,squares,mul_pow,←pow_mul,Nat.mul_comm 2]

theorem weights_spec {l : Stencil} {d : ℕ} (w : ℕ) (y : Point)
    (h : support d l = true) :
    Has w (squares y) d (weighted w l) (mass (val y d) l) := by
  induction l with
  | nil => exact .nil
  | cons t l ih =>
    simp only [support,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have hh := (ih h.2).cons t.mul (n:=t.idx) h.1.1
    rw [val_squares] at hh
    exact hh

theorem one_spec {d : ℕ} (w : ℕ) (y : Point) (hd : d ≤ 8) :
    Has w (squares y) d (fromOne w d) (y.square^d) := by
  have step : Has w (squares y) 1 (sumWord w) y.square :=
    (((Has.first w _).add (Has.second w _)).add (Has.third w _)).add (Has.fourth w _)
  induction d with
  | zero =>
    rw [pow_zero,fromOne]
    simpa using Has.num w (squares y) 1
  | succ d ih =>
    rw [pow_succ,fromOne]
    exact (ih (by omega)).mul step hd

theorem mass_eq {l : Stencil} {d : ℕ} (y : Point) (hd : d ≤ 8)
    (h : stencilTrust d l = true) :
    mass (val y d) l = y.square^d := by
  obtain ⟨hl,hb⟩ := Bool.and_eq_true_iff.mp h
  have hh := (weights_spec 32 y hl).sub (one_spec 32 y hd)
  have hs : 0 ≤ y.square := by unfold Point.square; positivity
  have hp : (squares y).bound y.square := by
    simp only [Point.bound,squares,Point.square,abs_pow,sq_abs]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [sq_nonneg y.a,sq_nonneg y.b,sq_nonneg y.c,sq_nonneg y.d]
  have he := hh.approx hd hb hs hp
  simp only [Nat.cast_zero,mul_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] at he
  exact he

theorem cauchy {l : Stencil} {d : ℕ} (y : Point) (hd : d ≤ 8)
    (h : stencilTrust d l = true) (z : List ℤ) :
    0 ≤ (norm l z:ℝ)/40320 ∧ (form y d l z)^2 ≤ (norm l z:ℝ)/40320*y.square^d := by
  have hv := terms (val y d) z (Bool.and_eq_true_iff.mp h).1
  rw [mass_eq y hd h] at hv
  exact ⟨hv.1,hv.2.2⟩

end
end Thomson.EarlyJet.Kro
