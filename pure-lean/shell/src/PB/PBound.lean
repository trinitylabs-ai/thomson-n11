import PReal
import PFrame
namespace PFrame
open Box725
noncomputable section
set_option maxHeartbeats 2000000
def RatEnd.real (t : RatEnd) : ℝ := t.n / (t.d : ℝ)
def Side.has (s : Side) (x : ℝ) := s.lo.real ≤ x ∧ x ≤ s.hi.real
def Domain.has (s : Domain) (x y z : ℝ) := s.x.has x ∧ s.y.has y ∧ s.z.has z

theorem within {s : Side} {b : I} {x : ℝ} (h : sideOK s b = true) (hx : s.has x) :
    b.l ≤ x*262144 ∧ x*262144 ≤ b.h := by
  rw [sideOK,decide_eq_true_eq] at h
  obtain ⟨ld,ud,lo,hi⟩ := h
  have a : (0:ℝ) < s.lo.d := by exact_mod_cast ld
  have c : (0:ℝ) < s.hi.d := by exact_mod_cast ud
  have l : (b.l:ℝ) * s.lo.d ≤ 262144 * (s.lo.n:ℝ) := by exact_mod_cast lo
  have u : 262144 * (s.hi.n:ℝ) ≤ (b.h:ℝ) * s.hi.d := by exact_mod_cast hi
  constructor
  · apply le_of_mul_le_mul_right _ a
    linarith only [l,(div_le_iff₀ a).mp hx.1]
  · apply le_of_mul_le_mul_right _ c
    linarith only [u,(le_div_iff₀ c).mp hx.2]

theorem sq {b : I} {x : ℝ} (h : small b = true) (hx : b.l ≤ x*262144 ∧ x*262144 ≤ b.h) :
    x^2 ≤ 54/1000 := by
  rw [small,decide_eq_true_eq] at h
  have l : (-232:ℝ)*262144 ≤ 1000*(b.l:ℝ) := by exact_mod_cast h.1
  have u : 1000*(b.h:ℝ) ≤ 232*262144 := by exact_mod_cast h.2
  have a : -232/1000 ≤ x := by linarith [hx.1]
  have c : x ≤ 232/1000 := by linarith [hx.2]
  nlinarith

def Goal (p : Nat) (s : Domain) :=
  ∀ x y z : ℝ, s.has x y z →
    PCode.quart p x y z ≤ Real.arccos ((z-x*y)/√((1-x^2)*(1-y^2)))
theorem sound {p : Nat} {s : Domain} {b : B} (h : check p s b = true) : Goal p s := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hl,hm⟩,hn⟩,hu⟩,hv⟩,hc⟩ := h
  intro x y z hx
  have a := within hl hx.1
  have c := within hm hx.2.1
  have d := within hn hx.2.2
  exact PCode.sound hc a.1 a.2 c.1 c.2 d.1 d.2 (sq hu a) (sq hv c)
end
end PFrame
#print axioms PFrame.sound
