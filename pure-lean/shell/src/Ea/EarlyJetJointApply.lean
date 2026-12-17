import EarlyJetJointSound
import EarlyJetJointRec
namespace Thomson.EarlyJet.Kro.Joint.Bank
open Finset Packet Packed
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200

def idx (p q : C) := 19 + (19*p.val + q.val)
theorem idx_u (p q : C) : idx p q < 380 := by unfold idx; omega

def var (c : Col) (u : Dir) : ℝ := ∑ p, (lookup c p.val:ℝ) * u (p : C)
def quad (c : Col) (u : Dir) : ℝ := flat2 u (slot c.2.2)
def charge (c : Col) (u : Dir) (t : ℝ) :=
  (c.1:ℝ) * (var c u + t * quad c u)^2

def B2 (f : ℕ → ℕ → ℤ) (u : Dir) := ∑ p : C, ∑ q : C, (f p.val q.val:ℝ)*u p*u q
def B3 (f : ℕ → ℕ → ℤ) (u : Dir) :=
  ∑ p : C, ∑ q : C, ∑ r : C, (f p.val (idx q r):ℝ) * (u p*u q*u r)
def B4 (f : ℕ → ℕ → ℤ) (u : Dir) :=
  ∑ p : C, ∑ q : C, ∑ r : C, ∑ s : C, (f (idx p q) (idx r s):ℝ) * (u p*u q*u r*u s)
def eval (f : ℕ → ℕ → ℤ) (u : Dir) (t : ℝ) := B2 f u + 2*t*B3 f u + t^2*B4 f u
def unitG (c : Col) (i j : ℕ) := c.1*lookup c i*lookup c j

theorem quadEq (x : Col) (p q : C) : lookup x (idx p q) = slot x.2.2 p q := by
  simp [lookup,idx,slot]

theorem square (x : Col) (u : Dir) (t : ℝ) :
    eval (unitG x) u t = charge x u t := by
  have h₂ : B2 (unitG x) u = (x.1:ℝ) * (var x u)^2 := by
    unfold B2 unitG var
    rw [sq,sum_mul,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun q _ => by push_cast;ring
  have h₃ : B3 (unitG x) u = (x.1:ℝ) * (var x u * quad x u) := by
    unfold B3 unitG var quad flat2
    rw [sum_mul,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun r _ => by rw [quadEq];push_cast;ring
  have h₄ : B4 (unitG x) u = (x.1:ℝ) * (quad x u)^2 := by
    unfold B4 unitG quad flat2
    rw [sq,sum_mul,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul,mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun s _ => by rw [quadEq,quadEq];push_cast;ring
  rw [eval,h₂,h₃,h₄,charge]
  ring

theorem eval_list (l : List Col) (u : Dir) (t : ℝ) :
    eval (gram l) u t = (l.map (fun x => charge x u t)).sum := by
  induction l with
  | nil => simp [eval,B2,B3,B4,gram]
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,←square,←ih]
    simp only [eval,B2,B3,B4,gram,unitG,List.map_cons,List.sum_cons,Int.cast_add,
      add_mul,sum_add_distrib]
    ring

theorem via (u : Dir) (t : ℝ) {l : List Col} {g : List ℕ}
    (hv : valid l) (hc : Complete l 0 g) :
    eval (fetch g) u t = (l.map (fun x => charge x u t)).sum := by
  rw [←eval_list]
  have hp (i : C) : i.val < 380 := by omega
  simp only [eval,B2,B3,B4,gram_eq hv hc (hp _) (hp _),
    gram_eq hv hc (hp _) (idx_u _ _),gram_eq hv hc (idx_u _ _) (idx_u _ _)]

end
end Thomson.EarlyJet.Kro.Joint.Bank
