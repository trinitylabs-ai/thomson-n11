import NeighborPSD
import NeighborData

namespace Thomson.Neighbor
open Finset
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def Test.w : Test → ℝ → ℝ
  | .constant, _ => 1
  | .near, x => ((1+x)/2)^2
  | .far, x => ((1-x)/2)^2

theorem Test.unit (l : Test) {x : ℝ} (h : -1 ≤ x) (hu : x ≤ 29/50) :
    0 ≤ l.w x ∧ l.w x ≤ 1 := by
  cases l with
  | constant => simp [w]
  | near => exact ⟨sq_nonneg _,pow_le_one₀ (by linarith) (by linarith)⟩
  | far => exact ⟨sq_nonneg _,pow_le_one₀ (by linarith) (by linarith)⟩

def Cut.weight (c : Cut) := (c.n:ℝ)/c.d
def Cut.coeff (t : S → S → ℝ) (c : Cut) :=
  c.weight * row t (c.lo/c.den : ℝ) c.count c.which.w
def money (t : S → S → ℝ) (xs : List Cut) := (xs.map (Cut.coeff t)).sum

theorem round_up (n d : ℕ) (hd : 0 < d) :
    (n:ℝ)/d ≤ (((n*10^18 + d - 1)/d : ℕ):ℝ) / 10^18 := by
  let a := n*10^18+d-1
  have h : n*10^18 ≤ a/d*d := by
    have hm := Nat.mod_add_div a d
    have hl := Nat.mod_lt a hd
    rw [Nat.mul_comm d] at hm
    dsimp [a] at *
    omega
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast h

theorem budget (t : S → S → ℝ) (hs : ∀ i j, t i j = t j i) (hd : ∀ i, t i i = 1)
    (hp : PSD t) (hc : ∀ i j, i ≠ j → -1 ≤ t i j ∧ t i j ≤ 29/50)
    (xs : List Cut) (ok : xs.all (fun c => decide c.ok) = true) :
    0 ≤ money t xs + (scoreUpper xs:ℝ) / 10^18 * (global t / 2) := by
  have hg : 0 ≤ global t / 2 := by have := total_nn _ hp;positivity
  induction xs with
  | nil => simp [money,scoreUpper]
  | cons c xs ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    have ht := ih ok.2
    obtain ⟨h1,h2,h3,h4⟩ := ok.1
    have ha : (c.lo:ℝ)/c.den < 29/50 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num),mul_comm _ (50:ℝ)]
      exact_mod_cast h3
    have hb : (5:ℝ) ≤ c.count := by exact_mod_cast h4
    have hl := row_lower t hs hd hp hc ha hb (fun x h u => c.which.unit h u)
    have hq := mul_le_mul_of_nonneg_left hl (show 0 ≤ c.weight by unfold Cut.weight;positivity)
    have hr := mul_le_mul_of_nonneg_right (round_up c.n c.d h1) hg
    have e : money t (c::xs) = c.coeff t + money t xs := by simp [money]
    rw [e,Cut.coeff,scoreUpper,Nat.cast_add]
    unfold Cut.weight at *
    linarith only [hq,hr,ht]

/-- Concrete weighted sum of the nine rows and its assigned part of P1 and P2.
This theorem has no hypothesis about the number of points in a spherical cap. -/
theorem account (p : S → Vec) (hs : ∀ i, ∑ k, (p i k)^2 = 1)
    (hc : ∀ i j, i ≠ j → -1 ≤ ip (p i) (p j) ∧ ip (p i) (p j) ≤ 29/50) :
    let t := fun i j => ip (p i) (p j)
    0 ≤ money t cuts + 6/100000000 * global t := by
  let t := fun i j => ip (p i) (p j)
  have sym (i j : S) : t i j = t j i := sum_congr rfl (fun k _ => mul_comm _ _)
  have d (i : S) : t i i = 1 := by simpa only [t,ip,pow_two] using hs i
  have hp : PSD t := gram_psd p hs
  have hl := budget t sym d hp hc cuts accurate.1
  have hr : (scoreUpper cuts:ℝ) ≤ 120000000000 := by exact_mod_cast accurate.2.1
  have hq := mul_le_mul_of_nonneg_right hr (total_nn t hp)
  change 0 ≤ money t cuts + 6/100000000 * global t
  linarith only [hl,hq]

end
end Thomson.Neighbor
#print axioms Thomson.Neighbor.account
