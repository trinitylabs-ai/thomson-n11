import EarlyJetJointTerms
import EarlyJetCollect
namespace Thomson.EarlyJet.Kro.Joint
open Finset Packet Packed
open Thomson.Radix.Panel (fits)
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 5000

theorem flat_cost {a : Mat} {b : ℤ} (ha : ∀ p q, |a p q| ≤ b)
    {u : Dir} (hu : (∑ p, u p ^ 2) = 1) :
    |flat2 u a| ≤ 361 * (b:ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht : (∑ p : C, |∑ q, (a p q:ℝ) * u p * u q|) ≤ ∑ _p : C, ∑ _q : C, (b:ℝ) := by
    refine sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
    rw [abs_mul,abs_mul]
    calc
      _ ≤ |(a p q:ℝ)| * 1 * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left (u_abs hu _) (abs_nonneg _))
        (u_abs hu _) (abs_nonneg _) (by positivity)
      _ ≤ _ := by simpa using (show |(a p q:ℝ)| ≤ b by exact_mod_cast ha p q)
  refine ht.trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,C,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem Priced.bound {w d : ℕ} {z : Word} {x : ℝ} {u : Dir}
    (hx : Priced w u z x) (hb : bounded w 361 z d = true)
    (hu : (∑ p, u p ^ 2) = 1) : |x| ≤ 361 * (d:ℝ) := by
  obtain ⟨a,ha,hb',rfl⟩ := hx
  simpa using flat_cost (clamp hb' ha hb) hu

def factor (u : Dir) (x : ℕ) := flat2 u (slot x) / (R:ℝ)
def raw (y : Point) (v : Kro.Vec) := Collar.H * form y 2 support2 v / (M:ℝ)

theorem Rpos : 0 < (R:ℝ) := by norm_num [R]
theorem scaleEq : (rate:ℝ) = Collar.H*(R:ℝ) := by norm_num [rate,Collar.H,R]

variable {u : Dir} {i j : S} {x : ℕ} {v : Kro.Vec} {y : Point}

theorem factor_bound (hu : (∑ p, u p ^ 2) = 1) (hx : fits lane bits 361 x = true) :
    |factor u x| ≤ 3300 := by
  have h := flat_cost (b:=2^bits) (exp_mass hx wide) hu
  rw [factor,abs_div,abs_of_pos Rpos,div_le_iff₀ Rpos]
  exact h.trans (by norm_num [bits,R])

theorem near_bound (hu : (∑ p, u p ^ 2) = 1) (hd : (0:ℝ) < dd i j)
    (h : Link u i j y) (hx : fits lane bits 361 x = true)
    (ha : near i j v x = true) :
    |raw y v - factor u x| ≤ 361/(R:ℝ) := by
  have hw : (0:ℝ) < weight i j := by
    have := Mpos
    unfold weight
    push_cast
    positivity
  have he : Priced wide u
      (((term wide i j v).scale rate).sub ((expand wide x).scale (weight i j)))
      (((weight i j:ℝ)*R)*(raw y v - factor u x)) := by
    have ht := ((priced wide h v).scale rate).sub ((packed_price hx).scale (weight i j))
    refine Eq.mp (congrArg (Priced wide u _) ?_) ht
    rw [raw,factor,scaleEq]
    have := Rpos
    have hm := Mpos
    unfold weight
    push_cast
    field_simp
    <;> ring
  have hb := he.bound ha hu
  rw [abs_mul,abs_of_pos (mul_pos hw Rpos),←Int.cast_natCast,
    Int.toNat_of_nonneg (by exact_mod_cast hw.le)] at hb
  apply le_of_mul_le_mul_left _ (mul_pos hw Rpos)
  exact hb.trans (le_of_eq (by norm_num [R]; ring))

theorem signed_bound (hu : (∑ p, u p ^ 2) = 1) (hd : (0:ℝ) < dd i j)
    (h : Link u i j y) (hx : fits lane bits 361 x = true)
    (ha : near i j v x = true) {pm : ℤ} (hp : -1 ≤ pm ∧ pm ≤ 1) :
    (pm:ℝ)*factor u x ^ 2 - 3/10^9 ≤ (pm:ℝ)*raw y v ^ 2 := by
  have h₀ := near_bound hu hd h hx ha
  have h₁ := factor_bound hu hx
  have h₂ := abs_sub_abs_le_abs_sub (raw y v) (factor u x)
  have hu' : |raw y v + factor u x| ≤ 6601 :=
    (abs_add_le _ _).trans (by unfold R at h₀;norm_num at h₀;linarith only [h₀,h₁,h₂])
  have hm := mul_le_mul h₀ hu' (abs_nonneg _) (by have := Rpos; positivity)
  rw [←abs_mul,mul_comm (raw y v - factor u x),←sq_sub_sq,abs_sub_comm] at hm
  have hn : |(pm:ℝ)| ≤ 1 := by exact_mod_cast abs_le.mpr hp
  have hj := (le_abs_self _).trans
    ((abs_mul (pm:ℝ) (factor u x ^ 2 - raw y v ^ 2)).le.trans
      (mul_le_mul hn hm (abs_nonneg _) (by norm_num)))
  norm_num [R] at hj
  linarith only [hj]

end
end Thomson.EarlyJet.Kro.Joint
