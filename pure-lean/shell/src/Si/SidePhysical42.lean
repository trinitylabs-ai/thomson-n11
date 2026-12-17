import SidePrice42
import SideBridge42

namespace Thomson.Prism.Route.Cash42
open Finset Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.EarlyJet.Solo
open Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
open Thomson.Frame33 Thomson.PackedShell.Stencil
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem priceAll {b : Bars} {w : List Poly}
    {x : Letter → ℝ} {q : ℝ} (hl : 1 ≤ q) (hu : q ≤ 441/256)
    (ha : |evl x (diff42 b w)| ≤ (toll42:ℝ)) (u : Fin 4 → Dir)
    (hv : ∀ s, alt s x = pluck (u s))
    (hq : ∀ s, evl (pluck (u s)) radial = q)
    (hp : ∀ s, 0 ≤ Parity.SideHalf.side (u s)) :
    4 * debit42 q < ∑ s, Blossom.normalized (c all (u s)) (8/25) := by
  have he (s : Fin 4) : evl (alt s x) (offer42 b w) ≤
      441*C * (Blossom.normalized (c all (u s)) (8/25) - debit42 q - q/2^15) := by
    rw [hv]
    simpa only [hq s] using taken b w (u s) ((hq s).trans_le hu) (hp s)
  have h₁ := sum_le_sum (s:=univ) (fun s _ => he s)
  rw [← observe] at h₁
  have h₂ := (abs_le.mp ha).1
  unfold diff42 at h₂
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib] at h₁
  norm_num only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h₁
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 441*C from mul_nonneg (by norm_num) cp.le)
  linarith only [h₁,h₂,reserve hl]

def Goal42 : Prop := ∀ (k : Fin 5) (r : ℝ) (x : Dir),
    RootCover.grid 50 16 k.val ≤ r → r ≤ RootCover.grid 50 16 (k.val+1) →
    lengthSq x = 1 → Literal.Cone r (Frame.push (Parity.A Parity.change) x) →
    4*(139/10^6) < r^2*(∑ s, Blossom.normalized (c all (Parity.sign Parity.change s x)) r)

theorem gridLimits (k : Fin 5) :
    8/25 ≤ RootCover.grid 50 16 k.val ∧
    RootCover.grid 50 16 k.val ≤ RootCover.grid 50 16 (k.val+1) ∧
    RootCover.grid 50 16 (k.val+1) ≤ 21/50 := by
  have hh : (k.val:ℝ) ≤ 4 := by exact_mod_cast (show k.val ≤ 4 by omega)
  have hh' : (0:ℝ) ≤ k.val := by positivity
  unfold RootCover.grid
  push_cast
  constructor
  · linarith only [hh']
  constructor <;> linarith only [hh]

theorem harvest42 {b : Bars} {w : List Poly} (hg : Good b w)
    (ht : ∀ i, tested b w i) : Goal42 := by
  intro k r x hlo hhi hx hc
  obtain ⟨lo,_,hi⟩ := gridLimits k
  have hr := lo.trans hlo
  have hu := hhi.trans hi
  let a := r / (8/25)
  have ha : 1 ≤ a := by dsimp [a]; linarith only [hr]
  have hd : a ≤ 21/16 := by dsimp [a]; linarith only [hu]
  have ha0 := zero_le_one.trans ha
  have h1 : 1 ≤ a^2 := one_le_pow₀ ha
  have h2 : a^2 ≤ 441/256 :=
    (pow_le_pow_left₀ ha0 hd 2).trans (by norm_num)
  have hb (j : Letter) : |pluck (dil a x) j| ≤ 21/16 := by
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [pluck0,abs_one]; norm_num
    · rw [pluckS,dil,abs_mul,abs_of_nonneg ha0]
      exact (mul_le_of_le_one_right ha0 (le_of_sq_le_sq
        (by rw [sq_abs,one_pow]; exact (single_le_sum (fun k _ => sq_nonneg (x k))
          (mem_univ i)).trans_eq hx) zero_le_one)).trans hd
  have hp (s : Fin 4) : 0 ≤ Parity.SideHalf.side (dil a (Parity.sign Parity.change s x)) := by
    have e : dil a (Parity.sign Parity.change s x) =
        Parity.sign Parity.change s (fun j => r/(8/25)*x j) := by
      funext j
      unfold a dil Parity.sign
      ring
    rw [e]
    exact Parity.SideHalf.nonnegative hx hc k hlo hhi s
  have hh := priceAll h1 h2 (covered42 hg ht _ (pluck0 _) hb)
    (fun s => dil a (Parity.sign Parity.change s x)) (select a x)
    (fun s => radial_dil ((Parity.normsign _ s x).trans hx) a) hp
  have he (s : Fin 4) : (8/25:ℝ)^2 *
      Blossom.normalized (c all (dil a (Parity.sign Parity.change s x))) (8/25) =
      r^2 * Blossom.normalized (c all (Parity.sign Parity.change s x)) r := by
    rw [show c all (dil a (Parity.sign Parity.change s x)) =
      amp (c all (Parity.sign Parity.change s x)) a from funext (scale_c all _ a)]
    exact Solo.convert (by norm_num)
  rw [mul_sum]
  simp_rw [← he]
  rw [← mul_sum]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hh (by norm_num))
  unfold a
  linarith only [dominates hr hu]

theorem physical42 (h : Goal42) (cap : CapChain.PhysicalPrices comparisonU)
    (hp : ∀ n, SideOne (21/50) n) (k : ℕ) (hk : k ≤ 4) :
    RootCover.Band (RootCover.grid 50 16 k) (RootCover.grid 50 16 (k+1)) := by
  let j : Fin 5 := ⟨k,by omega⟩
  obtain ⟨a,b,d⟩ := gridLimits j
  exact Parity.coneBand ((by norm_num : (0:ℝ) < 8/25).trans_le a) b
    (d.trans (by norm_num)) d cap hp (fun r x => h j r x)
end
end Thomson.Prism.Route.Cash42
#print axioms Thomson.Prism.Route.Cash42.harvest42
#print axioms Thomson.Prism.Route.Cash42.physical42
