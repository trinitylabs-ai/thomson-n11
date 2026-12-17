import SideBridge42
import SideHalf48
import SideExtra

namespace Thomson.Frame33.Parity
open Finset Norm PoseData Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 19000

/-- Each family of four rotations shares one bound on the scaled projection.
    Round only once after including both the physical and parity errors. -/
def liveMark (n : Fin 8) : ℤ := if n.val < 4 then 4149 else 8988

theorem scaledMass : ∀ n : Fin 8,
    50 * 1000000 * 256 * mass (pose n) ≤
      (liveMark n * 1000000 - 888 * 256) * (pose n).v ^ 2 := by decide +kernel

theorem liveNorm (n : Fin 8) :
    50 * lengthSq (Literal.vec (pose n)) + 888/1000000 ≤ (liveMark n : ℝ)/256 := by
  have hp := valid_all n
  have hz : (50:ℝ) * 1000000 * 256 * (mass (pose n):ℝ) ≤
      ((liveMark n:ℝ) * 1000000 - 888 * 256) * ((pose n).v:ℝ) ^ 2 := by
    exact_mod_cast scaledMass n
  have hv := Literal.vpos _ hp
  rw [Literal.squared _ hp]
  field_simp
  linarith only [hz]

def Live (r : ℝ) (v : V19) : Prop := ∀ n : Fin 8,
    100 * r * (Literal.SideCopy.lin (Literal.vec (pose n)) v + 1/100000) ≤
      (liveMark n:ℝ) / 256

theorem livePhysical {p : Configuration 11} {r : ℝ} (h : Registered p r)
    (hr : 1/4 ≤ r) : Live r h.unitDirection := by
  intro n
  have hp := valid_all n
  let m := lengthSq (Literal.vec (pose n))
  have hp0 : 0 < r := h.pos
  have cut : m ≤ 2*r*((m/(2*r)+2/10^6) - 2/10^6) := by
    rw [add_sub_cancel_right, mul_div_cancel₀ _ (by positivity : 2*r ≠ 0)]
  have hc := h.copy_from_scalar (Literal.labeling _ hp) (Literal.matrix _ hp)
    (Literal.vec (pose n)) (Literal.vec_le n) hr le_rfl
    ((Literal.aligned _ hp (ext_check _)).trans (by norm_num)) cut
  calc
    _ ≤ 100*r*((m/(2*r)+2/10^6) + 1/100000) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hc _) (by positivity)
    _ = 50*m + 1200/1000000*r := by field_simp; ring
    _ ≤ 50*m + 888/1000000 := by linarith only [h.upper]
    _ ≤ _ := liveNorm n

theorem liveSigned {r : ℝ} {x : V19} (hr : 0 ≤ r)
    (hc : Live r (Frame.push (A change) x)) (s : D) (n : Fin 8) (v : V19)
    (he : Literal.SideCopy.lin v (sign change s x) -
      Literal.SideCopy.lin (Literal.vec (pose n)) (Frame.push (A change) x) ≤ 1/100000) :
    32 * Literal.SideCopy.lin v (sign change s (fun j => r/(8/25)*x j)) ≤
      (liveMark n:ℝ)/256 := by
  have hscale : Literal.SideCopy.lin v (sign change s (fun j => r/(8/25)*x j)) =
      r/(8/25) * Literal.SideCopy.lin v (sign change s x) := by
    simp only [Literal.SideCopy.lin,sign,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hscale, ← mul_assoc, show 32 * (r/(8/25)) = 100*r by ring]
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp he) (by positivity : 0 ≤ 100*r)).trans (hc n)

namespace SideHalf
def liveId (s : D) : Fin 8 := ⟨(poseId s).val, by omega⟩
theorem liveMark_eq : ∀ s, liveMark (liveId s) = 4149 := by decide +kernel
def livePlane (H : ℝ) (u : V19) : ℝ :=
  4149/(256*H) - 32/H * Literal.SideCopy.lin price u
theorem liveNonneg {x : V19} {r H : ℝ} (hH : 0 < H) (hx : lengthSq x = 1)
    (hc : Live r (Frame.push (A change) x)) (hr : 0 ≤ r) (s : D) :
    0 ≤ livePlane H (sign change s (fun j => r/(8/25)*x j)) := by
  have hh := liveSigned hr hc s (liveId s) price (error hx s)
  rw [liveMark_eq] at hh
  norm_num only [Int.cast_ofNat] at hh
  rw [livePlane, sub_nonneg, div_mul_eq_mul_div, show (4149:ℝ)/(256*H) = 4149/256/H by field_simp]
  exact div_le_div_of_nonneg_right hh hH.le
end SideHalf
namespace SideExtra
def liveId (s : D) : Fin 8 := ⟨4+(poseId s).val, by omega⟩
theorem liveMark_eq : ∀ s, liveMark (liveId s) = 8988 := by decide +kernel
def livePlane (H : ℝ) (u : V19) : ℝ :=
  8988/(256*H) - 32/H * Literal.SideCopy.lin price u
theorem liveNonneg {x : V19} {r H : ℝ} (hH : 0 < H) (hx : lengthSq x = 1)
    (hc : Live r (Frame.push (A change) x)) (hr : 0 ≤ r) (s : D) :
    0 ≤ livePlane H (sign change s (fun j => r/(8/25)*x j)) := by
  have hh := liveSigned hr hc s (liveId s) price (error hx s)
  rw [liveMark_eq] at hh
  norm_num only [Int.cast_ofNat] at hh
  rw [livePlane, sub_nonneg, div_mul_eq_mul_div, show (8988:ℝ)/(256*H) = 2247/64/H by field_simp <;> ring]
  exact div_le_div_of_nonneg_right hh hH.le
end SideExtra
end
end Thomson.Frame33.Parity
#print axioms Thomson.Frame33.Parity.livePhysical
#print axioms Thomson.Frame33.Parity.SideHalf.liveNonneg
#print axioms Thomson.Frame33.Parity.SideExtra.liveNonneg

namespace Thomson.Frame33.Parity
open Finset Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical Thomson.BridgeMove
open Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.PackedShell.Stencil
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

/-- Only the original nearest pose is required to satisfy the copy inequalities.
The other three poses contribute energy and cap bounds via transport. -/
theorem liveBand {a b L : ℝ} (ha0 : 1/4 ≤ a) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 37/50)
    (hL : b ≤ L) (cap : CapChain.PhysicalPrices comparisonU)
    (hp : ∀ n, SideOne L n)
    (h : ∀ (r : ℝ) (x : V19), a ≤ r → r ≤ b → lengthSq x = 1 →
      Live r (Frame.push (A change) x) →
      4*(139/10^6) < r^2*(∑ s, Blossom.normalized (c all (sign change s x)) r)) :
    RootCover.Band a b := by
  intro p hmin hlo hhi
  obtain ⟨r,hr,ht,⟨w⟩⟩ := registration_interval hmin.1 ha hb hlo hhi (ha.le.trans hab)
  obtain ⟨x,hx,hw⟩ := push_surj normal (x:=w.unitDirection) w.unitDirection_unit
  have hc : Live r (Frame.push (A change) x) := by
    rw [hw]
    exact livePhysical w (ha0.trans hr)
  have each (s : D) :
      r^2 * Blossom.normalized (c all (sign change s x)) r ≤
        (1/1000000:ℝ) + 138/10^6 := by
    obtain ⟨o,ho,hd⟩ := four s
    have nc := nearby normal ho hd hx w.pos.le (ht.trans (hb.trans (by norm_num)))
    rw [hw] at nc
    obtain ⟨hcap,he⟩ := (act ho).transported cap hmin w nc
    have hy := (normsign change s x).trans hx
    have hv := (normpush _ (orth normal) _).trans hy
    have tr := transfer_at hy w.pos.le (ht.trans (hb.trans (by norm_num))) hcap
      (fun n => hp n w.pos.le (ht.trans hL) hv hcap)
    exact tr.trans (add_le_add_left (sub_le_iff_le_add'.mpr he) _)
  have total := sum_le_sum (s:=univ) fun s _ => each s
  rw [← mul_sum] at total
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,D] at total
  exact False.elim ((not_le_of_gt (h r x hr ht hx hc)) (total.trans (by norm_num)))

end
end Thomson.Frame33.Parity
#print axioms Thomson.Frame33.Parity.liveBand
