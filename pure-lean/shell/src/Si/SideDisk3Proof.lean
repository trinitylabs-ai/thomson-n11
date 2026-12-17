import ShellPhysicalKLWeight
import SideDisk3Data
import SideBandPrice
namespace Thomson.PackedShell.Weight.Disk3
open Finset EarlyJet.Packed Convolution
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 22000
theorem adjust_eval {a c : R} (ha : fits 8 a) (hc : fits 8 c) (u : Fin 4 → ℝ) :
    atPt (adjust a c) u = atPt a u * atPt c u / grid := by
  simp only [atPt,adjust,div_mul_eq_mul_div]
  rw [←Finset.sum_div]
  change atPt (cut a c) u / _ = _
  rw [cut_eval ha hc (by decide)]
  rfl

theorem shift {x y : Ends} {b d p q : Bank} {a c : R} (ha : Certified x) (hY : Certified y)
    (hb : FitsBank b) (hd : FitsBank d) (hp : FitsBank p) (hq : FitsBank q)
    (hl : lo x y b p = true) (hu : hi x y d q = true)
    (hc : Inside x a) (hw : Inside y c) (hf : fits 8 a) (hf' : fits 8 c)
    (hNN : ∀u : Fin 4 → ℝ, 0 ≤ atPt a u)
    (hDISC : ∀u : Fin 4 → ℝ, localNorm u ≤ 1 → 0 ≤ atPt c u) : Shift b d p q := by
  intro v hv
  refine ⟨(fun i j k l => v i j k l - unpack (adjust a c) i j k l),?_,?_⟩
  · intro i hI j hj k hk l hL
    obtain ⟨L,U⟩ := hv i hI j hj k hk l hL
    have hk' := (unpacked hI hj hk hL).1
    let m : Fin dim := ⟨key i j k l,hk'⟩
    have hkey : 441*j+(21*l+k) < 9261 := by omega
    have eq (t : Bank) (ht : FitsBank t) : (coeff t m:ℝ) = read0 t i j k l := by
      change ((raw (join t) (9261*i+(441*j+(21*l+k))) - 2^50:ℤ):ℝ) = _
      rw [join_slot ht _ _ hI hkey,raw,read0,val]
      unfold Convolution.width
      push_cast
      rfl
    have low := Int.cast_le (R:=ℝ) |>.mpr (floor_diff ha hY hb hp hl m)
    have high := Int.cast_le (R:=ℝ) |>.mpr (ceil_diff ha hY hd hq hu m)
    push_cast at low high
    rw [eq b hb,eq p hp] at low
    rw [eq q hq,eq d hd] at high
    have en := conv_bound ha hY hc hw (Fin.castAdd dim m)
    have s : adjust a c m ≤ read0 b i j k l - read0 p i j k l :=
      (div_le_iff₀' g_pos).mpr (en.2.trans low)
    have t : read0 q i j k l - read0 d i j k l ≤ adjust a c m :=
      (le_div_iff₀' g_pos).mpr (high.trans en.1)
    have e0 : Convolution.unpack (adjust a c) i j k l = adjust a c m := by
      rw [Convolution.unpack,dif_pos hk']
    change read0 p i j k l ≤ v i j k l - Convolution.unpack (adjust a c) i j k l ∧
      read0 q i j k l ≤ -(v i j k l - Convolution.unpack (adjust a c) i j k l)
    rw [e0]
    constructor <;> linarith only [s,t,L,U]
  · intro u hu
    have hn : 0 ≤ poly (unpack (adjust a c)) (u 0) (u 1) (u 2) (u 3) := by
      rw [unpack_eval,adjust_eval hf hf']
      exact div_nonneg (mul_nonneg (hNN u) (hDISC u hu)) g_pos.le
    suffices poly (fun i j k l => v i j k l - unpack (adjust a c) i j k l) (u 0) (u 1) (u 2) (u 3) =
        poly v (u 0) (u 1) (u 2) (u 3) - poly (unpack (adjust a c)) (u 0) (u 1) (u 2) (u 3) by
      rw [this]
      exact sub_le_self _ hn
    simp only [poly,eval4,Thomson.PackedShell.line,mul_sub,sum_sub_distrib]


theorem disk3_eval (e : Entry) (z : Fin 4 → ℝ) :
    Stencil.Q e source (fun i => z i * Stencil.radius) = localNorm z ^ 3 * (1 - localNorm z) := by
  norm_num [Stencil.Q,source,source6,source8,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,localNorm,Fin.sum_univ_four] <;> ring

theorem from_stencil {x y : Ends} {b d p q : Bank} {t : Stencil.Tree}
    {e : Entry} {u : Stencil.Bin} (he : KL.valid e)
    (hu : Stencil.verified e u) (ha : Convolution.valid x = true)
    (hY : Convolution.valid y = true)
    (hb : FitsBank b) (hd : FitsBank d) (hp : FitsBank p) (hq : FitsBank q)
    (hl : lo x y b p = true) (hm : hi x y d q = true)
    (ht : Stencil.replay 8 u x t) (hs : positive t = true)
    (hy : Stencil.replay 8 u y source) : Shift b d p q := by
  refine shift (certified ha) (certified hY) hb hd hp hq hl hm
    (Stencil.inside he hu (by decide : 8 ≤ 8) (certified ha) ht)
    (Stencil.inside he hu (by decide : 8 ≤ 8) (certified hY) hy)
    (Stencil.tree_fits (by decide : 8 ≤ 8) ht.2.1 _)
    (Stencil.tree_fits (by decide : 8 ≤ 8) hy.2.1 _) ?_ ?_
  · intro z
    change 0 ≤ atPt (Stencil.vector e t) z
    rw [stencil_eval (by decide : 8 ≤ 8) ht.2.1]
    exact mul_nonneg g_pos.le (positive_value hs e _)
  · intro z hz
    change 0 ≤ atPt (Stencil.vector e source) z
    rw [stencil_eval (by decide : 8 ≤ 8) hy.2.1,disk3_eval]
    exact mul_nonneg g_pos.le (mul_nonneg (pow_nonneg (by unfold localNorm; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)) 3) (sub_nonneg.mpr hz))


end
end Thomson.PackedShell.Weight.Disk3

namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
theorem atDisk42 {n : Fin 55} {b d : Bank}
    (hg : (menu n).guard ≤ 2^40)
    (hc : sourceInside (pick n) (Horizon.H 14092862) b d (Q (pick n) (menu n).source))
    (ht : ∀ f < 16, Weight.Sign b d f (menu n).guard) : SideOne (21/50) n := by
  intro r v hr hu hv hcap
  rw [Packet.localPrice,Packet.price_eq (menu_test n) (pick n)]
  have z : (1+2/10^12)*(21/50:ℝ)^2 ≤ (Horizon.H 14092862)^2 := by norm_num [Horizon.H]
  exact Weight.price_at hg (by norm_num [Horizon.H]) hc ht hv hr (hu.trans (by norm_num)) hcap
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 2) (by norm_num)).trans z)
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Weight.Disk3.from_stencil
#print axioms Thomson.PackedShell.Stencil.atDisk42
