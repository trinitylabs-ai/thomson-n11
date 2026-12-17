import SideEllMetric
import SideLateDisk
namespace Thomson.PackedShell.Weight.Regional
open Finset EarlyJet.Packed Convolution
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 11000000
set_option maxRecDepth 22000

variable {F : (Fin 4 → ℝ) → Prop}
def Shift (F : (Fin 4 → ℝ) → Prop) (b d p q : Bank) : Prop :=
  ∀ v, bounds b d v → ∃ w, bounds p q w ∧
    ∀ u : Fin 4 → ℝ, localNorm u ≤ 1 → F u →
      poly w (u 0) (u 1) (u 2) (u 3) ≤ poly v (u 0) (u 1) (u 2) (u 3)

theorem lift {b d p q : Bank} (h : Weight.Shift b d p q) : Shift F b d p q := by
  intro v hv
  obtain ⟨w,hw,k⟩ := h v hv
  exact ⟨w,hw,fun u hu _ => k u hu⟩

theorem attach {b d p q a c : Bank} (h : Weight.Shift b d p q) (k : Shift F p q a c) :
    Shift F b d a c := by
  intro v hv
  obtain ⟨w,hw,h₁⟩ := h v hv
  obtain ⟨t,ht,h₂⟩ := k w hw
  exact ⟨t,ht,fun u hu hf => (h₂ u hu hf).trans (h₁ u hu)⟩

theorem shift {x y : Ends} {b d p q : Bank} {a c : R} (ha : Certified x) (hY : Certified y)
    (hb : FitsBank b) (hd : FitsBank d) (hp : FitsBank p) (hq : FitsBank q)
    (hl : lo x y b p = true) (hu : hi x y d q = true)
    (hc : Inside x a) (hw : Inside y c) (hf : fits 8 a) (hf' : fits 8 c)
    (hNN : ∀u : Fin 4 → ℝ, 0 ≤ atPt a u)
    (hDISC : ∀u : Fin 4 → ℝ, F u → 0 ≤ atPt c u) : Shift F b d p q := by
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
  · intro u _ hu
    have hn : 0 ≤ poly (unpack (adjust a c)) (u 0) (u 1) (u 2) (u 3) := by
      rw [unpack_eval,Disk3.adjust_eval hf hf']
      exact div_nonneg (mul_nonneg (hNN u) (hDISC u hu)) g_pos.le
    suffices poly (fun i j k l => v i j k l - unpack (adjust a c) i j k l) (u 0) (u 1) (u 2) (u 3) =
        poly v (u 0) (u 1) (u 2) (u 3) - poly (unpack (adjust a c)) (u 0) (u 1) (u 2) (u 3) by
      rw [this]
      exact sub_le_self _ hn
    simp only [poly,eval4,Thomson.PackedShell.line,mul_sub,sum_sub_distrib]


theorem from_stencil {source : Stencil.Tree} {x y : Ends} {b d p q : Bank} {t : Stencil.Tree}
    {e : Entry} {u : Stencil.Bin} (he : KL.valid e)
    (hu : Stencil.verified e u) (ha : Convolution.valid x = true)
    (hY : Convolution.valid y = true)
    (hb : FitsBank b) (hd : FitsBank d) (hp : FitsBank p) (hq : FitsBank q)
    (hl : lo x y b p = true) (hm : hi x y d q = true)
    (ht : Stencil.replay 8 u x t) (hs : positive t = true)
    (hy : Stencil.replay 8 u y source)
    (heval : ∀ z : Fin 4 → ℝ, F z → 0 ≤ Stencil.Q e source (fun i => z i * Stencil.radius)) : Shift F b d p q := by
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
    rw [stencil_eval (by decide : 8 ≤ 8) hy.2.1]
    exact mul_nonneg g_pos.le (heval z hz)

def Sign (F : (Fin 4 → ℝ) → Prop) (b d : Bank) (f : ℕ) (g : ℝ) :=
  ∃p q, Shift F b d p q ∧ ∀x y z t : ℝ,
    x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
    g ≤ price (signed p q f) x y z t

theorem on_ball {b d : Bank} {g H : ℝ} (hH : 0 < H) {y : Fin 4 → ℝ}
    (hy : localNorm y ≤ H^2) (h : ∀ f < 16, Sign F b d f g)
    (hF : F (fun i => y i / H))
    (v : Tensor) (hv : bounds b d v) : g ≤ scaled v H y := by
  let u : Fin 4 → ℝ := fun i => y i / H
  have hσ : localNorm u ≤ 1 := by
    unfold localNorm at hy ⊢
    simp only [u,div_pow,←sum_div]
    exact (div_le_one (by positivity : 0 < H^2)).mpr hy
  have hu (i : Fin 4) : |u i| ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨abs_nonneg _,?_⟩
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs,one_pow]
    exact (single_le_sum (s:=univ) (f:=fun i => u i^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans hσ
  obtain ⟨p,q,s,k⟩ := h (choice (u 0) (u 1) (u 2) (u 3)) (flag_bits _ _ _ _).1
  obtain ⟨w,hw,hwv⟩ := s v hv
  exact (k _ _ _ _ (hu 0) (hu 1) (hu 2) (hu 3)).trans
    ((signed_lower hw (u 0) (u 1) (u 2) (u 3)).trans (hwv u hσ hF))


end
end Thomson.PackedShell.Weight.Regional
namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
theorem sideOnGuard {F : (Fin 4 → ℝ) → Prop} {n : Fin 55} {b d : Bank} {j : ℕ} {L : ℝ}
    (hj : 0 < j) (hL : L ≤ 740000000002/10^12) (htop : (1+2/10^12)*L^2 ≤ (Horizon.H j)^2)
    (hg : (menu n).guard ≤ 2^40)
    (hc : sourceInside (pick n) (Horizon.H j) b d (Q (pick n) (menu n).source))
    (hregion : ∀ (r : ℝ) (v : Fin 19 → ℝ), 0 ≤ r → r ≤ L → lengthSq v = 1 →
      Cap (N11Shell.shellChart r v) (5668513/10000000) →
      (∑ i, (r*v i)^2) ≤ (Horizon.H j)^2 →
      F (fun i => project (pick n) (fun j => r*v j) i / Horizon.H j))
    (ht : ∀ f < 16, Weight.Regional.Sign F b d f (menu n).guard) : SideOne L n := by
  intro r v hr hu hv hcap
  rw [Packet.localPrice,Packet.price_eq (menu_test n) (pick n)]
  have hpos : 0 < Horizon.H j := by unfold Horizon.H; positivity
  have hy : (1+2/10^12)*r^2 ≤ (Horizon.H j)^2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 2) (by norm_num)).trans htop
  have hy' := projection_op (valid_pick n) (fun j => r*v j)
  rw [radial_sq hv] at hy'
  have hh : (∑ j, (r*v j)^2) ≤ (Horizon.H j)^2 := by
    change lengthSq (fun j => r * v j) ≤ (Horizon.H j)^2
    rw [radial_sq hv]
    linarith only [hy,sq_nonneg r]
  exact Sparse.priced hg hpos hc hv hr (hu.trans hL) hcap (hy'.trans hy)
    (Weight.Regional.on_ball hpos (hy'.trans hy) ht (hregion r v hr hu hv hcap hh))
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Weight.Regional.from_stencil
#print axioms Thomson.PackedShell.Stencil.sideOnGuard
