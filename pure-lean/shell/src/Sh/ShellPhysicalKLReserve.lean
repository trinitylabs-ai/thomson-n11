import ShellPhysicalKLReserveInt
import ShellPhysicalKLHorizon

namespace Thomson.PackedShell.Reserve
open Finset EarlyJet.Packed Convolution
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

theorem floor_diff {x : Ends} {b p : Bank} (a : Certified x)
    (hb : FitsBank b) (hp : FitsBank p) (h : lo x b p = true) (i : Fin dim) :
    upper x x (Fin.castAdd dim i) ≤ (grid:ℤ)*(coeff b i - coeff p i) := by
  let f : W := fun k => (grid:ℤ)*(pad (coeff b) k - pad (coeff p) k) - upper x x k
  have sz (k) : 2 * |f k| < Convolution.base := by
    have e := upper_size a a k
    have s := bias_size b hb k
    have w := bias_size p hp k
    unfold f grid Convolution.base Convolution.width
    rw [abs_eq_max_neg]
    push_cast
    omega
  unfold lo at h
  have e := comparison h f sz (by
    dsimp only [f]
    rw [code_minus,code_scale,code_minus,code_pad,code_pad,
      coeff_code b hb,coeff_code p hp,upper_code a a]
    push_cast
    ring) (Fin.castAdd dim i)
  dsimp only [f] at e
  rw [pad_in,pad_in] at e
  exact sub_nonneg.mp e

theorem ceil_diff {x : Ends} {d q : Bank} (a : Certified x)
    (hd : FitsBank d) (hq : FitsBank q) (h : hi x d q = true) (i : Fin dim) :
    (grid:ℤ)*(coeff q i - coeff d i) ≤ lower x x (Fin.castAdd dim i) := by
  let f : W := fun k => lower x x k - (grid:ℤ)*(pad (coeff q) k - pad (coeff d) k)
  have sz (k) : 2 * |f k| < Convolution.base := by
    have e := lower_size a a k
    have s := bias_size d hd k
    have w := bias_size q hq k
    unfold f grid Convolution.base Convolution.width
    rw [abs_eq_max_neg]
    push_cast
    omega
  unfold hi at h
  have e := comparison h f sz (by
    dsimp only [f]
    rw [code_minus,code_scale,code_minus,code_pad,code_pad,
      coeff_code q hq,coeff_code d hd,lower_code a a]
    push_cast
    ring) (Fin.castAdd dim i)
  dsimp only [f] at e
  rw [pad_in,pad_in] at e
  exact sub_nonneg.mp e

def Shift (b d p q : Bank) : Prop :=
  ∀ v, bounds b d v → ∃ w, bounds p q w ∧
    ∀ x y z t : ℝ, poly w x y z t ≤ poly v x y z t

theorem unchanged (b d : Bank) : Shift b d b d :=
  fun v hv => ⟨v,hv,fun _ _ _ _ => le_rfl⟩

theorem thenShift {b d p q a c : Bank} (h : Shift b d p q) (k : Shift p q a c) :
    Shift b d a c := by
  intro v hv
  obtain ⟨w,hw,l⟩ := h v hv
  obtain ⟨u,hu,r⟩ := k w hw
  exact ⟨u,hu,fun x y z t => (r x y z t).trans (l x y z t)⟩

theorem shift {x : Ends} {b d p q : Bank} {a : R} (ha : Certified x)
    (hb : FitsBank b) (hd : FitsBank d) (hp : FitsBank p) (hq : FitsBank q)
    (hl : lo x b p = true) (hu : hi x d q = true)
    (hc : Inside x a) (hf : fits 6 a) : Shift b d p q := by
  intro v hv
  refine ⟨(fun i j k l => v i j k l - unpack (sq a) i j k l),?_,?_⟩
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
    have low := Int.cast_le (R:=ℝ) |>.mpr (floor_diff ha hb hp hl m)
    have high := Int.cast_le (R:=ℝ) |>.mpr (ceil_diff ha hd hq hu m)
    push_cast at low high
    rw [eq b hb,eq p hp] at low
    rw [eq q hq,eq d hd] at high
    have en := conv_bound ha ha hc hc (Fin.castAdd dim m)
    have s : sq a m ≤ read0 b i j k l - read0 p i j k l :=
      (div_le_iff₀' g_pos).mpr (en.2.trans low)
    have t : read0 q i j k l - read0 d i j k l ≤ sq a m :=
      (le_div_iff₀' g_pos).mpr (high.trans en.1)
    have e0 : Convolution.unpack (sq a) i j k l = sq a m := by
      rw [Convolution.unpack,dif_pos hk']
    change read0 p i j k l ≤ v i j k l - Convolution.unpack (sq a) i j k l ∧
      read0 q i j k l ≤ -(v i j k l - Convolution.unpack (sq a) i j k l)
    rw [e0]
    constructor <;> linarith only [s,t,L,U]
  · intro x₁ y z t
    let u : Fin 4 → ℝ := ![x₁,y,z,t]
    have hn : 0 ≤ poly (unpack (sq a)) x₁ y z t := by
      change 0 ≤ poly (unpack (sq a)) (u 0) (u 1) (u 2) (u 3)
      rw [unpack_eval,sq_eval hf]
      exact div_nonneg (sq_nonneg _) g_pos.le
    suffices poly (fun i j k l => v i j k l - unpack (sq a) i j k l) x₁ y z t =
        poly v x₁ y z t - poly (unpack (sq a)) x₁ y z t by
      rw [this]
      exact sub_le_self _ hn
    simp only [poly,eval4,Thomson.PackedShell.line,mul_sub,sum_sub_distrib]

theorem from_stencil {x : Ends} {b d p q : Bank} {t : Stencil.Tree}
    {e : Entry} {u : Stencil.Bin} (he : KL.valid e)
    (hu : Stencil.verified e u) (ha : Convolution.valid x = true)
    (hb : FitsBank b) (hd : FitsBank d) (hp : FitsBank p) (hq : FitsBank q)
    (hl : lo x b p = true) (hm : hi x d q = true)
    (ht : Stencil.replay 6 u x t) : Shift b d p q :=
  shift (certified ha) hb hd hp hq hl hm
    (Stencil.inside he hu (by decide : 6 ≤ 8) (certified ha) ht)
    (Stencil.tree_fits (by decide : 6 ≤ 8) ht.2.1 _)

def Sign (b d : Bank) (f : ℕ) (g : ℝ) :=
  ∃p q, Shift b d p q ∧ ∀x y z t : ℝ,
    x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
    g ≤ price (signed p q f) x y z t

theorem all_signs {b d : Bank} {g : ℝ} (h : ∀ f < 16, Sign b d f g) : boundedAt b d g := by
  intro v hv x y z t hx hy hz ht
  obtain ⟨p,q,s,k⟩ := h (choice x y z t) (flag_bits _ _ _ _).1
  obtain ⟨w,hw,hwv⟩ := s v hv
  exact (k |x| |y| |z| |t| ⟨abs_nonneg _,hx⟩ ⟨abs_nonneg _,hy⟩
    ⟨abs_nonneg _,hz⟩ ⟨abs_nonneg _,ht⟩).trans ((signed_lower hw x y z t).trans (hwv x y z t))

end
end Thomson.PackedShell.Reserve
#print axioms Thomson.PackedShell.Reserve.from_stencil
#print axioms Thomson.PackedShell.Reserve.all_signs
