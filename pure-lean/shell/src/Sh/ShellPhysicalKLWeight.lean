import ShellPhysicalKLReserve
import ShellPhysicalKLWeightInt

namespace Thomson.PackedShell.Weight
open Finset EarlyJet.Packed Convolution
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

theorem floor_diff {x y : Ends} {b p : Bank} (a : Certified x) (c : Certified y)
    (hb : FitsBank b) (hp : FitsBank p) (h : lo x y b p = true) (i : Fin dim) :
    upper x y (Fin.castAdd dim i) ≤ (grid:ℤ)*(coeff b i - coeff p i) := by
  let f : W := fun k => (grid:ℤ)*(pad (coeff b) k - pad (coeff p) k) - upper x y k
  have sz (k) : 2 * |f k| < Convolution.base := by
    have e := upper_size a c k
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
      coeff_code b hb,coeff_code p hp,upper_code a c]
    push_cast
    ring) (Fin.castAdd dim i)
  dsimp only [f] at e
  rw [pad_in,pad_in] at e
  exact sub_nonneg.mp e

theorem ceil_diff {x y : Ends} {d q : Bank} (a : Certified x) (c : Certified y)
    (hd : FitsBank d) (hq : FitsBank q) (h : hi x y d q = true) (i : Fin dim) :
    (grid:ℤ)*(coeff q i - coeff d i) ≤ lower x y (Fin.castAdd dim i) := by
  let f : W := fun k => lower x y k - (grid:ℤ)*(pad (coeff q) k - pad (coeff d) k)
  have sz (k) : 2 * |f k| < Convolution.base := by
    have e := lower_size a c k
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
      coeff_code q hq,coeff_code d hd,lower_code a c]
    push_cast
    ring) (Fin.castAdd dim i)
  dsimp only [f] at e
  rw [pad_in,pad_in] at e
  exact sub_nonneg.mp e

def Shift (b d p q : Bank) : Prop :=
  ∀ v, bounds b d v → ∃ w, bounds p q w ∧
    ∀ u : Fin 4 → ℝ, localNorm u ≤ 1 →
      poly w (u 0) (u 1) (u 2) (u 3) ≤ poly v (u 0) (u 1) (u 2) (u 3)

theorem unchanged (b d : Bank) : Shift b d b d :=
  fun v hv => ⟨v,hv,fun _ _ => le_rfl⟩

theorem thenShift {b d p q a c : Bank} (h : Shift b d p q) (k : Shift p q a c) :
    Shift b d a c := by
  intro v hv
  obtain ⟨w,hw,l⟩ := h v hv
  obtain ⟨u,hu,r⟩ := k w hw
  exact ⟨u,hu,fun y hy => (r y hy).trans (l y hy)⟩

theorem everywhere {b d p q : Bank} (h : Reserve.Shift b d p q) : Shift b d p q := by
  intro v hv
  obtain ⟨w,hw,le⟩ := h v hv
  exact ⟨w,hw,fun u _ => le _ _ _ _⟩

def adjust (a c : R) (i : Fin dim) : ℝ := cut a c i / grid

theorem adjust_eval {a c : R} (ha : fits 8 a) (hc : fits 2 c) (u : Fin 4 → ℝ) :
    atPt (adjust a c) u = atPt a u * atPt c u / grid := by
  simp only [atPt,adjust,div_mul_eq_mul_div]
  rw [←Finset.sum_div]
  change atPt (cut a c) u / _ = _
  rw [cut_eval ha hc (by decide)]
  rfl

theorem shift {x y : Ends} {b d p q : Bank} {a c : R} (ha : Certified x) (hY : Certified y)
    (hb : FitsBank b) (hd : FitsBank d) (hp : FitsBank p) (hq : FitsBank q)
    (hl : lo x y b p = true) (hu : hi x y d q = true)
    (hc : Inside x a) (hw : Inside y c) (hf : fits 8 a) (hf' : fits 2 c)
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

theorem positive_value {t : Stencil.Tree} (ht : positive t = true)
    (e : Entry) (y : Fin 4 → ℝ) : 0 ≤ Stencil.Q e t y := by
  have even {n : ℕ} (hn : 2 ∣ n) (x : ℝ) : 0 ≤ x ^ n := by
    obtain ⟨a,rfl⟩ := hn
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  unfold Stencil.Q
  induction t with
  | tip p =>
    have h : p.a = 0 ∧ p.b = 0 ∧ p.r = 0 ∧ 0 ≤ p.c ∧ 0 < p.d ∧
        2 ∣ p.i ∧ 2 ∣ p.j ∧ 2 ∣ p.k ∧ 2 ∣ p.l := of_decide_eq_true ht
    obtain ⟨ha,hb,hr,hc,hd,hi,hj,hk,hl⟩ := h
    rw [Stencil.treeValue,Stencil.value,ha,hb,hr]
    simp only [Int.cast_zero,zero_mul,zero_add,add_zero]
    exact mul_nonneg (div_nonneg (by exact_mod_cast hc) (by exact_mod_cast hd.le)) (mul_nonneg (mul_nonneg (mul_nonneg (even hi _) (even hj _))
        (even hk _)) (even hl _))
  | fork l r hl hr =>
    rw [positive, Bool.and_eq_true] at ht
    exact add_nonneg (hl ht.1) (hr ht.2)

theorem stencil_eval {e : Entry} {u : Stencil.Bin} {t : Stencil.Tree} {n : ℕ}
    (hn : n ≤ 8) (h : Stencil.good n u t = true) (z : Fin 4 → ℝ) :
    atPt (Stencil.vector e t) z = grid * Stencil.Q e t (fun i => z i * Stencil.radius) := by
  have h0 : Stencil.radius ≠ 0 := (div_pos Stencil.top_pos Stencil.bot_pos).ne'
  have a := Stencil.tree_eval hn h (cosine e) (sine e) (Real.sqrt 2)
    (fun i => z i * Stencil.radius)
  simp only [mul_div_cancel_right₀ _ h0] at a
  exact a

theorem disk_eval (e : Entry) (z : Fin 4 → ℝ) :
    Stencil.Q e disk (fun i => z i * Stencil.radius) = 1 - localNorm z := by
  norm_num [Stencil.Q,disk,Stencil.treeValue,Stencil.value,Stencil.top,Stencil.bot,
    Stencil.radius,localNorm,Fin.sum_univ_four] <;> ring

theorem from_stencil {x y : Ends} {b d p q : Bank} {t : Stencil.Tree}
    {e : Entry} {u : Stencil.Bin} (he : KL.valid e)
    (hu : Stencil.verified e u) (ha : Convolution.valid x = true)
    (hY : Convolution.valid y = true)
    (hb : FitsBank b) (hd : FitsBank d) (hp : FitsBank p) (hq : FitsBank q)
    (hl : lo x y b p = true) (hm : hi x y d q = true)
    (ht : Stencil.replay 8 u x t) (hs : positive t = true)
    (hy : Stencil.replay 2 u y disk) : Shift b d p q := by
  refine shift (certified ha) (certified hY) hb hd hp hq hl hm
    (Stencil.inside he hu (by decide : 8 ≤ 8) (certified ha) ht)
    (Stencil.inside he hu (by decide : 2 ≤ 8) (certified hY) hy)
    (Stencil.tree_fits (by decide : 8 ≤ 8) ht.2.1 _)
    (Stencil.tree_fits (by decide : 2 ≤ 8) hy.2.1 _) ?_ ?_
  · intro z
    change 0 ≤ atPt (Stencil.vector e t) z
    rw [stencil_eval (by decide : 8 ≤ 8) ht.2.1]
    exact mul_nonneg g_pos.le (positive_value hs e _)
  · intro z hz
    change 0 ≤ atPt (Stencil.vector e disk) z
    rw [stencil_eval (by decide : 2 ≤ 8) hy.2.1,disk_eval]
    exact mul_nonneg g_pos.le (sub_nonneg.mpr hz)

def Sign (b d : Bank) (f : ℕ) (g : ℝ) :=
  ∃p q, Shift b d p q ∧ ∀x y z t : ℝ,
    x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
    g ≤ price (signed p q f) x y z t

theorem on_ball {b d : Bank} {g H : ℝ} (hH : 0 < H) {y : Fin 4 → ℝ}
    (hy : localNorm y ≤ H^2) (h : ∀ f < 16, Sign b d f g)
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
    ((signed_lower hw (u 0) (u 1) (u 2) (u 3)).trans (hwv u hσ))

theorem price_at {b d : Bank} {n : Fin 55} {g : ℕ} {H : ℝ} {q : Stencil.Tree}
    (hg : g ≤ 2^40) (hH : 0 < H)
    (hs : sourceInside (pick n) H b d (Stencil.Q (pick n) q))
    (ht : ∀ f < 16, Sign b d f g)
    {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000))
    (hy : (1 + 2/10^12) * r^2 ≤ H^2) :
    Stencil.Q (pick n) q (project (pick n) (fun j => r*v j)) + (g:ℝ)/2^42 ≤
      Native.cost (dot (Archive.chart r v (pick n).i) (Archive.chart r v (pick n).j)) := by
  have hy' := projection_op (valid_pick n) (fun j => r*v j)
  rw [radial_sq hv] at hy'
  exact Sparse.priced hg hH hs hv hr hu hc (hy'.trans hy) (on_ball hH (hy'.trans hy) ht)

end
end Thomson.PackedShell.Weight
#print axioms Thomson.PackedShell.Weight.from_stencil
#print axioms Thomson.PackedShell.Weight.price_at
