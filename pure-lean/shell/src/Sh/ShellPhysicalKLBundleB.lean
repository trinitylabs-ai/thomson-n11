import ShellPhysicalKLBundleInitial
import ShellPhysicalKLGlassInt
import ShellPhysicalKLPlane
import ShellPhysicalKLReserve
import ShellPhysicalKLMenuInterval
import ShellPhysicalKLI37Rows
import ShellPhysicalKLI37Checks

-- Begin ShellPhysicalKLGlass
namespace Thomson.PackedShell.Plane.Glass
open Finset Profile
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

abbrev Sound (a : Bank) := Fits 190 21 (2^162) a

theorem reverse_good {a : Bank} (h : Sound a) : Sound (rev 20 a) :=
  fun i _ l hl => h (20-i) (by omega) l hl

theorem shrink_slot {a : Bank} (ha : Sound a) {i j : ℕ} (hi : i < 21) (hj : j < 21) :
    unpackNet (shrink a) i j =
      (∑ k ∈ range (i+1), i.choose k * unpackNet a k j) / 2^i :=
  midpoint_slot (bits:=163) a (fun k hk l hl => ha k (hk.trans_lt hi) l hl)
    (fun k hk => bin_eq hi (hk.trans_lt hi)) (by omega) hj

theorem shrink_good {a : Bank} (h : Sound a) : Sound (shrink a) := by
  intro i hi j hj
  change unpackNet (shrink a) i j < 2^163
  rw [shrink_slot h hi hj,Nat.div_lt_iff_lt_mul (by positivity),mul_comm,←pow_add]
  exact avg_bound (bits:=163) a (fun k hk l hl => h k (hk.trans_lt hi) l hl) hj

theorem column_good {a : Bank} (h : Sound a) : Sound (column a) :=
  fits_transpose (s:=1) (t:=1) (shrink_good h)

theorem loc {a : Bank} {i j : ℕ} (hi : i < 21) (hj : j < 21) :
    unpackNet (rotate a) i j = unpackNet a j i := by
  have eq := transpose_slot (m:=190) (n:=21) (s:=1) (t:=1) (a:=a) (i:=i)
    hj (show 0 < 1 by decide) (show 0 < 1 by decide)
  simpa [unpackNet,rotate] using eq

theorem average {a : Bank} (h : Sound a) {i j : ℕ} (hi : i < 21) (hj : j < 21) :
    (unpackNet (column a) i j:ℝ) ≤
      ∑ k ∈ range 21, ((j.choose k:ℝ)/2^j)*(unpackNet a k i:ℝ) := by
  have hn : 2^j * unpackNet (column a) i j ≤
      ∑ k ∈ range 21, j.choose k * unpackNet a k i := by
    rw [column,loc hi hj,shrink_slot h hj hi]
    exact (Nat.mul_div_le _ _).trans (sum_le_sum_of_subset (range_mono (by omega : j+1 ≤ 21)))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^j by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ range 21, (j.choose k:ℝ)*(unpackNet a k i:ℝ) := by exact_mod_cast hn
    _ = _ := sum_congr rfl (fun _ _ => by field_simp)

theorem monotone {f g : weights} {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i < 21, f i ≤ g i) : line (B x) f ≤ line (B x) g :=
  sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (basis_nn hx 20 i))

theorem drop {a : Bank} (h : Sound a) {x z : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    value (unpackNet (column a)) z x ≤ value (unpackNet a) (x/2) z := by
  rw [value,value,line_flip (B (x/2))]
  apply monotone hz
  intro i hi
  refine (monotone (f:=fun j => (unpackNet (column a) i j:ℝ)) hx
    (fun j hj => average h hi hj)).trans_eq ?_
  simp only [line,B,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← half_moment x (mem_range.mp hj),sum_mul]
  simp only [mul_assoc]

theorem lower {a : Bank} {t : Tree} {g : ℕ} (ha : Sound a) (hg : g ≤ 2^165)
    (hp : checks a g t = true) {x z : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hz : z ∈ Set.Icc 0 1) : (g:ℝ) ≤ value (unpackNet a) x z := by
  induction t generalizing a x z with
  | accept =>
    rw [checks] at hp
    apply line_cost _ hx; intro i hi
    apply line_cost _ hz; intro j hj
    exact_mod_cast (show g ≤ unpackNet a i j from
      under_le (by decide) hg (by decide) ha hp hi hj)
  | fork l r hl hr =>
    rw [checks,Bool.and_eq_true] at hp
    rcases le_total x (1/2) with hle | hge
    · have hx2 : 2*x ∈ Set.Icc (0:ℝ) 1 :=
        ⟨by linarith only [hx.1],by linarith only [hle]⟩
      have z0 := (hl (column_good ha) hp.1 hz hx2).trans (drop ha hx2 hz)
      rwa [show 2*x/2=x by ring] at z0
    · have hx2 : 2*(1-x) ∈ Set.Icc (0:ℝ) 1 :=
        ⟨by linarith only [hx.2],by linarith only [hge]⟩
      have z0 := (hr (column_good (reverse_good ha)) hp.2 hz hx2).trans
        (drop (reverse_good ha) hx2 hz)
      rw [show 2*(1-x)/2=1-x by ring] at z0
      exact z0.trans_eq (mirror_id (unpackNet a) x z)

theorem verify {a : Bank} {t : Tree} {g : ℕ} (h : ticket a g t = true)
    {x z : ℝ} (hx : x ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    (g:ℝ) ≤ value (unpackNet a) x z := by
  simp only [ticket,Bool.and_eq_true] at h
  exact lower (fun i hi j hj =>
    of_decide_eq_true (foldAnd_ok (foldAnd_ok h.1.1 i hi) j hj))
    (of_decide_eq_true h.1.2) h.2 hx hz

theorem on_orthant {a p : Bank} {g : ℕ} {t : Tree}
    (h : Fits 166 9261 (2^50) a) (hp : enclosed a (unpackNet p) = true)
    (hg : ticket p (target g) t = true)
    {x y z w : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) (ht : w ∈ Set.Icc 0 1) :
    (g:ℝ) ≤ price a x y z w := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < scale^4 by unfold scale;norm_num)
  rw [price,← eval4_id h]
  have he : (target g:ℝ) = (scale:ℝ)^4*g + (2:ℝ)^162 := by unfold target;norm_num; ring
  apply le_of_add_le_add_right (a:=(2:ℝ)^162)
  rw [← he]
  refine (verify hg hx hz).trans ?_
  unfold value eval4
  apply inside_sum hx
  intro i hi
  rw [line_flip (B y)]
  apply inside_sum hz
  intro k hk
  rw [← sub_le_iff_le_add]
  apply line_cost _ hy;intro j hj
  apply line_cost _ ht;intro l hl
  exact sub_le_iff_le_add.mpr (enclosure h hp hi hj hk hl)
end
end Thomson.PackedShell.Plane.Glass
#print axioms Thomson.PackedShell.Plane.Glass.on_orthant

-- Begin ShellPhysicalKLI37Seal
namespace Thomson.PackedShell.I37
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Sparse Convolution
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
theorem fitP : FitsBank P := foldAnd_ok boundedP
theorem fitM : FitsBank M := foldAnd_ok boundedM
theorem fitP0 : FitsBank R0.P := foldAnd_ok boundedP0
theorem fitM0 : FitsBank R0.M := foldAnd_ok boundedM0
theorem step0 : Reserve.Shift P M R0.P R0.M :=
  Reserve.from_stencil (valid_pick 37) exact_angles reg0 fitP fitM fitP0 fitM0 lo0 hi0 rows0
theorem fitP1 : FitsBank R1.P := foldAnd_ok boundedP1
theorem fitM1 : FitsBank R1.M := foldAnd_ok boundedM1
theorem step1 : Reserve.Shift P M R1.P R1.M :=
  Reserve.from_stencil (valid_pick 37) exact_angles reg1 fitP fitM fitP1 fitM1 lo1 hi1 rows1
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Reserve.Shift P M R2.P R2.M :=
  Reserve.from_stencil (valid_pick 37) exact_angles reg2 fitP fitM fitP2 fitM2 lo2 hi2 rows2
theorem dir0 : Reserve.Sign P M 0 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Reserve.Sign P M 1 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 1) (by decide +kernel) (foldAnd_ok row1) hx hy hz ht⟩
theorem dir2 : Reserve.Sign P M 2 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht⟩
theorem dir3 : Reserve.Sign P M 3 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 3) (by decide +kernel) (foldAnd_ok row3) hx hy hz ht⟩
theorem dir4 : Reserve.Sign P M 4 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 4) (by decide +kernel) (foldAnd_ok row4) hx hy hz ht⟩
theorem dir5 : Reserve.Sign P M 5 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 5) (by decide +kernel) (foldAnd_ok row5) hx hy hz ht⟩
theorem dir6 : Reserve.Sign P M 6 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 6) (by decide +kernel) (foldAnd_ok row6) hx hy hz ht⟩
theorem dir7 : Reserve.Sign P M 7 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 7) (by decide +kernel) (foldAnd_ok row7) hx hy hz ht⟩
theorem dir8 : Reserve.Sign P M 8 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP2 fitM2 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht⟩
theorem dir9 : Reserve.Sign P M 9 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 9) (by decide +kernel) (foldAnd_ok row9) hx hy hz ht⟩
theorem dir10 : Reserve.Sign P M 10 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht⟩
theorem dir11 : Reserve.Sign P M 11 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 11) (by decide +kernel) (foldAnd_ok row11) hx hy hz ht⟩
theorem dir12 : Reserve.Sign P M 12 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 12) (by decide +kernel) (foldAnd_ok row12) hx hy hz ht⟩
theorem dir13 : Reserve.Sign P M 13 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 13) (by decide +kernel) (foldAnd_ok row13) hx hy hz ht⟩
theorem dir14 : Reserve.Sign P M 14 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 14) (by decide +kernel) (foldAnd_ok row14) hx hy hz ht⟩
theorem dir15 : Reserve.Sign P M 15 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 15) (by decide +kernel) (foldAnd_ok row15) hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Reserve.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)
theorem exact_guard : boundedAt P M guard := Reserve.all_signs all_signs
open Stencil
theorem exact_price : sourceInside (pick 37) (Horizon.H 10737420) P M (Q (pick 37) Broad37.source) :=
  Horizon.check_price (by decide : 0 < 10737420) (valid_pick 37) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : IntervalOne 37 :=
  at_32 (n:=37) (by decide +kernel) exact_price exact_guard
end
end Thomson.PackedShell.I37
#print axioms Thomson.PackedShell.I37.pair_bound

namespace Thomson.PackedShell.Stencil.IntervalPool
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000

def sB : Finset (Fin 55) := (insert 37 sInitial)
theorem hB : Covers sB := (extend (i:=37) I37.pair_bound
    hInitial)
#print axioms hB
end
end Thomson.PackedShell.Stencil.IntervalPool
