import SideSupport6
import SideLateDisk

namespace Thomson.PackedShell.SideMask6
open EarlyJet.Packed Convolution Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

/-- The *one* registered mask contains every exponent used by any permitted square. -/
theorem support (i : Fin dim) (hi : 0 < lp packet6 i) : digit i.val 6 := by
  have ht := Stencil.inside (valid_pick 4) L04.exact_angles (by decide : 6 ≤ 8) (certified cert) basis
  have hx := (ht i).1
  have hz : hn packet6 i = 0 := by
    unfold hn vec raw
    rw [excludes]
    simp [slot]
  rw [intervalLo,hz,sub_zero] at hx
  have hpos := lt_of_lt_of_le (show (0:ℝ) < (lp packet6 i : ℝ) by exact_mod_cast hi) hx
  exact Stencil.tree_fits (by decide : 6 ≤ 8) basis.2.1 _ i hpos.ne'

theorem domination {x : Ends} (c : Certified x) (h : compareRaw packet6.lp (x.lp+x.ln) = true)
    (i : Fin dim) : lp x i + ln x i ≤ lp packet6 i := by
  let f : W := fun k => pad (lp packet6) k - (pad (lp x) k + pad (ln x) k)
  have z := certified cert
  have sz (k) : 2 * |f k| < Convolution.base := by
    have a := pad_le z.lp_size k
    have b := pad_le c.lp_size k
    have d := pad_le c.ln_size k
    unfold f Convolution.base Convolution.width
    unfold Convolution.small at a b d
    rw [abs_eq_max_neg]
    omega
  have e := comparison h f sz (by
    dsimp only [f]
    rw [code_minus,code_plus,code_pad,code_pad,code_pad,z.lp_code,c.lp_code,c.ln_code]
    push_cast
    rfl) (Fin.castAdd dim i)
  dsimp only [f] at e
  rw [pad_in,pad_in,pad_in] at e
  exact sub_nonneg.mp e

theorem packedShift {x : Ends} {b d p q : Bank} (hc : valid x = true)
    (hb : FitsBank b) (hd : FitsBank d) (hp : FitsBank p) (hq : FitsBank q)
    (hl : Reserve.lo x b p = true) (hu : Reserve.hi x d q = true)
    (ht : accepts x = true) : Reserve.Shift b d p q := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ht
  obtain ⟨⟨ep,en⟩,h⟩ := ht
  have c := certified hc
  have hn (i : Fin dim) : hn x i = ln x i := by unfold hn ln; rw [en]
  let a : R := fun i => (intervalLo x i : ℝ)
  have tight : Inside x a := by
    intro i
    have e : intervalLo x i = intervalHi x i := by
      rw [intervalLo,intervalHi,hn]
      unfold Convolution.lp Convolution.hp
      rw [ep]
    exact ⟨le_rfl,le_of_eq (congrArg (fun t : ℤ => (t:ℝ)) e)⟩
  apply Reserve.shift c hb hd hp hq hl hu tight
  intro i hi
  apply support
  have pos := domination c h i
  have nn := c.lp_size i
  have np := c.ln_size i
  by_contra hx
  apply hi
  dsimp only [a,intervalLo]
  rw [hn,show lp x i - ln x i = 0 by omega]
  simp
end
end Thomson.PackedShell.SideMask6
#print axioms Thomson.PackedShell.SideMask6.packedShift
