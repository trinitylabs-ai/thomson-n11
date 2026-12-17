import EarlyJetBounds
import EarlyJetCollect
namespace Thomson.EarlyJet.Packed
open Finset Packet Four
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

theorem t_abs {u : Dir} (hu : (∑ i, u i ^ 2) = 1) (i : S) (k : V) :
    |N11Shell.tang u i k| ≤ 2 := by
  have h₁ := single_le_sum (f:=hess u) (fun i _ => hess_nonneg u i) (mem_univ i)
  have h₂ := single_le_sum (f:=fun k => N11Shell.tang u i k^2)
    (fun k _ => sq_nonneg _) (mem_univ k)
  have h := h₂.trans (h₁.trans (hess_sum hu))
  rw [abs_le]
  constructor <;> nlinarith

theorem p_abs (i : S) (k : V) : |N11Shell.P i k| ≤ 1 := by
  have h := single_le_sum (f:=fun k => N11Shell.P i k ^ 2)
    (fun k _ => sq_nonneg _) (mem_univ k)
  have hp := N11Shell.P_unit i
  change ∑ k, N11Shell.P i k ^ 2 = 1 at hp
  rw [hp] at h
  rw [abs_le]
  constructor <;> nlinarith

theorem mixed {u : Dir} (hu : (∑ i, u i ^ 2) = 1) (i j : S) :
    |Thomson.dot (N11Shell.tang u i) (N11Shell.P j)| ≤ 6 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have step (k : V) : |N11Shell.tang u i k * N11Shell.P j k| ≤ 2*1 := by
    rw [abs_mul]
    exact mul_le_mul (t_abs hu i k) (p_abs j k) (abs_nonneg _) (by norm_num)
  refine (sum_le_sum (s:=univ) (fun k _ => step k)).trans ?_
  norm_num [V]

theorem rounded_site {u : Dir} (hu : (∑ i, u i ^ 2) = 1) (i : S) (k : V) :
    Gap (N11Shell.tang u i k) (channel u (sites i) k) 3 19 := by
  have h := reg.site i k
  have hh (p : C) : |item ((sites i).channel k) p| ≤ 3 * scale := by
    exact (small_entry h.1 p).trans (by decide +kernel)
  have b := t_abs hu i k
  have t := linear_gap (A:=item ((sites i).channel k)) (H:=fun p => vel i p k)
    hu (den_pos i) hh h.2 (tangent u i k).symm (b.trans (by norm_num))
  exact (t.shrink b (by norm_num [scale])).keep (by norm_num) le_rfl

theorem rounded_product {u : Dir} (hu : (∑ i, u i ^ 2) = 1) (i j : S) :
    Gap (Thomson.dot (N11Shell.tang u i) (N11Shell.tang u j))
      (packedGram u (sites i) (sites j)) 27 342 := by
  have h := Gap.sum _ _ (fun k : V => (rounded_site hu i k).mul (rounded_site hu j k))
  exact h.keep (by norm_num) (by norm_num)

theorem rounded_sq {u : Dir} (hu : (∑ i, u i ^ 2) = 1) (i : S) :
    Gap (hess u i) (packedGram u (sites i) (sites i)) 27 342 := by
  unfold hess
  simp only [sq]
  exact rounded_product hu _ _

theorem physical_gap {u : Dir} (hu : (∑ i, u i ^ 2) = 1) (e : PairRow) (he : e ∈ data) :
    let b := Packet.deriv u e.i e.j
    let p := actual u e.i e.j
    let s := short e
    let q := rounded u e
    eq01 s q - 1/10^14 ≤ eq01 b p ∧
    eq02 s q - 1/10^14 ≤ eq02 b p ∧
    eq03 s q - 1/10^14 ≤ eq03 b p := by
  dsimp only
  obtain ⟨hij,_,_,hc,h1,h2,h3,_,_,_,_,_,_,ht⟩ := (reg.pair e he).1
  obtain ⟨hl,hr,hc',h1',h2',h3'⟩ := reg.pairOK e he
  obtain ⟨_,k₁,k₂,k₃⟩ := physical u hij
  refine round_error ?_ ?_ ?_ ?_ ?_ ?_ (rounded_product hu e.i e.j)
    (rounded_sq hu e.i) (rounded_sq hu e.j)
  · rw [k₁]; exact Gap.near1 (zz_pos hij) (h1'.trans (by decide +kernel)) h1
  · rw [k₂]; exact Gap.near1 (zz_pos hij) (h2'.trans (by decide +kernel)) h2
  · rw [k₃]; exact Gap.near1 (zz_pos hij) h3' h3
  · rw [dot0]; exact Gap.near1 (dd_pos _ _) (hc'.trans (by decide +kernel)) hc
  · exact linear_gap (A:=e.L) (H:=ll e.i e.j) hu (dd_pos _ _)
      (fun p => (small_entry hl p).trans (by decide +kernel))
      (fun p => (ht p).1) (dotL _ _ _).symm (mixed hu _ _)
  · have b : |(actual u e.i e.j).w| ≤ 6 := by
      dsimp only [actual,Thomson.dot]
      simp_rw [mul_comm (N11Shell.P e.i _)]
      exact mixed hu _ _
    exact linear_gap (A:=e.R) (H:=ww e.i e.j) hu (dd_pos _ _)
      (fun p => (small_entry hr p).trans (by decide +kernel))
      (fun p => (ht p).2) (dotR _ _ _).symm b

end
end Thomson.EarlyJet.Packed
