import FuseAverage
import FuseCarry
import JointSound

namespace Thomson.GridPoly.Fuse
open PairModel PairEdge Combined Finset
noncomputable section
set_option maxHeartbeats 1600000

theorem ordinary_free {x : ℝ} (l : -1 ≤ x) (u : x ≤ 29/50) : 0 ≤ ordinaryPrice x := by
  let d := Real.sqrt (2-2*x)
  have h : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have h2 : d^2 = 2-2*x := Real.sq_sqrt (by linarith)
  have hl : ((916500:Int):ℝ) < 1000000*d := by norm_num;nlinarith only [h2,u,h]
  by_cases hh : 1000000*d ≤ ((927360:Int):ℝ)
  · have q := sign _ ordinaryD (by decide) ordinaryExtK (x:=x) h (y:=1000000*d) rfl
      (scaled_sound _ _ _ ordinaryExtId _ (chain_closed _ _ _ _ ordinaryExtOK _ hl hh))
    rw [ordinaryExtK,ev_c _ _ (by decide)] at q
    norm_num only [Int.cast_zero,zero_div] at q
    exact q
  · have hb : 1000000*d ≤ ((2000000:Int):ℝ) := by norm_num;nlinarith only [h2,l,h]
    have q := sign _ ordinaryD (by decide) baseK (x:=x) h (y:=1000000*d) rfl
      (scaled_sound _ _ _ baseId _ (chain_closed _ _ _ _ baseOK _ (not_le.mp hh) hb))
    rw [baseK,ev_c _ _ (by decide)] at q
    exact le_trans (by norm_num) q

theorem marked_free {x : ℝ} (l : 57/100 ≤ x) (u : x ≤ 29/50) : 0 ≤ markedPrice x := by
  let d := Real.sqrt (2-2*x)
  have h : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have h2 : d^2 = 2-2*x := Real.sq_sqrt (by linarith)
  have hl : ((916500:Int):ℝ) < 1000000*d := by norm_num;nlinarith only [h2,u,h]
  have hh : 1000000*d ≤ ((930886:Int):ℝ) := by norm_num;nlinarith only [h2,l,h]
  have q := sign _ selectedD (by decide) markedExtK (x:=x) h (y:=1000000*d) rfl
    (scaled_sound _ _ _ markedExtId _ (chain_closed _ _ _ _ markedExtOK _ hl hh))
  rw [markedExtK,ev_c _ _ (by decide)] at q
  norm_num only [Int.cast_zero,zero_div] at q
  exact q

theorem free {p : Config} (s : OnUnitSphere p) (st : Stationary p)
    {m : ℝ} (hm : CapChain.IsMaxDot p m) (hl : 57/100 ≤ m) (hu : m ≤ 29/50)
    {e : Edge} (he : e ∈ edges) (heq : dt p e = m) :
    0 ≤ chordAmount p e + combinedRows p := by
  have hd (a : Edge) : Real.sqrt (2-2*dt p a) = d p a := by
    rw [← d_sq s a];exact Real.sqrt_sq (Real.sqrt_nonneg _)
  have ho (a : Edge) (ha : a ∈ edges.erase e) :
      0 ≤ amount ordinaryA ordinaryD (d p a) +
        forceFn (dt p a) - floorFn (dt p a) := by
    have h0 : -1 ≤ dt p a := (dot_bounds (s _) (s _)).1
    have h1 : dt p a ≤ m := hm.2 _ _ (edge_mem.mp (mem_erase.mp ha).2)
    have h2 := ordinary_free h0 (h1.trans hu)
    rw [ordinaryPrice,prize,hd] at h2
    exact h2
  have h := marked_free hl hu
  rw [← heq,markedPrice,prize,hd] at h
  have re := add_nonneg h (sum_nonneg ho)
  rw [sum_sub_distrib, sum_add_distrib] at re
  have hsum : 0 ≤ chordAmount p e + mean p forceFn - mean p floorFn := by
    rw [chordAmount,mean_unordered,mean_unordered,← add_sum_erase _ _ he,
      ← add_sum_erase _ (fun a => floorFn (dt p a)) he]
    linarith only [re]
  linarith only [hsum,bonus s,power s st]

def triplet (p : Config) (e : Edge) :=
  (∑ k ∈ sites e.1 e.2, Joint.realPrice (dt p e) (dot (p e.1) (p k)) (dot (p e.2) (p k))) / 9

theorem triplet_min {p : Config} (s : OnUnitSphere p)
    {m : ℝ} (hl : 5667263/10000000 ≤ m) (hu : m ≤ 29/50)
    {e : Edge} (he : e ∈ edges) (heq : dt p e = m) :
    (if 57/100 ≤ m then (0:ℝ) else -17515/1000000000) ≤ triplet p e := by
  have h0 := ne_of_lt (edge_mem.mp he)
  have hh : (sites e.1 e.2).card = 9 := by
    have hf : sites e.1 e.2 = univ.filter fun k => e.1 ≠ e.2 ∧ e.1 ≠ k ∧ e.2 ≠ k := by
      ext k; simp [sites,h0]
    rw [hf, CapHigh.card_dst,if_pos h0]
  have h := sum_le_sum (s:=sites e.1 e.2) fun k _ => Joint.price hl hu
    (abs_le.mpr (dot_bounds (s e.1) (s k))) (abs_le.mpr (dot_bounds (s e.2) (s k)))
  rw [sum_const,hh,nsmul_eq_mul] at h
  push_cast at h
  rw [triplet,heq,le_div_iff₀ (by norm_num),mul_comm]
  exact h

end
end Thomson.GridPoly.Fuse
#print axioms Thomson.GridPoly.Fuse.free
#print axioms Thomson.GridPoly.Fuse.triplet_min
