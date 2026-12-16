import BankPolynomial
namespace Thomson.FixedRows.B6.Bank
open GridPoly PairModel MarkedChord Finset
open Radix (value value_append value_scale)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1300000

theorem seq_eval (f : ℕ → ℕ) (x : ℕ → ℝ) (k : ℕ) (cs : Poly) :
    value x (seq f k cs) = evalChunk (fun n => x (f n)) k cs := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => rw [seq,value,evalChunk,ih]

theorem rev (x : ℕ → ℝ) (v : Radix.Vec) : value x v.reverse = value x v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨i,c⟩ := a
    rw [List.reverse_cons,value_append,ih]
    simp only [value];ring

theorem direct_D (p : PairEdge.Config) (e : Edge) :
    value (withOne (Dval p e)) directD / denomD =
      evalChunk (nu p) 0 da / db := by
  let x := withOne (Dval p e)
  have hv := congrArg (value x) sameD
  rw [value_scale,value_scale,rev,rowD,seq_eval] at hv
  have hr : evalChunk (fun i => x (mapD i)) 0 da = evalChunk (nu p) 0 da := by
    simpa only [one_mul] using chunkEquiv (fun i => x (mapD i)) (nu p) 0 0 1 da (by
      intro j hj; rw [shape.1] at hj
      dsimp only [x,withOne,Dval,mapD]
      rw [Nat.zero_add, if_neg (by omega),d16Mode,if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega),if_pos (by omega),
        Nat.sub_sub_self (by omega : j ≤ 3934),Mode.eval,one_mul])
  rw [hr] at hv
  have ht : 0 < denomD := by decide +kernel
  rw [div_eq_div_iff (Nat.cast_pos.mpr ht).ne' (Nat.cast_pos.mpr shape.2.2.2.1).ne']
  push_cast at hv
  rw [mul_comm, mul_comm _ (denomD:ℝ)]
  exact hv.symm

theorem direct_T (p : PairEdge.Config) (e : Edge) :
    value (withOne (Tval p e)) rowT =
      (k0:ℝ) + (evalChunk (nu p) 0 ta +
        (L:ℝ)/Q / d p e * evalChunk (Cseq (d p e)) 0 ma) := by
  let x := withOne (Tval p e)
  have a : ∃ cs, ta = ta.headD 0 :: 0 :: cs ∧ cs.length = 48 := by
    refine ⟨ta.drop 2,?_⟩;decide +kernel
  have b : ∃ cs, ma = 0 :: cs ∧ cs.length = 49 := by
    refine ⟨ma.drop 1,?_⟩;decide +kernel
  have tg : value x (seq mapT 0 ta) = evalChunk (nu p) 0 ta := by
    obtain ⟨cs,h0,h1⟩ := a
    rw [seq_eval,h0,evalChunk,evalChunk,evalChunk,evalChunk]
    have h2 := chunkEquiv (fun i => x (mapT i)) (nu p) 2 2 1 cs (by
      intro j hj;rw [h1] at hj
      dsimp only [x,withOne,Tval,mapT]
      rw [if_neg (by omega : 2+j ≠ 0), if_neg (by omega : 550+(2+j) ≠ 0),t24Mode,if_pos (by omega),t24Global,
        if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
        show 550+(2+j)-550=2+j by omega,Mode.eval,one_mul])
    change (_:ℝ) * x (mapT 0) + ((0:Int)*x (mapT 1) +
      evalChunk (fun i => x (mapT i)) 2 cs) = _
    rw [h2, show x (mapT 0) = nu p 0 from rfl];simp
  have tm : value x (seq mapM 0 ma) = (L:ℝ)/Q / d p e * evalChunk (Cseq (d p e)) 0 ma := by
    obtain ⟨cs,h0,h1⟩ := b
    rw [seq_eval,h0,evalChunk,evalChunk]
    have h2 := chunkEquiv (fun i => x (mapM i)) (Cseq (d p e)) 1 1 ((L:ℝ)/Q/d p e) cs (by
      intro j hj;rw [h1] at hj
      dsimp only [x,withOne,mapM]
      rw [if_neg (by omega)]
      exact T_marked p e _ (by omega) (by omega))
    rw [h2];simp
  change value x rowT = _
  rw [rowT,value,value_append,tg,tm,show x 0 = 1 from rfl,mul_one]

theorem nu_avg (p : PairEdge.Config) (cs : Poly) (i : ℕ) :
    evalChunk (nu p) i cs =
    (∑ e ∈ edges, evalChunk (trig0 (d p e - 1)) i cs / d p e) / 55 := by
  induction cs generalizing i with
  | nil => simp [evalChunk]
  | cons c cs ih =>
    simp only [evalChunk,ih,nu,trig0,add_div,sum_add_distrib,mul_div_assoc,←mul_sum]

theorem main {p : PairEdge.Config} (hc : NoCollisions p) {e : Edge} (he : e ∈ edges) :
    value (withOne (Dval p e)) directD / denomD +
    value (withOne (Tval p e)) rowT / tb =
    Fuse.chordAmount p e + grams (d p e) := by
  have h := sum_congr (show edges = edges from rfl)
    (fun a ha => all_at (d p a) (d_pos hc ha))
  rw [sum_add_distrib,sum_add_distrib,← sum_div,← sum_div,sum_const,edge_count,nsmul_eq_mul,
    ← add_sum_erase _ (fun a => total (d p a)) he] at h
  push_cast at h
  have g := congrArg (fun x : ℝ => x / 55) h
  dsimp only at g
  rw [add_div,add_div,div_right_comm _ (db:ℝ), div_right_comm _ (tb:ℝ),
    ← nu_avg,← nu_avg] at g
  rw [direct_D,direct_T,Fuse.chordAmount]
  have hs := selection (d p e) (d_pos hc he)
  unfold chosen total at hs
  unfold total at g
  linear_combination g + hs
end
end Thomson.FixedRows.B6.Bank
#print axioms Thomson.FixedRows.B6.Bank.main
