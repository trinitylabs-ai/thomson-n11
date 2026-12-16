import ThirdFormula
namespace Thomson.FixedRows.B6.Bank.Third
open Thomson.GridPoly PairModel PairEdge Finset MarkedChord Sem
open Radix (value value_append)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
theorem offset_eval (p : Config) {e : Edge} (he : e ∈ edges) (s : OnUnitSphere p) (hc : NoCollisions p) :
    ((base:ℝ) + (L:ℝ)/Q / d p e * evalChunk (Cseq (d p e)) 1 mark)/jd =
    offset (dt p e) := by
  have h := zeros _ _ same (d p e - 1)
  rw [mt,ev_plus,ev_prod,ev_c _ _ shapeJ.1,one_d,ev_prod,
    ev_c _ _ (by decide +kernel),ev_frac _ _ shapeJ.1,z_d,power_eval (CseqOK (d p e)),
    ev_prod,one_d,ev_frac _ _ shapeJ.2.1,coord,ev_minus,ev_c _ _ (by decide),
    ev_prod,ev_c _ _ (by decide),ev_prod,one_d] at h
  have h0 : (1:ℝ) - 1/2*(d p e * d p e) = dt p e := by linarith [d_sq s e]
  rw [evalChunk] at h
  norm_num only [Int.cast_one,Int.cast_zero,Nat.cast_one,Nat.cast_ofNat,Nat.reduceAdd,
    zero_mul,zero_add] at h
  push_cast at h
  rw [h0] at h
  have hh := congrArg (fun x : ℝ => x / d p e) h
  dsimp only at hh
  rw [add_div,mul_div_cancel_right₀ _ (d_pos hc he).ne',mul_div_cancel_left₀ _ (d_pos hc he).ne'] at hh
  unfold offset
  linear_combination hh

theorem at_site (p : Config) {e : Edge} (he : e ∈ edges) (k : ℕ) (hk : k < 17) :
    withOne (Tval p e) (649+k) =
    (∑ i ∈ sites e.1 e.2, fn (dt p e) (dt p (e.1,i)) (dt p (e.2,i)) k) / 9 := by
  rw [withOne,if_neg (by omega),Tval,t24Mode,if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show 649+k-649=k by omega,avgMode_eval,Fintype.sum_prod_type]
  simp only [evalMon,Fintype.sum_bool,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,
    site_count he,Bool.false_eq_true,if_false,if_true,mul_one,dt,dot_comm (p e.2) (p e.1)]
  rw [← sum_attach (sites e.1 e.2) (fun i => fn (dot (p e.1) (p e.2)) (dot (p e.1) (p i)) (dot (p e.2) (p i)) k)]
  simp only [fn,modal,indices,mul_add,← sum_div,sum_add_distrib]
  norm_num
  <;> ring

theorem avg (p : Config) {e : Edge} (he : e ∈ edges) (j : ℕ) (cs : Poly)
    (hj : j + cs.length ≤ 17) :
    evalChunk (withOne (Tval p e)) (649+j) cs =
    (∑ i ∈ sites e.1 e.2, evalChunk (fn (dt p e) (dt p (e.1,i)) (dt p (e.2,i))) j cs) / 9 := by
  induction cs generalizing j with
  | nil => simp [evalChunk]
  | cons v vs ih =>
    rw [List.length_cons] at hj
    simp only [evalChunk,sum_add_distrib,←mul_sum,add_div,at_site p he j (by omega),
      show 649+j+1=649+(j+1) by omega,ih (j+1) (by omega),mul_div_assoc]

theorem main (p : Config) {e : Edge} (he : e ∈ edges) (s : OnUnitSphere p) (hc : NoCollisions p) :
    value (withOne (Tval p e)) rowJ / jd = Fuse.triplet p e := by
  let x := withOne (Tval p e)
  have hg := chunkEquiv (fun i => x (mapM i)) (Cseq (d p e)) 1 1 ((L:ℝ)/Q/d p e) mark (by
    intro j hj
    rw [shapeJ.2.2.1] at hj
    dsimp only [x,mapM,withOne]
    rw [if_neg (by omega)]
    exact T_marked _ _ _ (by omega) (by omega))
  have h := sum_congr (show sites e.1 e.2 = _ from rfl) fun i _ =>
    polynomial (dt p e) (dt p (e.1,i)) (dt p (e.2,i))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,site_count he,← sum_div,
    ← offset_eval p he s hc] at h
  have ha := avg p he 0 coeff (by rw [shapeJ.2.2.2])
  change value x rowJ / jd = _
  rw [rowJ,value,value_append,seq_eval,seq_eval,hg,show x 0 = 1 from rfl,mul_one]
  change ((base:ℝ) + (_ + evalChunk (withOne (Tval p e)) (649+0) coeff))/jd = _
  rw [ha,Fuse.triplet]
  push_cast at h
  unfold dt at h ⊢
  linear_combination h/9
end
end Thomson.FixedRows.B6.Bank.Third
#print axioms Thomson.FixedRows.B6.Bank.Third.main
