import TokenSound
namespace Thomson.Price13.Block
open Thomson.DelaunayHandoff ThreePhysicalGraphs
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
noncomputable section
variable {s : Bool} {x : Configuration 11} {m : Chart}
def col (s : Bool) : Entry → ℝ := if s then Entry.spoke else Entry.legendre

theorem w_rep (n : ℕ) (a : Token) (f : Token → ℝ) :
    weigh (List.replicate n a) f = (n:ℝ)*f a := by
  induction n with
  | zero => simp [weigh]
  | succ n ih =>
    rw [List.replicate_succ]
    change f a + weigh (List.replicate n a) f = _
    rw [ih,Nat.cast_succ]; ring

theorem side_eq (s : Bool) (x : Configuration 11) (m : Chart) (i j k c : ℕ) :
    col s (edgeValue rates m x i j k c) =
    10^20 * weigh (sideTok s j k c) (evalT s x) := by
  cases s
  · change 10^20 * series (globalRow rates (rates.edges.getD c default).a (rates.edges.getD c default).b)
      (xy x j k) = _
    simp only [sideTok,Bool.false_eq_true,if_false,weigh,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,eval_token]
    rfl
  · change 10^20 * radiusPrice rates (rates.edges.getD c default) (xy x j k) = _
    simp only [sideTok,if_true,radiusPrice]
    split
    · simp [weigh,eval_token,mixed]
    · rw [w_rep,eval_token]
      simp [mixed]

theorem face_eq (s : Bool) (x : Configuration 11) (m : Chart) (f : Triangle) :
    col s ((evaluate rates m x).face f) =
    10^20 * weigh (faceTok s f) (evalT s x) := by
  let r := rates.faces.getD f.kind default
  have e : col s ((evaluate rates m x).face f) =
      col s (edgeValue rates m x f.i f.j f.k r.x) +
      col s (edgeValue rates m x f.j f.k f.i r.y) +
      col s (edgeValue rates m x f.k f.i f.j r.z) := by cases s <;> rfl
  rw [e,side_eq,side_eq,side_eq,faceTok,append_w,append_w,←mul_add,←mul_add]

theorem other_eq (s : Bool) (x : Configuration 11) (m : Chart) (f : Side) :
    col s ((evaluate rates m x).other f) =
    10^20 * weigh (nonTok s f) (evalT s x) := by
  cases s
  · let a := rates.others.getD f.kind default
    change 2 * 10^20 * series (globalRow rates a.a a.b) (xy x f.u f.v) = _
    simp only [nonTok,Bool.false_eq_true,if_false,weigh,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,eval_token,mixed]
    rw [show (2:ℝ) = 1+1 by norm_num,add_mul,one_mul,add_mul,mul_add]
  · change (0:ℝ) = _
    simp [nonTok,weigh]

theorem combined_eq (s : Bool) (x : Configuration 11) (m : Chart) :
    combined m (evaluate rates m x) (col s) =
    10^20 * weigh (m.faces.flatMap (faceTok s) ++ m.others.flatMap (nonTok s)) (evalT s x) := by
  change weigh m.faces (fun f => col s ((evaluate rates m x).face f)) +
      weigh m.others (fun f => col s ((evaluate rates m x).other f)) = _
  simp only [face_eq,other_eq,append_w,flat_w,w_scale,mul_add]

theorem upper_budget (s : Bool) (g : ℕ) (hg : g ∈ chosen) (hx : OnUnitSphere x) :
    -(cost s (chart g):ℝ) ≤ combined (chart g) (evaluate rates (chart g) x) (col s) := by
  have hm : complete s (chart g) := by
    cases s
    · exact (match_all g hg).1
    · exact (match_all g hg).2
  obtain ⟨hmem,hperm,hprice⟩ := hm
  have h := all_sum _ hmem hx
  unfold capT at h
  have eqP : weigh ((modes s (chart g)).flatMap atoms) (evalT s x) =
      weigh (((modes s (chart g)).flatMap diag) ++ ((chart g).faces.flatMap (faceTok s) ++
        (chart g).others.flatMap (nonTok s))) (evalT s x) :=
    ((List.isPerm_iff.mp hperm).map (evalT s x)).sum_eq
  rw [w_add,eqP] at h
  have hd : weigh ((modes s (chart g)).flatMap diag) (evalT s x) =
      weigh ((modes s (chart g)).flatMap diag) (fun u => (totalDiag s u:ℝ)) := by
    rw [flat_w,flat_w]
    exact congrArg List.sum (List.map_congr_left fun a _ => diag_eq s a hx)
  rw [append_w,hd] at h
  rw [combined_eq,←hprice,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat,w_cast,w_cast]
  linarith only [h]

theorem global_bound (g : ℕ) (hg : g ∈ chosen) (hx : OnUnitSphere x) :
    -(fullCost rates (chart g) : ℝ) ≤ combined (chart g) (evaluate rates (chart g) x) Entry.legendre :=
  upper_budget false g hg hx
theorem star_bound (g : ℕ) (hg : g ∈ chosen) (hx : OnUnitSphere x) :
    -(starCost rates (chart g) : ℝ) ≤ combined (chart g) (evaluate rates (chart g) x) Entry.spoke :=
  upper_budget true g hg hx
end
end Thomson.Price13.Block
#print axioms Thomson.Price13.Block.global_bound
#print axioms Thomson.Price13.Block.star_bound
