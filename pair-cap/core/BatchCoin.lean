import CoinTransform
import CoinTotal
import CoinPair
import ThirdSite
import CoinSquare

-- CoinUnion
namespace Thomson.FixedRows.B6.Coin
open Radix Radix.Collection GridPoly PairModel PairModel.Layout PairEdge Sem Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Bank MarkedChord
theorem good (x : ℕ → ℝ) (u : Radix.Vec) : value x (clean u) = value x u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨i,c⟩ := a
    unfold clean at *
    by_cases h : c = 0 <;> simp [h,value,ih]

theorem collected (x : ℕ → ℝ) :
    value x directT / denomT = value x rowT / tb + value x Third.rowJ / Third.jd +
      value x v / vd + value x rowU / ud := by
  have h := tested x checkTotal
  simp only [totalView,Radix.Collection.total,Radix.Collection.price,value_scale,good,Int.cast_neg,Int.cast_one] at h
  linear_combination -h

theorem mean_edges (p : Config) (f : ℝ → ℝ) :
    mean p f = (∑ a ∈ edges, f (dt p a)) / 55 := by
  have hz := orient_edges (fun i j => f (angle p i j)) (fun i j => congrArg f (dot_comm _ _))
  have hi (i : PairEdge.Site) : other i = univ.filter (fun j => i ≠ j) := by
    ext j; simp [other,ne_comm]
  simp only [mean,hi,sum_filter]
  unfold angle at hz
  rw [hz]
  unfold dt;ring

theorem on_edge {p : Config} (s : OnUnitSphere p) (hc : NoCollisions p)
    {e : Edge} (he : e ∈ edges) :
    ev formAll.reg (dt p e) + ev formAll.inv (dt p e) * Recip.Fr (dt p e) +
      evalChunk (Mix.seqT (dt p e)) 0 ww / wd =
    (uc:ℝ) / ud + evalChunk (trig0 (d p e-1)) 0 up / d p e / ud := by
  have h := zeros _ _ checkPair (d p e-1)
  have hg : ev Third.coord (d p e - 1) = dt p e := by
    rw [Third.coord,ev_minus,ev_c _ _ (by decide),ev_prod,ev_c _ _ (by decide),ev_prod,one_d]
    push_cast;linarith [d_sq s e]
  have hi (a : Form) : ev (ins a) (d p e-1) = ev a (dt p e) := by
    rw [ins,ev_frac _ (den a) (by unfold den;omega),hg];rfl
  have hr : Recip.Fr (dt p e) = 1/d p e := by
    rw [Recip.Fr,←d_sq s,Real.sqrt_sq (d_pos hc he).le]
  have hu := shape.2.2.2.1
  rw [pairLeft,pairRight,ev_plus,ev_prod,one_d,ev_plus,hi,hi,ev_frac _ _ shape.2.2.1,
    hg,power_eval (tok _),ev_plus,ev_prod,one_d,ev_c _ _ hu,basic_eval _ _ hu] at h
  have g := congrArg (fun a : ℝ => a / d p e) h
  dsimp only at g
  rw [add_div,add_div,mul_div_cancel_left₀ _ (d_pos hc he).ne',
    mul_div_cancel_left₀ _ (d_pos hc he).ne'] at g
  rw [hr]
  unfold trig0 at g
  unfold trig0 Mix.seqT
  linear_combination g

theorem evalU (p : Config) (e : Edge) :
    value (withOne (Tval p e)) rowU = (uc:ℝ) + evalChunk (nu p) 0 up := by
  let x := withOne (Tval p e)
  have h : ∃ cs, up = up.headD 0 :: 0 :: cs ∧ cs.length = 48 := by
    refine ⟨up.drop 2,?_⟩;decide +kernel
  obtain ⟨cs,h0,h1⟩ := h
  have hs : value x (seq mapT 0 up) = evalChunk (nu p) 0 up := by
    rw [seq_eval,h0,evalChunk,evalChunk,evalChunk,evalChunk]
    have h2 := chunkEquiv (fun i => x (mapT i)) (nu p) 2 2 1 cs (by
      intro j hj;rw [h1] at hj
      dsimp only [x,withOne,Tval,mapT]
      rw [if_neg (by omega : 2+j ≠ 0), if_neg (by omega : 550+(2+j) ≠ 0),t24Mode,
        if_pos (by omega),t24Global,if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_pos (by omega),show 550+(2+j)-550=2+j by omega,Mode.eval,one_mul])
    change (_:ℝ) * x (mapT 0) + ((0:Int)*x (mapT 1) +
      evalChunk (fun i => x (mapT i)) 2 cs) = _
    rw [h2,show x (mapT 0) = nu p 0 from rfl];simp
  change value x rowU = _
  rw [rowU,value,hs,show x 0 = 1 from rfl,mul_one]

theorem evaluated {p : Config} (s : OnUnitSphere p) (hc : NoCollisions p) (e : Edge) :
    cost p formAll =
      value (withOne (Tval p e)) v / vd + value (withOne (Tval p e)) rowU / ud := by
  rw [cost,mixed_value,evalU,single,mean_edges,mean_edges,mean_edges,nu_avg]
  have h := sum_congr (show edges = edges from rfl) fun _ a => on_edge s hc a
  simp only [sum_add_distrib,← sum_div,sum_const,edge_count,nsmul_eq_mul] at h
  push_cast at h
  linear_combination h/55

theorem sufficient
    (hprice : ∀ (p : Config), OnUnitSphere p → Stationary p → Bounded p →
      Combined.combinedRows p ≤ cost p formAll) : ScalarMap := by
  intro p e m hs hc st hm hl hu he _ _
  have b : Bounded p := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with lt|gt
    · exact (hm.2 _ _ lt).trans hu
    · rw [dot_comm];exact (hm.2 _ _ gt).trans hu
  have h := hprice p hs st b
  rw [evaluated hs hc e] at h
  unfold account directPrice
  rw [collected,Third.main p he hs hc]
  linear_combination h - Bank.main hc he

end
end Thomson.FixedRows.B6.Coin
#print axioms Thomson.FixedRows.B6.Coin.sufficient

-- CoinArms
namespace Thomson.FixedRows.B6.Coin
open Radix Radix.Collection GridPoly PairModel PairModel.Layout PairEdge Sem Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open GridPoly.Combined SignedFit
theorem tri_add (p : Config) (f g : ℝ → ℝ → ℝ → ℝ) :
    tri p f + tri p g = tri p fun x y z => f x y z + g x y z := by
  simp only [tri,orbit,sum_add_distrib,add_div]
theorem tri_sub (p : Config) (f g : ℝ → ℝ → ℝ → ℝ) :
    tri p f - tri p g = tri p fun x y z => f x y z - g x y z := by
  simp only [tri,orbit,sum_sub_distrib,sub_div]
theorem tri_mul (p : Config) (c : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    c * tri p f = tri p fun x y z => c * f x y z := by
  simp only [tri,orbit,← mul_sum,mul_div_assoc]
theorem tri_one (p : Config) (c : ℝ) : c = tri p (fun _ _ _ => c) :=
  ((tri_left _ _).trans (mean_const p c)).symm

theorem t_eq (x : ℝ) : ev Coin.t x = x := by rw [Coin.t,ev_x _ (by decide)];norm_num
theorem evN (i : ℤ) (x : ℝ) : ev (C i) x = i := by rw [ev_c _ _ (by decide)];norm_num
theorem termF (cs : Poly) (d : ℕ) (h : 0 < d) (x : ℝ) :
    ev (atFrac cs d Coin.t) x = GridPoly.val cs x / d := by rw [ev_frac _ _ h,t_eq]

theorem sine_cost (p : Config) (s : OnUnitSphere p) (q b c : Form)
    (e w : ℝ) (hb : ∀ x, ev b x = e) (hc : ∀ x, ev c x = w) :
    cost p (sine q b c) = w * slack p (ev q) (budget e) := by
  rw [square_cost p s]
  simp only [cost,sine,items,item,add_zero,← tri_left,tri_sub,tri_mul,tri_add]
  apply congrArg (tri p)
  funext x y z
  simp only [one,ev_prod,ev_sq,ev_neg,ev_minus,t_eq,evN,hb,hc,budget,cheb]
  push_cast;ring

theorem price10_eq (p : Config) (s : OnUnitSphere p) :
    cost p Coin.arm10 = p10 * slack p q10 (budget e10) := by
  rw [Coin.arm10,sine_cost p s _ eps10 price10 e10 p10 (constant _ _) (constant _ _)]
  rw [show ev (atFrac cs10 den10 Coin.t) = q10 by funext x; exact termF _ _ (by decide) _]
theorem price11_eq (p : Config) (s : OnUnitSphere p) :
    cost p Coin.arm11 = p11 * slack p q11 (budget e11) := by
  rw [Coin.arm11,sine_cost p s _ eps11 price11 e11 p11 (constant _ _) (constant _ _)]
  rw [show ev (atFrac cs11 den11 Coin.t) = q11 by funext x; exact termF _ _ (by decide) _]

theorem ev_unit (k : ℕ) (x : ℝ) : ev (unitCheb k) x = cheb k x := by
  have hg (i j : ℕ) : evalChunk (Bank.trig0 x) i (List.replicate j 0 ++ [1]) =
      cheb (i+j) x := by
    induction j generalizing i with
    | zero => simp [evalChunk,Bank.trig0]
    | succ j ih =>
      rw [List.replicate_succ,List.cons_append,evalChunk,ih,show i+1+j=i+j.succ by omega];simp
  rw [unitCheb,Bank.basic_eval _ _ (by decide),hg]
  simp
theorem ev_q1 (x : ℝ) : ev q1F x = q1 x := termF _ _ (by decide) x
theorem ev_q3 (x : ℝ) : ev q3F x = q3 x := termF _ _ (by decide) x
theorem signed_cost_full (p : Config) (k : ℕ) (l r : Form)
    (a b : ℝ) (hl : ∀ x, ev l x = a) (hr : ∀ x, ev r x = b) :
    cost p (signedArm k l r) =
      (a+b) * (9*e3) + (a-b) * momentRow p k := by
  rw [signed_cost,tri_one p ((a+b)*(9*e3))]
  simp only [cost,signedArm,items,item,add_zero,← tri_left,tri_mul,tri_add]
  apply congrArg (tri p)
  funext x y z
  have he : ev eps3 x = e3 := constant _ _ x
  simp only [one,ev_prod,ev_neg,ev_minus,ev_plus,t_eq,evN,hl,hr,he,
    ev_c 1 2 (by decide),ev_unit,ev_q3,cheb]
  push_cast;ring

theorem centra_cost (p : Config) (s : OnUnitSphere p) (l r : Form)
    (a b : ℝ) (hl : ∀ x, ev l x = a) (hr : ∀ x, ev r x = b) :
    cost p (centra l r) =
    (a+b) * (e1 / 2 * (7/500 + 11/(7/500)) + e1 * 55 / (7/500) * mean p id) +
    (a-b) * cent p := by
  rw [cent_cost p s,tri_one p (e1 / 2 * (7/500 + 11/(7/500)))]
  simp only [cost,centra,items,item,add_zero,← tri_left,tri_mul,tri_add]
  apply congrArg (tri p)
  funext x y z
  have he : ev eps1 x = e1 := constant _ _ x
  simp only [one,ev_prod,ev_minus,ev_plus,t_eq,evN,hl,hr,he,id_eq,eta,ev_q1,
    ev_c 7 500 (by decide),ev_c 500 7 (by decide),ev_c 1 2 (by decide),cheb]
  push_cast;ring

end
end Thomson.FixedRows.B6.Coin
#print axioms Thomson.FixedRows.B6.Coin.centra_cost
#print axioms Thomson.FixedRows.B6.Coin.signed_cost_full

-- CoinNeighbor
namespace Thomson.FixedRows.B6.Coin
open Radix Radix.Collection GridPoly PairModel PairModel.Layout PairEdge Sem Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem tune_ok (w : Neighbor.Test) (x : ℝ) : ev (tune w) x = w.w x := by
  cases w <;> simp only [tune,Neighbor.Test.w,one,ev_sq,ev_prod,ev_c 1 2 (by decide),evN,
    ev_plus,ev_minus,t_eq] <;> push_cast <;> ring

theorem reciprocal (a b : ℕ) (hb : 0 < b) (h : 50*a < 29*b) :
    ((↑(50*b:ℕ):ℝ) / ((29*b-50*a:ℕ):ℝ)) = 1 / (29/50 - (a:ℝ)/b) := by
  rw [Nat.cast_sub h.le]
  push_cast
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have h' : (0:ℝ) < 29*b - 50*a := sub_pos.mpr (by exact_mod_cast h)
  have h'' : (0:ℝ) < 29/50 - (a:ℝ)/b := by
    rw [sub_pos,div_lt_div_iff₀ hb' (by norm_num)]
    linarith only [h']
  field_simp <;> ring

theorem nb_cost (p : Config) (c : Neighbor.Cut) (h : c.ok) :
    cost p (neighbor c) = Neighbor.Cut.coeff (angle p) c := by
  have hr : 0 < 29*c.den-50*c.lo := Nat.sub_pos_of_lt h.2.2.1
  have hn (x : ℝ) : ev (C (50*c.den) (29*c.den-50*c.lo)) x = 1 / (29/50 - (c.lo:ℝ)/c.den) := by
    rw [ev_c _ _ hr,←reciprocal c.lo c.den h.2.1 h.2.2.1]
    push_cast <;> ring
  rw [Neighbor.Cut.coeff,neighbor_cost]
  simp only [cost,neighbor,items,item,add_zero,← tri_left,tri_sub,tri_mul,tri_add]
  apply congrArg (tri p)
  funext x y z
  simp only [one,ev_prod,ev_neg,ev_minus,ev_plus,t_eq,evN,tune_ok,ev_sq,cheb,
    hn,ev_c _ _ h.1,ev_c _ _ h.2.1,ev_c 50 79 (by decide),Int.cast_natCast,
    Neighbor.score,Neighbor.Cut.weight]
  push_cast
  ring

theorem nb_all (p : Config) : ((Neighbor.cuts.map neighbor).map (cost p)).sum =
    Neighbor.money (angle p) Neighbor.cuts := by
  rw [List.map_map,Neighbor.money]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact nb_cost p a (of_decide_eq_true (List.all_eq_true.mp Neighbor.accurate.1 _ ha))

def reserve (p : Config) :=
  Neighbor.budgetRest (1/10 + mean p Neighbor.first) (1/10 + mean p Neighbor.second)
    (1/10 + mean p (Recip.pev (CapHigh.legC 3)))

theorem low_eq (p : Config) :
    cost p leg = reserve p + Combined.assigned p := by
  have h3 : CapHigh.legC 3 = [0,-(3/2),0,5/2] := by decide +kernel
  have hw (a d k : ℕ) (hd : 0 < d) (x : ℝ) :
      ev (leftW a d k) x = (a:ℝ)/d - k/100000000 := by
    rw [leftW,ev_minus,ev_c _ _ hd,ev_c _ _ (by decide)]
    push_cast <;> rfl
  have hg (x : ℝ) : Recip.pev (CapHigh.legC 3) x = (-3*x+5*x^3)/2 := by
    rw [h3]
    norm_num [Recip.pev];ring
  have h2 (x : ℝ) : ev (atFrac [-1,0,3] 2 t) x = Neighbor.second x := by
    rw [termF _ _ (by decide)]
    norm_num [GridPoly.val,Neighbor.second];ring
  have h4 (x : ℝ) : ev (atFrac [0,-3,0,5] 2 t) x = Recip.pev (CapHigh.legC 3) x := by
    rw [termF _ _ (by decide),hg];norm_num [GridPoly.val];ring
  have h1 (x : ℝ) : ev t x = Neighbor.first x := t_eq x
  have hh (x : ℝ) : ev (atFrac Combined.coeff Combined.divisor t) x = Combined.phi x :=
    termF _ _ (by decide) x
  unfold reserve Neighbor.budgetRest Combined.assigned
  rw [cost,leg]
  rw [tri_one p (1/10), ← sub_eq_add_neg]
  simp only [items,add_zero,←tri_left,tri_add,tri_sub,tri_mul]
  apply congrArg (tri p)
  funext x y z
  simp only [leftover,lowLeg,ev_minus,ev_plus,ev_prod,h2,h4,h1,hh,
    ev_c 1 10 (by decide),evN,hw _ _ _ Neighbor.pay1.1,hw _ _ _ Neighbor.pay2.1,
    hw _ _ _ Neighbor.pay3.1]
  push_cast
  ring

end
end Thomson.FixedRows.B6.Coin
#print axioms Thomson.FixedRows.B6.Coin.nb_all
#print axioms Thomson.FixedRows.B6.Coin.low_eq

-- CoinFinal
namespace Thomson.FixedRows.B6.Coin
open Radix Radix.Collection GridPoly PairModel PairModel.Layout PairEdge Sem Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
def natural (h : Form) := h.num = [h.num.headD 0] ∧ 0 ≤ h.num.headD 0
instance (h : Form) : Decidable (natural h) := by unfold natural;infer_instance

theorem co {h : Form} (hh : natural h) (x : ℝ) : ev h x = ev h 0 := by
  rw [ev,ev,hh.1]
  simp [GridPoly.val]
theorem nonneg {h : Form} (hh : natural h) : (0:ℝ) ≤ ev h 0 := by
  rw [ev,hh.1,GridPoly.val]
  simp only [zero_mul,add_zero]
  exact div_nonneg (by exact_mod_cast hh.2) (den_pos h).le

theorem signs {a b z y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |z| ≤ y) :
    0 ≤ (a+b)*y+(a-b)*z := by
  obtain ⟨l,r⟩ := abs_le.mp h
  have u := mul_nonneg ha (show 0 ≤ y+z by linarith only [l])
  have v := mul_nonneg hb (sub_nonneg.mpr r)
  linarith only [u,v]

theorem scalar : ScalarMap := by
  apply sufficient
  intro p s st b
  have hs (k : ℕ) (l r : Form) (hl : natural l) (hr : natural r) :
      0 ≤ cost p (signedArm k l r) := by
    rw [signed_cost_full p k l r _ _ (co hl) (co hr)]
    exact signs (nonneg hl) (nonneg hr) (PairEdge.signed s st b k)
  have hc : 0 ≤ cost p (centra centralP centralM) := by
    have l : natural centralP := by decide +kernel
    have r : natural centralM := by decide +kernel
    rw [centra_cost p s _ _ _ _ (co l) (co r)]
    exact signs (nonneg l) (nonneg r) (centroid s st b _ (by norm_num))
  have nb : 0 ≤ Neighbor.money (angle p) Neighbor.cuts + reserve p := neighbor_amount s b
  unfold formAll
  rw [flatten_cost,agenda,List.map_append,List.sum_append,nb_all]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    price10_eq p s,price11_eq p s,low_eq,Combined.combinedRows]
  linarith only [hc,nb,
    hs 1 signed1P signed1M (by decide +kernel) (by decide +kernel),
    hs 2 signed2P signed2M (by decide +kernel) (by decide +kernel),
    hs 3 signed3P signed3M (by decide +kernel) (by decide +kernel),
    hs 4 signed4P signed4M (by decide +kernel) (by decide +kernel)]

theorem to_cap (h : Expanded) : FixedRows.B6.Contractions := combine_raw scalar h
end
end Thomson.FixedRows.B6.Coin
#print axioms Thomson.FixedRows.B6.Coin.scalar
#print axioms Thomson.FixedRows.B6.Coin.to_cap
