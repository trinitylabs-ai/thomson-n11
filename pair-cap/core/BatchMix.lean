import CurveCheck
import GridSound
import PairModel
import Mathlib.Algebra.BigOperators.Fin
import BatchCore
import MixCredit
import SignedFit
import NeighborSplit

-- Begin CurveSound.lean

/-! A single vector of convex weights for all 12 Chebyshev coordinates. -/
namespace Thomson.Curve
open Thomson.GridPoly (Poly val val_add val_scale val_mul)
open Thomson.Sem
noncomputable section
set_option maxHeartbeats 1000000

private theorem val_zero (a : Poly) (t : ℝ) (h : vanishes a = true) : val a t = 0 := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    change (c == 0 && vanishes a) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc,hr⟩ := h
    rw [val, eq_of_beq hc, ih hr]
    norm_num

private theorem val_power (a : Poly) (t : ℝ) (k : Nat) :
    val (power a k) t = val a t ^ k := by
  induction k with
  | zero => simp [power,val]
  | succ k ih => rw [power,val_mul,ih,pow_succ']

private theorem weight_ge (i : Nat) (t : ℝ) (hl : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ val (basis i) t := by
  rw [basis,val_scale,val_mul,val_power,val_power,Int.cast_natCast]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (pow_nonneg (show 0 ≤ val [0,1] t by simpa [val] using hl) _)
    (pow_nonneg (show 0 ≤ val [1,-1] t by norm_num [val]; linarith only [hu]) _))

private theorem val_partial (k : Nat) (t : ℝ) (n : Nat) :
    val (partialCol k n) t =
    ∑ i : Fin n, val (basis i.val) t * ((((mat.getD i.val []).getD k 0 : Int):ℝ)) := by
  induction n with
  | zero => simp [partialCol,val]
  | succ n ih =>
    rw [partialCol,val_add,ih,val_scale,Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, mul_comm]

private theorem col_eq (x t : ℝ) (rel : 100*x = 157*t-100) (k : Nat) (hk : k ≤ 11) :
    val (col k) t = cheb k x * (den:ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    have h := val_zero _ t baseZero
    have hz : val [-(den:Int)] t = -(den:ℝ) := by simp [val]
    rw [val_add,hz] at h
    rw [cheb,one_mul]
    linarith only [h]
  | one =>
    have h := val_zero _ t baseOne
    have hz : val [100,-157] t = -100*x := by norm_num [val]; linarith only [rel]
    rw [val_add,val_scale,val_scale,hz,Int.cast_natCast] at h
    norm_num only [Int.cast_ofNat] at h
    rw [cheb]
    linarith only [h]
  | more n ih0 ih1 =>
    have h := val_zero _ t (recurrence ⟨n,by omega⟩)
    have hz : val [200,-314] t = -200*x := by norm_num [val]; linarith only [rel]
    simp only [val_add,val_scale,val_mul,hz,Int.cast_ofNat,ih0 (by omega),ih1 (by omega)] at h
    rw [cheb_succ_succ]
    linarith only [h]

theorem curve {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 57/100) :
    ∃ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ k : ℕ, k ≤ 11 → cheb k x =
        (∑ i : Fin 12, w i * ((((mat.getD i.val []).getD k 0 : Int):ℝ))) / (den:ℝ) := by
  let t := 100*(x+1)/157
  have rel : 100*x = 157*t-100 := by dsimp [t]; ring
  have tl : 0 ≤ t := by linarith only [lo,rel]
  have th : t ≤ 1 := by linarith only [hi,rel]
  have hd : (0:ℝ) < den := by exact_mod_cast den_pos
  let w : Fin 12 → ℝ := fun i => val (basis i.val) t
  have h (k : Nat) (hk : k ≤ 11) :
      cheb k x * (den:ℝ) =
        ∑ i : Fin 12, w i * ((((mat.getD i.val []).getD k 0 : Int):ℝ)) :=
    (col_eq x t rel k hk).symm.trans (val_partial k t 12)
  refine ⟨w, fun i => weight_ge i.val t tl th, ?_, fun k hk => (eq_div_iff hd.ne').mpr (h k hk)⟩
  have hz := h 0 (by decide)
  simp only [cheb,first,Int.cast_natCast, ← Finset.sum_mul] at hz
  exact mul_right_cancel₀ hd.ne' hz.symm

end
end Thomson.Curve
#print axioms Thomson.Curve.curve

-- Begin MixPhysical.lean

/-! No independence of the 55 pairs is assumed. On ordered distinct triples
the equalities below reindex the three Chebyshev factors, then reuse one
cube certificate at the actual three dots of every triple. -/
namespace Thomson.Mix
open PairModel PairModel.Layout Sem Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def seqT (x : ℝ) := fun k => cheb k x
theorem seq_mixed {x : ℝ} (h : -1 ≤ x) (u : x ≤ 57/100) :
    unitMix (seqT x) := by
  obtain ⟨w,hn,he,hc⟩ := Curve.curve h u
  refine ⟨w,hn,he,?_⟩
  intro k hk
  have hd := (Nat.cast_pos (α:=ℝ)).mpr Curve.den_pos
  have heq := (eq_div_iff hd.ne').mp (hc k (by omega))
  exact (mul_comm _ _).trans heq

def factorT (p : Configuration 11) (u : Inj 3) (i j : Fin 3) :=
  seqT (dot (p (u i)) (p (u j)))

theorem factor_mixed {p : Configuration 11} (s : OnUnitSphere p)
    {m : ℝ} (hm : CapChain.IsMaxDot p m) (hu : m ≤ 57/100)
    (u : Inj 3) (i j : Fin 3) (hij : i ≠ j) : unitMix (factorT p u i j) := by
  apply seq_mixed (dot_bounds (s _) (s _)).1
  apply le_trans _ hu
  rcases lt_or_gt_of_ne (u.injective.ne hij) with hij'|hji'
  · exact hm.2 _ _ hij'
  · rw [dot_comm]; exact hm.2 _ _ hji'

def tripleTerm (p : Configuration 11) (a b c : ℕ) (u : Inj 3) :=
  factorT p u 0 1 a * factorT p u 0 2 b * factorT p u 1 2 c

theorem swap12 (p : Configuration 11) (a b c : ℕ) :
    orbit (tripleTerm p b a c) = orbit (tripleTerm p a b c) := by
  refine Eq.trans ?_ (permutation (Equiv.swap 1 2) (tripleTerm p a b c))
  apply congrArg orbit
  funext u
  change tripleTerm p b a c u =
    seqT (dot (p (u 0)) (p (u 2))) a * seqT (dot (p (u 0)) (p (u 1))) b *
      seqT (dot (p (u 2)) (p (u 1))) c
  unfold tripleTerm factorT
  rw [dot_comm (p (u 2)) (p (u 1))]
  ring

theorem swap23 (p : Configuration 11) (a b c : ℕ) :
    orbit (tripleTerm p a c b) = orbit (tripleTerm p a b c) := by
  refine Eq.trans ?_ (permutation (Equiv.swap 0 1) (tripleTerm p a b c))
  apply congrArg orbit
  funext u
  change tripleTerm p a c b u =
    seqT (dot (p (u 1)) (p (u 0))) a * seqT (dot (p (u 1)) (p (u 2))) b *
      seqT (dot (p (u 0)) (p (u 2))) c
  unfold tripleTerm factorT
  rw [dot_comm (p (u 1)) (p (u 0))]
  ring

theorem triple_symm (p : Configuration 11) (a b c : ℕ) :
    orbit (fun u => symmVal (factorT p u 0 1) (factorT p u 0 2) (factorT p u 1 2) a b c)
       = orbit (tripleTerm p a b c) := by
  have h1 := swap12 p a b c
  have h2 := swap23 p a b c
  have h3 := (swap12 p a c b).trans h2
  have h4 := (swap23 p b a c).trans h1
  have h5 := (swap23 p c a b).trans h3
  change orbit (fun u => (tripleTerm p a b c u + tripleTerm p a c b u +
      tripleTerm p b a c u + tripleTerm p b c a u + tripleTerm p c a b u +
      tripleTerm p c b a u) / 6) = _
  simp only [orbit,← Finset.sum_div,sum_add_distrib] at *
  rw [show ∀ y z : ℝ, y/6/z = y/z/6 from fun y z => by ring]
  simp only [add_div,h1,h2,h3,h4,h5]
  ring

def rawT (p : Configuration 11) (k : ℕ) :=
  orbit (tripleTerm p (atSlot triple24 k 0) (atSlot triple24 k 1) (atSlot triple24 k 2))

theorem price_ext (k : ℕ) (cs : V) (v w : ℕ → ℝ)
    (he : ∀ j, k ≤ j → j < k + cs.length → v j = w j) : price k cs v = price k cs w := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    have n := he k le_rfl (by simp)
    rw [price,price,n,ih (k+1) (fun j l h => he j (by omega) (by simp;omega))]

theorem physical {p : Configuration 11} (s : OnUnitSphere p)
    {m : ℝ} (hm : CapChain.IsMaxDot p m) (hu : m ≤ 57/100)
    (v : ℕ → ℝ) (he : ∀ k, k < 550 → v (1+k) = rawT p k) : Earns v := by
  let f := fun (u : Inj 3) => siteVal (factorT p u 0 1) (factorT p u 0 2) (factorT p u 1 2)
  let v' := fun j => rawT p (j-1)
  have h : Earns v' := by
    refine avg_earns univ ?_ v' f ?_ ?_
    · apply card_pos.mp
      rw [card_univ,injection_card];decide
    · intro k
      dsimp only [v']
      rw [Nat.add_sub_cancel_left,card_univ]
      exact (triple_symm p _ _ _).symm
    · intro u _
      exact pointwise _ _ _ (factor_mixed s hm hu u 0 1 (by decide))
        (factor_mixed s hm hu u 0 2 (by decide)) (factor_mixed s hm hu u 1 2 (by decide))
  have lc : charges.length = 550 := by decide +kernel
  have ha := price_ext 0 charges (fun j => v (1+j)) (fun j => v' (1+j))
    (fun j _ h => by simpa [v'] using he j (by omega))
  unfold Earns
  rw [ha];exact h
end
end Thomson.Mix
#print axioms Thomson.Mix.physical

-- Begin EdgeRebate.lean

/-! Exchange the three historical allowances for two *disjoint* payments.
The first uses only the ordinary signed residual. The other comes from
the two projected-force rows and the assigned Legendre coefficients. -/
namespace Thomson.FixedRows.B6
open Thomson.GridPoly.Combined
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem improved_three (v : ℕ → ℝ) (hv : ∀ i, |v i| ≤ 1) (hg : Mix.Earns v) :
    three.lower + units restore + 144 / 10000000 ≤ restValue v := by
  have hr : (0:ℝ) < three.den := Nat.cast_pos.mpr pos.2
  have he : units restore ≤ (payment marked49:ℝ) / three.den := by
    unfold units
    rw [div_le_div_iff₀ (by norm_num) hr, mul_comm _ ((10:ℝ)^25)]
    have hh := (Int.cast_le (R := ℝ)).mpr restored.1
    unfold scale at hh
    push_cast at hh
    norm_num; exact hh
  refine le_trans (add_le_add (add_le_add le_rfl he) le_rfl) ?_
  have hd : paid three =
      three.base - (payment ordinary3 + (payment marked49 + payment marked17)) := by
    change three.base - payment (ordinary3 ++ marked49 ++ marked17) = _
    simp only [payment_append, add_assoc]
  unfold Row.lower restValue
  rw [← add_div, ← le_sub_iff_add_le', ← sub_div,le_div_iff₀ hr,hd]
  push_cast
  linarith only [Mix.ordinary_paid v hv hg,evalTerms_lb v hv 649 marked17]

theorem refund_change :
    units extra.total + 7 / 100000000 ≤ (144:ℝ)/10000000 + 257/100000000 := by
  norm_num [units,extra,Refund.total]

/-- The Chebyshev entries are the 550 ordinary modes of the same physical
configuration. No extra hypothesis of a feasible truncated moment vector. -/
theorem real_refund {p : Configuration 11} (s : OnUnitSphere p) (st : Stationary p)
    {m : ℝ} (hm : CapChain.IsMaxDot p m) (hu : m ≤ 57/100)
    (v : ℕ → ℝ) (hv : ∀ i, |v i| ≤ 1)
    (he : ∀ k, k < 550 → v (1+k) = Mix.rawT p k) :
    three.lower + units restore + units extra.total + 7 / 100000000 ≤
      restValue v + combinedRows p := by
  have hm0 := improved_three v hv (Mix.physical s hm hu v he)
  have hc : ∀ i j : Fin 11, i ≠ j → dot (p i) (p j) ≤ 29/50 := by
    intro i j h
    have hu' : m ≤ 29 / 50 := by linarith only [hu]
    rcases lt_or_gt_of_ne h with l|g
    · exact (hm.2 i j l).trans hu'
    · rw [dot_comm]; exact (hm.2 j i g).trans hu'
  linarith only [credit_le s st hc, hm0, refund_change]

end
end Thomson.FixedRows.B6
#print axioms Thomson.FixedRows.B6.real_refund

-- Begin SignedPhysical.lean

/-! One stationarity identity, instantiated first with a site, then with
the whole centroid. The neighboring-row budget uses *different* shares
of the low Legendre terms from the two force-square corrections. -/
namespace Thomson.PairEdge
open Finset Thomson.Sem Thomson.Recip
open GridPoly.SignedFit
noncomputable section
set_option maxHeartbeats 1200000

abbrev Config := Configuration 11
def Bounded (p : Config) := ∀ i j, i ≠ j → dot (p i) (p j) ≤ 29/50
def angle (p : Config) (i j : Site) := dot (p i) (p j)

theorem fit {x : ℝ} (l : -1 ≤ x) (h : x ≤ 29/50) :
    |q1 x - Fr x| ≤ e1 ∧ |q3 x - Cap3.Fr3 x| ≤ e3 := by
  have hh : 0 < 2-2*x := by linarith
  exact both l h (Real.sqrt_pos.mpr hh) (Real.sq_sqrt hh.le)

theorem dot_unit {p : Config} (s : OnUnitSphere p) (i : Site) : dot (p i) (p i) = 1 := by
  simpa only [dot,pow_two] using s i

theorem no_diag (i : Site) : other i = univ.filter (fun j => j ≠ i) := by
  ext j; simp [other]

theorem axis_zero {p : Config} (s : OnUnitSphere p) (st : Stationary p)
    (y : Fin 3 → ℝ) (i : Site) :
    (∑ j ∈ other i, (dot y (p j) - dot y (p i) * angle p i j) *
      Cap3.Fr3 (angle p i j)) = 0 := by
  rw [no_diag,sum_filter]
  exact Cap3.site_tang_zero (dot_unit s) st y i

def projection (p : Config) (i k j : Site) :=
  angle p k j - angle p k i * angle p i j

theorem self_part {p : Config} (s : OnUnitSphere p) (h : Bounded p)
    (i k : Site) (hk : k ∈ other i) :
    projection p i k k * Cap3.Fr3 (angle p i k) =
      (1+angle p i k)/2 * Fr (angle p i k) := by
  have hl : angle p i k < 1 := (h i k (mem_erase.mp hk).1.symm).trans_lt (by norm_num)
  have hh := Cap3.sub_one_mul_Fr3 hl
  have e : angle p k i = angle p i k := dot_comm _ _
  have d : angle p k k = 1 := dot_unit s k
  rw [projection,e,d]
  linear_combination (1 + angle p i k) * hh

def direction (p : Config) (i k : Site) :=
  (1+angle p i k)/2 * Fr (angle p i k) +
  ∑ j ∈ (other i).erase k, projection p i k j * q3 (angle p i j)

theorem nine {p : Config} (s : OnUnitSphere p) (st : Stationary p) (h : Bounded p)
    (i k : Site) (hk : k ∈ other i) : |direction p i k| ≤ 9*e3 := by
  have hz : (∑ j ∈ other i, projection p i k j * Cap3.Fr3 (angle p i j)) = 0 :=
    axis_zero s st (p k) i
  rw [← add_sum_erase _ _ hk,self_part s h i k hk] at hz
  have he : direction p i k = ∑ j ∈ (other i).erase k,
      projection p i k j * (q3 (angle p i j)-Cap3.Fr3 (angle p i j)) := by
    simp only [direction,mul_sub,sum_sub_distrib]
    linarith only [hz]
  rw [he]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have hc : ((other i).erase k).card = 9 := by rw [card_erase_of_mem hk,other_card]
  have hh : (∑ _ ∈ (other i).erase k, e3) = 9*e3 := by
    rw [sum_const,hc,nsmul_eq_mul];norm_num
  refine le_trans ?_ hh.le
  refine sum_le_sum fun j hj => ?_
  have hji := (mem_erase.mp (mem_erase.mp hj).2).1
  have ht : |projection p i k j| ≤ 1 :=
    Cap3.proj_abs_le_one (p k) (p i) (p j) (dot_unit s k) (dot_unit s i) (dot_unit s j)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans
    (fit (dot_bounds (s i) (s j)).1 (h _ _ hji.symm)).2

def momentRow (p : Config) (k : ℕ) :=
  (∑ i, ∑ j ∈ other i, cheb k (angle p i j) * direction p i j) / 110

theorem signed {p : Config} (s : OnUnitSphere p) (st : Stationary p) (h : Bounded p)
    (k : ℕ) : |momentRow p k| ≤ 9*e3 := by
  have hr (i j : Site) (hij : j ∈ other i) :
      |cheb k (angle p i j) * direction p i j| ≤ 9*e3 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Sem.cheb_abs_le _ (abs_le.mpr (dot_bounds (s i) (s j))) k)).trans (nine s st h i j hij)
  unfold momentRow
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 110), div_le_iff₀ (by norm_num)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hr i))).trans ?_
  simp only [sum_const,other_card,nsmul_eq_mul,card_univ,Fintype.card_fin]
  push_cast
  exact le_of_eq (by ring)

theorem neighbor_amount {p : Config} (s : OnUnitSphere p) (h : Bounded p) :
    0 ≤ Neighbor.money (angle p) Neighbor.cuts +
        Neighbor.budgetRest (1/10 + mean p Neighbor.first) (1/10 + mean p Neighbor.second)
        (1/10 + mean p (pev (CapHigh.legC 3))) := by
  have hl (l : ℕ) (hl : l < 9) : 0 ≤ 1/10 + mean p (pev (CapHigh.legC l)) := by
    linarith only [mean_leg s l hl]
  have g1 : pev (CapHigh.legC 1) = Neighbor.first := by
    funext x
    rw [show CapHigh.legC 1 = [0,1] from by decide +kernel]
    norm_num [pev,Neighbor.first]
  have g2 : pev (CapHigh.legC 2) = Neighbor.second := by
    funext x
    rw [show CapHigh.legC 2 = [-(1/2),0,3/2] from by decide +kernel]
    norm_num [pev,Neighbor.second]; ring
  have h1 := hl 1 (by decide)
  have h2 := hl 2 (by decide)
  rw [g1] at h1
  rw [g2] at h2
  exact Neighbor.cover_real p s (fun i j hij => ⟨(dot_bounds (s i) (s j)).1,h i j hij⟩)
    h1 h2 (hl 3 (by decide))
end
end Thomson.PairEdge
#print axioms Thomson.PairEdge.signed
#print axioms Thomson.PairEdge.neighbor_amount
