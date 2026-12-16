import BatchMix
import BatchPairDomain
import FuseData

/-! Joint price on ten pair blocks, two force errors and the assigned
Legendre terms. The marked endpoint belongs to a single unordered edge.
All other edges share the ordinary polynomial. -/
namespace Thomson.GridPoly.Fuse
open Combined PairEdge Finset
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def floorFn (x : ℝ) := val lev x / (levelD:ℝ)
def forceFn (x : ℝ) :=
  1100*p10*diff q10 e10 x + 1100*p11*diff q11 e11 x - phi x
def amount (a : Poly) (b : Nat) (d : ℝ) := val a (d-1) / b / d
def prize (a : Poly) (b : Nat) (x : ℝ) :=
  amount a b (Real.sqrt (2-2*x)) + forceFn x - floorFn x

theorem sign (a : Poly) (b : Nat) (hb : 0 < b) (k : Form)
    {x : ℝ} (h : 0 < Real.sqrt (2-2*x)) {y : ℝ}
    (hy : y = 1000000 * Real.sqrt (2-2*x))
    (hs : 0 ≤ ev (must (atFrac a b shiftW) (plus weight k)) y) :
    ev k y ≤ prize a b x := by
  let d := Real.sqrt (2-2*x)
  have hd : d^2 = 2-2*x := Real.sq_sqrt (Real.sqrt_pos.mp h).le
  have hw : ev w y = d := by rw [w,ev_x _ (by decide),hy];dsimp [d];push_cast;ring
  have ht : ev t y = x := by
    rw [t,ev_minus,ev_prod,ev_sq,hw,hd,ev_c _ _ (by decide),ev_c _ _ (by decide)]
    push_cast;ring
  have h10 := term_eq fit10 eps10 price10 y x q10 e10 p10 hw ht
    (by rw [fit10,ev_frac _ _ (by decide),ht];rfl)
    (constant _ _ _) (constant _ _ _) h
  have h11 := term_eq fit11 eps11 price11 y x q11 e11 p11 hw ht
    (by rw [fit11,ev_frac _ _ (by decide),ht];rfl)
    (constant _ _ _) (constant _ _ _) h
  have ha : ev adjustment y = phi x := by rw [adjustment,ev_frac _ _ (by decide),ht];rfl
  have hp : ev w6 y = d^6 := by rw [w6,ev_sq,w3,ev_cube,hw];ring
  have hn : ev net y = d^6 * forceFn x := by
    rw [net,ev_minus,ev_plus,arm10,arm11,h10,h11,ev_prod,hp,ha]
    dsimp only [forceFn,d];ring
  have hs1 : ev (prod (prod w3 (sq w)) (atFrac a b shiftW)) y = d^6 * amount a b d := by
    rw [ev_prod,ev_prod,ev_sq,w3,ev_cube,hw,ev_frac _ _ hb,shiftW,ev_minus,hw,ev_c _ _ (by decide)]
    have hd0 : 0 < d := h
    have hb0 : (0:ℝ) < b := by exact_mod_cast hb
    unfold amount
    push_cast
    field_simp
    <;> ring
  have hw0 : ev weight y = floorFn x := by rw [weight,ev_frac _ _ (by decide),ht];rfl
  rw [must,ev_minus,pencil,ev_plus,hn,hs1,ev_prod,hp,ev_plus,hw0] at hs
  apply le_of_mul_le_mul_left _ (pow_pos h 6)
  change d^6 * ev k y ≤ d^6 * (amount a b d + forceFn x - floorFn x)
  linarith only [hs]

def ordinaryPrice := prize ordinaryA ordinaryD
def markedPrice := prize selectedA selectedD

theorem ordinary_min {x : ℝ} (l : -1 ≤ x) (u : x ≤ 57/100) :
    49/10000000 ≤ ordinaryPrice x := by
  let d := Real.sqrt (2-2*x)
  have h : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have h2 : d^2 = 2-2*x := Real.sq_sqrt (by linarith)
  have hl : ((927360:Int):ℝ) < 1000000*d := by norm_num;nlinarith only [h2,u,h]
  have hh : 1000000*d ≤ ((2000000:Int):ℝ) := by norm_num;nlinarith only [h2,l,h]
  have q := sign _ ordinaryD (by decide) baseK (x:=x) h (y:=1000000*d) rfl
    (scaled_sound _ _ _ baseId _ (chain_closed _ _ _ _ baseOK _ hl hh))
  rw [baseK,ev_c _ _ (by decide)] at q
  push_cast at q
  exact q

def rate (m : ℝ) : ℝ := if m ≤ 283449/500000 then 37/1000000 else 0

theorem marked_min {x : ℝ} (l : 5667263/10000000 ≤ x) (u : x ≤ 57/100) :
    rate x ≤ markedPrice x := by
  let d := Real.sqrt (2-2*x)
  have h : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have h2 : d^2 = 2-2*x := Real.sq_sqrt (by linarith)
  have hh : 1000000*d ≤ ((930886:Int):ℝ) := by norm_num;nlinarith only [h2,l,h]
  unfold rate
  split
  next h0 =>
    have hl : ((930700:Int):ℝ) < 1000000*d := by norm_num;nlinarith only [h2,h0,h]
    have q := sign _ selectedD (by decide) highK (x:=x) h (y:=1000000*d) rfl
      (scaled_sound _ _ _ highId _ (chain_closed _ _ _ _ highOK _ hl hh))
    rw [highK,ev_c _ _ (by decide)] at q
    push_cast at q
    exact q
  next =>
    have hl : ((927360:Int):ℝ) < 1000000*d := by norm_num;nlinarith only [h2,u,h]
    have q := sign _ selectedD (by decide) lowK (x:=x) h (y:=1000000*d) rfl
      (scaled_sound _ _ _ lowId _ (chain_closed _ _ _ _ lowOK _ hl hh))
    rw [lowK,ev_c _ _ (by decide)] at q
    norm_num only [Int.cast_zero,zero_div] at q
    exact q

theorem leg_form (x : ℝ) : floorFn x =
    615/1000000000*(1/10+Recip.pev (CapHigh.legC 1) x) +
    201/1000000000*(1/10+Recip.pev (CapHigh.legC 2) x) +
    3777/1000000000*(1/10+Recip.pev (CapHigh.legC 4) x) := by
  rw [show CapHigh.legC 1 = [0,1] from by decide +kernel,
    show CapHigh.legC 2 = [-(1/2),0,3/2] from by decide +kernel,
    show CapHigh.legC 4 = [3/8,0,-(30/8),0,35/8] from by decide +kernel]
  norm_num [floorFn,val,lev,levelD,Recip.pev];ring

theorem bonus {p : Config} (s : OnUnitSphere p) : 0 ≤ mean p floorFn := by
  have hd (i : ℕ) (hi : i < 9) : 0 ≤ 1/10 + mean p (Recip.pev (CapHigh.legC i)) := by
    linarith only [mean_leg s i hi]
  have h1 := hd 1 (by decide)
  have h2 := hd 2 (by decide)
  have h4 := hd 4 (by decide)
  simp only [mean] at h1 h2 h4
  simp only [mean,leg_form,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    other_card,card_univ,Fintype.card_fin]
  push_cast
  linarith only [h1,h2,h4]

theorem power {p : Config} (s : OnUnitSphere p) (st : Stationary p) :
    mean p forceFn ≤ combinedRows p := by
  have a : (0:ℝ) ≤ p10 := by unfold p10 price10; rw [ev_c _ _ (by decide)]; norm_num
  have b : (0:ℝ) ≤ p11 := by unfold p11 price11; rw [ev_c _ _ (by decide)]; norm_num
  have h10 : 1100 * mean p (diff q10 e10) ≤ slack p q10 (budget e10) := slack_ge s st _ _
  have h11 : 1100 * mean p (diff q11 e11) ≤ slack p q11 (budget e11) := slack_ge s st _ _
  rw [combinedRows,assigned]
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h10 a)
    (mul_le_mul_of_nonneg_left h11 b)) le_rfl)
  simp only [mean,forceFn,sum_sub_distrib,sum_add_distrib,←mul_sum]
  exact le_of_eq (by ring)
end
end Thomson.GridPoly.Fuse
#print axioms Thomson.GridPoly.Fuse.ordinary_min
#print axioms Thomson.GridPoly.Fuse.marked_min
#print axioms Thomson.GridPoly.Fuse.bonus
#print axioms Thomson.GridPoly.Fuse.power
