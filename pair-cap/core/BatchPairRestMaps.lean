import PairModelRestProof
import BatchPairWire
import ThirdSite

-- Begin PairModelRestMaps.lean

/-! Distinct triples omitting the marked pair. Each of the three placements
of the marked edge has weight 1/55, using both endpoint orientations. -/
namespace Thomson.Radix.Rest
open Collection Wire Mixed Thomson.PairModel Thomson.Sem Thomson.Mix
open Thomson.PairEdge (Config)
open Thomson.FixedRows.B6 Thomson.CapHigh Finset
open Bank.Third (modal indices)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6800

def siteFn (p : Config) (e : Edge) (a b c : ℕ) (i : Site) : ℝ :=
  modal (dt p e) (dt p (e.1,i)) (dt p (e.2,i)) (a,b,c)
def third (p : Config) (e : Edge) (a b c : ℕ) :=
  (∑ i ∈ sites e.1 e.2, siteFn p e a b c i) / 9

def unmarked (p : Config) (e : Edge) (a b c : ℕ) : ℝ :=
  mixedValue p (a,b,c) - (third p e a b c + third p e b a c + third p e c a b) / 55

def moment (p : Config) (e : Edge) (i : ℕ) : ℝ :=
  unmarked p e (key i).1 (key i).2.1 (key i).2.2

theorem marked_sym (p : Config) (e : Edge) (a b c : ℕ) :
    third p e a c b = third p e a b c := by
  unfold third
  refine congrArg (fun x : ℝ => x/9) (sum_congr rfl fun i _ => ?_)
  simp only [siteFn,modal]
  ring

theorem third_zero (p : Config) {e : Edge} (he : e ∈ edges) (a : ℕ) :
    third p e a 0 0 = cheb a (dt p e) := by
  simp only [third,siteFn,modal,cheb,mul_one,sum_const,site_count he,nsmul_eq_mul]
  push_cast
  ring

theorem modal_choose (m x y : ℝ) (a b c : ℕ) :
    modal m x y (chosen a b c) = modal m x y (a,b,c) := by
  unfold chosen
  rcases le_total b c with h|h
  · rw [min_eq_left h,max_eq_right h]
  rw [min_eq_right h,max_eq_left h]
  simp only [modal]
  ring

theorem site_apply (w : Window) (p : Config) {e : Edge} (he : e ∈ edges)
    (j : ℕ) (hj : j < 17) (a b c : ℕ) (ha : indices j = chosen a b c) :
    tape w p e (649+j) = third p e a b c := by
  have ht : tape w p e (649+j) = withOne (Tval p e) (649+j) := by
    rw [tape,withOne,withOne,if_neg (by omega),if_neg (by omega),Tval,t24Mode,
      if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    rfl
  rw [ht,Bank.Third.at_site p he j hj]
  simp only [third,siteFn,Bank.Third.fn,ha,modal_choose]

theorem site_eval {u : Data} {w : Window} (hu : valid u) (hw : w.ok)
    (h : Fits u w) (cover : covered u) {p : Config} (hs : OnUnitSphere p)
    (hc : NoCollisions p) {e : Edge} (he : e ∈ edges)
    (a b c : ℕ) (hk : testSite a b c) :
    value (tape w p e) (dSite u a b c) = u.width * third p e a b c := by
  unfold dSite
  unfold testSite at hk
  split
  next h0 =>
    rw [if_pos h0] at hk
    rw [value_scale,marked_eval hu hw h cover hs hc he a hk,show b=0 by omega,
      show c=0 by omega,third_zero p he]
    unfold Data.width
    push_cast
    ring
  next h0 =>
    rw [if_neg h0] at hk
    rw [value,value,site_apply w p he _ hk.1 a b c hk.2]
    simp

theorem global_apply (w : Window) (p : Config) (e : Edge) (i : ℕ)
    (hlo : 0 < i) (hhi : i ≤ 550) :
    tape w p e i = mixedValue p (tripT i) := by
  rw [tape,withOne,if_neg (by omega),t24Mode,if_pos (by omega),
    show i = 1+(i-1) by omega,mixed_slots p w e (i-1) (by omega)]
  simp only [tripT,Nat.add_sub_cancel_left,mixedValue,rawT]

theorem global_eval {u : Data} (w : Window) (cover : covered u) {p : Config}
    (hs : OnUnitSphere p) (hc : NoCollisions p) (e : Edge)
    (i : ℕ) (hk : testGlobal i) :
    value (tape w p e) (dGlobal u i) = u.width * mixedValue p (key i) := by
  rcases hkey : key i with ⟨a,b,c⟩
  rw [dGlobal,hkey]
  rw [testGlobal,hkey] at hk
  dsimp only at hk ⊢
  by_cases h0 : b=0
  · rw [if_pos h0] at hk
    rw [if_pos h0,margin_eval cover hs hc e c hk.2,hk.1,h0,mixed_one hs hc]
  rw [if_neg h0] at hk
  rw [if_neg h0,value,value,global_apply w p e _ hk.1 hk.2.1,hk.2.2]
  simp

theorem rest_eval {u : Data} {w : Window} (hu : valid u) (hw : w.ok)
    (h : Fits u w) (cover : covered u) {p : Config} (hs : OnUnitSphere p)
    (hc : NoCollisions p) {e : Edge} (he : e ∈ edges) (i : ℕ) (hk : use i) :
    value (tape w p e) (dRest u i) = 55 * u.width * moment p e i := by
  unfold use at hk
  simp only [dRest,value_append,value_scale,global_eval w cover hs hc e i hk.1,
    site_eval hu hw h cover hs hc he (key i).1 (key i).2.1 (key i).2.2 hk.2.1,
    site_eval hu hw h cover hs hc he (key i).2.1 (key i).1 (key i).2.2 hk.2.2.1,
    site_eval hu hw h cover hs hc he (key i).2.2 (key i).1 (key i).2.1 hk.2.2.2,moment,unmarked]
  push_cast
  ring

theorem move12 (p : Config) (e : Edge) (a b c : ℕ) :
    unmarked p e b a c = unmarked p e a b c := by
  rw [unmarked,unmarked,marked_sym p e c a b]
  simp only [mixedValue,swap12 p a b c]
  ring

theorem move23 (p : Config) (e : Edge) (a b c : ℕ) :
    unmarked p e a c b = unmarked p e a b c := by
  rw [unmarked,unmarked,marked_sym p e a b c]
  simp only [mixedValue,swap23 p a b c]
  ring

theorem sorted_eq (p : Config) (e : Edge) (a b c : ℕ)
    (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) :
    moment p e (sorted3 a b c) = unmarked p e a b c := by
  have htag (i j k : ℕ) (hj : j ≤ 4) (hk : k ≤ 4) :
      moment p e (tag3 i j k) = unmarked p e i j k := by
    simp only [moment,key,tag3,show (25*i+5*j+k)/25=i by omega,
      show (25*i+5*j+k)/5%5=j by omega,show (25*i+5*j+k)%5=k by omega]
  have h1 := move12 p e a b c
  have h2 := move23 p e a b c
  have h3 := (move12 p e a c b).trans h2
  have h4 := (move23 p e b a c).trans h1
  have h5 := (move23 p e c a b).trans h3
  simp only [sorted3,asc]
  split_ifs <;> rw [htag _ _ _ (by assumption) (by assumption)]
  · exact h2
  · exact h3
  · exact h1
  · exact h4
  · exact h5

def basis (p : Config) (r : Key) (x : T3) :=
  m3 r (dt p (x.1,x.2.1)) (dt p (x.1,x.2.2)) (dt p (x.2.1,x.2.2))

theorem six (p : Config) (e : Edge) (a b c : ℕ) (i : Site) :
    ∑ r : Fin 6, basis p (a,b,c) (place e.1 e.2 (i,r)) =
      2*(siteFn p e a b c i + siteFn p e b a c i + siteFn p e c a b i) := by
  simp only [Fin.sum_univ_succ]
  change basis p (a,b,c) (e.1,e.2,i) +
    (basis p (a,b,c) (e.1,i,e.2) +
    (basis p (a,b,c) (e.2,e.1,i) +
    (basis p (a,b,c) (e.2,i,e.1) +
    (basis p (a,b,c) (i,e.1,e.2) +
    (basis p (a,b,c) (i,e.2,e.1) + 0))))) = _
  simp only [basis,Thomson.Sem.m3,siteFn,modal,dt,dot_comm (p i) (p e.1),dot_comm (p i) (p e.2),
    dot_comm (p e.2) (p e.1)]
  ring

def mean (e : Edge) (F : T3 → ℝ) := (∑ x ∈ triples \ removed e.1 e.2, F x) / 990

theorem unmarked_mean (p : Config) {e : Edge} (he : e ∈ edges) (a b c : ℕ) :
    unmarked p e a b c = mean e (basis p (a,b,c)) := by
  rw [mean,← triple_partition (edge_mem.mp he).ne,source,sum_product]
  simp only [six,← mul_sum,sum_add_distrib]
  have hx : mixedValue p (a,b,c) = (∑ x ∈ triples, basis p (a,b,c) x) / 990 :=
    three_average (basis p (a,b,c))
  rw [unmarked,hx]
  unfold third
  ring

end
end Thomson.Radix.Rest
#print axioms Thomson.Radix.Rest.rest_eval
#print axioms Thomson.Radix.Rest.unmarked_mean

-- Begin PairModelRestSound.lean
namespace Thomson.Radix.Rest
open Collection Wire Mixed Thomson.PairModel Thomson.Sem Thomson.DualCert
open Thomson.PairEdge (Config)
open Thomson.FixedRows.B6 Thomson.CapHigh Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

theorem deg2 (i : ℕ) : (deg i).1 ≤ 2 ∧ (deg i).2.1 ≤ 2 ∧ (deg i).2.2 ≤ 2 := by
  by_cases h : i < 10
  · exact (show ∀ j : Fin 10, (deg j.val).1 ≤ 2 ∧ (deg j.val).2.1 ≤ 2 ∧
      (deg j.val).2.2 ≤ 2 by decide +kernel) ⟨i,h⟩
  simp [deg, List.getD,List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h :
    [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),
    (1,0,0),(1,0,1),(1,1,0),(2,0,0)].length ≤ i)]

def full (p : Config) (x : T3) (a b c : ℕ) := basis p (a,b,c) x

theorem sixfold (p : Config) (x : T3) (a b c d e f : ℕ) :
    full p x (a+d) (b+e) (c+f) +
     (full p x (a+d) (b+e) (Thomson.Sem.dist c f) +
     (full p x (a+d) (Thomson.Sem.dist b e) (c+f) +
     (full p x (a+d) (Thomson.Sem.dist b e) (Thomson.Sem.dist c f) +
     (full p x (Thomson.Sem.dist a d) (b+e) (c+f) +
     (full p x (Thomson.Sem.dist a d) (b+e) (Thomson.Sem.dist c f) +
     (full p x (Thomson.Sem.dist a d) (Thomson.Sem.dist b e) (c+f) +
      full p x (Thomson.Sem.dist a d) (Thomson.Sem.dist b e) (Thomson.Sem.dist c f))))))) =
      8 * (basis p (a,b,c) x * basis p (d,e,f) x) := by
  simp only [full,basis,Thomson.Sem.m3]
  rw [show ∀ v w x y z t : ℝ, v*w*x*(y*z*t) = v*y*(w*z)*(x*t) by intros; ring]
  rw [cheb_prod,cheb_prod,cheb_prod]
  ring

theorem ordinary_entry {w : Window} (p : Config) {e : Edge} (he : e ∈ edges)
    (i j : ℕ) :
    (Block.rest (w:=w) .ordinary (fun p i => basis p (deg i))).entry p e i j =
      value (moment p e) (prod2 i j) / ((8:ℕ):ℝ) := by
  have h1 := deg2 i
  have h2 := deg2 j
  have hh : ∀ a b c : ℕ, a ≤ 4 → b ≤ 4 → c ≤ 4 →
      moment p e (sorted3 a b c) = (∑ x ∈ triples \ removed e.1 e.2, full p x a b c) / 990 := by
    intro a b c ha hb hc
    rw [sorted_eq p e a b c ha hb hc,unmarked_mean p he]
    rfl
  have hdist (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) : Thomson.Sem.dist a b ≤ 4 := by
    unfold Thomson.Sem.dist; split <;> omega
  have hadd (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) : a+b ≤ 4 := by omega
  simp only [Block.rest,TripleWeight.eval,mat,one_mul]
  rw [triple_partition (edge_mem.mp he).ne
    (fun x => basis p (deg i) x * basis p (deg j) x)]
  simp only [prod2,cross,pair2,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,value,Int.cast_one,one_mul,add_zero]
  simp only [← show ∀ a b : ℕ, Thomson.Sem.dist a b = if b ≤ a then a-b else b-a by intros; rfl]
  simp (disch := first | apply hdist <;> omega | apply hadd <;> omega) only
    [hh,← add_div,← sum_add_distrib,sixfold,← mul_sum]
  push_cast
  ring

theorem gram_entry {w : Window} (p : Config) {e : Edge} (he : e ∈ edges) (i j : ℕ) :
    (Block.rest (w:=w) .det (fun _ _ _ => 1)).entry p e i j =
      value (moment p e) (det2 i j) / ((8:ℕ):ℝ) := by
  simp only [Block.rest,TripleWeight.eval,mat,mul_one,det2,value,add_zero]
  rw [triple_partition (edge_mem.mp he).ne (gram p)]
  change _ = (((-4:ℤ):ℝ) * unmarked p e 0 0 0 +
     (((-12:ℤ):ℝ) * unmarked p e 0 0 2 + ((16:ℤ):ℝ) * unmarked p e 1 1 1)) / _
  have hm : (-12:ℝ) * unmarked p e 0 0 2 = -4 * (unmarked p e 0 0 2 +
      unmarked p e 0 2 0 + unmarked p e 2 0 0) := by
    rw [move12 p e 0 2 0,move23 p e 0 0 2]; ring
  push_cast
  rw [hm]
  simp only [unmarked_mean p he,mean,← add_div,← sum_add_distrib,
     ← mul_div_assoc,mul_sum]
  have gp (x : T3) :
      -4 * basis p (0,0,0) x + (-4 * (basis p (0,0,2) x +
        (basis p (0,2,0) x + basis p (2,0,0) x)) + 16 * basis p (1,1,1) x) =
      8 * gram p x := by simp only [basis,Thomson.Sem.m3,gram,cheb]; ring
  simp only [← sum_add_distrib,add_assoc,gp,← mul_sum]
  ring

theorem pack_nonneg {u : Data} {w v : Window} (hu : valid u) (hw : w.ok) (h : Fits u w)
    (cover : covered u) {p : Config} {m : ℝ} {e : Edge} (hp : Support v p m e)
    {f g : Radix.Factor} {a b : Vec} {r : Arm} {x y : ℕ}
    (hc : (f.valid ∧ certificate x (f.cost prod2) a) ∧
      (g.valid ∧ certificate y (g.cost det2) b))
    (ht : packed u f g a b r) : 0 ≤ price (tape w p e) r := by
  have hf := Factor.positive hc.1.1 (Block.rest .ordinary (fun p i => basis p (deg i)))
    hp (moment p e) prod2 8 (fun i _ j _ => ordinary_entry p hp.edge i j) hc.1.2
  have hg := Factor.positive hc.2.1 (Block.rest .det (fun _ _ _ => 1)) hp (moment p e)
    det2 8 (fun i _ j _ => gram_entry p hp.edge i j) hc.2.2
  have hl : (0:ℝ) < f.den := Nat.cast_pos.mpr hc.1.1.1
  have hk : (0:ℝ) < g.den := Nat.cast_pos.mpr hc.2.1.1
  rw [le_div_iff₀ (by positivity),zero_mul] at hf hg
  have h1 : (scale ((g.den^2:Nat):Int) a ++ scale ((f.den^2:Nat):Int) b).all
      (fun i => decide (use i.1)) = true := by
    simpa only [scale,List.all_append,List.all_map,Function.comp_def] using ht.2.1
  have ht' := same_eval ht.2.2 (tape w p e)
  rw [value_scale,value_scale,Mixed.send_eval (f:=fun i => decide (use i)) h1
    (fun i hi => rest_eval hu hw h cover hp.unit hp.separated hp.edge i (of_decide_eq_true hi)),
    value_append,value_scale,value_scale] at ht'
  have hw' : (0:ℝ) < u.width := by
    have hl' := hu.1
    have hs' : 0 < S := by decide +kernel
    unfold Data.width Data.factor
    positivity
  push_cast at ht'
  apply div_nonneg _ (by positivity)
  apply nonneg_of_mul_nonneg_right _
    (show (0:ℝ)<440 * f.den^2 * g.den^2 * u.width by positivity)
  rw [← ht']
  positivity
end
end Thomson.Radix.Rest
#print axioms Thomson.Radix.Rest.pack_nonneg
