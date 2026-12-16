import CoinMeans
import TensorPhysical
import CoinSeries
import CoinMixed
namespace Thomson.FixedRows.B6.Coin
open Radix Radix.Collection GridPoly PairModel PairModel.Layout PairEdge Sem Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
def item (p : Config) (a : Atom) :=
  tri p fun x y z => ev a.f x * ev a.g y * cheb a.k z

def items (p : Config) : List Atom → ℝ
  | [] => 0
  | a::as => item p a + items p as

def cost (p : Config) (a : Entry) :=
  (mean p (ev a.reg) + mean p (fun x => ev a.inv x * Recip.Fr x)) + items p a.terms

theorem append (p : Config) (x y : List Atom) :
    items p (x ++ y) = items p x + items p y := by
  induction x with
  | nil => simp [items]
  | cons a x ih => rw [List.cons_append,items,items,ih,add_assoc]

theorem flatten_cost (p : Config) (xs : List Entry) :
    cost p (flatten xs) = (xs.map (cost p)).sum := by
  induction xs with
  | nil =>
    simp only [flatten,cost,items,ev_c _ _ (show 0 < 1 by decide),Int.cast_zero,zero_div,
      zero_mul,mean_const,List.map_nil,List.sum_nil,add_zero]
    rw [show ev (C 0) = fun _ => (0:ℝ) by funext x;rw [ev_c _ _ (by decide)];simp,mean_const]
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,←ih]
    simp only [cost,flatten,append,mean,ev_plus,add_mul,sum_add_distrib]
    ring

theorem element (p : Config) {s : Code} {a : Atom} (h : checks s a = true) :
    price (slot p) (coin (toPart s)) = item p a := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hu,hv,hk⟩,hf⟩,ha⟩,hb⟩ := h
  have ha' (x : ℝ) : ev a.f x = evalChunk (Mix.seqT x) 0 s.a / s.u :=
    ((Bank.zeros _ _ ha x).symm.trans (Bank.basic_eval s.a s.u hu x))
  have hb' (x : ℝ) : ev a.g x = evalChunk (Mix.seqT x) 0 s.b / s.v :=
    ((Bank.zeros _ _ hb x).symm.trans (Bank.basic_eval s.b s.v hv x))
  rw [coin_price p hf]
  simp only [charge,toPart,Int.cast_one,one_mul,Nat.cast_mul,hk,item,tri,ha',hb',X0,Y0,Z0,
    Mix.factorT,angle,Mix.seqT,orbit,div_mul_div_comm]
  simp only [div_mul_eq_mul_div,←sum_div]
  ring

theorem parts (p : Config) {l : List Code} {rs : List Atom} (h : matchAll l rs = true) :
    total (slot p) (l.map fun c => coin (toPart c)) = items p rs := by
  induction l generalizing rs with
  | nil => cases rs <;> simp_all [matchAll,items,total]
  | cons a l ih =>
    cases rs with
    | nil => simp [matchAll] at h
    | cons r rs =>
      rw [matchAll,Bool.and_eq_true] at h
      rw [List.map_cons,total,items,element p h.1,ih h.2]

def single (p : Config) := mean p (fun x => evalChunk (Mix.seqT x) 0 ww) / wd

theorem axial (p : Config) (k : ℕ) (hk : k < 32) :
    slot p k = mean p (fun x => cheb k x) := by
  have h := at_key p hk (show 0<32 by decide) (show 0<32 by decide)
  rw [show key k 0 0 = k by
    by_cases hz : k = 0
    · subst k; decide
    · simp [key,nextStep,finalStep,pack, Nat.not_le.mpr (Nat.pos_of_ne_zero hz),hz]] at h
  rw [h, ← tri_left]
  unfold Mix.tripleTerm
  simp only [tri,X0,Mix.factorT,Mix.seqT,angle,Thomson.StarInst.cheb_zero,mul_one]

theorem axis_val (p : Config) (k : ℕ) (cs : Poly) (h : k+cs.length ≤ 32) :
    evalChunk (slot p) k cs = mean p (fun x => evalChunk (Mix.seqT x) k cs) := by
  induction cs generalizing k with
  | nil => simp [evalChunk,mean_const]
  | cons a cs ih =>
    rw [List.length_cons] at h
    simp only [evalChunk,axial p k (by omega),ih (k+1) (by omega),mean,Mix.seqT,
      sum_add_distrib,← mul_sum,add_div,mul_div_assoc]

theorem order_price (x : ℕ → ℝ) (v : Radix.Vec) : value x (order v) = value x v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨k,t⟩ := a
    rw [order,join_eval,ih]
    simp only [value,add_zero]
theorem mixed_value (p : Config) (e : Edge) :
    items p formAll.terms = value (withOne (Tval p e)) v / vd + single p := by
  have ht := tested (slot p) checkMixed
  rw [termsMixed,total,total,mapped,parts p checkSeries,price,price,value_scale,value_scale,
    order_price,T_value p e shape.1,singles,consecutive_eval,axis_val p 0 ww (by simpa using shape.2.1)] at ht
  push_cast at ht
  unfold single
  linear_combination ht
end
end Thomson.FixedRows.B6.Coin
#print axioms Thomson.FixedRows.B6.Coin.mixed_value
