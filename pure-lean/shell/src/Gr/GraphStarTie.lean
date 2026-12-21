import GraphStarMu
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Graph18 CorridorQ
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
open Thomson.Label725
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false

namespace Average
/- Push arbitrary signed marked chord moments of order ≤ 8 into the
   55 labelled Laurent slots, with no rounded inverse matrix. -/
def A : ℤ := 2*4611686018427387904
def B : ℤ := A-4292099918428511643
def C : ℤ := A+4292099918428511643

def step (c : ℤ) (k : ℕ) (v : Vec) : Vec := v.map fun a => (a.1+k,c*a.2)
def liftZ (v : Vec) := step A 1 v ++ step (-C) 0 v
def powers : ℕ → Vec
  | 0 => [(0,1)]
  | 1 => [(1,A),(0,-C)]
  | k+2 => scaleVec 2 (liftZ (powers (k+1))) ++ scaleVec (-(B^2)) (powers k)

def poly (w : ℝ) (v : Vec) := Thomson.Radix.value (fun k => w^k) v
theorem valueStep (w : ℝ) (c : ℤ) (k : ℕ) (v : Vec) :
    poly w (step c k v) = (c:ℝ)*w^k*poly w v := by
  unfold poly
  induction v with
  | nil => simp [step,Thomson.Radix.value]
  | cons a v ih =>
    obtain ⟨i,b⟩ := a
    change Thomson.Radix.value _ ((i+k,c*b)::step c k v) = _
    rw [Thomson.Radix.value,Thomson.Radix.value,ih,Int.cast_mul,pow_add]
    ring

theorem evalZ (w : ℝ) (v : Vec) :
    poly w (liftZ v) = ((A:ℝ)*w-C)*poly w v := by
  unfold poly liftZ
  rw [eval_app]
  change poly w (step A 1 v) + poly w (step (-C) 0 v) = _
  rw [valueStep,valueStep,Int.cast_neg]
  unfold poly
  ring

theorem zRead (p : Config) (a b : Vertex) :
    (A:ℝ) * W p a b - C = (B:ℝ) * Z p a b := by
  norm_num [Z,cMin,C,A,B]
  ring

theorem readPowers (p : Config) (a b : Vertex) (k : ℕ) :
    poly (W p a b) (powers k) = (B:ℝ)^k * T (Z p a b) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [powers,poly,Thomson.Radix.value,T,Global.cheb]
  | one =>
    simp only [powers,poly,Thomson.Radix.value,Int.cast_neg,pow_zero,pow_one,
      mul_one,add_zero,T,Global.cheb]
    simpa only [sub_eq_add_neg] using zRead p a b
  | more k f g =>
    rw [powers]
    unfold poly
    rw [eval_app,scaleRead,scaleRead]
    change (↑(2:ℤ):ℝ) * poly (W p a b) (liftZ (powers (k+1))) +
      (↑(-(B^2)):ℝ) * poly (W p a b) (powers k) = _
    rw [evalZ,zRead,g,f]
    simp only [T,Global.cheb,Int.cast_ofNat,Int.cast_neg,Int.cast_pow]
    ring

def label (a b : Vertex) (v : Vec) := v.map fun z => (varChord a b z.1,z.2)

theorem readLabel {p : Config} {x : ℕ → ℝ} (hp : physical p Face725) (hx : rooted p x)
    (one : x 0 = 1) (a b : Vertex) (h : a < b) (v : Vec) (hv : ∀ t ∈ v, t.1 < 10) :
    Thomson.Radix.value x (label a b v) = poly (W p a b) v / W p a b := by
  induction v with
  | nil => simp [label,poly,Thomson.Radix.value]
  | cons c v ih =>
    obtain ⟨i,k⟩ := c
    change Thomson.Radix.value x ((varChord a b i,k)::label a b v) = _
    rw [Thomson.Radix.value,valChord hp hx one h i (hv _ (List.mem_cons_self ..)),
      ih (fun _ ht => hv _ (List.mem_cons_of_mem _ ht))]
    unfold poly
    rw [Thomson.Radix.value,add_div,mul_div_assoc]

def expand (k : ℕ) := onePass (powers k)
def tie (k : ℕ) := (List.finRange 11).flatMap fun a => (List.finRange 11).flatMap fun b =>
    if a < b then label a b (expand k) else []
def tieReady (k : ℕ) := (expand k).all (fun z => decide (z.1 < 10))

theorem tieValue {p : Config} {x : ℕ → ℝ} (hp : physical p Face725) (hx : rooted p x)
    (one : x 0 = 1) (k : ℕ) (hk : tieReady k = true) :
    Thomson.Radix.value x (tie k) = 55*(B:ℝ)^k*μ p k := by
  unfold tie
  rw [vector_sum]
  simp only [List.finRange,List.map_ofFn,Function.comp_def,List.sum_ofFn,vector_sum]
  rw [μ,mean,mul_comm (55:ℝ) _,mul_assoc, mul_div_cancel₀ _ (by norm_num : (55:ℝ) ≠ 0)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  by_cases h : a < b
  · rw [if_pos h,if_pos h,readLabel hp hx one a b h _ (by
        intro s hs
        exact of_decide_eq_true (List.all_eq_true.mp hk s hs))]
    have same : poly (W p a b) (expand k) = poly (W p a b) (powers k) :=
      one_val _ _
    rw [same,readPowers,mul_div_assoc]
  · simp [h,Thomson.Radix.value]
theorem lowOrder (k : ℕ) (h : k ≤ 6) : tieReady k = true := by
  have ok : (List.range 7).all tieReady = true := by decide +kernel
  exact List.all_eq_true.mp ok k (List.mem_range.mpr (by omega))

def sendTie (k : ℕ) (v : ℤ) (q : ℕ) :=
  (55 * B.toNat^k * q,scaleVec v (tie k))

theorem tiePrice {p : Config} {x : ℕ → ℝ} (hp : physical p Face725) (hx : rooted p x)
    (one : x 0 = 1) (k : ℕ) (hk : k ≤ 6) (v : ℤ) (q : ℕ) :
    Thomson.Radix.Collection.price x (sendTie k v q) = (v:ℝ) * μ p k / q := by
  rw [Thomson.Radix.Collection.price,sendTie]
  have toR : (↑B.toNat:ℝ) = (B:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by decide : 0 ≤ B)
  change Thomson.Radix.value x (scaleVec v (tie k)) / (↑(55*B.toNat^k*q : ℕ):ℝ) = _
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,toR,scaleRead,tieValue hp hx one k (lowOrder k hk)]
  have hb : (B:ℝ) ≠ 0 := by norm_num [B,A]
  by_cases hq : q = 0
  · simp [hq]
  · field_simp
    <;> ring

end Average
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Average.tieValue
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Average.tiePrice
