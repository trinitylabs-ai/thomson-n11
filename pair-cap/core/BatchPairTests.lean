import BatchPairSolid
import BatchPairDomain
import BatchCore
import PairModelPack

-- Begin PairModelTests.lean

/-! The block constructors combine the original physical configuration
and marked edge in both arms.  The upper endpoint is the same one as
the matching physical domain.  No positivity of an external matrix is
assumed for any of the constructors. -/
namespace Thomson.PairModel
open Thomson.Sem Thomson.DualCert Thomson.CapHigh Finset
noncomputable section
set_option maxHeartbeats 1200000

abbrev PMatrix := ℕ → ℕ → ℝ

structure Block (w : Window) where
  entry : Configuration 11 → Edge → PMatrix
  pos : ∀ {p m e}, Support w p m e → ∀ r, PSDn (entry p e) r

theorem Support.dt_le {w : Window} {p : Configuration 11} {m : ℝ} {e : Edge}
    (h : Support w p m e) {i j : Site} (hne : i ≠ j) : dt p (i,j) ≤ w.b := by
  have h1 : dt p (i,j) ≤ m := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact h.maxDot.2 i j hij
    · unfold dt
      rw [dot_comm]
      exact h.maxDot.2 j i hji
  exact h1.trans h.feasible.2

inductive TripleWeight where
  | ordinary
  | firstMinor
  | det
  | cap

def TripleWeight.eval (w : Window) (p : Configuration 11) (x : T3) : TripleWeight → ℝ
  | .ordinary => 1
  | .firstMinor => 1 - dt p (x.1,x.2.1)^2
  | .det => gram p x
  | .cap => w.b - dt p (x.1,x.2.1)

theorem TripleWeight.pos {w : Window} {p : Configuration 11} {m : ℝ} {e : Edge}
    (h : Support w p m e) {x : T3} (hx : x ∈ triples) (a : TripleWeight) :
    0 ≤ a.eval w p x := by
  cases a with
  | ordinary => exact zero_le_one
  | firstMinor =>
    rw [TripleWeight.eval]
    have hh : -1 ≤ dt p (x.1,x.2.1) ∧ dt p (x.1,x.2.1) ≤ 1 :=
      dot_bounds (h.unit x.1) (h.unit x.2.1)
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.1) (sub_nonneg.mpr hh.2)]
  | det => exact physical_gram h.unit _
  | cap =>
    have hd : dst x := (mem_filter.mp hx).2
    exact sub_nonneg.mpr (h.dt_le hd.1)

namespace Block
variable {w : Window}

def minor {n : ℕ} (s : Minor n) (c : ℕ → Column n) : Block w :=
  ⟨fun p _ => localEntry p s c, fun h => local_psd h.unit s c⟩

def harmonic (l : ℕ) (hl : l ≤ 16) (c : ℕ → Solid.Channel) : Block w :=
  ⟨fun p _ i j => Solid.entry p l (c i) (c j), fun _ => Solid.harmonic_psd hl _ c⟩

def fourier (k : ℕ) (g : ℕ → ℝ → ℝ) : Block w :=
  ⟨fun p _ i j => bvEval p (pole k g i j), fun h r => bv_psd h.unit k r g⟩

def free (a : TripleWeight) (v : Configuration 11 → ℕ → T3 → ℝ) : Block w :=
  ⟨fun p _ => mat triples (fun x => a.eval w p x / 990) (v p), by
    intro p m e h r
    exact mat_psd _ _ _ _ fun x hx => div_nonneg (a.pos h hx) (by norm_num)⟩

def rest (a : TripleWeight) (v : Configuration 11 → ℕ → T3 → ℝ) : Block w :=
  ⟨fun p e i j => mat triples (fun x => a.eval w p x) (v p) i j / 990 -
    3/55 * (mat (source e.1 e.2) (fun t => a.eval w p (place e.1 e.2 t))
      (fun k t => v p k (place e.1 e.2 t)) i j / 54), by
    intro p m e h r
    exact remaining_psd (edge_mem.mp h.edge).ne (fun x => a.eval w p x)
      (v p) (fun _ hx => a.pos h hx) r⟩

def untouchedPairs : Block w :=
  ⟨fun p e => mat (untouched e.1 e.2) (fun _ => 1 / 110)
     (fun k u => cheb k (dt p u)), fun {_ _ _} _ => untouched_psd _⟩

def scalar (l : ℕ) (hl : l ≤ 24) : Block w :=
  ⟨fun p _ _ _ => legRow (nu p) l, by
    intro p m e h r v
    have hn := legRow_nonneg h.unit h.separated hl
    have hh : 0 ≤ legRow (nu p) l * (∑ i ∈ range r, v i)^2 :=
      mul_nonneg hn (sq_nonneg _)
    refine le_trans hh (le_of_eq ?_)
    rw [sq,← mul_assoc,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun j _ => by ring⟩

end Block
end
end Thomson.PairModel
#print axioms Thomson.PairModel.Block.minor
#print axioms Thomson.PairModel.Block.harmonic
#print axioms Thomson.PairModel.Block.fourier
#print axioms Thomson.PairModel.Block.free
#print axioms Thomson.PairModel.Block.rest
#print axioms Thomson.PairModel.Block.untouchedPairs
#print axioms Thomson.PairModel.Block.scalar

-- Begin PairModelGL.lean

/-! A rectangular Gram factor need not be invertible.  This interface
accepts the columns before forming the symmetric product; exponents and
integer normalizations are part of the column, not the moment matrix. -/
namespace Thomson.PairModel
open Finset Thomson.DualCert Thomson.FixedRows.Unconditional
noncomputable section
set_option maxHeartbeats 1200000

structure Gram (w : Window) where
  block : Block w
  n : ℕ
  rank : ℕ
  coeff : ℕ → ℕ → ℝ

namespace Gram
variable {w : Window} (g : Gram w)

def z (i j : ℕ) := ∑ a ∈ range g.rank, g.coeff i a * g.coeff j a

def trace (p : Configuration 11) (e : Edge) :=
  ∑ i ∈ range g.n, ∑ j ∈ range g.n, g.z i j * g.block.entry p e i j

def tests (p : Configuration 11) (e : Edge) : List Test :=
  (List.range g.rank).map fun a => ⟨g.n, fun i => g.coeff i a, g.block.entry p e⟩

theorem tests_psd {p : Configuration 11} {m : ℝ} {e : Edge} (h : Support w p m e) :
    ∀ b ∈ g.tests p e, PSDn b.M b.n := by
  intro b hb
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
  exact g.block.pos h _

theorem value (p : Configuration 11) (e : Edge) :
    ((g.tests p e).map Test.value).sum = g.trace p e := by
  rw [tests,List.map_map,list_range_sum]
  simp only [Function.comp_apply,Test.value]
  rw [sum_comm,trace]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [z,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem trace_pos {p : Configuration 11} {m : ℝ} {e : Edge} (h : Support w p m e) :
    0 ≤ g.trace p e := by
  rw [← g.value]
  exact test_total _ (g.tests_psd h)

theorem tape_value (gs : List (Gram w)) (p : Configuration 11) (e : Edge) :
    ((gs.flatMap (fun b => b.tests p e)).map Test.value).sum =
      (gs.map (fun b => b.trace p e)).sum := by
  induction gs with
  | nil => simp
  | cons b bs ih => rw [List.flatMap_cons,List.map_append,List.sum_append,b.value,
      ih,List.map_cons,List.sum_cons]

theorem from_tape (bill : Invoice) (a b : Edge → ℕ → Mode) (gs : List (Gram w))
    (h : ∀ {p m e}, Support w p m e →
      bill.value (fun i => Mode.eval w p e (a e i)) (fun i => Mode.eval w p e (b e i)) +
        (gs.map (fun g => g.trace p e)).sum ≤ energy p) : Frozen w bill a b := by
  refine ⟨fun p e => gs.flatMap fun g => g.tests p e,?_⟩
  intro p m e hs
  constructor
  · intro u hu
    obtain ⟨g,_,h'⟩ := List.mem_flatMap.mp hu
    exact g.tests_psd hs u h'
  · change _ + ((gs.flatMap (fun g => g.tests p e)).map Test.value).sum ≤ _
    rw [tape_value,nu_obj]
    have h0 := h hs
    unfold Invoice.value at h0
    linarith only [h0]

end Gram
end
end Thomson.PairModel
#print axioms Thomson.PairModel.Gram.trace_pos
#print axioms Thomson.PairModel.Gram.from_tape

-- Begin PairModelPackSound.lean

/-! Integer Kronecker evaluation is injective for a pair of shuffled
signed coefficient streams when their combined L1 is smaller than the
radix. Repeat indices, zero coefficients and empty streams are allowed.
The proof extracts the constant coefficient first and then drops it. -/
namespace Thomson.Radix
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def value (x : ℕ → ℝ) : Vec → ℝ
  | [] => 0
  | (k,v)::r => (v:ℝ) * x k + value x r

def first : Vec → ℤ
  | [] => 0
  | (0,v)::r => v + first r
  | (_+1,_)::r => first r

def tail : Vec → Vec
  | [] => []
  | (0,_)::r => tail r
  | (k+1,v)::r => (k,v)::tail r

def height : Vec → ℕ
  | [] => 0
  | (k,_)::r => max (k+1) (height r)

theorem tail_height (u : Vec) : height (tail u) = height u - 1 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨k,c⟩ := a
    cases k <;> simp only [height,tail,ih] <;> omega

theorem tail_mass (u : Vec) : mass (tail u) ≤ mass u := by
  induction u with
  | nil => exact le_rfl
  | cons a u ih =>
    obtain ⟨k,c⟩ := a
    cases k <;> simp only [mass,tail] <;> omega

theorem first_mass (u : Vec) : (first u).natAbs ≤ mass u := by
  induction u with
  | nil => exact le_rfl
  | cons a u ih =>
    obtain ⟨k,c⟩ := a
    have hh := Int.natAbs_add_le c (first u)
    cases k <;> simp only [mass,first] <;> omega

theorem code_cons (b : ℕ) (u : Vec) :
    code b u = first u + b * code b (tail u) := by
  induction u with
  | nil => simp [code,first,tail]
  | cons a u ih =>
    obtain ⟨k,c⟩ := a
    cases k <;> simp only [code,tail,first,ih,pow_succ,pow_zero,Int.natCast_mul,Int.natCast_one]
      <;> ring

theorem value_cons (x : ℕ → ℝ) (u : Vec) :
    value x u = (first u:ℝ) * x 0 + value (fun i => x (i+1)) (tail u) := by
  induction u with
  | nil => simp [first,tail,value]
  | cons a u ih =>
    obtain ⟨k,c⟩ := a
    cases k <;> simp only [value,tail,first,ih,Int.cast_add] <;> ring

theorem certificate_step {b : ℕ} {u v : Vec} (h : certificate b u v) :
    first u = first v ∧ certificate b (tail u) (tail v) := by
  obtain ⟨hb,hc⟩ := h
  rw [code_cons b u,code_cons b v] at hc
  have hd : (b:ℤ) ∣ first u - first v := by
    refine ⟨code b (tail v) - code b (tail u),?_⟩
    rw [mul_sub]
    linarith only [hc]
  have hm : (first u - first v).natAbs < (b:ℤ).natAbs := by
    apply lt_of_le_of_lt (Int.natAbs_sub_le _ _)
    simpa using lt_of_le_of_lt (Nat.add_le_add (first_mass u) (first_mass v)) hb
  have he := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hm)
  rw [he] at hc
  have hp : (b:ℤ) ≠ 0 := by omega
  exact ⟨he,lt_of_le_of_lt (Nat.add_le_add (tail_mass u) (tail_mass v)) hb,
    mul_left_cancel₀ hp (add_left_cancel hc)⟩

theorem sound {b : ℕ} {u v : Vec} (h : certificate b u v) (x : ℕ → ℝ) :
    value x u = value x v := by
  suffices ∀ n, height u ≤ n → height v ≤ n → value x u = value x v from
    this (max (height u) (height v)) (le_max_left _ _) (le_max_right _ _)
  intro n
  induction n generalizing u v x with
  | zero =>
    have h0 : ∀ z : Vec, height z ≤ 0 → z = [] := by
      intro z hz
      cases z with
      | nil => rfl
      | cons a z => obtain ⟨i,c⟩ := a; simp [height] at hz
    intro hu hv
    rw [h0 u hu,h0 v hv]
  | succ n ih =>
    intro hu hv
    obtain ⟨hc,ht⟩ := certificate_step h
    rw [value_cons x u,value_cons x v,hc,ih ht _ (by rw [tail_height]; omega)
      (by rw [tail_height]; omega)]

theorem value_append (x : ℕ → ℝ) (u v : Vec) :
    value x (u ++ v) = value x u + value x v := by
  induction u with
  | nil => simp [value]
  | cons a u ih => obtain ⟨k,c⟩ := a; simp [value,ih,add_assoc]

theorem value_scale (x : ℕ → ℝ) (q : ℤ) (u : Vec) :
    value x (scale q u) = q * value x u := by
  unfold scale
  induction u with
  | nil => simp [value]
  | cons a u ih =>
    obtain ⟨k,c⟩ := a
    simp only [List.map_cons,value,Int.cast_mul,ih]
    ring

theorem value_sum (x : ℕ → ℝ) (n : ℕ) (p : ℕ → Vec) :
    value x ((List.range n).flatMap p) = ∑ i ∈ range n, value x (p i) := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,value_append,ih,sum_range_succ]
    simp

end
end Thomson.Radix
#print axioms Thomson.Radix.sound

-- Begin PairModelCost.lean
/-! The sparse weighted arm is checked against its packed candidate.
Only the checked integer row equality needs to be instantiated for
each square-sum factor; the physical implication is shared. -/
namespace Thomson.Radix.Factor
open Finset Thomson.DualCert Thomson.PairModel
noncomputable section

theorem row_length {L : Factor} (h : L.valid) {i : ℕ} (hi : i < L.n) :
    (L.row i).length = L.r := by
  have h0 : i < L.data.length := by rw [h.2.1]; exact hi
  have hm : L.row i ∈ L.data := by
    simpa [Factor.row,List.getD,List.getElem?_eq_getElem h0] using List.getElem_mem h0
  exact eq_of_beq (List.all_eq_true.mp h.2.2 _ hm)

def gram {w : Window} (L : Factor) (B : Block w) : Gram w :=
  ⟨B,L.n,L.r,fun i a => ((L.row i).getD a 0 : ℝ) / L.den⟩

theorem gram_z {w : Window} {L : Factor} (h : L.valid) (B : Block w)
    {i j : ℕ} (hi : i < L.n) (hj : j < L.n) :
    (L.gram B).z i j = (L.cell i j:ℝ) / L.den^2 := by
  rw [cell,zipWith_sum _ _ L.r (row_length h hi) (row_length h hj),sum_div]
  unfold Gram.z
  exact sum_congr rfl fun a _ => by simp only [gram,div_mul_div_comm,sq]

theorem weighted {w : Window} {L : Factor} (h : L.valid) (B : Block w)
    (p : Configuration 11) (e : Edge) (x : ℕ → ℝ) (A : ℕ → ℕ → Vec) (D : ℕ)
    (ha : ∀ i < L.n, ∀ j < L.n, B.entry p e i j = value x (A i j) / D)
    {b : ℕ} {out : Vec} (ok : certificate b (L.cost A) out) :
    (L.gram B).trace p e = value x out / (L.den^2 * (D:ℝ)) := by
  rw [← sound ok, cost, value_sum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [value_sum,sum_div]
  refine sum_congr rfl fun j hj => ?_
  change (L.gram B).z i j * B.entry p e i j = _
  rw [gram_z h B (mem_range.mp hi) (mem_range.mp hj), ha i (mem_range.mp hi) j (mem_range.mp hj),
    value_scale,div_mul_div_comm]

theorem positive {w : Window} {L : Factor} (h : L.valid) (B : Block w)
    {p : Configuration 11} {m : ℝ} {e : Edge} (hp : Support w p m e)
    (x : ℕ → ℝ) (A : ℕ → ℕ → Vec) (D : ℕ)
    (ha : ∀ i < L.n, ∀ j < L.n, B.entry p e i j = value x (A i j) / D)
    {b : ℕ} {out : Vec} (ok : certificate b (L.cost A) out) :
    0 ≤ value x out / (L.den^2 * (D:ℝ)) := by
  rw [← weighted h B p e x A D ha ok]
  exact Gram.trace_pos _ hp

end
end Thomson.Radix.Factor
#print axioms Thomson.Radix.Factor.positive
