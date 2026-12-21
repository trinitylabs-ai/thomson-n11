import GlobalGram725
import Trace725
import Atom725
import Sign725
import GlobalIndex725
import ExtraIndex725
import Empty725
import Arm725
import Local725

/- section from LiftGlobal725.lean -/

/- Real functions on ordered triples.  Only the harmonic rows include
   coincidences.  The Gram, cap and edge multipliers are used on distinct
   sites.  A basis function can be any real function of the three dots. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725
open Thomson.DelaunayHandoff ThreePhysicalGraphs Thomson.Label725 Finset
open Thomson.Graph18
set_option Elab.async true
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
noncomputable section
abbrev Config := Configuration 11
abbrev Vertex := Fin 11
def D (x : Config) (i j : Vertex) := Thomson.dot (x i) (x j)
def W (x : Config) (i j : Vertex) := Real.sqrt (sqDistance (x i) (x j))
def cMin : ℝ := 4292099918428511643 / 4611686018427387904
def Z (x : Config) (i j : Vertex) := (2*W x i j-2-cMin)/(2-cMin)
def closedZero : Kernel := fun _ _ => 0
def collect (m : ℕ) (F : ℕ → Kernel) : Kernel :=
   fun i j => ∑ k ∈ range m, F k i j
def avg (m : ℝ) (K : Kernel) : Kernel := fun i j => (1/m) * K i j

theorem no_cols : Columns closedZero :=
  (Columns.vec (fun _ => (0:ℝ))).transport (by intro i j; simp [closedZero])
theorem at11 (g : ℕ → Kernel) (hg : ∀ i, Columns (g i)) : Columns (collect 11 g) :=
  Columns.total _ g (fun i _ => hg i)

theorem dcap {x : Config} (h : physical x Face725) {i j : Vertex} (hne : i ≠ j) :
    D x i j ≤ 5667263 / 10000000 := by
  have a := h.2.2.2.2.2.1
  unfold D
  rcases lt_or_gt_of_ne hne with u|u
  · exact a i j u
  · rw [Thomson.dot_comm]
    exact a j i u

theorem normalized {x : Config} (h : physical x Face725) {i j : Vertex} (hne : i ≠ j) :
    0 < W x i j ∧ -1 ≤ Z x i j ∧ Z x i j ≤ 1 := by
  have a := dcap h hne
  have b := (Thomson.dot_bounds (h.1 i) (h.1 j)).1
  have c : W x i j ^ 2 = 2-2*D x i j := by
    rw [W,Real.sq_sqrt (sqDistance_nonneg _ _),sqDistance_eq_two_sub_dot (h.1 i) (h.1 j)]
    rfl
  have w : 0 ≤ W x i j := Real.sqrt_nonneg _
  have left : cMin ≤ W x i j := by
    unfold cMin
    nlinarith only [a,c,w]
  have right : W x i j ≤ 2 := by
    unfold D at c
    nlinarith only [b,c]
  have den : (0:ℝ) < 2-cMin := by norm_num [cMin]
  refine ⟨lt_of_lt_of_le (by norm_num [cMin]) left,?_,?_⟩
  · exact (le_div_iff₀ den).mpr (by linarith only [left])
  · exact (div_le_iff₀ den).mpr (by linarith only [right])

def sandwich (v : ℕ → ℕ → ℝ) (K : Kernel) : Kernel :=
  fun i j => ∑ a ∈ range 11, ∑ b ∈ range 11, v i a * v j b * K a b

theorem sandwich_pos {K : Kernel} (h : Columns K) (v : ℕ → ℕ → ℝ) :
    Columns (sandwich v K) := by
  induction h with
  | vec x =>
    refine (Columns.vec (fun i => ∑ k ∈ range 11, v i k * x k)).transport ?_
    intro i j
    simp only [sandwich,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    ring
  | plus _ _ a b =>
    exact (a.plus b).transport (by intro i j; simp only [sandwich,mul_add,Finset.sum_add_distrib])
  | times c _ ih =>
    refine (ih.times c).transport ?_
    intro i j
    simp only [sandwich,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    ring

def tripleH (x : Config) (k : ℕ) (i : ℕ) : Kernel :=
  sandwich (fun a j => D x (ix i) (ix j) ^ a)
      (fun j l => (Thomson.StarInst.qreal (D x (ix i) (ix j)) (D x (ix i) (ix l))
        (D x (ix j) (ix l)) k).1)
def Bv (x : Config) (k : ℕ) : Kernel := avg 990 (collect 11 (tripleH x k))

theorem bv_pos {x : Config} (h : physical x Face725) (k : ℕ) : Columns (Bv x k) := by
  have units (j : ℕ) : Thomson.StarInst.dot3 (x (ix j)) (x (ix j)) = 1 := by
    simpa only [Thomson.StarInst.dot3,sq] using h.1 (ix j)
  refine Columns.times (by norm_num : (0:ℝ) ≤ 1/990) (at11 _ ?_)
  intro i
  exact sandwich_pos (poles (x (ix i)) (units i) (fun j => x (ix j)) units k)
    (fun a j => D x (ix i) (ix j) ^ a)

def chord (x : Config) (s : Bool) (v : ℝ → ℕ → ℝ) : Kernel :=
  avg 110 (collect 11 fun i => collect 11 fun j =>
    if ix i = ix j then closedZero else
      oneline ((1 + (if s then Z x (ix i) (ix j) else -Z x (ix i) (ix j))) / W x (ix i) (ix j))
        (v (Z x (ix i) (ix j))))

theorem chord_pos {x : Config} (h : physical x Face725) (s : Bool) (v : ℝ → ℕ → ℝ) :
    Columns (chord x s v) := by
  unfold chord
  refine Columns.times (by norm_num : (0:ℝ) ≤ 1/110) (at11 _ ?_)
  intro i
  refine at11 _ ?_
  intro j
  split
  · exact no_cols
  next hne =>
    have hz := normalized h hne
    unfold oneline
    apply Columns.times _ (Columns.vec _)
    apply div_nonneg _ hz.1.le
    split <;> linarith only [hz.2.1,hz.2.2]

inductive Family where
  | unit
  | edge
  | gram
  | cap

def weight3 (a b c : ℝ) : Family → ℝ
  | .unit => 1
  | .edge => 1-a^2
  | .gram => delta a b c
  | .cap => 283449/500000-a

theorem wt_pos {x : Config} (h : physical x Face725) (i j k : Vertex) (hne : i ≠ j)
    (f : Family) : 0 ≤ weight3 (D x i j) (D x i k) (D x j k) f := by
  cases f with
  | unit => exact zero_le_one
  | edge =>
    obtain ⟨l,u⟩ := Thomson.dot_bounds (h.1 i) (h.1 j)
    have e := mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l)
    unfold weight3 D
    linarith only [e]
  | gram =>
    have g := gram_bounds h.1 i j k
    unfold shifted at g
    unfold weight3 delta D
    linarith only [g]
  | cap =>
    unfold weight3
    linarith only [dcap h hne]

abbrev Basis := ℝ → ℝ → ℝ → ℕ → ℝ
def term3 (x : Config) (i j k : Vertex) (f : Family) (v : Basis) : Kernel :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k then
    oneline (weight3 (D x i j) (D x i k) (D x j k) f)
      (v (D x i j) (D x i k) (D x j k)) else closedZero
def sos3 (x : Config) (f : Family) (v : Basis) : Kernel :=
  avg 990 (collect 11 fun i => collect 11 fun j => collect 11 fun k =>
    term3 x (ix i) (ix j) (ix k) f v)

theorem sos_pos {x : Config} (h : physical x Face725) (f : Family) (v : Basis) :
    Columns (sos3 x f v) := by
  unfold sos3
  refine Columns.times (by norm_num : (0:ℝ) ≤ 1/990) (at11 _ ?_)
  intro i
  refine at11 _ ?_
  intro j
  refine at11 _ ?_
  intro k
  unfold term3
  split
  next g => exact (Columns.vec _).times (wt_pos h _ _ _ g.1 f)
  · exact no_cols

def contraction (b : GlobalGram.Block) (k : Kernel) :=
  priceTrace (Svec.phys (GlobalGram.A b))
    (fun _ => ((Int.ofNat b.reserve : ℤ) : ℝ) / Svec.Q) k
theorem trace_ok {b : GlobalGram.Block} (hc : GlobalGram.check b = true)
    (K : Kernel) (hk : Columns K) : 0 ≤ contraction b K :=
  trace_sound _ _ (GlobalGram.sound b hc) K hk

end
end Thomson.Graph18.Joined.CorridorQ.Physical725
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.trace_ok
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.sos_pos
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.chord_pos
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.bv_pos

/- section from PackGlobal725.lean -/

/- The 20 indexed matrices use their real contraction at one physical
   configuration. All chord signs, triple supports and BV degrees are
   functions of the slot, rather than free hypotheses. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725
open Thomson.DelaunayHandoff ThreePhysicalGraphs Thomson.Label725
open GlobalGram Finset
set_option maxHeartbeats 4400000
set_option maxRecDepth 24000
set_option Elab.async true
noncomputable section
namespace Global

def cheb (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | m+2 => 2*t*cheb t (m+1) - cheb t m
def fam (i : ℕ) : Family :=
  if i < 5 then .unit else if i < 7 then .edge else if i < 18 then .gram else .cap
def actual (p : Config) (i : ℕ) (v : Basis) : Kernel :=
  if i < 2 then chord p (decide (i=0)) cheb
  else if 7 ≤ i ∧ i < 15 then Bv p (i-7)
  else sos3 p (fam i) v
theorem col {p : Config} (hx : physical p Face725) (i : ℕ) (v : Basis) :
    Columns (actual p i v) := by
  unfold actual
  split
  · exact chord_pos hx _ _
  · split
    · exact bv_pos hx _
    · exact sos_pos hx _ _

def sum (c : Bundle) (L : ℕ → Kernel) (w : ℕ → ℝ) :=
  ∑ j : Fin c.blocks.length, w j.val * contraction c.blocks[j] (L j.val)
theorem valid (c : Bundle) (L : ℕ → Kernel) (w : ℕ → ℝ)
    (hl : ∀ j, Columns (L j)) (hw : ∀ j, 0 ≤ w j) :
    0 ≤ sum c L w := by
  refine Finset.sum_nonneg fun j _ => mul_nonneg (hw _) ?_
  exact trace_ok (List.all_eq_true.mp c.checked _ (List.getElem_mem j.isLt)) _ (hl _)

theorem numbers (i : ℕ) (hi : i < 402) :
    ∃ c ∈ ledger, c.id = i ∧ c.blocks.map Block.n = widths := by
  have m : i ∈ ledger.map Bundle.id := by
    rw [all_prices.1]
    exact List.mem_range.mpr hi
  obtain ⟨c,hc,he⟩ := List.mem_map.mp m
  exact ⟨c,hc,he,(all_prices.2 c hc).1⟩
theorem price20 (i : ℕ) (hi : i < 402) :
    ∃ c ∈ ledger, c.id = i ∧ c.blocks.length = 20 ∧
    ∀ p : Config, physical p Face725 → ∀ (v : ℕ → Basis) (w : ℕ → ℝ), (∀ j, 0 ≤ w j) →
      0 ≤ sum c (fun j => actual p j (v j)) w := by
  obtain ⟨c,hc,hi',hn⟩ := numbers i hi
  have h := congrArg List.length hn
  rw [List.length_map,GlobalGram.counts.1] at h
  exact ⟨c,hc,hi',h,fun _ hx v w hw => valid c _ w (fun j => col hx j (v j)) hw⟩

open Normals
inductive Extra where
  | bound (l h t : ℝ) (b : Bool) (inside : l ≤ t ∧ t ≤ h)
  | empty (k : Fin 18) (i : Fin 11) (s : ℝ) (sign : -1 ≤ s ∧ s ≤ 1)
def Extra.view (p : Config) (n : ℕ → Dir) : Extra → Kernel
  | .bound l h t b _ => hankel l h t b
  | .empty k i s _ => supportK (dot (n k.val) (p i)) (ht p n k.val) s

theorem extra_price (c : Bundle) (_ : c ∈ extras)
    {p : Config} (hx : physical p Face725) {n : ℕ → Dir} (hn : fit p n)
    (v : ℕ → Extra) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) :
    0 ≤ sum c (fun j => (v j).view p n) w := by
  refine valid c _ _ ?_ hw
  intro j
  cases v j with
  | bound _ _ _ b h => exact hankel_good h b
  | empty k i s hs => exact empty_good hx hn k.val k.isLt i hs
end Global
end
end Thomson.Graph18.Joined.CorridorQ.Physical725
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Global.price20
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Global.extra_price

/- section from Combine725.lean -/

/- A physical pricing interface. This theorem is not a proof of a row
   until the coefficient comparisons in 'Line' and 'Cold' are instantiated. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725
open Thomson.DelaunayHandoff ThreePhysicalGraphs Thomson.Label725
open Thomson.Price725 Input725
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 28000
set_option Elab.async true

/-- The same choice of price index in the local, global and Schur ledgers. -/
structure Tables (i : ℕ) where
  e : G725Local.Entry
  he : e ∈ G725Local.entries
  ie : e.idx = i
  block : GlobalGram.Bundle
  hb : block ∈ GlobalGram.ledger
  ib : block.id = i
  width : block.blocks.map GlobalGram.Block.n = GlobalGram.widths
  soc : ExactSoc.Record
  hr : soc ∈ ExactSoc.rows
  ir : soc.idx = i

theorem atPrice (i : ℕ) (hi : i < 402) (e : G725Local.Entry) (he : e ∈ G725Local.entries)
    (ei : e.idx = i) : Nonempty (Tables i) := by
  obtain ⟨c,hc,ic,hn⟩ := Global.numbers i hi
  have w : i ∈ ExactSoc.rows.map ExactSoc.Record.idx := by
    rw [ExactSoc.all402.1]
    exact List.mem_range.mpr hi
  obtain ⟨r,hr,ir⟩ := List.mem_map.mp w
  exact ⟨⟨e,he,ei,c,hc,ic,hn,r,hr,ir⟩⟩

structure ExtraPart (i : ℕ) where
  item : GlobalGram.Bundle
  included : item ∈ GlobalGram.extras
  eq : item.id = i
  basis : ℕ → Global.Extra
  w : ℕ → ℝ
  pos : ∀ j, 0 ≤ w j

def ExtraPart.cost {i : ℕ} (x : Config) (n : ℕ → Dir) (ex : ExtraPart i) : ℝ :=
  Global.sum ex.item (fun j => (ex.basis j).view x n) ex.w

/-- The global scalar, its local and triple polynomials and the harmonic
    traces must all be evaluated on x. There is no assertion here that
    the stored COLD68 coefficient identity has already been ported. -/
structure Cold (r : ExactSoc.Record) (x : Config) where
  K : ExactSoc.Witness
  base : ℝ
  polynomials : ℝ
  cols : ∀ t ∈ r.ch, Columns (K t)
  known : base + (r.ch.map fun t => ExactSoc.schurTrace t (K t)).sum ≤ energy x - polynomials

structure Scheme {i : ℕ} (t : Tables i) (x : Config) where
  locals : Account t.e
  aux : List (ExtraPart i)
  v : ℕ → Basis
  weights : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ weights j
  cold : Cold t.soc x
  scale : ℝ
  hs : 0 ≤ scale

/-- All 17 signed channel coefficients and their common p were stored
    at twice the literal pencil normalization (see auditGlobal725.py).
    Divide the *whole* expression once. -/
def single (r : ExactSoc.Record) (E c : ℝ) (K : ExactSoc.Witness) : ℝ :=
  ExactSoc.lower r E c K / 2

def rest (d : Packet) (x : Config) (n : ℕ → Dir)
    {i : ℕ} {t : Tables i} (s : Scheme t x) : ℝ :=
    accounted d x n s.locals +
    (s.aux.map (ExtraPart.cost x n)).sum +
    Global.sum t.block (fun j => Global.actual x j (s.v j)) s.weights +
    s.scale * single t.soc (energy x - s.cold.polynomials) s.cold.base s.cold.K

theorem value_ok {d : Packet} {x : Config} {n : ℕ → Dir} (hx : physical x Face725)
    (hd : Supports x d.domain) (hn : fit x n) (he : energy x ≤ comparisonU)
    {i : ℕ} {t : Tables i} (s : Scheme t x) : 0 ≤ rest d x n s := by
  have loc := all_local hx hn hd he t.he s.locals
  have aux : 0 ≤ (s.aux.map (ExtraPart.cost x n)).sum := by
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨v,_,eq⟩ := List.mem_map.mp hy
    rw [←eq]
    exact Global.extra_price v.item v.included hx hn v.basis v.w v.pos
  have glo := Global.valid t.block (fun j => Global.actual x j (s.v j)) s.weights
    (fun j => Global.col hx j _) s.nonneg
  have soc := ExactSoc.combined t.hr s.cold.cols s.cold.known
  exact add_nonneg (add_nonneg (add_nonneg loc aux) glo) (mul_nonneg s.hs (div_nonneg soc (by norm_num : (0:ℝ) ≤ 2)))

/-- An open coefficient obligation for one signed objective. The proof must
    charge all residuals and identify the polynomials on the registered box. -/
def Line (d : Packet) (i : ℕ) :=
  ∀ (b : Bill.RowCost), Bill.costs[i]? = some b → ∀ t : Tables i,
    ∀ x : Config, physical x Face725 → energy x ≤ comparisonU →
    Supports x d.domain → ∀ n, fit x n → ∃ s : Scheme t x,
      (Bill.net b : ℝ) + rest d x n s ≤ b.den * ((Thomson.Price725.unit : ℝ)*signed (atEntry i) x)

theorem realPrices (k : ℕ) (hk : k < 76)
    (h : ∀ i ∈ (source k).rows, Line (source k) i) : RealPrices (source k) := by
  refine lift ?_ (validRows k hk)
  intro x hx he hd i hi b hb e he' ei _
  obtain ⟨n,hn⟩ := choose_normals hx
  obtain ⟨t⟩ := atPrice i (validRows k hk i hi) e he' ei
  obtain ⟨s,l⟩ := h i hi b hb t x hx he hd n hn
  exact (le_add_of_nonneg_right (value_ok hx hd hn he s)).trans l

theorem compare (h : ∀ k < 76, ∀ i ∈ (source k).rows, Line (source k) i)
    (p : Config) (hp : Registered.Cell 725 p) : comparisonU < energy p :=
  Input725.energy725_if (fun k hk => realPrices k hk (h k hk)) hp
end
end Thomson.Graph18.Joined.CorridorQ.Physical725
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.atPrice
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.value_ok
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.realPrices
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.compare
