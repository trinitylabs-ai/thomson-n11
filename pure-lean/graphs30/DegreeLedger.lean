import JoinedLedger
import JoinedFace

/- Prices specific to a single mesh, payable by eight Legendre sums of
squares. No optimization or rounding assumption occurs here. -/
namespace Thomson.Graph18.Joined.Deg
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Price13 Thomson.Price13.Poly Thomson.Price13.Block
open Real
set_option maxRecDepth 18000
set_option maxHeartbeats 4100000
abbrev Site := Fin 11
structure Data where
  labels : List ℕ
  cols : List (List Column)

def site (d : Data) (i : Site) : ℕ := d.labels.getD i.val 0
def weight (d : Data) (i j : Site) (k : ℕ) : ℤ :=
  totalZ (site d i) (site d j) (d.cols.getD k [])
def quotePair (d : Data) (a b : ℕ) : P :=
  totalP ((List.range 8).map fun k => totalZ a b (d.cols.getD k [])) (List.range 8)
def power (d : Data) (i j : Site) : P :=
  totalP ((List.range 8).map (weight d i j)) (List.range 8)
def diag (d : Data) : ℤ :=
  ((List.finRange 11).map fun i => (power d i i).sum).sum
def win (d : Data) (z : ℤ) : Bool :=
  decide (S * (2*D*40596450508190617 + diag d * 10^15) < z * (2*D*10^15))

noncomputable section
def pair (p : Configuration 11) (d : Data) (i j : Site) :=
  cutPay (power d i j) (dot (p i) (p j))
def kernel (p : Configuration 11) (d : Data) (i j : Site) :=
  val (dot (p i) (p j)) (power d i j)
def strict (f : Site → Site → ℝ) := ∑ i, ∑ j, if i < j then f i j else 0
def off : List (Site × Site) :=
  (List.finRange 11).flatMap fun i => (List.finRange 11).flatMap fun j =>
    if i < j then [(i,j)] else []

theorem fin_sum (f : Site → ℝ) : weigh (List.finRange 11) f = ∑ i, f i :=
  (Fin.sum_univ_def f).symm
theorem strict_off (f : Site → Site → ℝ) : strict f = weigh off (fun ij => f ij.1 ij.2) := by
  rw [off,flat_w,fin_sum,strict]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flat_w,fin_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [h,weigh]

theorem eval (p : Configuration 11) (d : Data) (i j : Site) :
    kernel p d i j = 128 * ∑ k ∈ Finset.range 8,
      (weight d i j k:ℝ)*leg (k+1) (dot (p i) (p j)) := by
  rw [kernel,power,tsVal _ _ _ (fun k h => List.mem_range.mp h)]
  rw [Thomson.CapHigh.lsum_range]
  congr 1

theorem kernel_nonneg {p : Configuration 11} (h : OnUnitSphere p) (d : Data) :
    0 ≤ ∑ i, ∑ j, kernel p d i j := by
  simp only [eval,←Finset.mul_sum]
  apply mul_nonneg (by norm_num)
  conv_rhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun k hk => ?_
  have hl := Finset.mem_range.mp hk
  exact columns_ok (l:=k+1) (by omega) p (Sectors.unit_dot h)
    (site d) (d.cols.getD k [])

theorem symmetric (p : Configuration 11) (d : Data) (i j : Site) :
    kernel p d j i = kernel p d i j := by
  have eq (vs : List Column) : totalZ (site d j) (site d i) vs =
      totalZ (site d i) (site d j) vs := by
    induction vs with
    | nil => rfl
    | cons t l ih =>
      rw [totalZ,totalZ,ih,mul_comm (t.v.getD (site d j) 0)]
  rw [eval,eval,Thomson.dot_comm (p j) (p i)]
  simp only [weight,eq]

theorem full_strict (f : Site → Site → ℝ) (h : ∀ i j, f j i = f i j) :
    (∑ i, ∑ j, f i j) = 2 * strict f + ∑ i, f i i := by
  have split (i j : Site) : f i j =
      (if i < j then f i j else 0) + (if j < i then f j i else 0) +
      (if j = i then f i i else 0) := by
    rcases lt_trichotomy i j with h'|h'|h'
    · simp [h',not_lt.mpr h'.le,h'.ne']
    · subst j; simp
    · simp [h',not_lt.mpr h'.le,h'.ne,h i j]
  have e : (∑ i, ∑ j, f i j) =
      ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f j i else 0) +
      (if j = i then f i i else 0)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => split i j
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at e
  rw [e,strict,two_mul]
  exact congrArg (fun t => ((∑ i, ∑ j, if i < j then f i j else 0) + t) + ∑ i, f i i) Finset.sum_comm

theorem diagonal {p : Configuration 11} (h : OnUnitSphere p) (d : Data) :
    (diag d:ℝ) = ∑ i, kernel p d i i := by
  rw [diag,w_cast,fin_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kernel,Sectors.unit_dot h i]
  generalize power d i i = a
  induction a with
  | nil => simp [val]
  | cons a b ih => simp only [List.sum_cons,Int.cast_add,val,one_mul,ih]

theorem double_charges {p : Configuration 11} (h : OnUnitSphere p) (d : Data) :
    2 * strict (pair p d) = S * (energy p - strict (kernel p d) / D) := by
  simp only [strict,energy,Finset.sum_div,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases lt : i < j
  · simp only [if_pos lt,pair,kernel,cutPay,sqDistance_eq_two_sub_dot (h i) (h j)]
    ring
  · simp [lt]

theorem physical_bound {d : Data} {z : ℤ} {p : Configuration 11} (hp : OnUnitSphere p)
    (hw : win d z = true) (hz : (z:ℝ) ≤ 2 * strict (pair p d)) :
    comparisonU < energy p := by
  have pos := kernel_nonneg hp d
  rw [full_strict _ (symmetric p d),←diagonal hp d] at pos
  rw [double_charges hp d] at hz
  have test : S * (2*D*40596450508190617 + diag d * 10^15) < z * (2*D*10^15) :=
    of_decide_eq_true hw
  have test' : (S:ℝ) * (2*D*40596450508190617 + (diag d:ℝ) * 10^15) < z * (2*(D:ℝ)*10^15) := by
    exact_mod_cast test
  norm_num [S,D,comparisonU] at hz test' ⊢
  linarith only [pos,hz,test']

theorem registered_price {g : ℕ} {fs : List Face} {d : Data} {z : ℤ}
    (link : ∀ t : Fin 1249, t.val = g → fs = faces t)
    (hw : win d z = true) (local_pay : ∀ p, physical p fs → (z:ℝ) ≤ 2 * strict (pair p d))
    (x : Configuration 11) (hc : Registered.Cell g x) : comparisonU < energy x := by
  obtain ⟨t,ht,σ,hp⟩ := hc
  rw [←link t ht] at hp
  have h := physical_bound hp.1 hw (local_pay _ hp)
  rwa [energy_reindex] at h
end
end Thomson.Graph18.Joined.Deg
#print axioms Thomson.Graph18.Joined.Deg.registered_price

namespace Thomson.Graph18.Joined.Deg
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Price13 Thomson.Price13.Poly Thomson.Graph18.Fixed
set_option maxHeartbeats 2200000

def limit (far : Bool) : ℤ := if far then -3668187 else 1334526
def hiI (far : Bool) : I := ⟨(nt (-1)).a, (fract (limit far) Poly.den).b⟩
def lineN (far : Bool) (c : ℤ) (w : Tree) : Line := ⟨0,c,-Poly.den,limit far+1,w⟩
def apartSites (fs : List Face) (i j : Site) (far : Bool) : Prop :=
  i ≠ j ∧ j ∉ neighbors fs i ∧ (far = true → ∀ m, m ∈ neighbors fs i → m ∉ neighbors fs j)
instance (fs : List Face) (i j : Site) (far : Bool) : Decidable (apartSites fs i j far) := by
  unfold apartSites
  infer_instance

theorem out {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {i j : Site} {q : P} {c : ℤ} {w : Tree} {far : Bool}
    (chk : checkLine q (hiI far) (lineN far c w) = true)
    (e : apartSites fs i j far) : (c:ℝ) ≤ cutPay q (dot (p i) (p j)) := by
  have hx : (hiI far).ok (dot (p i) (p j)) := by
    have hl := (Thomson.dot_bounds (hp.1 i) (hp.1 j)).1
    have hr : dot (p i) (p j) ≤ (limit far:ℝ)/Poly.den := by
      cases far with
      | false =>
        have h := StarBridge.nonneighbor_dot hp (5667263/10000000) (by norm_num) (by norm_num)
          (Mid.direct hp) i j e.1 e.2.1
        norm_num [limit,Poly.den]
        linarith only [h]
      | true =>
        have h := Mid.apart hp i j e.1 e.2.1 (e.2.2 rfl)
        norm_num [limit,Poly.den]
        linarith only [h]
    have low : ((-1:ℤ):ℝ) ≤ dot (p i) (p j) := by push_cast; exact hl
    exact ⟨(nt_ok (-1)).1.trans (mul_le_mul_of_nonneg_right low (by positivity)),
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans
        (frac_ok (a:=limit far) (b:=Poly.den) (by norm_num [Poly.den])).2⟩
  simpa [lineN] using checkLine_ok hx chk
end Thomson.Graph18.Joined.Deg
#print axioms Thomson.Graph18.Joined.Deg.out
