import Blocks725
import Sign725

/- Correctness of the physical part of a price certificate.  The remaining
   scalar accounts, the angular envelopes and the global inequalities must
   still add up to the signed objective for each packet. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725
open Thomson.DelaunayHandoff ThreePhysicalGraphs Thomson.Price725 Thomson.Label725
open G725Local Input725
set_option Elab.async true
set_option maxHeartbeats 4600000
set_option maxRecDepth 25000
noncomputable section

inductive Scalar where
  | pair (i j : Fin 11) (s : Side)
  | face (k : ℕ) (circ : Bool) (a : ℕ) (s : Side)
  | cap

def value (d : Packet) (x : Configuration 11) : Scalar → ℝ
  | .pair i j s => pairSign d x i j s
  | .face k c a s => faceSign d x k c a s
  | .cap => 40596450508191/1000000000000 - energy x

theorem scalar_ok {d : Packet} {x : Configuration 11} (hx : physical x Face725)
    (hd : Supports x d.domain) (he : energy x ≤ comparisonU) (t : Scalar) :
    0 ≤ value d x t := by
  cases t with
  | pair i j s => exact pairSign_nonneg hx hd _ _ _
  | face k c a s => exact faceSign_nonneg hx hd _ _ _ _
  | cap =>
    apply sub_nonneg.mpr
    exact he.trans (by norm_num [comparisonU])

structure Account (e : G725Local.Entry) where
  weights : Fin e.codes.length → ℝ
  nn : ∀ i, 0 ≤ weights i
  scalars : List (Scalar × {x : ℝ // 0 ≤ x})

def accounted (d : Packet) (x : Configuration 11) (n : ℕ → Dir)
    {e : G725Local.Entry} (a : Account e) : ℝ :=
  (∑ i, a.weights i * part e (model d x n) i) +
    (a.scalars.map (fun w => w.2.val * value d x w.1)).sum

theorem all_local {d : Packet} {x : Configuration 11} {n : ℕ → Dir}
    (hx : physical x Face725) (hn : fit x n) (hd : Supports x d.domain)
    (he : energy x ≤ comparisonU) {e : G725Local.Entry} (he' : e ∈ G725Local.entries)
    (a : Account e) : 0 ≤ accounted d x n a := by
  have m := model_inside hx hn hd
  refine add_nonneg (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (a.nn i) (each_part he' m i))) ?_
  apply List.sum_nonneg
  intro t ht
  obtain ⟨w,hw,h⟩ := List.mem_map.mp ht
  rw [← h]
  exact mul_nonneg w.2.property (scalar_ok hx hd he w.1)

theorem sites_priced {d : Packet} {x : Configuration 11} (hx : physical x Face725)
    (hd : Supports x d.domain) (he : energy x ≤ comparisonU) :
    ∃ n : ℕ → Dir, fit x n ∧ ∀ e ∈ G725Local.entries,
      ∀ a : Account e, 0 ≤ accounted d x n a := by
  obtain ⟨n,hn⟩ := choose_normals hx
  exact ⟨n,hn,fun _ ht a => all_local hx hn hd he ht a⟩

/-- Obligation for an individual price. The local trace, scalar signs and
their mixture use one common physical configuration and one set of normals. -/
def AccountedRow (d : Packet) (i : ℕ) : Prop :=
  ∀ b, Bill.costs[i]? = some b → ∀ e ∈ G725Local.entries, e.idx = i →
    ∃ a : Account e, ∀ x : Configuration 11, physical x Face725 → energy x ≤ comparisonU →
    Supports x d.domain → ∀ n, fit x n →
       (Bill.net b : ℝ) + accounted d x n a ≤
         b.den * ((Thomson.Price725.unit : ℝ) * signed (atEntry i) x)

theorem reduce_rows (k : ℕ) (h : ∀ i ∈ (source k).rows, AccountedRow (source k) i) :
    OnDomain (source k) := by
  intro x hx he hd i hi b hb e ht hidx _
  obtain ⟨n,hn,c⟩ := sites_priced hx hd he
  obtain ⟨a,ha⟩ := h i hi b hb e ht hidx
  exact le_trans (le_add_of_nonneg_right (c e ht a)) (ha x hx he hd n hn)

theorem prices_of_balance
    (paid : ∀ k < 76, ∀ i ∈ (source k).rows, AccountedRow (source k) i) :
    Priced source := repriced fun k hk => reduce_rows k (paid k hk)

theorem graph_of_balance
    (paid : ∀ k < 76, ∀ i ∈ (source k).rows, AccountedRow (source k) i)
    (p : Configuration 11) (hp : Registered.Cell 725 p) : comparisonU < energy p :=
  Input725.energy725_if (prices_of_balance paid) hp
end
end Thomson.Graph18.Joined.CorridorQ.Physical725
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.sites_priced
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.prices_of_balance
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.graph_of_balance
