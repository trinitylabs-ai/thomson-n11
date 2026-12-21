import Proof725
import GroupPrice725
import Scalar725
/- Last implication shared by the three objectives. The entry point below
   still requires an evaluation of the actual model. In particular an
   equality of dot windows does not supply an energy identity. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice
open Thomson.DelaunayHandoff ThreePhysicalGraphs Input725
open Thomson.Price725
open Thomson.Price725.Scalar
set_option Elab.async true
set_option maxRecDepth 25000
set_option maxHeartbeats 5400000
noncomputable section

theorem floor (r : Thomson.Price725.Row) (w : Coef) (ok : valid w r = true)
    (e : ℝ) (he : (r.ps.sum:ℝ) ≤ e) :
    (limit r:ℝ) < (head w:ℝ)/(den w:ℝ) + e := by
  unfold valid at ok
  obtain ⟨_,_,_,hd,_,_,_,_,hm⟩ := of_decide_eq_true ok
  have h : (den w:ℝ)*(limit r:ℝ) < (head w:ℝ) + (den w:ℝ)*(r.ps.sum:ℝ) :=
    by exact_mod_cast hm
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by exact_mod_cast hd : 0 < (den w:ℝ))]
  linarith only [h,mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ (den w:ℝ) by exact_mod_cast hd.le)]

theorem yield_price {x : Config} (he : energy x ≤ comparisonU) (r : Thomson.Price725.Row)
    (h : (limit r:ℝ) < (Thomson.Price725.unit:ℝ)*objective r x) :
    (payment r:ℝ) ≤ (Thomson.Price725.unit:ℝ)*objective r x := by
  by_cases hz : r.role = 0
  · exfalso
    norm_num [limit,hz,objective,Thomson.Price725.unit,upper,comparisonU] at he h
    linarith only [h,he]
  by_cases hf : r.role = 1
  · exfalso
    simp [limit,hz,hf,objective] at h
  simpa only [limit,if_neg hz,if_neg hf] using h.le

/-- Exactly the remaining bound in integer price units. A future proof must
    give the physical vector of each kernel, and derive the inequality from
    the angular, local, and backbone coefficient comparisons. No numerical
    certificate file or Boolean flag is a premise. -/
def Balance (k i : ℕ) :=
  ∀ (r : Array725.Line), r ∈ Array725.data → r.k = k → r.i = i →
  ∀ (w : Coef), table[i]? = some w → ∀ t : Tables i,
  ∀ p : Config, physical p Face725 → energy p ≤ comparisonU →
    Supports p (source k).domain → ∀ n, fit p n → ∃ s : Scheme t p,
    (head w:ℝ)/(den w:ℝ) + ChordPrice.paid p (source k).domain r.ps +
      rest (source k) p n s ≤ (Thomson.Price725.unit:ℝ)*objective (atEntry i) p

theorem onPacket (k : ℕ) (hk : k < 76)
    (bal : ∀ i ∈ (source k).rows, Balance k i) : RealPrices (source k) := by
  intro p hx he hd i hi
  have het := validRows k hk i hi
  have hit : i < Thomson.Price725.records.length := by rw [Thomson.Price725.counts.1];exact het
  obtain ⟨r,hr,rank,pos,cheap⟩ := ChordPrice.every k hk i hi
  obtain ⟨b,hb,ok⟩ := atRow Thomson.Price725.Scalar.all hit
  have ek : valid b (atEntry i) = true := by
    simp only [atEntry,List.getElem?_eq_getElem hit,Option.getD_some]
    exact ok
  have hs : i ∈ G725Local.entries.map G725Local.Entry.idx := by
    rw [G725Local.all402.1];exact List.mem_range.mpr het
  obtain ⟨e,mem,ei⟩ := List.mem_map.mp hs
  obtain ⟨t⟩ := atPrice i het e mem ei
  obtain ⟨n,hn⟩ := choose_normals hx
  obtain ⟨s,h⟩ := bal i hi r hr rank pos b hb t p hx he hd n hn
  have ee := cheap p hx hd
  rw [Thomson.Price725.payment,Int.cast_add] at ee
  have ec := floor _ b ek _ (le_of_add_le_add_left ee)
  have pc := value_ok hx hd hn he s
  exact yield_price he _ (lt_of_lt_of_le ec ((le_add_of_nonneg_right pc).trans h))

theorem allPrices (bal : ∀ k < 76, ∀ i ∈ (source k).rows, Balance k i) :
    Priced source := fun k hk => onPacket k hk (bal k hk)

theorem registered (bal : ∀ k < 76, ∀ i ∈ (source k).rows, Balance k i)
    (p : Config) (hn : Registered.Cell 725 p) : comparisonU < energy p :=
  Input725.energy725_if (allPrices bal) hn

end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.floor
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.onPacket
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.allPrices
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.registered
