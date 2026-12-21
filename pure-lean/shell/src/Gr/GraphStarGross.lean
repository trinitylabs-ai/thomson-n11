import GraphStarCurrency
import GraphStarPanels
import GraphStarRecovery
import GraphStarSettlement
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

namespace Market
open Thomson.R731.Sq.Cold725

def billM {i : ℕ} (t : Tables i) (a b : ℕ) :=
  let v : ℤ := a * (t.soc.p:ℤ)
  let d := 2*b*t.soc.d
  one (v*55) d :: (chord (-v) d chA ++ Foreign.book t Foreign.forPairs)

def billT {i : ℕ} (t : Tables i) (a b : ℕ) :=
  let v : ℤ := a * (t.soc.p:ℤ)
  let d := 2*b*t.soc.d
  baseRow (-v) d :: pay (-v) d localT ::
    (payAll a (2*b) (Project.pack t.soc) ++ Foreign.book t Foreign.forThree)

private theorem arith (A B P D E H U K Y M T R : ℝ)
    (h : 2*R = P/D*(E-U) + H - P/D*K - P/D*Y) (hn : 0 ≤ M+T) :
    A/B*R ≤
      A*P*55/(2*B*D) * (E/55) + (-(A*P)/(2*B*D)*Y + M) +
       (-(A*P)/(2*B*D)*U + (-(A*P)/(2*B*D)*K + (A/(2*B)*H + T))) := by
  have hx : A/B*R = A/(2*B)*(P/D*(E-U) + H - P/D*K - P/D*Y) := by
    rw [← h]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hx]
  apply le_of_sub_nonneg
  convert hn using 1
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem gross {p : Config} (hp : physical p Face725) {i : ℕ} (t : Tables i) (a b : ℕ) :
    ((a:ℝ)/b)*Star.rawPrice p t.soc (unmarked p) ≤
      Collection.total (Average.μ p) (billM t a b) +
      Collection.total (Four.sample p) (billT t a b) := by
  simp only [billM,billT,Collection.total,one_eq,append_prices,chord_eq hp,base_eq,single,
    paySum,Project.quoteEq hp.1,valQ]
  have h : Average.μ p 0 = energy p / 55 := by
    rw [← Average.energy_identity,mul_div_cancel_left₀ _ (by norm_num : (55:ℝ) ≠ 0)]
  rw [h]
  push_cast
  exact arith _ _ _ _ _ _ _ _ _ _ _ _ (split_quote p t.soc) (Foreign.both hp t)
end Market
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Market.gross
