import GraphStarCurrency
import GraphStarLoop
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
structure Line where
  localRows : List Arm := []
  muRows : List Arm := []
  triRows : List Arm := []

inductive Order where
  | invoice (v : ℤ) (d : ℕ)
  | normalize (v : ℤ) (d : ℕ)
  | convert (v : ℤ) (d : ℕ) (k : Fin 17)
  | pair (v : ℤ) (d : ℕ) (k : Fin 7)
  | triple (v : ℤ) (d a b c : ℕ)

def bill : Order → Line
  | .invoice v d => { localRows := [one v d], triRows := [one (-v) d] }
  | .normalize v d => { muRows := [joint v d], triRows := [one (-(v*Average.A)) d] }
  | .convert v d k => { muRows := polar v d k, triRows := [one (-v) d k] }
  | .pair v d k => { localRows := [Average.sendTie k v d], muRows := [one (-v) d k] }
  | .triple v d a b c =>
    if a+b+c ≤ 16 then { localRows := [Project.payoff v d a b c],
                          triRows := [Project.rebate (-v) d a b c] } else {}

def joined (xs : List Order) : Line :=
  ⟨xs.flatMap (fun i => (bill i).localRows), xs.flatMap (fun i => (bill i).muRows),
    xs.flatMap (fun i => (bill i).triRows)⟩
def tally (p : Config) (x : ℕ → ℝ) (l : Line) :=
  Collection.total x l.localRows + Collection.total (Average.μ p) l.muRows +
    Collection.total (Four.sample p) l.triRows

theorem settle {p : Config} (hp : physical p Face725) {s : Scale} {n : ℕ → Dir}
    (hx : rooted p (applySlot (routed s) p n)) (i : Order) :
    tally p (applySlot (routed s) p n) (bill i) = 0 := by
  have id : applySlot (routed s) p n 0 = 1 := rfl
  cases i with
  | invoice v d =>
    simp only [bill,tally,Collection.total,one_eq,id,origin,valQ,Int.cast_neg]
    ring
  | normalize v d =>
    simp only [bill,tally,Collection.total,joint_eq hp,one_eq,origin,valQ,Int.cast_neg]
    ring
  | convert v d k =>
    simp only [bill,tally,Collection.total,polar_eq hp v d k (by omega),one_eq,valQ,Int.cast_neg]
    ring
  | pair v d k =>
    simp only [bill,tally,Collection.total,Average.tiePrice hp hx id k (by omega),
       one_eq,valQ,Int.cast_neg]
    ring
  | triple v d a b c =>
    rw [bill]
    split
    · next h =>
      simp only [tally,Collection.total,Project.equivalent s p n a b c h]
      simp only [Thomson.Radix.Collection.price,Project.rebate,scaleRead,Int.cast_neg]
      ring
    · simp [tally,Collection.total]

theorem balance {p : Config} (hp : physical p Face725) {s : Scale} {n : ℕ → Dir}
    (hx : rooted p (applySlot (routed s) p n)) (xs : List Order) :
    tally p (applySlot (routed s) p n) (joined xs) = 0 := by
  induction xs with
  | nil => simp [tally,joined,Collection.total]
  | cons i xs ih =>
    have hi := settle hp hx i
    simp only [tally,joined,List.flatMap_cons,append_prices] at hi ih ⊢
    linarith only [hi,ih]
end Market
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Market.balance
