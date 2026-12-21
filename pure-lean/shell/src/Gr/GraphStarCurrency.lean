import GraphStarPivot
import GraphStarRates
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
open Thomson.Radix.Four
open Thomson.PairModel

def pay (v : ℤ) (d : ℕ) (a : Arm) : Arm := (d*a.1,scaleVec v a.2)
def payAll (v : ℤ) (d : ℕ) (as : List Arm) := as.map (pay v d)
def valQ (v : ℤ) (d : ℕ) : ℝ := (v:ℝ)/d

theorem single (x : ℕ → ℝ) (v : ℤ) (d : ℕ) (a : Arm) :
    Thomson.Radix.Collection.price x (pay v d a) =
    valQ v d * Thomson.Radix.Collection.price x a := by
  simp only [pay,Thomson.Radix.Collection.price,scaleRead,Nat.cast_mul,valQ,div_mul_div_comm]
theorem paySum (x : ℕ → ℝ) (v : ℤ) (d : ℕ) (as : List Arm) :
    Collection.total x (payAll v d as) = valQ v d * Collection.total x as := by
  unfold payAll
  induction as with
  | nil => simp [Collection.total]
  | cons a as ih => rw [List.map_cons,Collection.total,single,ih,Collection.total,mul_add]

def one (v : ℤ) (d : ℕ) (i : ℕ := 0) : Arm := (d,[(i,v)])
theorem one_eq (x : ℕ → ℝ) (v : ℤ) (d i : ℕ) :
    Thomson.Radix.Collection.price x (one v d i) = valQ v d * x i := by
  simp only [Thomson.Radix.Collection.price,one,Thomson.Radix.value,valQ,add_zero,div_mul_eq_mul_div]

theorem origin (p : Config) : Four.sample p 0 = 1 := by
  have h := Mixed.arg_one p
  rw [Mixed.arg_pair _ (by decide) (by decide)] at h
  exact h

def chord (v : ℤ) (d : ℕ) (q : Arm) := payAll v (d*q.1) (Average.pulled q.2)
theorem chord_eq {p : Config} (hp : physical p Face725) (v : ℤ) (d : ℕ) (q : Arm) :
    Collection.total (Average.μ p) (chord v d q) =
      valQ v d * Thomson.Radix.Collection.price (nu p) q := by
  rw [chord,paySum,Average.pull_eval hp]
  simp only [valQ,Thomson.Radix.Collection.price,div_mul_div_comm,Nat.cast_mul]
  ring

def polar (v : ℤ) (d i : ℕ) := chord v d (8^i, Mixed.polar i)
theorem polar_eq {p : Config} (hp : physical p Face725) (v : ℤ) (d i : ℕ) (h : i ≤ 16) :
    Collection.total (Average.μ p) (polar v d i) =
      valQ v d * Four.sample p i := by
  rw [polar,chord_eq hp]
  unfold Thomson.Radix.Collection.price
  dsimp only
  rw [Mixed.polar_nu hp.1 hp.2.1 i h, Nat.cast_pow,Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (by norm_num : (8:ℝ)^i ≠ 0)]
  simp only [Four.sample,tr24, show i/325=0 by omega, show i/25%13=0 by omega,
    show i%25=i by omega]

def baseRow (v : ℤ) (d : ℕ) := one (v*5713352654365701) (d*140737488355328)
theorem base_eq (p : Config) (v : ℤ) (d : ℕ) :
    Thomson.Radix.Collection.price (Four.sample p) (baseRow v d) =
      valQ v d * Star.baseline := by
  simp only [baseRow,one_eq,origin,mul_one,Star.baseline,valQ,div_mul_div_comm]
  push_cast
  rfl

def joint (v : ℤ) (d : ℕ) : Arm :=
  (d,[(0,v*Average.C),(1,v*Average.B)])
theorem joint_eq {p : Config} (hp : physical p Face725) (v : ℤ) (d : ℕ) :
    Thomson.Radix.Collection.price (Average.μ p) (joint v d) =
      valQ (v*Average.A) d := by
  simp only [joint,Thomson.Radix.Collection.price,Thomson.Radix.value,valQ,Int.cast_mul,add_zero]
  rw [← Average.pivot hp]
  ring
end Market
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Market.polar_eq
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Market.joint_eq
