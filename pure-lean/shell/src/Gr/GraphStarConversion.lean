import GraphStarBalances
import GraphStarWords

-- begin GraphStarConvert
section
/- Exact zero identities for converting t, t², t³ and t⁴ to the Laurent
   chord coordinates. An arbitrary signed numerator may multiply each
   identity. A bad choice cannot invalidate the bound, it only increases
   the residual. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 4300000
set_option Elab.async false

def univar (i j : Vertex) (k : ℕ) : ℕ := key (List.replicate k (pairCode i j))

theorem univar_eval (s : Scale) (p : Config) (n : ℕ → Dir) (i j : Vertex) (k : ℕ) :
    applySlot (routed s) p n (univar i j k) = dot (p i) (p j) ^ k := by
  rw [univar,read_key,wordValue,List.map_replicate,atPair,List.prod_replicate]

def convertV (i j : Vertex) (a b c d : ℤ) : Vec :=
  [(0,-16*(a+b+c+d)),
   (pairSlot i j 3,8*(a+2*b+3*c+4*d)),(pairSlot i j 5,-4*(b+3*c+6*d)),
   (pairSlot i j 7,2*(c+4*d)),(pairSlot i j 9,-d),
   (univar i j 1,16*a),(univar i j 2,16*b),(univar i j 3,16*c),(univar i j 4,16*d)]

theorem val_rel {p : Config} {n : ℕ → Dir} {s : Scale} (hp : physical p Face725)
    (hx : rooted p (applySlot (routed s) p n)) (i j : Vertex) (h : i < j)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) :
    applySlot (routed s) p n (pairSlot i j (2*k+1)) = (2-2*dot (p i) (p j))^k := by
  rw [hx i j h _ (by omega) (by omega),pow_succ,mul_div_cancel_right₀ _ (normalized hp h.ne).1.ne',
    pow_mul,W,Real.sq_sqrt (sqDistance_nonneg _ _),sqDistance_eq_two_sub_dot (hp.1 _) (hp.1 _)]

theorem convert_zero {p : Config} {n : ℕ → Dir} {s : Scale} (hp : physical p Face725)
    (hx : rooted p (applySlot (routed s) p n)) (i j : Vertex) (h : i < j)
    (a b c d : ℤ) :
    Radix.value (applySlot (routed s) p n) (convertV i j a b c d) = 0 := by
  have h1 := val_rel hp hx i j h 1 (by decide) (by decide)
  have h2 := val_rel hp hx i j h 2 (by decide) (by decide)
  have h3 := val_rel hp hx i j h 3 (by decide) (by decide)
  have h4 := val_rel hp hx i j h 4 (by decide) (by decide)
  norm_num only [Nat.reduceMul,Nat.reduceAdd] at h1 h2 h3 h4
  simp only [convertV,Radix.value,h1,h2,h3,h4,univar_eval,
    show applySlot (routed s) p n 0 = 1 from rfl]
  push_cast
  ring

structure Conversion where
  i : Vertex
  j : Vertex
  ordered : i < j
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  den : ℕ

def Conversion.arm (u : Conversion) : Arm := (u.den,convertV u.i u.j u.a u.b u.c u.d)

theorem free_transfers {p : Config} {n : ℕ → Dir} {s : Scale} (hp : physical p Face725)
    (hx : rooted p (applySlot (routed s) p n)) (cs : List Conversion) :
    Collection.total (applySlot (routed s) p n) (cs.map Conversion.arm) = 0 := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rw [List.map_cons,Collection.total,ih,Conversion.arm,Thomson.Radix.Collection.price,
      convert_zero hp hx _ _ a.ordered,zero_div,zero_add]
end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.free_transfers
end
