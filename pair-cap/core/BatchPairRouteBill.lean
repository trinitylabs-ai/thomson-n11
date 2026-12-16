import PairModelRouteInvoice
import BatchPairRoute
import PairModelRouteBill

-- Begin PairModelRouteInvoiceSound.lean
namespace Thomson.DigitRoute.Compact
open Thomson.Radix Thomson.Radix.Sieve
noncomputable section
set_option maxHeartbeats 1300000

theorem paid_lift {h : Atlas} {w : ℕ} {s : Settings} {v : Triplet} {x r : Triple} {n : ℕ}
    (hs : Layout h w s v x) (ht : Invoice w s v x n r) :
    Lift h w (s.d+s.d) (n * (s.n*2^s.a)^2) (matchArm h r) := by
  induction ht with
  | part data pay =>
    exact collected ⟨hs.fields,hs.safe,hs.aa,hs.bb,hs.cc,hs.a,hs.b,hs.c,hs.keys⟩ hs.shift pay
  | merge _ _ hp hi hj =>
    rw [Nat.add_mul]
    apply lift_merge hi hj
    intro f hf
    rcases hf with rfl|rfl|rfl
    · have he := hp.a
      rw [frame_eq,hs.aa] at he
      rw [ay,ay,ay,← he]
      exact (Int.mod_modEq _ _).symm
    · have he := hp.b
      rw [frame_eq,hs.bb] at he
      simp only [by' hs.fields,← he]
      exact (Int.mod_modEq _ _).symm
    · have he := hp.c
      rw [frame_eq,hs.cc] at he
      simp only [cy hs.fields,← he]
      exact (Int.mod_modEq _ _).symm

end
end Thomson.DigitRoute.Compact
#print axioms Thomson.DigitRoute.Compact.paid_lift

-- Begin PairModelRouteBillSound.lean

namespace Thomson.DigitRoute
open Thomson.Radix Thomson.Radix.Sieve Thomson.Radix.Ideal
open Thomson.PairEdge Thomson.PairModel
noncomputable section
set_option maxHeartbeats 2000000

theorem slice_eq (w : ℕ) (p : Plane) (u : Poly) :
    sliceScore w p u = raw p (2^w) u := by
  induction u with
  | nil => rfl
  | cons t u ih =>
    obtain ⟨x,c⟩ := t
    simp only [sliceScore,List.map_cons,List.sum_cons] at ih ⊢
    have hs (m : ℕ) : Int.shiftLeft c m = c * 2^m := Int.shiftLeft_eq c m
    rw [ih,raw,hs,Nat.cast_pow,Nat.cast_ofNat,pow_mul]

theorem pay_eq {s : Sieve.Job} {p : Plane} {a b c r : ℤ}
    (h : pay s p a b c = r % cycleSize p s) :
    a + raw p (2^s.w) edge*b + raw p (2^s.w) triangle*c ≡ r [ZMOD modulus p (2^s.w)] := by
  rw [pay,slice_eq,slice_eq,cycle] at h
  exact h

theorem receipt {s : Sieve.Job} {h : Atlas} {a b c r : Triple}
    {x : Sheet} {y : Collection.Arm} {q : ℤ} {d ma mb mc da db dc : ℕ}
    (hh : approved h = true) (hd : Distinct h)
    (hq : 0 < h.a.q ∧ 0 < h.b.q ∧ 0 < h.c.q)
    (hs : da ≤ 16 ∧ db ≤ 14 ∧ dc ≤ 13)
    (ha : Lift h s.w da ma (matchArm h a)) (hb : Lift h s.w db mb (matchArm h b))
    (hc : Lift h s.w dc mc (matchArm h c))
    (hx : Index s h x r q) (ht : Take s h a b c r)
    (hy : Check s x.length d ma mb mc y.2 q)
    {p : Config} (hu : OnUnitSphere p) (e : Edge) :
    0 ≤ Collection.price (Collection.B6.DX p e) y := by
  have hk : ∀ f, Member h f → 0 < f.q ∧ ∃ z : ℤ, Amount f s x z ∧
      matchArm h a f + raw f (2^s.w) edge * matchArm h b f +
      raw f (2^s.w) triangle * matchArm h c f ≡ z [ZMOD modulus f (2^s.w)] := by
    intro f hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨hq.1,_,hx.a,?_⟩
      rw [ay,ay,ay]
      exact pay_eq ht.aok
    · refine ⟨hq.2.1,_,hx.b,?_⟩
      simp only [by' hd]
      exact pay_eq ht.bok
    · refine ⟨hq.2.2,_,hx.c,?_⟩
      simp only [cy hd]
      exact pay_eq ht.cok
  have money := hy.money
  have code_ok := hy.total
  rw [fee_eq] at code_ok
  exact local4 hh hy.wide hy.base ha hb hc hs hy.positive hx.good money hk hy.cheap code_ok hu e

end
end Thomson.DigitRoute
#print axioms Thomson.DigitRoute.receipt
