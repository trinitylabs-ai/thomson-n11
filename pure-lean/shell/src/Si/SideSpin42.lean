import SideSpinInt42
import BatchPrismEnd

namespace Thomson.Prism.Route.Spin42
open Thomson.Radix
noncomputable section
set_option maxHeartbeats 2100000

private theorem signedRow (s : Fin 4) (u : Letter → ℤ) (f : ℕ → Word)
    (p q : ℕ → ℤ) (l : List ℕ)
    (he : ∀ j ∈ l, q j = (-1:ℤ)^bits s (ev (f j) fst) (ev (f j) snd) * p j) :
    evl (alt s u) (l.map fun j => (f j,p j)) = evl u (l.map fun j => (f j,q j)) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have ht := ih (fun k hk => he k (List.mem_cons_of_mem j hk))
    have hr := he j List.mem_cons_self
    unfold evl at ht ⊢
    rw [List.map_cons,List.map_cons,weigh,weigh,ht,weighted,hr]
    simp only [Int.cast_id]
    ring

private theorem coefficientEq {m : Basis} {s : Fin 4} {a x y : ℕ}
    (h : axes m s a = true) (hm : one m a x y = true) (j : ℕ) (hj : j ∈ List.range m.n) :
    Panel.read 64 58 y j = (-1:ℤ)^bits s (ev (key m j) fst) (ev (key m j) snd) *
        Panel.read 64 58 x j := by
  have hr : Panel.read 64 58 y j = orient a j * Panel.read 64 58 x j :=
    eq_of_beq (List.all_eq_true.mp hm j hj)
  have ha : orient a j = (-1:ℤ)^bits s (ev (key m j) fst) (ev (key m j) snd) :=
    eq_of_beq (List.all_eq_true.mp h j hj)
  exact hr.trans (congrArg (fun z => z * Panel.read 64 58 x j) ha)

theorem altBar {m : Basis} {s : Fin 4} {a x y : ℕ}
    (h : axes m s a = true) (hm : one m a x y = true)
    (u : Letter → ℤ) :
    evl (alt s u) (bar m x) = evl u (bar m y) :=
  signedRow s u (key m) (Panel.read 64 58 x) (Panel.read 64 58 y)
    (List.range m.n) (coefficientEq h hm)

theorem altSum {m : Basis} {s : Fin 4} {a : ℕ} {xs ys : List ℕ}
    (h : axes m s a = true) (hm : aligned m a xs ys = true) (u : Letter → ℤ) :
    evl (alt s u) (sqsum (xs.map (bar m))) = evl u (sqsum (ys.map (bar m))) := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [aligned,Bool.and_eq_true] at hm
      change evl _ (mul (bar m x) (bar m x) ++ sqsum (xs.map (bar m))) =
        evl _ (mul (bar m y) (bar m y) ++ sqsum (ys.map (bar m)))
      rw [plus,plus,times_ev,times_ev,altBar h hm.1,ih hm.2]

theorem pay {m : Basis} {s : Fin 4} {i : I} {a : ℕ} {xs ys : List ℕ}
    {g : Scatter.Plan} {t : ℤ}
    (h : axes m s a = true) (hm : aligned m a xs ys = true)
    (hp : fastAim frozen m i g = true)
    (hc : Run g (trace g (zeros m)) m ys t) :
    evl (alt s (stamp i)) (sqsum (xs.map (bar m))) ≡ t [ZMOD Fold.modulus] := by
  rw [altSum h hm]
  exact charged rfl hp hc

theorem bounded {m : Basis} {xs : List ℕ} (hr : regular m = true)
    (hx : xs.all (under m) = true) :
    degree (sqsum (xs.map (bar m))) 4 ∧
    size (sqsum (xs.map (bar m))) ≤ xs.length * 2^134 := by
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hr
  have cube (x : ℕ) : degree (bar m x) 2 := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    simpa only [slim,decide_eq_true_eq] using hr.2 j hj
  constructor
  · apply deg_all
    intro p hp
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    exact deg_mul (cube x) (cube x)
  · induction xs with
    | nil => simp [sqsum,sumP,size]
    | cons x xs ih =>
      rw [List.all_cons,Bool.and_eq_true] at hx
      have ht := ih hx.2
      have hz : size (bar m x) ≤ 2^67 :=
        le_trans (subsize hx.1 _ (fun j hj => List.mem_range.mp hj)) (by
          rw [List.length_range]
          exact (Nat.mul_le_mul_left _ hr.1).trans (by decide))
      change size (mul (bar m x) (bar m x) ++ sqsum (xs.map (bar m))) ≤ _
      rw [size_plus,size_mul,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
      exact Nat.add_le_add ht ((Nat.mul_le_mul hz hz).trans (by decide))
end
end Thomson.Prism.Route.Spin42
#print axioms Thomson.Prism.Route.Spin42.pay
#print axioms Thomson.Prism.Route.Spin42.bounded
