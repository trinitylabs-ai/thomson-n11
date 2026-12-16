import MixSound
import MixCheck

namespace Thomson.Mix
open PairModel.Layout
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {α : Type}
theorem upd_add (a : Action α) (f : α → α) (c : ℝ) (x : ℕ → ℝ)
    (h : ∀ v, a.ok v → a.ok (f v) ∧ a.φ (f v) = a.φ v + c)
    (k : ℕ) (vs : List α) (hk : k < vs.length) (hv : ∀ v ∈ vs, a.ok v) :
    (upd f k vs).length = vs.length ∧ (∀ v ∈ upd f k vs, a.ok v) ∧
    lin a.φ x (upd f k vs) = lin a.φ x vs + x k * c := by
  induction vs generalizing k x with
  | nil => simp at hk
  | cons v vs ih =>
    have hv0 := hv v (by simp)
    have ht (j) (hj : j ∈ vs) := hv j (List.mem_cons_of_mem _ hj)
    cases k with
    | zero =>
      rw [upd]
      refine ⟨rfl,?_,?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact (h v hv0).1
        · exact ht w hw
      · rw [lin,lin,(h v hv0).2];ring
    | succ k =>
      obtain ⟨he,hok,hadd⟩ := ih (fun j => x (j+1)) k (by simpa using hk) ht
      rw [upd]
      refine ⟨by simp [he],?_,?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact hv0
        · exact hok w hw
      · rw [lin,lin,hadd,add_assoc]

def Delta (a : Action α) (f : α → α) (c : ℝ) :=
  ∀ v, a.ok v → a.ok (f v) ∧ a.φ (f v) = a.φ v + c

theorem Delta.plus {a : Action α} {f g : α → α} {c d : ℝ}
    (df : Delta a f c) (dg : Delta a g d) : Delta a (fun v => g (f v)) (c+d) := by
  intro v hv
  obtain ⟨hf,ef⟩ := df _ hv
  obtain ⟨hg,eg⟩ := dg _ hf
  exact ⟨hg,by rw [eg,ef,add_assoc]⟩

theorem Delta.up {a : Action α} {f : α → α} {c : ℝ}
    (h : Delta a f c) (x : ℕ → ℝ) {k : ℕ} (hk : k < 12) :
    Delta (lift a x) (upd f k) (x k * c) := by
  intro vs hv
  change vec a.ok vs at hv
  obtain ⟨e,o,v⟩ := upd_add a f c x h k vs (by rw [hv.1];exact hk) hv.2
  exact ⟨⟨e.trans hv.1,o⟩,v⟩

def action (x y z : ℕ → ℝ) := lift (lift (lift scalar z) y) x
theorem bump_price (x y z : ℕ → ℝ) (w : Int) {a b c : ℕ}
    (ha : a < 12) (hb : b < 12) (hc : c < 12) :
    Delta (action x y z) (bump a b c w) (x a * (y b * (z c * (w:ℝ)))) := by
  have h : Delta scalar (w + ·) (w:ℝ) := by
    intro i _
    exact ⟨trivial,by simp [scalar,add_comm]⟩
  exact ((h.up z hc).up y hb).up x ha

def symmVal (x y z : ℕ → ℝ) (a b c : ℕ) :=
  (x a*y b*z c + x a*y c*z b + x b*y a*z c + x b*y c*z a +
    x c*y a*z b + x c*y b*z a) / 6

def siteVal (x y z : ℕ → ℝ) (k : ℕ) :=
  symmVal x y z (atSlot triple24 k 0) (atSlot triple24 k 1) (atSlot triple24 k 2)

theorem put_price (x y z : ℕ → ℝ) (k : ℕ) (w : Int) (hw : legal k w) :
    Delta (action x y z) (put k w) (6 * ((w:ℝ) * siteVal x y z k)) := by
  by_cases he : w = 0
  · subst w
    intro t ht
    simp [put,ht]
  · obtain ⟨ha,hb,hc⟩ := hw.resolve_left he
    have b {i j k : ℕ} (ha : i < 12) (hb : j < 12) (hc : k < 12) := bump_price x y z w ha hb hc
    have h := (((((b ha hb hc).plus (b ha hc hb)).plus (b hb ha hc)).plus
      (b hb hc ha)).plus (b hc ha hb)).plus (b hc hb ha)
    simp only [put,if_neg he,sym,siteVal,symmVal]
    convert h using 1
    · funext t; simp only [put,if_neg he,sym]
    · ring

def price : ℕ → V → (ℕ → ℝ) → ℝ
  | _, [], _ => 0
  | k, c::cs, x => (c:ℝ)*x k + price (k+1) cs x

theorem tensor_price (x y z : ℕ → ℝ) (k : ℕ) (cs : V) (hw : law k cs = true) :
    Delta (action x y z) (tensor k cs) (6 * price k cs (siteVal x y z)) := by
  induction cs generalizing k with
  | nil => intro t ht; simp [tensor,ht,price]
  | cons c cs ih =>
    rw [law,Bool.and_eq_true] at hw
    have he := (put_price x y z k c (by unfold legal; exact of_decide_eq_true hw.1)).plus (ih (k+1) hw.2)
    rw [price,mul_add]
    exact he

theorem full_control (x y z : ℕ → ℝ) (hx : Mixed x) (hy : Mixed y) (hz : Mixed z) :
    (required charges : ℝ) ≤ 6 * price 0 charges (siteVal x y z) := by
  have aux (cs : V) (h : law 0 cs = true) :
      shape (tensor 0 cs z3) ∧ eval3 (tensor 0 cs z3) x y z =
        6 * price 0 cs (siteVal x y z) := by
    have ht := tensor_price x y z 0 cs h (action x y z).zero (action x y z).valid
    rw [(action x y z).vanish,zero_add] at ht
    exact ht
  have ht := aux charges indices
  rw [table_ok] at ht
  rw [← ht.2]
  exact box data ht.1 _ covered _ _ _ hx hy hz

end
end Thomson.Mix
#print axioms Thomson.Mix.full_control
