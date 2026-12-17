import EarlyJetMono
namespace Thomson.EarlyJet.Kro
open Finset Packed
set_option maxHeartbeats 500000
noncomputable section
inductive Has (w : ℕ) (y : Point) (m : ℕ) : Word → ℝ → Prop
  | nil : Has w y m Word.zero 0
  | cons {z : Word} {x : ℝ} (h : Has w y m z x)
      (c : ℤ) {n : ℕ} (hn : deg n ≤ m) :
      Has w y m (z.sum (mono w c n)) (x + (c:ℝ) * val y m n)

namespace Has
variable {w : ℕ} {y : Point} {m d n : ℕ} {a b : Word} {x z : ℝ}
theorem single (w : ℕ) (y : Point) (c : ℤ) (hn : deg n ≤ m) :
    Has w y m (mono w c n) ((c:ℝ)*val y m n) := by
  have h := cons (w:=w) (y:=y) .nil c hn
  simpa only [Word.sum,Word.zero,Int.zero_add,zero_add] using h

theorem num (w : ℕ) (y : Point) (i : ℤ) :
    Has w y 0 (.one i) i := by
  simpa [mono,Word.one,val,deg] using single (m:=0) (n:=0) w y i (by decide)

theorem first (w : ℕ) (y : Point) : Has w y 1 (b00 w) y.a := by
  simpa [b00,val,deg] using single (m:=1) (n:=0) w y 1 (by decide)
theorem second (w : ℕ) (y : Point) : Has w y 1 (b01 w) y.b := by
  simpa [b01,val,deg] using single (m:=1) (n:=1) w y 1 (by decide)
theorem third (w : ℕ) (y : Point) : Has w y 1 (b02 w) y.c := by
  simpa [b02,val,deg] using single (m:=1) (n:=9) w y 1 (by decide)
theorem fourth (w : ℕ) (y : Point) : Has w y 1 (b03 w) y.d := by
  simpa [b03,val,deg] using single (m:=1) (n:=81) w y 1 (by decide)

theorem add (ha : Has w y m a x) (hb : Has w y m b z) :
    Has w y m (a.sum b) (x+z) := by
  induction hb with
  | nil => simpa only [Word.sum,Word.zero,Int.add_zero,add_zero] using ha
  | @cons b z hz c n hn ih =>
    simpa only [Word.sum,add_assoc] using cons ih c hn

theorem scale (ha : Has w y m a x) (k : ℤ) :
    Has w y m (a.scale k) ((k:ℝ)*x) := by
  induction ha with
  | nil => simp [Word.scale, Word.zero]; exact .nil
  | @cons b z _ c n hn ih =>
    simpa only [Word.scale,Word.sum,mono,Int.natAbs_mul,Int.cast_mul,
      Nat.cast_mul,mul_add,mul_assoc] using cons ih (k*c) hn

theorem sub (ha : Has w y m a x) (hb : Has w y m b z) :
    Has w y m (a.sub b) (x-z) := by
  simpa [Word.sub,sub_eq_add_neg] using ha.add (hb.scale (-1))

theorem times (ha : Has w y m a x) (c : ℤ) (hn : deg n ≤ d) (h : m+d ≤ 8) :
    Has w y (m+d) (a.mul (mono w c n)) (x*((c:ℝ)*val y d n)) := by
  induction ha with
  | nil => simp [Word.mul,Word.zero]; exact .nil
  | @cons b z _ k l hl ih =>
    have he := mono_law y hl hn h
    have hs := cons ih (k*c) he.1
    simp only [Word.mul,Word.sum,mono,Int.natAbs_mul,Int.cast_mul,Nat.cast_mul,
      he.2,pow_add,add_mul] at hs ⊢
    convert hs using 1
    · congr 1
      ring
    · ring

theorem mul (ha : Has w y m a x) (hb : Has w y d b z) (h : m+d ≤ 8) :
    Has w y (m+d) (a.mul b) (x*z) := by
  induction hb with
  | nil => simp [Word.mul,Word.zero]; exact .nil
  | @cons b z _ k n hn ih =>
    simpa only [Word.mul,Word.sum,mul_add] using ih.add (ha.times k hn h)

theorem sq (ha : Has w y m a x) (h : m+m ≤ 8) :
    Has w y (m+m) a.sq (x^2) := by simpa only [Word.sq,pow_two] using ha.mul ha h

theorem digits (ha : Has w y m a x) (hm : m ≤ 8) :
    ∃ f : Fin 649 → ℤ, (∀ i, |f i| ≤ a.mass) ∧ a.val = code (base w) f ∧
      x = (∑ i, (f i:ℝ) * val y m i.val) ∧ (∀ i, ¬ deg i.val ≤ m → f i = 0) := by
  induction ha with
  | nil => exact ⟨fun _ => 0,by simp [Word.zero],by simp [code,Word.zero],by simp,by simp⟩
  | @cons b z _ k n hn ih =>
    obtain ⟨f,hf,hb,hz,hs⟩ := ih
    let l : Fin 649 := ⟨n,by unfold deg at hn; have h1 := Nat.div_add_mod n 9; have h2 := Nat.div_add_mod (n/9) 9; rw [Nat.div_div_eq_div_mul] at h2; norm_num at h2; linarith only [h1,h2,hm,hn,Nat.zero_le (n%9),Nat.zero_le (n/9%9)]⟩
    refine ⟨fun i => f i + if l=i then k else 0,?_,?_,?_,?_⟩
    · intro i
      refine (abs_add_le _ _).trans (add_le_add (hf _) ?_)
      simp only [mono,Int.natCast_natAbs]
      split <;> simp
    · simp only [Word.sum,mono,hb,code,add_mul,sum_add_distrib,ite_mul,zero_mul,
        sum_ite_eq,mem_univ,if_true,l]
    · simp only [hz,Int.cast_add,Int.cast_ite,Int.cast_zero,add_mul,sum_add_distrib,ite_mul,
        zero_mul,sum_ite_eq,mem_univ,if_true,l]

    · intro i hi
      have ne : l ≠ i := by
        rintro rfl
        exact hi hn
      simp only [if_neg ne,hs i hi,add_zero]
end Has
end
end Thomson.EarlyJet.Kro
