import EarlyJetBilinear
namespace Thomson.EarlyJet.Packed
open Packet
set_option maxHeartbeats 800000

private theorem addB {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x+y| ≤ a+b := le_trans (abs_add_le _ _) (add_le_add hx hy)
private theorem subB {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x-y| ≤ a+b := by simpa [sub_eq_add_neg] using addB hx (show |-y| ≤ b by simpa)
private theorem mulB {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

variable {a b : SiteRow} {e : PairRow} {s : S → SiteRow} (p q r : C)
theorem sizeGram (ha : siteSmall a) (hb : siteSmall b) :
    |gramM a b q r| ≤ 12*scale^2 := by
  have h (k : V) := mulB (small_entry (ha k) q) (small_entry (hb k) r)
  exact le_trans (addB (addB (h 0) (h 1)) (h 2)) (by decide +kernel)

theorem sizes (hs : ∀ i, siteSmall (s i)) (he : ok e) :
    |e.k₁ * (TL e p)| ≤ 10^42 ∧
    |quadM e s q r| ≤ 10^84 ∧
    |cubicM e s p q r| ≤ 10^105 := by
  obtain ⟨hl,hr,hc,h1,h2,h3⟩ := he
  have hL (k : C) : |e.L k| ≤ 2*scale := small_entry hl k
  have hR (k : C) : |e.R k| ≤ 2*scale := small_entry hr k
  have hT (k : C) := addB (hL k) (hR k)
  have gr (i j : S) := sizeGram q r (hs i) (hs j)
  have x := gr e.i e.i
  have y := gr e.j e.j
  have mix' := subB (mulB (show |scale| ≤ scale by decide +kernel)
    (addB (gr e.i e.j) (gr e.j e.i))) (mulB hc (addB x y))
  have Q : |scale| ≤ scale := by decide +kernel
  have H2 : |(2:ℤ)| ≤ 2 := by decide +kernel
  have H3 : |(3:ℤ)| ≤ 3 := by decide +kernel
  have H6 : |(6:ℤ)| ≤ 6 := by decide +kernel
  have ht := mulB (hT q) (hT r)
  have cm := addB (mulB (mulB H6 h2) mix') (mulB (mulB (mulB H6 h3) Q) ht)
  have bl := subB cm (mulB (mulB h1 Q) (addB x (mulB H3 y)))
  have br := subB cm (mulB (mulB h1 Q) (addB (mulB H3 x) y))
  refine ⟨(mulB h1 (hT p)).trans ?_,?_,?_⟩
  · decide +kernel
  · exact (addB (mulB h1 mix') (mulB (mulB (mulB H2 h2) Q) ht)).trans (by decide +kernel)
  · exact (addB (mulB (hL p) bl) (mulB (hR p) br)).trans (by decide +kernel)

theorem sizeSum {l : List PairRow} (f : PairRow → ℤ) (a : ℤ)
    (h : ∀ e ∈ l, |f e| ≤ a) :
    |(l.map f).sum| ≤ l.length * a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have z := addB (h x (by simp)) (ih (fun e he => h e (by simp [he])))
    linarith

theorem recover1 {l : List ℤ} (hl : small (10^108) l = true)
    {v : Vec} (h : ∀ i, |v i| ≤ 10^108) (hz : horner radix l = code radix v) :
    item l = v := by
  have hs : l.length = 19 := eq_of_beq (Bool.and_eq_true_iff.mp hl).1
  have hh : 2 * (10^108:ℤ) < radix := by decide +kernel
  rw [horner_sum _ _ hs] at hz
  exact code_injective (by decide +kernel : 0 < radix) _ _
    (fun i => (mul_le_mul_of_nonneg_left (small_entry hl i) (by norm_num : (0:ℤ) ≤ 2)).trans_lt hh)
    (fun i => (mul_le_mul_of_nonneg_left (h i) (by norm_num : (0:ℤ) ≤ 2)).trans_lt hh) hz

theorem matchSum1 (l : List PairRow) (f : PairRow → Vec) :
    code radix (fun i => (l.map (fun a => f a i)).sum) = (l.map fun a => code radix (f a)).sum := by
  induction l with
  | nil => simp [code]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,code,add_mul,Finset.sum_add_distrib] at *
    rw [ih]

end Thomson.EarlyJet.Packed
