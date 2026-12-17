import BatchPrismTravel
namespace Thomson.Prism.Route
open Finset Thomson.EarlyJet.Packed
noncomputable section
set_option maxHeartbeats 1600000

theorem bandWord48 (u : Letter → ℝ) (hu : ∀ j, |u j| ≤ 3/2) (t : Word) :
    |atWord u t| ≤ (3/2:ℝ)^t.length := by
  induction t with
  | nil => simp [atWord]
  | cons j t ih =>
    rw [show atWord u (j::t) = u j * atWord u t by simp [atWord],abs_mul,List.length_cons,pow_succ']
    exact mul_le_mul (hu j) ih (abs_nonneg _) (by norm_num)

theorem bandCover48 {a : Book} (ha : audit a = true) (h : 0 < a.q)
    (hz : ∀ i, a.w i 0 = 0) (l : Poly) (hl : okay l)
    {b : ℕ} (hb : ∀ i j, |counts (addr a h i) l j| ≤ (2:ℤ)^b)
    (u : Letter → ℝ) (hu : u 0=1) (h1 : ∀ i, |u i| ≤ 3/2) :
    |evl u l| ≤ 12*(3*((a.q:ℝ)*(2^b*(2^a.rounds-1)))) := by
  have hot (x : X) : |atWord u x.val / 12| ≤ 1 := by
    have ht := bandWord48 u h1 x.val
    rw [x.property.1] at ht
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 12)]
    exact (div_le_one (by norm_num)).mpr (ht.trans (by norm_num))
  obtain ⟨g,hg,hf⟩ := decompose ha (fun x => atWord u x.val / 12) hot
  have hr : evl u l = 12 * ∑ i, weigh (fun t => g i (addr a h i t).val) l := by
    rw [← weigh_sum]
    have mulBy (f : Word → ℝ) (m : Poly) :
        12 * weigh f m = weigh (fun t => 12*f t) m := by
      induction m with
      | nil => simp [weigh]
      | cons t m ih => rw [weigh,weigh,mul_add,ih]; ring
    rw [mulBy]
    apply congr_weigh
    intro t ht
    have hc := hf ⟨canon t.1,canon_valid _ (hl t ht).1 (hl t ht).2⟩
    have hm (i : I) : hash a i (canon t.1) = (addr a h i t.1).val := by
      unfold hash
      rw [ev_canon (hz i)]
      rfl
    change (∑ i, g i (hash a i (canon t.1))) = atWord u (canon t.1)/12 at hc
    simp only [hm,value_canon u hu] at hc
    rw [hc]
    ring
  rw [hr,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 12)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  apply (abs_sum_le_sum_abs _ _).trans
  have hs (i : I) : |weigh (fun t => g i (addr a h i t).val) l| ≤
      (a.q:ℝ)*(2^b*(2^a.rounds-1)) := by
    rw [regroup (addr a h i) l (fun j => g i j.val)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hj (j : Fin a.q) : |(counts (addr a h i) l j : ℝ) * g i j.val| ≤
        (2:ℝ)^b * (2^a.rounds-1) := by
      rw [abs_mul]
      exact mul_le_mul (by exact_mod_cast hb i j) (hg i j.val) (abs_nonneg _) (by positivity)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun j _ => hj j)
  simpa only [I,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
    sum_le_sum (s:=univ) (fun i _ => hs i)
end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.bandCover48
