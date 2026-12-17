import BatchWords
import BatchPrism2
import PrismDigit
import PrismSum

-- PrismCoverage
namespace Thomson.Prism.Route
open Finset Thomson.EarlyJet.Packed
noncomputable section
set_option maxHeartbeats 1500000

theorem slot_bound {a : Book} (h : 0 < a.q) {w b : ℕ} (hb : b+1 < w)
    (l : Poly) (hs : 2 * size l < 2^w) (i : I)
    {t : ℤ} (ht : Cycle.checked w b a.q t = true)
    (he : evl (scalar a i ((2^w:ℕ):ℤ)) l ≡ t [ZMOD (Cycle.modulus w a.q:ℤ)]) :
    ∀ j, |counts (addr a h i) l j| ≤ (2:ℤ)^b := by
  have hq := (Cycle.wrap (by omega : 0 < w) h).2
  refine Cycle.decode hb h _ (fun j => ?_) ht ?_
  · have hu := counts_bound (addr a h i) l j
    omega
  · have hr := reduce_code a h i ((2^w:ℕ):ℤ) l
    rw [regroup (addr a h i) l (fun j => (((2^w:ℕ):ℤ))^j.val)] at hr
    try simp only [Int.cast_id] at hr
    rw [hq] at he ⊢
    exact hr.symm.trans he

theorem cover {a : Book} (ha : audit a = true) (h : 0 < a.q) (hz : ∀ i, a.w i 0 = 0)
    (l : Poly) (hl : okay l)
    {b : ℕ} (hb : ∀ i j, |counts (addr a h i) l j| ≤ (2:ℤ)^b)
    (u : Letter → ℝ) (hu : u 0=1) (h1 : ∀ i, |u i| ≤ 1) :
    |evl u l| ≤ 3*((a.q:ℝ)*(2^b*(2^a.rounds-1))) := by
  obtain ⟨g,hg,hf⟩ := decompose ha (fun x => atWord u x.val)
    (fun x => atWord_bound u h1 x.val)
  have hr : evl u l = ∑ i, weigh (fun t => g i (addr a h i t).val) l := by
    rw [← weigh_sum]
    apply congr_weigh
    intro t ht
    have hc := hf ⟨canon t.1,canon_valid _ (hl t ht).1 (hl t ht).2⟩
    have hm (i : I) : hash a i (canon t.1) = (addr a h i t.1).val := by
      unfold hash
      rw [ev_canon (hz i)]
      rfl
    change (∑ i, g i (hash a i (canon t.1))) = atWord u (canon t.1) at hc
    simpa only [hm,value_canon u hu] using hc.symm
  rw [hr]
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
#print axioms Thomson.Prism.Route.cover

-- PrismL1
namespace Thomson.Prism.Cycle
open Finset Thomson.EarlyJet.Packed Thomson.Radix.Panel
set_option maxHeartbeats 1700000

def dig (w : ℕ) (x : ℕ) (j : ℕ) : ℤ := ↑(digit w x j)

theorem total_code {w b n x : ℕ} (hb : b < w) (ht : fits w b n x = true) :
    code ((2^w:ℕ):ℤ) (fun i : Fin n => dig w x i.val) = x := by
  induction n generalizing x with
  | zero =>
    simp [fits,tile] at ht
    subst x
    simp [code]
  | succ n ih =>
    rw [split_code]
    have he (j : ℕ) : dig w x (j+1) = dig w (x/2^w) j := by
      have h := read_succ w b x j
      simp only [Thomson.Radix.Panel.read] at h
      unfold dig
      linarith only [h]
    simp only [Fin.val_succ,he,ih (fits_step hb ht).2]
    simp only [dig,digit,Fin.val_zero,mul_zero,Nat.shiftRight_zero]
    exact_mod_cast (show x % 2^w + x / 2^w * 2^w = x by
      rw [Nat.mul_comm _ (2^w),Nat.mod_add_div])

theorem dig_bound {w b n x j : ℕ} (hb : b < w) (ht : fits w b n x = true) (hj : j < n) :
    0 ≤ dig w x j ∧ dig w x j ≤ 2^(b+1) := by
  have h := (abs_le.mp (read_bound hb ht hj)).2
  simp only [Thomson.Radix.Panel.read,Nat.cast_pow,Nat.cast_ofNat] at h
  refine ⟨by unfold dig; positivity,?_⟩
  unfold dig
  rw [pow_succ]
  linarith only [h]

theorem collapse {r : ℤ} {n : ℕ} (f : Fin n → ℤ) :
    code r f ≡ ∑ j, f j [ZMOD r-1] := by
  have hs : r ≡ 1 [ZMOD r-1] :=
    Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [split_code, Fin.sum_univ_succ]
    simpa only [mul_one] using ((ih fun j => f j.succ).mul hs).add_left (f 0)

theorem decode_unique {w b n : ℕ} (hb : b+1 < w) (hn : 0<n)
    {f g : Fin n → ℤ} (hf : ∀ i, 2*|f i| < ((2^w:ℕ):ℤ))
    (hg : ∀ i, 2*|g i| < ((2^w:ℕ):ℤ))
    (he : code ((2^w:ℕ):ℤ) f ≡ code ((2^w:ℕ):ℤ) g [ZMOD (modulus w n:ℤ)]) :
    f = g := by
  have l := threshold hb hn f hf
  have r := threshold hb hn g hg
  have hu := Int.modEq_iff_dvd.mp he
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hu (by
    have hh := abs_sub (code ((2^w:ℕ):ℤ) g) (code ((2^w:ℕ):ℤ) f)
    have h2 := le_abs_self (modulus w n:ℤ)
    apply Int.ofNat_lt.mp
    simp only [Int.natCast_natAbs]
    linarith only [l,r,hh,h2])
  exact code_injective (by positivity : 0 < ((2^w:ℕ):ℤ)) f g hf hg (sub_eq_zero.mp hz).symm

theorem charge_pair {w b n y z limit : ℕ} (hb : b+2 < w) (hn : 0 < n)
    (hsize : 2*n*2^(b+1) < (2:ℕ)^w-1)
    (hy : fits w b n y = true) (hz : fits w b n z = true)
    (hcost : (y+z) % (2^w-1) ≤ limit)
    (f : Fin n → ℤ) (hf : ∀ i, 2*|f i| < ((2^w:ℕ):ℤ))
    (he : code ((2^w:ℕ):ℤ) f ≡ (y:ℤ)-z [ZMOD (modulus w n:ℤ)]) :
    ∑ i, |f i| ≤ (limit:ℤ) := by
  have hb' : b < w := by omega
  let Y (i : Fin n) := dig w y i.val
  let Z (i : Fin n) := dig w z i.val
  have hY := total_code hb' hy
  have hZ := total_code hb' hz
  have h1 (i : Fin n) : 0 ≤ Y i ∧ Y i ≤ 2^(b+1) := dig_bound hb' hy i.isLt
  have h2 (i : Fin n) : 0 ≤ Z i ∧ Z i ≤ 2^(b+1) := dig_bound hb' hz i.isLt
  have hu (i : Fin n) : 2*|Y i-Z i| < ((2^w:ℕ):ℤ) := by
    have hh : |Y i-Z i| ≤ (2:ℤ)^(b+1) :=
      abs_le.mpr ⟨by linarith only [h1 i,h2 i],by linarith only [h1 i,h2 i]⟩
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (by decide : (0:ℤ) ≤ 2))
    rw [← pow_succ']
    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hb
  have hc : code ((2^w:ℕ):ℤ) (fun i => Y i - Z i) = (y:ℤ)-z := by
    rw [← hY,← hZ]
    simp only [code,sub_mul,sum_sub_distrib,Y,Z]
  have heq := decode_unique (show b+1<w by omega) hn hf hu
    (he.trans (congrArg (fun j : ℤ => j % _) hc.symm))
  have hx : ((y:ℤ)+z) ≡ ∑ i, (Y i + Z i) [ZMOD ((2^w:ℕ):ℤ)-1] := by
    rw [← hY,← hZ,sum_add_distrib]
    exact (collapse Y).add (collapse Z)
  have hlo : 0 ≤ ∑ i, (Y i + Z i) := sum_nonneg fun i _ => add_nonneg (h1 i).1 (h2 i).1
  have hhi : ∑ i, (Y i + Z i) < ((2^w:ℕ):ℤ)-1 := by
    have h3 := sum_le_sum (s:=univ) fun i _ => add_le_add (h1 i).2 (h2 i).2
    apply lt_of_le_of_lt h3
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h4 : 2*(n:ℤ)*2^(b+1) < ((2^w:ℕ):ℤ)-1 := by
      have h5 := Int.ofNat_lt.mpr hsize
      rw [Int.natCast_sub (show 1 ≤ (2:ℕ)^w by exact Nat.one_le_pow _ _ (by decide))] at h5
      push_cast at h5 ⊢
      exact h5
    linarith only [h4]
  have ht : ∑ i, (Y i + Z i) ≤ (limit:ℤ) := by
    have h3 := Int.ofNat_le.mpr hcost
    rw [Int.natCast_emod,Int.natCast_sub (show 1 ≤ (2:ℕ)^w from Nat.one_le_pow _ _ (by decide)),
        Nat.cast_add,Nat.cast_one] at h3
    unfold Int.ModEq at hx
    rw [hx,Int.emod_eq_of_lt hlo hhi] at h3
    exact h3
  rw [heq]
  apply le_trans _ ht
  apply sum_le_sum
  intro i _
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg (h1 i).1,abs_of_nonneg (h2 i).1])

theorem certified {w b n limit : ℕ} (hb : b+2 < w) (hn : 0<n)
    (hsize : 2*n*2^(b+1) < (2:ℕ)^w-1)
    (f : Fin n → ℤ) (hf : ∀ i, 2*|f i| < ((2^w:ℕ):ℤ))
    {t : ℤ} (ht : debit w b n t limit = true)
    (he : code ((2^w:ℕ):ℤ) f ≡ t [ZMOD (modulus w n:ℤ)]) :
    ∑ i, |f i| ≤ (limit:ℤ) := by
  have hw : 0 < w := by omega
  let u := sample w b n t
  let y := high w b n u
  let z := y + pad w b n - u
  have hm := (wrap hw hn).1
  change (decide (u ≤ y + pad w b n) && tally w b n y z limit) = true at ht
  simp only [tally,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hy : fits w b n y = true := by simpa only [narrow, rep_eq hw] using ht.2.1.1
  have hz' : fits w b n z = true := by simpa only [narrow, rep_eq hw] using ht.2.1.2
  refine charge_pair hb hn hsize (y:=y) (z:=z) hy hz' ht.2.2 f hf (he.trans ?_)
  have hu : (u:ℤ) = (t + (pad w b n:ℤ)) % (modulus w n:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))
  have hz : (z:ℤ) = y + (pad w b n:ℤ) - u := by
    unfold z
    rw [Int.natCast_sub ht.1,Nat.cast_add]
  rw [hz,show (y:ℤ) - (y + (pad w b n:ℤ) - u) = (u:ℤ) - pad w b n by ring]
  apply Int.ModEq.add_right_cancel' (pad w b n:ℤ)
  rw [sub_add_cancel,hu]
  exact (Int.emod_emod _ _).symm
end Thomson.Prism.Cycle
#print axioms Thomson.Prism.Cycle.certified

-- PrismTravel

namespace Thomson.Prism.Route
open Finset Thomson.EarlyJet.Packed
noncomputable section
set_option maxHeartbeats 1800000

theorem weigh_const {l : Poly} (g : Word → ℝ) (v : ℝ) :
    weigh (fun w => v * g w) l = v * weigh g l := by
  induction l with
  | nil => simp [weigh]
  | cons a t ih =>
    obtain ⟨w,k⟩ := a
    rw [weigh,weigh,ih]
    ring

theorem bounded_by {x : Letter → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ j, |x j| ≤ r)
    (w : Word) : |atWord x w| ≤ r^w.length := by
  induction w with
  | nil => simp [atWord]
  | cons i l ih =>
    rw [show atWord x (i::l) = x i * atWord x l by simp [atWord],abs_mul,
      List.length_cons,pow_succ']
    exact mul_le_mul (h i) ih (abs_nonneg _) hr

/-- The 55 source polynomials only need one set of projection checks. The
letter 0 pads all canonical words to the same degree. A change of the outer
radius changes this error estimate, not the addresses or source residues. -/
theorem travel {a : Book} (ha : audit a = true) (h : 0 < a.q)
    (hz : ∀ i, a.w i 0 = 0) (l : Poly) (hl : okay l)
    (L : I → ℕ) (ht : ∀ i, ∑ j, |counts (addr a h i) l j| ≤ (L i:ℤ))
    {r : ℝ} (hr : 0 < r) (u : Letter → ℝ) (hu : u 0=1) (h1 : ∀ i, |u i| ≤ r) :
    |evl u l| ≤ r^6 * ((∑ i, (L i:ℝ)) * (2^a.rounds-1)) := by
  have hh (x : X) : |atWord u x.val / r^6| ≤ 1 := by
    rw [abs_div,abs_of_pos (pow_pos hr _),div_le_iff₀ (pow_pos hr _),one_mul]
    simpa only [x.property.1] using bounded_by hr.le h1 x.val
  obtain ⟨g,hg,hf⟩ := decompose ha (fun x => atWord u x.val / r^6) hh
  have he : evl u l = r^6 * ∑ i, weigh (fun t => g i (addr a h i t).val) l := by
    rw [← weigh_sum,← weigh_const]
    apply congr_weigh
    intro t ht'
    have hc := hf ⟨canon t.1,canon_valid _ (hl t ht').1 (hl t ht').2⟩
    have hm (i : I) : hash a i (canon t.1) = (addr a h i t.1).val := by
      unfold hash
      rw [ev_canon (hz i)]
      rfl
    change (∑ i, g i (hash a i (canon t.1))) = atWord u (canon t.1) / r^6 at hc
    simp only [hm,value_canon u hu] at hc
    exact ((eq_div_iff (pow_pos hr 6).ne').mp hc).symm.trans (mul_comm _ _)
  rw [he,abs_mul,abs_of_pos (pow_pos hr 6),sum_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)) (pow_pos hr 6).le
  intro i _
  rw [regroup (addr a h i) l (fun j => g i j.val)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hp : 0 ≤ (2:ℝ)^a.rounds-1 :=
    sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hl' : (∑ j, |(counts (addr a h i) l j:ℝ)|) ≤ (L i:ℝ) := by exact_mod_cast ht i
  apply le_trans _ (mul_le_mul_of_nonneg_right hl' hp)
  rw [sum_mul]
  exact sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg i j.val) (abs_nonneg _)

theorem cost_slot {a : Book} (h : 0 < a.q) {w b : ℕ} (hb : b+2 < w)
    (hsize : 2*a.q*2^(b+1) < (2:ℕ)^w-1)
    (l : Poly) (hs : 2 * size l < 2^w) (i : I)
    {t : ℤ} {lim : ℕ} (ht : Cycle.debit w b a.q t lim = true)
    (he : evl (scalar a i ((2^w:ℕ):ℤ)) l ≡ t [ZMOD (Cycle.modulus w a.q:ℤ)]) :
    ∑ j, |counts (addr a h i) l j| ≤ (lim:ℤ) := by
  have hq := (Cycle.wrap (by omega : 0 < w) h).2
  refine Cycle.certified hb h hsize _ (fun j => ?_) ht ?_
  · have hu := counts_bound (addr a h i) l j
    omega
  · have hr := reduce_code a h i ((2^w:ℕ):ℤ) l
    rw [regroup (addr a h i) l (fun j => (((2^w:ℕ):ℤ))^j.val)] at hr
    try simp only [Int.cast_id] at hr
    rw [hq] at he ⊢
    exact hr.symm.trans he

end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.travel
#print axioms Thomson.Prism.Route.cost_slot
