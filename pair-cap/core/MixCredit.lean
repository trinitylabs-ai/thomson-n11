import MixSem
import FixedSound

namespace Thomson.Mix
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem price_scale (k : ℕ) (cs : V) (f g : ℕ → ℝ) (b : ℝ)
    (he : ∀ j, f j = b*g j) : price k cs f = b * price k cs g := by
  induction cs generalizing k with
  | nil => simp [price]
  | cons c cs ih =>
    rw [price, price, he k, ih (k+1)]
    ring

def unitMix (x : ℕ → ℝ) := Mixed (fun k => (Curve.den:ℝ) * x k)

theorem pointwise (x y z : ℕ → ℝ) (hx : unitMix x) (hy : unitMix y) (hz : unitMix z) :
    (target:ℝ) ≤ (mass charges:ℝ) + price 0 charges (siteVal x y z) := by
  let D := (Curve.den:ℝ)
  let scaled := fun (u : ℕ → ℝ) k => D * u k
  have h := full_control (scaled x) (scaled y) (scaled z) hx hy hz
  have hs : ∀ j, siteVal (scaled x) (scaled y) (scaled z) j = D^3 * siteVal x y z j := by
    intro j
    unfold siteVal symmVal
    dsimp only [scaled]
    ring
  rw [price_scale _ _ _ _ _ hs,required,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
      Int.cast_mul,Int.cast_sub] at h
  have hd : 0 < D := Nat.cast_pos.mpr Curve.den_pos
  have hh : (target:ℝ) - (mass charges:ℝ) ≤ price 0 charges (siteVal x y z) := by
    apply le_of_mul_le_mul_right _ (show 0 < (6:ℝ)*D^3 by positivity)
    rw [Int.cast_ofNat] at h
    dsimp only [D] at *
    linarith only [h]
  linarith only [hh]

theorem price_sum {ι : Type} (s : Finset ι) (k : ℕ) (cs : V) (v : ι → ℕ → ℝ) :
    price k cs (fun j => ∑ i ∈ s, v i j) = ∑ i ∈ s, price k cs (v i) := by
  induction cs generalizing k with
  | nil => simp [price]
  | cons c cs ih =>
    simp only [price,ih,sum_add_distrib,mul_sum]

def Earns (v : ℕ → ℝ) :=
  (target:ℝ) ≤ (mass charges:ℝ) + price 0 charges (fun k => v (1+k))

theorem avg_earns {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (v : ℕ → ℝ) (f : ι → ℕ → ℝ)
    (he : ∀ k, v (1+k) = (∑ i ∈ s, f i k)/(s.card:ℝ))
    (hb : ∀ i ∈ s, (target:ℝ) ≤ (mass charges:ℝ) + price 0 charges (f i)) :
    Earns v := by
  have hc : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have ha := sum_le_sum hb
  rw [sum_const,sum_add_distrib,sum_const,nsmul_eq_mul,nsmul_eq_mul] at ha
  have eq : (s.card:ℝ)*price 0 charges (fun j => v (1+j)) =
      ∑ i ∈ s, price 0 charges (f i) := by
    rw [← price_sum]
    symm
    apply price_scale
    intro k
    rw [he k, mul_div_cancel₀ _ hc.ne']
  unfold Earns
  apply le_of_mul_le_mul_left _ hc
  rw [mul_add,eq]
  exact ha

open Thomson.FixedRows (evalChunk evalTerms debit payment)
theorem list_lb (r : List Int) (i : ℕ) (v : ℕ → ℝ) (hv : ∀ j, |v j| ≤ 1) :
    0 ≤ (mass r:ℝ) + price i r v := by
  have he : evalChunk v i r = price i r v := by
    induction r generalizing i with
    | nil => rfl
    | cons c cs ih => rw [evalChunk,price,ih]
  rw [← he]
  have h := Thomson.FixedRows.evalChunk_lb v hv i r
  rw [add_comm];exact neg_le_iff_add_nonneg.mp h

theorem paid_charge (r c : Int) (d : ℕ) (v : ℝ) (hv : |v| ≤ 1)
    (h : (r * scale - (d:Int) * c).natAbs + ((d:Int) * c).natAbs =
        (r * scale).natAbs) :
    (d:ℝ) * ((c.natAbs:ℝ) + (c:ℝ)*v) ≤
      (scale:ℝ) * ((r.natAbs:ℝ) + (r:ℝ)*v) := by
  have ha := congrArg (fun n : ℕ => (n:ℝ)) h
  have hscale : 0 ≤ (scale:ℝ) := by norm_num [scale]
  simp only [Nat.cast_add,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,
      Int.cast_mul,Int.cast_natCast,abs_mul, Nat.abs_cast,abs_of_nonneg hscale] at ha
  have ht := (abs_le.mp (show |((r:ℝ)*scale-d*(c:ℝ))*v| ≤ |(r:ℝ)*scale-d*(c:ℝ)| by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hv (abs_nonneg ((r:ℝ)*scale-d*(c:ℝ))))).1
  simp only [Nat.cast_natAbs,Int.cast_abs]
  linarith only [ha,ht]

theorem debit_transfer (rs cs : List Int) (v : ℕ → ℝ) (d : ℕ)
    (ok : debitOK d rs cs = true) (hv : ∀ j, |v j| ≤ 1) (n : ℕ) :
    (d:ℝ) * ((mass cs:ℝ) + price n cs v) ≤
      (scale:ℝ) * ((mass rs:ℝ) + price n rs v) := by
  induction cs generalizing rs n with
  | nil =>
    simp only [mass,List.map_nil,List.sum_nil,Int.cast_zero,price,add_zero,mul_zero]
    exact mul_nonneg (by norm_num [scale]) (list_lb rs n v hv)
  | cons c cs ih =>
    cases rs with
    | nil => simp [debitOK] at ok
    | cons r rs =>
      rw [debitOK,Bool.and_eq_true] at ok
      have h1 := paid_charge r c d (v n) (hv n) (of_decide_eq_true ok.1)
      have h2 := ih rs ok.2 (n+1)
      have he (a : Int) (l : List Int) : mass (a::l) = a.natAbs + mass l := by simp [mass]
      rw [he,he,Int.cast_add,Int.cast_add,Int.cast_natCast,Int.cast_natCast,price,price]
      linarith only [h1,h2]

theorem terms_to_price (rs : List (List Int)) (v : ℕ → ℝ) (i : ℕ) :
    payment rs = mass rs.flatten ∧ evalTerms v i rs = price i rs.flatten v := by
  have join (a b : List Int) (i : ℕ) : price i (a++b) v = evalChunk v i a + price (i+a.length) b v := by
    induction a generalizing i with
    | nil => simp [evalChunk]
    | cons c a ih => simp [evalChunk,price,ih,add_assoc,add_comm,add_left_comm]
  induction rs generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨m,e⟩ := ih (i+x.length)
    rw [List.flatten_cons,evalTerms,e,join]
    refine ⟨?_,rfl⟩
    simp [payment, mass, debit] at m ⊢
    exact m

/-- Preserve the old L1 on the last 49 ordinary moments, and on every
dropped term inside the leading 550. No sharpening of the other arm. -/
theorem ordinary_paid (v : ℕ → ℝ) (hv : ∀ j, |v j| ≤ 1) (h : Earns v) :
    (144:ℝ) / 10000000 * (Thomson.FixedRows.B6.three.den:ℝ) ≤
      (payment Thomson.FixedRows.B6.ordinary3:ℝ) +
       evalTerms v 1 Thomson.FixedRows.B6.ordinary3 := by
  let b := Thomson.FixedRows.B6.ordinary3
  let d := Thomson.FixedRows.B6.three.den
  have he := terms_to_price b v 1
  have hm := debit_transfer b.flatten charges v d signed hv 1
  have hx : price 0 charges (fun k => v (1+k)) = price 1 charges v := by
    have e (k : ℕ) (cs : V) : price k cs (fun j => v (1+j)) = price (1+k) cs v := by
      induction cs generalizing k with
      | nil => rfl
      | cons c cs ih => rw [price,price,ih,Nat.add_assoc]
    simpa using e 0 charges
  unfold Earns at h
  rw [hx] at h
  have hh := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) d)).trans hm
  change _ * (d:ℝ) ≤ (payment b:ℝ) + evalTerms v 1 b
  rw [he.1,he.2]
  have ht : (target:ℝ) = 144000000000 := by norm_num [target]
  have hs : (scale:ℝ) = 10000000000000000 := by norm_num [scale]
  rw [ht,hs] at hh
  linarith only [hh]
end
end Thomson.Mix
#print axioms Thomson.Mix.ordinary_paid
#print axioms Thomson.Mix.pointwise
