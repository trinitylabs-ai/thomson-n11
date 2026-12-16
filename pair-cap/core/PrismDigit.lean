import PrismCycle
import BatchPairPanels
import Mathlib.Data.Int.ModEq

/-! A signed radix check of all the projected coefficient bounds. The proof
handles wraparound at the final digit by showing both possible signed codes
are strictly less than half the modulus in absolute value. -/
namespace Thomson.Prism.Cycle
open Thomson.EarlyJet.Packed Thomson.Radix.Panel
set_option maxHeartbeats 1300000

theorem radix (w n : ℕ) : modulus w n = (2^w)^n - 1 := by
  simp [modulus,Nat.shiftLeft_eq,pow_mul]

theorem tile_eq (w n : ℕ) : 1 + (2^w-1) * tile w n = (2^w)^n := by
  have h : 1 ≤ 2^w := Nat.one_le_pow _ _ (by decide)
  induction n with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile_step,pow_succ,← ih]
    generalize (2:ℕ)^w = b at *
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h
    rw [ht,show 1+t-1=t by omega]
    ring

theorem rep_eq {w : ℕ} (hw : 0 < w) (n : ℕ) : rep w n = tile w n := by
  have hh := Nat.one_lt_two_pow hw.ne'
  rw [rep,radix,← tile_eq, Nat.add_sub_cancel_left]
  exact Nat.mul_div_cancel_left _ (by omega)

theorem wrap {w n : ℕ} (hw : 0 < w) (hn : 0 < n) :
    0 < modulus w n ∧ (modulus w n:ℤ) = ((2^w:ℕ):ℤ)^n - 1 := by
  have hb : 1 < (2:ℕ)^w := Nat.one_lt_two_pow hw.ne'
  have hp : 1 < ((2:ℕ)^w)^n := one_lt_pow₀ hb hn.ne'
  rw [radix, Nat.cast_sub hp.le, Nat.cast_pow, Nat.cast_one]
  exact ⟨by omega,rfl⟩

theorem threshold {w b n : ℕ} (hb : b+1 < w) (hn : 0 < n)
    (f : Fin n → ℤ) (hf : ∀ i, 2 * |f i| < ((2^w:ℕ):ℤ)) :
    2 * |code ((2^w:ℕ):ℤ) f| < (modulus w n:ℤ) := by
  have hs := code_size (by positivity : 0 < ((2^w:ℕ):ℤ)) f hf
  have hw : 0 < w := by omega
  have he : ∃ k : ℤ, ((2^w:ℕ):ℤ)^n = 2*k := by
    refine ⟨2^(w*n-1),?_⟩
    push_cast
    rw [← pow_mul,← pow_succ',Nat.sub_add_cancel (Nat.mul_pos hw hn)]
  rw [(wrap hw hn).2]
  obtain ⟨k,hk⟩ := he
  omega

theorem decode {w b n : ℕ} (hb : b+1 < w) (hn : 0 < n)
    (f : Fin n → ℤ) (hf : ∀ i, 2 * |f i| < ((2^w:ℕ):ℤ))
    {t : ℤ} (ht : checked w b n t = true)
    (he : code ((2^w:ℕ):ℤ) f ≡ t [ZMOD (modulus w n:ℤ)]) :
    ∀ i, |f i| ≤ (2:ℤ)^b := by
  have hw : 0 < w := by omega
  have hb' : b < w := by omega
  let u := sample w b n t
  have hu : fits w b n u = true := by
    simpa only [checked,narrow,rep_eq hw] using ht
  let g : Fin n → ℤ := fun i => read w b u i.val
  have hg (i : Fin n) : |g i| ≤ (2:ℤ)^b := read_bound hb' hu i.isLt
  have hg' (i : Fin n) : 2*|g i| < ((2^w:ℕ):ℤ) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hg i) (by decide : (0:ℤ) ≤ 2))
    rw [← pow_succ']
    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hb
  have hw' := wrap hw hn
  have ht' : t ≡ code ((2^w:ℕ):ℤ) g [ZMOD (modulus w n:ℤ)] := by
    rw [show code ((2^w:ℕ):ℤ) g = centered w b n u from (centered_eq hb' hu).symm,centered]
    have he' : (u:ℤ) = (t + (pad w b n:ℤ)) % (modulus w n:ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hw'.1.ne'))
    rw [he',← show pad w b n = 2^b * tile w n by rw [pad,rep_eq hw]]
    exact (Int.modEq_iff_dvd).mpr (by
      rw [show ∀ a c : ℤ, (a+c) % (modulus w n:ℤ) - c - a =
        (a+c) % (modulus w n:ℤ) - (a+c) from fun a c => by ring]
      exact Int.modEq_iff_dvd.mp (Int.ModEq.symm (show (t+↑(pad w b n)) % (modulus w n:ℤ) ≡ (t+↑(pad w b n)) [ZMOD (modulus w n:ℤ)] from Int.emod_emod _ _)))
  have l := threshold hb hn f hf
  have r := threshold hb hn g hg'
  have h1 := Int.modEq_iff_dvd.mp (he.trans ht')
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h1 (by
    have hh := abs_sub (code ((2^w:ℕ):ℤ) g) (code ((2^w:ℕ):ℤ) f)
    have h2 := le_abs_self (modulus w n:ℤ)
    apply Int.ofNat_lt.mp
    simp only [Int.natCast_natAbs]
    linarith only [l,r,hh,h2])
  rw [code_injective (by positivity : 0 < ((2^w:ℕ):ℤ)) f g hf hg' (sub_eq_zero.mp hz).symm]
  exact hg
end Thomson.Prism.Cycle
#print axioms Thomson.Prism.Cycle.decode
