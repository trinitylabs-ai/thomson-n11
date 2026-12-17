import EarlyJetJointCut
namespace Thomson.EarlyJet.Kro.Joint.Bank
open Packet Packed Finset
set_option maxHeartbeats 1000000

theorem mass4 {l : List Col} {g : List ℕ} (hc : Complete l 0 g) (p q r s : C) :
    |cyc4 g p q r s| ≤ (2:ℤ)^126 := by
  have hx (a b c d : C) : |fetch g (atIdx a b) (atIdx c d)| ≤ (2:ℤ)^122 := by
    have hh := hc.all
    have hl : atIdx a b < g.length := by unfold atIdx;omega
    have hq : g.getD (atIdx a b) 0 ∈ g := by
      simpa [List.getD,List.getElem?_eq_getElem hl] using List.getElem_mem hl
    exact Input.read_bound (by decide : cb < lane) (List.all_eq_true.mp hh.2 _ hq)
      (show atIdx c d < 380 by unfold atIdx;omega)
  have hd (i j : C) : |dead i j| ≤ 1 := by unfold dead;split <;> norm_num
  have hb (a b c d : C) : |err4 g a b c d| ≤ (2:ℤ)^123 + 2^120 := by
    have hdv (e f k l : C) : |tax e f * dead k l| ≤ 2^119 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_le.mpr (tax_limited e f)) (hd k l)
        (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    rw [err4]
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; norm_num; linarith only [hx a b c d])
      ((abs_add_le _ _).trans ((add_le_add (hdv a b c d) (hdv c d a b)).trans (by decide +kernel))))
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (hb _ _ _ _) (hb _ _ _ _))) (hb _ _ _ _)).trans (by decide +kernel))

theorem recover4 {l : List Col} {g : List ℕ} (hc : Complete l 0 g)
    (p q : C) (h : check4 g p q = true) : ok4 g p q := by
  let z : Word := ⟨2*(slice4 g p q + turn g p q + turn g q p) + cost p q,2^126⟩
  have he : z.val = enc 127 (cyc4 g p q) := by
    unfold z
    dsimp only
    rw [slice_eq,turn_eq,turn_eq,cost_eq,two_mul,←enc_plus,←enc_plus,←enc_plus,←enc_plus]
    apply congrArg (enc 127)
    funext i j
    unfold cyc4 err4
    ring
  intro i j
  exact abs_le.mp (show |cyc4 g p q i j| ≤ τ by
    simpa only [Int.toNat_of_nonneg (show 0 ≤ τ by decide)] using
      clamp (z:=z) (t:=τ.toNat) (w:=127) (a:=cyc4 g p q) (mass4 hc p q) he h i j)
end Thomson.EarlyJet.Kro.Joint.Bank
