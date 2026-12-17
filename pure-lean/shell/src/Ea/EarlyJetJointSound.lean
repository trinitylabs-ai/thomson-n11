import EarlyJetJointStrip
namespace Thomson.EarlyJet.Kro.Joint.Bank
open Finset Packed
open Thomson.Radix.Panel (fits)
set_option maxHeartbeats 1000000

theorem out {l : List Col} (hv : valid l) {i : ℕ} {g : List ℕ} (hp : checked l i g)
    (r : ℕ) (hr : r < g.length) (j : ℕ) (hj : j < 380) :
    gram l (i+r) j = fetch g r j := by
  obtain ⟨hs,hg,he⟩ := hp
  rw [strips _ _ _ hv.2,target_eq _ hg] at he
  have h1 (u : Fin g.length) (v : Fin 380) :
      2 * |gram l (i+u.val) v.val| < (src:ℤ) :=
    signedBound hv (by omega) v.isLt
  have h2 (u : Fin g.length) (v : Fin 380) :
      2 * |fetch g u.val v.val| < (src:ℤ) := by
    have hx : g.getD u.val 0 ∈ g := by
      simpa [List.getD,List.getElem?_eq_getElem u.isLt] using List.getElem_mem u.isLt
    exact targetBound (List.all_eq_true.mp hg _ hx) v
  have hh : (pitch:ℤ) = (src:ℤ)^380 := by rw [pitch,Nat.cast_pow]
  have hs' : 0 < (pitch:ℤ) := by rw [hh];exact pow_pos pos _
  unfold matrixCode at he
  have hE := code_injective hs' _ _
    (fun u => by rw [hh]; exact code_size pos _ (h1 u))
    (fun u => by rw [hh]; exact code_size pos _ (h2 u)) he
  exact congrFun (code_injective pos _ _ (h1 ⟨r,hr⟩)
    (h2 ⟨r,hr⟩) (congrFun hE ⟨r,hr⟩)) ⟨j,hj⟩

variable {l : List Col} {i : ℕ} {g : List ℕ}
theorem from_strips (hv : valid l) (h : Complete l i g) :
    ∀ r j : ℕ, i+r < 380 → j < 380 → gram l (i+r) j = fetch g r j := by
  induction h with
  | nil => intros; omega
  | @append i g gs hc ht ih =>
    intro r j hr hj
    by_cases hl : r < g.length
    · rw [out hv hc r hl j hj]
      simp only [fetch,List.getD_eq_getElem?_getD,List.getElem?_append_left hl]
    · rw [show i+r = i+g.length+(r-g.length) by omega,ih _ _ (by omega) hj]
      simp only [fetch,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : g.length ≤ r)]

theorem Complete.all (h : Complete l i g) :
    i+g.length = 380 ∧ g.all (fits lane cb 380) = true := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @append i g gs hc ht ih =>
    rw [List.length_append,←Nat.add_assoc,List.all_append,hc.2.1,ih.2]
    exact ⟨ih.1,rfl⟩

theorem gram_eq (hv : valid l) (h : Complete l 0 g) {r j : ℕ} (hr : r < 380) (hj : j < 380) :
    gram l r j = fetch g r j := by
  simpa using from_strips hv h r j (by omega) hj

theorem gram_sym (l : List Col) (i j : ℕ) : gram l i j = gram l j i := by
  unfold gram
  apply congrArg List.sum
  exact List.map_congr_left fun _ _ => by ring
theorem symm (hv : valid l) (h : Complete l 0 g) {r j : ℕ} (hr : r < 380) (hj : j < 380) :
    fetch g r j = fetch g j r := by
  rw [←gram_eq hv h hr hj,←gram_eq hv h hj hr,gram_sym]

end Thomson.EarlyJet.Kro.Joint.Bank
