import EarlyJetSpeed
import ShellPhysicalSeparation

/-! The actual chart, with no rounded pair maps. All coefficient data in
`native` use only P and tang, hence rational operations on the chart direction.
The two remaining prices are separated explicitly: homogeneous terms 7..n−1,
and the majorant for the tail starting at degree n. -/
namespace Thomson.EarlyJet
open Finset EarlyPair N11Shell
open Thomson.DelaunayHandoff.ShellPhysical.Link (frame_bound)
open Thomson.DelaunayHandoff.ShellPhysical.Metric (tangent_identity)
open Thomson.DelaunayHandoff.ShellPhysical.Literal (no_collision)
noncomputable section
set_option maxHeartbeats 900000

abbrev Direction := Fin 19 → ℝ
abbrev Site := Fin 11

def channels (u : Direction) (i j : Site) :=
  PairDot.coef (al u i ^ 2) (al u j ^ 2) (dot (P i) (P j))
    (al u i * dot (ehat u i) (P j)) (al u j * dot (P i) (ehat u j))
    (al u i * al u j * dot (ehat u i) (ehat u j))

def native (u : Direction) (i j : Site) :=
  PairDot.coef (∑ k, tang u i k ^ 2) (∑ k, tang u j k ^ 2) (dot (P i) (P j))
    (dot (tang u i) (P j)) (dot (P i) (tang u j))
    (dot (tang u i) (tang u j))

theorem native_eq (u : Direction) (i j : Site) : native u i j = channels u i j := by
  have hs (l : Site) : (al u l)^2 = ∑ k, tang u l k ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold native channels
  rw [hs i, hs j]
  have h1 : dot (tang u i) (P j) = al u i * dot (ehat u i) (P j) := by
    unfold dot
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [← tangent_identity u i k, mul_assoc]
  have h2 : dot (P i) (tang u j) = al u j * dot (P i) (ehat u j) := by
    unfold dot
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [← tangent_identity u j k]; ring
  have h3 : dot (tang u i) (tang u j) = al u i * al u j * dot (ehat u i) (ehat u j) := by
    unfold dot
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by
      rw [← tangent_identity u i k, ← tangent_identity u j k]
      ring
  rw [h1,h2,h3]

theorem native_majorant (u : Direction) (i j : Site) :
    ∀ k, |reads (native u i j) k| ≤ maj (al u i + al u j) k := by
  rw [native_eq]
  refine majorant ?_ ?_
  · exact initial (al_nonneg u i) (al_nonneg u j)
      (PairDot.abs_dot_le_one (P_unit i) (P_unit j))
      (PairDot.abs_dot_le_one (ehat_unit u i) (P_unit j))
      (PairDot.abs_dot_le_one (P_unit i) (ehat_unit u j))
      (PairDot.abs_dot_le_one (ehat_unit u i) (ehat_unit u j))
  · intro k
    rfl

theorem native_approx (u : Direction) (i j : Site) {r : ℝ} (hr : 0 ≤ r) :
    Approx (dot (shellChart r u i) (shellChart r u j))
      (reads (native u i j)) r (al u i + al u j) := by
  rw [native_eq]
  intro n
  have h := PairDot.pair_dot_taylor
    (P_unit i) (ehat_unit u i) (ehat_perp u i)
    (P_unit j) (ehat_unit u j) (ehat_perp u j)
    (al_nonneg u i) (al_nonneg u j) n hr
  simpa only [shellChart, PairDot.T, tval, reads, channels, div_mul_eq_mul_div, maj] using h

/-- A single rational speed for all unordered pairs. -/
def maxRate : ℝ := 141422 / 100000

theorem rate {u : Direction} (hu : (∑ k, u k ^ 2) = 1) {i j : Site} (hij : i < j) :
    al u i + al u j ≤ maxRate := by
  have f := frame_bound u
  rw [hu, mul_one] at f
  have hs (l : Site) : (al u l)^2 = ∑ k, tang u l k ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsum : (al u i)^2 + (al u j)^2 ≤ (1 + 74/10^15 : ℝ) := by
    rw [hs, hs]
    have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun l : Site => ∑ k, tang u l k ^ 2)
      (subset_univ ({i,j} : Finset Site))
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [sum_pair (ne_of_lt hij)] at hh
    exact hh.trans f
  unfold maxRate
  nlinarith [sq_nonneg (al u i - al u j)]

def cost (i j : Site) := contact (s1 i j) (s2 i j)
def jet (u : Direction) (i j : Site) := (cost i j).jet (reads (native u i j))
def price (u : Direction) (i j : Site) (r : ℝ) (n : ℕ) :=
  tval (jet u i j) r 7 - tax (jet u i j) r 7 n - (cost i j).loss n * maj (maxRate*r) n

theorem price_bound {u : Direction} (hu : (∑ k, u k ^ 2) = 1)
    {i j : Site} (hij : i < j) {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 7 ≤ n) :
    price u i j r n ≤ pairCubic (s1 i j) (s2 i j)
      (dot (shellChart r u i) (shellChart r u j)) := by
  rw [← contact_ev]
  exact lower_bound (cost i j) (native_approx u i j hr) (native_majorant u i j)
    hr (add_nonneg (al_nonneg u i) (al_nonneg u j)) (rate hu hij) (by omega) hn

def total (u : Direction) (r : ℝ) (n : ℕ) :=
  ∑ i : Site, ∑ j : Site, if i < j then price u i j r n else 0

theorem energy_bound {u : Direction} (hu : (∑ k, u k ^ 2) = 1)
    {r : ℝ} (hr : 0 ≤ r) (he : r ≤ 69/100) {n : ℕ} (hn : 7 ≤ n) :
    total u r n ≤ energy (shellChart r u) := by
  refine le_trans ?_ (for_energy _ (shellChart_unit r u) (no_collision hu hr he))
  unfold total
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs with h
  · exact price_bound hu h hr hn
  · exact le_rfl

end
end Thomson.EarlyJet

#print axioms Thomson.EarlyJet.energy_bound
