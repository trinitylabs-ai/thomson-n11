import Reprice725

/- Support of a *single signed* coefficient error on the inherited packet.
   A term with both signs is grouped before assigning an absolute-value budget.
   The multiplier of the constant is kept signed. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice
open Thomson.DelaunayHandoff ThreePhysicalGraphs Input725
open Thomson.Price725 Thomson.Price725.Scalar
noncomputable section
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2800000

theorem scalar_valid {i : ℕ} (hi : i < 402) {w : Coef}
    (hw : table[i]? = some w) : valid w (atEntry i) = true := by
  have hit : i < Thomson.Price725.records.length := by rw [Thomson.Price725.counts.1];exact hi
  obtain ⟨b,hb,ok⟩ := atRow Thomson.Price725.Scalar.all hit
  rw [hw] at hb
  cases Option.some.inj hb
  simp only [atEntry,List.getElem?_eq_getElem hit,Option.getD_some]
  exact ok

theorem chord_window {x : Config} (hx : physical x Face725)
    {d : Packet} (hd : Supports x d.domain) {i j : Vertex} (hij : i ≠ j) :
    0 < W x i j ∧ (2 - 2 * hi d i j) ≤ W x i j ^ 2 ∧
      W x i j ^ 2 ≤ 2 - 2 * lo d i j := by
  have a := within hx.1 hd i j
  have b : W x i j ^ 2 = 2-2*dot (x i) (x j) := by
    rw [W,Real.sq_sqrt (sqDistance_nonneg _ _),sqDistance_eq_two_sub_dot (hx.1 i) (hx.1 j)]
  refine ⟨(normalized hx hij).1,?_,?_⟩
  · linarith only [b,a.2]
  · linarith only [b,a.1]

theorem inverse_support {x : Config} (hx : physical x Face725)
    {d : Packet} (hd : Supports x d.domain) {i j : Vertex} (hij : i ≠ j)
    {a : ℝ} (ha : 0 ≤ a) (checked : 1 ≤ a ^ 2 * (2 - 2 * hi d i j)) :
    |(W x i j)⁻¹| ≤ a := by
  obtain ⟨h,l,_⟩ := chord_window hx hd hij
  have hz : 1 ≤ (a * W x i j) ^ 2 := by
    rw [mul_pow]
    exact checked.trans (mul_le_mul_of_nonneg_left l (sq_nonneg _))
  have hn := mul_nonneg ha h.le
  rw [abs_of_pos (inv_pos.mpr h),inv_eq_one_div,div_le_iff₀ h]
  nlinarith only [hz,hn]

theorem power_support {x : Config} (hx : physical x Face725)
    {d : Packet} (hd : Supports x d.domain) {i j : Vertex} (hij : i ≠ j)
    (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (checked : (2 - 2 * lo d i j)^k ≤ a^2) :
    |W x i j ^ k| ≤ a := by
  obtain ⟨h,_,b⟩ := chord_window hx hd hij
  have hz : (W x i j ^ k)^2 ≤ a^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) b k).trans checked
  rw [abs_of_pos (pow_pos h k)]
  nlinarith only [hz,ha]

theorem normal_site {p : Config} (hp : physical p Face725) {n : ℕ → Dir} (hn : fit p n)
    (k : ℕ) (j : Vertex) : |dot (n k) (p j)| ≤ 1 :=
  abs_le.mpr (Thomson.dot_bounds (by simpa only [Thomson.dot, pow_two] using (hn k).1) (hp.1 j))

theorem normal_normal {p : Config} {n : ℕ → Dir} (hn : fit p n)
    (k j : ℕ) : |dot (n k) (n j)| ≤ 1 :=
  abs_le.mpr (Thomson.dot_bounds (by simpa only [Thomson.dot, pow_two] using (hn k).1) (by simpa only [Thomson.dot, pow_two] using (hn j).1))

structure Change where
  coefficient : ℤ
  bound : ℕ
  slotId : ℕ

def budget : List Change → ℕ
  | [] => 0
  | a::v => a.coefficient.natAbs * a.bound + budget v

def impact (x : ℕ → ℝ) : List Change → ℝ
  | [] => 0
  | a::v => (a.coefficient:ℝ) * x a.slotId + impact x v

theorem budget_sound {x : ℕ → ℝ} {width : ℕ} {v : List Change}
    (h : ∀ a ∈ v, |x a.slotId| * (width:ℝ) ≤ a.bound) :
    |impact x v| * (width:ℝ) ≤ (budget v:ℝ) := by
  induction v with
  | nil => simp [budget,impact]
  | cons a v ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hs := mul_le_mul_of_nonneg_left (h a (List.mem_cons_self ..))
      (abs_nonneg (a.coefficient:ℝ))
    rw [budget,impact,Nat.cast_add,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
    apply le_trans (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg width))
    rw [add_mul,abs_mul,mul_assoc]
    exact add_le_add hs ht

theorem budget_fraction {x : ℕ → ℝ} {width : ℕ} (hw : 0 < width) {v : List Change}
    (h : ∀ a ∈ v, |x a.slotId| * (width:ℝ) ≤ a.bound)
    {q : ℕ} (hq : 0 < q) {u : ℤ}
    (check : (budget v:ℤ) ≤ u * q * width) :
    impact x v / (q:ℝ) ≤ (u:ℝ) := by
  have h1 : (budget v:ℝ) ≤ (u:ℝ) * q * width := by exact_mod_cast check
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self (impact x v)) (Nat.cast_nonneg width)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hq)]
  exact le_of_mul_le_mul_right (h2.trans ((budget_sound h).trans h1)) (Nat.cast_pos.mpr hw)
end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.scalar_valid
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.inverse_support
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.power_support
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.budget_fraction
