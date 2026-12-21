import GraphStarSupport

/- Variable support for the signed residual. A chord reuses the same Laurent
   endpoints as its scalar price. Every non-chord variable is a product of
   powers of physical dot products, possibly involving face normals. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open ChordPrice Laurent725
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

inductive Axis where
  | site (i : Vertex)
  | normal (f : ℕ)

def point (p : Config) (n : ℕ → Dir) : Axis → Dir
  | .site i => p i
  | .normal f => n f

structure Factor where
  a : Axis
  b : Axis
  power : ℕ

def monomial (p : Config) (n : ℕ → Dir) : List Factor → ℝ
  | [] => 1
  | v :: vs => (dot (point p n v.a) (point p n v.b)) ^ v.power * monomial p n vs

theorem bounded_monomial {p : Config} {n : ℕ → Dir}
    (hp : physical p Face725) (hn : fit p n) (v : List Factor) : |monomial p n v| ≤ 1 := by
  have unit : ∀ i, ∑ k, point p n i k ^ 2 = 1 := by
    intro i
    cases i with
    | site i => exact hp.1 i
    | normal f => simpa only [point,Thomson.dot,pow_two] using (hn f).1
  induction v with
  | nil => simp [monomial]
  | cons a v ih =>
    have h := abs_le.mpr (Thomson.dot_bounds (unit a.a) (unit a.b))
    rw [monomial,abs_mul,abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) h) (abs_nonneg _) ih

inductive Slot where
  | bounded (v : List Factor)
  | chord (a b : Fact) (l h : ℤ) (exponent : ℕ)

/-- The chord exponent code 0 represents the Coulomb inverse. -/
def Slot.atPoint (p : Config) (n : ℕ → Dir) : Slot → ℝ
  | .bounded v => monomial p n v
  | .chord a _ _ _ k =>
    if k = 0 then (ChordPrice.distance p a)⁻¹ else ChordPrice.distance p a ^ k

def Slot.ok (fs : List Fact) (width bound : ℕ) : Slot → Bool
  | .bounded _ => decide (width ≤ bound)
  | .chord a b l h k => tagged a b l h && decide (0 < l ∧ l < h ∧ a ∈ fs ∧ b ∈ fs ∧
    (if k = 0 then Q * width ≤ l * bound else h^k * width ≤ Q^k * bound))

theorem Slot.sound {p : Config} {n : ℕ → Dir} {d : Packet}
    (hp : physical p Face725) (hn : fit p n) (hd : Supports p d.domain)
    {width bound : ℕ} (u : Slot) (h : u.ok d.domain width bound = true) :
    |u.atPoint p n| * (width:ℝ) ≤ bound := by
  cases u with
  | bounded v =>
    have hb : (width:ℝ) ≤ bound := by exact_mod_cast (of_decide_eq_true h : width ≤ bound)
    exact (mul_le_of_le_one_left (Nat.cast_nonneg width) (bounded_monomial hp hn v)).trans hb
  | chord a b l hi k =>
    rw [Slot.ok,Bool.and_eq_true] at h
    obtain ⟨hl,hh,ma,mb,z⟩ := of_decide_eq_true h.2
    obtain ⟨lo,up⟩ := endpoints h.1 hl hh hp.1 (hd a ma) (hd b mb)
    have hq : (0:ℝ) < Q := by norm_num [Q]
    have hpos : 0 < ChordPrice.distance p a :=
      pos_of_mul_pos_right (lt_of_lt_of_le (by exact_mod_cast hl) lo) hq.le
    simp only [Slot.atPoint]
    split
    next e =>
      rw [if_pos e] at z
      have hz : (Q:ℝ)*width ≤ (l:ℝ)*bound := by exact_mod_cast z
      rw [abs_of_pos (inv_pos.mpr hpos),inv_mul_le_iff₀ hpos]
      apply le_of_mul_le_mul_left _ hq
      rw [←mul_assoc]
      exact hz.trans (mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg _))
    next e =>
      rw [if_neg e] at z
      have hz : (hi:ℝ)^k*width ≤ (Q:ℝ)^k*bound := by exact_mod_cast z
      rw [abs_of_pos (pow_pos hpos _)]
      apply le_of_mul_le_mul_left _ (pow_pos hq k)
      rw [←mul_assoc,←mul_pow]
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_pos hq hpos).le up k) (Nat.cast_nonneg _)).trans hz

def checkChanges (d : Packet) (cols : ℕ → Slot) (width : ℕ) (v : List Change) :=
  v.all fun a => (cols a.slotId).ok d.domain width a.bound

theorem checked_changes {p : Config} {n : ℕ → Dir} {d : Packet}
    (hp : physical p Face725) (hn : fit p n) (hd : Supports p d.domain)
    {cols : ℕ → Slot} {width : ℕ} {v : List Change}
    (h : checkChanges d cols width v = true) :
    ∀ a ∈ v, |(cols a.slotId).atPoint p n| * (width:ℝ) ≤ a.bound :=
  fun a ha => Slot.sound hp hn hd _ (List.all_eq_true.mp h a ha)
end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.checked_changes
