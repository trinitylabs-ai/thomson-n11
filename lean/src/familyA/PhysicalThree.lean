import RadiusCover
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Thomson.DelaunayHandoff.ThreePhysicalGraphs
abbrev Face := Fin 11 × Fin 11 × Fin 11
abbrev Dir := Fin 3 → ℝ
def support (p : Configuration 11) (f : Face) : Prop :=
  ∃ n : Dir, dot n n = 1 ∧ 0 < dot n (p f.1) ∧
    dot n (p f.2.1) = dot n (p f.1) ∧ dot n (p f.2.2) = dot n (p f.1) ∧ ∀ k, dot n (p k) ≤ dot n (p f.1)
def cone (p : Configuration 11) (f : Face) (y : Dir) (interior : Bool) : Prop :=
  ∃ a b c : ℝ, (if interior then 0 < a ∧ 0 < b ∧ 0 < c else 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∧
    ∀ k, y k = a * p f.1 k + b * p f.2.1 k + c * p f.2.2 k
def physical (p : Configuration 11) (fs : List Face) : Prop :=
  OnUnitSphere p ∧ NoCollisions p ∧
  (∀ f ∈ fs, support p f) ∧
  (∀ y : Dir, dot y y = 1 → ∃ f ∈ fs, cone p f y false) ∧
  (∀ y : Dir, dot y y = 1 → ∀ f ∈ fs, ∀ g ∈ fs, cone p f y true → cone p g y true → f = g) ∧
  (∀ i j : Fin 11, i < j → dot (p i) (p j) ≤ (5667263/10000000 : ℝ)) ∧
  ∃ r : ℝ, CoveringRadius.HasRadius p r ∧ r ≤ 103/2
noncomputable def cutoff : ℝ := 40596450508190617 / 1000000000000000

def graph438 : List Face := [(0,1,2), (0,1,3), (0,2,3), (1,2,4), (1,3,5), (1,4,5), (2,3,6), (2,4,7), (2,6,7), (3,5,8), (3,6,8), (4,5,9), (4,7,9), (5,8,10), (5,9,10), (6,7,8), (7,8,10), (7,9,10)]

theorem g438 (p : Configuration 11) (hp : physical p graph438)
    (price : ∀ q, physical q graph438 → energy q ≤ cutoff → cutoff + ((3036638282879 : ℝ) / 500000000000000) ≤ energy q) : cutoff < energy p := by
  by_contra! h
  have paid := price p hp h
  have pos : (0 : ℝ) < ((3036638282879 : ℝ) / 500000000000000) := by norm_num
  linarith only [paid,pos,h]

def graph964 : List Face := [(0,1,2), (0,1,3), (0,2,3), (1,2,4), (1,3,5), (1,4,7), (1,5,7), (2,3,6), (2,4,8), (2,6,8), (3,5,9), (3,6,9), (4,7,8), (5,7,9), (6,8,9), (7,8,10), (7,9,10), (8,9,10)]

theorem g964 (p : Configuration 11) (hp : physical p graph964)
    (price : ∀ q, physical q graph964 → energy q ≤ cutoff → cutoff + ((69158966401 : ℝ) / 1000000000000000) ≤ energy q) : cutoff < energy p := by
  by_contra! h
  have paid := price p hp h
  have pos : (0 : ℝ) < ((69158966401 : ℝ) / 1000000000000000) := by norm_num
  linarith only [paid,pos,h]

def graph486 : List Face := [(0,1,2), (0,1,3), (0,2,3), (1,2,4), (1,3,5), (1,4,5), (2,3,6), (2,4,7), (2,6,7), (3,5,8), (3,6,8), (4,5,9), (4,7,9), (5,8,10), (5,9,10), (6,7,10), (6,8,10), (7,9,10)]

theorem g486 (p : Configuration 11) (hp : physical p graph486)
    (r : ∀ q, physical q graph486 → energy q ≤ cutoff → ((1540006201584619 : ℝ) / 9007199254740992) ≤ dot (q 3) (q 5) → cutoff + ((109403068799 : ℝ) / 100000000000000) ≤ energy q)
    (ll : ∀ q, physical q graph486 → energy q ≤ cutoff → dot (q 3) (q 5) ≤ ((1540006201584619 : ℝ) / 9007199254740992) → dot (q 5) (q 10) ≤ ((1540006201584619 : ℝ) / 9007199254740992) → cutoff + ((2613827760359 : ℝ) / 1000000000000000) ≤ energy q)
    (lr : ∀ q, physical q graph486 → energy q ≤ cutoff → dot (q 3) (q 5) ≤ ((1540006201584619 : ℝ) / 9007199254740992) → ((1540006201584619 : ℝ) / 9007199254740992) ≤ dot (q 5) (q 10) → cutoff + ((3145165549573 : ℝ) / 500000000000000) ≤ energy q) : cutoff < energy p := by
  by_contra! h
  rcases le_total ((1540006201584619 : ℝ) / 9007199254740992) (dot (p 3) (p 5)) with hR | hL
  · have bound := r p hp h hR
    have pos : (0 : ℝ) < ((109403068799 : ℝ) / 100000000000000) := by norm_num
    linarith only [bound,pos,h]
  · rcases le_total (dot (p 5) (p 10)) ((1540006201584619 : ℝ) / 9007199254740992) with hLL | hLR
    · have bound := ll p hp h hL hLL
      have pos : (0 : ℝ) < ((2613827760359 : ℝ) / 1000000000000000) := by norm_num
      linarith only [bound,pos,h]
    · have bound := lr p hp h hL hLR
      have pos : (0 : ℝ) < ((3145165549573 : ℝ) / 500000000000000) := by norm_num
      linarith only [bound,pos,h]

#print axioms g438
#print axioms g964
#print axioms g486
end Thomson.DelaunayHandoff.ThreePhysicalGraphs
