import EarlyJetJointBound

namespace Thomson.EarlyJet.Kro.Joint
open Finset Packet Packed
open Thomson.Radix.Panel (fits)
noncomputable section
set_option maxHeartbeats 1100000

def value (u : Dir) (g : List (ℤ × Kro.Vec)) (l : List ℕ) :=
  ((g.zip l).map (fun a => (a.1.1:ℝ) * (factor u a.2)^2)).sum

def exactSum (y : Point) (g : List (ℤ × Kro.Vec)) :=
  ∑ a : Fin g.length, ((g.get a).1:ℝ) * (form y 2 support2 (g.get a).2)^2

variable {i j : S} {u : Dir} {y : Point}

theorem debit_rows (hu : (∑ p, u p ^ 2) = 1) (hd : (0:ℝ) < dd i j)
    (h : Link u i j y)
    (g : List (ℤ × Kro.Vec)) (l : List ℕ)
    (hlen : l.length = g.length)
    (ha : (g.zip l).all (fun a => decide (-1 ≤ a.1.1 ∧ a.1.1 ≤ 1) &&
      fits lane bits 361 a.2 && near i j a.1.2 a.2) = true) :
    value u g l - (l.length:ℝ)*(3/10^9) ≤
      Collar.H^2 * (exactSum y g / (M:ℝ)^2) := by
  induction g generalizing l with
  | nil =>
    have : l = [] := List.length_eq_zero_iff.mp hlen
    simp [this,value,exactSum]
  | cons p g ih =>
    cases l with
    | nil => simp at hlen
    | cons x l =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ha
      have ht := ih l (Nat.succ.inj hlen) ha.2
      have he := signed_bound hu hd h ha.1.1.2 ha.1.2 ha.1.1.1
      have hx : exactSum y (p::g) =
          (p.1:ℝ) * form y 2 support2 p.2 ^ 2 + exactSum y g := by
        exact Fin.sum_univ_succ (fun a : Fin (g.length+1) =>
          (((p::g).get a).1:ℝ) * form y 2 support2 ((p::g).get a).2 ^ 2)
      have hv : value u (p::g) (x::l) = (p.1:ℝ)*factor u x^2 + value u g l := by
        simp only [value,List.zip_cons_cons,List.map_cons,List.sum_cons]
      rw [hx,hv,List.length_cons,Nat.cast_add,Nat.cast_one]
      rw [raw, div_pow,mul_pow] at he
      simp only [div_eq_mul_inv] at he ht ⊢
      linarith only [ht,he]

theorem debit (hu : (∑ p, u p ^ 2) = 1) (hd : (0:ℝ) < dd i j)
    (h : Link u i j y) {t : Hints} {l : List ℕ}
    (ha : agree i j t l) :
    value u t.g l - 3/10^8 ≤ Collar.H^2 * Kro.charge y t := by
  have hf := debit_rows hu hd h t.g l ha.1 ha.2.2
  rw [ha.2.1] at hf
  change value u t.g l - 3/10^8 ≤ Collar.H^2 * (exactSum y t.g / (M:ℝ)^2)
  norm_num at hf ⊢
  exact hf
end
end Thomson.EarlyJet.Kro.Joint
