import PrismUnsigned
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
set_option maxHeartbeats 1600000

def Same (x y : Int) : Prop := x % modulus = y % modulus
theorem Same.refl (x : Int) : Same x x := rfl
theorem Same.symm {x y : Int} (hx : Same x y) : Same y x := Eq.symm hx
theorem Same.trans {x y z : Int} (hx : Same x y) (hy : Same y z) : Same x z :=
  Eq.trans hx hy
theorem Same.mul {x y u v : Int} (hx : Same x y) (hu : Same u v) :
    Same (x*u) (y*v) := by
  unfold Same at *
  rw [Int.mul_emod x u,Int.mul_emod y v,hx,hu]
theorem Same.mul_left {x y : Int} (hx : Same x y) (k : Int) :
    Same (k*x) (k*y) := (Same.refl _).mul hx
theorem Same.add {x y u v : Int} (hx : Same x y) (hu : Same u v) :
    Same (x+u) (y+v) := by
  unfold Same at *
  rw [Int.add_emod x u,Int.add_emod y v,hx,hu]
local infix:50 " ≋ " => Same
theorem m_pos : 0 < m := by decide +kernel
theorem m_cast : (m:Int) = modulus := rfl

theorem residue (z : Nat) : ((z % m:Nat):Int) ≋ (z:Int) := by
  rw [Int.natCast_emod,m_cast]
  exact Int.emod_emod _ _

theorem num_ok (a : Fin 4 → Int) (j : Fin 4) :
    (num a j:Int) ≋ a j ∧ num a j < m := by
  have hm := Int.ofNat_lt.mpr m_pos
  have h := Int.emod_nonneg (a j) (Int.ne_of_gt hm)
  have he : (num a j:Int) = a j % (m:Int) := Int.toNat_of_nonneg h
  constructor
  · rw [he,m_cast]
    exact Int.emod_emod _ _
  · apply Int.ofNat_lt.mp
    rw [he]
    exact Int.emod_lt_of_pos _ hm

theorem val_ok (a : Fin 4 → Int) (b : Lane) :
    (val (num a) b:Int) ≋ Fold.val a b ∧ val (num a) b ≤ m := by
  induction b with
  | nil => exact ⟨by rfl, m_pos⟩
  | cons i t ih =>
    cases t with
    | nil => exact ⟨(num_ok a i).1,Nat.le_of_lt (num_ok a i).2⟩
    | cons j t =>
      constructor
      · change (((num a i * val (num a) (j::t)) % m : Nat):Int) ≋
          (a i * Fold.val a (j::t)) % modulus
        apply (residue _).trans
        rw [Int.natCast_mul]
        apply ((num_ok a i).1.mul ih.1).trans
        exact (Int.emod_emod _ _).symm
      · exact Nat.le_of_lt (Nat.mod_lt _ m_pos)

theorem times_ok (c : Int) (t : Nat) (h : t ≤ m) :
    (times c t:Int) ≋ c*(t:Int) := by
  cases c with
  | ofNat k => rw [times,Int.natCast_mul]; exact Same.refl _
  | negSucc k =>
    rw [times,Int.natCast_mul,Int.natCast_sub h,m_cast,Int.negSucc_eq,Int.natCast_succ]
    rw [Int.neg_mul_comm]
    exact Same.mul (Same.refl _) (Int.sub_emod_left _ _)

theorem inner (a : Fin 4 → Int) (ts : List (Lane × Int)) :
    (((ts.map fun t => times t.2 (val (num a) t.1)).sum:Nat):Int) ≋
    (ts.map fun t => t.2*Fold.val a t.1).sum := by
  induction ts with
  | nil => exact Same.refl _
  | cons t ts ih =>
    rw [List.map_cons,List.sum_cons,Int.natCast_add,List.map_cons,List.sum_cons]
    exact ((times_ok t.2 _ (val_ok a t.1).2).trans ((val_ok a t.1).1.mul_left _)).add ih

theorem one_ok (a : Fin 4 → Int) (b : Lane) (ts : List (Lane × Int)) :
    (one (num a) b ts:Int) ≋ Fold.one a b ts := by
  simp only [one,Fold.one,Int.natCast_mul]
  apply ((val_ok a b).1.mul (inner a ts)).trans
  exact (Int.emod_emod _ _).symm

theorem bill_ok (a : Fin 4 → Int) (ts : List Term) (bs : List Lane) :
    (bill (num a) ts bs:Int) ≋ Fold.bill a ts bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold bill Fold.bill at *
    rw [List.map_cons,List.sum_cons,Int.natCast_add,List.map_cons,List.sum_cons]
    exact (one_ok _ _ _).add ih

theorem pay {i : I} {s : Fin 4} {p : Local} {l k t : Nat}
    (h : evaluate i s p l k % m = t) :
    Fold.evaluate i s p l k ≋ (t:Int) := by
  rw [← h]
  apply Same.symm
  exact (residue _).trans (bill_ok _ _ _)

end Thomson.Prism.Route.Fold.U
#print axioms Thomson.Prism.Route.Fold.U.pay
