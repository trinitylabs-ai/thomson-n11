import ShellPhysicalInteger
namespace Thomson.Frame33
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def slot (i : Fin 11) (j : Fin 3) : Nat := 3 * i.val + j.val
theorem slots (i : Fin 11) (j : Fin 3) : slot i j < rows.length := by
  have h : rows.length = 33 := by decide +kernel
  rw [h]
  unfold slot
  omega

def atRow (i : Fin 11) (j : Fin 3) : Row := rows[slot i j]'(slots i j)
theorem table_index : ∀ i : Fin 11, ∀ j : Fin 3, (atRow i j).id = slot i j := by
  decide +kernel

theorem atRow_mem (i : Fin 11) (j : Fin 3) : atRow i j ∈ rows :=
  List.getElem_mem (slots i j)

theorem atRow_valid (i : Fin 11) (j : Fin 3) :
    0 < (atRow i j).d ∧ (atRow i j).a.length = 19 ∧
    (atRow i j).c.natAbs ≤ (atRow i j).d.natAbs ∧
    (atRow i j).wx.natAbs + (atRow i j).wy.natAbs + (atRow i j).wz.natAbs ≤
      (atRow i j).d.natAbs := by
  have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp rows_valid _ (atRow_mem i j))
  exact of_decide_eq_true h.1

theorem indexed_checked (i k : Fin 11) (j l : Fin 3) :
    (defect (atRow i j) (atRow k l)).natAbs * (10^16 : Int) ≤
      allowance * (atRow i j).d * (atRow k l).d := by
  have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp rows_valid _ (atRow_mem i j))
  have g := List.all_eq_true.mp h.2 _ (atRow_mem k l)
  exact of_decide_eq_true g

/-- Each row actually encodes the corresponding component of w × P.
Different Cartesian coordinates may be stored with different denominators. -/
theorem rot_data : ∀ i : Fin 11,
    let a := atRow i 0
    let b := atRow i 1
    let c := atRow i 2
    a.x = 0 ∧ a.y*c.d = c.c*a.d ∧ a.z*b.d = -b.c*a.d ∧
    b.x*c.d = -c.c*b.d ∧ b.y = 0 ∧ b.z*a.d = a.c*b.d ∧
    c.x*b.d = b.c*c.d ∧ c.y*a.d = -a.c*c.d ∧ c.z = 0 := by
  decide +kernel

end Thomson.Frame33
#print axioms Thomson.Frame33.indexed_checked
#print axioms Thomson.Frame33.rot_data
