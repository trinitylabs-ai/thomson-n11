import ShellPhysicalKLFirst
import ShellPhysicalKLOthers
import ShellPhysicalNativeInt

namespace Thomson.Frame33.KL
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def bank : List Entry := [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54]

theorem push {e : Entry} {xs : List Entry} (he : valid e) (hx : ∀ w ∈ xs, valid w) :
    ∀ w ∈ e :: xs, valid w := by
  intro w hw
  cases hw with
  | head => exact he
  | tail _ h => exact hx _ h

theorem valid_bank : ∀ e ∈ bank, valid e := by
  unfold bank
  exact push valid0 (push valid1 (push valid2 (push valid3 (push valid4 (push valid5 (push valid6 (push valid7 (push valid8 (push valid9 (push valid10 (push valid11 (push valid12 (push valid13 (push valid14 (push valid15 (push valid16 (push valid17 (push valid18 (push valid19 (push valid20 (push valid21 (push valid22 (push valid23 (push valid24 (push valid25 (push valid26 (push valid27 (push valid28 (push valid29 (push valid30 (push valid31 (push valid32 (push valid33 (push valid34 (push valid35 (push valid36 (push valid37 (push valid38 (push valid39 (push valid40 (push valid41 (push valid42 (push valid43 (push valid44 (push valid45 (push valid46 (push valid47 (push valid48 (push valid49 (push valid50 (push valid51 (push valid52 (push valid53 (push valid54 (by simp)))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem length_eq : bank.length = 55 := by decide +kernel
theorem in_bank (n : Fin 55) : n.val < bank.length := by rw [length_eq];exact n.isLt
def pick (n : Fin 55) := bank[n.val]'(in_bank n)

theorem valid_pick (n : Fin 55) : valid (pick n) :=
  valid_bank (pick n) (List.getElem_mem (in_bank n))

theorem indexing : ∀ n : Fin 55,
    (pick n).i = (Native.row n).i ∧ (pick n).j = (Native.row n).j :=
  by decide +kernel

end Thomson.Frame33.KL
#print axioms Thomson.Frame33.KL.valid_pick
#print axioms Thomson.Frame33.KL.indexing
