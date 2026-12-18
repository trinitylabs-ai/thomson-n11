import Stored5A0
import Stored5A1
import Stored5A2
import Stored5A3
import Stored5A4
import Stored5A5
import Stored5A6
import Stored5A7
import Stored5A8
import Stored5A9
import Stored5A10
import Stored5A11
import Stored5A12
import Stored5A13
import Stored5A14
import Stored5A15
import Stored5A16
import Stored5A17
import Stored5A18
import Stored5A19
import Stored5A20
import Stored5A21
namespace Thomson.Radix.Fan.Stage5
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
def data : List (Input × Archive) := [(Wave5.t22,x22), (Wave5.t23,x23), (Wave5.t24,x24), (Wave5.t25,x25), (Wave5.t26,x26), (Wave5.t27,x27), (Wave5.t28,x28), (Wave5.t29,x29), (Wave5.t30,x30), (Wave5.t31,x31), (Wave5.t32,x32), (Wave5.t33,x33), (Wave5.t34,x34), (Wave5.t35,x35), (Wave5.t36,x36), (Wave5.t37,x37), (Wave5.t38,x38), (Wave5.t39,x39), (Wave5.t40,x40), (Wave5.t41,x41), (Wave5.t42,x42), (Wave5.t43,x43), (Wave5.t44,x44), (Wave5.t45,x45), (Wave5.t46,x46), (Wave5.t47,x47), (Wave5.t48,x48), (Wave5.t49,x49), (Wave5.t50,x50), (Wave5.t51,x51), (Wave5.t52,x52)]
def batch := data.flatMap fun e => staged e.1 e.2
theorem linked : ∀ t ∈ data, t.1.valid ∧ safe t.1 t.2 = true := by
  intro t h
  simp only [data,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Wave5.h22,ok22⟩
  · exact ⟨Wave5.h23,ok23⟩
  · exact ⟨Wave5.h24,ok24⟩
  · exact ⟨Wave5.h25,ok25⟩
  · exact ⟨Wave5.h26,ok26⟩
  · exact ⟨Wave5.h27,ok27⟩
  · exact ⟨Wave5.h28,ok28⟩
  · exact ⟨Wave5.h29,ok29⟩
  · exact ⟨Wave5.h30,ok30⟩
  · exact ⟨Wave5.h31,ok31⟩
  · exact ⟨Wave5.h32,ok32⟩
  · exact ⟨Wave5.h33,ok33⟩
  · exact ⟨Wave5.h34,ok34⟩
  · exact ⟨Wave5.h35,ok35⟩
  · exact ⟨Wave5.h36,ok36⟩
  · exact ⟨Wave5.h37,ok37⟩
  · exact ⟨Wave5.h38,ok38⟩
  · exact ⟨Wave5.h39,ok39⟩
  · exact ⟨Wave5.h40,ok40⟩
  · exact ⟨Wave5.h41,ok41⟩
  · exact ⟨Wave5.h42,ok42⟩
  · exact ⟨Wave5.h43,ok43⟩
  · exact ⟨Wave5.h44,ok44⟩
  · exact ⟨Wave5.h45,ok45⟩
  · exact ⟨Wave5.h46,ok46⟩
  · exact ⟨Wave5.h47,ok47⟩
  · exact ⟨Wave5.h48,ok48⟩
  · exact ⟨Wave5.h49,ok49⟩
  · exact ⟨Wave5.h50,ok50⟩
  · exact ⟨Wave5.h51,ok51⟩
  · exact ⟨Wave5.h52,ok52⟩
end Thomson.Radix.Fan.Stage5
