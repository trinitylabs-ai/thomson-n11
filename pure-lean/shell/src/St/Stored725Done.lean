import Stored725A0
import Stored725A1
import Stored725A2
import Stored725A3
import Stored725A4
import Stored725A5
import Stored725A6
import Stored725A7
import Stored725A8
import Stored725A9
import Stored725A10
import Stored725A11
import Stored725A12
import Stored725A13
import Stored725A14
import Stored725A15
import Stored725A16
import Stored725A17
import Stored725A18
import Stored725A19
import Stored725A20
import Stored725A21
namespace Thomson.Radix.Fan.Stage725
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
def data : List (Input × Archive) := [(Wave725.t22,x22), (Wave725.t23,x23), (Wave725.t24,x24), (Wave725.t25,x25), (Wave725.t26,x26), (Wave725.t27,x27), (Wave725.t28,x28), (Wave725.t29,x29), (Wave725.t30,x30), (Wave725.t31,x31), (Wave725.t32,x32), (Wave725.t33,x33), (Wave725.t34,x34), (Wave725.t35,x35), (Wave725.t36,x36), (Wave725.t37,x37), (Wave725.t38,x38), (Wave725.t39,x39), (Wave725.t40,x40), (Wave725.t41,x41), (Wave725.t42,x42), (Wave725.t43,x43), (Wave725.t44,x44), (Wave725.t45,x45), (Wave725.t46,x46), (Wave725.t47,x47), (Wave725.t48,x48), (Wave725.t49,x49), (Wave725.t50,x50), (Wave725.t51,x51), (Wave725.t52,x52)]
def batch := data.flatMap fun e => staged e.1 e.2
theorem linked : ∀ t ∈ data, t.1.valid ∧ safe t.1 t.2 = true := by
  intro t h
  simp only [data,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Wave725.h22,ok22⟩
  · exact ⟨Wave725.h23,ok23⟩
  · exact ⟨Wave725.h24,ok24⟩
  · exact ⟨Wave725.h25,ok25⟩
  · exact ⟨Wave725.h26,ok26⟩
  · exact ⟨Wave725.h27,ok27⟩
  · exact ⟨Wave725.h28,ok28⟩
  · exact ⟨Wave725.h29,ok29⟩
  · exact ⟨Wave725.h30,ok30⟩
  · exact ⟨Wave725.h31,ok31⟩
  · exact ⟨Wave725.h32,ok32⟩
  · exact ⟨Wave725.h33,ok33⟩
  · exact ⟨Wave725.h34,ok34⟩
  · exact ⟨Wave725.h35,ok35⟩
  · exact ⟨Wave725.h36,ok36⟩
  · exact ⟨Wave725.h37,ok37⟩
  · exact ⟨Wave725.h38,ok38⟩
  · exact ⟨Wave725.h39,ok39⟩
  · exact ⟨Wave725.h40,ok40⟩
  · exact ⟨Wave725.h41,ok41⟩
  · exact ⟨Wave725.h42,ok42⟩
  · exact ⟨Wave725.h43,ok43⟩
  · exact ⟨Wave725.h44,ok44⟩
  · exact ⟨Wave725.h45,ok45⟩
  · exact ⟨Wave725.h46,ok46⟩
  · exact ⟨Wave725.h47,ok47⟩
  · exact ⟨Wave725.h48,ok48⟩
  · exact ⟨Wave725.h49,ok49⟩
  · exact ⟨Wave725.h50,ok50⟩
  · exact ⟨Wave725.h51,ok51⟩
  · exact ⟨Wave725.h52,ok52⟩
end Thomson.Radix.Fan.Stage725
