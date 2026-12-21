import S725C000
import S725C036
import S725C072
import S725C108
import S725C144
import S725C180
import S725C216
import S725C252
import S725C288
import S725C324
import S725C360
import S725C396
namespace ExactSoc
set_option maxRecDepth 14000
set_option maxHeartbeats 12000000
def rows := S725C000.group ++ S725C036.group ++ S725C072.group ++ S725C108.group ++ S725C144.group ++ S725C180.group ++ S725C216.group ++ S725C252.group ++ S725C288.group ++ S725C324.group ++ S725C360.group ++ S725C396.group
theorem all402 : rows.map Record.idx = List.range 402 ∧ rows.all accept = true := by
  constructor
  · decide +kernel
  · simp only [rows,List.all_append,S725C000.ok,S725C036.ok,S725C072.ok,S725C108.ok,S725C144.ok,S725C180.ok,S725C216.ok,S725C252.ok,S725C288.ok,S725C324.ok,S725C360.ok,S725C396.ok,Bool.and_self]
end ExactSoc
#print axioms ExactSoc.all402
