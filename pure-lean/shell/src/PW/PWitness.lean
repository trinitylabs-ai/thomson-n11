import PBound
import PSide773
import PSide1298
import PExact
namespace PWitness
theorem a537 : PFrame.Goal BoxFirst537.row.poly PExact.source :=
  PFrame.sound PExact.exact537
theorem a773 : PFrame.Goal PSide773.row.poly PSide773.src :=
  PFrame.sound PSide773.exact773
theorem no_pass1298 : PFrame.check PSide1298.row.poly PSide1298.src PSide1298.dom = false :=
  PSide1298.guard_failed
end PWitness
#print axioms PWitness.a537
#print axioms PWitness.a773
#print axioms PWitness.no_pass1298
