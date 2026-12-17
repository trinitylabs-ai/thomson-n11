import PrismColumn
/-! Join adjacent blocks on a fixed scatter plan without redoing any square.
Result terms contain no duplicate literals. -/
namespace Thomson.Prism.Route

def summed (x y : Int) := (x+y) % (Cycle.modulus 384 23557:Int)
theorem Run.append {g : Scatter.Plan} {z : Nat} {m : Basis}
    {l r : List Nat} {x y : Int} (hl : Run g z m l x) (hr : Run g z m r y) :
    Run g z m (l++r) (summed x y) := by
  constructor
  · simp only [List.all_append,hl.fit,hr.fit,Bool.and_self]
  · rw [summed,←hl.sum,←hr.sum]
    simp only [sqtr,Scatter.sumSq,List.map_append,List.sum_append]
    exact Int.add_emod _ _ _

theorem Run.reduce {g : Scatter.Plan} {z : Nat} {m : Basis}
    {l : List Nat} {x y : Int} (hl : Run g z m l x) (he : x=y) :
    Run g z m l y := he ▸ hl
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.Run.append
