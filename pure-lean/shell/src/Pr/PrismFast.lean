import PrismColumn
import ScatterFastCheck
namespace Thomson.Prism.Route
def fastAim (a : Book) (m : Basis) (i : I) (g : Scatter.Plan) :=
  Scatter.fast m.n g (fun j => hash a i (key m j))
theorem cases3 (i : I) : i = 0 ∨ i = 1 ∨ i = 2 := by
  exact (by decide +kernel : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
end Thomson.Prism.Route
