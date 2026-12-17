import SideSharpBill
namespace Thomson.Prism.Route.Cash73

/-- Keep the large evaluation opaque at the call site: compare the list and amount
independently, with both final arguments exactly as in the conclusion. -/
theorem joinList (i : I) (a b c : List Panel) (u v w : Int)
    (hu : value i a u) (hv : value i b v)
    (hl : a ++ b = c) (hz : summed u v = w) : value i c w := by
  subst c
  subst w
  exact merge hu hv
end Thomson.Prism.Route.Cash73
#print axioms Thomson.Prism.Route.Cash73.joinList
