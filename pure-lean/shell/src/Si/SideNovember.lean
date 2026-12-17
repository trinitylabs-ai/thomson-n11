import SideReady73
import SideAllPrefix
import PairOnly

namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff Thomson.DelaunayHandoff.RootCover Thomson.Prism.Route.Cash73

theorem prefixBoth : Band (69 / 100) (1170599 / 1600000) :=
  physical73 ready73 Thomson.Radix.PairPaid.prices allSidePrefix

theorem november : Band (69 / 100) (14630727 / 20000000) := by
  intro p hmin hlo hhi
  exact prefixBoth p hmin hlo (hhi.trans (by norm_num))

theorem bridge : Band (14630727 / 20000000) (1170599 / 1600000) := by
  intro p hmin hlo hhi
  exact prefixBoth p hmin (le_trans (by norm_num) hlo) hhi

theorem attachPrefix (h : Band (1/10^4) (69/100)) :
    Band (1/10^4) (1170599/1600000) := band_join h prefixBoth

end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.november
#print axioms Thomson.PackedShell.Stencil.bridge
#print axioms Thomson.PackedShell.Stencil.prefixBoth
#print axioms Thomson.PackedShell.Stencil.attachPrefix
