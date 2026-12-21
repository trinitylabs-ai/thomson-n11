import CompactRoute
namespace Thomson.Graph18.Joined.CompactRoute.Archived725
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def mesh : List Face := [(0, 1, 2),(0, 1, 3),(0, 2, 4),(0, 3, 4),(1, 2, 5),(1, 3, 5),(2, 4, 6),(2, 5, 7),(2, 6, 7),(3, 4, 8),(3, 5, 9),(3, 8, 9),(4, 6, 8),(5, 7, 10),(5, 9, 10),(6, 7, 10),(6, 8, 10),(8, 9, 10)]
def p1 : Reuse.Pose := ((Equiv.swap 2 3).trans ((Equiv.swap 6 8).trans (Equiv.swap 7 9)))
theorem link (t : Fin 1249) (ht : t.val = 725) : mesh = faces t := by
  have u : t = 725 := Fin.ext ht
  subst t
  decide +kernel
def Case_A : Plan := (.branch ⟨2,4,(132858061293),1099511627776⟩ [p1] (.branch ⟨3,4,(132858061293),1099511627776⟩ [] (.branch ⟨5,10,(108107154423),549755813888⟩ [] (.tip 0) (.branch ⟨2,6,(63321740509),274877906944⟩ [p1] (.tip 1) (.tip 2))) (.branch ⟨5,10,(108107154423),549755813888⟩ [] (.branch ⟨6,8,(133074609843),1099511627776⟩ [] (.tip 3) (.tip 4)) (.branch ⟨3,8,(63321740509),274877906944⟩ [] (.branch ⟨6,8,(63321740509),274877906944⟩ [] (.tip 5) (.tip 6)) (.branch ⟨6,8,(63321740509),274877906944⟩ [] (.tip 7) (.tip 8))))) (.branch ⟨5,10,(108107154423),549755813888⟩ [] (.tip 9) (.tip 10)))
def Sliver_E1 : Plan := (.tip 11)
def Sliver_E11 : Plan := (.tip 12)
def Sliver_E12 : Plan := (.tip 13)
def Sliver_E13 : Plan := (.tip 14)
def Sliver_E14 : Plan := (.tip 15)
def Sliver_E3 : Plan := (.tip 16)
def Sliver_E5 : Plan := (.branch ⟨2,5,(43775079301),549755813888⟩ [] (.branch ⟨3,8,(93946464171),549755813888⟩ [] (.branch ⟨3,5,(43775079301),549755813888⟩ [] (.branch ⟨3,4,(9226196205),34359738368⟩ [] (.tip 17) (.tip 18)) (.tip 19)) (.branch ⟨6,8,(93946464171),549755813888⟩ [] (.branch ⟨5,10,(93946464171),549755813888⟩ [] (.branch ⟨3,5,(467059701),137438953472⟩ [] (.branch ⟨3,4,(93946464171),549755813888⟩ [] (.tip 20) (.tip 21)) (.tip 22)) (.branch ⟨3,4,(93946464171),549755813888⟩ [] (.tip 23) (.tip 24))) (.branch ⟨3,5,(-15760335601),549755813888⟩ [] (.tip 25) (.tip 26)))) (.branch ⟨5,10,(93946464171),549755813888⟩ [] (.branch ⟨6,8,(118256251819),1099511627776⟩ [] (.branch ⟨3,4,(33615955369),1099511627776⟩ [] (.tip 27) (.tip 28)) (.tip 29)) (.branch ⟨3,4,(93946464171),549755813888⟩ [] (.tip 30) (.tip 31))))
def Sliver_E6 : Plan := (.branch ⟨5,10,(93946464171),549755813888⟩ [] (.branch ⟨6,8,(93946464171),549755813888⟩ [] (.branch ⟨3,5,(14572500775),549755813888⟩ [] (.branch ⟨2,4,(131103873781),1099511627776⟩ [] (.tip 32) (.tip 33)) (.tip 34)) (.branch ⟨3,5,(14572500775),549755813888⟩ [] (.tip 35) (.tip 36))) (.branch ⟨3,8,(93946464171),549755813888⟩ [] (.branch ⟨3,4,(13521826175),68719476736⟩ [] (.tip 37) (.tip 38)) (.branch ⟨3,4,(163085626585),1099511627776⟩ [] (.branch ⟨6,8,(93946464171),549755813888⟩ [] (.branch ⟨2,4,(107584041933),549755813888⟩ [] (.branch ⟨2,6,(128797899965),549755813888⟩ [] (.tip 39) (.tip 40)) (.tip 41)) (.branch ⟨2,6,(93946464171),549755813888⟩ [] (.tip 42) (.branch ⟨2,4,(107584041933),549755813888⟩ [] (.tip 43) (.tip 44)))) (.tip 45))))
def Sliver_E7 : Plan := (.tip 46)
def plan : Plan := (.branch ⟨0,1,(-7638104968020361),72057594037927936⟩ [] (.tip 53)
    (.branch ⟨0,4,(-7638104968020361),72057594037927936⟩ [] (.tip 52)
    (.branch ⟨1,5,(-7638104968020361),72057594037927936⟩ [] (.tip 51)
    (.branch ⟨2,7,(-7638104968020361),72057594037927936⟩ [p1] (.tip 50)
    (.branch ⟨4,6,(-7638104968020361),72057594037927936⟩ [p1] (.tip 49)
    (.branch ⟨5,7,(-7638104968020361),72057594037927936⟩ [p1] (.tip 48)
    (.branch ⟨7,10,(-7638104968020361),72057594037927936⟩ [p1] (.tip 47)
    (.branch ⟨0,2,(-7638104968020361),72057594037927936⟩ [p1] Sliver_E1
    (.branch ⟨1,2,(-7638104968020361),72057594037927936⟩ [p1] Sliver_E3
    (.branch ⟨2,4,(-7638104968020361),72057594037927936⟩ [p1] Sliver_E5
    (.branch ⟨2,5,(-7638104968020361),72057594037927936⟩ [p1] Sliver_E6
    (.branch ⟨2,6,(-7638104968020361),72057594037927936⟩ [p1] Sliver_E7
    (.branch ⟨5,10,(-7638104968020361),72057594037927936⟩ [] Sliver_E11
    (.branch ⟨6,7,(-7638104968020361),72057594037927936⟩ [p1] Sliver_E12
    (.branch ⟨6,8,(-7638104968020361),72057594037927936⟩ [] Sliver_E13
    (.branch ⟨6,10,(-7638104968020361),72057594037927936⟩ [p1] Sliver_E14
    Case_A))))))))))))))))
theorem structure_ok : valid mesh plan [] = true := by decide +kernel
theorem leafCount : (routes plan []).length = 54 := by decide +kernel
theorem cover {p : Configuration 11} (hc : Registered.Cell 725 p) :
    Reaches mesh plan [] p := register link structure_ok hc
theorem ofLeaves {p : Configuration 11} (hc : Registered.Cell 725 p)
    (h : ∀ u ∈ routes plan [], ∀ x : Configuration 11, physical x mesh →
      Inside x u.2 → comparisonU < energy x) : comparisonU < energy p :=
  discharge (cover hc) h
end Thomson.Graph18.Joined.CompactRoute.Archived725
#print axioms Thomson.Graph18.Joined.CompactRoute.Archived725.link
#print axioms Thomson.Graph18.Joined.CompactRoute.Archived725.structure_ok
#print axioms Thomson.Graph18.Joined.CompactRoute.Archived725.leafCount
#print axioms Thomson.Graph18.Joined.CompactRoute.Archived725.cover
#print axioms Thomson.Graph18.Joined.CompactRoute.Archived725.ofLeaves
