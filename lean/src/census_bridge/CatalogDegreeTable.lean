import census_bridge.CatalogDegreeTableData
import GlobalHandoff
import familyA.PhysicalThree

namespace Thomson.DelaunayHandoff.CatalogDegreeTable

open ThreePhysicalGraphs

/-- The literal triple in face slot k, decoded from three base-11 vertex digits. -/
def faceAt (g : Fin 1249) (k : Nat) : Face :=
  let w := faceWord g / 1331^k
  (⟨w % 11, Nat.mod_lt _ (by decide)⟩,
   ⟨w / 11 % 11, Nat.mod_lt _ (by decide)⟩,
   ⟨w / 121 % 11, Nat.mod_lt _ (by decide)⟩)

def faces (g : Fin 1249) : List Face := (List.range 18).map (faceAt g)
def hasVertex (f : Face) (i : Fin 11) : Bool := f.1 == i || f.2.1 == i || f.2.2 == i
def neighbors (fs : List Face) (i : Fin 11) : Finset (Fin 11) :=
  Finset.univ.filter (fun j => i != j && fs.any (fun f => hasVertex f i && hasVertex f j))

/-- Edge degree is computed from all the face triples at the same catalog ID. -/
def maxDegreeLE6 (g : Fin 1249) : Prop := ∀ v, (neighbors (faces g) v).card ≤ 6

def witness (g : Fin 1249) : Fin 11 := ⟨(witnessVertex g)%11, Nat.mod_lt _ (by decide)⟩

def passes (g : Fin 1249) : Bool :=
  degreeSixIds.contains g.val || 6 < (neighbors (faces g) (witness g)).card

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def block (k : Nat) : Bool :=
  (List.range 16).all (fun j => if he : 16*k+j < 1249 then passes ⟨16*k+j,he⟩ else true)

private theorem b0 : block 0 = true := by decide +kernel
private theorem b1 : block 1 = true := by decide +kernel
private theorem b2 : block 2 = true := by decide +kernel
private theorem b3 : block 3 = true := by decide +kernel
private theorem b4 : block 4 = true := by decide +kernel
private theorem b5 : block 5 = true := by decide +kernel
private theorem b6 : block 6 = true := by decide +kernel
private theorem b7 : block 7 = true := by decide +kernel
private theorem b8 : block 8 = true := by decide +kernel
private theorem b9 : block 9 = true := by decide +kernel
private theorem b10 : block 10 = true := by decide +kernel
private theorem b11 : block 11 = true := by decide +kernel
private theorem b12 : block 12 = true := by decide +kernel
private theorem b13 : block 13 = true := by decide +kernel
private theorem b14 : block 14 = true := by decide +kernel
private theorem b15 : block 15 = true := by decide +kernel
private theorem b16 : block 16 = true := by decide +kernel
private theorem b17 : block 17 = true := by decide +kernel
private theorem b18 : block 18 = true := by decide +kernel
private theorem b19 : block 19 = true := by decide +kernel
private theorem b20 : block 20 = true := by decide +kernel
private theorem b21 : block 21 = true := by decide +kernel
private theorem b22 : block 22 = true := by decide +kernel
private theorem b23 : block 23 = true := by decide +kernel
private theorem b24 : block 24 = true := by decide +kernel
private theorem b25 : block 25 = true := by decide +kernel
private theorem b26 : block 26 = true := by decide +kernel
private theorem b27 : block 27 = true := by decide +kernel
private theorem b28 : block 28 = true := by decide +kernel
private theorem b29 : block 29 = true := by decide +kernel
private theorem b30 : block 30 = true := by decide +kernel
private theorem b31 : block 31 = true := by decide +kernel
private theorem b32 : block 32 = true := by decide +kernel
private theorem b33 : block 33 = true := by decide +kernel
private theorem b34 : block 34 = true := by decide +kernel
private theorem b35 : block 35 = true := by decide +kernel
private theorem b36 : block 36 = true := by decide +kernel
private theorem b37 : block 37 = true := by decide +kernel
private theorem b38 : block 38 = true := by decide +kernel
private theorem b39 : block 39 = true := by decide +kernel
private theorem b40 : block 40 = true := by decide +kernel
private theorem b41 : block 41 = true := by decide +kernel
private theorem b42 : block 42 = true := by decide +kernel
private theorem b43 : block 43 = true := by decide +kernel
private theorem b44 : block 44 = true := by decide +kernel
private theorem b45 : block 45 = true := by decide +kernel
private theorem b46 : block 46 = true := by decide +kernel
private theorem b47 : block 47 = true := by decide +kernel
private theorem b48 : block 48 = true := by decide +kernel
private theorem b49 : block 49 = true := by decide +kernel
private theorem b50 : block 50 = true := by decide +kernel
private theorem b51 : block 51 = true := by decide +kernel
private theorem b52 : block 52 = true := by decide +kernel
private theorem b53 : block 53 = true := by decide +kernel
private theorem b54 : block 54 = true := by decide +kernel
private theorem b55 : block 55 = true := by decide +kernel
private theorem b56 : block 56 = true := by decide +kernel
private theorem b57 : block 57 = true := by decide +kernel
private theorem b58 : block 58 = true := by decide +kernel
private theorem b59 : block 59 = true := by decide +kernel
private theorem b60 : block 60 = true := by decide +kernel
private theorem b61 : block 61 = true := by decide +kernel
private theorem b62 : block 62 = true := by decide +kernel
private theorem b63 : block 63 = true := by decide +kernel
private theorem b64 : block 64 = true := by decide +kernel
private theorem b65 : block 65 = true := by decide +kernel
private theorem b66 : block 66 = true := by decide +kernel
private theorem b67 : block 67 = true := by decide +kernel
private theorem b68 : block 68 = true := by decide +kernel
private theorem b69 : block 69 = true := by decide +kernel
private theorem b70 : block 70 = true := by decide +kernel
private theorem b71 : block 71 = true := by decide +kernel
private theorem b72 : block 72 = true := by decide +kernel
private theorem b73 : block 73 = true := by decide +kernel
private theorem b74 : block 74 = true := by decide +kernel
private theorem b75 : block 75 = true := by decide +kernel
private theorem b76 : block 76 = true := by decide +kernel
private theorem b77 : block 77 = true := by decide +kernel
private theorem b78 : block 78 = true := by decide +kernel

private theorem blocks (k : Fin 79) : block k.val = true := by
  fin_cases k
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b22
  · exact b23
  · exact b24
  · exact b25
  · exact b26
  · exact b27
  · exact b28
  · exact b29
  · exact b30
  · exact b31
  · exact b32
  · exact b33
  · exact b34
  · exact b35
  · exact b36
  · exact b37
  · exact b38
  · exact b39
  · exact b40
  · exact b41
  · exact b42
  · exact b43
  · exact b44
  · exact b45
  · exact b46
  · exact b47
  · exact b48
  · exact b49
  · exact b50
  · exact b51
  · exact b52
  · exact b53
  · exact b54
  · exact b55
  · exact b56
  · exact b57
  · exact b58
  · exact b59
  · exact b60
  · exact b61
  · exact b62
  · exact b63
  · exact b64
  · exact b65
  · exact b66
  · exact b67
  · exact b68
  · exact b69
  · exact b70
  · exact b71
  · exact b72
  · exact b73
  · exact b74
  · exact b75
  · exact b76
  · exact b77
  · exact b78

theorem mem_degreeSixIds {g : Fin 1249} (h : ∀ v, (neighbors (faces g) v).card ≤ 6) :
    g.val ∈ degreeSixIds.toFinset := by
  have hk : g.val/16 < 79 := by omega
  have hj : g.val%16 < 16 := Nat.mod_lt _ (by decide)
  have he : 16*(g.val/16)+g.val%16 = g.val := Nat.div_add_mod _ _
  have hv' := List.all_eq_true.mp (blocks ⟨g.val/16,hk⟩) (g.val%16) (List.mem_range.mpr hj)
  have hv : passes g = true := by simpa only [he, g.isLt, dite_true] using hv'
  have hd := h (witness g)
  simpa [passes, Nat.not_lt.mpr hd] using hv

end Thomson.DelaunayHandoff.CatalogDegreeTable
#print axioms Thomson.DelaunayHandoff.CatalogDegreeTable.mem_degreeSixIds
