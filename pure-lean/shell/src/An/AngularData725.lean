import Angular725
namespace Thomson.Graph18.Joined.Angular
open Thomson.DelaunayHandoff ThreePhysicalGraphs CompactRoute Real
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option Elab.async true

def fee (p : Points) (mesh : List Face) (rows : List Row)
    (lo hi : Site → ℝ) (nu : Site → Site → ℝ) : ℝ :=
  (∑ i, (lo i - hi i) * (star p mesh i - 2*π)) +
    (rows.map fun j => nu (min j.a j.b) (max j.a j.b) *
      (π - (gamma p j.a j.b j.c + gamma p j.a j.b j.d))).sum

theorem fee_nonneg {p : Points} {mesh : List Face} {rows : List Row}
    (ok : sound mesh rows p) (lo hi : Site → ℝ) (nu : Site → Site → ℝ)
    (hn : ∀ a b, 0 ≤ nu a b) : 0 ≤ fee p mesh rows lo hi nu := by
  apply add_nonneg
  · simp [ok.1]
  · apply List.sum_nonneg
    intro x hx
    obtain ⟨j,hj,e⟩ := List.mem_map.mp hx
    rw [←e]
    exact mul_nonneg (hn _ _) (sub_nonneg.mpr (ok.2 j hj))

def rows725 : List Row := [⟨0,1,2,3,(0, 1, 2),(0, 1, 3)⟩,
  ⟨2,0,1,4,(0, 1, 2),(0, 2, 4)⟩,
  ⟨3,0,1,4,(0, 1, 3),(0, 3, 4)⟩,
  ⟨4,0,2,3,(0, 2, 4),(0, 3, 4)⟩,
  ⟨1,2,0,5,(0, 1, 2),(1, 2, 5)⟩,
  ⟨1,3,0,5,(0, 1, 3),(1, 3, 5)⟩,
  ⟨5,1,2,3,(1, 2, 5),(1, 3, 5)⟩,
  ⟨2,4,0,6,(0, 2, 4),(2, 4, 6)⟩,
  ⟨2,5,1,7,(1, 2, 5),(2, 5, 7)⟩,
  ⟨6,2,4,7,(2, 4, 6),(2, 6, 7)⟩,
  ⟨7,2,5,6,(2, 5, 7),(2, 6, 7)⟩,
  ⟨3,4,0,8,(0, 3, 4),(3, 4, 8)⟩,
  ⟨3,5,1,9,(1, 3, 5),(3, 5, 9)⟩,
  ⟨8,3,4,9,(3, 4, 8),(3, 8, 9)⟩,
  ⟨9,3,5,8,(3, 5, 9),(3, 8, 9)⟩,
  ⟨4,6,2,8,(2, 4, 6),(4, 6, 8)⟩,
  ⟨4,8,3,6,(3, 4, 8),(4, 6, 8)⟩,
  ⟨5,7,2,10,(2, 5, 7),(5, 7, 10)⟩,
  ⟨5,9,3,10,(3, 5, 9),(5, 9, 10)⟩,
  ⟨10,5,7,9,(5, 7, 10),(5, 9, 10)⟩,
  ⟨6,7,2,10,(2, 6, 7),(6, 7, 10)⟩,
  ⟨6,8,4,10,(4, 6, 8),(6, 8, 10)⟩,
  ⟨10,6,7,8,(6, 7, 10),(6, 8, 10)⟩,
  ⟨7,10,5,6,(5, 7, 10),(6, 7, 10)⟩,
  ⟨8,9,3,10,(3, 8, 9),(8, 9, 10)⟩,
  ⟨8,10,6,9,(6, 8, 10),(8, 9, 10)⟩,
  ⟨9,10,5,8,(5, 9, 10),(8, 9, 10)⟩]
theorem rows725_ok : ok Archived725.mesh rows725 = true := by decide +kernel
theorem certified725 {p : Points} (hp : physical p Archived725.mesh) :
    sound Archived725.mesh rows725 p := valid _ rows725_ok hp
theorem charge725 {p : Points} (hp : physical p Archived725.mesh)
    (lo hi : Site → ℝ) (nu : Site → Site → ℝ) (hn : ∀ a b, 0 ≤ nu a b) :
    0 ≤ fee p Archived725.mesh rows725 lo hi nu :=
  fee_nonneg (certified725 hp) lo hi nu hn

def rows1155 : List Row := [⟨0,1,2,3,(0, 1, 2),(0, 1, 3)⟩,
  ⟨2,0,1,4,(0, 1, 2),(0, 2, 4)⟩,
  ⟨3,0,1,4,(0, 1, 3),(0, 3, 4)⟩,
  ⟨4,0,2,3,(0, 2, 4),(0, 3, 4)⟩,
  ⟨1,2,0,5,(0, 1, 2),(1, 2, 5)⟩,
  ⟨1,3,0,6,(0, 1, 3),(1, 3, 6)⟩,
  ⟨5,1,2,6,(1, 2, 5),(1, 5, 6)⟩,
  ⟨6,1,3,5,(1, 3, 6),(1, 5, 6)⟩,
  ⟨2,4,0,7,(0, 2, 4),(2, 4, 7)⟩,
  ⟨2,5,1,7,(1, 2, 5),(2, 5, 7)⟩,
  ⟨7,2,4,5,(2, 4, 7),(2, 5, 7)⟩,
  ⟨3,4,0,8,(0, 3, 4),(3, 4, 8)⟩,
  ⟨3,6,1,9,(1, 3, 6),(3, 6, 9)⟩,
  ⟨8,3,4,9,(3, 4, 8),(3, 8, 9)⟩,
  ⟨9,3,6,8,(3, 6, 9),(3, 8, 9)⟩,
  ⟨4,7,2,10,(2, 4, 7),(4, 7, 10)⟩,
  ⟨4,8,3,10,(3, 4, 8),(4, 8, 10)⟩,
  ⟨10,4,7,8,(4, 7, 10),(4, 8, 10)⟩,
  ⟨5,6,1,9,(1, 5, 6),(5, 6, 9)⟩,
  ⟨5,7,2,10,(2, 5, 7),(5, 7, 10)⟩,
  ⟨9,5,6,10,(5, 6, 9),(5, 9, 10)⟩,
  ⟨10,5,7,9,(5, 7, 10),(5, 9, 10)⟩,
  ⟨6,9,3,5,(3, 6, 9),(5, 6, 9)⟩,
  ⟨7,10,4,5,(4, 7, 10),(5, 7, 10)⟩,
  ⟨8,9,3,10,(3, 8, 9),(8, 9, 10)⟩,
  ⟨8,10,4,9,(4, 8, 10),(8, 9, 10)⟩,
  ⟨9,10,5,8,(5, 9, 10),(8, 9, 10)⟩]
theorem rows1155_ok : ok Archived1155.mesh rows1155 = true := by decide +kernel
theorem certified1155 {p : Points} (hp : physical p Archived1155.mesh) :
    sound Archived1155.mesh rows1155 p := valid _ rows1155_ok hp
theorem charge1155 {p : Points} (hp : physical p Archived1155.mesh)
    (lo hi : Site → ℝ) (nu : Site → Site → ℝ) (hn : ∀ a b, 0 ≤ nu a b) :
    0 ≤ fee p Archived1155.mesh rows1155 lo hi nu :=
  fee_nonneg (certified1155 hp) lo hi nu hn

end
end Thomson.Graph18.Joined.Angular
#print axioms Thomson.Graph18.Joined.Angular.charge725
#print axioms Thomson.Graph18.Joined.Angular.charge1155
#print axioms Thomson.Graph18.Joined.Angular.certified725
#print axioms Thomson.Graph18.Joined.Angular.certified1155
