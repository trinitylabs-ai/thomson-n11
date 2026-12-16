import Full259
import Star18
import StarPrice
import Projected

namespace Thomson.Graph18
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Real
set_option maxHeartbeats 2000000

private theorem outer259 {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {i j : Fin 11} (h : i ≠ j) (hl : 2*h18-1 ≤ dot (p i) (p j)) :
    Inside left18 right18 (dot (p i) (p j)) := by
  have hc : dot (p i) (p j) ≤ 5667263/10000000 := by
    rcases lt_or_gt_of_ne h with h | h
    · exact hp.2.2.2.2.2.1 i j h
    · rw [dot_comm']; exact hp.2.2.2.2.2.1 j i h
  unfold h18 at hl
  unfold Inside
  norm_num [left18,right18]
  constructor <;> linarith only [hc,hl]

theorem all_star_bounds : StarBounds 3753 1321 1854 := by
  intro p fs hp f hf i j k hi hj hk hij hik hjk
  have A := Linear.ofTrace Linear.starA Linear.wAll Linear.payAll
  have ha := Linear.face A hp hf hi hj hk hij hik hjk
  obtain ⟨hy,hg⟩ := face_bounds hp hf hi hj hk
  have hz := (face_bounds hp hf hi hk hj).1
  let x := dot (p j) (p k)
  let y := dot (p i) (p j)
  let z := dot (p i) (p k)
  have h' : 0 ≤ shifted h18 x y z := by
    have perm : shifted h18 x y z = shifted h18 y z x := by unfold shifted; ring
    rw [perm]; exact hg
  have hb := Normal.both hy (outer259 hp hij hy) hz (outer259 hp hik hz) h'
  change 1000 * arccos (cosGap p i j k) - 1100 * dot (p i) (p j) - 1100 * dot (p i) (p k) ≤ 1321 ∧
    1200 * arccos (cosGap p i j k) - 780 * dot (p i) (p j) - 780 * dot (p i) (p k) ≤ 1854 at hb
  norm_num [Linear.starA,Linear.fee] at ha
  refine ⟨?_,?_,?_⟩ <;> push_cast
  · linarith only [ha]
  · linarith only [hb.1]
  · linarith only [hb.2]

theorem three_closed (g : ℕ) (hg : g ∈ [271,962,966]) (p : Configuration 11)
    (h : Registered.Cell g p) : False := by
  apply star g hg p h all_star_bounds
  norm_num
  linarith only [Real.pi_gt_d4]

def geom11 : Finset ℕ := {0,18,20,45,78,79,101,259,271,962,966}

theorem eleven_closed (g : ℕ) (hg : g ∈ geom11) (p : Configuration 11)
    (h : Registered.Cell g p) : False := by
  by_cases h1 : g ∈ [0,18,20,45,78,79,101]
  · exact seven_closed g h1 p h
  by_cases h2 : g = 259
  · subst g; exact Belt.exclude p h
  apply three_closed g _ p h
  simp only [geom11,Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil] at hg h1 ⊢
  tauto

def left33 : Finset ℕ := degreeSixIds.toFinset \ geom11

theorem card33 : left33.card = 33 := by decide +kernel

theorem assemble33 (rest : GraphObligations left33) : GraphObligations degreeSixIds.toFinset := by
  intro g hg p hp he hc
  by_cases h : g ∈ geom11
  · exact eleven_closed g h p hc
  · exact rest g (Finset.mem_sdiff.mpr ⟨hg,h⟩) p hp he hc
end Thomson.Graph18
#print axioms Thomson.Graph18.eleven_closed
#print axioms Thomson.Graph18.assemble33
