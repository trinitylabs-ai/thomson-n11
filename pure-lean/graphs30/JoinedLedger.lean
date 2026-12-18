import ScalarBank
import Link18

/- Shared integer accounting for a new face price fitted separately per mesh.
Only the 16 already checked harmonic kernels and the non-edge bounds are
imported from the earlier price. All rates on the face side are paid anew. -/
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Price13 Thomson.Price13.Poly Real
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def basis (r : List ℤ) : P := totalP r (List.range r.length)
def code (k : ℕ) : P :=
  let e := rates.edges.getD k default
  plus (basis (globalRow rates e.a e.b))
    (if e.a = 0 then basis rates.star01 else scale e.rims (basis rates.star11))
def sized (k : ℕ) : Bool :=
  let e := rates.edges.getD k default
  decide ((globalRow rates e.a e.b).length = 8)
def fits (f : Triangle) : Bool :=
  let r := rates.faces.getD f.kind default
  sized r.x && sized r.y && sized r.z
def worth (m : Chart) (z : ℤ) : Bool :=
  decide (S * ((40596450508190617:ℤ) * 2^101 * 10^5) <
    z * (2^101 * 10^20) + S * ((m.others.map (nonCredit rates)).sum -
      fullCost rates m - starCost rates m))

theorem basis_val (t : ℝ) (r : List ℤ) (h : r.length = 8) :
    val t (basis r) = 128 * series r t :=
  tsVal _ _ _ (by intro k hk; rw [h] at hk; exact List.mem_range.mp hk)

theorem code_val (t : ℝ) {k : ℕ} (h : sized k = true) :
    val t (code k) =
      128 * (series (globalRow rates (rates.edges.getD k default).a
        (rates.edges.getD k default).b) t + radiusPrice rates (rates.edges.getD k default) t) := by
  have r := of_decide_eq_true (show decide ((globalRow rates (rates.edges.getD k default).a
    (rates.edges.getD k default).b).length = 8) = true from h)
  simp only [code,sumVal,basis_val t _ r,radiusPrice]
  by_cases s : (rates.edges.getD k default).a = 0
  · rw [if_pos s,if_pos s,basis_val t rates.star01 (by decide +kernel)]
    ring
  · rw [if_neg s,if_neg s,scVal,basis_val t rates.star11 (by decide +kernel),Int.cast_natCast]
    ring

noncomputable section
def price (p : Configuration 11) (k a b : ℕ) : ℝ :=
  cutPay (code k) (xy p a b)
def packet (p : Configuration 11) (f : Triangle) : ℝ :=
  let r := rates.faces.getD f.kind default
  price p r.x f.j f.k + price p r.y f.k f.i + price p r.z f.i f.j

theorem paid_edge {p : Configuration 11} (h : OnUnitSphere p)
    (m : Chart) (a b c k : ℕ) (ok : sized k = true) :
    price p k b c * unitScale =
      S * ((edgeValue rates m p a b c k).amount -
           (edgeValue rates m p a b c k).legendre -
           (edgeValue rates m p a b c k).spoke) := by
  have hs : sqDistance (p (node b)) (p (node c)) = 2-2*xy p b c :=
    sqDistance_eq_two_sub_dot (h _) (h _)
  simp only [price,cutPay,code_val _ ok,edgeValue,coulomb,hs]
  norm_num [unitScale,D,S]
  ring

theorem paid_face {p : Configuration 11} (h : OnUnitSphere p)
    (m : Chart) (f : Triangle) (ok : fits f = true) :
    packet p f * unitScale =
      S * ((faceValue rates m p f).amount -
           (faceValue rates m p f).legendre -
           (faceValue rates m p f).spoke) := by
  simp only [fits,Bool.and_eq_true] at ok
  simp only [packet,faceValue,addThree,add_mul]
  rw [paid_edge h m f.i _ _ _ ok.1.1,paid_edge h m f.j _ _ _ ok.1.2,paid_edge h m f.k _ _ _ ok.2]
  ring

theorem paid_faces {p : Configuration 11} (h : OnUnitSphere p)
    (m : Chart) (fs : List Triangle) (ok : fs.all fits = true) :
    (fs.map (packet p)).sum * unitScale =
      S * (total fs (evaluate rates m p).face Entry.amount -
       total fs (evaluate rates m p).face Entry.legendre -
       total fs (evaluate rates m p).face Entry.spoke) := by
  induction fs with
  | nil => simp [total]
  | cons f fs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    rw [List.map_cons,List.sum_cons,add_mul,paid_face h m f ok.1,ih ok.2]
    simp only [total,evaluate,List.map_cons,List.sum_cons]
    ring

theorem paid_others (p : Configuration 11) (m : Chart) (es : List Side)
    (h : ∀ e ∈ es, (nonCredit rates e:ℝ) ≤ Price13.residual (otherValue rates p e)) :
    ((es.map (nonCredit rates)).sum:ℤ) ≤
      total es (evaluate rates m p).other Entry.amount -
      total es (evaluate rates m p).other Entry.legendre -
      total es (evaluate rates m p).other Entry.spoke := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    have a := h e List.mem_cons_self
    have b := ih fun i hi => h i (List.mem_cons_of_mem e hi)
    simp only [Price13.residual,total,evaluate,otherValue,List.map_cons,List.sum_cons,Int.cast_add,
      sub_zero] at a b ⊢
    linarith only [a,b]

theorem score_ok {m : Chart} {z : ℤ} (hw : worth m z = true) :
    (S:ℝ) * (comparisonU * unitScale) <
      z * unitScale + (S:ℝ) * (((m.others.map (nonCredit rates)).sum:ℤ) -
        (fullCost rates m:ℝ) - (starCost rates m:ℝ)) := by
  have h : S * ((40596450508190617:ℤ) * 2^101 * 10^5) <
      z * (2^101 * 10^20) + S * ((m.others.map (nonCredit rates)).sum -
      fullCost rates m - starCost rates m) := of_decide_eq_true hw
  have ht : (40596450508190617:ℝ) * 2^101 * 10^5 = comparisonU * unitScale := by
    norm_num [comparisonU,unitScale]
  rw [← ht]
  unfold unitScale
  exact_mod_cast h

theorem on_chart {p : Configuration 11} {g : ℕ} (hg : g ∈ chosen)
    (hp : physical p ((chart g).faces.map asFace))
    {z : ℤ} (hw : worth (chart g) z = true) (hf : (chart g).faces.all fits = true)
    (hn : (z:ℝ) ≤ ((chart g).faces.map (packet p)).sum) :
    comparisonU < energy p := by
  have h1 := paid_faces hp.1 (chart g) _ hf
  have h2 := paid_others p (chart g) (chart g).others (fun _ he => allNonedges hg hp he)
  have h3 := Block.global_bound g hg hp.1
  have h4 := Block.star_bound g hg hp.1
  have h5 := partition_all g hg p
  have h6 := score_ok hw
  have pos : 0 < unitScale := by unfold unitScale; positivity
  have h0 := mul_le_mul_of_nonneg_right hn pos.le
  unfold combined at h3 h4 h5
  norm_num only [S,Int.cast_ofNat] at h1 h6
  apply lt_of_mul_lt_mul_right _ pos.le
  linarith only [h1,h2,h3,h4,h5,h6,h0]

theorem registered {g : ℕ} (hg : g ∈ chosen)
    {z : ℤ} (hw : worth (chart g) z = true) (hf : (chart g).faces.all fits = true)
    (h : ∀ p, physical p ((chart g).faces.map asFace) →
      (z:ℝ) ≤ ((chart g).faces.map (packet p)).sum)
    (x : Configuration 11) (hc : Registered.Cell g x) : comparisonU < energy x := by
  obtain ⟨t,ht,σ,hp⟩ := hc
  rw [← registration g hg t ht] at hp
  have win := on_chart hg hp hw hf (h _ hp)
  rwa [energy_reindex] at win

end
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.registered
