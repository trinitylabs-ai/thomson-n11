import SingleStar725

/- Kernel check of positional dispatch for the actual 402 SOC records.
   The abstract panel list is allowed to depend on the physical configuration.
   It does not depend on the price row. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Star
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open ExactSoc Thomson.Label725 Finset
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 32000
set_option Elab.async false

def uniquePivots : List Tail → Bool
  | [] => true
  | t :: ts => ts.all (fun z => decide (z.q ≠ t.q)) && uniquePivots ts

theorem raw_keys :
    ExactSoc.rows.all (fun r => uniquePivots r.ch) = true := by decide +kernel

abbrev Panel := ℕ × Kernel
def tagged (F : ExactSoc.Witness) (t : Tail) : Panel := (t.n, F t)

theorem assign (ts : List Tail) (hs : uniquePivots ts = true)
    (xs : List Panel) (hn : ts.map Tail.n = xs.map Prod.fst) :
    ∃ F : ExactSoc.Witness, ts.map (tagged F) = xs := by
  induction ts generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨fun _ _ _ => 0,rfl⟩
    | cons => simp at hn
  | cons t ts ih =>
    cases xs with
    | nil => simp at hn
    | cons x xs =>
      simp only [List.map_cons,List.cons.injEq] at hn
      simp only [uniquePivots,Bool.and_eq_true,List.all_eq_true] at hs
      obtain ⟨F,hF⟩ := ih hs.2 xs hn.2
      let G : ExactSoc.Witness := fun z => if z.q = t.q then x.2 else F z
      have first : tagged G t = x := by simp [tagged,G,hn.1]
      have rest' : ts.map (tagged G) = ts.map (tagged F) := by
        apply List.map_congr_left
        intro z hz
        have q : z.q ≠ t.q := of_decide_eq_true (hs.1 z hz)
        simp only [tagged,G,if_neg q]
      exact ⟨G, by rw [List.map_cons,first,rest',hF]⟩

def positive (x : Panel) : Prop := OK ⟨0,x.1,0,0,0⟩ x.2
def bill (x : Panel) := ∑ i ∈ range x.1, x.2 (i+1) (i+1)

structure Shared (x : Config) (b q : ℝ) (ps : List Panel) : Prop where
  widths : ps.map Prod.fst = ExactSoc.shape
  valid : ∀ u ∈ ps, positive u
  total : b + (ps.map bill).sum ≤ energy x - q

theorem serve {x : Config} {b q : ℝ} {ps : List Panel} (h : Shared x b q ps) :
    ∀ r ∈ ExactSoc.rows, ∃ F : ExactSoc.Witness,
      r.ch.map (tagged F) = ps ∧ ∃ c : Cold r x, c.base = b ∧ c.polynomials = q ∧
      ∀ E a : ℝ, single r E a c.K = single r E a F := by
  intro r hr
  have hk : uniquePivots r.ch = true := List.all_eq_true.mp raw_keys r hr
  have hw := (ExactSoc.accepts r (List.all_eq_true.mp ExactSoc.all402.2 r hr)).2.1
  obtain ⟨F,hF⟩ := assign r.ch hk ps (hw.trans h.widths.symm)
  have ho : ∀ u ∈ r.ch, OK u (F u) := by
    intro u hu
    have hm : tagged F u ∈ ps := by
      rw [← hF]
      exact List.mem_map_of_mem hu
    have H : OK ⟨0,u.n,0,0,0⟩ (F u) := h.valid (tagged F u) hm
    exact ⟨H.pivot,H.quad⟩
  have ht : b + (r.ch.map fun u => schurTrace u (F u)).sum ≤ energy x - q := by
    have e := h.total
    rw [← hF,List.map_map] at e
    exact e
  exact ⟨F,hF,build ho ht,rfl,rfl,build_price ho ht⟩

end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Star
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.raw_keys
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.serve
