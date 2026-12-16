import EdgeMap

namespace Thomson.FixedRows.B6
open PairEdge PairModel DelaunayHandoff GridPoly.Fuse GridPoly.Combined
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

/-- This is a single, fixed physical function to subtract from E.
The other nonnegative Gram blocks and the moment identities must prove
its sign. No payment is made to any residual elsewhere. -/
def account (p : Config) (e : Edge) :=
    four.value (Dval p e) + three.value (Tval p e) +
    MarkedChord.grams (d p e) + triplet p e + chordAmount p e + combinedRows p

def NonnegativeRemainder : Prop :=
  ∀ (p : Config) (e : Edge) (m : ℝ), OnUnitSphere p → NoCollisions p →
    Stationary p → CapChain.IsMaxDot p m → 5667263/10000000 ≤ m →
    m ≤ 29/50 → e ∈ edges → dt p e = m → energy p ≤ 55 → account p e ≤ energy p

def allocation (r : Marked) : Parts :=
  ⟨units r.chord, units r.joint, units r.global, units r.other, units r.four⟩

def transfer (more : Bool) : ℝ :=
  if more then units extra.total - 144/10000000 else 0

def validPrice (r : Marked) (more : Bool) (a : ℝ) : Prop :=
  (allocation r).total + transfer more ≤ units r.chord -
    17515/1000000000 + (a + 54 * (49/10000000)) / 55

def maxRate (more : Bool) : ℝ := if more then 37/1000000 else 0

theorem window_low (h : NonnegativeRemainder)
    (r : Marked) (more : Bool) (hp : validPrice r more (maxRate more))
    {p : Config} {e : Edge} {m : ℝ}
    (s : OnUnitSphere p) (hc : NoCollisions p)
    (hm : CapChain.IsMaxDot p m) (st : Stationary p)
    (l : 5667263/10000000 ≤ m) (u : m ≤ 57/100)
    (half : more = true → m ≤ 283449/500000)
    (he : e ∈ edges) (hg : dt p e = m) (hE : energy p ≤ 55)
    (hch : units r.chord ≤ MarkedChord.price (d p e)) :
    Repriced (energy p) r more := by
  have hu : m ≤ 29/50 := by linarith
  have hw := support_wide s hc hm l hu he hg hE
  have hd : ∀ j, |Dval p e j| ≤ 1 := fun j => mode_abs hw _
  have ht : ∀ j, |Trest p e j| ≤ 1 := fun j => mode_abs hw _
  refine ⟨Dval p e,Trest p e,allocation r,transfer more,hd,ht,?_,?_,?_⟩
  · exact ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
  · intro hm0
    rw [transfer,if_pos hm0]
    have z := improved_three _ ht (Mix.physical s hm u _ (triple_id p e))
    linarith only [z]
  · have hrem := h p e m s hc st hm l hu he hg hE
    rw [account,contract_marked] at hrem
    have ha := combine s st hm l u he hg
    have hb : maxRate more ≤ rate m := by
      cases more
      · change (0:ℝ) ≤ rate m; unfold rate; split <;> norm_num
      · rw [rate,if_pos (half rfl)];exact le_rfl
    have t := triplet_min s l hu he hg
    have tc : -17515/1000000000 ≤ triplet p e := le_trans (by split <;> norm_num) t
    have it : (if more then transfer more else 0) = transfer more := by cases more <;> rfl
    rw [it]
    rw [MarkedChord.price] at hch
    unfold validPrice at hp
    linarith only [hrem,hch,hp,ha,hb,tc]

theorem window_native (h : NonnegativeRemainder)
    {p : Config} {e : Edge} {m : ℝ}
    (s : OnUnitSphere p) (hc : NoCollisions p) (hm : CapChain.IsMaxDot p m) (st : Stationary p)
    (l : 57/100 ≤ m) (u : m ≤ 29/50)
    (he : e ∈ edges) (hg : dt p e = m) (hE : energy p ≤ 55) :
    Native (energy p) := by
  have hl : 5667263/10000000 ≤ m := by linarith
  have hw := support_wide s hc hm hl u he hg hE
  have hv := support_here wb s hc hm (by norm_num [wB];exact l)
    (by norm_num [wB];exact u) he hg hE
  refine ⟨Dval p e,Tval p e,fun j => mode_abs hw _,fun j => mode_abs hv _,?_⟩
  have hrem := h p e m s hc st hm hl u he hg hE
  rw [account] at hrem
  have t := triplet_min s hl u he hg
  rw [if_pos l] at t
  have c := free s st hm l u he hg
  have b := MarkedChord.native (d_pos hc he) ((d_sq s e).trans (by rw [hg])) l u
  linarith only [t,c,b,hrem]

theorem all_windows (h : NonnegativeRemainder) : Contractions := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro p m s hc hm st l u hE
    obtain ⟨e,he,hg⟩ := exists_mark hm
    have cheap : energy p ≤ 55 := by unfold comparisonU at hE; linarith only [hE]
    have chord : d p e ^ 2 = 2 - 2*m := by rw [d_sq s e,hg]
  · apply window_low h m0 true _ s hc hm st _ _ _ he hg cheap
      (MarkedChord.band0 (d_pos hc he) chord l u)
    · norm_num [validPrice,maxRate,transfer,units,allocation,Parts.total,extra,Refund.total,m0]
    · linarith only [l]
    · linarith only [u]
    · intro _;linarith only [u]
  · apply window_low h m1 true _ s hc hm st _ _ _ he hg cheap
      (MarkedChord.band1 (d_pos hc he) chord l u)
    · norm_num [validPrice,maxRate,transfer,units,allocation,Parts.total,extra,Refund.total,m1]
    · linarith only [l]
    · linarith only [u]
    · intro _;linarith only [u]
  · apply window_low h m2 true _ s hc hm st _ _ _ he hg cheap
      (MarkedChord.band2 (d_pos hc he) chord l u)
    · norm_num [validPrice,maxRate,transfer,units,allocation,Parts.total,extra,Refund.total,m2]
    · linarith only [l]
    · linarith only [u]
    · intro _;linarith only [u]
  · apply window_low h m3 true _ s hc hm st _ _ _ he hg cheap
      (MarkedChord.band3 (d_pos hc he) chord l u)
    · norm_num [validPrice,maxRate,transfer,units,allocation,Parts.total,extra,Refund.total,m3]
    · linarith only [l]
    · linarith only [u]
    · intro _;linarith only [u]
  · apply window_low h m4 false _ s hc hm st _ _ _ he hg cheap
      (MarkedChord.band4 (d_pos hc he) chord l u)
    · norm_num [validPrice,maxRate,transfer,units,allocation,Parts.total,extra,Refund.total,m4]
    · linarith only [l]
    · linarith only [u]
    · simp
  · apply window_low h m5 false _ s hc hm st _ _ _ he hg cheap
      (MarkedChord.band5 (d_pos hc he) chord l u)
    · norm_num [validPrice,maxRate,transfer,units,allocation,Parts.total,extra,Refund.total,m5]
    · linarith only [l]
    · linarith only [u]
    · simp
  · exact window_native h s hc hm st l u he hg cheap

end
end Thomson.FixedRows.B6
#print axioms Thomson.FixedRows.B6.all_windows
