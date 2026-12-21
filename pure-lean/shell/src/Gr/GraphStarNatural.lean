import GraphStarPhysical
import GraphStarRaw22
import GraphStarRaw23
import GraphStarRaw24
import GraphStarRaw25
import GraphStarRaw26
import GraphStarRaw27
import GraphStarRaw28
import GraphStarRaw29
import GraphStarRaw30
import GraphStarRaw31
import GraphStarRaw32
import GraphStarRaw33
import GraphStarRaw34
import GraphStarRaw35
import GraphStarRaw36
import GraphStarRaw37
import GraphStarRaw38

namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Star
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open Thomson.Radix.Fan.C725 ExactSoc
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 26000
set_option Elab.async false

def original : List ChannelRow :=
  [⟨t22,(1000000000000000000000000000000000000000000000 : ℤ)⟩,
   ⟨t23,(707106781186547524400844362104849039284835938 : ℤ)⟩,
   ⟨t24,(500000000000000000000000000000000000000000000 : ℤ)⟩,
   ⟨t25,(353553390593273762200422181052424519642417969 : ℤ)⟩,
   ⟨t26,(250000000000000000000000000000000000000000000 : ℤ)⟩,
   ⟨t27,(176776695296636881100211090526212259821208984 : ℤ)⟩,
   ⟨t28,(125000000000000000000000000000000000000000000 : ℤ)⟩,
   ⟨t29,(88388347648318440550105545263106129910604492 : ℤ)⟩,
   ⟨t30,(62500000000000000000000000000000000000000000 : ℤ)⟩,
   ⟨t31,(44194173824159220275052772631553064955302246 : ℤ)⟩,
   ⟨t32,(31250000000000000000000000000000000000000000 : ℤ)⟩,
   ⟨t33,(22097086912079610137526386315776532477651123 : ℤ)⟩,
   ⟨t34,(15625000000000000000000000000000000000000000 : ℤ)⟩,
   ⟨t35,(11048543456039805068763193157888266238825562 : ℤ)⟩,
   ⟨t36,(7812500000000000000000000000000000000000000 : ℤ)⟩,
   ⟨t37,(5524271728019902534381596578944133119412781 : ℤ)⟩,
   ⟨t38,(3906250000000000000000000000000000000000000 : ℤ)⟩]

theorem original_good : usable original := by
  constructor
  · decide +kernel
  · intro e he
    simp only [original,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h22
    · exact h23
    · exact h24
    · exact h25
    · exact h26
    · exact h27
    · exact h28
    · exact h29
    · exact h30
    · exact h31
    · exact h32
    · exact h33
    · exact h34
    · exact h35
    · exact h36
    · exact h37
    · exact h38

def baseline : ℝ := 5713352654365701 / 140737488355328

def quotes (r : ExactSoc.Record) (a : List Tail) (ps : List Panel) : ℝ :=
  (List.zipWith (fun t u => ExactSoc.aux r t u.2) a ps).sum

theorem posted (r : ExactSoc.Record) (F : ExactSoc.Witness) (xs : List Tail) :
    quotes r xs (xs.map (tagged F)) =
      (xs.map fun u => ExactSoc.aux r u (F u)).sum := by
  unfold quotes
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,List.zipWith_cons_cons,List.sum_cons,ih,tagged]

def rawPrice (p : Config) (r : ExactSoc.Record) (q : ℝ) :=
    (ExactSoc.weight r * (energy p - q - baseline) +
      quotes r r.ch (original.map (fromRow p))) / 2

theorem original_serve {p : Config} (hx : physical p Face725)
    {q : ℝ} (cost : baseline + charge p original ≤ energy p - q)
    {r : ExactSoc.Record} (hr : r ∈ ExactSoc.rows) :
    ∃ c : Cold r p, c.base = baseline ∧ c.polynomials = q ∧
      single r (energy p - c.polynomials) c.base c.K = rawPrice p r q := by
  obtain ⟨F,hm,c,hb,hq,h⟩ := serve (concrete hx.1 original_good cost) r hr
  refine ⟨c,hb,hq,?_⟩
  rw [hb,hq,h]
  unfold rawPrice
  rw [← hm,posted]
  rfl

theorem price_nonneg {p : Config} (hx : physical p Face725)
    {q : ℝ} (cost : baseline + charge p original ≤ energy p - q)
    {r : ExactSoc.Record} (hr : r ∈ ExactSoc.rows) : 0 ≤ rawPrice p r q := by
  obtain ⟨c,_,_,eq⟩ := original_serve hx cost hr
  rw [← eq]
  exact div_nonneg (ExactSoc.combined hr c.cols c.known) (by norm_num)

end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Star
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.original_good
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.original_serve
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.price_nonneg
