import Terms
namespace Thomson.Price13.Block
set_option maxHeartbeats 0
set_option maxRecDepth 20000

-- A token retains the unordered site pair and the unordered type pair.
abbrev Token := Key × Key
abbrev Group := List Key
def token (i j a b : ℕ) : Token := (key i j,key a b)
def mixed (s : Bool) (i j : ℕ) : List ℤ :=
  if s then (if i ≠ j then rates.star01 else if i = 0 then rates.star00 else rates.star11)
  else globalRow rates i j
def spread (s : Bool) : List ℤ := if s then rates.starShift else rates.globalShift
def basis (s : Bool) (k i j : ℕ) : ℤ :=
  (mixed s i j).getD k 0 + if i = j then (spread s).getD k 0 else 0
def profile (s : Bool) : ℕ := if s then 2 else 13
def atoms (g : Group) : List Token :=
  g.flatMap fun i => g.map fun j => token i.1 j.1 i.2 j.2
def diag (g : Group) : List Token := g.map fun i => token i.1 i.1 i.2 i.2
def modes (s : Bool) (m : Chart) : List Group :=
  if s then (List.range 11).filterMap fun k =>
    if label m k = 0 then some ((k,0)::((m.edges.filter fun e => e.u == k || e.v == k).map fun e =>
      (if e.u == k then e.v else e.u,1))) else none
  else [(List.range 11).map fun k => (k,label m k)]
def sideTok (s : Bool) (i j c : ℕ) :=
  let e := rates.edges.getD c default
  if s then (if e.a = 0 then [token i j 0 1] else List.replicate e.rims (token i j 1 1))
  else [token i j e.a e.b]
def faceTok (s : Bool) (f : Triangle) :=
  let r := rates.faces.getD f.kind default
  sideTok s f.j f.k r.x ++ sideTok s f.k f.i r.y ++ sideTok s f.i f.j r.z
def nonTok (s : Bool) (e : Side) : List Token :=
  let o := rates.others.getD e.kind default
  if s then [] else [token e.u e.v o.a o.b,token e.u e.v o.a o.b]
def cost (s : Bool) (m : Chart) := if s then starCost rates m else fullCost rates m
def rowSum (r : List ℤ) : ℤ := ((List.range r.length).map fun k => r.getD k 0).sum
def totalDiag (s : Bool) (u : Token) := rowSum (mixed s u.2.1 u.2.2)
def totalShift (s : Bool) (u : Token) := if u.2.1 = u.2.2 then rowSum (spread s) else 0
def complete (s : Bool) (m : Chart) : Prop :=
  let gs := modes s m
  (∀ g ∈ gs, ∀ i ∈ g, i.2 < profile s) ∧
    (gs.flatMap atoms).isPerm ((gs.flatMap diag) ++ (m.faces.flatMap (faceTok s) ++
      m.others.flatMap (nonTok s))) = true ∧
    ((((gs.flatMap diag).map (totalDiag s)).sum + ((gs.flatMap atoms).map (totalShift s)).sum) * (10:ℤ)^20) = cost s m
instance (s : Bool) (m : Chart) : Decidable (complete s m) := by unfold complete; dsimp only; infer_instance

theorem lengths : ∀ s : Bool, (spread s).length = 8 ∧
    ∀ i < profile s, ∀ j < profile s, (mixed s i j).length = 8 := by decide +kernel
theorem match_all (g : ℕ) (hg : g ∈ chosen) : complete false (chart g) ∧ complete true (chart g) := by
  simp only [chosen,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
end Thomson.Price13.Block
#print axioms Thomson.Price13.Block.match_all
