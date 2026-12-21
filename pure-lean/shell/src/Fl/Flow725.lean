import Charge725

/- A DAG of common dot bounds. Spans are inclusive ranges in the archived
   route table. Any transfer from outside the span is rejected. -/
namespace Thomson.Graph18.Joined.CorridorQ
open Thomson.DelaunayHandoff ThreePhysicalGraphs CompactRoute
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000

abbrev Route := ℕ × CompactRoute.Box
abbrev pathTable := CompactRoute.routes Archived725.plan []

def admits (c : Clause) (v : Fact) : Bool := decide
  (c.1.i=v.i ∧ c.1.j=v.j ∧ 0<c.1.d ∧
   if c.2 then v.dir = 1 ∧ v.n * c.1.d ≤ c.1.n * scaleN
   else v.dir = -1 ∧ v.n * c.1.d ≤ (-c.1.n) * scaleN)

theorem admits_ok {x : Configuration 11} {c : Clause} {v : Fact}
    (h : admits c v = true) (sat : Sat x c) : Holds x v := by
  simp only [admits,decide_eq_true_eq] at h
  obtain ⟨a,b,hd,h⟩ := h
  have pos : 0 < (c.1.d:ℤ) := by exact_mod_cast hd
  unfold Holds
  unfold Sat Plane.atSite at sat
  split at h
  · rename_i hy
    rw [if_pos hy,a,b] at sat
    rw [h.1,Int.cast_one,one_mul]
    exact quant c.1.d c.1.n _ pos (by simpa using sub_nonneg.mp sat) h.2
  · rename_i hy
    rw [if_neg hy,a,b] at sat
    rw [h.1,Int.cast_neg,Int.cast_one,neg_one_mul,← mul_neg]
    exact quant c.1.d (-c.1.n) _ pos (by simpa [neg_div] using neg_le_neg (sub_nonpos.mp sat)) h.2

structure Ptr where
  k : ℕ
  pos : ℕ

inductive Mode
  | basis
  | gate
  | gram (i : Fin 11) (shift : Bool) (a b : ℤ) (l r : Ptr) (t : Fact)
  | applyRows (k : ℕ) (flip : Bool) (ps : List Ptr)

structure Node where
  lo : ℕ
  hi : ℕ
  out : List Fact
  kind : Mode

abbrev Tape := ℕ → Node
abbrev Book := ℕ → Packet

def Node.live (s : Node) (t : ℕ) := s.lo ≤ t ∧ t ≤ s.hi
instance (s : Node) (t : ℕ) : Decidable (s.live t) := by unfold Node.live;infer_instance

def Ptr.item (r : Ptr) (T : Tape) := ((T r.k).out[r.pos]?).getD impossible
def Ptr.ready (r : Ptr) (T : Tape) (i : ℕ) : Bool := decide
    (r.k < i ∧ r.pos < (T r.k).out.length ∧
     (T r.k).lo ≤ (T i).lo ∧ (T i).hi ≤ (T r.k).hi)
def HoldsUntil (x : Configuration 11) (T : Tape) (i t : ℕ) : Prop :=
    ∀ j < i, (T j).live t → Supports x (T j).out
theorem get_fact {x : Configuration 11} {T : Tape} {i t : ℕ}
    (prior : HoldsUntil x T i t) (hs : (T i).live t) {r : Ptr} (hr : r.ready T i = true) :
    Holds x (r.item T) := by
  simp only [Ptr.ready,decide_eq_true_eq] at hr
  obtain ⟨a,b,c,d⟩ := hr
  simp only [Ptr.item,List.getElem?_eq_getElem b,Option.getD_some]
  exact prior _ a ⟨c.trans hs.1,hs.2.trans d⟩ _ (List.getElem_mem b)

def stronger (p q : Fact) : Bool :=
  decide (p.i = q.i ∧ p.j = q.j ∧ p.dir = q.dir ∧ q.n ≤ p.n)
theorem strengthen {x : Configuration 11} {p q : Fact} (u : Holds x p)
    (v : stronger p q = true) : Holds x q := by
  simp only [stronger,decide_eq_true_eq] at v
  rcases v with ⟨a,b,c,d⟩
  unfold Holds at u ⊢
  rw [a,b,c] at u
  exact le_trans (by exact_mod_cast d) u

def covered (T : Tape) (i : ℕ) : List Ptr → List Fact → Bool
  | [],[] => true
  | p::ps,x::xs => (p.ready T i && stronger (p.item T) x) && covered T i ps xs
  | _,_ => false
theorem inputs {x : Configuration 11} {T : Tape} {i t : ℕ}
    (prior : HoldsUntil x T i t) (hs : (T i).live t) (ps : List Ptr) (xs : List Fact)
    (h : covered T i ps xs = true) : Supports x xs := by
  induction ps generalizing xs with
  | nil =>
    cases xs with
    | nil => exact fun _ ha => by simp at ha
    | cons => simp [covered] at h
  | cons a ps ih =>
    cases xs with
    | nil => simp [covered] at h
    | cons v vs =>
      simp only [covered,Bool.and_eq_true] at h
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact strengthen (get_fact prior hs h.1.1) h.1.2
      exact ih _ h.2 _ hu

def validNode (T : Tape) (B : Book) (i : ℕ) : Bool :=
  let n := T i
  match n.kind with
  | .basis => n.out.all (start Face725)
  | .gate => pathTable.all fun u => !(decide (n.live u.1)) ||
        n.out.all (fun v => u.2.any fun c => admits c v)
  | .gram j f a b l r t =>
      ((l.ready T i && r.ready T i) && tie Face725 j f (l.item T) (r.item T) t a b) &&
      decide (n.out = [t])
  | .applyRows k f ps =>
      ((decide (k < 76) && (B k).rows.all (fun j => decide (j < 402))) &&
        covered T i ps ((B k).domain.map (pose f))) &&
        decide (n.out = produces (B k) f)
def Priced (B : Book) : Prop := ∀ k < 76, RealPrices (B k)

theorem step_ok {B : Book} {T : Tape} {i : ℕ} (h : validNode T B i = true)
    (pr : Priced B) {x : Configuration 11} (hp : physical x Face725)
    (he : energy x ≤ comparisonU) {u : Route} (hu : u ∈ pathTable) (hx : CompactRoute.Inside x u.2)
    (prior : HoldsUntil x T i u.1) (hs : (T i).live u.1) : Supports x (T i).out := by
  simp only [validNode] at h
  split at h
  · exact fun v hv => init_ok hp _ (List.all_eq_true.mp h _ hv)
  · have a := List.all_eq_true.mp h u hu
    simp only [hs,decide_true,Bool.not_true,Bool.false_or] at a
    intro v hv
    obtain ⟨c,hc,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp a v hv)
    exact admits_ok ok (hx c hc)
  · rename_i j f a b l r t hm
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [h.2]
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact tie_ok hp j f _ _ _ a b h.1.2 (get_fact prior hs h.1.1.1) (get_fact prior hs h.1.1.2)
  · rename_i k f ps hm
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [h.2]
    exact charge _ f h.1.1.2 (pr k h.1.1.1) hp he (inputs prior hs ps _ h.1.2)

theorem forward {T : Tape} {B : Book} {n : ℕ}
    (ok : ∀ j < n, validNode T B j = true) (pr : Priced B)
    {x : Configuration 11} (hp : physical x Face725)
    (he : energy x ≤ comparisonU) {u : Route} (hu : u ∈ pathTable) (hx : CompactRoute.Inside x u.2) :
    HoldsUntil x T n u.1 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    apply step_ok (ok _ hj) pr hp he hu hx
    exact fun k hk => ih k hk (hk.trans hj)

def counter (v : Fact) : Fact := ⟨v.i,v.j,-v.dir,1-v.n⟩
def ends (T : Tape) (n : ℕ) (u : Route) (r : Ptr) : Bool :=
  decide (r.k < n ∧ r.pos < (T r.k).out.length ∧ (T r.k).live u.1) &&
  (decide (r.item T = impossible) || u.2.any (fun c => admits c (counter (r.item T))))
theorem finish {T : Tape} {B : Book} {n : ℕ} (ok : ∀ j < n, validNode T B j = true)
    (pr : Priced B) (final : ∀ u ∈ pathTable, ∃ r, ends T n u r = true)
    {x : Configuration 11} (hx : Registered.Cell 725 x) : comparisonU < energy x := by
  obtain ⟨u,hu,σ,hp,hi⟩ := Archived725.cover hx
  rw [← energy_reindex x σ]
  by_contra! he
  have h := forward ok pr hp he hu hi
  obtain ⟨r,hr⟩ := final u hu
  simp only [ends,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hr
  have hi' := h r.k hr.1.1 hr.1.2.2
  have l : Holds (x ∘ σ) (r.item T) := by
    rw [Ptr.item,List.getElem?_eq_getElem hr.1.2.1,Option.getD_some]
    exact hi' _ (List.getElem_mem _)
  rcases hr.2 with q|q
  · rw [q] at l
    exact impossible_out _ l
  · obtain ⟨c,hc,hk⟩ := List.any_eq_true.mp q
    have m := admits_ok hk (hi c hc)
    unfold Holds at m l
    simp only [counter,Int.cast_sub,Int.cast_neg,Int.cast_one] at m
    linarith only [m,l]
end Thomson.Graph18.Joined.CorridorQ
#print axioms Thomson.Graph18.Joined.CorridorQ.step_ok
#print axioms Thomson.Graph18.Joined.CorridorQ.forward
#print axioms Thomson.Graph18.Joined.CorridorQ.finish
