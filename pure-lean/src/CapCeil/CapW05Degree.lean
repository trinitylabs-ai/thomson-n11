import CapCeil.CapFast
namespace Thomson.CapFast.W05Degree
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

/-- Bounds for total degree and the degree in coordinates two and three. -/
structure Lim where
  t : ℕ
  u : ℕ

def cover (b : Lim) (k : K3) : Prop :=
  k.1 + k.2.1 + k.2.2 ≤ b.t ∧ k.2.1 + k.2.2 ≤ b.u
def key (k : K3) : Lim := ⟨k.1 + k.2.1 + k.2.2, k.2.1 + k.2.2⟩
def add (a b : Lim) : Lim := ⟨a.t + b.t, a.u + b.u⟩
def lim : List K3 → Lim
  | [] => ⟨0,0⟩
  | k :: ks => let b := lim ks; ⟨max (key k).t b.t, max (key k).u b.u⟩
theorem key_ok (k : K3) : cover (key k) k := ⟨le_rfl,le_rfl⟩
theorem lim_ok {ks : List K3} {k : K3} (h : k ∈ ks) : cover (lim ks) k := by
  induction ks with
  | nil => simp at h
  | cons a s ih =>
    rw [List.mem_cons] at h
    simp only [cover,lim,key]
    rcases h with rfl | hm
    · exact ⟨le_max_left _ _,le_max_left _ _⟩
    · exact ⟨(ih hm).1.trans (le_max_right _ _),(ih hm).2.trans (le_max_right _ _)⟩
theorem prod_ok {a b : Lim} {k l z : K3} (hk : cover a k) (hl : cover b l)
    (hz : z ∈ pr3Keys k l) : cover (add a b) z := by
  have d (i j : ℕ) : Thomson.Sem.dist i j ≤ i+j := by unfold Thomson.Sem.dist; split <;> omega
  have h1 := d k.1 l.1
  have h2 := d k.2.1 l.2.1
  have h3 := d k.2.2 l.2.2
  simp only [pr3Keys,List.mem_cons,List.not_mem_nil,or_false] at hz
  unfold cover at hk hl
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [cover, add] <;> constructor <;> omega

/-- A sufficient test. Where it does not apply the ordinary key checker remains available. -/
def fits (s : Scheme) (nt g : ℕ) (b : Lim) : Bool :=
  if 14 ≤ g then false
  else if 10 ≤ g then decide (0 < nt ∧ b.t ≤ 2*nt ∧ b.t ≤ s.maxd)
  else if 2*s.ng ≤ g then false
  else if s.ng ≤ g then decide (b.u = 0 ∧ b.t ≤ s.A)
  else if s.isG.getD g false then decide (b.u = 0 ∧ b.t ≤ s.maxd)
  else decide (b.t ≤ s.maxd ∧ b.t ≤ 2*s.h) || decide (b.u = 0 ∧ b.t ≤ s.maxd)

theorem fits_ok {s : Scheme} {nt g : ℕ} {b : Lim} {k : K3}
    (h : fits s nt g b = true) (hk : cover b k) :
    supp3 s nt g k = true := by
  unfold cover at hk
  unfold fits at h
  unfold supp3
  split_ifs at h with h14 h10 hng hg hi
  · have ht : ¬g < 10 := by omega
    simp only [if_neg h14, if_neg ht]
    simp only [decide_eq_true_eq] at h
    split_ifs <;> simp only [decide_eq_true_eq] <;> first | rfl | omega
  · simp only [decide_eq_true_eq] at h
    have hy : k.2.1 = 0 := by omega
    have hz : k.2.2 = 0 := by omega
    simp [h14, show g < 10 by omega, Scheme.supp, hng, hg, hy, hz]
    omega
  · simp only [decide_eq_true_eq] at h
    have hy : k.2.1 = 0 := by omega
    have hz : k.2.2 = 0 := by omega
    simp only [if_neg h14, if_pos (show g < 10 by omega), Scheme.supp, if_neg hng, if_neg hg, if_pos hi]
    simp [hy, hz]
    omega
  · simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    simp only [if_neg h14, if_pos (show g < 10 by omega), Scheme.supp, if_neg hng, if_neg hg, hi]
    split_ifs <;> simp only [decide_eq_true_eq, Bool.and_eq_true] at * <;> omega

def weight (W : List CS3) (w : ℕ) : Lim := lim ((W.getD w []).map Prod.fst)
theorem pair_ok {s : Scheme} {nt : ℕ} {W : List CS3} {p : Part} {a b : Lim}
    (h : fits s nt p.g (add (add a b) (weight W p.w)) = true)
    (ha : cover a p.k1) (hb : cover b p.k2) :
    keysOK (supp3 s nt) W [p] = true := by
  simp only [keysOK,List.all_eq_true,List.mem_singleton]
  intro q hq
  subst q
  intro k hk e he l hl
  exact fits_ok h (prod_ok (prod_ok ha hb hk) (lim_ok (List.mem_map_of_mem he)) hl)
theorem get_ok {α : Type} (s : List α) (i : ℕ) (d : α) (f : α → Prop)
    (h : ∀ k ∈ s, f k) (hd : f d) : f (s.getD i d) := by
  by_cases hi : i < s.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default s d (by omega)]
    exact hd
def small (s : Scheme) (nt : ℕ) (W : List CS3) (p : Part) : Bool :=
  fits s nt p.g (add (add (key p.k1) (key p.k2)) (weight W p.w))
def block (s : Scheme) (nt : ℕ) (W : List CS3) : BSpec → Bool
  | .loc g bs w => let b := lim bs; fits s nt g (add (add b b) (weight W w))
  | .gen ps => ps.all (fun r => r.all (fun qs => qs.all (small s nt W)))
theorem block_ok {s : Scheme} {nt : ℕ} {W : List CS3} {sp : BSpec}
    (n : ℕ) (h : block s nt W sp = true) :
    blkKeysOK (supp3 s nt) W n sp = true := by
  simp only [blkKeysOK, List.all_eq_true]
  intro j _ i _
  cases sp with
  | loc g bs w =>
    have hbs (k : ℕ) := get_ok bs k (0,0,0) (cover (lim bs))
       (fun _ hm => lim_ok hm) (by simp [cover])
    exact pair_ok (p := ⟨1,g,bs.getD i (0,0,0),bs.getD j (0,0,0),w⟩) h (hbs i) (hbs j)
  | gen ps =>
    simp only [block,List.all_eq_true] at h
    have hr := get_ok ps j [] (fun r => ∀ qs ∈ r, ∀ p ∈ qs, small s nt W p = true) h (by simp)
    have hp := get_ok (ps.getD j []) i [] (fun qs => ∀ p ∈ qs, small s nt W p = true) hr (by simp)
    apply List.all_eq_true.mpr
    intro p hmem
    have h1 := pair_ok (s:=s) (nt:=nt) (W:=W) (p:=p) (a:=key p.k1) (b:=key p.k2)
      (hp p hmem) (key_ok _) (key_ok _)
    exact (List.all_eq_true.mp h1) p (List.mem_singleton_self _)

theorem batch {s : Scheme} {nt : ℕ} {W : List CS3} {xs : List (ℕ × BSpec)}
    (h : xs.all (fun p => block s nt W p.2) = true) :
    allBlkKeysOK (supp3 s nt) W xs = true :=
  List.all_eq_true.mpr (fun ns hn => block_ok ns.1 (List.all_eq_true.mp h ns hn))
theorem join {supp : ℕ → K3 → Bool} {W : List CS3} {xs ys : List (ℕ × BSpec)}
    (ha : allBlkKeysOK supp W xs = true) (hb : allBlkKeysOK supp W ys = true) :
    allBlkKeysOK supp W (xs ++ ys) = true := by
  simp [allBlkKeysOK] at *
  exact ⟨ha,hb⟩
end Thomson.CapFast.W05Degree
