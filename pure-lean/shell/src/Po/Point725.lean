import Atom725
import Charge725

namespace Thomson.Graph18.Joined.CorridorQ.Physical725
open Thomson.DelaunayHandoff ThreePhysicalGraphs Thomson.Label725
set_option Elab.async true
set_option maxHeartbeats 2400000
set_option maxRecDepth 13000
noncomputable section

def endpoint (p q : Fin 11) (s : ℤ) : List Fact → ℝ
  | [] => -1
  | v :: vs => if v.i = p ∧ v.j = q ∧ v.dir = s then v.n / (scaleN : ℝ)
      else endpoint p q s vs

theorem endpoint_safe {x : Configuration 11} (hx : OnUnitSphere x) (p q : Fin 11) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (vs : List Fact) (h : Supports x vs) :
    endpoint p q s vs ≤ (s : ℝ) * dot (x p) (x q) := by
  induction vs with
  | nil =>
    have a := Thomson.dot_bounds (hx p) (hx q)
    rcases hs with h|h <;> norm_num [endpoint,h] <;> linarith only [a.1,a.2]
  | cons v vs ih =>
    rw [endpoint]
    split
    next e =>
      have a := h v List.mem_cons_self
      unfold Holds at a
      rw [e.1,e.2.1,e.2.2] at a
      apply (div_le_iff₀ (show (0:ℝ)<scaleN by norm_num [scaleN])).mpr
      exact a.trans_eq (by ring)
    next _ => exact ih (fun v hv => h v (List.mem_cons_of_mem _ hv))

def lo (d : Packet) (i j : Fin 11) := endpoint i j 1 d.domain
def hi (d : Packet) (i j : Fin 11) := -endpoint i j (-1) d.domain
def edgeTop (i j : Fin 11) : ℝ :=
  if isEdge Face725 i j then 1762276902914721 / 1125899906842624 else 2
def domainBox (d : Packet) : Bounds where
  low := lo d
  high := hi d
  wideLow := fun i j => min (8383007653180687 / 9007199254740992)
    (Real.sqrt (2-2*hi d i j))
  wideHigh := fun i j => max (edgeTop i j) (Real.sqrt (2-2*lo d i j))

theorem within {x : Configuration 11} (hx : OnUnitSphere x) {d : Packet}
    (hd : Supports x d.domain) (i j : Fin 11) :
    lo d i j ≤ dot (x i) (x j) ∧ dot (x i) (x j) ≤ hi d i j := by
  have l := endpoint_safe hx i j 1 (Or.inl rfl) _ hd
  have u := endpoint_safe hx i j (-1) (Or.inr rfl) _ hd
  norm_num at l u
  unfold lo hi
  exact ⟨l,by linarith only [u]⟩

def face (k : ℕ) : Triangle := (Face725[k]?).getD (0,1,2)
def fit (x : Configuration 11) (n : ℕ → Dir) : Prop :=
  ∀ k, dot (n k) (n k) = 1 ∧ 0 < dot (n k) (x (face k).1) ∧
    dot (n k) (x (face k).2.1) = dot (n k) (x (face k).1) ∧
    dot (n k) (x (face k).2.2) = dot (n k) (x (face k).1) ∧
    ∀ i, dot (n k) (x i) ≤ dot (n k) (x (face k).1)

theorem face_ok (k : ℕ) : face k ∈ Face725 := by
  by_cases h : k < Face725.length
  · simpa only [face,List.getElem?_eq_getElem h,Option.getD_some] using
      (List.getElem_mem h)
  simp only [face,List.getElem?_eq_none (le_of_not_gt h),Option.getD_none]
  decide +kernel

theorem sorted (k : ℕ) (hk : k < 18) :
    (face k).1 < (face k).2.1 ∧ (face k).2.1 < (face k).2.2 := by
  have a : ∀ j : Fin 18, (face j.val).1 < (face j.val).2.1 ∧
      (face j.val).2.1 < (face j.val).2.2 := by decide +kernel
  exact a ⟨k,hk⟩

theorem choose_normals {x : Configuration 11} (hx : physical x Face725) :
    ∃ n : ℕ → Dir, fit x n := by
  have a := fun k => hx.2.2.1 _ (face_ok k)
  unfold support at a
  exact Classical.axiomOfChoice a

def model (d : Packet) (x : Configuration 11) (n : ℕ → Dir) : Model :=
  ⟨x,face,n,domainBox d⟩

theorem model_inside {d : Packet} {x : Configuration 11} {n : ℕ → Dir}
    (hx : physical x Face725) (h : fit x n) (hd : Supports x d.domain) :
    inside (model d x n) := by
  refine ⟨hx.1,fun k => (h k).1,?_,sorted⟩
  intro i j _
  obtain ⟨a,b⟩ := within hx.1 hd i j
  refine ⟨a,b,?_,?_⟩
  · apply le_trans (min_le_right _ _)
    change Real.sqrt (2-2*hi d i j) ≤ Real.sqrt (sqDistance (x i) (x j))
    rw [sqDistance_eq_two_sub_dot (hx.1 i) (hx.1 j)]
    exact Real.sqrt_le_sqrt (by linarith only [b])
  · apply le_trans _ (le_max_right _ _)
    change Real.sqrt (sqDistance (x i) (x j)) ≤ Real.sqrt (2-2*lo d i j)
    rw [sqDistance_eq_two_sub_dot (hx.1 i) (hx.1 j)]
    exact Real.sqrt_le_sqrt (by linarith only [a])

end
end Thomson.Graph18.Joined.CorridorQ.Physical725
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.model_inside
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.choose_normals
