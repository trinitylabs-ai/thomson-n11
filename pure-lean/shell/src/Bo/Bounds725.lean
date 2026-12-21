import Gram725

namespace Thomson.Graph18.Joined.CorridorQ
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable Thomson.Price13
set_option maxHeartbeats 5800000
set_option maxRecDepth 16000

structure Fact where
  i : Fin 11
  j : Fin 11
  dir : ℤ
  n : ℤ
  deriving DecidableEq

def Holds (p : Configuration 11) (v : Fact) : Prop :=
  (v.n:ℝ) ≤ (v.dir:ℝ) * ((scaleN:ℝ) * dot (p v.i) (p v.j))

def isEdge (fs : List Face) (i j : Fin 11) : Bool :=
  fs.any fun f => decide (validCorner f i ∧ validCorner f j)
theorem quant {z : ℝ} (d l t : ℤ) (hd : 0 < d)
    (h : (l:ℝ)/d ≤ z) (c : t*d ≤ l*scaleN) : (t:ℝ) ≤ (scaleN:ℝ)*z := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have a : (t:ℝ)*d ≤ (l:ℝ)*scaleN := by exact_mod_cast c
  have s := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd').mp h) (show (0:ℝ) ≤ scaleN by norm_num [scaleN])
  apply le_of_mul_le_mul_right _ hd'
  linarith only [a,s]

def start (fs : List Face) (t : Fact) : Bool :=
  if t.dir = 1 then
    decide (t.n ≤ -scaleN) ||
    (isEdge fs t.i t.j && decide (t.n ≤ 2*shiftN true - scaleN))
  else decide (t.dir = -1 ∧ t.i ≠ t.j) &&
    (decide (t.n * 10000000 ≤ -5667263*scaleN) ||
     (decide (Deg.apartSites fs t.i t.j false) && decide (t.n * 10000000 ≤ -1334526*scaleN)) ||
     (decide (Deg.apartSites fs t.i t.j true) && decide (t.n * 10000000 ≤ 3668187*scaleN)))

theorem init_ok {fs : List Face} {p : Configuration 11} (hp : physical p fs)
    (t : Fact) (h : start fs t = true) : Holds p t := by
  unfold start at h
  unfold Holds
  split at h
  · rename_i hs
    rw [hs, Int.cast_one, one_mul]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨a,b⟩
    · apply quant 1 (-1) _ (by decide) _ (by simpa using h)
      simpa using (Thomson.dot_bounds (hp.1 t.i) (hp.1 t.j)).1
    · obtain ⟨f,hf,he⟩ := List.any_eq_true.mp a
      obtain ⟨u,v⟩ := of_decide_eq_true he
      have e := (sharp_face hp hf u v v).1
      apply quant 4722366482869645213696 (-1062301319319656176876) _ (by decide)
      · simpa using e
      · norm_num [scaleN,shiftN] at b ⊢
        linarith only [b]
  · simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨⟨e,ne⟩,w⟩
    rw [e,Int.cast_neg,Int.cast_one,neg_one_mul,← mul_neg]
    rcases w with (h|⟨u,h⟩)|⟨u,h⟩
    · apply quant 10000000 (-5667263) _ (by decide) _ h
      have b := Mid.direct hp _ _ ne
      norm_num;linarith only [b]
    · apply quant 10000000 (-1334526) _ (by decide) _ h
      have b := StarBridge.nonneighbor_dot hp (5667263/10000000) (by norm_num) (by norm_num)
        (Mid.direct hp) t.i t.j ne u.2.1
      norm_num;linarith only [b]
    · apply quant 10000000 3668187 _ (by decide) _ h
      have b := Mid.apart hp _ _ ne u.2.1 (u.2.2 rfl)
      norm_num;linarith only [b]

def pairOK (t : Fact) (i j : Fin 11) : Bool :=
  decide ((t.i=i ∧ t.j=j) ∨ (t.i=j ∧ t.j=i))
theorem dot_ok (p : Configuration 11) {t : Fact} {i j : Fin 11} (h : pairOK t i j = true) :
    dot (p t.i) (p t.j) = dot (p i) (p j) := by
  simp only [pairOK,decide_eq_true_eq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact Thomson.dot_comm _ _

def tie (fs : List Face) (i : Fin 11) (f : Bool) (u v w : Fact) (a b : ℤ) : Bool :=
  pairOK u i w.i && pairOK v i w.j &&
  decide (u.dir^2=1 ∧ v.dir^2=1 ∧ w.dir=u.dir*v.dir) &&
  (!f || fs.any fun t => decide (validCorner t i ∧ validCorner t w.i ∧ validCorner t w.j)) &&
  checkWeights (scaleN-shiftN f) (u.n-u.dir*shiftN f) (v.n-v.dir*shiftN f)
    (w.n-w.dir*shiftN f) a b

theorem tie_ok {fs : List Face} {p : Configuration 11} (hp : physical p fs)
    (i : Fin 11) (f : Bool) (u v w : Fact) (a b : ℤ) (h : tie fs i f u v w a b = true)
    (U : Holds p u) (V : Holds p v) : Holds p w := by
  simp only [tie,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨ui,vj⟩,⟨du,dv,ds⟩⟩,hf⟩,ck⟩
  have st := atSites hp i w.i w.j f (by
    intro h
    subst f
    simp only [Bool.not_true,Bool.false_or,List.any_eq_true,decide_eq_true_eq] at hf
    exact hf)
  have he := triple_signed st (u:=(u.dir:ℝ)) (v:=(v.dir:ℝ)) (by exact_mod_cast du) (by exact_mod_cast dv)
  rw [← Int.cast_mul,← ds,← Int.cast_sub] at he
  unfold Holds at U V ⊢
  rw [dot_ok p ui] at U
  rw [dot_ok p vj] at V
  have p1 := propagate ck he (by push_cast; linarith only [U]) (by push_cast; linarith only [V])
  push_cast at p1
  linarith only [p1]
end Thomson.Graph18.Joined.CorridorQ
#print axioms Thomson.Graph18.Joined.CorridorQ.init_ok
#print axioms Thomson.Graph18.Joined.CorridorQ.tie_ok
