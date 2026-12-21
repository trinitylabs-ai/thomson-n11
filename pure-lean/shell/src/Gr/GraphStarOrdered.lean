import GraphStarLeading
import BatchPairProj
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex
open Finset Thomson.Solid Thomson.Solid.Jet
open Thomson.Solid.Filter (point coeff moments)
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option Elab.async false
open Thomson.DelaunayHandoff ThreePhysicalGraphs Thomson.PairModel Thomson.CapHigh

theorem first (f : Fin 11 → ℝ) : (∑ e ∈ duo, f e.1) = 10 * ∑ i, f i := by
  rw [duo,sum_filter,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j : Fin 11, if i ≠ j then f i else 0) = _
  rw [← sum_filter,show univ.filter (fun j : Fin 11 => i ≠ j) = univ.erase i by
        ext j;simp [ne_comm],sum_const,card_erase_of_mem (mem_univ i)]
  norm_num

def distinctEnds (p : Config) (f : ℝ → ℝ → ℝ → ℝ) :=
  ∑ i : Fin 11, ∑ y ∈ duo, f (TT p y.1 i) (TT p y.2 i) (TT p y.1 y.2)

theorem full {p : Config} (hs : OnUnitSphere p) (f : ℝ → ℝ → ℝ → ℝ) :
    distinctEnds p f + (PS (TT p) (fun x => f x x 1) + 11 * f 1 1 1) =
    ∑ t : T3, byTriple p f t := by
  have hd := TT_diag p (fun i => by have hv := hs i; simp only [pow_two] at hv; exact hv)
  have hpair : PS (TT p) (fun x => f x x 1) + 11 * f 1 1 1 =
      ∑ i : Fin 11, ∑ j : Fin 11, f (TT p j i) (TT p j i) 1 := by
    rw [PS,Fintype.sum_prod_type, sum_comm (f := fun i j => f (TT p j i) (TT p j i) 1)]
    rw [show 11 * f 1 1 1 = ∑ _i : Fin 11, f 1 1 1 by simp]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show f 1 1 1 = ∑ j : Fin 11, if i = j then f 1 1 1 else 0 by simp,
        ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j; simp [hd]
    · simp [h]
  rw [hpair]
  unfold distinctEnds byTriple
  simp only [duo,sum_filter,Fintype.sum_prod_type]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [show f (TT p j i) (TT p j i) 1 =
    ∑ k : Fin 11, if j = k then f (TT p j i) (TT p j i) 1 else 0 by simp,
    ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : j = k
  · subst k; simp [hd]
  · simp [h]

def charge3 (p : Config) (f : ℝ → ℝ → ℝ → ℝ) :=
  Thomson.CapHigh.D (TT p) f + PS (TT p) (fun t => f 1 t t) + PS (TT p) (fun t => f t 1 t)

theorem count {p : Config} (hs : OnUnitSphere p) (f : ℝ → ℝ → ℝ → ℝ) :
    distinctEnds p f = charge3 p f := by
  have e := full hs f
  unfold byTriple at e
  rw [full_split (TT p) (TT_symm p) (TT_diag p (fun i => by have hv := hs i; simp only [pow_two] at hv; exact hv)), Thomson.Radix.Four.plus3] at e
  unfold charge3
  linarith only [e]

theorem sumTriple {p : Config} (hs : OnUnitSphere p) (f : ℝ → ℝ → ℝ → ℝ) :
    Jet.physical p (fun z => f z.p z.q z.v) = 10 * charge3 p f := by
  rw [← count hs]
  unfold Jet.physical
  let F := fun i => ∑ y ∈ duo, f (dot3 (points p i) (points p y.1))
    (dot3 (points p i) (points p y.2)) (dot3 (points p y.1) (points p y.2))
  change (∑ e ∈ duo, F e.1) = _
  rw [first F]
  unfold F
  unfold distinctEnds
  refine congrArg (fun z : ℝ => 10*z) (sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_)
  rw [TT_symm p y.1 i,TT_symm p y.2 i]
  simp only [dot_points]
  rfl
end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex.sumTriple
