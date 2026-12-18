import PolarFace
import DegreeLedger

/- A single numerical face bank can serve reflected cases. The reflected
   face, the membership test and the involution act on the given mesh.
   No choice of a canonical geometric configuration is assumed. -/
namespace Thomson.Graph18.Joined.Reuse
open Thomson.DelaunayHandoff ThreePhysicalGraphs FaceRelabel
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
abbrev Pose := Equiv.Perm (Fin 11)
abbrev Order3 := Equiv.Perm (Fin 3)

def step (x : Fin 3 → Fin 11) (q : Order3) (i j : Fin 3) : Order3 :=
  if x (q i) ≤ x (q j) then q else (Equiv.swap i j).trans q

def order (σ : Pose) (f : Face) : Order3 :=
  let x := σ ∘ corner f
  step x (step x (step x (Equiv.refl _) 0 1) 1 2) 0 1

def image (σ : Pose) (f : Face) : Face :=
  let x := σ ∘ corner f ∘ order σ f
  (x 0, x 1, x 2)

def check (fs : List Face) (σ : Pose) : Bool :=
  fs.all fun f => decide (image σ f ∈ fs ∧ image σ (image σ f) = f)

def correspondence {fs : List Face} {σ : Pose} (h : check fs σ = true) : Matches fs fs σ := by
  have mem (f : {t // t ∈ fs}) :
      image σ f.val ∈ fs ∧ image σ (image σ f.val) = f.val :=
    of_decide_eq_true ((List.all_eq_true.mp (show fs.all (fun f => decide (image σ f ∈ fs ∧ image σ (image σ f) = f)) = true from h)) f.val f.property)
  let g : {t // t ∈ fs} → {t // t ∈ fs} :=
    fun f => ⟨image σ f.val,(mem f).1⟩
  have ig : Function.Involutive g := fun f => Subtype.ext (mem f).2
  refine ⟨⟨g,g,ig,ig⟩, ?_⟩
  intro f
  refine ⟨(order σ f.val).symm, fun i => ?_⟩
  change σ (corner f.val i) = corner (image σ f.val) ((order σ f.val).symm i)
  have eq (k : Fin 3) : corner (image σ f.val) k =
      σ (corner f.val (order σ f.val k)) := by fin_cases k <;> rfl
  rw [eq, Equiv.apply_symm_apply]

theorem reuse {p : Configuration 11} {fs : List Face} {σ : Pose}
    (h : check fs σ = true) (hp : physical p fs)
    (pay : physical (p ∘ σ) fs → comparisonU < energy (p ∘ σ)) :
    comparisonU < energy p := by
  rw [← energy_reindex p σ]
  exact pay (physical_transport (correspondence h) hp)
end Thomson.Graph18.Joined.Reuse
#print axioms Thomson.Graph18.Joined.Reuse.reuse
