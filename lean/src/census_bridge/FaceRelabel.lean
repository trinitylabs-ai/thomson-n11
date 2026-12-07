import familyA.PhysicalThree
import census_bridge.OneLabel

namespace Thomson.DelaunayHandoff.FaceRelabel
open ThreePhysicalGraphs

def corner (f : Face) : Fin 3 → Fin 11 := ![f.1,f.2.1,f.2.2]

/-- The face bijection uses one permutation of all eleven sites. Only the order
of the three corners inside each individual face is allowed to vary. -/
structure Matches (src dst : List Face) (σ : Equiv.Perm (Fin 11)) where
  fromArchive : {f // f ∈ dst} ≃ {f // f ∈ src}
  reorder : ∀ f, ∃ τ : Equiv.Perm (Fin 3),
    ∀ i, σ (corner f.val i) = corner (fromArchive f).val (τ i)

private theorem support_iff (p : Configuration 11) (f : Face) :
    support p f ↔ ∃ n : Dir, ∃ h : ℝ, dot n n = 1 ∧ 0<h ∧
    (∀ i, dot n (p (corner f i))=h) ∧ ∀ k, dot n (p k) ≤ h := by
  constructor
  · rintro ⟨n,hn,h,h₁,h₂,side⟩
    exact ⟨n,_,hn,h,fun i => by fin_cases i <;> simp_all [corner],side⟩
  · rintro ⟨n,h,hn,hp,he,side⟩
    have a := he 0
    have b := he 1
    have c := he 2
    simp [corner] at a b c
    exact ⟨n,hn,a.symm ▸ hp,b.trans a.symm,c.trans a.symm,a.symm ▸ side⟩

private theorem cone_iff (p : Configuration 11) (f : Face) (y : Dir) (b : Bool) :
    cone p f y b ↔ ∃ w : Fin 3 → ℝ, (∀ i, if b then 0<w i else 0≤w i) ∧
    ∀ k, y k = ∑ i, w i * p (corner f i) k := by
  constructor
  · rintro ⟨a,z,c,h,coord⟩
    refine ⟨![a,z,c],?_,?_⟩
    · intro i; cases b <;> fin_cases i <;> simp_all
    · simpa [corner,Fin.sum_univ_three] using coord
  · rintro ⟨w,hw,coord⟩
    refine ⟨w 0,w 1,w 2,?_,?_⟩
    · cases b <;> exact ⟨hw 0,hw 1,hw 2⟩
    · simpa [corner,Fin.sum_univ_three] using coord

private theorem support_pull {p : Configuration 11} {s d : Face} (σ : Equiv.Perm (Fin 11))
    (τ : Equiv.Perm (Fin 3)) (v : ∀ i, σ (corner d i)=corner s (τ i)) :
    support p s → support (p ∘ σ) d := by
  intro h
  obtain ⟨n,a,hn,ha,hd,all⟩ := (support_iff _ _).1 h
  exact (support_iff _ _).2 ⟨n,a,hn,ha,fun i => by simpa only [Function.comp_apply,v] using hd (τ i),
    fun i => all (σ i)⟩

private theorem cone_pull {p : Configuration 11} {s d : Face} (σ : Equiv.Perm (Fin 11))
    (τ : Equiv.Perm (Fin 3)) (v : ∀ i, σ (corner d i)=corner s (τ i)) (y : Dir) (b : Bool) :
    cone p s y b → cone (p ∘ σ) d y b := by
  intro h
  obtain ⟨w,hw,coord⟩ := (cone_iff _ _ _ _).1 h
  refine (cone_iff _ _ _ _).2 ⟨fun i => w (τ i),fun i => hw (τ i),?_⟩
  intro k
  simp only [Function.comp_apply,v]
  exact (coord k).trans (Equiv.sum_comp τ (fun i => w i * p (corner s i) k)).symm

theorem cone_transport {p : Configuration 11} {s d : Face} (σ : Equiv.Perm (Fin 11))
    (τ : Equiv.Perm (Fin 3)) (v : ∀ i, σ (corner d i)=corner s (τ i)) (y : Dir) (b : Bool) :
    cone p s y b ↔ cone (p ∘ σ) d y b := by
  refine ⟨cone_pull σ τ v y b,?_⟩
  intro h
  have rev (i) : σ.symm (corner s i) = corner d (τ.symm i) := by
    apply σ.injective
    simpa using (v (τ.symm i)).symm
  simpa [Function.comp_def] using cone_pull (p:=p ∘ σ) σ.symm τ.symm rev y b h

theorem physical_transport {src dst : List Face} {p : Configuration 11} {σ : Equiv.Perm (Fin 11)}
    (m : Matches src dst σ) (hp : physical p src) : physical (p ∘ σ) dst := by
  obtain ⟨hs,hn,sup,cover,disj,cap,r,rad,ceiling⟩ := hp
  refine ⟨sphere_reindex p σ hs,noCollisions_reindex p σ hn,?_,?_,?_,?_,r,
    Labelled.radius_reindex rad σ,ceiling⟩
  · intro f hf
    let d : {t // t ∈ dst} := ⟨f,hf⟩
    obtain ⟨τ,hτ⟩ := m.reorder d
    exact support_pull σ τ hτ (sup _ (m.fromArchive d).property)
  · intro y hy
    obtain ⟨s,hs',hy'⟩ := cover y hy
    let d := m.fromArchive.symm ⟨s,hs'⟩
    obtain ⟨τ,hτ⟩ := m.reorder d
    exact ⟨d.val,d.property,cone_pull σ τ hτ y false (by simpa [d] using hy')⟩
  · intro y hy f hf g hg fc gc
    let df : {t // t ∈ dst} := ⟨f,hf⟩
    let dg : {t // t ∈ dst} := ⟨g,hg⟩
    obtain ⟨τ,hτ⟩ := m.reorder df
    obtain ⟨υ,hυ⟩ := m.reorder dg
    have eq := disj y hy _ (m.fromArchive df).property _ (m.fromArchive dg).property
      ((cone_transport σ τ hτ y true).2 fc) ((cone_transport σ υ hυ y true).2 gc)
    exact congrArg Subtype.val (m.fromArchive.injective (Subtype.ext eq))
  · intro i j hij
    rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with h|h
    · exact cap _ _ h
    · have eq : dot (p (σ i)) (p (σ j)) = dot (p (σ j)) (p (σ i)) := by simp only [dot,mul_comm]
      exact eq ▸ cap _ _ h

end Thomson.DelaunayHandoff.FaceRelabel
#print axioms Thomson.DelaunayHandoff.FaceRelabel.physical_transport
