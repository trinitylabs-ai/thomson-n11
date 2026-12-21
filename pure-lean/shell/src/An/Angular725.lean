import Twin
import Turn18
import Archived725
import Archived1155

/- The Delaunay rows refer to the angles in the *Euclidean chord*
   triangles. For a fixed edge their cosines have the common factor
   sqrt ((1+t)/2), so the signed spherical angle test is sufficient.
   Works on a coplanar quadrilateral, with no strict edge hypothesis. -/
namespace Thomson.Graph18.Joined.Angular
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option Elab.async true
abbrev Site := Fin 11
abbrev Points := Configuration 11
variable {p : Points} {fs : List Face} {f g : Face} {a b c d : Site}

def proper (f : Face) : Prop :=
  f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2
instance (f : Face) : Decidable (proper f) := by unfold proper; infer_instance

private theorem radial (hp : physical p fs) (hf : f ∈ fs) (r : Rot f a b c)
    (dist : proper f) :
    Near p a b ∧ Near p a c ∧ Near p b c ∧ det3 (p a) (p b) (p c) ≠ 0 := by
  obtain ⟨hab,hac,hbc⟩ := rot_distinct r dist
  have h : tri fs a b c := by
    refine ⟨f,hf,?_,?_,?_,hab,hac,hbc⟩ <;> rcases r with rfl|rfl|rfl <;> simp
  obtain ⟨ab,ac,bc,-⟩ := h.info hp
  obtain ⟨n,hn,h0,nb,nc,-⟩ := support_rot r (hp.2.2.1 f hf)
  exact ⟨ab,ac,bc,det3_ne_zero _ _ _ n (unit_dot hp.1 a) (unit_dot hp.1 b)
    (unit_dot hp.1 c) hn h0 nb nc (by linarith only [ab.2]) (by linarith only [ac.2])
    (by linarith only [bc.2])⟩

def chordCos (t u v : ℝ) := (1+t-u-v) / √(4*((1-u)*(1-v)))
def gamma (x : Points) (a b c : Site) : ℝ :=
  arccos (chordCos (dot (x a) (x b)) (dot (x a) (x c)) (dot (x b) (x c)))

theorem shared (t u v D : ℝ) (h : -1 < t) (hd : 0 < D)
    (hs : D^2 = 1+2*t*u*v-t^2-u^2-v^2) :
    chordCos t u v = √((1+t)/2) * sin (arctan ((1+t-u-v)/D)) := by
  let z := 1+t-u-v
  have m : 0 < (1+t)/2 := by linarith
  have e : √(1+(z/D)^2) = √(D^2+z^2)/D := by
    rw [show 1+(z/D)^2 = (D^2+z^2)/D^2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq hd.le]
  have ee : √(D^2+z^2) = √((1+t)/2) * √(4*((1-u)*(1-v))) := by
    rw [← Real.sqrt_mul m.le,hs]
    unfold z
    congr 1
    ring
  change z / _ = _ * sin (arctan (z / D))
  rw [Real.sin_arctan,e,ee,div_div_div_cancel_right₀ hd.ne']
  have r := Real.sqrt_pos.mpr m
  rw [← mul_div_assoc, mul_div_mul_left _ _ r.ne']

private theorem combine {t u v w z D H : ℝ} (ht : -1 < t)
    (h : 0 < D) (j : 0 < H)
    (hs : D^2 = 1+2*t*u*v-t^2-u^2-v^2) (js : H^2 = 1+2*t*w*z-t^2-w^2-z^2)
    (hh : 0 ≤ 2*arctan ((1+t-u-v)/D) + 2*arctan ((1+t-w-z)/H)) :
    arccos (chordCos t u v) + arccos (chordCos t w z) ≤ π := by
  have r : -arctan ((1+t-u-v)/D) ≤ arctan ((1+t-w-z)/H) := by linarith only [hh]
  have s := sin_le_sin_of_le_of_le_pi_div_two
    (neg_le_neg (arctan_lt_pi_div_two _).le) (arctan_lt_pi_div_two _).le r
  rw [sin_neg] at s
  have q : -chordCos t u v ≤ chordCos t w z := by
    rw [shared _ _ _ _ ht h hs, shared _ _ _ _ ht j js, ← mul_neg]
    exact mul_le_mul_of_nonneg_left s (sqrt_nonneg _)
  have e := arccos_le_arccos q
  rw [arccos_neg] at e
  linarith only [e]

theorem hinge (hp : physical p fs) (hf : f ∈ fs) (hg : g ∈ fs)
    (ne : f ≠ g) (r : Rot f a b c) (s : Rot g a b d ∨ Rot g b a d)
    (fd : proper f) (gd : proper g) :
    gamma p a b c + gamma p a b d ≤ π := by
  obtain ⟨ab,ac,bc,hc⟩ := radial hp hf r fd
  have hd : Near p a d ∧ Near p b d ∧ det3 (p a) (p b) (p d) ≠ 0 := by
    rcases s with s|s
    · exact (radial hp hg s gd).2
    · obtain ⟨-,bd,ad,hn⟩ := radial hp hg s gd
      rw [show det3 (p a) (p b) (p d) = -det3 (p b) (p a) (p d) by unfold det3;ring]
      exact ⟨ad,bd,neg_ne_zero.mpr hn⟩
  have h : 0 ≤ edgeSum p a b c + edgeSum p a b d := by
    rcases s with s|s
    · exact signedEdge hp hf hg ne r s fd gd
    · exact Twin.signedFlip hp hf hg ne r s fd gd
  unfold edgeSum at h
  rw [opposite hp.1 ab ac bc hc,opposite hp.1 ab hd.1 hd.2.1 hd.2.2] at h
  exact combine (by linarith only [ab.1] : -1 < dot (p a) (p b))
    (abs_pos.mpr hc) (abs_pos.mpr hd.2.2)
    (det_sq _ _ _ (unit_dot hp.1 a) (unit_dot hp.1 b) (unit_dot hp.1 c))
    (det_sq _ _ _ (unit_dot hp.1 a) (unit_dot hp.1 b) (unit_dot hp.1 d)) h

def star (x : Points) (mesh : List Face) (i : Site) : ℝ :=
  ((mesh.filter (fun g => hasVertex g i)).map (fun g =>
      arccos (cosGap x i (others g i).1 (others g i).2))).sum

structure Row where
  a : Site
  b : Site
  c : Site
  d : Site
  f : Face
  g : Face

def fits (mesh : List Face) (j : Row) : Prop :=
  j.f ∈ mesh ∧ j.g ∈ mesh ∧ j.f ≠ j.g ∧ Rot j.f j.a j.b j.c ∧
    (Rot j.g j.a j.b j.d ∨ Rot j.g j.b j.a j.d)

instance (mesh : List Face) (j : Row) : Decidable (fits mesh j) := by
  unfold fits Rot
  infer_instance

def ok (mesh : List Face) (rows : List Row) :=
  decide (mesh.Nodup ∧ rows.length = 27 ∧
    (rows.map fun j => (min j.a j.b, max j.a j.b)).Nodup) &&
  mesh.all (fun f => decide (proper f)) && rows.all (fun j => decide (fits mesh j))

def sound (mesh : List Face) (rows : List Row) (x : Points) :=
  (∀ i : Site, star x mesh i = 2*π) ∧
  (∀ j ∈ rows, gamma x j.a j.b j.c + gamma x j.a j.b j.d ≤ π)

theorem valid (rows : List Row) (v : ok fs rows = true) (hp : physical p fs) :
    sound fs rows p := by
  unfold ok at v
  rw [Bool.and_eq_true,Bool.and_eq_true] at v
  have fdist : ∀ f ∈ fs, proper f :=
    fun f hf => of_decide_eq_true (List.all_eq_true.mp v.1.2 f hf)
  constructor
  · exact Turn18.angle_sum_list hp fdist (of_decide_eq_true v.1.1).1
  · intro r hr
    have h : fits fs r := of_decide_eq_true (List.all_eq_true.mp v.2 r hr)
    exact hinge hp h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 (fdist _ h.1) (fdist _ h.2.1)

end
end Thomson.Graph18.Joined.Angular
#print axioms Thomson.Graph18.Joined.Angular.hinge
#print axioms Thomson.Graph18.Joined.Angular.valid
