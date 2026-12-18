import Tangent731
import ArcBounds731
namespace Thomson.R731
set_option maxHeartbeats 1600000
def innerI (x y : Fin 3 → Iv) : Iv :=
  ((x 0).mul (y 0)).add (((x 1).mul (y 1)).add ((x 2).mul (y 2)))
def subIv (a b : Iv) : Prop := b.lo ≤ a.lo ∧ a.hi ≤ b.hi
instance (a b : Iv) : Decidable (subIv a b) := by unfold subIv; infer_instance
def rowOK (i : Fin 11) (r : Coeff) (y : Fin 3 → Iv) : Prop :=
  subIv (innerI y (Rbox i)) r.a ∧ subIv (innerI y (Ebox i)) r.p ∧ subIv (innerI y (Fbox i)) r.q
instance (i : Fin 11) (r : Coeff) (y : Fin 3 → Iv) : Decidable (rowOK i r y) := by
  unfold rowOK; infer_instance
def tabOK (i : Fin 11) (a : Table) : Prop :=
  (∀ z, a.w z = refWi z ∧ rowOK i (a.rows z) (fun k => Iv.pt (refVi z k))) ∧
    ∀ j, rowOK i (a.gaps j) (Rbox j)
instance (i : Fin 11) (a : Table) : Decidable (tabOK i a) := by
  unfold tabOK; infer_instance

theorem innerI_sound {x y : Fin 3 → Iv} {u v : Fin 3 → ℝ} {a : Iv}
    (ha : subIv (innerI x y) a) (hu : ∀ k, (x k).Holds (u k)) (hv : ∀ k, (y k).Holds (v k)) :
    a.Holds (arcDot u v) := by
  have h : (innerI x y).Holds (arcDot u v) := by
    simp [arcDot,Fin.sum_univ_succ]
    exact ivAdd (ivMul (hu 0) (hv 0)) (ivAdd (ivMul (hu 1) (hv 1)) (ivMul (hu 2) (hv 2)))
  exact ⟨(val_mono ha.1).trans h.1, h.2.trans (val_mono ha.2)⟩

theorem tableFits {i : Fin 11} {T : Table} {R : Fin 11 → Fin 3 → ℝ} {e f : Fin 3 → ℝ}
    (ok : tabOK i T) (hr : ∀ j k, (Rbox j k).Holds (R j k))
    (he : ∀ k, (Ebox i k).Holds (e k)) (hf : ∀ k, (Fbox i k).Holds (f k)) :
    T.Fits R i e f refW refV := by
  have h (y : Fin 3 → Iv) (r : Coeff) (v : Fin 3 → ℝ)
      (ho : rowOK i r y) (hv : ∀ k, (y k).Holds (v k)) : r.Fits v (R i) e f :=
    ⟨innerI_sound ho.1 hv (hr i),innerI_sound ho.2.1 hv he,innerI_sound ho.2.2 hv hf⟩
  exact ⟨fun z => ⟨congrArg val (ok.1 z).1, h _ _ _ (ok.1 z).2 (fun k => ptH _)⟩,
    fun j => h _ _ _ (ok.2 j) (hr j)⟩
end Thomson.R731
