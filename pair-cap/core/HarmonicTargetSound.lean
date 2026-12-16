import HarmonicTarget
import HarmonicGoodsSound
namespace Thomson.Radix.Fan
open Finset Thomson.Solid.Jet Ideal Collection Collection.B6 Thomson.PairModel Thomson.PairEdge
open Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 13500

theorem no_patch {rs : List Raw} {m : ℕ} {d : Patch} {q : Q4}
    (h : dead rs m d = true) (hq : order4 q = m) : patch rs q d = [] := by
  obtain ⟨c,k,l,b,y⟩ := d
  simp only [dead,List.isEmpty_iff] at h
  simp only [patch]
  split
  · rename_i hb
    split
    · have he : order4 (diff4 q b) = m - order4 b := by
        unfold below at hb
        simp only [order4,diff4] at *
        omega
      rw [atom4,he,h]
      simp [raw,translate]
    · rfl
  · rfl

theorem no_orders {rs : List Raw} {m : ℕ} {q : Q4} {ds : List Patch}
    (h : ds.all (dead rs m) = true) (hq : order4 q = m) : gather rs q ds = [] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [gather,no_patch h.1 hq,ih h.2]
    rfl

theorem upto_quiet {rs : List Raw} {n : ℕ} (hn : n ≤ 20)
    (h : quiet rs n = true) (z : Six) :
    upto z rs n = upto z rs 20 := by
  unfold upto
  apply sum_subset (range_mono hn)
  intro m hm hnm
  simp only [quiet,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at h
  have hh := (h m (mem_range.mp hm)).resolve_left (mt mem_range.mpr hnm)
  apply sum_eq_zero
  intro q hq
  rw [scope,no_orders (List.all_eq_true.mpr hh) ((in_sphere _ _).mp hq)]
  simp [uv,clean]

theorem checked_arm {p : Config} (hs : OnUnitSphere p) (e : Edge) {v : Book}
    (h : ∀ t ∈ v, t.1.valid ∧ safe t.1 t.2 = true) (hr : ranged (attached v) = true)
    {rs : List Raw} (he : Traced (attached v) 0 rs)
    {n : ℕ} {r : Vec} (hl : rs.length = 102) (hn : n ≤ 20) (hq : quiet rs n = true)
    (ha : Account rs 0 n r) {a : Arm} {w : List ℕ} {f : ℕ} (hd : due a w f r = true) :
    0 ≤ price (DX p e) a := by
  have hv := ha.sound p hs e
  have hz : physical p (fun z => upto z rs 0) = 0 := by simp [upto,physical]
  have hx : (fun z => upto z rs n) = (fun z => priceTrace z 0 rs) := by
    funext z
    rw [upto_quiet hn hq]
    exact priceBijection _ hl _
  rw [hz,zero_add,hx] at hv
  have hp : 0 ≤ value (DX p e) r := hv.symm ▸ trace_pos hs h hr he
  simp only [due,Bool.and_eq_true,decide_eq_true_eq] at hd
  have hz' := zero_eval (DX p e) _ hd.2
  rw [join_eval,sorted_eval,value_scale,lowerPrice p e hd.1.2] at hz'
  push_cast at hz'
  apply div_nonneg _ (Nat.cast_nonneg _)
  have hf : (0:ℝ) < (f:ℝ) := by exact_mod_cast hd.1.1.2
  exact nonneg_of_mul_nonneg_right (show 0 ≤ (f:ℝ) * value (DX p e) a.2 by
    linarith only [hz',hp]) hf
end
end Thomson.Radix.Fan
#print axioms Thomson.Radix.Fan.checked_arm
