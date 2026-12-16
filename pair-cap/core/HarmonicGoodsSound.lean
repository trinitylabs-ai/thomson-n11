import HarmonicPatches
import HarmonicIndexSound
import HarmonicRecord
namespace Thomson.Radix.Fan
open Finset Thomson.Solid.Jet Ideal Collection Collection.B6 Thomson.PairModel Thomson.PairEdge
open Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

theorem cost_paid (p : Config) (hs : OnUnitSphere p) (e : Edge)
    (q : Q4) (v : UV) (w : Nat) (h : goods q v w = true) :
    value (DX p e) (payout v w) = physical p (fun z => coords z q * uv z v) := by
  induction v generalizing w with
  | nil => simp [payout,value,uv,physical]
  | cons a v ih =>
    obtain ⟨i,j,n⟩ := a
    simp only [goods,Bool.and_eq_true] at h
    rw [payout,value_append,emitted p hs e h.1,ih _ h.2,← phy_mul,← phy_plus]
    apply congrArg (physical p)
    funext z
    simp only [mon,ev,coords,uv]
    ring

def scope (z : Six) (rs : List Raw) (q : Q4) := coords z q * uv z (clean (gather rs q pats))
def segment (z : Six) (rs : List Raw) (qs : List Q4) := (qs.map (scope z rs)).sum

theorem pack_paid (p : Config) (hs : OnUnitSphere p) (e : Edge)
    (rs : List Raw) (qs : List Q4) (v : List UV) (w : List Nat)
    (h : fits qs v w = true)
    (hd : (qs.take v.length).map (fun q => clean (gather rs q pats)) = v) :
    value (DX p e) (pack v w) = physical p (fun z => segment z rs (qs.take v.length)) := by
  induction v generalizing qs w with
  | nil => simp [pack,value,segment,physical]
  | cons a v ih =>
    cases qs with
    | nil => simp [fits] at h
    | cons q qs =>
      cases w with
      | nil => simp [fits] at h
      | cons b w =>
        simp only [fits,Bool.and_eq_true] at h
        simp only [List.length_cons,List.take_succ_cons,List.map_cons,List.cons.injEq] at hd
        rw [pack,value_append,cost_paid p hs e q a b h.1,ih qs w h.2 hd.2,← phy_plus]
        rw [← hd.1]
        simp only [segment,scope,List.length_cons,List.take_succ_cons,List.map_cons,List.sum_cons]

theorem balance_sound (x : ℕ → ℝ) {a b c : Vec} (h : balance a b c = true) :
    value x c = value x a + value x b := by
  have ht := zero_eval x _ h
  rw [join_eval,join_eval,value_scale] at ht
  push_cast at ht
  linarith only [ht]

def rest (z : Six) (rs : List Raw) (m i : ℕ) := segment z rs ((all4 m).drop i)

theorem Passage.sound (p : Config) (hs : OnUnitSphere p) (e : Edge)
    {rs : List Raw} {m i j : ℕ} {r : Vec} (h : Passage rs m i j r) :
    value (DX p e) r + physical p (fun z => rest z rs m j) =
     physical p (fun z => rest z rs m i) := by
  induction h with
  | @unit k l v w r ht hf hp hc =>
    have h := zero_eval (DX p e) _ hp
    rw [join_eval,combinedRow,sorted_eval,value_scale] at h
    push_cast at h
    have hv : value (DX p e) r = value (DX p e) (pack v w) := by linarith only [h]
    rw [hv,pack_paid p hs e rs _ v w hf (eq_of_beq ht),← phy_plus,← hc]
    apply congrArg (physical p)
    funext z
    simp only [rest,segment,← List.sum_append,← List.map_append,← List.drop_drop,
      List.take_append_drop]
  | glue ha hb he ia ib => rw [balance_sound _ he,add_assoc,ib,ia]

theorem mapR (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp
theorem flatR (n : ℕ) (f : ℕ → List ℝ) :
    ((List.range n).flatMap f).sum = ∑ i ∈ range n, (f i).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.flatMap_append,List.sum_append,ih,sum_range_succ]; simp

theorem sum_as_list (m : ℕ) (f : Q4 → ℝ) :
    ∑ q ∈ sphere m, f q = ((all4 m).map f).sum := by
  rw [s4,all4]
  simp only [List.map_flatMap,flatR,List.map_map,mapR,Function.comp_apply]

def upto (z : Six) (rs : List Raw) (m : ℕ) :=
  ∑ k ∈ range m, ∑ q ∈ sphere k, scope z rs q

theorem Account.sound (p : Config) (hs : OnUnitSphere p) (e : Edge)
    {rs : List Raw} {i j : ℕ} {r : Vec} (h : Account rs i j r) :
    physical p (fun z => upto z rs i) + value (DX p e) r =
    physical p (fun z => upto z rs j) := by
  induction h with
  | @atom m n v h hl =>
    have hv := h.sound p hs e
    simp only [rest,← hl,List.drop_length,List.drop_zero,segment,List.map_nil,List.sum_nil] at hv
    have hz : physical p (fun _ => 0) = 0 := by simp [physical]
    rw [hz,add_zero] at hv
    rw [hv,← phy_plus]
    apply congrArg (physical p)
    funext z
    rw [upto,upto,sum_range_succ,sum_as_list]
  | glue ha hb he ia ib => rw [balance_sound _ he,← add_assoc,ia,ib]

theorem Account.closed (p : Config) (hs : OnUnitSphere p) (e : Edge)
    {rs : List Raw} {r : Vec} (hl : rs.length = 102) (h : Account rs 0 20 r) :
    value (DX p e) r = physical p (fun z => priceTrace z 0 rs) := by
  have hv := h.sound p hs e
  have hz : physical p (fun z => upto z rs 0) = 0 := by simp [upto,physical]
  rw [hz,zero_add] at hv
  rw [hv]
  apply congrArg (physical p)
  funext z
  exact priceBijection rs hl z
end
end Thomson.Radix.Fan
#print axioms Thomson.Radix.Fan.Account.closed
