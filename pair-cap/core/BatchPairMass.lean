import PairModelMass
import BatchPairCurve
import BatchPairBridge

-- Begin PairModelMassSound.lean

/-! Two of the seven residual identities.  The chord row uses the same
integer powers table as the unmarked Legendre blocks, without the ν₁
elimination because both moment coordinates exist in D16. -/
namespace Thomson.Radix.Collection.B6
open Thomson.PairModel Thomson.FixedRows.B6 Thomson.PairEdge Finset
open Thomson.PairModel.Layout
noncomputable section
set_option maxHeartbeats 1500000

def ordinary (p : Config) (n : ℕ) := coordinate (k:=2) p [(0,1,n)]

theorem ordinary_zero (p : Config) : ordinary p 0 = 1 := by
  rw [ordinary,power_two]
  simp [edge_count]

theorem marginal3 (p : Config) (n : ℕ) :
    coordinate (k:=3) p [(0,1,n)] = ordinary p n := by
  let F := fun u : Inj 2 => onSites p u [(0,1,n)]
  refine Eq.trans ?_ (orbit_tail (by decide : 2 < 11) F)
  exact permutation ((Equiv.swap 1 2).trans (Equiv.swap 0 1))
    (fun u : Inj 3 => F (tailSites u))

theorem marginal4 (p : Config) (n : ℕ) :
    coordinate (k:=4) p [(0,1,n)] = ordinary p n := by
  let F := fun u : Inj 3 => onSites p u [(0,1,n)]
  refine Eq.trans ?_ (Eq.trans (orbit_tail (by decide : 3 < 11) F) (marginal3 p n))
  exact permutation ((Equiv.swap 1 2).trans (Equiv.swap 0 1))
    (fun u : Inj 4 => F (tailSites u))

theorem dx_pair (p : Config) (e : Edge) {i : ℕ} (hi : 0 < i) (h : i ≤ 17) :
    DX p e i = ordinary p (i-1) := by
  rw [DX,withOne,if_neg (by omega),Dval,d16Mode,if_neg (by omega),if_pos h,
    orbit2Mode,rawOrbit_eval]
  rfl

theorem dx_nu (p : Config) (e : Edge) {i : ℕ} (hi : 3901 ≤ i) (h : i ≤ 3934) :
    DX p e i = nu p (3934-i) := by
  rw [DX,withOne,if_neg (by omega),Dval,d16Mode,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_pos h,Mode.eval]

theorem dx_mass (p : Config) (e : Edge) {i : ℕ} (h : massAllowed i = true) :
    DX p e i = ordinary p (massKey i) := by
  by_cases h0 : i = 0
  · subst i
    rw [massKey,if_pos rfl,ordinary_zero]
    rfl
  rw [massKey,if_neg h0]
  by_cases h1 : i ≤ 17
  · rw [if_pos h1]
    exact dx_pair p e (by omega) h1
  rw [if_neg h1]
  rw [massAllowed,if_neg h1] at h
  rw [DX,withOne,if_neg h0,Dval,d16Mode,if_neg h0,if_neg h1]
  by_cases h2 : i ≤ 221
  · rw [if_pos h2] at h
    rw [if_pos h2,if_pos h2,orbit3Mode,rawOrbit_eval]
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [← marginal3]
    simp only [coordinate,onSites,h.1,h.2,pow_zero,one_mul]
  · rw [if_neg h2] at h
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h3,a⟩,b⟩,c⟩,d⟩,f⟩ := h
    rw [if_neg h2,if_neg h2,if_pos h3,orbit4Mode,rawOrbit_eval,← marginal4]
    simp only [coordinate,onSites,a,b,c,d,f,pow_zero,one_mul]

theorem mass_eq (p : Config) (e : Edge) (v : Vec) (h : v.all (fun a => massAllowed a.1) = true) :
    value (DX p e) v = value (ordinary p) (v.map fun a => (massKey a.1,a.2)) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨k,z⟩ := a
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp only [List.map_cons,value,dx_mass p e h.1,ih h.2]

theorem constant_zero (p : Config) (e : Edge) : price (DX p e) constant = 0 := by
  rw [price,mass_eq p e _ check_constant.1,sound check_constant.2,value,zero_div]

theorem chordPart_eq {p : Config} (s : OnUnitSphere p) (c : NoCollisions p)
    (e : Edge) {i : ℕ} (h : chordAllowed i = true) :
    value (nu p) (chordPart i) = (8:ℝ)^16 * DX p e i := by
  simp only [chordAllowed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨hl,hu⟩|⟨hl,hu⟩
  · rw [chordPart,if_pos hu,value_scale,Curve.powers_nu s c _ (by omega),
      dx_pair p e hl hu,ordinary,shared_power s c]
    push_cast
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]
  · rw [chordPart,if_neg (by omega),value,value,dx_nu p e hl hu,add_zero]
    push_cast
    norm_num

theorem chord_eq {p : Config} (s : OnUnitSphere p) (c : NoCollisions p) (e : Edge)
    (v : Vec) (h : v.all (fun a => chordAllowed a.1) = true) :
    value (nu p) (chordVec v) = (8:ℝ)^16 * value (DX p e) v := by
  induction v with
  | nil => simp [chordVec,value]
  | cons a v ih =>
    obtain ⟨k,z⟩ := a
    simp only [List.all_cons,Bool.and_eq_true] at h
    unfold chordVec at ih ⊢
    simp only [List.flatMap_cons,value_append,value_scale,ih h.2,chordPart_eq s c e h.1,value]
    ring

theorem chord_zero {p : Config} (s : OnUnitSphere p) (c : NoCollisions p) (e : Edge) :
    price (DX p e) chord = 0 := by
  have h := sound check_chord.2 (nu p)
  rw [chord_eq s c e _ check_chord.1,value] at h
  rw [price,(mul_eq_zero.mp h).resolve_left (by norm_num),zero_div]

end
end Thomson.Radix.Collection.B6
#print axioms Thomson.Radix.Collection.B6.constant_zero
#print axioms Thomson.Radix.Collection.B6.chord_zero
