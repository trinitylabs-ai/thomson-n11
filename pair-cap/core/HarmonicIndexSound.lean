import HarmonicIndex
import BatchHarmonicView
import BatchPairMass
namespace Thomson.Radix.Fan
open Thomson.PairModel Thomson.PairModel.Layout Thomson.Radix.Ideal Thomson.PairEdge
open Thomson.Radix.Collection.B6 Thomson.FixedRows.B6 Thomson.Solid.Jet
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

theorem up2zero (p : Config) : avg p (0,0,0,0,0,0) = 1 := by
  rw [← up2,← ordinary_zero p,ordinary,coordinate,avg2]
  apply congrArg orbit
  funext j
  simp only [onSites,mul_one]

theorem source (p : Config) (e : Edge) {i : ℕ} (hi : i ≤ 3900) :
    DX p e i = avg p (fromSlot i) := by
  by_cases h : i = 0
  · subst i
    exact (up2zero p).symm
  by_cases h' : i ≤ 17
  · rw [DX,withOne,if_neg h,Dval,d16Mode,if_neg h,if_pos h',orbit2Mode,rawOrbit_eval,
      coordinate,fromSlot,if_neg h,if_pos h',← up2,avg2]
    apply congrArg orbit
    funext u
    simp only [onSites,mul_one]
  by_cases h'' : i ≤ 221
  · rw [DX,withOne,if_neg h,Dval,d16Mode,if_neg h,if_neg h',if_pos h'',orbit3Mode,
      rawOrbit_eval,coordinate,fromSlot,if_neg h,if_neg h',if_pos h'',← up3,avg3]
    apply congrArg orbit
    funext u
    simp only [onSites,mul_one,mul_assoc]
  · rw [fromSlot,if_neg h,if_neg h',if_neg h'',← dx_rep p e (by omega : i-222 < 3679)]
    congr 1
    omega

theorem lowerSource (p : Config) (e : Edge) {i : ℕ} {w : List ℕ} (hi : check w i = true) :
    DX p e (222+reduceHint w i % 4096) = DX p e i := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hi
  by_cases h : i < 222
  · rw [source p e hi.1]
    exact validated p e _ _ (by simpa only [if_pos h] using hi.2)
  · rw [reduceHint,if_neg h,Nat.mod_eq_of_lt (by omega),show 222+(i-222) = i by omega]

theorem lowerPrice (p : Config) (e : Edge) {v : Vec} {w : List ℕ}
    (hv : v.all (fun a => check w a.1) = true) :
    value (DX p e) (lower w v) = value (DX p e) v := by
  induction v with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨i,n⟩ := a
    simp only [List.all_cons,Bool.and_eq_true] at hv
    change (n:ℝ) * DX p e (222 + reduceHint w i % 4096) + value (DX p e) (lower w r) =
      (n:ℝ) * DX p e i + value (DX p e) r
    rw [lowerSource p e hv.1,ih hv.2]

theorem emitted (p : Config) (hs : OnUnitSphere p) (e : Edge)
    {h : ℕ} {t : Powers} (ht : rowPass h t = true) (n : ℤ) :
    value (DX p e) (emit h n) = (n:ℝ) * physical p (mon t) := by
  obtain ⟨a,b,c,d,g,f⟩ := t
  simp only [rowPass,test,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨t0,t1⟩,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := ht
  simp only [folded p hs,emit,value,pos,up2,up3,validated p e _ _ t0,validated p e _ _ t1,
    validated p e _ _ t2,validated p e _ _ t3,validated p e _ _ t4,
    validated p e _ _ t5,validated p e _ _ t6,Int.cast_mul,Int.cast_ofNat]
  ring
end
end Thomson.Radix.Fan
#print axioms Thomson.Radix.Fan.emitted
