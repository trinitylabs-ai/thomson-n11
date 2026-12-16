import HarmonicFour
namespace Thomson.Radix.Fan
open Finset Thomson.Solid Thomson.Solid.Jet
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6100

def priceSpot (z : Six) (rs : List Raw) (c : ℕ) (q : Q4) :=
  (factor4 q:ℝ) * coords z q * uv z (atom4 rs c q)
theorem priceSpot_sum (z : Six) (rs : List Raw) (c m : ℕ) :
    (∑ q ∈ sphere m, priceSpot z rs c q) =
    spread z m (layer z (raw (rs.getD (m*6+c) []))) := by
  rw [s4,spread]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun h hh => ?_
  rw [mem_range] at ha hb hh
  have ha' : a ≤ m := by omega
  have hb' : b ≤ a := by omega
  have hh' : h ≤ m-a := by omega
  rw [priceSpot,factor4_eval m a b h ha' hb' hh']
  simp only [coords,prodCross,atom4,colA,colB,layer,order4,show b+(a-b)=a by omega,
    show a+h+(m-a-h)=m by omega]
  ring

def factorPatch (z : Six) (d : Patch) :=
  let (_,k,h,e,v) := d
  (v:ℝ)*z.u^k*z.v^h*coords z e

theorem single_patch (rs : List Raw) (d : Patch) (hd : validPatch d = true) (z : Six) :
    (∑ t ∈ bounded 19, coords z t * uv z (patch rs t d)) =
      factorPatch z d * ∑ q ∈ bounded 16, priceSpot z rs d.1 q := by
  obtain ⟨c,k,h,e,v⟩ := d
  simp only [validPatch,Bool.and_eq_true,decide_eq_true_eq] at hd
  rw [mul_sum,← shift_sum e hd.2]
  refine sum_congr rfl fun t _ => ?_
  simp only [patch,factorPatch,priceSpot]
  by_cases he : below e t
  · simp only [if_pos he]
    split
    · have eh : t = sum4 e (diff4 t e) := by
        simp only [below] at he
        simp only [sum4,diff4,Prod.ext_iff];omega
      rw [translate_eval,congrArg (coords z) eh,joined,Int.cast_mul,Int.cast_natCast]
      ring
    · simp [uv]
  · simp [he,uv]

def factorList (z : Six) (ds : List Patch) (c : ℕ) :=
   (ds.map fun d => if d.1=c then factorPatch z d else 0).sum

theorem mark_patch (z : Six) (c : ℕ) (hc : c < 6) : factorList z pats c = mark z c := by
  interval_cases c <;>
    norm_num [factorList,pats,factorPatch,coords,mark,Six.nn,d00,d01,d10,d11,det] <;> ring

theorem patch_sum (rs : List Raw) (ds : List Patch) (hd : ds.all validPatch = true) (z : Six) :
    (∑ t ∈ bounded 19, coords z t * uv z (gather rs t ds)) =
    ∑ c ∈ range 6, factorList z ds c * ∑ q ∈ bounded 16, priceSpot z rs c q := by
  induction ds with
  | nil => simp [factorList,gather,uv]
  | cons a ds ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hd
    have hm : a.1 < 6 := by
      have ha := hd.1
      simp only [validPatch,Bool.and_eq_true,decide_eq_true_eq] at ha
      exact ha.1
    have hp (c : ℕ) : factorList z (a::ds) c =
        (if a.1=c then factorPatch z a else 0) + factorList z ds c := rfl
    simp only [gather,blend,add_apply,mul_add,sum_add_distrib,hp,add_mul,ite_mul,zero_mul]
    rw [sum_ite_eq,if_pos (mem_range.mpr hm),single_patch rs a hd.1 z,ih hd.2]

theorem trace_get (z : Six) (i : ℕ) (rs : List Raw) :
    priceTrace z i rs = ∑ k ∈ range rs.length, cost z (i+k) (raw (rs.getD k [])) := by
  induction rs generalizing i with
  | nil => simp [priceTrace]
  | cons a r ih =>
    rw [priceTrace,List.length_cons,sum_range_succ',ih]
    rw [add_comm]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,
      List.getElem?_cons_zero,Option.getD_some,Nat.add_zero]
    congr 1
    exact sum_congr rfl fun k hk => by rw [show i+1+k=i+(k+1) by omega]

theorem priceBijection (rs : List Raw) (h : rs.length=102) (z : Six) :
    (∑ m ∈ range 20, ∑ q ∈ sphere m, coords z q * uv z (clean (gather rs q pats))) =
    priceTrace z 0 rs := by
  simp only [clean_eval]
  rw [← bound_sum 19,patch_sum rs pats pats_ok,trace_get,h]
  simp only [Nat.zero_add]
  rw [show 102 = 17*6 by decide,cut,sum_comm]
  refine sum_congr rfl fun c hc => ?_
  rw [mark_patch z c (mem_range.mp hc),bound_sum,mul_sum]
  exact sum_congr rfl fun m _ => by
    rw [priceSpot_sum,cost,Nat.mul_comm m 6,Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp hc),
      Nat.mul_add_div (by decide : 0 < 6),Nat.div_eq_of_lt (mem_range.mp hc),Nat.add_zero]
end
end Thomson.Radix.Fan
#print axioms Thomson.Radix.Fan.priceBijection
