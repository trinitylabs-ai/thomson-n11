import BatchTrace
import HarmonicStencil
namespace Thomson.Radix.Fan
open Finset Thomson.Solid Thomson.Solid.Jet
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 7000
def coords (z : Six) (q : Q4) :=
  z.p^q.1 * z.q^q.2.1 * z.r^q.2.2.1 * z.s^q.2.2.2
theorem joined (z : Six) (e t : Q4) : coords z (sum4 e t) = coords z e * coords z t := by
  simp only [coords,sum4,pow_add]
  ring
def sphere (n : ℕ) : Finset Q4 :=
  ((range (n+1)) ×ˢ (range (n+1)) ×ˢ (range (n+1)) ×ˢ (range (n+1))).filter
     (fun t => order4 t = n)
theorem in_sphere (t : Q4) (n : ℕ) : t ∈ sphere n ↔ order4 t = n := by
  simp only [sphere,mem_filter,mem_product,mem_range,order4]
  omega
abbrev Triple := Σ _ : ℕ, Σ _ : ℕ, ℕ
def labels4 (n : ℕ) : Finset Triple :=
  (range (n+1)).sigma fun a => (range (a+1)).sigma fun _ => range (n-a+1)
def toQuad (n : ℕ) (v : Triple) : Q4 :=
  (v.2.1,v.1-v.2.1,v.2.2,n-v.1-v.2.2)
def fromQuad (t : Q4) : Triple := ⟨colA t,t.1,t.2.2.1⟩
theorem s4 (n : ℕ) (F : Q4 → ℝ) :
    (∑ t ∈ sphere n, F t) = ∑ a ∈ range (n+1), ∑ b ∈ range (a+1), ∑ c ∈ range (n-a+1),
      F (b,a-b,c,n-a-c) := by
  have eq : (∑ v ∈ labels4 n, F (toQuad n v)) = ∑ t ∈ sphere n, F t := by
    refine sum_nbij' (toQuad n) fromQuad ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a,b,c⟩ h
      simp only [labels4,mem_sigma,mem_range] at h
      rw [in_sphere]
      simp only [order4,toQuad];omega
    · rintro ⟨p,q,r,s⟩ h
      simp only [in_sphere,order4] at h
      simp only [labels4,mem_sigma,mem_range,fromQuad,colA];omega
    · rintro ⟨a,b,c⟩ h
      simp only [labels4,mem_sigma,mem_range] at h
      simp only [fromQuad,toQuad,colA,show b+(a-b)=a by omega]
    · rintro ⟨p,q,r,s⟩ h
      simp only [in_sphere,order4] at h
      change (p,p+q-p,r,n-(p+q)-r) = (p,q,r,s)
      rw [show p+q-p = q by omega,show n-(p+q)-r = s by omega]
    · intros; rfl
  rw [← eq]
  simp only [labels4,sum_sigma,toQuad]

def bounded (n : ℕ) := ((range (n+1)) ×ˢ (range (n+1)) ×ˢ (range (n+1)) ×ˢ (range (n+1))).filter
     (fun t : Q4 => order4 t ≤ n)
theorem in_bounded (t : Q4) (n : ℕ) : t ∈ bounded n ↔ order4 t ≤ n := by
  simp only [bounded,mem_filter,mem_product,mem_range,order4]
  omega

theorem bound_sum (n : ℕ) (F : Q4 → ℝ) :
    (∑ t ∈ bounded n, F t) = ∑ m ∈ range (n+1), ∑ t ∈ sphere m, F t := by
  have eq (m : ℕ) (h : m ∈ range (n+1)) :
      sphere m = (bounded n).filter (fun q => order4 q = m) := by
    ext t
    rw [in_sphere,mem_filter,in_bounded]
    rw [mem_range] at h;omega
  symm
  calc _ = ∑ m ∈ range (n+1), ∑ t ∈ bounded n, if order4 t=m then F t else 0 := by
             exact sum_congr rfl fun m hm => by rw [eq m hm,sum_filter]
       _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun t ht => ?_
          rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.lt_succ_of_le ((in_bounded t _).mp ht)))]

theorem shift_sum (e : Q4) (he : order4 e ≤ 3) (F : Q4 → ℝ) :
    (∑ t ∈ bounded 19, if below e t then
        (if order4 (diff4 t e) ≤ 16 then F (diff4 t e) else 0) else 0) =
      ∑ t ∈ bounded 16, F t := by
  rw [← sum_filter,← sum_filter]
  symm
  refine sum_nbij' (sum4 e) (fun t => diff4 t e) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [in_bounded,order4] at ht he
    simp only [mem_filter,in_bounded,below,diff4,order4,sum4];omega
  · intro t ht
    simp only [mem_filter,in_bounded] at ht
    rw [in_bounded];exact ht.2
  · intro t _
    simp [diff4,sum4]
  · intro t ht
    simp only [mem_filter,below] at ht
    simp only [sum4,diff4,Prod.ext_iff];omega
  · intro t _
    simp [diff4,sum4]

theorem factor4_eval (m a b c : ℕ) (ha : a ≤ m) (hb : b ≤ a) (hc : c ≤ m-a) :
    factor4 (b,a-b,c,m-a-c) = cn m a b c := by
  simp only [factor4,order4,colA,cn,
    show b+(a-b)=a by omega,show a+c+(m-a-c)=m by omega,
    show c+(m-a-c)=m-a by omega,bin_eq ha,bin_eq hb,bin_eq hc]
end
end Thomson.Radix.Fan
#print axioms Thomson.Radix.Fan.shift_sum
