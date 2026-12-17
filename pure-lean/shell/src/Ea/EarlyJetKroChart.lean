import EarlyJetKro
import EarlyJetFinal
import EarlyJetKroSource
import EarlyJetKroJet
namespace Thomson.EarlyJet.Kro
open Finset Packet Packed Four
noncomputable section
set_option maxHeartbeats 1800000

abbrev Vec3 := Fin 3 → ℝ

def box (p q t : Vec3) :=
    t 0*(p 1*q 2-p 2*q 1) + t 1*(p 2*q 0-p 0*q 2) + t 2*(p 0*q 1-p 1*q 0)

theorem exterior (p q v t : Vec3) :
    box p q v * box p q t =
      (Thomson.dot p p * Thomson.dot q q - (Thomson.dot p q)^2)*Thomson.dot v t +
      Thomson.dot p q * (Thomson.dot p v * Thomson.dot q t + Thomson.dot q v * Thomson.dot p t) -
      Thomson.dot q q * Thomson.dot p v * Thomson.dot p t -
      Thomson.dot p p * Thomson.dot q v * Thomson.dot q t := by
  simp only [box,Thomson.dot,Fin.sum_univ_three]
  ring

def channels4 (u : Direction) (i j : S) : Point :=
  ⟨(actual u i j).l, box (N11Shell.P i) (N11Shell.P j) (N11Shell.tang u i),
   (actual u i j).w, box (N11Shell.P i) (N11Shell.P j) (N11Shell.tang u j)⟩

theorem geometry (u : Direction) (i j : S) :
    let b := actual u i j
    let y := channels4 u i j
    (1-b.c^2)*b.x = y.a^2 + y.b^2 ∧ (1-b.c^2)*b.y = y.c^2 + y.d^2 ∧
    (1-b.c^2)*b.d = y.b*y.d - b.c*y.a*y.c := by
  have uu (k : S) : Thomson.dot (N11Shell.P k) (N11Shell.P k) = 1 := by
    simpa only [Thomson.dot,pow_two] using N11Shell.P_unit k
  have vv (k : S) : Thomson.dot (N11Shell.P k) (N11Shell.tang u k) = 0 := by
    simpa only [Thomson.dot,Fin.sum_univ_three,add_assoc] using N11Shell.tang_perp u k
  have tt (k : S) : Thomson.dot (N11Shell.tang u k) (N11Shell.tang u k) = hess u k := by
    simp only [Thomson.dot,hess,pow_two]
  have ht (k l : S) : Thomson.dot (N11Shell.P k) (N11Shell.tang u l) =
      Thomson.dot (N11Shell.tang u l) (N11Shell.P k) := by
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have a := exterior (N11Shell.P i) (N11Shell.P j)
    (N11Shell.tang u i) (N11Shell.tang u i)
  have b := exterior (N11Shell.P i) (N11Shell.P j)
    (N11Shell.tang u j) (N11Shell.tang u j)
  have c := exterior (N11Shell.P i) (N11Shell.P j)
    (N11Shell.tang u i) (N11Shell.tang u j)
  simp only [uu,vv,tt,one_mul,zero_mul,mul_zero,add_zero,zero_add,sub_zero,ht j i] at a b c
  unfold hess at a b
  dsimp only [actual,channels4]
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c]⟩

theorem literal (u : Direction) {i j : S} (h : i < j) :
    ChannelsAt (source i j) (channels4 u i j) (actual u i j) ∧
    PricesAt (source i j) (Packet.deriv u i j) := by
  have h₀ : (dd i j:ℝ)*(actual u i j).c = cc i j := by
    rw [dot0,mul_div_cancel₀ _ (dd_pos _ _).ne']
  obtain ⟨h₁,h₂,h₃⟩ := geometry u i j
  obtain ⟨_,hp,hq,hr⟩ := physical u h
  refine ⟨⟨h₀,rfl,rfl,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · simp only [Atom.e,source,Int.cast_sub,Int.cast_pow,←h₀]
    linear_combination (dd i j:ℝ)^2 * h₁
  · simp only [Atom.e,source,Int.cast_sub,Int.cast_pow,←h₀]
    linear_combination (dd i j:ℝ)^2 * h₂
  · simp only [Atom.e,source,Int.cast_sub,Int.cast_pow,←h₀]
    linear_combination (dd i j:ℝ)^2 * h₃
  · simp only [source,hp,mul_div_cancel₀ _ (zz_pos h).ne']
  · simp only [source,hq,mul_div_cancel₀ _ (zz_pos h).ne']
  · simp only [source,hr,mul_div_cancel₀ _ (zz_pos h).ne']

end
end Thomson.EarlyJet.Kro
