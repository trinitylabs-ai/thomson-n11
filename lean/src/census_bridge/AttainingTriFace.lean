import familyA.PhysicalThree
import census_bridge.ActivePole
import Mathlib.Tactic
namespace Thomson.DelaunayHandoff.ActualSites
open ThreePhysicalGraphs

/-- Physical full-face coverage supplies an attaining *labeled triangle* at the
maximal empty cap. Its cone contains the pole even on a shared diagonal. No
independent enumeration, additional hull halfspace axiom or acute-face hypothesis. -/
theorem attaining_tri_face (fs : List Face) (p : Configuration 11) (physical_data : physical p fs)
    {r : ℝ} (rad : CoveringRadius.HasRadius p r) :
    ∃ (y : Dir) (f : Face), f ∈ fs ∧ dot y y = 1 ∧ cone p f y false ∧
      (∀ i, dot y (p i) ≤ Real.cos (r*Real.pi/180)) ∧
      dot y (p f.1) = Real.cos (r*Real.pi/180) ∧
      dot y (p f.2.1) = Real.cos (r*Real.pi/180) ∧
      dot y (p f.2.2) = Real.cos (r*Real.pi/180) := by
  obtain ⟨hs,_,support_all,fan,_,_,_⟩ := physical_data
  obtain ⟨y,hy,all⟩ := rad.2.2.2
  obtain ⟨f,hf,cy⟩ := fan y hy
  obtain ⟨n,hn,_,h2,h3,bound⟩ := support_all f hf
  obtain ⟨a,b,c,hpos,eq⟩ := cy
  obtain ⟨ha,hb,hc⟩ : 0≤a ∧ 0≤b ∧ 0≤c := hpos
  have mix (z : Dir) :
      dot z y = a*dot z (p f.1)+b*dot z (p f.2.1)+c*dot z (p f.2.2) := by
    simp only [dot,Fin.sum_univ_three,eq]
    ring
  let s := Real.cos (r*Real.pi/180)
  let h := dot n (p f.1)
  obtain ⟨i,si⟩ := rad.2.2.1 n hn
  have sh : s ≤ h := si.trans (bound i)
  have upper : dot n y ≤ 1 := (abs_le.mp (PairDot.abs_dot_le_one
    (by simpa [dot,pow_two] using hn) (by simpa [dot,pow_two] using hy))).2
  have plane : dot n y = h*(a+b+c) := by rw [mix n,h2,h3]; dsimp [h]; ring
  have le_one : 1 ≤ s*(a+b+c) := by
    have aa := mul_le_mul_of_nonneg_left (all f.1) ha
    have bb := mul_le_mul_of_nonneg_left (all f.2.1) hb
    have cc := mul_le_mul_of_nonneg_left (all f.2.2) hc
    change 1 ≤ Real.cos (r * Real.pi / 180)*(a+b+c)
    nlinarith only [aa,bb,cc,mix y,hy]
  have he : dot n y=1 := le_antisymm upper (le_one.trans ((mul_le_mul_of_nonneg_right sh (by positivity)).trans_eq plane.symm))
  have zero : ∑ k : Fin 3, (n k-y k)^2=0 := by
    simp only [dot,Fin.sum_univ_three] at hn hy he ⊢
    linear_combination hn+hy-2*he
  have same : n=y := by
    funext k
    have ee : (n k-y k)^2 ≤ ∑ l : Fin 3, (n l-y l)^2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg (n l-y l)) (Finset.mem_univ k)
    rw [zero] at ee
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ee (sq_nonneg _)))
  have z0 : dot y (p f.1)=s := le_antisymm (all f.1) (by simpa only [h,same] using sh)
  rw [same] at h2 h3
  exact ⟨y,f,hf,hy,⟨a,b,c,⟨ha,hb,hc⟩,eq⟩,all,z0,h2.trans z0,h3.trans z0⟩

end Thomson.DelaunayHandoff.ActualSites
#print axioms Thomson.DelaunayHandoff.ActualSites.attaining_tri_face
