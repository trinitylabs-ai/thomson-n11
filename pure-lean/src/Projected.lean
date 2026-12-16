import GraphSeven
namespace Thomson.Graph18.Normal
open Real
set_option maxHeartbeats 1800000
noncomputable section

def foot (y : ℝ) := √h18 * (1-y) / (√(1-h18)*√(1-y^2))
def Φ (y : ℝ) := arccos (foot y)

theorem foot_sq {y : ℝ} (hl : -1 < y) (hu : y < 1) :
    foot y ^ 2 = h18 * (1-y) / ((1-h18)*(1+y)) := by
  have hy : 0 < 1-y^2 := by nlinarith [mul_pos (by linarith : 0 < y+1) (by linarith : 0 < 1-y)]
  have hh : 0 < 1-h18 := by norm_num [h18]
  have hb : 0 < 1+y := by linarith
  rw [foot, div_pow, mul_pow, mul_pow, sq_sqrt (by norm_num [h18] : 0 ≤ h18),
    sq_sqrt hh.le, sq_sqrt hy.le]
  field_simp
  ring

theorem foot_range {y : ℝ} (hl : 2*h18-1 ≤ y) (hu : y < 1) :
    0 ≤ foot y ∧ foot y ≤ 1 := by
  have h1 : -1 < y := by unfold h18 at hl; linarith
  have h2 : 0 < 1-y := by linarith
  constructor
  · unfold foot; positivity
  · have sq : foot y ^ 2 ≤ 1 := by
      rw [foot_sq h1 hu]
      apply (div_le_iff₀ (mul_pos (by norm_num [h18] : 0 < 1-h18) (by linarith : 0 < 1+y))).mpr
      linarith
    nlinarith

theorem arc_triangle {r u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hg : (r-u*v)^2 ≤ (1-u^2)*(1-v^2)) : arccos r ≤ arccos u + arccos v := by
  have ap : 0 ≤ arccos u + arccos v := add_nonneg (arccos_nonneg _) (arccos_nonneg _)
  have bp : arccos u + arccos v ≤ π := by
    linarith [arccos_le_pi_div_two.mpr hu.1,arccos_le_pi_div_two.mpr hv.1]
  have h : cos (arccos u + arccos v) ≤ r := by
    rw [cos_add,cos_arccos (by linarith [hu.1]) hu.2,cos_arccos (by linarith [hv.1]) hv.2,
        sin_arccos,sin_arccos]
    have hr : (u*v-r)^2 ≤ (√(1-u^2)*√(1-v^2))^2 := by
      rw [mul_pow,sq_sqrt (by nlinarith [hu.1,hu.2] : 0 ≤ 1-u^2),
        sq_sqrt (by nlinarith [hv.1,hv.2] : 0 ≤ 1-v^2), sub_sq_comm]
      exact hg
    linarith only [le_of_sq_le_sq hr (by positivity)]
  simpa only [arccos_cos ap bp] using arccos_le_arccos h

theorem det_normal {x y z h : ℝ} (hy : 0 < 1-y^2) (hz : 0 < 1-z^2)
    (hh : 0 ≤ h) (hh' : 0 < 1-h) (hs : 0 ≤ shifted h x y z) :
    let u := √h*(1-y)/(√(1-h)*√(1-y^2))
    let v := √h*(1-z)/(√(1-h)*√(1-z^2))
    let r := (x-y*z)/(√(1-y^2)*√(1-z^2))
    (r-u*v)^2 ≤ (1-u^2)*(1-v^2) := by
  dsimp only
  have A := Real.sqrt_pos.mpr hy
  have B := Real.sqrt_pos.mpr hz
  have C := Real.sqrt_pos.mpr hh'
  have eq : (√(1-h)*√(1-y^2) * (√(1-h)*√(1-z^2)))^2 *
      ((1-(√h*(1-y)/(√(1-h)*√(1-y^2)))^2)*(1-(√h*(1-z)/(√(1-h)*√(1-z^2)))^2) -
       ((x-y*z)/(√(1-y^2)*√(1-z^2)) -
          √h*(1-y)/(√(1-h)*√(1-y^2))*(√h*(1-z)/(√(1-h)*√(1-z^2))))^2) =
        (1-h) * shifted h x y z := by
    calc
      _ = ((√(1-h))^2*(√(1-y^2))^2-(√h)^2*(1-y)^2) *
            ((√(1-h))^2*(√(1-z^2))^2-(√h)^2*(1-z)^2) -
            ((√(1-h))^2*(x-y*z)-(√h)^2*(1-y)*(1-z))^2 := by
        field_simp
      _ = _ := by
        rw [sq_sqrt hh'.le,sq_sqrt hy.le,sq_sqrt hz.le,sq_sqrt hh]
        unfold shifted
        ring
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_right (eq.symm ▸ mul_nonneg hh'.le hs) (by positivity)

theorem estimate {x y z : ℝ} (hy : 2*h18-1 ≤ y) (hy' : y < 1)
    (hz : 2*h18-1 ≤ z) (hz' : z < 1) (h : 0 ≤ shifted h18 x y z) :
    θ x y z ≤ Φ y + Φ z := by
  apply arc_triangle (foot_range hy hy') (foot_range hz hz')
  have aux {t : ℝ} (ht : 2*h18-1 ≤ t) (ht' : t < 1) : 0 < 1-t^2 := by
    unfold h18 at ht
    nlinarith [mul_pos (by linarith : 0 < t+1) (by linarith : 0 < 1-t)]
  exact det_normal (aux hy hy') (aux hz hz') (by norm_num [h18]) (by norm_num [h18]) h

end
end Thomson.Graph18.Normal
#print axioms Thomson.Graph18.Normal.estimate
namespace Thomson.Graph18.Normal
open Real

set_option maxHeartbeats 2200000
inductive UTree where
  | leaf (k : ℕ)
  | node (s t : UTree)

def lineTest (m t b a u : ℤ) (k : ℕ) : Bool :=
  decide (k ≤ 3216 ∧ (cosHi k)^2 * (100000000 - 6222^2) * (2^72 + u) ≤
    (2^72)^2 * 6222^2 * (2^72-u) ∧
    2*t*(k:ℤ)*2^72 ≤ 1024*(b*2^72+2*m*a))

def run (w : UTree) (m t b a u : ℤ) : Bool :=
  match w with
  | .leaf k => lineTest m t b a u k
  | .node s r => run s m t b a ((a+u)/2) && run r m t b ((a+u)/2) u

private theorem cost {y : ℝ} (hy : 2*h18-1 ≤ y) (hu : y < 1)
    {k : ℕ} {u : ℤ} (bound : y * 2^72 ≤ u)
    (hk : k ≤ 3216) (h : (cosHi k)^2 * (100000000 - 6222^2) * (2^72 + u) ≤
    (2^72)^2 * 6222^2 * (2^72-u)) : Φ y ≤ (k:ℝ)/1024 := by
  have hl : -1 < y := by unfold h18 at hy; linarith
  apply angle_upper hk
  apply le_of_sq_le_sq _ (foot_range hy hu).1
  rw [foot_sq hl hu]
  apply (le_div_iff₀ (mul_pos (by norm_num [h18] : 0 < 1-h18) (by linarith : 0 < 1+y))).mpr
  have R := (Int.cast_le (R:=ℝ)).mpr h
  push_cast at R
  have hprod := mul_le_mul_of_nonneg_left bound (sq_nonneg (cosHi k:ℝ))
  unfold h18
  linarith only [hprod,bound,R]

theorem line {y : ℝ} (hy : 2*h18-1 ≤ y) (hu : y < 1) (w : UTree)
    {m t b : ℤ} (hm : 0 ≤ m) (ht : 0 ≤ t) {a u : ℤ} (hi : Inside a u y)
    (h : run w m t b a u = true) :
    2*(t:ℝ)*Φ y ≤ (b:ℝ)+2*(m:ℝ)*y := by
  induction w generalizing a u with
  | leaf k =>
    simp only [run,lineTest,decide_eq_true_eq] at h
    have R := (Int.cast_le (R:=ℝ)).mpr h.2.2
    push_cast at R
    have ht' : (0:ℝ) ≤ t := by exact_mod_cast ht
    have hm' : (0:ℝ) ≤ m := by exact_mod_cast hm
    have h1 := mul_le_mul_of_nonneg_left (cost hy hu hi.2 h.1 h.2.1) ht'
    have h2 := mul_le_mul_of_nonneg_left hi.1 hm'
    linarith only [R,h1,h2]
  | node s t ih jh =>
    simp only [run,Bool.and_eq_true] at h
    rcases le_total (y*2^72) (((a+u)/2:ℤ):ℝ) with hL|hR
    · exact ih ⟨hi.1,hL⟩ h.1
    · exact jh ⟨hR,hi.2⟩ h.2

set_option maxRecDepth 10000
set_option maxHeartbeats 0

def u0 : UTree := (.node (.node (.node (.node (.leaf 327) (.leaf 456)) (.node (.node (.leaf 507) (.leaf 552)) (.node (.node (.leaf 572) (.leaf 592)) (.node (.leaf 611) (.leaf 630))))) (.node (.node (.node (.node (.node (.leaf 639) (.leaf 647)) (.node (.leaf 656) (.leaf 664))) (.node (.node (.leaf 673) (.node (.leaf 677) (.leaf 681))) (.node (.node (.leaf 685) (.leaf 689)) (.node (.leaf 693) (.leaf 697))))) (.node (.node (.node (.node (.leaf 701) (.node (.leaf 703) (.leaf 705))) (.node (.leaf 708) (.node (.leaf 710) (.leaf 712)))) (.node (.node (.node (.leaf 714) (.leaf 716)) (.node (.leaf 718) (.leaf 720))) (.node (.node (.node (.leaf 721) (.leaf 722)) (.node (.leaf 723) (.leaf 724))) (.node (.leaf 725) (.leaf 727))))) (.node (.node (.node (.node (.node (.leaf 728) (.leaf 729)) (.node (.leaf 730) (.leaf 731))) (.node (.node (.leaf 732) (.leaf 733)) (.node (.leaf 734) (.leaf 735)))) (.node (.node (.node (.node (.leaf 735) (.leaf 736)) (.leaf 736)) (.node (.leaf 737) (.leaf 738))) (.node (.node (.leaf 739) (.leaf 740)) (.node (.leaf 741) (.leaf 742))))) (.node (.node (.node (.node (.node (.leaf 742) (.leaf 743)) (.node (.leaf 743) (.leaf 744))) (.node (.node (.leaf 744) (.leaf 745)) (.leaf 745))) (.node (.node (.leaf 746) (.leaf 747)) (.node (.leaf 748) (.node (.node (.leaf 748) (.leaf 749)) (.leaf 749))))) (.node (.node (.node (.node (.leaf 749) (.leaf 750)) (.node (.leaf 750) (.leaf 751))) (.node (.node (.leaf 751) (.leaf 752)) (.node (.leaf 752) (.node (.leaf 752) (.leaf 753))))) (.node (.node (.leaf 753) (.leaf 754)) (.node (.leaf 755) (.node (.node (.leaf 755) (.leaf 756)) (.leaf 756))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 756) (.leaf 757)) (.leaf 757)) (.node (.leaf 757) (.leaf 758))) (.node (.node (.leaf 758) (.node (.leaf 758) (.leaf 759))) (.node (.leaf 759) (.node (.leaf 759) (.leaf 760))))) (.node (.node (.leaf 760) (.leaf 761)) (.node (.leaf 762) (.node (.node (.leaf 762) (.leaf 763)) (.leaf 763))))) (.node (.node (.node (.node (.leaf 763) (.leaf 764)) (.node (.leaf 764) (.leaf 765))) (.node (.node (.leaf 765) (.node (.leaf 765) (.leaf 766))) (.node (.leaf 766) (.node (.leaf 766) (.leaf 767))))) (.node (.node (.leaf 767) (.leaf 768)) (.node (.leaf 769) (.node (.node (.leaf 769) (.leaf 770)) (.leaf 770)))))) (.node (.node (.node (.node (.node (.leaf 770) (.leaf 771)) (.node (.leaf 771) (.leaf 772))) (.node (.leaf 772) (.leaf 773))) (.node (.node (.leaf 774) (.leaf 775)) (.node (.node (.leaf 775) (.leaf 776)) (.node (.leaf 776) (.leaf 777))))) (.node (.node (.node (.node (.leaf 777) (.leaf 778)) (.leaf 778)) (.node (.leaf 779) (.leaf 780))) (.node (.node (.leaf 781) (.leaf 782)) (.node (.node (.leaf 782) (.leaf 783)) (.leaf 783)))))) (.node (.node (.node (.node (.node (.leaf 784) (.leaf 785)) (.node (.leaf 786) (.leaf 787))) (.node (.leaf 788) (.node (.leaf 789) (.leaf 790)))) (.node (.node (.node (.leaf 791) (.leaf 792)) (.leaf 793)) (.node (.leaf 795) (.node (.leaf 796) (.leaf 797))))) (.node (.node (.node (.leaf 798) (.leaf 800)) (.node (.leaf 801) (.leaf 803))) (.node (.node (.leaf 805) (.leaf 806)) (.node (.leaf 808) (.leaf 810)))))) (.node (.node (.node (.node (.node (.leaf 811) (.leaf 813)) (.leaf 816)) (.node (.leaf 819) (.leaf 822))) (.node (.node (.leaf 825) (.leaf 828)) (.node (.leaf 831) (.leaf 834)))) (.node (.node (.node (.leaf 838) (.leaf 841)) (.leaf 847)) (.node (.leaf 853) (.leaf 858))))))) (.node (.node (.node (.node (.node (.node (.leaf 864) (.leaf 870)) (.leaf 882)) (.node (.leaf 893) (.leaf 904))) (.node (.node (.leaf 915) (.leaf 925)) (.leaf 946))) (.node (.node (.leaf 967) (.leaf 987)) (.leaf 1025))) (.node (.node (.leaf 1062) (.leaf 1098)) (.leaf 1167))))
theorem uok0 : run u0 1100 1000 1321 left18 right18 = true := by decide +kernel
def u1 : UTree := (.node (.node (.leaf 630) (.node (.leaf 756) (.node (.leaf 810) (.leaf 858)))) (.node (.node (.node (.leaf 904) (.node (.leaf 925) (.leaf 946))) (.node (.node (.leaf 967) (.node (.leaf 977) (.leaf 987))) (.node (.node (.leaf 996) (.leaf 1006)) (.node (.leaf 1016) (.leaf 1025))))) (.node (.node (.node (.node (.leaf 1034) (.leaf 1044)) (.node (.node (.leaf 1048) (.leaf 1053)) (.node (.leaf 1057) (.leaf 1062)))) (.node (.node (.node (.leaf 1067) (.leaf 1071)) (.node (.leaf 1076) (.leaf 1080))) (.node (.node (.leaf 1085) (.leaf 1089)) (.node (.leaf 1093) (.leaf 1098))))) (.node (.node (.node (.node (.leaf 1102) (.node (.leaf 1105) (.leaf 1107))) (.node (.node (.leaf 1109) (.leaf 1111)) (.node (.leaf 1113) (.leaf 1115)))) (.node (.node (.node (.leaf 1118) (.leaf 1120)) (.node (.leaf 1122) (.leaf 1124))) (.node (.node (.leaf 1126) (.leaf 1129)) (.node (.leaf 1131) (.leaf 1133))))) (.node (.node (.node (.node (.leaf 1135) (.leaf 1137)) (.node (.leaf 1139) (.node (.leaf 1141) (.leaf 1142)))) (.node (.node (.node (.leaf 1143) (.leaf 1144)) (.node (.leaf 1145) (.leaf 1146))) (.node (.node (.leaf 1147) (.leaf 1148)) (.node (.leaf 1149) (.leaf 1150))))) (.node (.node (.node (.node (.leaf 1151) (.leaf 1152)) (.node (.leaf 1153) (.node (.leaf 1154) (.leaf 1155)))) (.node (.node (.node (.leaf 1155) (.leaf 1156)) (.node (.leaf 1156) (.leaf 1157))) (.node (.node (.leaf 1157) (.leaf 1158)) (.node (.leaf 1158) (.leaf 1159))))) (.node (.node (.node (.leaf 1160) (.leaf 1161)) (.node (.leaf 1162) (.leaf 1163))) (.node (.node (.leaf 1164) (.leaf 1165)) (.node (.leaf 1166) (.leaf 1167))))))))))
theorem uok1 : run u1 780 1200 1854 left18 right18 = true := by decide +kernel
end Thomson.Graph18.Normal

namespace Thomson.Graph18.Normal
open Real

theorem upper {y : ℝ} (hy : 2*h18-1 ≤ y) (hy' : y ≤ 5667263/10000000) :
    Φ y ≤ (1168:ℝ)/1024 := by
  have bound : y*2^72 ≤ (right18:ℝ) := by norm_num [right18]; linarith
  exact cost hy (by linarith) bound (k:=1168) (by decide) (by decide +kernel)

theorem both {x y z : ℝ} (hy : 2*h18-1 ≤ y) (hyi : Inside left18 right18 y)
    (hz : 2*h18-1 ≤ z) (hzi : Inside left18 right18 z)
    (hg : 0 ≤ shifted h18 x y z) :
    1000*θ x y z - 1100*y - 1100*z ≤ 1321 ∧
    1200*θ x y z - 780*y - 780*z ≤ 1854 := by
  have lt1 {t : ℝ} (ht : Inside left18 right18 t) : t < 1 := by
    have h := ht.2
    norm_num [right18] at h
    linarith
  have h := estimate hy (lt1 hyi) hz (lt1 hzi) hg
  have y1 := line hy (lt1 hyi) u0 (by decide) (by decide) hyi uok0
  have y2 := line hy (lt1 hyi) u1 (by decide) (by decide) hyi uok1
  have z1 := line hz (lt1 hzi) u0 (by decide) (by decide) hzi uok0
  have z2 := line hz (lt1 hzi) u1 (by decide) (by decide) hzi uok1
  norm_num at y1 y2 z1 z2
  exact ⟨by linarith only [h,y1,z1], by linarith only [h,y2,z2]⟩
end Thomson.Graph18.Normal
#print axioms Thomson.Graph18.Normal.both
