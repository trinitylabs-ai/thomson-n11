import NormalizedSphereChart
import FormalSpec

/-! Untrusted literal export from root327. Independent binding review and
byte-identical regeneration are required in addition to Lean compilation.
No collision, energy, derivative-assembly, gauge or root theorem is asserted. -/

namespace ThomsonN11ChartData
open ThomsonNormalizedSphereChart
open scoped Matrix
noncomputable section

abbrev Parameters := Fin 19 → ℝ
def rootArtifactSHA : String := "7ec1bff58f58af4c8af82f2ac917795db0d38627712216194ecb5d8d93d493cf"
def sourceCandidateSHA : String := "508c553545d1379d1cd9e17d58ff96a73ea77906f8205c20ae05b4f7206c7eb5"
def radius : ℝ := 3/2000

def hint (i : Fin 11) : Point := match i.val with
  | 0 => ![(0/1 : ℝ), (0/1 : ℝ), (1/1 : ℝ)]
  | 1 => ![(71029018171084199/72057594037927936 : ℝ), (0/1 : ℝ), (6065794181033067/36028797018963968 : ℝ)]
  | 2 => ![(-31741069502486465/36028797018963968 : ℝ), (5289424704009777/18014398509481984 : ℝ), (1670828138016795/4503599627370496 : ℝ)]
  | 3 => ![(11958422747193949/36028797018963968 : ℝ), (-2421911397/72057594037927936 : ℝ), (-67972651560259147/72057594037927936 : ℝ)]
  | 4 => ![(41758617644222697/72057594037927936 : ℝ), (53622091813950411/72057594037927936 : ℝ), (-5985325703724873/18014398509481984 : ℝ)]
  | 5 => ![(-22135598021774063/36028797018963968 : ℝ), (-52144647346499577/72057594037927936 : ℝ), (5663997111789469/18014398509481984 : ℝ)]
  | 6 => ![(1965306239819751/4503599627370496 : ℝ), (-53622087889503363/72057594037927936 : ℝ), (569442149052831/1125899906842624 : ℝ)]
  | 7 => ![(2941996435877985/36028797018963968 : ℝ), (30591447946863855/36028797018963968 : ℝ), (37607562224600915/72057594037927936 : ℝ)]
  | 8 => ![(4508215164045489/18014398509481984 : ℝ), (-61182898328445755/72057594037927936 : ℝ), (-4190326932391105/9007199254740992 : ℝ)]
  | 9 => ![(-8560412280978313/18014398509481984 : ℝ), (52144647627317519/72057594037927936 : ℝ), (-9016450408948807/18014398509481984 : ℝ)]
  | _ => ![(-51010227818926723/72057594037927936 : ℝ), (-10578849129834983/36028797018963968 : ℝ), (-46288284919067605/72057594037927936 : ℝ)]
def axis (i : Fin 9) : Point := match i.val with
  | 0 => ![(0/1 : ℝ), (1/1 : ℝ), (0/1 : ℝ)]
  | 1 => ![(0/1 : ℝ), (1/1 : ℝ), (0/1 : ℝ)]
  | 2 => ![(0/1 : ℝ), (0/1 : ℝ), (1/1 : ℝ)]
  | 3 => ![(0/1 : ℝ), (0/1 : ℝ), (1/1 : ℝ)]
  | 4 => ![(1/1 : ℝ), (0/1 : ℝ), (0/1 : ℝ)]
  | 5 => ![(1/1 : ℝ), (0/1 : ℝ), (0/1 : ℝ)]
  | 6 => ![(1/1 : ℝ), (0/1 : ℝ), (0/1 : ℝ)]
  | 7 => ![(1/1 : ℝ), (0/1 : ℝ), (0/1 : ℝ)]
  | _ => ![(0/1 : ℝ), (1/1 : ℝ), (0/1 : ℝ)]
def sourceOrder (i : Fin 11) : ℕ := match i.val with
  | 0 => 0
  | 1 => 6
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 7
  | 8 => 8
  | 9 => 9
  | _ => 10
def center (i : Fin 19) : ℝ := match i.val with
  | 0 => (112058761206652505/1208925819614629174706176 : ℝ)
  | 1 => (-50809580767272491/1208925819614629174706176 : ℝ)
  | 2 => (9638770727256969/1208925819614629174706176 : ℝ)
  | 3 => (-22847560981711949/604462909807314587353088 : ℝ)
  | 4 => (20316465320165359/604462909807314587353088 : ℝ)
  | 5 => (-51174721035091443/1208925819614629174706176 : ℝ)
  | 6 => (66774983214906183/1208925819614629174706176 : ℝ)
  | 7 => (84443745426117/1208925819614629174706176 : ℝ)
  | 8 => (12727665018156021/604462909807314587353088 : ℝ)
  | 9 => (77168575108817147/1208925819614629174706176 : ℝ)
  | 10 => (-11810665861132079/604462909807314587353088 : ℝ)
  | 11 => (-3835554595325231/604462909807314587353088 : ℝ)
  | 12 => (-23482181301593835/302231454903657293676544 : ℝ)
  | 13 => (31068008090074581/604462909807314587353088 : ℝ)
  | 14 => (2002845835173059/1208925819614629174706176 : ℝ)
  | 15 => (-54922867525555469/1208925819614629174706176 : ℝ)
  | 16 => (52413888862486095/1208925819614629174706176 : ℝ)
  | 17 => (7245934105628117/604462909807314587353088 : ℝ)
  | _ => (-303179842129023/18889465931478580854784 : ℝ)

def InCube (z : Parameters) : Prop := ∀ j, |z j-center j| ≤ radius
def siteIndex (i : Fin 9) : Fin 11 := ⟨i.val+2, by omega⟩
def siteParams (z : Parameters) (i : Fin 9) : Params :=
  ![z ⟨2*i.val+1, by omega⟩, z ⟨2*i.val+2, by omega⟩]
def base (i : Fin 9) : Point := ThomsonNormalizedSphereChart.normalize (hint (siteIndex i))
def tangent (i : Fin 9) : Point := ThomsonNormalizedSphereChart.normalize (axis i ⨯₃ hint (siteIndex i))
def second (i : Fin 9) : Point := base i ⨯₃ tangent i
def meridianBase : Point := ThomsonNormalizedSphereChart.normalize (hint 1)
def north : Point := ![0, 0, 1]

theorem hint_norm_positive (i : Fin 11) : 0 < dot (hint i) (hint i) := by
  fin_cases i <;> norm_num [hint, dot, Fin.sum_univ_succ, Matrix.cons_val_two]

theorem cross_norm_positive (i : Fin 9) :
    0 < dot (axis i ⨯₃ hint (siteIndex i)) (axis i ⨯₃ hint (siteIndex i)) := by
  fin_cases i <;> norm_num [axis, hint, siteIndex, dot, cross_apply,
    Fin.sum_univ_succ, Matrix.cons_val_two]

theorem actual_frames (i : Fin 9) : OrthonormalFrame (base i) (tangent i) (second i) :=
  normalized_cross_frame (axis i) (hint (siteIndex i))
    (hint_norm_positive (siteIndex i)) (cross_norm_positive i)

theorem meridian_base_unit : dot meridianBase meridianBase=1 :=
  normalize_unit (hint 1) (hint_norm_positive 1)

theorem meridian_base_y : meridianBase 1=0 := by
  norm_num [meridianBase, ThomsonNormalizedSphereChart.normalize, hint]

theorem center_coordinate_budget (j : Fin 19) : |center j|+radius < (1/2 : ℝ) := by
  fin_cases j <;> norm_num [center, radius]

theorem center_mem_cube : InCube center := by
  intro j
  norm_num [radius]

theorem cube_coordinate_bound (z : Parameters) (hz : InCube z) (j : Fin 19) :
    |z j| < (1/2 : ℝ) := by
  have ht : |z j| ≤ |z j-center j|+|center j| := by
    calc
      |z j|=|(z j-center j)+center j| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have hb := center_coordinate_budget j
  have hd := hz j
  linarith

theorem cube_coordinate_square (z : Parameters) (hz : InCube z) (j : Fin 19) :
    (z j)^2 < (1/4 : ℝ) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (cube_coordinate_bound z hz j)
  have hp := mul_pos (sub_pos.mpr hu) (show 0 < z j+1/2 by linarith)
  nlinarith

theorem pair_radicand_lower (z : Parameters) (hz : InCube z) (i : Fin 9) :
    (1/2 : ℝ) < radicand (siteParams z i) := by
  have ha := cube_coordinate_square z hz ⟨2*i.val+1, by omega⟩
  have hb := cube_coordinate_square z hz ⟨2*i.val+2, by omega⟩
  simp only [radicand, siteParams, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

theorem meridian_radicand_lower (z : Parameters) (hz : InCube z) :
    (1/2 : ℝ) < 1-(z 0)^2 := by
  have h := cube_coordinate_square z hz 0
  linarith

theorem siteParams_cursor (z : Parameters) (i : Fin 9) :
    siteParams z i 0=z ⟨2*i.val+1, by omega⟩ ∧
    siteParams z i 1=z ⟨2*i.val+2, by omega⟩ := by
  constructor <;> rfl

def configuration (z : Parameters) (i : Fin 11) : Point := match i.val with
  | 0 => north
  | 1 => meridianChart meridianBase (z 0)
  | 2 => chart (base 0) (tangent 0) (second 0) (siteParams z 0)
  | 3 => chart (base 1) (tangent 1) (second 1) (siteParams z 1)
  | 4 => chart (base 2) (tangent 2) (second 2) (siteParams z 2)
  | 5 => chart (base 3) (tangent 3) (second 3) (siteParams z 3)
  | 6 => chart (base 4) (tangent 4) (second 4) (siteParams z 4)
  | 7 => chart (base 5) (tangent 5) (second 5) (siteParams z 5)
  | 8 => chart (base 6) (tangent 6) (second 6) (siteParams z 6)
  | 9 => chart (base 7) (tangent 7) (second 7) (siteParams z 7)
  | _ => chart (base 8) (tangent 8) (second 8) (siteParams z 8)

theorem configuration_onUnitSphere (z : Parameters) (hz : InCube z) :
    Thomson.OnUnitSphere (configuration z) := by
  intro i
  fin_cases i
  · change sqNorm north=1
    norm_num [sqNorm, north, Fin.sum_univ_succ, Matrix.cons_val_two]
  · change sqNorm (meridianChart meridianBase (z 0))=1
    exact meridianChart_unit meridianBase meridian_base_unit meridian_base_y
      (z 0) (le_of_lt (lt_trans (by norm_num) (meridian_radicand_lower z hz)))
  · change sqNorm (chart (base 0) (tangent 0) (second 0) (siteParams z 0))=1
    exact chart_unit (base 0) (tangent 0) (second 0) (actual_frames 0)
      (siteParams z 0) (le_of_lt (lt_trans (by norm_num) (pair_radicand_lower z hz 0)))
  · change sqNorm (chart (base 1) (tangent 1) (second 1) (siteParams z 1))=1
    exact chart_unit (base 1) (tangent 1) (second 1) (actual_frames 1)
      (siteParams z 1) (le_of_lt (lt_trans (by norm_num) (pair_radicand_lower z hz 1)))
  · change sqNorm (chart (base 2) (tangent 2) (second 2) (siteParams z 2))=1
    exact chart_unit (base 2) (tangent 2) (second 2) (actual_frames 2)
      (siteParams z 2) (le_of_lt (lt_trans (by norm_num) (pair_radicand_lower z hz 2)))
  · change sqNorm (chart (base 3) (tangent 3) (second 3) (siteParams z 3))=1
    exact chart_unit (base 3) (tangent 3) (second 3) (actual_frames 3)
      (siteParams z 3) (le_of_lt (lt_trans (by norm_num) (pair_radicand_lower z hz 3)))
  · change sqNorm (chart (base 4) (tangent 4) (second 4) (siteParams z 4))=1
    exact chart_unit (base 4) (tangent 4) (second 4) (actual_frames 4)
      (siteParams z 4) (le_of_lt (lt_trans (by norm_num) (pair_radicand_lower z hz 4)))
  · change sqNorm (chart (base 5) (tangent 5) (second 5) (siteParams z 5))=1
    exact chart_unit (base 5) (tangent 5) (second 5) (actual_frames 5)
      (siteParams z 5) (le_of_lt (lt_trans (by norm_num) (pair_radicand_lower z hz 5)))
  · change sqNorm (chart (base 6) (tangent 6) (second 6) (siteParams z 6))=1
    exact chart_unit (base 6) (tangent 6) (second 6) (actual_frames 6)
      (siteParams z 6) (le_of_lt (lt_trans (by norm_num) (pair_radicand_lower z hz 6)))
  · change sqNorm (chart (base 7) (tangent 7) (second 7) (siteParams z 7))=1
    exact chart_unit (base 7) (tangent 7) (second 7) (actual_frames 7)
      (siteParams z 7) (le_of_lt (lt_trans (by norm_num) (pair_radicand_lower z hz 7)))
  · change sqNorm (chart (base 8) (tangent 8) (second 8) (siteParams z 8))=1
    exact chart_unit (base 8) (tangent 8) (second 8) (actual_frames 8)
      (siteParams z 8) (le_of_lt (lt_trans (by norm_num) (pair_radicand_lower z hz 8)))

theorem actual_center_onUnitSphere : Thomson.OnUnitSphere (configuration center) :=
  configuration_onUnitSphere center center_mem_cube

end
end ThomsonN11ChartData

#print axioms ThomsonN11ChartData.hint_norm_positive
#print axioms ThomsonN11ChartData.cross_norm_positive
#print axioms ThomsonN11ChartData.actual_frames
#print axioms ThomsonN11ChartData.center_coordinate_budget
#print axioms ThomsonN11ChartData.pair_radicand_lower
#print axioms ThomsonN11ChartData.meridian_radicand_lower
#print axioms ThomsonN11ChartData.configuration_onUnitSphere
#print axioms ThomsonN11ChartData.actual_center_onUnitSphere
#check ThomsonN11ChartData.configuration_onUnitSphere
#check ThomsonN11ChartData.pair_radicand_lower
