import ShellPhysical
import ShellPhysicalEntries

/-! From a checked integer matrix to all normalized physical tangent directions.
No exact horizontality of the archived 19 columns is assumed. -/
namespace Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

namespace Link
open Frame33
def row (i : Site) := atRow i.1 i.2
def T (i : Site) (j : Fin 19) : ℝ := ((row i).a.getD j.val 0 : Int) / ((row i).d : ℝ)
def C (i : Fin 11) (k : Fin 3) : ℝ := ((atRow i k).c : ℝ) / (atRow i k).d
def weight (i : Site) : Fin 3 → ℝ :=
  ![((row i).wx : ℝ) / (row i).d, ((row i).wy : ℝ) / (row i).d,
    ((row i).wz : ℝ) / (row i).d]
def radial (i : Site) (k : Fin 11) : ℝ := if i.1 = k then C i.1 i.2 else 0

theorem positive (i : Site) : 0 < ((row i).d : ℝ) := by
  exact_mod_cast (atRow_valid i.1 i.2).1

theorem dot_cast (n : ℕ) (a b : List Int) (ha : a.length = n) (hb : b.length = n) :
    ((dotZ a b : Int) : ℝ) =
      ∑ j : Fin n, ((a.getD j.val 0 : Int) : ℝ) * ((b.getD j.val 0 : Int) : ℝ) := by
  induction n generalizing a b with
  | zero =>
    have h1 := List.eq_nil_of_length_eq_zero ha
    have h2 := List.eq_nil_of_length_eq_zero hb
    simp [h1, h2, dotZ]
  | succ m ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        have h := ih xs ys (by simpa using ha) (by simpa using hb)
        simp only [dotZ, Int.cast_add, Int.cast_mul, h, Fin.sum_univ_succ,
          Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]

theorem gram_eq (i k : Site) :
    ((dotZ (row i).a (row k).a : Int) : ℝ) / (((row i).d : ℝ) * (row k).d) =
      ∑ j, T i j * T k j := by
  rw [dot_cast 19 (row i).a (row k).a (atRow_valid i.1 i.2).2.1 (atRow_valid k.1 k.2).2.1, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => mul_div_mul_comm _ _ _ _

theorem positive' (i : Fin 11) (j : Fin 3) : 0 < ((atRow i j).d : ℝ) :=
  positive (i,j)

theorem rotational_entry (w : Fin 3 → ℝ) (i : Fin 11) (j : Fin 3) :
    w 0 * (((atRow i j).x : ℝ) / (atRow i j).d) +
    w 1 * (((atRow i j).y : ℝ) / (atRow i j).d) +
    w 2 * (((atRow i j).z : ℝ) / (atRow i j).d) = rotationField w C i j := by
  obtain ⟨ax,ay,az,bx,by0,bz,cx,cy,cz⟩ := rot_data i
  have h (a b : Int) (k l : Fin 3) (e : a * (atRow i l).d = b * (atRow i k).d) :
      (a : ℝ) / (atRow i k).d = (b : ℝ) / (atRow i l).d :=
    (div_eq_div_iff (positive' i k).ne' (positive' i l).ne').mpr (by exact_mod_cast e)
  fin_cases j
  · change w 0 * (((atRow i 0).x : ℝ) / (atRow i 0).d) +
      w 1 * (((atRow i 0).y : ℝ) / (atRow i 0).d) +
      w 2 * (((atRow i 0).z : ℝ) / (atRow i 0).d) = rotationField w C i 0
    rw [ax, h _ _ 0 2 ay, h _ _ 0 1 az]
    norm_num [rotationField, cross_apply, Matrix.cons_val_two, C]
    <;> ring
  · change w 0 * (((atRow i 1).x : ℝ) / (atRow i 1).d) +
      w 1 * (((atRow i 1).y : ℝ) / (atRow i 1).d) +
      w 2 * (((atRow i 1).z : ℝ) / (atRow i 1).d) = rotationField w C i 1
    rw [by0, h _ _ 1 2 bx, h _ _ 1 0 bz]
    norm_num [rotationField, cross_apply, Matrix.cons_val_two, C]
    <;> ring
  · change w 0 * (((atRow i 2).x : ℝ) / (atRow i 2).d) +
      w 1 * (((atRow i 2).y : ℝ) / (atRow i 2).d) +
      w 2 * (((atRow i 2).z : ℝ) / (atRow i 2).d) = rotationField w C i 2
    rw [cz, h _ _ 2 1 cx, h _ _ 2 0 cy]
    norm_num [rotationField, cross_apply, Matrix.cons_val_two, C]
    <;> ring

theorem rot_eq (i k : Site) :
    ((((row i).wx * (row k).x + (row i).wy * (row k).y + (row i).wz * (row k).z : Int) : ℝ)
      / (((row i).d : ℝ) * (row k).d)) = rotationField (weight i) C k.1 k.2 := by
  simp only [Int.cast_mul, Int.cast_add, add_div, mul_div_mul_comm]
  exact rotational_entry (weight i) k.1 k.2

theorem diag_eq (i k : Site) :
    (((if (row i).id = (row k).id then (row i).d * (row k).d else 0 : Int) : ℝ)
      / (((row i).d : ℝ) * (row k).d)) = if i = k then 1 else 0 := by
  have h : (row i).id = (row k).id ↔ i = k := by
    rw [row, row, table_index, table_index]
    simp only [slot, Prod.ext_iff, Fin.ext_iff]
    omega
  by_cases he : i = k
  · rw [if_pos (h.mpr he), if_pos he, Int.cast_mul, div_self (mul_pos (positive i) (positive k)).ne']
  rw [if_neg (h.not.mpr he), if_neg he, Int.cast_zero, zero_div]

theorem rad_eq (i k : Site) :
    (((if (row i).id / 3 = (row k).id / 3 then (row i).c * (row k).c else 0 : Int) : ℝ)
      / (((row i).d : ℝ) * (row k).d)) = radial i k.1 * C k.1 k.2 := by
  have h : (row i).id / 3 = (row k).id / 3 ↔ i.1 = k.1 := by
    rw [row, row, table_index, table_index]
    simp only [slot, Fin.ext_iff]
    omega
  unfold radial
  by_cases he : i.1 = k.1
  · rw [if_pos (h.mpr he), if_pos he, Int.cast_mul, mul_div_mul_comm]
    rfl
  rw [if_neg (h.not.mpr he), if_neg he, Int.cast_zero, zero_div, zero_mul]

def nullC (i k : Site) : ℝ := radial i k.1 * C k.1 k.2 + rotationField (weight i) C k.1 k.2

theorem defect_C (i k : Site) : |Frame.defect T nullC i k| ≤ 127 / 10 ^ 16 := by
  have he : ((Frame33.defect (row i) (row k) : Int) : ℝ) /
      (((row i).d : ℝ) * (row k).d) = Frame.defect T nullC i k := by
    simp only [Frame33.defect, Int.cast_sub, sub_div, diag_eq, gram_eq, rad_eq, rot_eq,
      Frame.defect, nullC]
    ring
  have h := indexed_checked i.1 k.1 i.2 k.2
  rw [Int.natCast_natAbs] at h
  have h' : |((Frame33.defect (row i) (row k) : Int) : ℝ)| * (10 ^ 16 : ℝ)
      ≤ ((allowance : Int) : ℝ) * (row i).d * (row k).d := by exact_mod_cast h
  rw [← he, abs_div, abs_of_pos (mul_pos (positive i) (positive k)),
    div_le_div_iff₀ (mul_pos (positive i) (positive k)) (by norm_num)]
  norm_num only [allowance, Int.cast_ofNat] at h'
  linarith only [h']

theorem chart_center : C = N11Shell.P := by
  funext i j
  fin_cases i <;> fin_cases j
  · change ((481113989994433381778159433842618616131389687872069118177095689517011302619283456 : Int) : ℝ) / ((968102803050445214042783004314084386641975568481292723062900714807771341042745344 : Int) : ℝ) = (450025785496938641976232771584 : ℝ) / 905546779858980046487239069741
    norm_num
  · change (((-32737658378681685091483765204675995706170297969553104832270306316957425397137408) : Int) : ℝ) / ((56947223708849718473104882606710846273057386381252513121347100871045373002514432 : Int) : ℝ) = (-30622244901602471466407821312 : ℝ) / 53267457638763532146308180573
    norm_num
  · change ((629297529080876948028902103118416715516188916741823755402650488368737806658306048 : Int) : ℝ) / ((968102803050445214042783004314084386641975568481292723062900714807771341042745344 : Int) : ℝ) = (588634129801922696113063268397 : ℝ) / 905546779858980046487239069741
    norm_num
  · change (((-681052050989117237310149135862727819910187076172620219593508986141956036120003623314784256) : Int) : ℝ) / ((28422669895041404988955747253971704646732305855276863647933307413133210953770415572234797056 : Int) : ℝ) = (-3717902713127391818735733427929088 : ℝ) / 155161006216230102618683277168174113
    norm_num
  · change (((-28343070552532572576801767916555142529738196873003210223733517202241926249106863863109779456) : Int) : ℝ) / ((28422669895041404988955747253971704646732305855276863647933307413133210953770415572234797056 : Int) : ℝ) = (-154726468781026822503447038879858688 : ℝ) / 155161006216230102618683277168174113
    norm_num
  · change (((-2013624523216143095675076792333809726635693700120285095071648823076955313575078327754948608) : Int) : ℝ) / ((28422669895041404988955747253971704646732305855276863647933307413133210953770415572234797056 : Int) : ℝ) = (-10992493256884381494292605366868959 : ℝ) / 155161006216230102618683277168174113
    norm_num
  · change (((-1414948193610554454810829601441390994626005159513753267830927048401167805743322087030784) : Int) : ℝ) / ((2586745352507292151456354498300347682250539911381483895800037994919142921764441868468224 : Int) : ℝ) = (-809680820734517805552411380547584 : ℝ) / 1480222462919211252118909127776149
    norm_num
  · change (((-941377852495974413223229470044111575169732284651692705990872488514069779193844033650688) : Int) : ℝ) / ((2586745352507292151456354498300347682250539911381483895800037994919142921764441868468224 : Int) : ℝ) = (-538687985660645353826328183308288 : ℝ) / 1480222462919211252118909127776149
    norm_num
  · change (((-1950123295319137373990726070596530095926640607264657619661801074054824221049840126132224) : Int) : ℝ) / ((2586745352507292151456354498300347682250539911381483895800037994919142921764441868468224 : Int) : ℝ) = (-1115925966348202562146339036833899 : ℝ) / 1480222462919211252118909127776149
    norm_num
  · change (((-317283505935598047481340114870335292179365989407100798579984785686359726017786366918656) : Int) : ℝ) / ((362023523464452492652868997945028198828497294336589908789840191065705231069648009560064 : Int) : ℝ) = (-485321188065045032857262855553024 : ℝ) / 553756130490201931598189818097981
    norm_num
  · change ((162825228571775972174491082147322825357702057969211363566833381678698654491438840020992 : Int) : ℝ) / ((362023523464452492652868997945028198828497294336589908789840191065705231069648009560064 : Int) : ℝ) = (249059695506065043016496885792768 : ℝ) / 553756130490201931598189818097981
    norm_num
  · change (((-62290876887239376103484883143442005511778407673221033800570901044113910018609736843264) : Int) : ℝ) / ((362023523464452492652868997945028198828497294336589908789840191065705231069648009560064 : Int) : ℝ) = (-95280976826651521968122223054531 : ℝ) / 553756130490201931598189818097981
    norm_num
  · change ((15500056800455216324750936152529328052776327880494405646642768360591224773777037459456 : Int) : ℝ) / ((28910365592306410501942335262362434516855055846495855748331686631247324950368098451456 : Int) : ℝ) = (83898973943555477646403449126912 : ℝ) / 156486523936889259496816749376537
    norm_num
  · change ((11700683682042609422899874153659581672970844560284762031128669977610897737435861483520 : Int) : ℝ) / ((28910365592306410501942335262362434516855055846495855748331686631247324950368098451456 : Int) : ℝ) = (63333661805203651670530106327040 : ℝ) / 156486523936889259496816749376537
    norm_num
  · change ((21416149962966223964037538442460090569133001607797488112494763260683332105390197309440 : Int) : ℝ) / ((28910365592306410501942335262362434516855055846495855748331686631247324950368098451456 : Int) : ℝ) = (115921704729585918648922246804505 : ℝ) / 156486523936889259496816749376537
    norm_num
  · change (((-986475270747676956411995990017734323659095473281082525270941930695202158488800198656) : Int) : ℝ) / ((1290907673057843556842624836531959383074455617024685904341445602977861438681827508224 : Int) : ℝ) = (-25269041190860268656524951289856 : ℝ) / 33067224421523134368644409733649
    norm_num
  · change (((-666485862382067993840218227622063220179000812534063080234550618657474660295061274624) : Int) : ℝ) / ((1290907673057843556842624836531959383074455617024685904341445602977861438681827508224 : Int) : ℝ) = (-17072357725595996023400561639424 : ℝ) / 33067224421523134368644409733649
    norm_num
  · change ((499104954701658796995746824510699119045151892255364975027069291852912440033209745408 : Int) : ℝ) / ((1290907673057843556842624836531959383074455617024685904341445602977861438681827508224 : Int) : ℝ) = (12784814817871463944697158447633 : ℝ) / 33067224421523134368644409733649
    norm_num
  · change (((-1304827738623729890817504474079925678480570164070733017982463702633162383125462886647857152) : Int) : ℝ) / ((560424391015929753642832189017736929699947450068189918388626421262607346761957552371892486144 : Int) : ℝ) = (-1604149417934146229309064213430272 : ℝ) / 688983253523203868466770217054313409
    norm_num
  · change ((560072207914710816501899865932231131684815917886129894201273594978575834407853570204729606144 : Int) : ℝ) / ((560424391015929753642832189017736929699947450068189918388626421262607346761957552371892486144 : Int) : ℝ) = (688550281185090879385878942170742784 : ℝ) / 688983253523203868466770217054313409
    norm_num
  · change ((19822143973071699111095320837344479963095422797798153195868996545404429621144163531762958336 : Int) : ℝ) / ((560424391015929753642832189017736929699947450068189918388626421262607346761957552371892486144 : Int) : ℝ) = (24369255630745932014866686914141121 : ℝ) / 688983253523203868466770217054313409
    norm_num
  · change (((-2388614781385096993287965003729890424030252163334420227997513752072853138942250188800) : Int) : ℝ) / ((5372111082601999789787412773322948029594847637228487548539871867548826174525167108096 : Int) : ℝ) = (-29993267104046306376395679334400 : ℝ) / 67456319817151765367736614215473
    norm_num
  · change ((1523023321110361656705518526776312445811707187367590830390986580584356883739237679104 : Int) : ℝ) / ((5372111082601999789787412773322948029594847637228487548539871867548826174525167108096 : Int) : ℝ) = (19124241226233154138569810378752 : ℝ) / 67456319817151765367736614215473
    norm_num
  · change ((4564482103515996886000601025074173017819745178854833775583236878179674882341265735680 : Int) : ℝ) / ((5372111082601999789787412773322948029594847637228487548539871867548826174525167108096 : Int) : ℝ) = (57315115015325930155762988572465 : ℝ) / 67456319817151765367736614215473
    norm_num
  · change ((48531805184320420620582478673317780163122432807357608158314200580244763139110208536576 : Int) : ℝ) / ((52100146367968680515361816986694346819555682556065129823135774735812346521320163377152 : Int) : ℝ) = (517733355399121543237574410108928 : ℝ) / 555800129284877550065690284445481
    norm_num
  · change ((16813761408108578900132116009211563928010349834943354585812652010991859881152262176768 : Int) : ℝ) / ((52100146367968680515361816986694346819555682556065129823135774735812346521320163377152 : Int) : ℝ) = (179367840896071293439646476795904 : ℝ) / 555800129284877550065690284445481
    norm_num
  · change (((-8739940756442703366331138045394421812445465829162991554290364418427642762532069834752) : Int) : ℝ) / ((52100146367968680515361816986694346819555682556065129823135774735812346521320163377152 : Int) : ℝ) = (-93236978031975903500621756707031 : ℝ) / 555800129284877550065690284445481
    norm_num
  · change ((106356429023901700339806168483980236753182426136655992879968031785610097760971784192 : Int) : ℝ) / ((173793421814859999727234915248491569408879227613396842150120860473777624676422385664 : Int) : ℝ) = (121779271559207829846569342992384 : ℝ) / 198995364028623623951471186232453
    norm_num
  · change (((-82912971079037658384168002647098511897858154192243319177551197709458394332167929856) : Int) : ℝ) / ((173793421814859999727234915248491569408879227613396842150120860473777624676422385664 : Int) : ℝ) = (-94936256449017615002696482291712 : ℝ) / 198995364028623623951471186232453
    norm_num
  · change (((-109626195310465283378355563851188084756897691493999695879275732961316506661724094464) : Int) : ℝ) / ((173793421814859999727234915248491569408879227613396842150120860473777624676422385664 : Int) : ℝ) = (-125523189629803102831684834343803 : ℝ) / 198995364028623623951471186232453
    norm_num
  · change ((43627131688584713112463455193835190541367384319965350931751956161037332630082376863580160 : Int) : ℝ) / ((578973083706476456244148120862107226459163976731218009415757956059778735822981361460838400 : Int) : ℝ) = (1668697539419825344248017737220096 : ℝ) / 22145186327344538448720631886673665
    norm_num
  · change ((55220821769673850010326577122483221009355249520433413343419134641359672122279914016604160 : Int) : ℝ) / ((115794616741295291248829624172421445291832795346243601883151591211955747164596272292167680 : Int) : ℝ) = (2112145489406680970589510089834496 : ℝ) / 4429037265468907689744126377334733
    norm_num
  · change (((-507023693839115714096335889643574872391351123370805448342839596948609565396551448007802880) : Int) : ℝ) / ((578973083706476456244148120862107226459163976731218009415757956059778735822981361460838400 : Int) : ℝ) = (-19393188540934082579523338747087103 : ℝ) / 22145186327344538448720631886673665
    norm_num

private theorem abs_row {x : Fin 3 → ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : ∑ j, x j ^ 2 ≤ e ^ 2) (k : Fin 3) : |x k| ≤ e :=
  le_of_sq_le_sq ((sq_abs (x k)).trans_le
    ((Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ k)).trans h)) he

theorem radial_le (i : Site) (k : Fin 11) : |radial i k| ≤ 1 := by
  unfold radial
  split
  · rw [chart_center]
    exact abs_row (x := N11Shell.P i.1) zero_le_one (by rw [N11Shell.P_unit,one_pow]) i.2
  simp

theorem center_error (i : Fin 11) (k : Fin 3) :
    |corrected i k - C i k| ≤ 1 / 10 ^ 15 := by
  rw [chart_center]
  exact abs_row (x := fun j => corrected i j - N11Shell.P i j) (by norm_num) (corrected_close i) k

theorem weight_le (i : Site) : |weight i 0| + |weight i 1| + |weight i 2| ≤ 1 := by
  have h : (((row i).wx.natAbs : ℝ) + ((row i).wy.natAbs : ℝ) +
      ((row i).wz.natAbs : ℝ)) ≤ ((row i).d.natAbs : ℝ) := by
    exact_mod_cast (atRow_valid i.1 i.2).2.2.2
  simp only [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (positive i)] at h
  change |((row i).wx : ℝ) / (row i).d| + |((row i).wy : ℝ) / (row i).d| +
     |((row i).wz : ℝ) / (row i).d| ≤ 1
  simp only [abs_div, abs_of_pos (positive i), ← add_div]
  rw [div_le_iff₀ (positive i), one_mul]
  exact h

private theorem term_error {w v x y x' y' : ℝ} (h : |w| + |v| ≤ 1)
    (hx : |x - x'| ≤ 1 / 10 ^ 15) (hy : |y - y'| ≤ 1 / 10 ^ 15) :
    |(w*x - v*y) - (w*x' - v*y')| ≤ 1 / 10 ^ 15 := by
  rw [show w*x-v*y-(w*x'-v*y') = w*(x-x')-v*(y-y') by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))).trans ?_
  rw [← add_mul]
  exact mul_le_of_le_one_left (by norm_num) h

theorem rotation_error (t : Site) (i : Fin 11) (j : Fin 3) :
    |rotationField (weight t) corrected i j - rotationField (weight t) C i j| ≤
       1 / 10 ^ 15 := by
  have hw := weight_le t
  fin_cases j
  · exact term_error (w := weight t 1) (v := weight t 2)
      (by linarith only [hw, abs_nonneg (weight t 0)]) (center_error i 2) (center_error i 1)
  · exact term_error (w := weight t 2) (v := weight t 0)
      (by linarith only [hw, abs_nonneg (weight t 1)]) (center_error i 0) (center_error i 2)
  · exact term_error (w := weight t 0) (v := weight t 1)
      (by linarith only [hw, abs_nonneg (weight t 2)]) (center_error i 1) (center_error i 0)

theorem full_error (t k : Site) :
    |nullRow (radial t) (weight t) k - nullC t k| ≤ 2 / 10^15 := by
  have h := mul_le_mul (radial_le t k.1) (center_error k.1 k.2) (abs_nonneg _) zero_le_one
  have hr := rotation_error t k.1 k.2
  rw [← abs_mul, one_mul, mul_sub] at h
  unfold nullRow nullC
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1,(abs_le.mp hr).1],
                    by linarith only [(abs_le.mp h).2,(abs_le.mp hr).2]⟩

theorem defect_physical (i k : Site) :
    |Frame.defect T (fun t => nullRow (radial t) (weight t)) i k| ≤ 147 / 10 ^ 16 := by
  have hc := defect_C i k
  have he := full_error i k
  unfold Frame.defect at hc ⊢
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hc).1,(abs_le.mp he).2],
                    by linarith only [(abs_le.mp hc).2,(abs_le.mp he).1]⟩
end Link

theorem Registered.table_recovery {p : Configuration 11} {r : ℝ} (h : Registered p r) :
    (∀ i, |h.flat i - Frame.push Link.T (Frame.pull Link.T h.flat) i| ≤ 882 / 10 ^ 16) ∧
      |1 - ∑ j, Frame.pull Link.T h.flat j ^ 2| ≤ 5292 / 10 ^ 16 := by
  have H := h.recover Link.T Link.radial Link.weight (by norm_num) Link.defect_physical
  exact ⟨fun i => (H.1 i).trans (by norm_num), H.2.trans (by norm_num)⟩
end
end Thomson.DelaunayHandoff.ShellPhysical
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Link.defect_C
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Registered.table_recovery
