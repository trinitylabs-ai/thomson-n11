import PolarFace
import DegreeLedger
namespace Thomson.Graph18.Joined.Deg.G963bRRRXb
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13 Real
open Thomson.Price13.Poly Thomson.Graph18.Fixed Thomson.Price13.Block
set_option maxHeartbeats 0
set_option maxRecDepth 28000
def mesh : List Face := [(0,1,2), (0,1,3), (0,2,3), (1,2,4), (1,3,5), (1,4,7), (1,5,7), (2,3,6), (2,4,8), (2,6,8), (3,5,9), (3,6,9), (4,7,10), (4,8,10), (5,7,10), (5,9,10), (6,8,10), (6,9,10)]
def pkg : Data := ⟨[0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4], [
  [⟨1,[-7476657904, 4280711989, 3899470075, 127047785, -1501772532]⟩, ⟨1,[7004312221715, -26025302105974, 48617808720038, -42706135221066, 13572162764887]⟩, ⟨1,[116173560360952, -108216368160002, 189751445595148, 180617614168594, -378856257785215]⟩, ⟨1,[-706312402601369, -778164511705964, -752767665338056, -726715451875170, -717794803315550]⟩],
  [⟨1,[409327820, -100381287, 411741210, -938314764, 195060446]⟩, ⟨1,[-1012957790, 2366655209, -732845908, -944005400, 349472979]⟩, ⟨1,[8398765040, 4875412182, -1241762968, 577415895, -9716809479]⟩, ⟨1,[437822054784564, 465946573074026, 535127344658519, 495137147405823, 573258631557169]⟩],
  [⟨1,[1561559231, -1493825246, -1562264489, -823383683, 2069757745]⟩, ⟨1,[-5384715884, -3201616648, 137854188, 2996805309, 3048077646]⟩, ⟨1,[220550655286877, 245792318299803, 317418722436433, 277228712057439, 360875786762524]⟩],
  [⟨1,[-1321733230, -105691401, 560786301, 92064858, 554678009]⟩, ⟨1,[2717364994, 5925058627, -9905285588, 2921583423, 17133602769]⟩, ⟨1,[66015514004817, 92428642634792, 137108435633783, 117025035329026, 16877152971410]⟩],
  [⟨1,[232749393, 65300173, 332265244, -545091569, 258071421]⟩, ⟨1,[-2182321202, 380917999, 985987962, -1343452495, -2235250363]⟩],
  [⟨1,[-764313345, 1662396586, -312643331, -820363492, -397356653]⟩, ⟨1,[8523196404888, 1150686149784, 11379476996477, -21191840938638, 23217930113102]⟩],
  [⟨1,[-661420729, -553645994, -1693321691, 557890975, -2672337625]⟩],
  [⟨1,[-626409457, 695176439, 808726781, -181232388, -1508122752]⟩]]⟩
def p0 : P := [-12061761196922907103286946859189, 56250710947939253460631210663576, 34773283741065034204862639097852, 15565629300957174069652102290680, 2257441846449963276529101547690, 2429857094626775850120, 134247728981415341387458533324, 1501422370737059425512, 2525021978315489253315]
def p1 : P := [-12763617440459251609324575561765, 58311499572110885120020773765344, 36247734350454843329562948150948, 17347090203567799579945350839440, 3392250685949939702794548215090, -2852789187114037334016, 18124307336380716223733112132, 1256774159644693836432, -2802217890656936614005]
def p2 : P := [-14564013387537423218489956676527, 57480116832581448074900915775160, 40720641250681437660983103061812, 22402210318904692195823263014920, 4824305354031633070324526917310, -8300272448808550724472, 179236634729825177938029331812, 3843833366948658760248, -3259933057615599545895]
def p3 : P := [-13495998303628938352471387899796, 56608965105514119681415770181976, 37762189707864042555141246682224, 19565751705106915084524295572920, 4781430005146685603068601989800, 4873154566425007600584, -333789867387086709524159125584, -1266410249288255299800, 730537762112043488460]
def p4 : P := [-16017493650563324009689163528296, 43991330381197642592698882784376, 47820606719993793600660365490792, 25469245193951040224780691127800, 125240965575318761570123681960, -4821633960995843367768, 365702517424068117465942083160, 6066195564211509441000, 6079159649081798547840]
def p5 : P := [-13484783745829519801984291429933, 67495335726394037505570079653568, 37584838426675499744305113333300, 19332436399860685481448169522400, 4780773566353762575689342094130, -1548810892078501230144, 2446896583103846436056091444, 1051989979059155259552, 3109844260427537839635]
def p6 : P := [-15350040087487298196492080031247, 57209465829653694358751696193360, 41801505252507596921252123016012, 24966106773535136325576656526160, 7063740667415845418787762892870, -4797048513425406282576, 24198086030660915170476605388, 3217502645301364490928, 3617807217063765247665]
def p7 : P := [-14245111514965443133004344190404, 56941926509621527131094549401392, 39083444927554011876925337792112, 21805020104635249871893107974000, 6118671105110734056347399212120, 1160679500853036074064, -45063772725714420977932887408, -1060055922860234242800, -810735908190606246420]
def p8 : P := [-17021097172818137792465059632528, 59668086643359745029877214435024, 50558390135066231671690247512560, 28384158799471319671622256856560, 806236454469320245902573165200, -9043780637739769668432, 49372196896008047620655974416, 5077743599031157626000, -6746527386736395223680]
def p9 : P := [-17429962585497339170276247322869, 58098751025433859300637455539304, 46066751351395471295160266738628, 32241486519817041411512069419800, 10200963915977063443459708005970, -14805290774818408198824, 239302126250587122484874746788, 9840705214492493418792, 4208741005583112319035]
def p10 : P := [-16177719505283628533524776074572, 57247704747453958263977921515160, 42968368878002071050260140628064, 28159226753120056674861260095240, 9592970123088549993507545149960, 3719566287086348121192, -445649016609832440614409431616, -3242172267667952104200, -943161770866777785180]
def p11 : P := [-19532543958692571960356090781688, 38051961306269779530609633933208, 58010357609601396071714575303752, 36655593994444378410871867596040, 630036007710051906434261976920, -27222432803788037552856, 488256217088401475332655328600, 15530236777213754739000, -7848507328948280142720]
def p12 : P := [-15050901401179887742540999237568, 57251615530605603181261519649544, 40874579380917515029943749733760, 24593842814009375094432525955800, 6537403795453151154046824508400, 393277807431057375288, 829925938986210727392810673056, 1068183710833498545000, 211358723391274670640]
def p13 : P := [-18051381585158819152037796310160, 38727315515491750907669464237544, 53136266041566401942331795616416, 32014441460019586426341806923480, 2345945024204384086371490958320, 11150578513476304760088, -909272702797311564245538947712, -5116676284057970775000, 1758818625620360578560]
def p14 : P := [-21039919998894318222878313820840, 59340626828864189596563000181640, 63412186269867328081340185524648, 41674026727540317626777428257240, -1198952518731523208624266402520, -34488408585778491886920, 996205544077051182419302364376, 24509244926991878625000, 14635984302868844298240]
theorem credited : win pkg 44666508 = true := by decide +kernel
theorem link (t : Fin 1249) (ht : t.val = 963) : mesh = faces t := by
  have h : t = 963 := Fin.ext ht
  subst t
  decide +kernel
theorem code0_1 : quotePair pkg 0 1 = p1 := by decide +kernel
theorem code0_2 : quotePair pkg 0 2 = p2 := by decide +kernel
theorem code0_3 : quotePair pkg 0 3 = p3 := by decide +kernel
theorem code0_4 : quotePair pkg 0 4 = p4 := by decide +kernel
theorem code1_1 : quotePair pkg 1 1 = p5 := by decide +kernel
theorem code1_2 : quotePair pkg 1 2 = p6 := by decide +kernel
theorem code1_3 : quotePair pkg 1 3 = p7 := by decide +kernel
theorem code1_4 : quotePair pkg 1 4 = p8 := by decide +kernel
theorem code2_2 : quotePair pkg 2 2 = p9 := by decide +kernel
theorem code2_3 : quotePair pkg 2 3 = p10 := by decide +kernel
theorem code2_4 : quotePair pkg 2 4 = p11 := by decide +kernel
theorem code3_3 : quotePair pkg 3 3 = p12 := by decide +kernel
theorem code3_4 : quotePair pkg 3 4 = p13 := by decide +kernel
theorem u2_0 : checkLine p2 (hiI false) (lineN false (398423) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) .leaf))) (.split .leaf (.split (.split .leaf .leaf) (.split (.split (.split .leaf .leaf) .leaf) .leaf))))) = true := by decide +kernel
#print axioms u2_0
theorem u3_0 : checkLine p3 (hiI false) (lineN false (395016) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf))) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)))) = true := by decide +kernel
#print axioms u3_0
theorem u4_1 : checkLine p4 (hiI true) (lineN true (364440) (.split (.split (.split (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf)) = true := by decide +kernel
#print axioms u4_1
theorem u6_0 : checkLine p6 (hiI false) (lineN false (399866) (.split (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf)) .leaf) (.split .leaf .leaf))) = true := by decide +kernel
#print axioms u6_0
theorem u7_0 : checkLine p7 (hiI false) (lineN false (397397) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)) (.split (.split .leaf .leaf) (.split (.split (.split .leaf .leaf) .leaf) .leaf)))) = true := by decide +kernel
#print axioms u7_0
theorem u8_0 : checkLine p8 (hiI false) (lineN false (404727) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf)))) (.split .leaf .leaf))) (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))) = true := by decide +kernel
#print axioms u8_0
theorem u9_0 : checkLine p9 (hiI false) (lineN false (406842) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) .leaf))) (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))) = true := by decide +kernel
#print axioms u9_0
theorem u10_0 : checkLine p10 (hiI false) (lineN false (402432) (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) .leaf) (.split .leaf .leaf))) = true := by decide +kernel
#print axioms u10_0
theorem u12_0 : checkLine p12 (hiI false) (lineN false (399920) (.split (.split (.split .leaf .leaf) (.split .leaf (.split .leaf (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) (.split (.split .leaf (.split .leaf .leaf)) .leaf)))) = true := by decide +kernel
#print axioms u12_0
noncomputable def net (p : Configuration 11) : ℝ :=
  (cutPay p5 (dot (p 1) (p 2)) + cutPay p1 (dot (p 0) (p 2)) + cutPay p1 (dot (p 0) (p 1))) +
  (cutPay p5 (dot (p 1) (p 3)) + cutPay p1 (dot (p 0) (p 3)) + cutPay p1 (dot (p 0) (p 1))) +
  (cutPay p5 (dot (p 2) (p 3)) + cutPay p1 (dot (p 0) (p 3)) + cutPay p1 (dot (p 0) (p 2))) +
  (cutPay p6 (dot (p 2) (p 4)) + cutPay p6 (dot (p 1) (p 4)) + cutPay p5 (dot (p 1) (p 2))) +
  (cutPay p6 (dot (p 3) (p 5)) + cutPay p6 (dot (p 1) (p 5)) + cutPay p5 (dot (p 1) (p 3))) +
  (cutPay p10 (dot (p 4) (p 7)) + cutPay p7 (dot (p 1) (p 7)) + cutPay p6 (dot (p 1) (p 4))) +
  (cutPay p10 (dot (p 5) (p 7)) + cutPay p7 (dot (p 1) (p 7)) + cutPay p6 (dot (p 1) (p 5))) +
  (cutPay p6 (dot (p 3) (p 6)) + cutPay p6 (dot (p 2) (p 6)) + cutPay p5 (dot (p 2) (p 3))) +
  (cutPay p10 (dot (p 4) (p 8)) + cutPay p7 (dot (p 2) (p 8)) + cutPay p6 (dot (p 2) (p 4))) +
  (cutPay p10 (dot (p 6) (p 8)) + cutPay p7 (dot (p 2) (p 8)) + cutPay p6 (dot (p 2) (p 6))) +
  (cutPay p10 (dot (p 5) (p 9)) + cutPay p7 (dot (p 3) (p 9)) + cutPay p6 (dot (p 3) (p 5))) +
  (cutPay p10 (dot (p 6) (p 9)) + cutPay p7 (dot (p 3) (p 9)) + cutPay p6 (dot (p 3) (p 6))) +
  (cutPay p13 (dot (p 7) (p 10)) + cutPay p11 (dot (p 4) (p 10)) + cutPay p10 (dot (p 4) (p 7))) +
  (cutPay p13 (dot (p 8) (p 10)) + cutPay p11 (dot (p 4) (p 10)) + cutPay p10 (dot (p 4) (p 8))) +
  (cutPay p13 (dot (p 7) (p 10)) + cutPay p11 (dot (p 5) (p 10)) + cutPay p10 (dot (p 5) (p 7))) +
  (cutPay p13 (dot (p 9) (p 10)) + cutPay p11 (dot (p 5) (p 10)) + cutPay p10 (dot (p 5) (p 9))) +
  (cutPay p13 (dot (p 8) (p 10)) + cutPay p11 (dot (p 6) (p 10)) + cutPay p10 (dot (p 6) (p 8))) +
  (cutPay p13 (dot (p 9) (p 10)) + cutPay p11 (dot (p 6) (p 10)) + cutPay p10 (dot (p 6) (p 9)))
noncomputable def outs (p : Configuration 11) : ℝ :=
  cutPay p2 (dot (p 0) (p 4)) +
  cutPay p2 (dot (p 0) (p 5)) +
  cutPay p2 (dot (p 0) (p 6)) +
  cutPay p3 (dot (p 0) (p 7)) +
  cutPay p3 (dot (p 0) (p 8)) +
  cutPay p3 (dot (p 0) (p 9)) +
  cutPay p4 (dot (p 0) (p 10)) +
  cutPay p6 (dot (p 1) (p 6)) +
  cutPay p7 (dot (p 1) (p 8)) +
  cutPay p7 (dot (p 1) (p 9)) +
  cutPay p8 (dot (p 1) (p 10)) +
  cutPay p6 (dot (p 2) (p 5)) +
  cutPay p7 (dot (p 2) (p 7)) +
  cutPay p7 (dot (p 2) (p 9)) +
  cutPay p8 (dot (p 2) (p 10)) +
  cutPay p6 (dot (p 3) (p 4)) +
  cutPay p7 (dot (p 3) (p 7)) +
  cutPay p7 (dot (p 3) (p 8)) +
  cutPay p8 (dot (p 3) (p 10)) +
  cutPay p9 (dot (p 4) (p 5)) +
  cutPay p9 (dot (p 4) (p 6)) +
  cutPay p10 (dot (p 4) (p 9)) +
  cutPay p9 (dot (p 5) (p 6)) +
  cutPay p10 (dot (p 5) (p 8)) +
  cutPay p10 (dot (p 6) (p 7)) +
  cutPay p12 (dot (p 7) (p 8)) +
  cutPay p12 (dot (p 7) (p 9)) +
  cutPay p12 (dot (p 8) (p 9))
theorem balance (p : Configuration 11) : 2 * strict (pair p pkg) = net p + 2 * outs p := by
  have enum : off = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (6, 7), (6, 8), (6, 9), (6, 10), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (9, 10)] := by decide +kernel
  rw [strict_off,enum]
  simp only [weigh,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,add_zero]
  change 2 * (cutPay (quotePair pkg 0 1) (dot (p 0) (p 1)) + (
      cutPay (quotePair pkg 0 1) (dot (p 0) (p 2)) + (
      cutPay (quotePair pkg 0 1) (dot (p 0) (p 3)) + (
      cutPay (quotePair pkg 0 2) (dot (p 0) (p 4)) + (
      cutPay (quotePair pkg 0 2) (dot (p 0) (p 5)) + (
      cutPay (quotePair pkg 0 2) (dot (p 0) (p 6)) + (
      cutPay (quotePair pkg 0 3) (dot (p 0) (p 7)) + (
      cutPay (quotePair pkg 0 3) (dot (p 0) (p 8)) + (
      cutPay (quotePair pkg 0 3) (dot (p 0) (p 9)) + (
      cutPay (quotePair pkg 0 4) (dot (p 0) (p 10)) + (
      cutPay (quotePair pkg 1 1) (dot (p 1) (p 2)) + (
      cutPay (quotePair pkg 1 1) (dot (p 1) (p 3)) + (
      cutPay (quotePair pkg 1 2) (dot (p 1) (p 4)) + (
      cutPay (quotePair pkg 1 2) (dot (p 1) (p 5)) + (
      cutPay (quotePair pkg 1 2) (dot (p 1) (p 6)) + (
      cutPay (quotePair pkg 1 3) (dot (p 1) (p 7)) + (
      cutPay (quotePair pkg 1 3) (dot (p 1) (p 8)) + (
      cutPay (quotePair pkg 1 3) (dot (p 1) (p 9)) + (
      cutPay (quotePair pkg 1 4) (dot (p 1) (p 10)) + (
      cutPay (quotePair pkg 1 1) (dot (p 2) (p 3)) + (
      cutPay (quotePair pkg 1 2) (dot (p 2) (p 4)) + (
      cutPay (quotePair pkg 1 2) (dot (p 2) (p 5)) + (
      cutPay (quotePair pkg 1 2) (dot (p 2) (p 6)) + (
      cutPay (quotePair pkg 1 3) (dot (p 2) (p 7)) + (
      cutPay (quotePair pkg 1 3) (dot (p 2) (p 8)) + (
      cutPay (quotePair pkg 1 3) (dot (p 2) (p 9)) + (
      cutPay (quotePair pkg 1 4) (dot (p 2) (p 10)) + (
      cutPay (quotePair pkg 1 2) (dot (p 3) (p 4)) + (
      cutPay (quotePair pkg 1 2) (dot (p 3) (p 5)) + (
      cutPay (quotePair pkg 1 2) (dot (p 3) (p 6)) + (
      cutPay (quotePair pkg 1 3) (dot (p 3) (p 7)) + (
      cutPay (quotePair pkg 1 3) (dot (p 3) (p 8)) + (
      cutPay (quotePair pkg 1 3) (dot (p 3) (p 9)) + (
      cutPay (quotePair pkg 1 4) (dot (p 3) (p 10)) + (
      cutPay (quotePair pkg 2 2) (dot (p 4) (p 5)) + (
      cutPay (quotePair pkg 2 2) (dot (p 4) (p 6)) + (
      cutPay (quotePair pkg 2 3) (dot (p 4) (p 7)) + (
      cutPay (quotePair pkg 2 3) (dot (p 4) (p 8)) + (
      cutPay (quotePair pkg 2 3) (dot (p 4) (p 9)) + (
      cutPay (quotePair pkg 2 4) (dot (p 4) (p 10)) + (
      cutPay (quotePair pkg 2 2) (dot (p 5) (p 6)) + (
      cutPay (quotePair pkg 2 3) (dot (p 5) (p 7)) + (
      cutPay (quotePair pkg 2 3) (dot (p 5) (p 8)) + (
      cutPay (quotePair pkg 2 3) (dot (p 5) (p 9)) + (
      cutPay (quotePair pkg 2 4) (dot (p 5) (p 10)) + (
      cutPay (quotePair pkg 2 3) (dot (p 6) (p 7)) + (
      cutPay (quotePair pkg 2 3) (dot (p 6) (p 8)) + (
      cutPay (quotePair pkg 2 3) (dot (p 6) (p 9)) + (
      cutPay (quotePair pkg 2 4) (dot (p 6) (p 10)) + (
      cutPay (quotePair pkg 3 3) (dot (p 7) (p 8)) + (
      cutPay (quotePair pkg 3 3) (dot (p 7) (p 9)) + (
      cutPay (quotePair pkg 3 4) (dot (p 7) (p 10)) + (
      cutPay (quotePair pkg 3 3) (dot (p 8) (p 9)) + (
      cutPay (quotePair pkg 3 4) (dot (p 8) (p 10)) + (
      cutPay (quotePair pkg 3 4) (dot (p 9) (p 10))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = net p + 2 * outs p
  simp only [net,outs,code0_1,code0_2,code0_3,code0_4,code1_1,code1_2,code1_3,code1_4,code2_2,code2_3,code2_4,code3_3,code3_4]
  ring
theorem total_out (p : Configuration 11) (hp : physical p mesh) : (11170500:ℝ) ≤ outs p := by
  have n0_4 := Deg.out hp (i:=0) (j:=4) u2_0 (by decide +kernel)
  have n0_5 := Deg.out hp (i:=0) (j:=5) u2_0 (by decide +kernel)
  have n0_6 := Deg.out hp (i:=0) (j:=6) u2_0 (by decide +kernel)
  have n0_7 := Deg.out hp (i:=0) (j:=7) u3_0 (by decide +kernel)
  have n0_8 := Deg.out hp (i:=0) (j:=8) u3_0 (by decide +kernel)
  have n0_9 := Deg.out hp (i:=0) (j:=9) u3_0 (by decide +kernel)
  have n0_10 := Deg.out hp (i:=0) (j:=10) u4_1 (by decide +kernel)
  have n1_6 := Deg.out hp (i:=1) (j:=6) u6_0 (by decide +kernel)
  have n1_8 := Deg.out hp (i:=1) (j:=8) u7_0 (by decide +kernel)
  have n1_9 := Deg.out hp (i:=1) (j:=9) u7_0 (by decide +kernel)
  have n1_10 := Deg.out hp (i:=1) (j:=10) u8_0 (by decide +kernel)
  have n2_5 := Deg.out hp (i:=2) (j:=5) u6_0 (by decide +kernel)
  have n2_7 := Deg.out hp (i:=2) (j:=7) u7_0 (by decide +kernel)
  have n2_9 := Deg.out hp (i:=2) (j:=9) u7_0 (by decide +kernel)
  have n2_10 := Deg.out hp (i:=2) (j:=10) u8_0 (by decide +kernel)
  have n3_4 := Deg.out hp (i:=3) (j:=4) u6_0 (by decide +kernel)
  have n3_7 := Deg.out hp (i:=3) (j:=7) u7_0 (by decide +kernel)
  have n3_8 := Deg.out hp (i:=3) (j:=8) u7_0 (by decide +kernel)
  have n3_10 := Deg.out hp (i:=3) (j:=10) u8_0 (by decide +kernel)
  have n4_5 := Deg.out hp (i:=4) (j:=5) u9_0 (by decide +kernel)
  have n4_6 := Deg.out hp (i:=4) (j:=6) u9_0 (by decide +kernel)
  have n4_9 := Deg.out hp (i:=4) (j:=9) u10_0 (by decide +kernel)
  have n5_6 := Deg.out hp (i:=5) (j:=6) u9_0 (by decide +kernel)
  have n5_8 := Deg.out hp (i:=5) (j:=8) u10_0 (by decide +kernel)
  have n6_7 := Deg.out hp (i:=6) (j:=7) u10_0 (by decide +kernel)
  have n7_8 := Deg.out hp (i:=7) (j:=8) u12_0 (by decide +kernel)
  have n7_9 := Deg.out hp (i:=7) (j:=9) u12_0 (by decide +kernel)
  have n8_9 := Deg.out hp (i:=8) (j:=9) u12_0 (by decide +kernel)
  unfold outs
  linear_combination n0_4 + n0_5 + n0_6 + n0_7 + n0_8 + n0_9 + n0_10 + n1_6 + n1_8 + n1_9 + n1_10 + n2_5 + n2_7 + n2_9 + n2_10 + n3_4 + n3_7 + n3_8 + n3_10 + n4_5 + n4_6 + n4_9 + n5_6 + n5_8 + n6_7 + n7_8 + n7_9 + n8_9
#print axioms total_out
#print axioms balance
#print axioms credited
end Thomson.Graph18.Joined.Deg.G963bRRRXb
namespace Thomson.Graph18.Joined.Deg.G963bRRRXb
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13 Real
open Thomson.Price13.Poly Thomson.Graph18.Fixed Thomson.Price13.Block
set_option maxHeartbeats 0
set_option maxRecDepth 28000
def b1_full : Bank := (.node none (.node (some ⟨-1931,392486,-2257344,1704960,(.split .leaf .leaf)⟩) .empty .empty) (.node (some ⟨87249,366762,1704959,5667264,(.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf))⟩) (.node (some ⟨33460,386198,1704959,3686112,(.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))⟩) (.node (some ⟨20076,389024,1704959,2695536,.leaf⟩) .empty .empty) (.node (some ⟨46844,382186,2695535,3686112,(.split (.split .leaf .leaf) .leaf)⟩) .empty .empty)) (.node (some ⟨141038,343030,3686111,5667264,(.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))⟩) (.node (some ⟨95732,363903,3686111,4676688,(.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) (.split (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf) .leaf))⟩) (.node (some ⟨79569,370333,3686111,4181400,(.split .leaf .leaf)⟩) .empty .empty) (.node (some ⟨111896,356901,4181399,4676688,(.split (.split .leaf (.split .leaf .leaf)) .leaf)⟩) .empty .empty)) (.node (some ⟨186344,320472,4676687,5667264,(.split (.split .leaf .leaf) .leaf)⟩) (.node (some ⟨155962,336202,4676687,5171976,(.split (.split .leaf (.split .leaf .leaf)) .leaf)⟩) .empty .empty) (.node (some ⟨216726,304564,5171975,5667264,(.split (.split .leaf .leaf) .leaf)⟩) (.node (some ⟨198929,314117,5171975,5419620,(.split .leaf .leaf)⟩) .empty .empty) (.node (some ⟨234522,294877,5419619,5667264,(.split (.split .leaf .leaf) .leaf)⟩) .empty .empty))))))
theorem v1_full : Bank.valid p1 ⟨-1066000186801371010955,2676289284080727414271⟩ b1_full = true := by decide +kernel
#print axioms v1_full
def b5_rim : Bank := (.node (some ⟨-28601,393284,-2257344,2200001,.leaf⟩) (.node (some ⟨-33179,395002,-2257344,-28671,(.split .leaf .leaf)⟩) (.node (some ⟨-33755,394963,-2257344,-1143007,(.split .leaf .leaf)⟩) (.node (some ⟨-33847,394948,-2257344,-1700175,.leaf⟩) .empty .empty) (.node (some ⟨-33663,394973,-1700176,-1143007,.leaf⟩) (.node (some ⟨-33745,394966,-1700176,-1421591,.leaf⟩) .empty .empty) (.node (some ⟨-33582,394988,-1421592,-1143007,.leaf⟩) .empty .empty))) (.node (some ⟨-32603,395001,-1143008,-28671,.leaf⟩) (.node (some ⟨-33134,395022,-1143008,-585839,.leaf⟩) .empty .empty) (.node (some ⟨-32072,395067,-585840,-28671,.leaf⟩) .empty .empty))) (.node (some ⟨-24023,394452,-28672,2200001,(.split (.split .leaf .leaf) .leaf)⟩) (.node (some ⟨-28737,395012,-28672,1085665,(.split (.split .leaf .leaf) .leaf)⟩) (.node (some ⟨-30224,395047,-28672,528497,.leaf⟩) .empty .empty) (.node (some ⟨-27250,394854,528496,1085665,.leaf⟩) .empty .empty)) (.node (some ⟨-19309,393899,1085664,2200001,(.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf))⟩) (.node (some ⟨-22692,394308,1085664,1642833,.leaf⟩) .empty .empty) (.node (some ⟨-15926,393126,1642832,2200001,.leaf⟩) .empty .empty))))
theorem v5_rim : Bank.valid p5 ⟨-1066000186801371010955,1038920626231321947014⟩ b5_rim = true := by decide +kernel
#print axioms v5_rim
def b6_full : Bank := (.node none (.node (some ⟨1485,400176,-2257344,1704960,.leaf⟩) (.node (some ⟨707,400823,-2257344,-276191,.leaf⟩) (.node (some ⟨997,400926,-2257344,-1266767,.leaf⟩) (.node (some ⟨1184,400969,-2257344,-1762055,.leaf⟩) .empty .empty) (.node (some ⟨810,400903,-1762056,-1266767,.leaf⟩) .empty .empty)) (.node (some ⟨417,400842,-1266768,-276191,.leaf⟩) .empty .empty)) (.node (some ⟨2263,400486,-276192,1704960,.leaf⟩) (.node (some ⟨803,400818,-276192,714385,.leaf⟩) .empty .empty) (.node (some ⟨3722,400441,714384,1704960,.leaf⟩) .empty .empty))) (.node (some ⟨64614,380238,1704959,5667264,(.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf))⟩) (.node (some ⟨21275,396713,1704959,3686112,(.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf))⟩) (.node (some ⟨11967,399098,1704959,2695536,(.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf))⟩) .empty .empty) (.node (some ⟨30584,393903,2695535,3686112,(.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf))⟩) (.node (some ⟨24043,395735,2695535,3190824,.leaf⟩) .empty .empty) (.node (some ⟨37125,391636,3190823,3686112,(.split .leaf .leaf)⟩) .empty .empty))) (.node (some ⟨107952,361797,3686111,5667264,(.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf))⟩) (.node (some ⟨69087,379378,3686111,4676688,(.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf))⟩) (.node (some ⟨55820,384760,3686111,4181400,(.split (.split .leaf .leaf) .leaf)⟩) .empty .empty) (.node (some ⟨82355,373460,4181399,4676688,(.split .leaf .leaf)⟩) .empty .empty)) (.node (some ⟨146816,342353,4676687,5667264,(.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) (.split (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf) .leaf))⟩) (.node (some ⟨119988,355893,4676687,5171976,(.split (.split .leaf .leaf) .leaf)⟩) .empty .empty) (.node (some ⟨173645,327994,5171975,5667264,(.split (.split .leaf .leaf) .leaf)⟩) .empty .empty)))))
theorem v6_full : Bank.valid p6 ⟨-1066000186801371010955,2676289284080727414271⟩ b6_full = true := by decide +kernel
#print axioms v6_full
def b7_full : Bank := (.node none (.node (some ⟨2238,397431,-2257344,1704960,(.split (.split .leaf .leaf) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)) .leaf))⟩) .empty .empty) (.node (some ⟨76736,373677,1704959,5667264,(.split (.split .leaf .leaf) (.split .leaf .leaf))⟩) (.node (some ⟨29096,392235,1704959,3686112,(.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf))⟩) .empty .empty) (.node (some ⟨124375,354019,3686111,5667264,(.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf))⟩) (.node (some ⟨82930,372758,3686111,4676688,(.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))⟩) (.node (some ⟨68486,378246,3686111,4181400,.leaf⟩) .empty .empty) (.node (some ⟨97374,366501,4181399,4676688,(.split (.split .leaf .leaf) .leaf)⟩) .empty .empty)) (.node (some ⟨165820,333331,4676687,5667264,(.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf))⟩) (.node (some ⟨137585,347593,4676687,5171976,(.split (.split .leaf .leaf) .leaf)⟩) (.node (some ⟨125783,353343,4676687,4924332,(.split .leaf .leaf)⟩) .empty .empty) (.node (some ⟨149388,341695,4924331,5171976,(.split .leaf .leaf)⟩) .empty .empty)) (.node (some ⟨194056,318237,5171975,5667264,(.split (.split .leaf .leaf) .leaf)⟩) .empty .empty)))))
theorem v7_full : Bank.valid p7 ⟨-1066000186801371010955,2676289284080727414271⟩ b7_full = true := by decide +kernel
#print axioms v7_full
def b10_full : Bank := (.node (some ⟨28374,393446,-2257344,5667264,(.split .leaf (.split .leaf .leaf))⟩) (.node (some ⟨1191,403334,-2257344,1704960,(.split .leaf (.split .leaf (.split .leaf .leaf)))⟩) (.node (some ⟨1031,403421,-2257344,-276191,(.split .leaf (.split .leaf .leaf))⟩) (.node (some ⟨1388,403501,-2257344,-1266767,.leaf⟩) (.node (some ⟨1567,403542,-2257344,-1762055,.leaf⟩) .empty .empty) (.node (some ⟨1209,403479,-1762056,-1266767,.leaf⟩) .empty .empty)) (.node (some ⟨675,403407,-1266768,-276191,.leaf⟩) .empty .empty)) (.node (some ⟨1351,403178,-276192,1704960,.leaf⟩) .empty .empty)) (.node (some ⟨55557,385462,1704959,5667264,(.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf))⟩) (.node (some ⟨16303,400052,1704959,3686112,(.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf))⟩) (.node (some ⟨8470,401776,1704959,2695536,.leaf⟩) .empty .empty) (.node (some ⟨24136,397483,2695535,3686112,(.split .leaf .leaf)⟩) .empty .empty)) (.node (some ⟨94810,368298,3686111,5667264,(.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf (.split .leaf .leaf)) .leaf) .leaf) .leaf))⟩) (.node (some ⟨58583,384688,3686111,4676688,(.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf))⟩) (.node (some ⟨46477,389522,3686111,4181400,(.split .leaf .leaf)⟩) .empty .empty) (.node (some ⟨70688,379414,4181399,4676688,(.split (.split .leaf .leaf) .leaf)⟩) (.node (some ⟨63470,382493,4181399,4429044,.leaf⟩) .empty .empty) (.node (some ⟨77906,376066,4429043,4676688,.leaf⟩) .empty .empty))) (.node (some ⟨131038,350076,4676687,5667264,(.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))⟩) (.node (some ⟨105687,363008,4676687,5171976,(.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) (.split (.split (.split .leaf .leaf) .leaf) .leaf))⟩) .empty .empty) (.node (some ⟨156389,336668,5171975,5667264,(.split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf))⟩) .empty .empty)))))
theorem v10_full : Bank.valid p10 ⟨-1066000186801371010955,2676289284080727414271⟩ b10_full = true := by decide +kernel
#print axioms v10_full
def b11_b330565653800875164958 : Bank := (.node none (.node (some ⟨46793,414084,699999,3183632,(.split .leaf .leaf)⟩) (.node (some ⟨48482,414266,699999,1941816,(.split .leaf .leaf)⟩) (.node (some ⟨50600,414127,699999,1320908,.leaf⟩) .empty .empty) (.node (some ⟨46365,414677,1320907,1941816,.leaf⟩) .empty .empty)) (.node (some ⟨45104,414622,1941815,3183632,.leaf⟩) .empty .empty)) (.node (some ⟨93937,395164,3183631,5667264,(.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) .leaf))⟩) (.node (some ⟨61523,409151,3183631,4425448,(.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))⟩) (.node (some ⟨53313,412014,3183631,3804540,.leaf⟩) .empty .empty) (.node (some ⟨69732,405904,3804539,4425448,(.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split .leaf .leaf))⟩) .empty .empty)) (.node (some ⟨126351,379377,4425447,5667264,(.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf))⟩) (.node (some ⟨100127,392300,4425447,5046356,(.split (.split .leaf (.split .leaf .leaf)) .leaf)⟩) (.node (some ⟨90251,396744,4425447,4735902,.leaf⟩) .empty .empty) (.node (some ⟨110003,387481,4735901,5046356,(.split .leaf .leaf)⟩) .empty .empty)) (.node (some ⟨152576,365600,5046355,5667264,(.split (.split .leaf (.split .leaf .leaf)) .leaf)⟩) (.node (some ⟨135813,374485,5046355,5356810,(.split (.split .leaf .leaf) .leaf)⟩) .empty .empty) (.node (some ⟨169339,356380,5356809,5667264,(.split .leaf .leaf)⟩) .empty .empty)))))
theorem v11_b330565653800875164958 : Bank.valid p11 ⟨330565653800875164958,2676289284080727414271⟩ b11_b330565653800875164958 = true := by decide +kernel
#print axioms v11_b330565653800875164958
def b13_full : Bank := (.node none (.node (some ⟨59400,407782,-2257344,1704960,(.split .leaf .leaf)⟩) (.node (some ⟨65058,409358,-2257344,-276191,(.split .leaf .leaf)⟩) (.node (some ⟨67835,409990,-2257344,-1266767,(.split .leaf .leaf)⟩) (.node (some ⟨69045,410264,-2257344,-1762055,.leaf⟩) .empty .empty) (.node (some ⟨66625,409837,-1762056,-1266767,.leaf⟩) .empty .empty)) (.node (some ⟨62280,409281,-1266768,-276191,.leaf⟩) .empty .empty)) (.node (some ⟨53741,408747,-276192,1704960,.leaf⟩) .empty .empty)) (.node none (.node (some ⟨55779,407392,1704959,3686112,.leaf⟩) .empty .empty) (.node (some ⟨124430,379908,3686111,5667264,(.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf))⟩) (.node (some ⟨89927,395533,3686111,4676688,(.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))⟩) .empty .empty) (.node (some ⟨158934,362537,4676687,5667264,(.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))⟩) (.node (some ⟨134193,375107,4676687,5171976,(.split (.split .leaf .leaf) .leaf)⟩) .empty .empty) (.node (some ⟨183675,349365,5171975,5667264,(.split (.split .leaf .leaf) .leaf)⟩) .empty .empty)))))
theorem v13_full : Bank.valid p13 ⟨-1066000186801371010955,2676289284080727414271⟩ b13_full = true := by decide +kernel
#print axioms v13_full
def pr0 : Price := ⟨-21961,79763,79763,-120924,0,0,1326797,false⟩
private theorem packetGlueMesh963bRRRXbP0x {q : Price} {X Y Z : I} {a b c : Bank} {s t : Trace}
    (hs : Polar.replay q (lo X) Y Z (Bank.l a) b c s = true)
    (ht : Polar.replay q (hi X) Y Z (Bank.r a) b c t = true) :
    Polar.replay q X Y Z a b c (.x s t) = true := by
  rw [Polar.replay,Bool.and_eq_true]
  exact ⟨hs,ht⟩
private theorem packetGlueMesh963bRRRXbP0y {q : Price} {X Y Z : I} {a b c : Bank} {s t : Trace}
    (hs : Polar.replay q X (lo Y) Z a (Bank.l b) c s = true)
    (ht : Polar.replay q X (hi Y) Z a (Bank.r b) c t = true) :
    Polar.replay q X Y Z a b c (.y s t) = true := by
  rw [Polar.replay,Bool.and_eq_true]
  exact ⟨hs,ht⟩
private theorem packetGlueMesh963bRRRXbP0z {q : Price} {X Y Z : I} {a b c : Bank} {s t : Trace}
    (hs : Polar.replay q X Y (lo Z) a b (Bank.l c) s = true)
    (ht : Polar.replay q X Y (hi Z) a b (Bank.r c) t = true) :
    Polar.replay q X Y Z a b c (.z s t) = true := by
  rw [Polar.replay,Bool.and_eq_true]
  exact ⟨hs,ht⟩
def packetMesh963bRRRXbP0F0_0 : Trace := (.z (.y (.pay 0 1038920626231321947014 805144548639678201658 805144548639678201658 359887 448160 448160) (.x (.pay 0 (-13539780285024531971) 2189052001996470736221 805144548639678201658 436402 540318 462934) (.pay 0 1038920626231321947014 1628212919316281817675 805144548639678201658 365849 497074 438918))) (.y (.x (.pay 0 (-13539780285024531971) 805144548639678201658 2189052001996470736221 436402 462934 540318) (.pay 0 1038920626231321947014 805144548639678201658 1628212919316281817675 365849 438918 497074)) (.x (.z (.y (.pay 0 (-13539780285024531971) 1740716916360202807964 1740716916360202807964 454047 518987 518987) (.pay 0 (-316651088228030431361) 2381302428699581824407 1740716916360202807964 495804 570873 539168)) (.y (.pay 0 (-316651088228030431361) 1740716916360202807964 2381302428699581824407 495804 539168 570873) (.x (.z (.y (.pay 0 (-740261898260867849197) 2208503100220465111117 2208503100220465111117 543192 586980 586980) (.x (.pay (-45542) (-934442399267715479612) 2568390699819466931700 2208503100220465111117 583655 628038 614813) (.pay 0 (-711633709780817483861) 2536727657909576432830 2208503100220465111117 561027 613358 600016))) (.y (.x (.pay (-45542) (-934442399267715479612) 2208503100220465111117 2568390699819466931700 583655 614813 628038) (.pay 0 (-711633709780817483861) 2208503100220465111117 2536727657909576432830 561027 600016 613358)) (.x (.z (.y (.pay (-62672) (-934440982104569038294) 2442396192150596262694 2442396192150596262694 592238 629566 629566) (.pay (-177659) (-802885085172284391209) 2572715861392793302637 2433688306382169819212 589520 633638 628501)) (.y (.pay (-177659) (-802885085172284391209) 2433688306382169819212 2572715861392793302637 589520 628501 633638) (.pay (-648417) (-802885085172284391209) 2442396192150596262694 2442396192150596262694 579575 621539 621539))) (.z (.y (.pay 0 (-782651598874963858323) 2442396192150596262694 2442396192150596262694 577668 620354 620354) (.pay (-15365) (-802883336863940997242) 2621771297388685443367 2442396192150596262694 594588 639107 632583)) (.y (.pay (-15365) (-802883336863940997242) 2442396192150596262694 2621771297388685443367 594588 632583 639107) (.x (.z (.y (.pay (-86301) (-737104312140854500239) 2559342738115661838482 2559342738115661838482 592770 635997 635997) (.pay (-107652) (-737105377500429162841) 2631557336374851470323 2559342738115661838482 599504 643483 640868)) (.y (.pay (-107652) (-737105377500429162841) 2559342738115661838482 2631557336374851470323 599504 640868 643483) (.pay (-132184) (-737105128484044214582) 2642715771675210081497 2642715771675210081497 608952 650683 650683))) (.z (.pay 0 (-671327534357741081336) 2676289284080727414271 2559342738115661838482 596883 643761 639436) (.y (.pay 0 (-671327534357741081336) 2559342738115661838482 2676289284080727414271 596883 639436 643761) (.pay (-112738) (-605547963034300182737) 2625757290693225937639 2625757290693225937639 591502 638506 638506))))))))) (.z (.pay 0 (-198002819025390991371) 2490420254587693730750 2208503100220465111117 515160 586869 572996) (.y (.pay 0 (-237131780941780123699) 2208503100220465111117 2416358130509460786840 514306 572351 582511) (.z (.pay 0 (-376711294535032703969) 2526505579707403614016 2438146598604966245420 546625 605998 602043) (.y (.pay 0 (-439351389132789029861) 2442396192150596262694 2544861845948437095324 553792 606523 610982) (.pay 0 (-539769983543197771463) 2603401377039000652529 2603401377039000652529 580737 630611 630611)))))))) (.z (.y (.x (.pay 0 512690422973148707521 1740716916360202807964 1740716916360202807964 420061 507075 507075) (.pay 0 1038920626231321947014 1740716916360202807964 1740716916360202807964 386214 496352 496352)) (.z (.pay 0 1038920626231321947014 1740716916360202807964 1272930732499940504811 376339 499731 466656) (.y (.pay 0 1038920626231321947014 2066592322971551956985 1740716916360202807964 393354 517700 494535) (.pay 0 1038920626231321947014 2208503100220465111117 1740716916360202807964 396577 527224 493898)))) (.y (.y (.pay 0 1038920626231321947014 1272930732499940504811 1740716916360202807964 376339 466656 499731) (.z (.pay 0 1038920626231321947014 1740716916360202807964 2066592322971551956985 393354 494535 517700) (.pay 0 1038920626231321947014 1740716916360202807964 2208503100220465111117 396577 493898 527224))) (.x (.z (.y (.pay 0 512690422973148707521 2208503100220465111117 2208503100220465111117 448857 541365 541365) (.pay 0 466671351105397075893 2210729761556387248882 2208503100220465111117 452249 542926 542791)) (.y (.pay 0 466671351105397075893 2208503100220465111117 2210729761556387248882 452249 542791 542926) (.x (.pay 0 105197432968568157774 2434325391666578569909 2434325391666578569909 500367 576659 576659) (.pay 0 404892358979030861684 2330172255972640131642 2330172255972640131642 466837 555308 555308)))) (.z (.y (.z (.pay 0 1038920626231321947014 2113465042925082342432 1974610008290333959540 401167 520008 510132) (.pay 0 1038920626231321947014 2181996008143609854262 2093919532743132890388 406788 524501 518233)) (.y (.pay 0 1038920626231321947014 2208503100220465111117 2208503100220465111117 411344 526285 526285) (.pay 0 1038920626231321947014 2442396192150596262694 2208503100220465111117 419357 543168 526519))) (.y (.z (.pay 0 1038920626231321947014 2208503100220465111117 2208503100220465111117 411344 526285 526285) (.pay 0 1038920626231321947014 2208503100220465111117 2442396192150596262694 419357 526519 543168)) (.z (.y (.pay 0 1038920626231321947014 2208503100220465111117 2208503100220465111117 411344 526285 526285) (.pay 0 947490948528731425794 2442396192150596262694 2268902367729446257276 428499 545946 533918)) (.pay 0 836650008467702258496 2218300663282219072493 2442396192150596262694 434628 533810 548879))))))))))
private theorem okpacketMesh963bRRRXbP0F0_0 : Polar.replay pr0 ⟨-1066000186801371010955,1038920626231321947014⟩ ⟨-1066000186801371010955,2676289284080727414271⟩ ⟨-1066000186801371010955,2676289284080727414271⟩ b5_rim b1_full b1_full packetMesh963bRRRXbP0F0_0 = true := by decide +kernel
def tr0 : Trace := packetMesh963bRRRXbP0F0_0
theorem pass0 : Polar.replay pr0 ⟨-1066000186801371010955,1038920626231321947014⟩ ⟨-1066000186801371010955,2676289284080727414271⟩ ⟨-1066000186801371010955,2676289284080727414271⟩ b5_rim b1_full b1_full tr0 = true := by
  exact okpacketMesh963bRRRXbP0F0_0
#print axioms pass0
def pr1 : Price := ⟨79763,79763,137682,-3474,-3474,120924,1625178,false⟩
def packetMesh963bRRRXbP0F1_0 : Trace := (.x (.pay 0 805144548639678201658 805144548639678201658 1038920626231321947014 448160 448160 463663) (.z (.y (.pay 0 2676289284080727414271 (-240170214781659419739) (-73265350809071252693) 569728 398384 416015) (.z (.pay 0 2586718562340015824421 805144548639678201658 (-662641426550531028957) 575899 491267 336425) (.pay 0 2546258590772566635212 805144548639678201658 (-109784545061697411835) 564870 469221 375274))) (.y (.x (.pay 0 1740716916360202807964 (-190866343025535018863) 1038920626231321947014 516031 376542 478799) (.z (.pay 0 2374284361449434191351 (-539975523521119037696) 512690422973148707521 555643 359903 462787) (.x (.pay 0 2208503100220465111117 (-588779918549823229087) 1038920626231321947014 552536 341760 496427) (.y (.pay 0 2301018482659107330861 (-1056377447589512475313) 1038920626231321947014 568936 307197 515815) (.pay 0 2208503100220465111117 (-488921569352342955925) 1038920626231321947014 550696 348403 493111))))) (.x (.pay 0 1740716916360202807964 805144548639678201658 987538432150711826343 504265 438761 453817) (.x (.pay 0 2081685795425353789502 727284912357235591594 900841084083011744883 526613 432599 448210) (.z (.pay 0 2208503100220465111117 555870441774257359458 457834261896451337558 537559 433364 424294) (.pay 0 2208503100220465111117 302517011095612221130 944473879697335979295 538614 402852 462627)))))))
def packetMesh963bRRRXbP0F1_1 : Trace := (.z (.x (.pay 0 (-240170214781659419739) 2676289284080727414271 (-73265350809071252693) 398384 569728 416015) (.z (.pay 0 805144548639678201658 2586718562340015824421 (-662641426550531028957) 491267 575899 336425) (.pay 0 805144548639678201658 2546258590772566635212 (-109784545061697411835) 469221 564870 375274))) (.y (.x (.pay 0 (-190866343025535018863) 1740716916360202807964 1038920626231321947014 376542 516031 478799) (.pay 0 805144548639678201658 1740716916360202807964 987538432150711826343 438761 504265 453817)) (.x (.z (.pay 0 (-539975523521119037696) 2374284361449434191351 512690422973148707521 359903 555643 462787) (.y (.pay 0 (-588779918549823229087) 2208503100220465111117 1038920626231321947014 341760 552536 496427) (.x (.pay 0 (-1056377447589512475313) 2301018482659107330861 1038920626231321947014 307197 568936 515815) (.pay 0 (-488921569352342955925) 2208503100220465111117 1038920626231321947014 348403 550696 493111)))) (.y (.pay 0 727284912357235591594 2081685795425353789502 900841084083011744883 432599 526613 448210) (.z (.pay 0 555870441774257359458 2208503100220465111117 457834261896451337558 433364 537559 424294) (.pay 0 302517011095612221130 2208503100220465111117 944473879697335979295 402852 538614 462627))))))
def packetMesh963bRRRXbP0F1_2 : Trace := (.y (.x (.y (.pay 0 1740716916360202807964 1272930732499940504811 (-259520981941768486916) 519299 495018 366358) (.x (.pay 0 1272930732499940504811 1740716916360202807964 (-278685480657547332957) 495483 519651 365151) (.z (.pay 0 1740716916360202807964 1740716916360202807964 (-761348875409025547020) 539021 539021 319770) (.pay 0 1740716916360202807964 1740716916360202807964 (-171860408283253491612) 522875 522875 359163)))) (.z (.x (.y (.pay 0 2022387349458740988390 1272930732499940504811 (-749731630087610949188) 547656 513485 327743) (.x (.pay 0 1889595412524363638242 1740716916360202807964 (-820960464649568252837) 551189 544668 310387) (.pay 0 1974610008290333959540 1740716916360202807964 (-850008401065527297787) 558160 548053 305130))) (.y (.pay 0 2208503100220465111117 1272930732499940504811 (-796193773404550029405) 561492 519620 319109) (.z (.pay 0 2208503100220465111117 1608902176166418892643 (-974224454963219662315) 575508 550693 292348) (.pay 0 2208503100220465111117 1546304382081644158294 (-695379378691895070055) 565068 535105 315329)))) (.x (.y (.pay 0 1926126204456567272519 1272930732499940504811 (-156898574637874186869) 529194 494468 368899) (.z (.pay 0 1740716916360202807964 1724049075030392277433 (-395030772667577203537) 528370 527544 344952) (.pay 0 1740716916360202807964 1672839828960678368173 (-117413078267429113975) 520715 517098 364648))) (.y (.pay 0 2208503100220465111117 1272930732499940504811 (-209415537915201429307) 548594 499587 358937) (.pay 0 2208503100220465111117 1458889621259065408079 (-275381324501647038494) 552539 514245 347909))))) (.x (.z (.y (.x (.pay 0 1272930732499940504811 2022387349458740988390 (-749731630087610949188) 513485 547656 327743) (.y (.pay 0 1740716916360202807964 1889595412524363638242 (-820960464649568252837) 544668 551189 310387) (.pay 0 1740716916360202807964 1974610008290333959540 (-850008401065527297787) 548053 558160 305130))) (.x (.pay 0 1272930732499940504811 2208503100220465111117 (-796193773404550029405) 519620 561492 319109) (.z (.pay 0 1608902176166418892643 2208503100220465111117 (-974224454963219662315) 550693 575508 292348) (.pay 0 1546304382081644158294 2208503100220465111117 (-695379378691895070055) 535105 565068 315329)))) (.y (.x (.pay 0 1272930732499940504811 1926126204456567272519 (-156898574637874186869) 494468 529194 368899) (.z (.pay 0 1724049075030392277433 1740716916360202807964 (-395030772667577203537) 527544 528370 344952) (.pay 0 1672839828960678368173 1740716916360202807964 (-117413078267429113975) 517098 520715 364648))) (.x (.pay 0 1272930732499940504811 2208503100220465111117 (-209415537915201429307) 499587 548594 358937) (.pay 0 1458889621259065408079 2208503100220465111117 (-275381324501647038494) 514245 552539 347909)))) (.z (.y (.x (.z (.y (.pay 0 1740716916360202807964 1804072800472744156593 (-996186464092471310531) 548204 550854 301182) (.pay 0 1740716916360202807964 1974610008290333959540 (-1008507981113841107581) 553902 563536 293673)) (.pay 0 1740716916360202807964 1740716916360202807964 (-703366502852800463171) 537296 537296 323726)) (.z (.pay 0 2208503100220465111117 1740716916360202807964 (-987113438285928361791) 580210 561169 285230) (.pay 0 2208503100220465111117 1740716916360202807964 (-712860423984039899424) 570601 549838 305749))) (.x (.z (.pay 0 1740716916360202807964 2208503100220465111117 (-987113438285928361791) 561169 580210 285230) (.pay 0 1740716916360202807964 2208503100220465111117 (-712860423984039899424) 549838 570601 305749)) (.pay 0 2208503100220465111117 2208503100220465111117 (-832981163690052120369) 591230 591230 272785))) (.y (.x (.z (.pay 0 1740716916360202807964 1740716916360202807964 (-425580350123270007054) 529469 529469 342410) (.pay 0 1740716916360202807964 1740716916360202807964 (-149901796712922730697) 522326 522326 360602)) (.pay 0 2208503100220465111117 1740716916360202807964 (-309571719429998549068) 558280 534924 334759)) (.x (.pay 0 1740716916360202807964 2208503100220465111117 (-309571719429998549068) 534924 558280 334759) (.pay 0 2208503100220465111117 2208503100220465111117 (-306834181233319662100) 569069 569069 314363))))))
def packetMesh963bRRRXbP0F1_3 : Trace := (.y (.x (.z (.y (.pay 0 1740716916360202807964 1272930732499940504811 459515850189894173680 507539 478714 411174) (.x (.pay 0 1272930732499940504811 1740716916360202807964 478588642785377681293 478306 507261 412357) (.pay 0 1740716916360202807964 1740716916360202807964 374088300869260441572 510079 510079 394575))) (.y (.x (.pay 0 1272930732499940504811 1272930732499940504811 1022413091121858431302 471170 471170 452603) (.pay 0 1740716916360202807964 1272930732499940504811 915749858695020234528 501285 469171 439517)) (.x (.pay 0 1272930732499940504811 1740716916360202807964 915749858695020234528 469171 501285 439517) (.z (.pay 0 1740716916360202807964 1740716916360202807964 693457354768363866899 503279 503279 415104) (.pay 0 1694183633762416340332 1694183633762416340332 915532112749996281717 496008 496008 431400))))) (.z (.x (.y (.pay 0 1817140186250251865774 1272930732499940504811 393208015569080521525 513275 480243 405741) (.z (.pay 0 1740716916360202807964 1603707647915557335113 152471553767204802659 514084 506268 383872) (.pay 0 1740716916360202807964 1536413930309919714664 412051444687915155763 508645 496224 402030))) (.y (.pay 0 2208503100220465111117 1142324011463999435637 342373297570154798781 538596 474212 399353) (.pay 0 2208503100220465111117 1314758687470399835308 268087345704341718668 540404 487647 389072))) (.x (.y (.pay 0 1745503618678602294518 1259153864469832370694 845379090137571119631 502569 469732 435360) (.x (.pay 0 1740716916360202807964 1507911085050091858974 763864071126433931358 502420 487014 424890) (.pay 0 1974610008290333959540 1324632365286643475448 734851089703540218164 518214 475334 423301))) (.y (.pay 0 2208503100220465111117 1010143094254639079617 808756713115900072487 533509 452216 433424) (.pay 0 2208503100220465111117 1272930732499940504811 734023742745371934317 533424 471390 420824))))) (.x (.z (.y (.x (.pay 0 1272930732499940504811 1817140186250251865774 393208015569080521525 480243 513275 405741) (.z (.pay 0 1603707647915557335113 1740716916360202807964 152471553767204802659 506268 514084 383872) (.pay 0 1536413930309919714664 1740716916360202807964 412051444687915155763 496224 508645 402030))) (.x (.pay 0 1142324011463999435637 2208503100220465111117 342373297570154798781 474212 538596 399353) (.pay 0 1314758687470399835308 2208503100220465111117 268087345704341718668 487647 540404 389072))) (.y (.x (.pay 0 1259153864469832370694 1745503618678602294518 845379090137571119631 469732 502569 435360) (.y (.pay 0 1507911085050091858974 1740716916360202807964 763864071126433931358 487014 502420 424890) (.pay 0 1324632365286643475448 1974610008290333959540 734851089703540218164 475334 518214 423301))) (.x (.pay 0 1010143094254639079617 2208503100220465111117 808756713115900072487 452216 533509 433424) (.pay 0 1272930732499940504811 2208503100220465111117 734023742745371934317 471390 533424 420824)))) (.y (.z (.x (.y (.pay 0 1740716916360202807964 1740716916360202807964 253718264078737718113 512761 512761 386817) (.pay 0 1740716916360202807964 1974610008290333959540 227465178230482760666 515110 528649 378793)) (.pay 0 2208503100220465111117 1740716916360202807964 225906202925227337990 544420 517415 371885)) (.x (.y (.z (.pay 0 1740716916360202807964 1740716916360202807964 625911648836808562584 504682 504682 410764) (.pay 0 1740716916360202807964 1740716916360202807964 845243198395594310889 500186 500186 424860)) (.pay 0 1740716916360202807964 1974610008290333959540 677925813615531271312 503628 518795 408492)) (.pay 0 2208503100220465111117 1740716916360202807964 694511267816851663173 534037 503538 403696))) (.x (.z (.pay 0 1740716916360202807964 2208503100220465111117 225906202925227337990 517415 544420 371885) (.pay 0 1740716916360202807964 2208503100220465111117 694511267816851663173 503538 534037 403696)) (.pay 0 2208503100220465111117 2208503100220465111117 443626749668637122466 543473 543473 369731)))))
private theorem okpacketMesh963bRRRXbP0F1_0 : Polar.replay pr1 ⟨-1066000186801371010955,2676289284080727414271⟩ (lo ⟨-1066000186801371010955,2676289284080727414271⟩) ⟨-1066000186801371010955,1038920626231321947014⟩ b6_full (Bank.l b6_full) b5_rim packetMesh963bRRRXbP0F1_0 = true := by decide +kernel
private theorem okpacketMesh963bRRRXbP0F1_1 : Polar.replay pr1 (lo ⟨-1066000186801371010955,2676289284080727414271⟩) (hi ⟨-1066000186801371010955,2676289284080727414271⟩) ⟨-1066000186801371010955,1038920626231321947014⟩ (Bank.l b6_full) (Bank.r b6_full) b5_rim packetMesh963bRRRXbP0F1_1 = true := by decide +kernel
private theorem okpacketMesh963bRRRXbP0F1_2 : Polar.replay pr1 (hi ⟨-1066000186801371010955,2676289284080727414271⟩) (hi ⟨-1066000186801371010955,2676289284080727414271⟩) (lo ⟨-1066000186801371010955,1038920626231321947014⟩) (Bank.r b6_full) (Bank.r b6_full) (Bank.l b5_rim) packetMesh963bRRRXbP0F1_2 = true := by decide +kernel
private theorem okpacketMesh963bRRRXbP0F1_3 : Polar.replay pr1 (hi ⟨-1066000186801371010955,2676289284080727414271⟩) (hi ⟨-1066000186801371010955,2676289284080727414271⟩) (hi ⟨-1066000186801371010955,1038920626231321947014⟩) (Bank.r b6_full) (Bank.r b6_full) (Bank.r b5_rim) packetMesh963bRRRXbP0F1_3 = true := by decide +kernel
def tr1 : Trace := (.y packetMesh963bRRRXbP0F1_0 (.x packetMesh963bRRRXbP0F1_1 (.z packetMesh963bRRRXbP0F1_2 packetMesh963bRRRXbP0F1_3)))
theorem pass1 : Polar.replay pr1 ⟨-1066000186801371010955,2676289284080727414271⟩ ⟨-1066000186801371010955,2676289284080727414271⟩ ⟨-1066000186801371010955,1038920626231321947014⟩ b6_full b6_full b5_rim tr1 = true := by
  exact (packetGlueMesh963bRRRXbP0y okpacketMesh963bRRRXbP0F1_0 (packetGlueMesh963bRRRXbP0x okpacketMesh963bRRRXbP0F1_1 (packetGlueMesh963bRRRXbP0z okpacketMesh963bRRRXbP0F1_2 okpacketMesh963bRRRXbP0F1_3)))
#print axioms pass1
def pr2 : Price := ⟨79854,137591,111383,-65377,0,3474,1614860,false⟩
def packetMesh963bRRRXbP0F2_0 : Trace := (.y (.pay 0 2676289284080727414271 805144548639678201658 750311966826168266807 565917 437745 431899) (.x (.pay 0 805144548639678201658 2676289284080727414271 805144548639678201658 435661 565619 435661) (.z (.x (.pay 0 1740716916360202807964 2676289284080727414271 (-319848651771358435990) 547559 593145 314901) (.y (.x (.pay 0 2208503100220465111117 1740716916360202807964 (-327982478436036886786) 558803 535567 333458) (.pay 0 2676289284080727414271 1740716916360202807964 (-583387226282728245052) 602037 560217 294075)) (.y (.x (.pay 0 2208503100220465111117 2208503100220465111117 (-563558908251427369462) 579320 579320 294473) (.z (.x (.pay (-34498) 2442396192150596262694 2208503100220465111117 (-832105523387122832204) 611084 601882 258279) (.z (.pay (-105196) 2612917027993992031920 2208503100220465111117 (-832107094871239859379) 626540 611131 246096) (.pay 0 2676289284080727414271 2208503100220465111117 (-832107094871239859379) 632536 614959 241148))) (.pay 0 2676289284080727414271 2208503100220465111117 (-428510310064041903993) 612131 591336 277973))) (.x (.z (.pay 0 2208503100220465111117 2437815512922939759655 (-982220633146538453807) 610107 618588 245155) (.pay 0 2208503100220465111117 2278651872528418997797 (-357540472252978137645) 573106 576440 306959)) (.z (.x (.z (.y (.pay (-189938) 2442396073601531098995 2251676261659194418229 (-832107094871239859379) 613155 605709 255322) (.pay (-291082) 2325449085996297375443 2442396192150596262694 (-832107094871239859379) 612368 616870 250077)) (.pay 0 2442396192150596262694 2389503363861899777543 (-832107094871239859379) 620294 618284 245308)) (.y (.z (.y (.pay (-154310) 2559342099709404772219 2256273217580314698976 (-832107094871239859379) 624040 612481 246539) (.pay (-156094) 2559342729673958751962 2339124512599193169408 (-832107094871239859379) 628551 620306 240103)) (.y (.pay 0 2676289284080727414271 2325449646185530686905 (-832107094871239859379) 639211 626413 231451) (.pay (-30051) 2676288419459765861159 2381057240249188719551 (-832107094871239859379) 642650 632050 226542))) (.z .cut (.pay (-42984) 2647586127325117163088 2442396192150596262694 (-832105153004036043248) 643663 636368 223591)))) (.y (.pay 0 2676289284080727414271 2347199874181824753458 (-530214553189043823788) 623241 609530 258781) (.pay 0 2676289284080727414271 2442396192150596262694 (-588519968965537719849) 631438 622135 245567))))))) (.x (.pay 0 1740716916360202807964 2676289284080727414271 805144548639678201658 501332 564471 398625) (.y (.pay 0 2676289284080727414271 1740716916360202807964 748536132125988979327 565634 503470 394515) (.y (.z (.pay 0 2676289284080727414271 2208503100220465111117 231126595654871733100 585750 559633 332799) (.pay 0 2676289284080727414271 2208503100220465111117 776682387638805264666 568158 537306 375457)) (.x (.pay 0 2208503100220465111117 2208503100220465111117 676430466398198280405 536498 536498 386412) (.z (.pay 0 2528643298801783512528 2208503100220465111117 75097039410084028613 579632 562475 328004) (.pay 0 2334402384824104401126 2208503100220465111117 669234839806557982069 545780 537691 381182)))))))))
def packetMesh963bRRRXbP0F2_1 : Trace := (.x (.pay 0 805144548639678201658 805144548639678201658 2676289284080727414271 435661 435661 565619) (.z (.pay 0 2676289284080727414271 805144548639678201658 1740716916360202807964 564471 398625 501332) (.pay 0 2649558603871634992931 743485120685308605354 2329787798723306714302 568461 368116 547663)))
def packetMesh963bRRRXbP0F2_2 : Trace := (.z (.y (.pay 0 805144548639678201658 1740716916360202807964 1740716916360202807964 422281 500995 500995) (.pay 0 249420895282562814914 2564957765558826713927 1740716916360202807964 361972 568902 521202)) (.y (.pay 0 151083451700086089920 1740716916360202807964 2472160361134161989596 358122 523435 564675) (.x (.z (.y (.pay 0 (-589097959568084706615) 2208503100220465111117 2208503100220465111117 292457 580394 580394) (.pay 0 (-830259795336683921679) 2635971096638788069871 2208503100220465111117 244499 628602 612382)) (.y (.pay 0 (-855048987569980076158) 2208503100220465111117 2612310666837811666592 243992 612510 627741) (.x (.z (.pay (-100604) (-832105635501249420655) 2621339575906103015032 2442396192150596262694 226014 640951 634538) (.x (.pay (-268200) (-832107094871239859379) 2513747968988348104301 2567284279433278868187 224460 638185 640094) (.pay (-115292) (-715159980219632553089) 2611132953508063450027 2598777302343887433679 224540 642540 642090))) (.pay 0 (-550283003402824433612) 2659701004894410441396 2631726616368783443043 234016 638778 637695)))) (.z (.pay 0 652410409001297238022 2527368829717961458365 2208503100220465111117 372255 560548 540222) (.pay 0 355062454154457033978 2556112522056801317686 2409733365267074915403 337932 576048 567607)))))
def packetMesh963bRRRXbP0F2_3 : Trace := (.z (.y (.x (.pay 0 1740716916360202807964 1740716916360202807964 1740716916360202807964 483262 483262 483262) (.x (.pay 0 2208503100220465111117 1740716916360202807964 1740716916360202807964 515083 474989 474989) (.z (.pay 0 2250558793142955459148 1740716916360202807964 1272930732499940504811 525801 487172 441957) (.pay 0 2208503100220465111117 1740716916360202807964 1635432320296585234806 516769 477801 467689)))) (.x (.y (.pay 0 1740716916360202807964 2208503100220465111117 1740716916360202807964 474989 515083 474989) (.pay 0 1740716916360202807964 2208503100220465111117 1740716916360202807964 474989 515083 474989)) (.y (.x (.z (.pay 0 2208503100220465111117 2208503100220465111117 1272930732499940504811 520033 520033 428846) (.y (.pay 0 2208503100220465111117 1974610008290333959540 1740716916360202807964 511499 491399 468724) (.pay 0 2208503100220465111117 2148195884237519480894 1740716916360202807964 508983 503785 464029))) (.z (.pay 0 2208503100220465111117 2201300321175124818002 1249107820377242540809 520689 520146 427375) (.x (.z (.pay 0 2208503100220465111117 2208503100220465111117 1506823824430071656387 513998 513998 445545) (.pay 0 2208503100220465111117 2208503100220465111117 1657439726435107671301 510207 510207 456368)) (.pay 0 2442396192150596262694 2153060345484153241725 1521869562071154500022 531053 507475 441595)))) (.x (.z (.pay 0 2208503100220465111117 2208503100220465111117 1272930732499940504811 520033 520033 428846) (.y (.pay 0 2208503100220465111117 2208503100220465111117 1732213494138736610047 508348 508348 461768) (.pay 0 2208503100220465111117 2442396192150596262694 1706311304103339711207 506029 526122 453341))) (.z (.y (.pay 0 2208503100220465111117 2208503100220465111117 1209499997479309258417 521704 521704 424331) (.pay 0 2208503100220465111117 2442396192150596262694 1170854436122245958120 522341 539618 413876)) (.y (.x (.pay 0 2208503100220465111117 2208503100220465111117 1610844947281500338183 511372 511372 453012) (.pay 0 2442396192150596262694 2208503100220465111117 1471163073679913889747 531883 513088 435946)) (.pay 0 2208503100220465111117 2442396192150596262694 1517447601014158855316 511688 530730 439359))))))) (.y (.x (.z (.pay 0 1740716916360202807964 1740716916360202807964 2051445149770717789521 477742 477742 504246) (.pay 0 1740716916360202807964 1740716916360202807964 2208503100220465111117 474989 474989 515083)) (.z (.x (.pay 0 2208503100220465111117 1740716916360202807964 1827539353033087613102 513727 472669 481048) (.pay 0 2208503100220465111117 1740716916360202807964 1740716916360202807964 515083 474989 474989)) (.pay 0 1762238037920504708926 1740716916360202807964 2208503100220465111117 476488 474414 514744))) (.x (.z (.y (.pay 0 1740716916360202807964 2208503100220465111117 2041537425876528421178 466920 510514 496151) (.x (.pay 0 1272930732499940504811 2208503100220465111117 2151190182325344909306 430620 520310 515966) (.pay 0 1740716916360202807964 2208503100220465111117 1981339671876524257164 468543 511399 491876))) (.y (.pay 0 1740716916360202807964 2208503100220465111117 2208503100220465111117 462384 508138 508138) (.pay 0 1531685339253919177098 2208503100220465111117 2208503100220465111117 447327 513368 513368))) (.z (.y (.x (.z (.y (.pay 0 2208503100220465111117 1974610008290333959540 1844880253756006238420 509419 488728 476123) (.pay 0 2208503100220465111117 2143263575260139306272 1838532955635562134686 506774 500995 471218)) (.pay 0 2203268261433800637127 2208503100220465111117 1974610008290333959540 502029 502512 479571)) (.x (.z (.pay 0 2208503100220465111117 2204342098457379404631 1740716916360202807964 508195 507836 462498) (.pay 0 2208503100220465111117 2174507943126010889942 1974610008290333959540 503053 499920 480307)) (.pay 0 2442396192150596262694 2092131863449738586810 1740716916360202807964 526745 496395 459695))) (.x (.y (.z (.pay 0 2208503100220465111117 2208503100220465111117 1834706396906820341719 505823 505823 469207) (.pay 0 2087246959484608339747 2208503100220465111117 1974610008290333959540 493555 504708 482537)) (.pay 0 2039528866669833862390 2442396192150596262694 1796327659641112286872 490848 526294 465472)) (.y (.x (.pay 0 2208503100220465111117 2208503100220465111117 1740716916360202807964 508138 508138 462384) (.pay 0 2442396192150596262694 2208503100220465111117 1740716916360202807964 525299 505006 455899)) (.pay 0 2208503100220465111117 2442396192150596262694 1740716916360202807964 505006 525299 455899)))) (.y (.x (.pay 0 1971512476814846838900 2156322354111360544878 2208503100220465111117 480545 498665 503468) (.z (.pay 0 2208503100220465111117 2084881147245667901954 2208503100220465111117 499752 487575 499752) (.pay 0 2208503100220465111117 2074885989265317132326 2442396192150596262694 495151 481014 517534))) (.x (.z (.pay 0 1873148669076697175201 2208503100220465111117 2208503100220465111117 472008 504882 504882) (.pay 0 1754263927846127314680 2208503100220465111117 2442396192150596262694 456908 504603 524976)) (.z (.pay 0 2208503100220465111117 2208503100220465111117 2208503100220465111117 496789 496789 496789) (.pay 0 2208503100220465111117 2208503100220465111117 2442396192150596262694 491228 491228 514537))))))))
private theorem okpacketMesh963bRRRXbP0F2_0 : Polar.replay pr2 ⟨-1066000186801371010955,2676289284080727414271⟩ ⟨-1066000186801371010955,2676289284080727414271⟩ (lo ⟨-1066000186801371010955,2676289284080727414271⟩) b10_full b7_full (Bank.l b6_full) packetMesh963bRRRXbP0F2_0 = true := by decide +kernel
private theorem okpacketMesh963bRRRXbP0F2_1 : Polar.replay pr2 ⟨-1066000186801371010955,2676289284080727414271⟩ (lo ⟨-1066000186801371010955,2676289284080727414271⟩) (hi ⟨-1066000186801371010955,2676289284080727414271⟩) b10_full (Bank.l b7_full) (Bank.r b6_full) packetMesh963bRRRXbP0F2_1 = true := by decide +kernel
private theorem okpacketMesh963bRRRXbP0F2_2 : Polar.replay pr2 (lo ⟨-1066000186801371010955,2676289284080727414271⟩) (hi ⟨-1066000186801371010955,2676289284080727414271⟩) (hi ⟨-1066000186801371010955,2676289284080727414271⟩) (Bank.l b10_full) (Bank.r b7_full) (Bank.r b6_full) packetMesh963bRRRXbP0F2_2 = true := by decide +kernel
private theorem okpacketMesh963bRRRXbP0F2_3 : Polar.replay pr2 (hi ⟨-1066000186801371010955,2676289284080727414271⟩) (hi ⟨-1066000186801371010955,2676289284080727414271⟩) (hi ⟨-1066000186801371010955,2676289284080727414271⟩) (Bank.r b10_full) (Bank.r b7_full) (Bank.r b6_full) packetMesh963bRRRXbP0F2_3 = true := by decide +kernel
def tr2 : Trace := (.z packetMesh963bRRRXbP0F2_0 (.y packetMesh963bRRRXbP0F2_1 (.x packetMesh963bRRRXbP0F2_2 packetMesh963bRRRXbP0F2_3)))
theorem pass2 : Polar.replay pr2 ⟨-1066000186801371010955,2676289284080727414271⟩ ⟨-1066000186801371010955,2676289284080727414271⟩ ⟨-1066000186801371010955,2676289284080727414271⟩ b10_full b7_full b6_full tr2 = true := by
  exact (packetGlueMesh963bRRRXbP0z okpacketMesh963bRRRXbP0F2_0 (packetGlueMesh963bRRRXbP0y okpacketMesh963bRRRXbP0F2_1 (packetGlueMesh963bRRRXbP0x okpacketMesh963bRRRXbP0F2_2 okpacketMesh963bRRRXbP0F2_3)))
#print axioms pass2
def pr3 : Price := ⟨137591,111383,149129,0,0,65377,1796189,false⟩
def packetMesh963bRRRXbP0F3_0 : Trace := (.x (.y (.pay 0 710895694158048326687 1503427468940801289614 805144548639678201658 438837 491778 446159) (.z (.pay 0 463163991400423874065 2676289284080727414271 (-382269280838403257649) 457967 573763 367920) (.pay 0 17265978535242018004 2483190435591832676045 682738033536946757331 389208 558484 455949))) (.y (.x (.pay 0 1740716916360202807964 1404724037985255787156 359907524451042503287 509270 489075 401897) (.z (.pay 0 2520082041805714048710 1401715803189602508312 (-520155007191841099825) 579386 526284 322913) (.pay 0 2291112064643164165700 995553420460647968079 564491246126488531705 541210 458163 417068))) (.z (.x (.y (.pay 0 1740716916360202807964 2089858376510764351942 (-592055258581143793018) 542030 558198 319134) (.pay 0 1740716916360202807964 2413131808524645216869 (-730511843275597896821) 557324 586580 295450)) (.y (.x (.pay 0 2208503100220465111117 2089858376510764351942 (-787337677010077110417) 584542 579563 283080) (.pay 0 2387606134757631032518 2067070594672254163583 (-871903058198869141345) 602000 589196 267406)) (.z (.x (.pay 0 2208503100220465111117 2412313888871320852483 (-1066000186801371010955) 613614 620918 239311) (.y (.pay (-33955) 2351949948266992534524 2285900747531989648662 (-1065998677898537634412) 619645 617286 238064) (.x (.pay 0 2360274722744090852684 2449119874137010421655 (-1066000186801371010955) 630397 633438 224611) (.pay (-99774) 2442396192150596262694 2400421553874512001593 (-962570499826041988098) 628739 627241 232015)))) (.pay 0 2262628989232109367919 2302973206672146746002 (-510509344729916830743) 584683 586492 290590)))) (.x (.pay 0 1657298049644430755587 2060056043947333476129 448260110416236326825 504268 528948 393663) (.y (.pay 0 2034204518277501533587 1851300088383861506074 348573727245658580350 530619 519725 381695) (.pay 0 1979582936511565451864 2104647050589108146439 231350525010826711998 532498 539693 367102))))))
def packetMesh963bRRRXbP0F3_1 : Trace := (.y (.z (.pay 0 217521909527017893637 1434433156452421526731 1740716916360202807964 392250 494077 511865) (.x (.pay 0 (-649003281939242055986) 1497636430007582798442 2377215151926077652924 314525 534541 574705) (.pay 0 538270818656832941311 1086106982960129693776 2073234758530979299771 415676 464988 527415))) (.z (.x (.y (.pay 0 (-777241851595483646222) 2089858376510764351942 1740716916360202807964 305860 564067 548756) (.z (.pay 0 (-983801232364351015290) 2485044479314236276286 1272930732499940504811 295941 586527 535876) (.y (.pay 0 (-1066000186801371010955) 2364818412881844241555 1740716916360202807964 271494 595496 571148) (.pay 0 (-1066000186801371010955) 2488517987986229361049 1740716916360202807964 264849 605583 576841)))) (.pay 0 388488297501290382874 2137333623595780023704 1584703237054410527724 390026 534924 501522)) (.x (.y (.x (.z (.pay 0 (-1066000186801371010955) 2089858376510764351942 2208503100220465111117 260398 592654 597156) (.y (.pay 0 (-1066000186801371010955) 1796642922725782820778 2279634955168573870169 272856 571936 590826) (.z (.pay 0 (-1066000186801371010955) 2089858376510764351942 2316196550133792637024 253864 597848 606296) (.pay 0 (-1066000186801371010955) 2089858376510764351942 2442396192150596262694 245587 604525 617394)))) (.pay 0 (-541657042522627060805) 2089858376510764351942 2142884407528660758376 305374 567183 569609)) (.z (.x (.z (.y (.pay (-58327) (-1065995891037229925087) 2383073830295745883106 1974610008290333959540 256940 606695 591321) (.y (.pay (-78482) (-1065997426352356288725) 2447109511619065817863 1974610008290333959540 252958 612206 594602) (.pay (-89134) (-1065994612998799873476) 2529681557188236648688 1964945848792622760984 248205 619012 598234))) (.x (.y (.y (.pay (-115873) (-949052146980527050679) 2236466103403255117524 2145976480075286652840 265196 596365 592819) (.z (.pay (-123466) (-949053571604149094469) 2360618609638969953550 2070564716104211791579 262315 603491 592201) (.pay (-131359) (-949051467491983383618) 2343330680214380835327 2142531107993773159857 258881 605260 597512))) (.y (.z (.pay (-136358) (-949050001862014514884) 2414516851927342890965 2052425891839372889014 260129 607277 593257) (.pay (-144823) (-949051920202539316539) 2405963010510513081831 2129991960328522279550 255673 610100 599537)) (.pay (-156582) (-949052481851684365421) 2529681557188236648688 2072752190045412889262 251261 618296 601000))) (.pay 0 (-832107094871239859379) 2518617393876184789028 2173009156776922549183 255519 616159 602655))) (.pay 0 (-598214002941108707802) 2352571762827607443777 2101148368130217663785 289832 588501 577426)) (.x (.y (.x (.z (.y (.pay (-132302) (-949052745358991843424) 2227441062357786585042 2216022227435363349017 261504 598747 598303) (.pay (-145605) (-949052684029361505914) 2320387488256968330987 2208503100220465111117 256103 606379 602092)) (.pay (-161752) (-949052557500456434502) 2263211401575518599104 2442396192150596262694 243898 613431 620073)) (.pay 0 (-832107094871239859379) 2383073830295745883106 2274711248804129561653 257796 609011 604754)) (.z (.x (.y (.pay (-160652) (-949051206130125532851) 2412900049101737977307 2208503100220465111117 249903 614545 606841) (.pay (-178253) (-949053199043995217763) 2529681557188236648688 2208503100220465111117 241475 625225 613400)) (.pay 0 (-832107094871239859379) 2513188135676001434351 2318945860858262932759 245288 623068 615687)) (.x .cut (.pay 0 (-832107094871239859379) 2553989977067929591868 2450720573404803329967 231272 634658 630894)))) (.pay 0 (-598214002941108707802) 2397915458752536546698 2286399405851954054581 276267 599241 594464)))) (.y (.pay 0 275266094792901753819 1917132927305403572543 1863418704075600736019 379885 524678 521535) (.pay 0 93687239519814597724 2210633797050340521404 1907007169341548689732 356500 549955 533128)))))
def packetMesh963bRRRXbP0F3_2 : Trace := (.y (.z (.x (.pay 0 1740716916360202807964 971417826641802100940 1681595508690530843227 497990 434270 493874) (.y (.x (.pay 0 2208503100220465111117 402669637058608696943 1740716916360202807964 540337 383928 512054) (.pay 0 2232420544482171464946 330565653800875164958 1736518860321281675969 543573 378469 514150)) (.pay 0 1971531350075997600076 1102498964035501694210 1476378363619398552342 511973 443115 476261))) (.x (.y (.pay 0 1740716916360202807964 442145645565714348191 1960042255379414124083 509452 393359 522857) (.pay 0 1617596755021584708373 1136742687665177475747 1740716916360202807964 486527 446228 495453)) (.y (.z (.x (.pay 0 2208503100220465111117 330565653800875164958 2034228136613841887179 544813 368378 534550) (.y (.x (.pay 0 2318453200408971965554 330565653800875164958 2118411837311058767836 553736 360874 542016) (.pay 0 2442396192150596262694 330565653800875164958 2120742981384782945080 562874 355724 544096)) (.pay 0 2208503100220465111117 623781107585856696122 1991649595977754956681 536595 390443 522765))) (.x (.z (.pay 0 2208503100220465111117 330565653800875164958 2208503100220465111117 547000 361571 547000) (.pay 0 2208503100220465111117 330565653800875164958 2442396192150596262694 550661 351692 564263)) (.z (.x (.pay 0 2297229743909449792055 330565653800875164958 2208503100220465111117 553468 357935 548283) (.pay 0 2442396192150596262694 330565653800875164958 2208503100220465111117 564263 351692 550661)) (.pay 0 2297246752666781633739 330565653800875164958 2442396192150596262694 557399 347471 565805)))) (.pay 0 2000450802166825558437 928953336576731489984 1787237541825284354166 515303 423157 500575)))) (.z (.x (.pay 0 1452224243604238175832 1706384930212471631133 1372401119913969131561 471800 491295 465178) (.y (.pay 0 1740716916360202807964 1631911136838834884415 1288657782870066115363 492708 484516 455706) (.pay 0 1740716916360202807964 2089858376510764351942 1149874213582207215119 491626 517166 437088))) (.x (.pay 0 1326575077165501170409 1555127373909688884888 1740716916360202807964 459686 478841 492936) (.pay 0 1798214451558230326835 1503427468940801289614 1740716916360202807964 491359 466457 486777))))
private theorem okpacketMesh963bRRRXbP0F3_0 : Polar.replay pr3 ⟨-1066000186801371010955,2676289284080727414271⟩ ⟨330565653800875164958,2676289284080727414271⟩ (lo ⟨-1066000186801371010955,2676289284080727414271⟩) b13_full b11_b330565653800875164958 (Bank.l b10_full) packetMesh963bRRRXbP0F3_0 = true := by decide +kernel
private theorem okpacketMesh963bRRRXbP0F3_1 : Polar.replay pr3 (lo ⟨-1066000186801371010955,2676289284080727414271⟩) ⟨330565653800875164958,2676289284080727414271⟩ (hi ⟨-1066000186801371010955,2676289284080727414271⟩) (Bank.l b13_full) b11_b330565653800875164958 (Bank.r b10_full) packetMesh963bRRRXbP0F3_1 = true := by decide +kernel
private theorem okpacketMesh963bRRRXbP0F3_2 : Polar.replay pr3 (hi ⟨-1066000186801371010955,2676289284080727414271⟩) ⟨330565653800875164958,2676289284080727414271⟩ (hi ⟨-1066000186801371010955,2676289284080727414271⟩) (Bank.r b13_full) b11_b330565653800875164958 (Bank.r b10_full) packetMesh963bRRRXbP0F3_2 = true := by decide +kernel
def tr3 : Trace := (.z packetMesh963bRRRXbP0F3_0 (.x packetMesh963bRRRXbP0F3_1 packetMesh963bRRRXbP0F3_2))
theorem pass3 : Polar.replay pr3 ⟨-1066000186801371010955,2676289284080727414271⟩ ⟨330565653800875164958,2676289284080727414271⟩ ⟨-1066000186801371010955,2676289284080727414271⟩ b13_full b11_b330565653800875164958 b10_full tr3 = true := by
  exact (packetGlueMesh963bRRRXbP0z okpacketMesh963bRRRXbP0F3_0 (packetGlueMesh963bRRRXbP0x okpacketMesh963bRRRXbP0F3_1 okpacketMesh963bRRRXbP0F3_2))
#print axioms pass3

open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13 Real
open Thomson.Price13.Poly Thomson.Graph18.Fixed Thomson.Price13.Block
set_option maxHeartbeats 0
set_option maxRecDepth 28000
theorem floor (p : Configuration 11) (hp : physical p mesh) (h4_10 : ((7:ℤ):ℝ)/(100:ℤ) ≤ dot (p 4) (p 10)) (h5_10 : ((7:ℤ):ℝ)/(100:ℤ) ≤ dot (p 5) (p 10)) (h6_10 : ((7:ℤ):ℝ)/(100:ℤ) ≤ dot (p 6) (p 10)) : (22325508:ℝ) ≤ net p := by
  have allturn (i : Idx) : turn p mesh i = 2*π :=
    Turn18.angle_sum_list hp (by decide +kernel) (by decide +kernel) i
  have t0 := allturn 0
  change (ang p 0 1 2 + (ang p 0 1 3 + (ang p 0 2 3 + 0))) = 2*π at t0
  simp only [add_zero] at t0
  have t1 := allturn 1
  change (ang p 1 2 0 + (ang p 1 3 0 + (ang p 1 2 4 + (ang p 1 3 5 + (ang p 1 4 7 + (ang p 1 5 7 + 0)))))) = 2*π at t1
  simp only [ang_comm p,add_zero] at t1
  have t2 := allturn 2
  change (ang p 2 0 1 + (ang p 2 3 0 + (ang p 2 4 1 + (ang p 2 3 6 + (ang p 2 4 8 + (ang p 2 6 8 + 0)))))) = 2*π at t2
  simp only [ang_comm p,add_zero] at t2
  have t3 := allturn 3
  change (ang p 3 0 1 + (ang p 3 0 2 + (ang p 3 5 1 + (ang p 3 6 2 + (ang p 3 5 9 + (ang p 3 6 9 + 0)))))) = 2*π at t3
  simp only [ang_comm p,add_zero] at t3
  have t4 := allturn 4
  change (ang p 4 1 2 + (ang p 4 7 1 + (ang p 4 8 2 + (ang p 4 7 10 + (ang p 4 8 10 + 0))))) = 2*π at t4
  simp only [ang_comm p,add_zero] at t4
  have t5 := allturn 5
  change (ang p 5 1 3 + (ang p 5 7 1 + (ang p 5 9 3 + (ang p 5 7 10 + (ang p 5 9 10 + 0))))) = 2*π at t5
  simp only [ang_comm p,add_zero] at t5
  have t6 := allturn 6
  change (ang p 6 2 3 + (ang p 6 8 2 + (ang p 6 9 3 + (ang p 6 8 10 + (ang p 6 9 10 + 0))))) = 2*π at t6
  simp only [ang_comm p,add_zero] at t6
  have t7 := allturn 7
  change (ang p 7 1 4 + (ang p 7 1 5 + (ang p 7 10 4 + (ang p 7 10 5 + 0)))) = 2*π at t7
  simp only [ang_comm p,add_zero] at t7
  have t8 := allturn 8
  change (ang p 8 2 4 + (ang p 8 2 6 + (ang p 8 10 4 + (ang p 8 10 6 + 0)))) = 2*π at t8
  simp only [ang_comm p,add_zero] at t8
  have t9 := allturn 9
  change (ang p 9 3 5 + (ang p 9 3 6 + (ang p 9 10 5 + (ang p 9 10 6 + 0)))) = 2*π at t9
  simp only [ang_comm p,add_zero] at t9
  have t10 := allturn 10
  change (ang p 10 4 7 + (ang p 10 4 8 + (ang p 10 5 7 + (ang p 10 5 9 + (ang p 10 6 8 + (ang p 10 6 9 + 0)))))) = 2*π at t10
  simp only [add_zero] at t10
  have r1_2 : dot (p 1) (p 2) ≤ 22/100 := by
    apply trivalent_dot (c:=0) (d:=3) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t0]
  have r1_3 : dot (p 1) (p 3) ≤ 22/100 := by
    apply trivalent_dot (c:=0) (d:=2) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t0]
  have r2_3 : dot (p 2) (p 3) ≤ 22/100 := by
    apply trivalent_dot (c:=0) (d:=1) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t0]
  have e1_2 := Bend.joint hp (f:=(0,1,2)) (g:=(1,2,4)) (a:=1) (b:=2) (c:=0) (d:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e1_2
  have e1_3 := Bend.joint hp (f:=(0,1,3)) (g:=(1,3,5)) (a:=1) (b:=3) (c:=0) (d:=5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e1_3
  have e2_3 := Bend.joint hp (f:=(0,2,3)) (g:=(2,3,6)) (a:=2) (b:=3) (c:=0) (d:=6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e2_3
  have q_0 := Joined.Polar.face hp (i:=0) (j:=1) (k:=2) (by unfold tri; decide) pass0 rfl
    v5_rim v1_full v1_full (EdgePrice.rim r1_2) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr0,ang_comm p] at q_0
  have q_1 := Joined.Polar.face hp (i:=0) (j:=1) (k:=3) (by unfold tri; decide) pass0 rfl
    v5_rim v1_full v1_full (EdgePrice.rim r1_3) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr0,ang_comm p] at q_1
  have q_2 := Joined.Polar.face hp (i:=0) (j:=2) (k:=3) (by unfold tri; decide) pass0 rfl
    v5_rim v1_full v1_full (EdgePrice.rim r2_3) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr0,ang_comm p] at q_2
  have q_3 := Joined.Polar.face hp (i:=1) (j:=2) (k:=4) (by unfold tri; decide) pass1 rfl
    v6_full v6_full v5_rim (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r1_2)
  norm_num [pr1,ang_comm p] at q_3
  have q_4 := Joined.Polar.face hp (i:=1) (j:=3) (k:=5) (by unfold tri; decide) pass1 rfl
    v6_full v6_full v5_rim (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r1_3)
  norm_num [pr1,ang_comm p] at q_4
  have q_7 := Joined.Polar.face hp (i:=2) (j:=3) (k:=6) (by unfold tri; decide) pass1 rfl
    v6_full v6_full v5_rim (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r2_3)
  norm_num [pr1,ang_comm p] at q_7
  have q_5 := Joined.Polar.face hp (i:=1) (j:=4) (k:=7) (by unfold tri; decide) pass2 rfl
    v10_full v7_full v6_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr2,ang_comm p] at q_5
  have q_8 := Joined.Polar.face hp (i:=2) (j:=4) (k:=8) (by unfold tri; decide) pass2 rfl
    v10_full v7_full v6_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr2,ang_comm p] at q_8
  have q_6 := Joined.Polar.face hp (i:=1) (j:=5) (k:=7) (by unfold tri; decide) pass2 rfl
    v10_full v7_full v6_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr2,ang_comm p] at q_6
  have q_10 := Joined.Polar.face hp (i:=3) (j:=5) (k:=9) (by unfold tri; decide) pass2 rfl
    v10_full v7_full v6_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr2,ang_comm p] at q_10
  have q_9 := Joined.Polar.face hp (i:=2) (j:=6) (k:=8) (by unfold tri; decide) pass2 rfl
    v10_full v7_full v6_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr2,ang_comm p] at q_9
  have q_11 := Joined.Polar.face hp (i:=3) (j:=6) (k:=9) (by unfold tri; decide) pass2 rfl
    v10_full v7_full v6_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr2,ang_comm p] at q_11
  have q_12 := Joined.Polar.face hp (i:=4) (j:=7) (k:=10) (by unfold tri; decide) pass3 rfl
    v13_full v11_b330565653800875164958 v10_full (EdgePrice.full _) (EdgePrice.lower (a:=(7)) (b:=100) (by norm_num) h4_10) (EdgePrice.full _)
  norm_num [pr3,ang_comm p] at q_12
  have q_13 := Joined.Polar.face hp (i:=4) (j:=8) (k:=10) (by unfold tri; decide) pass3 rfl
    v13_full v11_b330565653800875164958 v10_full (EdgePrice.full _) (EdgePrice.lower (a:=(7)) (b:=100) (by norm_num) h4_10) (EdgePrice.full _)
  norm_num [pr3,ang_comm p] at q_13
  have q_14 := Joined.Polar.face hp (i:=5) (j:=7) (k:=10) (by unfold tri; decide) pass3 rfl
    v13_full v11_b330565653800875164958 v10_full (EdgePrice.full _) (EdgePrice.lower (a:=(7)) (b:=100) (by norm_num) h5_10) (EdgePrice.full _)
  norm_num [pr3,ang_comm p] at q_14
  have q_15 := Joined.Polar.face hp (i:=5) (j:=9) (k:=10) (by unfold tri; decide) pass3 rfl
    v13_full v11_b330565653800875164958 v10_full (EdgePrice.full _) (EdgePrice.lower (a:=(7)) (b:=100) (by norm_num) h5_10) (EdgePrice.full _)
  norm_num [pr3,ang_comm p] at q_15
  have q_16 := Joined.Polar.face hp (i:=6) (j:=8) (k:=10) (by unfold tri; decide) pass3 rfl
    v13_full v11_b330565653800875164958 v10_full (EdgePrice.full _) (EdgePrice.lower (a:=(7)) (b:=100) (by norm_num) h6_10) (EdgePrice.full _)
  norm_num [pr3,ang_comm p] at q_16
  have q_17 := Joined.Polar.face hp (i:=6) (j:=9) (k:=10) (by unfold tri; decide) pass3 rfl
    v13_full v11_b330565653800875164958 v10_full (EdgePrice.full _) (EdgePrice.lower (a:=(7)) (b:=100) (by norm_num) h6_10) (EdgePrice.full _)
  norm_num [pr3,ang_comm p] at q_17
  have total_charge : (29322219:ℝ) ≤ (1113561)*(2*π) + net p := by
    unfold net
    linear_combination q_0 +
      q_1 +
      q_2 +
      q_3 +
      q_4 +
      q_7 +
      q_5 +
      q_8 +
      q_6 +
      q_10 +
      q_9 +
      q_11 +
      q_12 +
      q_13 +
      q_14 +
      q_15 +
      q_16 +
      q_17 +
      (-22052) * t0 +
      (79854) * t1 +
      (79854) * t2 +
      (79854) * t3 +
      (137591) * t4 +
      (137591) * t5 +
      (137591) * t6 +
      (111383) * t7 +
      (111383) * t8 +
      (111383) * t9 +
      (149129) * t10 +
      91 * e1_2 +
      91 * e1_3 +
      91 * e2_3
  linarith only [total_charge,Real.pi_lt_d20]
theorem strong (p : Configuration 11) (hp : physical p mesh) (h4_10 : ((7:ℤ):ℝ)/(100:ℤ) ≤ dot (p 4) (p 10)) (h5_10 : ((7:ℤ):ℝ)/(100:ℤ) ≤ dot (p 5) (p 10)) (h6_10 : ((7:ℤ):ℝ)/(100:ℤ) ≤ dot (p 6) (p 10)) :
    comparisonU < energy p := by
  apply physical_bound hp.1 credited
  rw [balance]
  norm_num
  linarith only [floor p hp h4_10 h5_10 h6_10,total_out p hp]
#print axioms strong
end Thomson.Graph18.Joined.Deg.G963bRRRXb
