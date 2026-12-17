import ShellPhysicalKLP31
import ShellPhysicalKLProfileInt
namespace Thomson.PackedShell.P31
open Profile
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 50000000
def lane11 : Bank
  | 0 => 5846006549323633456254969499497461190630304251904
  | 1 => 5846006549323623832622345578957155459268553211904
  | 2 => 5846006549323627043273395698471346873393711611904
  | 3 => 5846006549323630709620500844472755813582670331904
  | 4 => 5846006549323626328855780849311050582904982011904
  | 5 => 5846006549323619084591702718726171723391617531904
  | 6 => 5846006549323611950653878954828359545305238011904
  | 7 => 5846006549323617356474234409213274932285303291904
  | 8 => 5846006549323657921018821055713821795593120251904
  | 9 => 5846006549323754839205406507132182823028599291904
  | 10 => 5846006549323950031522371325645304895059872251904
  | 11 => 5846006549324286375031721738932314744560462331904
  | 12 => 5846006549324866255864982620022137886327876091904
  | 13 => 5846006549325804854374999633323027543769197051904
  | 14 => 5846006549327262552333051016880940843338287611904
  | 15 => 5846006549329509807182539023921685718216731131904
  | 16 => 5846006549332888091893905743751459600779618811904
  | 17 => 5846006549337827033165188583445747892137929211904
  | 18 => 5846006549344575817263113813352938123300727291904
  | 19 => 5846006549353828257370326148304171826903067131904
  | 20 => 5846006549366403474597967635831789689169168891904
  | _ => 0
def lane14 : Bank
  | 0 => 5846006549323633971010151384472649944597326331904
  | 1 => 5846006549323627709881960270471603044337158651904
  | 2 => 5846006549323613051409694148544077951538285051904
  | 3 => 5846006549323610413032673831156873401092082171904
  | 4 => 5846006549323620362736309322991160907988036091904
  | 5 => 5846006549323628314048824622618174472918084091904
  | 6 => 5846006549323627793494945546730333979877976571904
  | 7 => 5846006549323636063524395511467836099174017531904
  | 8 => 5846006549323647530825609889603359213796379131904
  | 9 => 5846006549323694473937106540020819057498180091904
  | 10 => 5846006549323797311959291408000534394592774651904
  | 11 => 5846006549323992125216628918468385752528759291904
  | 12 => 5846006549324382204573312692238985216639494651904
  | 13 => 5846006549324994998147395140414671325471074811904
  | 14 => 5846006549326026974180633917377305841787275771904
  | 15 => 5846006549327644949019987788774720591764261371904
  | 16 => 5846006549329998912657942563402231910156356091904
  | 17 => 5846006549333484852221263057791770811568318971904
  | 18 => 5846006549338357424458544984926574450215717371904
  | 19 => 5846006549344989152883811925765403332270230011904
  | 20 => 5846006549354040519858859872825212981694818811904
  | _ => 0
def lanes : Nat → Bank
  | 11 => lane11
  | 14 => lane14
  | _ => fun _ => target guard
#time theorem boundedP : foldAnd (fitsCheck P) 21 = true := by decide +kernel
#time theorem boundedM : foldAnd (fitsCheck M) 21 = true := by decide +kernel
#time theorem scalar0 : good (lanes 0) guard = true := by decide +kernel
#time theorem row0 : profile (signed P M 0) (lanes 0) = true := by decide +kernel
#time theorem scalar1 : good (lanes 1) guard = true := by decide +kernel
#time theorem row1 : profile (signed P M 1) (lanes 1) = true := by decide +kernel
#time theorem scalar2 : good (lanes 2) guard = true := by decide +kernel
#time theorem row2 : profile (signed P M 2) (lanes 2) = true := by decide +kernel
#time theorem scalar3 : good (lanes 3) guard = true := by decide +kernel
#time theorem row3 : profile (signed P M 3) (lanes 3) = true := by decide +kernel
#time theorem scalar4 : good (lanes 4) guard = true := by decide +kernel
#time theorem row4 : profile (signed P M 4) (lanes 4) = true := by decide +kernel
#time theorem scalar5 : good (lanes 5) guard = true := by decide +kernel
#time theorem row5 : profile (signed P M 5) (lanes 5) = true := by decide +kernel
#time theorem scalar6 : good (lanes 6) guard = true := by decide +kernel
#time theorem row6 : profile (signed P M 6) (lanes 6) = true := by decide +kernel
#time theorem scalar7 : good (lanes 7) guard = true := by decide +kernel
#time theorem row7 : profile (signed P M 7) (lanes 7) = true := by decide +kernel
#time theorem scalar8 : good (lanes 8) guard = true := by decide +kernel
#time theorem row8 : profile (signed P M 8) (lanes 8) = true := by decide +kernel
#time theorem scalar9 : good (lanes 9) guard = true := by decide +kernel
#time theorem row9 : profile (signed P M 9) (lanes 9) = true := by decide +kernel
#time theorem scalar10 : good (lanes 10) guard = true := by decide +kernel
#time theorem row10 : profile (signed P M 10) (lanes 10) = true := by decide +kernel
#time theorem scalar11 : good (lanes 11) guard = true := by decide +kernel
#time theorem row11 : profile (signed P M 11) (lanes 11) = true := by decide +kernel
#time theorem scalar12 : good (lanes 12) guard = true := by decide +kernel
#time theorem row12 : profile (signed P M 12) (lanes 12) = true := by decide +kernel
#time theorem scalar13 : good (lanes 13) guard = true := by decide +kernel
#time theorem row13 : profile (signed P M 13) (lanes 13) = true := by decide +kernel
#time theorem scalar14 : good (lanes 14) guard = true := by decide +kernel
#time theorem row14 : profile (signed P M 14) (lanes 14) = true := by decide +kernel
#time theorem scalar15 : good (lanes 15) guard = true := by decide +kernel
#time theorem row15 : profile (signed P M 15) (lanes 15) = true := by decide +kernel
#print axioms row15
end Thomson.PackedShell.P31
