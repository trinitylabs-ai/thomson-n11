import EarlyJetJoint00
import EarlyJetJoint01
import EarlyJetJoint02
import EarlyJetJoint03
import EarlyJetJoint04
import EarlyJetJoint05
import EarlyJetJoint06
import EarlyJetJoint07
import EarlyJetJoint08
import EarlyJetJoint09
import EarlyJetJoint10
import EarlyJetJoint11
import EarlyJetJoint12
import EarlyJetJoint13
import EarlyJetJoint14
import EarlyJetJoint15
import EarlyJetJoint16
import EarlyJetJoint17
import EarlyJetJoint18
import EarlyJetJoint19
import EarlyJetJoint20
import EarlyJetJoint21
import EarlyJetJoint22
import EarlyJetJoint23
import EarlyJetJoint24
import EarlyJetJoint25
import EarlyJetJoint26
import EarlyJetJoint27
import EarlyJetJoint28
import EarlyJetJoint29
import EarlyJetJoint30
import EarlyJetJoint31
import EarlyJetJoint32
import EarlyJetJoint33
import EarlyJetJoint34
import EarlyJetJoint35
import EarlyJetJoint36
import EarlyJetJoint37
import EarlyJetJoint38
import EarlyJetJoint39
import EarlyJetJoint40
import EarlyJetJoint41
import EarlyJetJoint42
import EarlyJetJoint43
import EarlyJetJoint44
import EarlyJetJoint45
import EarlyJetJoint46
import EarlyJetJoint47
import EarlyJetJoint48
import EarlyJetJoint49
import EarlyJetJoint50
import EarlyJetJoint51
import EarlyJetJoint52
import EarlyJetJoint53
import EarlyJetJoint54
import EarlyJetLocalTable
namespace Thomson.EarlyJet.Kro.Joint
open Packet Packed
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
def get (i j : S) : List Nat :=
    ([[],g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,[],[],g13,g14,g15,g16,g17,g18,g19,g20,g21,[],[],[],g25,g26,g27,g28,g29,g30,g31,g32,[],[],[],[],g37,g38,g39,g40,g41,g42,g43,[],[],[],[],[],g49,g50,g51,g52,g53,g54,[],[],[],[],[],[],g61,g62,g63,g64,g65,[],[],[],[],[],[],[],g73,g74,g75,g76,[],[],[],[],[],[],[],[],g85,g86,g87,[],[],[],[],[],[],[],[],[],g97,g98,[],[],[],[],[],[],[],[],[],[],g109] : List (List Nat)).getD (11*i.val+j.val) []
def registered (e : PairRow) := agree e.i e.j (Tables.get e.i e.j) (get e.i e.j)
theorem step {a : PairRow} {l : List PairRow} (h : registered a) (hs : ∀ e ∈ l, registered e) :
    ∀ e ∈ a::l, registered e := by
  intro e he
  rcases List.mem_cons.mp he with rfl|hb
  · exact h
  exact hs e hb
theorem tested : ∀ e ∈ data, registered e := by
  unfold data
  refine step (a:=p1) near1 ?_
  refine step (a:=p2) near2 ?_
  refine step (a:=p3) near3 ?_
  refine step (a:=p4) near4 ?_
  refine step (a:=p5) near5 ?_
  refine step (a:=p6) near6 ?_
  refine step (a:=p7) near7 ?_
  refine step (a:=p8) near8 ?_
  refine step (a:=p9) near9 ?_
  refine step (a:=p10) near10 ?_
  refine step (a:=p13) near13 ?_
  refine step (a:=p14) near14 ?_
  refine step (a:=p15) near15 ?_
  refine step (a:=p16) near16 ?_
  refine step (a:=p17) near17 ?_
  refine step (a:=p18) near18 ?_
  refine step (a:=p19) near19 ?_
  refine step (a:=p20) near20 ?_
  refine step (a:=p21) near21 ?_
  refine step (a:=p25) near25 ?_
  refine step (a:=p26) near26 ?_
  refine step (a:=p27) near27 ?_
  refine step (a:=p28) near28 ?_
  refine step (a:=p29) near29 ?_
  refine step (a:=p30) near30 ?_
  refine step (a:=p31) near31 ?_
  refine step (a:=p32) near32 ?_
  refine step (a:=p37) near37 ?_
  refine step (a:=p38) near38 ?_
  refine step (a:=p39) near39 ?_
  refine step (a:=p40) near40 ?_
  refine step (a:=p41) near41 ?_
  refine step (a:=p42) near42 ?_
  refine step (a:=p43) near43 ?_
  refine step (a:=p49) near49 ?_
  refine step (a:=p50) near50 ?_
  refine step (a:=p51) near51 ?_
  refine step (a:=p52) near52 ?_
  refine step (a:=p53) near53 ?_
  refine step (a:=p54) near54 ?_
  refine step (a:=p61) near61 ?_
  refine step (a:=p62) near62 ?_
  refine step (a:=p63) near63 ?_
  refine step (a:=p64) near64 ?_
  refine step (a:=p65) near65 ?_
  refine step (a:=p73) near73 ?_
  refine step (a:=p74) near74 ?_
  refine step (a:=p75) near75 ?_
  refine step (a:=p76) near76 ?_
  refine step (a:=p85) near85 ?_
  refine step (a:=p86) near86 ?_
  refine step (a:=p87) near87 ?_
  refine step (a:=p97) near97 ?_
  refine step (a:=p98) near98 ?_
  refine step (a:=p109) near109 ?_
  exact fun _ h => (List.not_mem_nil h).elim
end Thomson.EarlyJet.Kro.Joint
