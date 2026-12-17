import EarlyJetPrice74Small00
import EarlyJetPrice74Small05
import EarlyJetPrice74Small10
import EarlyJetPrice74Small15
import EarlyJetPrice74Small20
import EarlyJetPrice74Small25
import EarlyJetPrice74Small30
import EarlyJetPrice74Small35
import EarlyJetPrice74Small40
import EarlyJetPrice74Small45
import EarlyJetPrice74Small50
namespace Thomson.EarlyJet.Price74
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
def ledger : Fin 55 → Receipt := fun n => ([r00,r01,r02,r03,r04,r05,r06,r07,r08,r09,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54] : List Receipt).getD n.val r00
#time theorem budget : Fits ledger := by decide +kernel
#print axioms budget
end Thomson.EarlyJet.Price74
