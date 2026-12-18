import PairModelRouteLiteDeck
import PairModelRouteReady6Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7GF84N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v84 : Nat := laneScratch% 2581252737025
def v85 : Nat := laneScratch% 2581252737026
def v86 : Nat := laneScratch% 2581252737027
def v87 : Nat := laneScratch% 2581252737028
def v88 : Nat := laneScratch% 2581252737029
def v89 : Nat := laneScratch% 2581252737030
def v90 : Nat := laneScratch% 2581252737031
def v91 : Nat := laneScratch% 2581252737032
def v92 : Nat := laneScratch% 2581252737033
def v93 : Nat := laneScratch% 2581252737034
def v94 : Nat := laneScratch% 2581252737035
def v95 : Nat := laneScratch% 2581252737036
def v96 : Nat := laneScratch% 2581252737037
def v97 : Nat := laneScratch% 2581252737038
def v98 : Nat := laneScratch% 2581252737039
def v99 : Nat := laneScratch% 2581252737040
def v100 : Nat := laneScratch% 2581252737041
def v101 : Nat := laneScratch% 2581252737042
def v102 : Nat := laneScratch% 2581252737043
def v103 : Nat := laneScratch% 2581252737044
def v104 : Nat := laneScratch% 2581252737045
def v105 : Nat := laneScratch% 2581252737046
def v106 : Nat := laneScratch% 2581252737047
def v107 : Nat := laneScratch% 2581252737048
def v108 : Nat := laneScratch% 2581252737049
def v109 : Nat := laneScratch% 2581252737050
def v110 : Nat := laneScratch% 2581252737051
def v111 : Nat := laneScratch% 2581252737052
def v112 : Nat := laneScratch% 2581252737053
def v113 : Nat := laneScratch% 2581252737054
def v114 : Nat := laneScratch% 2581252737055
def v115 : Nat := laneScratch% 2581252737056
def v116 : Nat := laneScratch% 2581252737057
def v117 : Nat := laneScratch% 2581252737058
def v118 : Nat := laneScratch% 2581252737059
def v119 : Nat := laneScratch% 2581252737060
def v120 : Nat := laneScratch% 2581252737061
def v121 : Nat := laneScratch% 2581252737062
def v122 : Nat := laneScratch% 2581252737063
def v123 : Nat := laneScratch% 2581252737064
def v124 : Nat := laneScratch% 2581252737065
def v125 : Nat := laneScratch% 2581252737066
def r : Triple := ⟨(Int.ofNat (laneScratch% 2581252737067)),(Int.ofNat (laneScratch% 2581252737068)),(Int.ofNat (laneScratch% 2581252737069))⟩
def cols : List Nat := [v84,v85,v86,v87,v88,v89,v90,v91,v92,v93,v94,v95,v96,v97,v98,v99,v100,v101,v102,v103,v104,v105,v106,v107,v108,v109,v110,v111,v112,v113,v114,v115,v116,v117,v118,v119,v120,v121,v122,v123,v124,v125]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D6.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7GF84N42
