import EarlyJetPrice74Row00
import EarlyJetPrice74Row01
import EarlyJetPrice74Row04
import EarlyJetPrice74Row07
import EarlyJetPrice74Row10
import EarlyJetPrice74Row13
import EarlyJetPrice74Row16
import EarlyJetPrice74Row19
import EarlyJetPrice74Row22
import EarlyJetPrice74Row25
import EarlyJetPrice74Row28
import EarlyJetPrice74Row31
import EarlyJetPrice74Row34
import EarlyJetPrice74Row37
import EarlyJetPrice74Row40
import EarlyJetPrice74Row43
import EarlyJetPrice74Row46
import EarlyJetPrice74Row49
import EarlyJetPrice74Row52
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 15000
set_option maxHeartbeats 800000
set_option Elab.async false
def Seal (n : Fin 55) := tracks (all n) (ledger n) ∧
  align (all n).terms (rows (menu n).source) = true ∧ Pass (pick n) change (all n)
theorem audited : ∀ n, Seal n
  | ⟨0, _⟩ => ⟨ledger00,packet00,row00⟩
  | ⟨1, _⟩ => ⟨ledger01,packet01,row01⟩
  | ⟨2, _⟩ => ⟨ledger02,packet02,row02⟩
  | ⟨3, _⟩ => ⟨ledger03,packet03,row03⟩
  | ⟨4, _⟩ => ⟨ledger04,packet04,row04⟩
  | ⟨5, _⟩ => ⟨ledger05,packet05,row05⟩
  | ⟨6, _⟩ => ⟨ledger06,packet06,row06⟩
  | ⟨7, _⟩ => ⟨ledger07,packet07,row07⟩
  | ⟨8, _⟩ => ⟨ledger08,packet08,row08⟩
  | ⟨9, _⟩ => ⟨ledger09,packet09,row09⟩
  | ⟨10, _⟩ => ⟨ledger10,packet10,row10⟩
  | ⟨11, _⟩ => ⟨ledger11,packet11,row11⟩
  | ⟨12, _⟩ => ⟨ledger12,packet12,row12⟩
  | ⟨13, _⟩ => ⟨ledger13,packet13,row13⟩
  | ⟨14, _⟩ => ⟨ledger14,packet14,row14⟩
  | ⟨15, _⟩ => ⟨ledger15,packet15,row15⟩
  | ⟨16, _⟩ => ⟨ledger16,packet16,row16⟩
  | ⟨17, _⟩ => ⟨ledger17,packet17,row17⟩
  | ⟨18, _⟩ => ⟨ledger18,packet18,row18⟩
  | ⟨19, _⟩ => ⟨ledger19,packet19,row19⟩
  | ⟨20, _⟩ => ⟨ledger20,packet20,row20⟩
  | ⟨21, _⟩ => ⟨ledger21,packet21,row21⟩
  | ⟨22, _⟩ => ⟨ledger22,packet22,row22⟩
  | ⟨23, _⟩ => ⟨ledger23,packet23,row23⟩
  | ⟨24, _⟩ => ⟨ledger24,packet24,row24⟩
  | ⟨25, _⟩ => ⟨ledger25,packet25,row25⟩
  | ⟨26, _⟩ => ⟨ledger26,packet26,row26⟩
  | ⟨27, _⟩ => ⟨ledger27,packet27,row27⟩
  | ⟨28, _⟩ => ⟨ledger28,packet28,row28⟩
  | ⟨29, _⟩ => ⟨ledger29,packet29,row29⟩
  | ⟨30, _⟩ => ⟨ledger30,packet30,row30⟩
  | ⟨31, _⟩ => ⟨ledger31,packet31,row31⟩
  | ⟨32, _⟩ => ⟨ledger32,packet32,row32⟩
  | ⟨33, _⟩ => ⟨ledger33,packet33,row33⟩
  | ⟨34, _⟩ => ⟨ledger34,packet34,row34⟩
  | ⟨35, _⟩ => ⟨ledger35,packet35,row35⟩
  | ⟨36, _⟩ => ⟨ledger36,packet36,row36⟩
  | ⟨37, _⟩ => ⟨ledger37,packet37,row37⟩
  | ⟨38, _⟩ => ⟨ledger38,packet38,row38⟩
  | ⟨39, _⟩ => ⟨ledger39,packet39,row39⟩
  | ⟨40, _⟩ => ⟨ledger40,packet40,row40⟩
  | ⟨41, _⟩ => ⟨ledger41,packet41,row41⟩
  | ⟨42, _⟩ => ⟨ledger42,packet42,row42⟩
  | ⟨43, _⟩ => ⟨ledger43,packet43,row43⟩
  | ⟨44, _⟩ => ⟨ledger44,packet44,row44⟩
  | ⟨45, _⟩ => ⟨ledger45,packet45,row45⟩
  | ⟨46, _⟩ => ⟨ledger46,packet46,row46⟩
  | ⟨47, _⟩ => ⟨ledger47,packet47,row47⟩
  | ⟨48, _⟩ => ⟨ledger48,packet48,row48⟩
  | ⟨49, _⟩ => ⟨ledger49,packet49,row49⟩
  | ⟨50, _⟩ => ⟨ledger50,packet50,row50⟩
  | ⟨51, _⟩ => ⟨ledger51,packet51,row51⟩
  | ⟨52, _⟩ => ⟨ledger52,packet52,row52⟩
  | ⟨53, _⟩ => ⟨ledger53,packet53,row53⟩
  | ⟨54, _⟩ => ⟨ledger54,packet54,row54⟩
  | ⟨n+55, hn⟩ => by omega
theorem fees : Fees all := fees_of_table (fun n => (audited n).1) budget
#print axioms audited
#print axioms fees
end Thomson.EarlyJet.Price74
