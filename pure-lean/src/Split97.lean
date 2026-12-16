import Trace3
import Trace33
import Trace65
import Trace97

namespace Thomson.Price13.Poly
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
theorem haveRow (i : ℕ) (hi : i < 97) : ∃ w, valid i w = true := by
  interval_cases i
  · exact ⟨_, Rows.row0⟩
  · exact ⟨_, Rows.row1⟩
  · exact ⟨_, Rows.row2⟩
  · exact ⟨_, Rows.row3⟩
  · exact ⟨_, Rows.row4⟩
  · exact ⟨_, Rows.row5⟩
  · exact ⟨_, Rows.row6⟩
  · exact ⟨_, Rows.row7⟩
  · exact ⟨_, Rows.row8⟩
  · exact ⟨_, Rows.row9⟩
  · exact ⟨_, Rows.row10⟩
  · exact ⟨_, Rows.row11⟩
  · exact ⟨_, Rows.row12⟩
  · exact ⟨_, Rows.row13⟩
  · exact ⟨_, Rows.row14⟩
  · exact ⟨_, Rows.row15⟩
  · exact ⟨_, Rows.row16⟩
  · exact ⟨_, Rows.row17⟩
  · exact ⟨_, Rows.row18⟩
  · exact ⟨_, Rows.row19⟩
  · exact ⟨_, Rows.row20⟩
  · exact ⟨_, Rows.row21⟩
  · exact ⟨_, Rows.row22⟩
  · exact ⟨_, Rows.row23⟩
  · exact ⟨_, Rows.row24⟩
  · exact ⟨_, Rows.row25⟩
  · exact ⟨_, Rows.row26⟩
  · exact ⟨_, Rows.row27⟩
  · exact ⟨_, Rows.row28⟩
  · exact ⟨_, Rows.row29⟩
  · exact ⟨_, Rows.row30⟩
  · exact ⟨_, Rows.row31⟩
  · exact ⟨_, Rows.row32⟩
  · exact ⟨_, Rows.row33⟩
  · exact ⟨_, Rows.row34⟩
  · exact ⟨_, Rows.row35⟩
  · exact ⟨_, Rows.row36⟩
  · exact ⟨_, Rows.row37⟩
  · exact ⟨_, Rows.row38⟩
  · exact ⟨_, Rows.row39⟩
  · exact ⟨_, Rows.row40⟩
  · exact ⟨_, Rows.row41⟩
  · exact ⟨_, Rows.row42⟩
  · exact ⟨_, Rows.row43⟩
  · exact ⟨_, Rows.row44⟩
  · exact ⟨_, Rows.row45⟩
  · exact ⟨_, Rows.row46⟩
  · exact ⟨_, Rows.row47⟩
  · exact ⟨_, Rows.row48⟩
  · exact ⟨_, Rows.row49⟩
  · exact ⟨_, Rows.row50⟩
  · exact ⟨_, Rows.row51⟩
  · exact ⟨_, Rows.row52⟩
  · exact ⟨_, Rows.row53⟩
  · exact ⟨_, Rows.row54⟩
  · exact ⟨_, Rows.row55⟩
  · exact ⟨_, Rows.row56⟩
  · exact ⟨_, Rows.row57⟩
  · exact ⟨_, Rows.row58⟩
  · exact ⟨_, Rows.row59⟩
  · exact ⟨_, Rows.row60⟩
  · exact ⟨_, Rows.row61⟩
  · exact ⟨_, Rows.row62⟩
  · exact ⟨_, Rows.row63⟩
  · exact ⟨_, Rows.row64⟩
  · exact ⟨_, Rows.row65⟩
  · exact ⟨_, Rows.row66⟩
  · exact ⟨_, Rows.row67⟩
  · exact ⟨_, Rows.row68⟩
  · exact ⟨_, Rows.row69⟩
  · exact ⟨_, Rows.row70⟩
  · exact ⟨_, Rows.row71⟩
  · exact ⟨_, Rows.row72⟩
  · exact ⟨_, Rows.row73⟩
  · exact ⟨_, Rows.row74⟩
  · exact ⟨_, Rows.row75⟩
  · exact ⟨_, Rows.row76⟩
  · exact ⟨_, Rows.row77⟩
  · exact ⟨_, Rows.row78⟩
  · exact ⟨_, Rows.row79⟩
  · exact ⟨_, Rows.row80⟩
  · exact ⟨_, Rows.row81⟩
  · exact ⟨_, Rows.row82⟩
  · exact ⟨_, Rows.row83⟩
  · exact ⟨_, Rows.row84⟩
  · exact ⟨_, Rows.row85⟩
  · exact ⟨_, Rows.row86⟩
  · exact ⟨_, Rows.row87⟩
  · exact ⟨_, Rows.row88⟩
  · exact ⟨_, Rows.row89⟩
  · exact ⟨_, Rows.row90⟩
  · exact ⟨_, Rows.row91⟩
  · exact ⟨_, Rows.row92⟩
  · exact ⟨_, Rows.row93⟩
  · exact ⟨_, Rows.row94⟩
  · exact ⟨_, Rows.row95⟩
  · exact ⟨_, Rows.row96⟩
end Thomson.Price13.Poly
#print axioms Thomson.Price13.Poly.haveRow
