import PairModelRouteWideAll
import PairModelRouteLiteDeck
namespace Thomson.DigitRoute.Compact.Swift
namespace D8
theorem alta : Tracks 240 Staging.D8.s Staging.D8.arms.a.p lite.a :=
  Lite0.valid
theorem altb : Tracks 240 Staging.D8.s Staging.D8.arms.b.p lite.b :=
  Lite1.valid
theorem altc : Tracks 240 Staging.D8.s Staging.D8.arms.c.p lite.c :=
  Lite2.valid
theorem soundLite : Correct 240 Staging.D8.s Staging.D8.arms lite :=
  correct_of_layout Staging.D8.ok (by decide +kernel) alta altb altc
#print axioms soundLite
end D8
namespace D7
theorem alta : Tracks 240 Staging.D7.s Staging.D7.arms.a.p lite.a :=
  restrict Lite0.valid (by decide +kernel) keys1716
theorem altb : Tracks 240 Staging.D7.s Staging.D7.arms.b.p lite.b :=
  restrict Lite1.valid (by decide +kernel) keys1716
theorem altc : Tracks 240 Staging.D7.s Staging.D7.arms.c.p lite.c :=
  restrict Lite2.valid (by decide +kernel) keys1716
theorem soundLite : Correct 240 Staging.D7.s Staging.D7.arms lite :=
  correct_of_layout Staging.D7.ok (by decide +kernel) alta altb altc
#print axioms soundLite
end D7
namespace D6
theorem alta : Tracks 240 Staging.D6.s Staging.D6.arms.a.p lite.a :=
  restrict Lite0.valid (by decide +kernel) keys924
theorem altb : Tracks 240 Staging.D6.s Staging.D6.arms.b.p lite.b :=
  restrict Lite1.valid (by decide +kernel) keys924
theorem altc : Tracks 240 Staging.D6.s Staging.D6.arms.c.p lite.c :=
  restrict Lite2.valid (by decide +kernel) keys924
theorem soundLite : Correct 240 Staging.D6.s Staging.D6.arms lite :=
  correct_of_layout Staging.D6.ok (by decide +kernel) alta altb altc
#print axioms soundLite
end D6
namespace D5
theorem alta : Tracks 240 Staging.D5.s Staging.D5.arms.a.p lite.a :=
  restrict Lite0.valid (by decide +kernel) keys462
theorem altb : Tracks 240 Staging.D5.s Staging.D5.arms.b.p lite.b :=
  restrict Lite1.valid (by decide +kernel) keys462
theorem altc : Tracks 240 Staging.D5.s Staging.D5.arms.c.p lite.c :=
  restrict Lite2.valid (by decide +kernel) keys462
theorem soundLite : Correct 240 Staging.D5.s Staging.D5.arms lite :=
  correct_of_layout Staging.D5.ok (by decide +kernel) alta altb altc
#print axioms soundLite
end D5
namespace D4
theorem alta : Tracks 240 Staging.D4.s Staging.D4.arms.a.p lite.a :=
  restrict Lite0.valid (by decide +kernel) keys210
theorem altb : Tracks 240 Staging.D4.s Staging.D4.arms.b.p lite.b :=
  restrict Lite1.valid (by decide +kernel) keys210
theorem altc : Tracks 240 Staging.D4.s Staging.D4.arms.c.p lite.c :=
  restrict Lite2.valid (by decide +kernel) keys210
theorem soundLite : Correct 240 Staging.D4.s Staging.D4.arms lite :=
  correct_of_layout Staging.D4.ok (by decide +kernel) alta altb altc
#print axioms soundLite
end D4
end Thomson.DigitRoute.Compact.Swift
