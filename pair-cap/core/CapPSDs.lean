import CapLifted
import Price7Scalar
import Price8Scalar
import Price9Scalar
import Price10Scalar
import Price11Scalar
import Price12Scalar

namespace Thomson.Radix
open Thomson.DelaunayHandoff
theorem assembleNonnegative (e : FixedRows.B6.Expanded)
    (b7 : U7.Blocks) (b8 : U8.Blocks) (b9 : U9.Blocks)
    (b10 : U10.Blocks) (b11 : U11.Blocks) (b12 : U12.Blocks) :
    CapChain.PhysicalPrices comparisonU :=
  joined e b7 U7.scalar b8 U8.scalar b9 U9.scalar b10 U10.scalar b11 U11.scalar b12 U12.scalar
#print axioms assembleNonnegative
end Thomson.Radix
