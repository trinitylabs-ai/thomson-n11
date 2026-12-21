import HigherG725
import SineG725
-- Package existing statements without unpacking their thousands of conjuncts.
namespace UnsplitG725
theorem bundle {P Q R S T U : Prop} (hp : P) (hq : Q) (hr : R) (hs : S) (ht : T) (hu : U) :
    P ∧ Q ∧ R ∧ S ∧ T ∧ U := ⟨hp,hq,hr,hs,ht,hu⟩
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
abbrev statement {P : Prop} (_proof : P) : Prop := P
theorem all3096 : statement Wide.Sealed.all1212 ∧ statement FlexG725.all ∧
    statement ElevatedG725.all ∧ statement MixedG725.all ∧
    statement SineG725.all ∧ statement HigherG725.all :=
  bundle Wide.Sealed.all1212 FlexG725.all ElevatedG725.all MixedG725.all SineG725.all HigherG725.all
end UnsplitG725
#print axioms UnsplitG725.all3096
