import SideCashInt73
namespace Thomson.Prism.Route.Cash73

def folded (i : I) (p : Panel) := single i 0 p+single i 1 p+single i 2 p+single i 3 p
def tallyAt (i : I) (ps : List Panel) : Int := (ps.map (folded i)).sum

theorem tallyEq (i : I) (ps : List Panel) : tallyAt i ps = shotsOf i ps := by
  induction ps with
  | nil => rfl
  | cons h t ih =>
    simp only [tallyAt,Fold.modulus,shotsOf,bill,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,folded]
    ac_rfl

def value (i : I) (ps : List Panel) (z : Int) := tallyAt i ps % Fold.modulus = z

theorem merge {i : I} {ps qs : List Panel} {v w : Int}
    (h : value i ps v) (g : value i qs w) : value i (ps++qs) (summed v w) := by
  unfold value at *
  rw [summed,←h,←g]
  simp only [tallyAt,List.map_append,List.sum_append]
  exact Int.add_emod _ _ _

theorem converted {i : I} {v : Int} (h : value i collection v) :
    shots i % Fold.modulus = v % Fold.modulus := by
  unfold value at h
  rw [tallyEq] at h
  rw [shots,h,←h,Int.emod_emod]

def totalPaid (i : I) (t : Int) (p : Nat) (v w a b c d e f g h : Int) : Int :=
  81*(p:Int) + 4*charge73 (normNum i) v w +
      (-copyScale)*share73 i a b c d + (-copyScale)*shareB73 i e f g h + (-payScale)*t

def ready (i : I) (t : Int) (p : Nat) (v w a b c d e f g h : Int) : Bool :=
  let u := totalPaid i t p v w a b c d e f g h
  receipt73 u (quotient73 u)
end Thomson.Prism.Route.Cash73
#print axioms Thomson.Prism.Route.Cash73.converted
#print axioms Thomson.Prism.Route.Cash73.merge
