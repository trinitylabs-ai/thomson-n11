import CapCeil.CapHighData
import CapCeil.CapTriple

/-! # High-dot cap window, part 3: certificate polynomials (Claude, 2026-12-12)

The rounded three-point identity `Q - L - C - Σ_k FY_k - SOS = R` (`LHS`), the Legendre addition polynomials
`P_l(c) - Σ_m w_m g_m(a) g_m(b) R_m(a,b,c)` (`addM`), and the one-variable minorants `1 - y q(1 - y²/2)` (`PyL`). -/

namespace Thomson.CapHigh
open Thomson.Sem Thomson.Recip

/-- Legendre polynomials, coefficients from degree 0. -/
def legP : ℕ → List ℚ × List ℚ
  | 0 => ([1], [0, 1])
  | n + 1 => ((legP n).2, padd (pscale ((2 * (n + 2) - 1 : ℚ) / (n + 2)) (0 :: (legP n).2))
                              (pscale (-((n + 1 : ℚ) / (n + 2))) (legP n).1))
def legC (l : ℕ) : List ℚ := (legP l).1

def uni3 (c : List ℚ) : MP := uniM c 0 ++ uniM c 1 ++ uniM c 2

def QP : MP := uni3 qL
def LP : MP := linM ((List.range 8).map (fun i => (lamL.getD i 0, uni3 (legC (i + 1)))))

def fa (N : ℕ) : List K3 := (List.range N).map (fun i => (i, 0, 0))
def fb (N : ℕ) : List K3 := (List.range N).map (fun i => (0, i, 0))

def KM (k : ℕ) : MP :=
  nrmM (mulM (gramM (mfL.getD k []) (mfD.getD k 1) (fa (mfL.getD k []).length) (fb (mfL.getD k []).length)) (RM k).1)

def sAA1 (k : K3) : K3 := (k.1 + k.2.1, 0, 0)
def s1AA (k : K3) : K3 := (k.2.1 + k.2.2, 0, 0)
def sA1A (k : K3) : K3 := (k.1 + k.2.2, 0, 0)
def s111 (_ : K3) : K3 := (0, 0, 0)

def YM (k : ℕ) : MP :=
  linM [(1, KM k), (1 / 9, mapK sAA1 (KM k) ++ mapK s1AA (KM k) ++ mapK sA1A (KM k)), (1 / 90, mapK s111 (KM k))]

def pBAC (k : K3) : K3 := (k.2.1, k.1, k.2.2)
def pACB (k : K3) : K3 := (k.1, k.2.2, k.2.1)
def pCBA (k : K3) : K3 := (k.2.2, k.2.1, k.1)
def pCAB (k : K3) : K3 := (k.2.2, k.1, k.2.1)
def pBCA (k : K3) : K3 := (k.2.1, k.2.2, k.1)

def FYM (k : ℕ) : MP :=
  YM k ++ mapK pBAC (YM k) ++ mapK pACB (YM k) ++ mapK pCBA (YM k) ++ mapK pCAB (YM k) ++ mapK pBCA (YM k)

def locM : List MP :=
  [oneM, [((0, 0, 0), 1), ((2, 0, 0), -1)], [((0, 0, 0), 1), ((0, 2, 0), -1)], [((0, 0, 0), 1), ((0, 0, 2), -1)],
   [((0, 0, 0), 1), ((1, 1, 1), 2), ((2, 0, 0), -1), ((0, 2, 0), -1), ((0, 0, 2), -1)]]

def SOSM : MP := (List.range 5).flatMap (fun s =>
  mulM (locM.getD s []) (gramM (sosL.getD s []) (sosD.getD s 1) (sosF.getD s []) (sosF.getD s [])))

def LHS : MP := linM [(1, QP), (-1, LP), (-CQ, oneM), (-1, (List.range 5).flatMap FYM), (-1, SOSM)]

def sqOK (L : List (List ℤ)) : Bool := L.all (fun r => r.length == L.length)


/-- Derivatives of a coefficient list. -/
def pderAux : ℕ → List ℚ → List ℚ
  | _, [] => []
  | k, a :: c => (k * a) :: pderAux (k + 1) c
def pder : List ℚ → List ℚ
  | [] => []
  | _ :: c => pderAux 1 c
def gD (l m : ℕ) : List ℚ := Nat.iterate pder m (legC l)
def wA (l m : ℕ) : ℚ := if m = 0 then 1 else 2 * (Nat.factorial (l - m) : ℚ) / (Nat.factorial (l + m) : ℚ)

/-- `P_l(c) - Σ_m w_m g_m(a) g_m(b) R_m(a,b,c)`. -/
def addM (l : ℕ) : MP :=
  linM ([(1, uniM (legC l) 2)] ++
    (List.range (l + 1)).map (fun m => (-(wA l m), mulM (mulM (uniM (gD l m) 0) (uniM (gD l m) 1)) (RM m).1)))

/-- `1 - y q(1 - y²/2)`. -/
def PyL (q : List ℚ) : List ℚ := padd [1] (pscale (-1) (pmul [0, 1] (pcomp q [1, 0, -1 / 2])))
def qsL : List ℚ := padd [gapQ] qL

end Thomson.CapHigh
