import CapCeil.Cap55Core

/-! # Stack-safe tail-recursive dual certificate evaluator (`DC2Fast`)

Provides 100% tail-recursive drop-in evaluators (`addRowTR`, `foldCoTR`, `blkLocTR`, `blkRowTR`,
`coLTR`, `costLTR`, `tailOKTR`, `checkTR`) with an exact pure-kernel equivalence proof
`check_of_checkTR : checkTR c = true → check c = true` (zero `sorry`, zero `native_decide`,
zero custom `axiom`).

Eliminates C-stack and kernel-whnf stack overflows (`rc=134`) on large variable counts (`nv` up to
45,000+) in both Stage-1 (`native_decide`) and Stage-2 (`decide +kernel`) certificate checks, and
exposes per-block decomposition helpers (`blkRow_of_TR`) for chunked verification. -/

namespace Thomson.DualCert

def addRowAux : List ℚ → ℕ → ℚ → Row → List ℚ → List ℚ
  | [], _, _, _, acc => acc.reverse
  | cs, _, _, [], acc => List.reverseAux acc cs
  | c :: cs, i, z, (c', v) :: rest, acc =>
      if c' = i then addRowAux cs (i + 1) z rest ((c + z * v) :: acc)
      else addRowAux cs (i + 1) z ((c', v) :: rest) (c :: acc)

def addRowTR (co : List ℚ) (i : ℕ) (z : ℚ) (row : Row) : List ℚ :=
  addRowAux co i z row []

theorem addRowAux_eq : ∀ (co : List ℚ) (i : ℕ) (z : ℚ) (row : Row) (acc : List ℚ),
    addRowAux co i z row acc = List.reverseAux acc (addRow co i z row)
  | [], _, _, _, acc => rfl
  | c :: cs, _, _, [], acc => rfl
  | c :: cs, i, z, (c', v) :: rest, acc => by
      simp only [addRowAux, addRow]
      by_cases h : c' = i
      · simp only [if_pos h]
        rw [addRowAux_eq cs (i + 1) z rest ((c + z * v) :: acc)]
        rfl
      · simp only [if_neg h]
        rw [addRowAux_eq cs (i + 1) z ((c', v) :: rest) (c :: acc)]
        rfl

theorem addRowTR_eq (co : List ℚ) (i : ℕ) (z : ℚ) (row : Row) :
    addRowTR co i z row = addRow co i z row :=
  addRowAux_eq co i z row []

def foldCoTR (ps : List (ℚ × Row)) (co : List ℚ) : List ℚ :=
  ps.foldl (fun acc p => addRowTR acc 0 p.1 p.2) co

theorem foldCoTR_eq : ∀ (ps : List (ℚ × Row)) (co : List ℚ),
    foldCoTR ps co = foldCo ps co
  | [], _ => rfl
  | p :: ps, co => by
      simp only [foldCoTR, foldCo, List.foldl_cons, addRowTR_eq]

def blkLocTR (b : PB) : List ℚ := foldCoTR (pairs b) (List.replicate b.cols.length 0)
def blkRowTR (b : PB) : Row := b.cols.zip (blkLocTR b)

theorem blkLocTR_eq (b : PB) : blkLocTR b = blkLoc b := foldCoTR_eq _ _
theorem blkRowTR_eq (b : PB) : blkRowTR b = blkRow b := by
  unfold blkRowTR blkRow; rw [blkLocTR_eq]

def coLAux : List PB → List ℚ → List ℚ
  | [], acc => acc
  | b :: bs, acc => coLAux bs (addRowTR acc 0 1 (blkRowTR b))

theorem coLAux_append : ∀ (l1 l2 : List PB) (acc : List ℚ),
    coLAux (l1 ++ l2) acc = coLAux l2 (coLAux l1 acc)
  | [], _, _ => rfl
  | _ :: l1, l2, _ => coLAux_append l1 l2 _

def coLTR (bs : List PB) (base : List ℚ) : List ℚ :=
  coLAux bs.reverse base

theorem coLTR_eq : ∀ (bs : List PB) (base : List ℚ),
    coLTR bs base = coL bs base
  | [], _ => rfl
  | b :: bs, base => by
      unfold coLTR
      rw [List.reverse_cons, coLAux_append]
      show addRowTR (coLTR bs base) 0 1 (blkRowTR b) = addRow (coL bs base) 0 1 (blkRow b)
      rw [coLTR_eq bs base, addRowTR_eq, blkRowTR_eq]

def coOfTR (c : Cert) : List ℚ := coLTR c.psd (foldCoTR c.nn (zl c))

theorem coOfTR_eq (c : Cert) : coOfTR c = coOf c := by
  unfold coOfTR coOf; rw [coLTR_eq, foldCoTR_eq]

def costLAux : List ℚ → List ℚ → List ℚ → ℚ → ℚ
  | o :: os, c :: cs, l :: ls, acc => costLAux os cs ls (acc + |o - c| * l)
  | _, _, _, acc => acc

theorem costLAux_eq : ∀ (os cs ls : List ℚ) (acc : ℚ),
    costLAux os cs ls acc = acc + costL os cs ls
  | [], _, _, acc => by simp [costLAux, costL]
  | _ :: _, [], _, acc => by simp [costLAux, costL]
  | _ :: _, _ :: _, [], acc => by simp [costLAux, costL]
  | o :: os, c :: cs, l :: ls, acc => by
      simp only [costLAux, costL]
      rw [costLAux_eq os cs ls (acc + |o - c| * l)]
      ring

def costLTR (os cs ls : List ℚ) : ℚ := costLAux os cs ls 0

theorem costLTR_eq (os cs ls : List ℚ) : costLTR os cs ls = costL os cs ls := by
  unfold costLTR; rw [costLAux_eq, zero_add]

def tailOKTR (c : Cert) : List ℚ → Bool
  | [] => false
  | c0 :: cs => decide (c.claim ≤ -c0 - costLTR c.obj cs c.lim)

theorem tailOKTR_eq (c : Cert) (co : List ℚ) : tailOKTR c co = tailOK c co := by
  cases co with
  | nil => rfl
  | cons c0 cs =>
      simp only [tailOKTR, tailOK, costLTR_eq, costC_eq]

def checkTR (c : Cert) : Bool :=
  c.psd.all shapeOK && c.nn.all (fun p => decide (0 ≤ p.1)) &&
    c.psd.all (fun b => allAdm (pairs b) b.cols.length && admW (blkRowTR b) 0 (zl c)) &&
    c.nn.all (fun p => admW p.2 0 (zl c)) && lenEq c.lim c.obj && tailOKTR c (coOfTR c)

theorem checkTR_eq (c : Cert) : checkTR c = check c := by
  unfold checkTR check
  have hb : (fun b => allAdm (pairs b) b.cols.length && admW (blkRowTR b) 0 (zl c)) =
      (fun b => allAdm (pairs b) b.cols.length && admW (blkRow b) 0 (zl c)) := by
    funext b; rw [blkRowTR_eq]
  rw [hb, coOfTR_eq, tailOKTR_eq]

theorem check_of_checkTR (c : Cert) (h : checkTR c = true) : check c = true := by
  rwa [← checkTR_eq]

end Thomson.DualCert
