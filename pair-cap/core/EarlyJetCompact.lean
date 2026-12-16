import EarlyJetNative

/-! Fold a degree-two coefficient plane at radix 2^384. Unlike a hash,
a radix equality is injective under a proved bound on the coefficients. -/
namespace Thomson.EarlyJet.Packed
open Packet

def radix : Int := 2^384
def rowBase : Int := radix^19

def horner (b : Int) : List Int → Int
  | [] => 0
  | h :: t => h + b * horner b t

def flat (a : List (List Int)) : Int :=
  horner rowBase (a.map (horner radix))

structure SiteRow where
  v0 : List Int
  v1 : List Int
  v2 : List Int

def SiteRow.channel (a : SiteRow) (k : V) : List Int :=
  if k = 0 then a.v0 else if k = 1 then a.v1 else a.v2

structure PairRow where
  i : S
  j : S
  c : Int
  k₁ : Int
  k₂ : Int
  k₃ : Int
  l : List Int
  w : List Int

def PairRow.T (e : PairRow) (b : Int) := horner b e.l + horner b e.w
def PairRow.L (e : PairRow) (i : C) := e.l.getD i.val 0
def PairRow.R (e : PairRow) (i : C) := e.w.getD i.val 0

def gram (a b : SiteRow) : Int :=
  horner rowBase a.v0 * horner radix b.v0 +
  horner rowBase a.v1 * horner radix b.v1 +
  horner rowBase a.v2 * horner radix b.v2

def X (s : S → SiteRow) (e : PairRow) := gram (s e.i) (s e.i)
def Y (s : S → SiteRow) (e : PairRow) := gram (s e.j) (s e.j)
def mix (s : S → SiteRow) (e : PairRow) :=
  scale * (gram (s e.i) (s e.j) + gram (s e.j) (s e.i)) - e.c * (X s e + Y s e)

def linear (e : PairRow) := e.k₁ * e.T radix
def quad (s : S → SiteRow) (e : PairRow) :=
  e.k₁ * mix s e + 2 * e.k₂ * scale * e.T rowBase * e.T radix
def common (s : S → SiteRow) (e : PairRow) :=
  6 * e.k₂ * mix s e + 6 * e.k₃ * scale * e.T rowBase * e.T radix
def left (s : S → SiteRow) (e : PairRow) :=
  common s e - e.k₁ * scale * (X s e + 3 * Y s e)
def right (s : S → SiteRow) (e : PairRow) :=
  common s e - e.k₁ * scale * (3 * X s e + Y s e)
def cubic (s : S → SiteRow) (p : C) (e : PairRow) :=
  e.L p * left s e + e.R p * right s e

def small (n : Int) (l : List Int) : Bool :=
  l.length == 19 && l.all fun a => decide (-n ≤ a ∧ a ≤ n)
def valid (a : List (List Int)) : Bool :=
  a.length == 19 && a.all (small (10^108))

def checkSite (i : S) (s : SiteRow) :=
  ∀ k : V, small (2*scale) (s.channel k) = true ∧
    ∀ p : C, let x := (s.channel k).getD p.val 0 * den i - scale * vel i p k;
    -den i ≤ x ∧ x ≤ den i

def near (d z h : Int) := -d ≤ z*d - scale*h ∧ z*d - scale*h ≤ d
instance (d z h : Int) : Decidable (near d z h) := by unfold near; infer_instance

def validPair (e : PairRow) :=
  let i := e.i
  let j := e.j
  i < j ∧ small (2*scale) e.l = true ∧ small (2*scale) e.w = true ∧
  near (dd i j) e.c (cc i j) ∧
  near (zz i j) e.k₁ (k1 i j) ∧ near (zz i j) e.k₂ (k2 i j) ∧
  near (zz i j) e.k₃ (k3 i j) ∧
  1 ≤ e.k₁ ∧ e.k₁ ≤ 2*scale ∧
  1 ≤ e.k₂ ∧ e.k₂ ≤ 2*scale ∧
  1 ≤ e.k₃ ∧ e.k₃ ≤ 3*scale ∧
  (∀ p : C, near (dd i j) (e.L p) (ll i j p) ∧ near (dd i j) (e.R p) (ww i j p))

instance (i : S) (s : SiteRow) : Decidable (checkSite i s) := by unfold checkSite; infer_instance
instance (e : PairRow) : Decidable (validPair e) := by unfold validPair; infer_instance

def cov (e : PairRow) (a b : Int) :=
  isum fun k : C => ce (m * Ω * (a*e.L k + b*e.R k)^2) (scale^2 * weight k)
def A (e : PairRow) := cov e 1 1 + 1
def B (e : PairRow) := max (cov e 1 3) (cov e 3 1) + 1
def charge (e : PairRow) :=
  ce (81*m*(e.k₁+1) + (e.k₂+1)*(9*A e+B e) + 54*(e.k₃+1)*A e) (18*scale)

def entryTax (w x y z : Int) :=
  ce (2 * Ω^2 * m * z^2) ((6 * scale^5)^2 * w * (x + y))

def rowTax (w x : Int) (r : List Int) :=
  (List.zipWith (entryTax w x) (List.ofFn weight) r).sum

def tableTax (p : C) (b : List (List Int)) :=
  (List.zipWith (rowTax (weight p)) (List.ofFn weight) b).sum

end Thomson.EarlyJet.Packed
