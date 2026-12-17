import ShellPhysicalNormInt
namespace Thomson.Frame33.Parity
open Norm
abbrev C := Fin 19
abbrev D := Fin 4
abbrev S := Fin 11
abbrev K := Fin 3

def absZ (x : Int) := max x (-x)
def delta (a b : D) : Int :=
  if (((a.val &&& b.val) % 2) + ((a.val &&& b.val) / 2)) % 2 = 0 then 1 else -1

structure Map where
  den : Int
  col : C → List Int
  parity : C → D

structure Move where
  z : Int
  b : K → K → Int
  σ : S → S

def coefficient (m : Map) (i j : C) := (m.col j).getD i.val 0

def Normal (m : Map) : Prop :=
  0 < m.den ∧ (∀ j, (m.col j).length = 19) ∧
  (∀ j k, dotZ (m.col j) (m.col k) = if j=k then m.den^2 else 0) ∧
  (∀ i k, total (fun j => coefficient m i j * coefficient m k j) =
     if i=k then m.den^2 else 0)
instance (m : Map) : Decidable (Normal m) := by unfold Normal; infer_instance

def Valid (o : Move) : Prop :=
  0 < o.z ∧ (∀ i, o.σ (o.σ i) = i) ∧
  (∀ j k, total (fun t => o.b t j * o.b t k) = if j=k then o.z^2 else 0)
instance (o : Move) : Decidable (Valid o) := by unfold Valid; infer_instance

def D0 (i : S) := (atRow i 0).d
def C0 (i : S) (k : K) := (atRow i k).c * (D0 i / (atRow i k).d)
def T0 (m : Map) (i : S) (k : K) (j : C) :=
  dotZ (atRow i k).a (m.col j) * (D0 i / (atRow i k).d)
def width (o : Move) (i : S) := o.z * D0 (o.σ i) * D0 i
def gap (o : Move) (i : S) (k : K) :=
  total (fun t => o.b k t * C0 (o.σ i) t) * D0 i - o.z * D0 (o.σ i) * C0 i k
def row (m : Map) (o : Move) (d : D) (i : S) (k : K) (j : C) :=
  total (fun t => o.b k t * T0 m (o.σ i) t j) * D0 i -
    o.z * D0 (o.σ i) * T0 m i k j * delta d (m.parity j)
def Close (m : Map) (o : Move) (d : D) : Prop :=
  ∀ i k, absZ (gap o i k) * 10^6 ≤ width o i ∧
    total (fun j => absZ (row m o d i k j)) * 10^6 ≤ width o i * m.den
instance (m : Map) (o : Move) (d : D) : Decidable (Close m o d) :=
  by unfold Close; infer_instance

set_option maxRecDepth 24000
theorem divisible : ∀ i k, (D0 i / (atRow i k).d) * (atRow i k).d = D0 i :=
  by decide +kernel
theorem signs : ∀ a b, delta a b ^ 2 = 1 := by decide +kernel
end Thomson.Frame33.Parity
