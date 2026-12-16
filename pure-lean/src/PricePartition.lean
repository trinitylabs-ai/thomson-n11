import SharedPrice13

/-! Two finite identities, proved for arbitrary configurations. In particular
nothing about the signs, size or evaluation of a Legendre coefficient is
needed for the transfer identity. -/
namespace Thomson.Price13
open Thomson.DelaunayHandoff ThreePhysicalGraphs

abbrev Key := Nat × Nat
abbrev TKey := Nat × Nat × Nat
def key (a b : Nat) : Key := (min a b, max a b)
def facePairs (f : Triangle) : List Key :=
  [key f.j f.k, key f.k f.i, key f.i f.j]
def doubleNon (e : Side) : List Key := [(e.u,e.v), (e.u,e.v)]
def strictPairs : List Key :=
  (List.finRange 11).flatMap fun i =>
    (List.finRange 11).flatMap fun j =>
      if i < j then [(i.val,j.val)] else []
def paired (m : Chart) : Bool :=
  ((m.faces.flatMap facePairs) ++ (m.others.flatMap doubleNon)).isPerm (strictPairs ++ strictPairs)

/-- Include the coefficient index as well as the unordered endpoints. -/
def event (p : Rates) (m : Chart) (pos : Bool) (i j k code : Nat) : List TKey :=
  if (p.edges.getD code default).rims = 1 then
    if (label m i == 0) = pos then [(code,key j k)] else []
  else []

def events (p : Rates) (m : Chart) (pos : Bool) (f : Triangle) : List TKey :=
  let row := p.faces.getD f.kind default
  event p m pos f.i f.j f.k row.x ++ event p m pos f.j f.k f.i row.y ++
    event p m pos f.k f.i f.j row.z

def balanced (p : Rates) (m : Chart) : Bool :=
  (m.faces.flatMap (events p m true)).isPerm (m.faces.flatMap (events p m false))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem balanced_all (g : Nat) (hg : g ∈ chosen) : balanced rates (chart g) = true := by
  simp only [chosen,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem paired_all (g : Nat) (hg : g ∈ chosen) : paired (chart g) = true := by
  simp only [chosen,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms balanced_all
#print axioms paired_all

noncomputable section

private def mass {α : Type} (l : List α) (f : α → ℝ) : ℝ := (l.map f).sum

private theorem mass_append {α : Type} (l r : List α) (f : α → ℝ) :
    mass (l ++ r) f = mass l f + mass r f := by simp [mass]

private theorem mass_flat {α β : Type} (l : List α) (group : α → List β) (f : β → ℝ) :
    mass (l.flatMap group) f = mass l (fun a => mass (group a) f) := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    rw [List.flatMap_cons, mass_append, ih]
    simp only [mass, List.map_cons, List.sum_cons]

private theorem mass_perm {α : Type} [BEq α] [LawfulBEq α] {l r : List α}
    (h : l.isPerm r = true) (f : α → ℝ) : mass l f = mass r f :=
  ((List.isPerm_iff.mp h).map f).sum_eq

private def pay (x : Configuration 11) (q : Key) := coulomb x q.1 q.2

private theorem node_val (i : Fin 11) : node i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem pay_sym (x : Configuration 11) (a b : Nat) :
    pay x (key a b) = coulomb x a b := by
  rcases le_total a b with h | h
  · simp only [pay, key, min_eq_left h, max_eq_right h]
  · simp only [pay, key, min_eq_right h, max_eq_left h, coulomb]
    rw [Thomson.sqDistance_comm]

private theorem mass_fin (f : Fin 11 → ℝ) :
    mass (List.finRange 11) f = ∑ i : Fin 11, f i := (Fin.sum_univ_def f).symm

private theorem strict_energy (x : Configuration 11) :
    mass strictPairs (pay x) = energy x := by
  rw [strictPairs, mass_flat, mass_fin, energy]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mass_flat, mass_fin]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : i < j <;> simp [h, mass, pay, coulomb, node_val]

private theorem face_amount (p : Rates) (m : Chart) (x : Configuration 11) (f : Triangle) :
    (evaluate p m x |>.face f).amount = mass (facePairs f) (pay x) * unitScale / 2 := by
  change (unitScale * coulomb x f.j f.k / 2 + unitScale * coulomb x f.k f.i / 2 +
    unitScale * coulomb x f.i f.j / 2) = _
  simp only [facePairs, mass, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, pay_sym]
  ring

private theorem other_amount (p : Rates) (m : Chart) (x : Configuration 11) (e : Side) :
    (evaluate p m x |>.other e).amount = mass (doubleNon e) (pay x) * unitScale / 2 := by
  change unitScale * coulomb x e.u e.v = _
  simp only [doubleNon, mass, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, pay]
  ring

private theorem total_amount {α : Type} (l : List α) (v : α → Entry)
    (group : α → List Key) (x : Configuration 11)
    (h : ∀ a, (v a).amount = mass (group a) (pay x) * unitScale / 2) :
    total l v Entry.amount = mass (l.flatMap group) (pay x) * unitScale / 2 := by
  induction l with
  | nil => simp [total, mass]
  | cons a l ih =>
    rw [List.flatMap_cons, mass_append]
    change (v a).amount + total l v Entry.amount = _
    rw [h a, ih]
    ring

theorem partition_sound (p : Rates) (m : Chart) (x : Configuration 11)
    (h : paired m = true) : combined m (evaluate p m x) Entry.amount = energy x * unitScale := by
  have eq := mass_perm (show ((m.faces.flatMap facePairs) ++
    (m.others.flatMap doubleNon)).isPerm (strictPairs ++ strictPairs) = true from h) (pay x)
  rw [mass_append, mass_append, strict_energy] at eq
  unfold combined
  rw [total_amount _ _ facePairs x (face_amount p m x),
      total_amount _ _ doubleNon x (other_amount p m x)]
  rw [← add_div, ← add_mul, eq]
  ring

private def transferPrice (p : Rates) (x : Configuration 11) (q : TKey) : ℝ :=
  2 * 10^20 * series (p.edges.getD q.1 default).transfer (xy x q.2.1 q.2.2)

private theorem transfer_sym (p : Rates) (x : Configuration 11) (code j k : Nat) :
    transferPrice p x (code, key j k) =
      2 * 10^20 * series (p.edges.getD code default).transfer (xy x j k) := by
  rcases le_total j k with h | h
  · simp only [transferPrice,key,min_eq_left h,max_eq_right h]
  · simp only [transferPrice,key,min_eq_right h,max_eq_left h,xy]
    rw [Thomson.dot_comm]

private theorem transfer_edge (p : Rates) (m : Chart) (x : Configuration 11)
    (i j k code : Nat) :
    (edgeValue p m x i j k code).transfer =
      mass (event p m true i j k code) (transferPrice p x) -
      mass (event p m false i j k code) (transferPrice p x) := by
  by_cases h : (p.edges.getD code default).rims = 1
  · simp only [event, edgeValue, if_pos h]
    by_cases hi : label m i = 0 <;> simp [hi, mass, transfer_sym]
  · simp only [event, edgeValue, if_neg h]
    simp [mass]

private theorem transfer_face (p : Rates) (m : Chart) (x : Configuration 11) (f : Triangle) :
    (evaluate p m x |>.face f).transfer =
      mass (events p m true f) (transferPrice p x) -
      mass (events p m false f) (transferPrice p x) := by
  simp only [evaluate,faceValue,addThree,transfer_edge,events,mass_append]
  ring

private theorem transfer_sum (p : Rates) (m : Chart) (x : Configuration 11)
    (l : List Triangle) : total l (evaluate p m x).face Entry.transfer =
      mass (l.flatMap (events p m true)) (transferPrice p x) -
      mass (l.flatMap (events p m false)) (transferPrice p x) := by
  induction l with
  | nil => simp [total, mass]
  | cons a l ih =>
    change ((evaluate p m x).face a).transfer +
      total l (evaluate p m x).face Entry.transfer = _
    rw [transfer_face, ih, List.flatMap_cons, List.flatMap_cons, mass_append, mass_append]
    ring

theorem transfers_sound (p : Rates) (m : Chart) (x : Configuration 11)
    (h : balanced p m = true) : combined m (evaluate p m x) Entry.transfer = 0 := by
  have eq := mass_perm (show (m.faces.flatMap (events p m true)).isPerm
    (m.faces.flatMap (events p m false)) = true from h) (transferPrice p x)
  unfold combined
  rw [transfer_sum, eq, sub_self, zero_add]
  simp [total, evaluate, otherValue]

theorem partition_all (g : Nat) (hg : g ∈ chosen) (x : Configuration 11) :
    combined (chart g) (evaluate rates (chart g) x) Entry.amount = energy x * unitScale :=
  partition_sound rates (chart g) x (paired_all g hg)

theorem transfers_all (g : Nat) (hg : g ∈ chosen) (x : Configuration 11) :
    combined (chart g) (evaluate rates (chart g) x) Entry.transfer = 0 :=
  transfers_sound rates (chart g) x (balanced_all g hg)

end
end Thomson.Price13
#print axioms Thomson.Price13.partition_all
#print axioms Thomson.Price13.transfers_all
