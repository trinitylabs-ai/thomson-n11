import GraphStarFace
import PacketSheetWave76725
import GraphStarWords
import GraphStarSupport

-- begin GraphStarAngle
section
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725 Concrete725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 3800000
set_option Elab.async false

structure AngleNumerators where
  den : ℕ
  valid : 0 < den
  lower : Site → ℕ
  upper : Site → ℕ
  edge : Angular.Row → ℕ

def share (d u : ℕ) : ℝ := (u:ℝ) / (d:ℝ)
theorem share_nonneg (d u : ℕ) : 0 ≤ share d u := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

def polyArm (d : ℕ) (w : ℤ) (cs : Poly) : Arm :=
  (d*faceD,post (multiples w cs))

theorem poly_read (s : Scale) (p : Config) (n : ℕ → Dir)
    {d : ℕ} (hd : 0 < d) (w : ℤ) (cs : Poly) (u : ℝ)
    (hc : readPoly p n cs = (faceD:ℝ)*u) :
    Thomson.Radix.Collection.price (applySlot (routed s) p n) (polyArm d w cs) = (w:ℝ)/(d:ℝ)*u := by
  simp only [Thomson.Radix.Collection.price,polyArm,post_ok,mul_read,hc,Nat.cast_mul]
  have dd : (0:ℝ) < d := by exact_mod_cast hd
  have df : (0:ℝ) < faceD := by norm_num [faceD]
  field_simp

def piArm (d : ℕ) (z : ℤ) : Arm :=
  (d*10^20,[(0,z*(if z < 0 then 314159265358979323846 else 314159265358979323847))])

theorem pi_price (s : Scale) (p : Config) (n : ℕ → Dir) {d : ℕ} (hd : 0 < d) (z : ℤ) :
    (z:ℝ)/(d:ℝ)*π ≤ Thomson.Radix.Collection.price (applySlot (routed s) p n) (piArm d z) := by
  have dd : (0:ℝ) < d := by exact_mod_cast hd
  simp only [Thomson.Radix.Collection.price,piArm,Thomson.Radix.value,applySlot,mul_one,add_zero,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,Int.cast_mul]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ dd (by positivity)]
  split
  · next h =>
    have zneg : (z:ℝ) ≤ 0 := by exact_mod_cast h.le
    have hpi := mul_le_mul_of_nonpos_left Real.pi_gt_d20.le zneg
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hpi dd.le]
  · next h =>
    have zpos : (0:ℝ) ≤ z := by exact_mod_cast le_of_not_gt h
    have hpi := mul_le_mul_of_nonneg_left Real.pi_lt_d20.le zpos
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hpi dd.le]

def panel (i : Site) {m : ℕ} (a : Site → Face → Request m) (fs : List Face) : Poly :=
  fs.flatMap fun f => orient (a i f) i (others f i).1 (others f i).2

theorem panel_sum (i : Site) {m : ℕ} (a : Site → Face → Request m)
    (fs : List Face) (p : Config) (n : ℕ → Dir) :
    readPoly p n (panel i a fs) = (faceD:ℝ) *
      (fs.map fun f => Route725.val p (a i f) i (others f i).1 (others f i).2).sum := by
  induction fs with
  | nil => simp [panel,readPoly]
  | cons f fs ih =>
    unfold panel at *
    rw [List.flatMap_cons,concat_read,orient_read,ih,List.map_cons,List.sum_cons,mul_add]

def angleV (a : AngleNumerators) (d : Route725.Chart) (i : Site) : List Arm :=
  let faces := mesh725.filter fun f => hasVertex f i
  [polyArm a.den (a.lower i) (panel i d.h faces),
   polyArm a.den (-(a.upper i:ℤ)) (panel i d.l faces),
   piArm a.den (2*((a.upper i:ℤ) - (a.lower i:ℤ)))]

def angleE (a : AngleNumerators) (d : Route725.Chart) (r : Angular.Row) : List Arm :=
  [polyArm a.den (-(a.edge r:ℤ)) (orient (d.c r) r.c r.a r.b ++ orient (d.d r) r.d r.a r.b),
   piArm a.den (a.edge r)]

theorem vertex_read (a : AngleNumerators) (d : Route725.Chart) (i : Site)
    (s : Scale) (p : Config) (n : ℕ → Dir) :
    share a.den (a.lower i) * (Envelope725.total mesh725 i (highPay d p) - 2*π) +
    share a.den (a.upper i) * (2*π - Envelope725.total mesh725 i (lowPay d p)) ≤
    Collection.total (applySlot (routed s) p n) (angleV a d i) := by
  let fs := mesh725.filter fun f => hasVertex f i
  have hl : readPoly p n (panel i d.h fs) = (faceD:ℝ)* Envelope725.total mesh725 i (highPay d p) :=
    panel_sum i d.h fs p n
  have hu : readPoly p n (panel i d.l fs) = (faceD:ℝ)* Envelope725.total mesh725 i (lowPay d p) :=
    panel_sum i d.l fs p n
  have hp := pi_price s p n a.valid (2*((a.upper i:ℤ) - (a.lower i:ℤ)))
  simp only [angleV,Collection.total,add_zero,share]
  rw [poly_read s p n a.valid (a.lower i) _ _ hl,
    poly_read s p n a.valid (-(a.upper i:ℤ)) _ _ hu]
  apply le_trans _ (add_le_add le_rfl (add_le_add le_rfl hp))
  push_cast
  exact le_of_eq (by ring)

theorem edge_read (a : AngleNumerators) (d : Route725.Chart) (r : Angular.Row)
    (s : Scale) (p : Config) (n : ℕ → Dir) :
    share a.den (a.edge r) * (π - crossPay d p r) ≤
    Collection.total (applySlot (routed s) p n) (angleE a d r) := by
  have he : readPoly p n (orient (d.c r) r.c r.a r.b ++ orient (d.d r) r.d r.a r.b) =
      (faceD:ℝ)*crossPay d p r := by
    rw [concat_read,orient_read,orient_read,crossPay,mul_add]
  simp only [angleE,Collection.total,poly_read s p n a.valid _ _ _ he,add_zero,share]
  apply le_trans _ (add_le_add le_rfl (pi_price s p n a.valid (a.edge r)))
  push_cast
  exact le_of_eq (by ring)

theorem flat_read {α : Type} (xs : List α) (k : α → List Arm)
    (v : α → ℝ) (x : ℕ → ℝ) (h : ∀ i, v i ≤ Collection.total x (k i)) :
    (xs.map v).sum ≤ Collection.total x (xs.flatMap k) := by
  induction xs with
  | nil => exact le_refl 0
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons]
    apply (add_le_add (h y) ih).trans
    generalize k y = l
    induction l with
    | nil => rw [Collection.total,zero_add,List.nil_append]
    | cons z l hz =>
      rw [Collection.total,add_assoc,List.cons_append,Collection.total]
      exact add_le_add le_rfl hz

def chargeAngles (a : AngleNumerators) (d : Route725.Chart) :=
  (List.finRange 11).flatMap (angleV a d) ++ rows725.flatMap (angleE a d)

theorem angles_read (a : AngleNumerators) (d : Route725.Chart)
    (s : Scale) (p : Config) (n : ℕ → Dir) :
    SheetWave76725.value d p (fun i => share a.den (a.lower i)) (fun i => share a.den (a.upper i))
      (fun r => share a.den (a.edge r)) ≤
    Collection.total (applySlot (routed s) p n) (chargeAngles a d) := by
  let x := applySlot (routed s) p n
  have ht (l r : List Arm) : Collection.total x (l++r) = Collection.total x l + Collection.total x r := by
    induction l with
    | nil => rw [List.nil_append,Collection.total,zero_add]
    | cons z l ih => rw [List.cons_append,Collection.total,ih,Collection.total,add_assoc]
  rw [SheetWave76725.value,Envelope725.debit,chargeAngles,ht]
  refine add_le_add ?_ (flat_read _ _ _ _ fun r => edge_read a d r s p n)
  have h := flat_read (List.finRange 11) (angleV a d)
    (fun i => share a.den (a.lower i) * (Envelope725.total mesh725 i (highPay d p) - 2*π) +
      share a.den (a.upper i) * (2*π - Envelope725.total mesh725 i (lowPay d p))) x
    (fun i => vertex_read a d i s p n)
  simpa only [List.finRange,List.map_ofFn,Function.comp_def,List.sum_ofFn] using h
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.angles_read
end

-- begin GraphStarSurface
section
/- Integer interpretation of the directed pair windows and the two
   determinant inequalities, including their mixed localizers. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger
open Thomson.DelaunayHandoff ThreePhysicalGraphs Thomson.Label725
open Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option Elab.async false

def pref (u : Word) (c : ℤ) (b : Poly) : Poly :=
  b.map fun v => (u ++ v.1,c*v.2)

def mulPoly (a b : Poly) : Poly :=
  a.flatMap fun v => pref v.1 v.2 b

theorem pref_read (p : Config) (n : ℕ → Dir) (u : Word) (c : ℤ) (b : Poly) :
    readPoly p n (pref u c b) = (c:ℝ) * wordValue p n u * readPoly p n b := by
  induction b with
  | nil => simp [pref,readPoly]
  | cons v vs ih =>
    obtain ⟨w,k⟩ := v
    change readPoly p n ((u++w,c*k)::pref u c vs) = _
    rw [readPoly,words_append,ih,readPoly,Int.cast_mul]
    ring

theorem mulPoly_read (p : Config) (n : ℕ → Dir) (a b : Poly) :
    readPoly p n (mulPoly a b) = readPoly p n a * readPoly p n b := by
  induction a with
  | nil => simp [mulPoly,readPoly]
  | cons v vs ih =>
    obtain ⟨w,k⟩ := v
    unfold mulPoly at *
    rw [List.flatMap_cons,concat_read,pref_read,ih,readPoly,add_mul]

def endpointN (i j : Vertex) (a : ℤ) : List Fact → ℤ
  | [] => -scaleN
  | x::xs => if x.i = i ∧ x.j = j ∧ x.dir = a then x.n else endpointN i j a xs

theorem endpointN_ok (i j : Vertex) (a : ℤ) (fs : List Fact) :
    (endpointN i j a fs : ℝ) = (scaleN:ℝ)*endpoint i j a fs := by
  induction fs with
  | nil => simp [endpointN,endpoint]
  | cons x xs ih =>
    rw [endpointN,endpoint]
    split
    · exact (mul_div_cancel₀ _ (by norm_num [scaleN] : (scaleN:ℝ) ≠ 0)).symm
    · exact ih

def pairWord (d : Packet) (i j : Vertex) (s : Side) : Poly :=
  let a := endpointN i j 1 d.domain
  let b := -endpointN i j (-1) d.domain
  let e := pairCode i j
  match s with
  | .unit => [([],scaleN^2)]
  | .lower => [([], -scaleN*a),([e],scaleN^2)]
  | .upper => [([], scaleN*b),([e],-(scaleN^2))]
  | .both => [([], -a*b),([e],scaleN*(a+b)),([e,e],-(scaleN^2))]

theorem pair_read (p : Config) (n : ℕ → Dir) (d : Packet) (i j : Vertex) (s : Side) :
    readPoly p n (pairWord d i j s) = (scaleN:ℝ)^2 * pairSign d p i j s := by
  cases s <;> simp only [pairWord,readPoly,wordValue,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,atPair,pairSign,wall,lo,hi,Int.cast_add,
    Int.cast_neg,Int.cast_mul,Int.cast_pow,endpointN_ok] <;> ring

def surface (i j k : Vertex) (circ : Bool) : Poly :=
  let a := pairCode i j
  let b := pairCode i k
  let c := pairCode j k
  let D : ℤ := 2^72
  let R : ℤ := if circ then 1830032581774994518407 else 0
  [([],D-3*R),([a],2*R),([b],2*R),([c],2*R),
   ([a,b,c],2*D),([a,a],R-D),([b,b],R-D),([c,c],R-D),
   ([a,b],-2*R),([a,c],-2*R),([b,c],-2*R)]

theorem surface_read (p : Config) (n : ℕ → Dir) (i j k : Vertex) (circ : Bool) :
    readPoly p n (surface i j k circ) = 2^72 *
      checkFace (dot (p i) (p j)) (dot (p i) (p k)) (dot (p j) (p k)) circ := by
  cases circ <;> simp only [surface,readPoly,wordValue,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,atPair,checkFace,delta,area,normalFloor,
      Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring

def detPoly (d : Packet) (k : ℕ) (c : Bool) (a : ℕ) (s : Side) :=
  let f := face k
  let e := triple f a
  mulPoly (surface f.1 f.2.1 f.2.2 c) (pairWord d e.1 e.2 s)

theorem det_read (p : Config) (n : ℕ → Dir) (d : Packet) (k : ℕ)
    (c : Bool) (a : ℕ) (s : Side) :
    readPoly p n (detPoly d k c a s) =
      (2^72 * (scaleN:ℝ)^2) * faceSign d p k c a s := by
  simp only [detPoly,mulPoly_read,surface_read,pair_read,faceSign]
  ring

end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.det_read
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.mulPoly_read
end

-- begin GraphStarIndex
section
/- Tying Thomson.Radix.Collection.price inputs to a single physical row. Checking membership alone
   is insufficient if a Thomson.Radix.Collection.price ID can refer to two different objects. -/
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725 Concrete725
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 5800000
set_option Elab.async false

theorem indexed {α : Type} {xs : List α} {index : α → ℕ} {N i : ℕ} {a : α}
    (ids : xs.map index = List.range N) (ha : a ∈ xs) (e : index a = i) :
    xs[i]? = some a := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp ha
  have kN : k < N := by
    have hx := congrArg List.length ids
    rw [List.length_map,List.length_range] at hx
    exact hx ▸ hk
  have h : index xs[k] = k := by
    have h1 := congrArg (fun l : List ℕ => l[k]?) ids
    have hk' : k < (xs.map index).length := by simpa using hk
    have kr : k < (List.range N).length := by simpa using kN
    change (xs.map index)[k]? = (List.range N)[k]? at h1
    rw [List.getElem?_eq_getElem hk',List.getElem?_eq_getElem kr] at h1
    simpa using h1
  rw [←e,h,List.getElem?_eq_getElem hk]

theorem localAt {i : ℕ} (t : Tables i) : G725Local.entries[i]? = some t.e :=
  indexed G725Local.all402.1 t.he t.ie

theorem globalAt {i : ℕ} (t : Tables i) : GlobalGram.ledger[i]? = some t.block :=
  indexed GlobalGram.all_prices.1 t.hb t.ib

theorem socAt {i : ℕ} (t : Tables i) : ExactSoc.rows[i]? = some t.soc :=
  indexed ExactSoc.all402.1 t.hr t.ir

theorem singleTable {i : ℕ} (s t : Tables i) : s = t := by
  have h1 := Option.some.inj ((localAt s).symm.trans (localAt t))
  have h2 := Option.some.inj ((globalAt s).symm.trans (globalAt t))
  have h3 := Option.some.inj ((socAt s).symm.trans (socAt t))
  cases s
  cases t
  simp only at h1 h2 h3
  subst_vars
  rfl

theorem chordIds : Array725.data.map Array725.Line.i = List.range 402 := by
  have h := congrArg (List.map Prod.snd) Array725.all_ok.1
  rw [List.map_map] at h
  exact h.trans (by decide +kernel)

theorem chordAt {i : ℕ} {r : Array725.Line} (hr : r ∈ Array725.data) (ri : r.i = i) :
    Array725.data[i]? = some r := indexed chordIds hr ri

theorem chartAt {g : SheetWave76725.CheckedGroup} (hg : g ∈ SheetWave76725.checked) :
    SheetWave76725.checked[g.key]? = some g :=
  indexed (xs := SheetWave76725.checked) (N := 76) (index := SheetWave76725.CheckedGroup.key)
    (by decide +kernel) hg rfl

end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.singleTable
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.chordAt
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.chartAt
end
