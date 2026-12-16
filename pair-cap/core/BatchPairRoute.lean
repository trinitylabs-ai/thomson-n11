import BatchPairRouteMap
import BatchPairSieve
import BatchPairSums
import PairModelRouteTally
import PairModelRouteScatter
import ScatterSound
import PairModelRouteGroups
import BatchPairKron

-- Begin PairModelRoutePull.lean

namespace Thomson.DigitRoute
open Thomson.Radix Thomson.Radix.Sieve
noncomputable section
set_option maxHeartbeats 2000000

structure Routed (s : Settings) (u : Image) : Prop where
  safe : s.a < s.w
  key : u.keys = s.keys
  net : sound s.w u.g
  check : ∀ i < s.n, checkRoute s.w u i = true

theorem Routed.addressed {s : Settings} {u : Image} (h : Routed s u)
    {i : ℕ} (hi : i < s.n) :
    path s.w u.g i = address u.p (mon s.keys i) ∧
    inv u.back (address u.p (mon s.keys i)) = i := by
  simpa only [checkRoute,h.key,Bool.and_eq_true,beq_iff_eq] using h.check i hi

theorem routed {s : Settings} {u : Image} (h : Routed s u)
    {x : ℕ} (hx : Panel.fits s.w s.a s.n x = true) :
    run s.w u.g x =
    ((List.range s.n).map fun i =>
      packet s.w (address u.p (mon s.keys i)) (Panel.digit s.w x i)).sum := by
  refine run_eq_sum h.safe hx h.net (fun _ hi => (h.addressed hi).1) ?_
  intro i hi j hj he
  exact (h.addressed hi).2.symm.trans
    ((congrArg (inv u.back) he).trans (h.addressed hj).2)

end
end Thomson.DigitRoute

-- Begin PairModelRouteCost.lean

namespace Thomson.DigitRoute
open Thomson.Radix Thomson.Radix.Sieve Thomson.Radix.Ideal
noncomputable section
set_option maxHeartbeats 2000000

def vector (s : Settings) (x : ℕ) (L : List ℕ) : Poly :=
  L.map fun i => (mon s.keys i,Panel.read s.w s.a x i)

def spectrum (w : ℕ) (s : Settings) (p : Plane) (L : List ℕ) (x : ℕ) : ℤ :=
  ((L.map fun i =>
    packet w (address p (mon s.keys i)) (Panel.digit s.w x i)).sum : ℕ)

theorem spectrum_correct (w : ℕ) (s : Settings) (p : Plane) (hs : s.a < s.w)
    (x : ℕ) (L : List ℕ) (hL : ∀ i ∈ L, i < s.n) :
    raw p (2^w) (vector s x L) ≡
      spectrum w s p L x - spectrum w s p L (zeroPack s) [ZMOD modulus p (2^w)] := by
  induction L with
  | nil => simp [raw,vector,spectrum,Int.ModEq]
  | cons i L ih =>
    have e := ih (fun j hj => hL j (List.mem_cons_of_mem i hj))
    have he : Panel.digit s.w (zeroPack s) i = 2^s.a := by
      rw [zeroPack,Nat.one_shiftLeft,uniform_tile (by omega)]
      exact digit_of_zero hs (hL i List.mem_cons_self)
    have h := ((cyclic p (2^w) (Sieve.lin p (mon s.keys i))).mul_left (Panel.read s.w s.a x i)).add e
    apply h.trans
    exact congrArg (fun z : ℤ => z % modulus p (2^w)) (by
      simp only [spectrum,List.map_cons,List.sum_cons,he,Nat.cast_add,Panel.read,packet,
      Nat.shiftLeft_eq,pow_mul,address,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      ring)

theorem vector_amount (s : Settings) (x : ℕ) (ha : s.a < s.w)
    (hx : fits s x = true) (L : List ℕ) (hL : ∀ i ∈ L, i < s.n) :
    amount (vector s x L) ≤ L.length*2^s.a := by
  rw [fits_as_panel ha] at hx
  induction L with
  | nil => simp [amount,vector]
  | cons i L ih =>
    have hh := Panel.read_bound ha hx (hL i List.mem_cons_self)
    have hi : (Panel.read s.w s.a x i).natAbs ≤ 2^s.a := by
      have hcast : ((Panel.read s.w s.a x i).natAbs:ℤ) ≤ ((2^s.a:ℕ):ℤ) := by simpa using hh
      exact_mod_cast hcast
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add hi (ih fun j hj => hL j (List.mem_cons_of_mem i hj))

def part (s : Settings) (x : ℕ) := vector s x (List.range s.n)

theorem part_hom {s : Settings} {u : Image} (h : Routed s u) (x : ℕ)
    (hx : fits s x = true) :
    raw u.p (2^s.w) (part s x) ≡ (run s.w u.g x : ℤ) - run s.w u.g (zeroPack s)
      [ZMOD modulus u.p (2^s.w)] := by
  have eq := spectrum_correct s.w s u.p h.safe x (List.range s.n)
    (fun _ hi => List.mem_range.mp hi)
  rw [fits_as_panel h.safe] at hx
  have hz : Panel.fits s.w s.a s.n (zeroPack s) = true := by
    rw [zeroPack,Nat.one_shiftLeft,uniform_tile (Nat.lt_of_le_of_lt (Nat.zero_le _) h.safe)]
    exact panel_zero h.safe
  rw [routed h hx,routed h hz]
  exact eq

def sqs (s : Settings) : List ℕ → Poly
  | [] => []
  | x::xs => mul (part s x) (part s x) ++ sqs s xs

theorem sqs_nn (s : Settings) (xs : List ℕ) (r : Angles) :
    0 ≤ evaluate (ev · r) (sqs s xs) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [sqs,eval_add,eval_mul _ _ _ (fun a b => ev_mul a b r)]
    exact add_nonneg (mul_self_nonneg _) ih

theorem sqs_generic {s : Settings} {w : ℕ} {p : Plane} (h : s.a < s.w) {xs : List ℕ}
    (Y : ℕ → ℤ) (hy : ∀ x, fits s x = true →
      raw p (2^w) (part s x) ≡ Y x [ZMOD modulus p (2^w)])
    (hx : xs.all (fits s) = true) (hd : ∀ i < s.n, checkDeg s i = true) :
    under (s.d+s.d) (sqs s xs) ∧
    amount (sqs s xs) ≤ xs.length * (s.n*2^s.a)^2 ∧
    raw p (2^w) (sqs s xs) ≡ (xs.map (fun x => Y x ^ 2)).sum
        [ZMOD modulus p (2^w)] := by
  induction xs with
  | nil => simp [sqs,under,amount,raw,Int.ModEq]
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hx
    obtain ⟨ha,hb,hc⟩ := ih hx.2
    have hu : under s.d (part s x) := by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
      exact of_decide_eq_true (hd i (List.mem_range.mp hi))
    rw [sqs]
    refine ⟨under_add (under_mul hu hu) ha,?_,?_⟩
    · have hm := vector_amount s x h hx.1 (List.range s.n) (fun _ hi => List.mem_range.mp hi)
      rw [List.length_range] at hm
      rw [amount_add,amount_mul,List.length_cons,Nat.succ_mul,Nat.add_comm _ ((s.n*2^s.a)^2)]
      exact Nat.add_le_add (by rw [pow_two]; exact Nat.mul_le_mul hm hm) hb
    · rw [raw_add,raw_mul,List.map_cons,List.sum_cons,pow_two]
      have hc' := hy x hx.1
      exact (hc'.mul hc').add hc

theorem sqs_exact {s : Settings} {u : Image} (h : Routed s u) {xs : List ℕ}
    (hx : xs.all (fits s) = true) (hd : ∀ i < s.n, checkDeg s i = true) :
    under (s.d+s.d) (sqs s xs) ∧
    amount (sqs s xs) ≤ xs.length * (s.n*2^s.a)^2 ∧
    raw u.p (2^s.w) (sqs s xs) ≡ total s.w u (run s.w u.g (zeroPack s)) xs
        [ZMOD modulus u.p (2^s.w)] := by
  exact sqs_generic h.safe (fun x => (run s.w u.g x:ℤ)-run s.w u.g (zeroPack s))
    (part_hom h) hx hd

end
end Thomson.DigitRoute

-- Begin PairModelRouteBundle.lean
namespace Thomson.DigitRoute
open Thomson.Radix Thomson.Radix.Sieve Thomson.Radix.Ideal
open Thomson.PairEdge Thomson.PairModel
noncomputable section
set_option maxHeartbeats 2000000

/-- This interface allows a verifier to use private arithmetic inputs
and expose only the existence of a polynomial with three exact images. -/
def Lift (h : Atlas) (w d m : ℕ) (r : Plane → ℤ) :=
  ∃ z : Poly, under d z ∧ amount z ≤ m ∧
    (∀ f, Member h f → raw f (2^w) z ≡ r f [ZMOD modulus f (2^w)]) ∧
    ∀ v, 0 ≤ evaluate (ev · v) z

theorem lift_raw {h : Atlas} {s : Settings} {xs : List ℕ}
    {r : Plane → ℤ} (hd : ∀ i < s.n, checkDeg s i = true)
    (hx : xs.all (fits s) = true)
    (ht : ∀ f, Member h f → ∃ u : Image, u.p = f ∧ Routed s u ∧
      paid s.w u (run s.w u.g (zeroPack s)) xs = r f) :
    Lift h s.w (s.d+s.d) (xs.length * (s.n*2^s.a)^2) r := by
  obtain ⟨u,_,hu,_⟩ := ht h.a (.inl rfl)
  obtain ⟨ha,hb,_⟩ := sqs_exact hu hx hd
  refine ⟨sqs s xs,ha,hb,?_,sqs_nn s xs⟩
  intro f hf
  obtain ⟨v,rfl,hv,hk⟩ := ht f hf
  apply (sqs_exact hv hx hd).2.2.trans
  rw [← hk,paid]
  simp only [Nat.one_shiftLeft,pow_mul,Nat.cast_pow]
  exact (Int.mod_modEq _ _).symm

theorem lift_merge {h : Atlas} {w d a b : ℕ} {r t z : Plane → ℤ}
    (hx : Lift h w d a r) (hy : Lift h w d b t)
    (ht : ∀ f, Member h f → r f + t f ≡ z f [ZMOD modulus f (2^w)]) :
    Lift h w d (a+b) z := by
  obtain ⟨u,hu,mu,pu,eu⟩ := hx
  obtain ⟨v,hv,mv,pv,ev'⟩ := hy
  refine ⟨u++v,under_add hu hv,by rw [amount_add]; exact Nat.add_le_add mu mv,?_,?_⟩
  · intro f hf
    rw [raw_add]
    exact ((pu f hf).add (pv f hf)).trans (ht f hf)
  · intro r
    rw [eval_add]
    exact add_nonneg (eu r) (ev' r)

theorem lift_price {h : Atlas} (hh : approved h = true)
    {w da db dc ma mb mc : ℕ} {r t k : Plane → ℤ} {v : Poly}
    (ha : Lift h w da ma r) (hb : Lift h w db mb t) (hc : Lift h w dc mc k)
    (hd : da ≤ 16 ∧ db ≤ 14 ∧ dc ≤ 13) (hv : under 16 v)
    (hm : ma + amount edge*mb + amount triangle*mc + amount v + 1 < 2^w)
    (hk : ∀ f, Member h f → 0 < f.q ∧
        r f + raw f (2^w) edge * t f + raw f (2^w) triangle * k f ≡
        raw f (2^w) v [ZMOD modulus f (2^w)])
    {p : Config} (hs : OnUnitSphere p) (l : Inj 4) :
    0 ≤ evaluate (ev · (angles p l)) v := by
  obtain ⟨A,hd₁,hx,hr,en₁⟩ := ha
  obtain ⟨B,hd₂,hy,ht,en₂⟩ := hb
  obtain ⟨C,hd₃,hz,hk',en₃⟩ := hc
  let z := A ++ mul edge B ++ mul triangle C
  have hbound : under 16 z := by
    apply under_add
    · apply under_add
      · intro a h; exact (hd₁ a h).trans hd.1
      · intro a h; exact (under_mul edge_degree hd₂ a h).trans (by omega)
    · intro a h; exact (under_mul triangle_degree hd₃ a h).trans (by omega)
  have hmass : amount z + amount v + 1 < 2^w := by
    unfold z
    rw [amount_add,amount_add,amount_mul,amount_mul]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hx
      (Nat.mul_le_mul_left _ hy)) (Nat.mul_le_mul_left _ hz)) le_rfl) le_rfl) hm
  have hraw : ∀ f, Member h f → 0 < f.q ∧ raw f (2^w) z ≡ raw f (2^w) v [ZMOD modulus f (2^w)] := by
    intro f hf
    obtain ⟨hF,hV⟩ := hk f hf
    refine ⟨hF,?_⟩
    unfold z
    rw [raw_add,raw_add,raw_mul,raw_mul]
    exact (((hr f hf).add ((ht f hf).mul_left _)).add ((hk' f hf).mul_left _)).trans hV
  have he : 0 ≤ evaluate (ev · (angles p l)) edge := by
    have h1 : -1 ≤ dt p (l 0,l 1) ∧ dt p (l 0,l 1) ≤ 1 := dot_bounds (hs _) (hs _)
    norm_num [evaluate,ev,angles,edge]
    exact abs_le.mpr h1
  have hg : 0 ≤ evaluate (ev · (angles p l)) triangle := by
    have h1 := physical_gram hs (l 0,l 1,l 2)
    unfold PairModel.gram at h1
    norm_num [evaluate,ev,angles,triangle]
    nlinarith only [h1]
  rw [← recover hh _ _ hbound hv hmass hraw (angles p l)]
  unfold z
  rw [eval_add,eval_add,eval_mul _ _ _ (fun x y => ev_mul x y _),
    eval_mul _ _ _ (fun x y => ev_mul x y _)]
  exact add_nonneg (add_nonneg (en₁ _) (mul_nonneg he (en₂ _))) (mul_nonneg hg (en₃ _))

end
end Thomson.DigitRoute
#print axioms Thomson.DigitRoute.lift_price

-- Begin PairModelRouteCollect.lean

namespace Thomson.DigitRoute
open Thomson.Radix Thomson.Radix.Sieve
noncomputable section
set_option maxHeartbeats 1500000

structure Aligned (h : Atlas) (s : Settings) (v : Directions) : Prop where
  choice : Distinct h
  aa : v.a.p = h.a
  bb : v.b.p = h.b
  cc : v.c.p = h.c
  a : Routed s v.a
  b : Routed s v.b
  c : Routed s v.c
  keys : Holds (checkDeg s) s.n

theorem frame_eq (w : ℕ) (p : Plane) : frame w p = modulus p (2^w) := by
  simp [frame,modulus,Nat.one_shiftLeft,pow_mul]

theorem collected {h : Atlas} {s : Settings} {v : Directions} {x : Triple}
    (hv : Aligned h s v) (hx : Origin s v x) {n : ℕ} {r : Triple}
    (ht : Tally s v x n r) :
    Lift h s.w (s.d+s.d) (n * (s.n*2^s.a)^2) (matchArm h r) := by
  induction ht with
  | @part n r data hd =>
    rw [← hd.length]
    apply lift_raw hv.keys hd.fit
    intro f hf
    rcases hf with rfl|rfl|rfl
    · exact ⟨v.a,hv.aa,hv.a,by rw [hx.a,hd.a,ay]⟩
    · exact ⟨v.b,hv.bb,hv.b,by rw [hx.b,hd.b,by' hv.choice]⟩
    · exact ⟨v.c,hv.cc,hv.c,by rw [hx.c,hd.c,cy hv.choice]⟩
  | add _ _ hp hi hj =>
    rw [Nat.add_mul]
    apply lift_merge hi hj
    intro f hf
    rcases hf with rfl|rfl|rfl
    · have he := hp.a
      rw [frame_eq,hv.aa] at he
      rw [ay,ay,ay,← he]
      exact (Int.mod_modEq _ _).symm
    · have he := hp.b
      rw [frame_eq,hv.bb] at he
      simp only [by' hv.choice,← he]
      exact (Int.mod_modEq _ _).symm
    · have he := hp.c
      rw [frame_eq,hv.cc] at he
      simp only [cy hv.choice,← he]
      exact (Int.mod_modEq _ _).symm

end
end Thomson.DigitRoute
#print axioms Thomson.DigitRoute.collected

-- Begin PairModelRouteScatterSound.lean

namespace Thomson.DigitRoute.Compact
open Thomson.Radix Thomson.Radix.Sieve
noncomputable section
set_option maxHeartbeats 1800000

theorem realized (w : ℕ) {s : Settings} {t : Map} (h : fitsMap s t = true) (x : ℕ) :
    (Scatter.apply s.w w t.a x:ℤ) = spectrum w s t.p (List.range s.n) x := by
  unfold Scatter.apply
  rw [Scatter.fast_realize (f:=fun j => address t.p (mon s.keys j)) h]
  rfl

theorem projection (w : ℕ) {s : Settings} {t : Map} (h : fitsMap s t = true)
    (ha : s.a < s.w) (x : ℕ) :
    raw t.p (2^w) (part s x) ≡
      (Scatter.apply s.w w t.a x : ℤ) - Scatter.apply s.w w t.a (zeroPack s)
      [ZMOD modulus t.p (2^w)] := by
  rw [realized w h,realized w h]
  exact spectrum_correct w s t.p ha x _ (fun _ hi => List.mem_range.mp hi)

structure Aligned (h : Atlas) (s : Settings) (v : Triplet) : Prop where
  fields : Distinct h
  safe : s.a < s.w
  aa : v.a.p = h.a
  bb : v.b.p = h.b
  cc : v.c.p = h.c
  a : fitsMap s v.a = true
  b : fitsMap s v.b = true
  c : fitsMap s v.c = true
  keys : Holds (checkDeg s) s.n

theorem reflected (w : ℕ) {s : Settings} {t : Map} (h : fitsMap s t = true)
    {xs : List ℕ} (ha : s.a < s.w) (hb : xs.all (fits s) = true)
    (hc : Holds (checkDeg s) s.n) :
    under (s.d+s.d) (sqs s xs) ∧
    amount (sqs s xs) ≤ xs.length * (s.n*2^s.a)^2 ∧
    raw t.p (2^w) (sqs s xs) ≡
      total w s t (Scatter.apply s.w w t.a (zeroPack s)) xs
      [ZMOD modulus t.p (2^w)] := by
  obtain ⟨hd,hm,hr⟩ := sqs_generic (w:=w) (p:=t.p) ha _ (fun x _ => projection w h ha x) hb hc
  refine ⟨hd,hm,hr.trans ?_⟩
  unfold total
  rw [← show frame w t.p = _ from frame_eq w t.p]
  exact (Int.mod_modEq _ _).symm

theorem collected {h : Atlas} {w : ℕ} {s : Settings} {v : Triplet} {x r : Triple} {n : ℕ}
    {data : List ℕ} (hv : Aligned h s v) (hx : Origin w s v x)
    (ht : Payment w s v x n r data) :
    Lift h w (s.d+s.d) (n * (s.n*2^s.a)^2) (matchArm h r) := by
  obtain ⟨hd,hm,ha⟩ := reflected w hv.a hv.safe ht.fit hv.keys
  rw [← ht.length]
  refine ⟨sqs s data,hd,hm,?_,sqs_nn s data⟩
  intro f hf
  rcases hf with rfl|rfl|rfl
  · rw [hx.a,ht.a,hv.aa] at ha
    rw [ay]
    exact ha
  · have hb := (reflected w hv.b hv.safe ht.fit hv.keys).2.2
    rw [hx.b,ht.b,hv.bb] at hb
    rw [by' hv.fields]
    exact hb
  · have hc := (reflected w hv.c hv.safe ht.fit hv.keys).2.2
    rw [hx.c,ht.c,hv.cc] at hc
    rw [cy hv.fields]
    exact hc

end
end Thomson.DigitRoute.Compact

-- Begin PairModelRouteGroupsSound.lean

namespace Thomson.DigitRoute
open Thomson.Radix Thomson.Radix.Sieve Thomson.Radix.Ideal Thomson.Radix.Collection.B6
open Thomson.PairModel Thomson.PairEdge Finset
noncomputable section
set_option maxHeartbeats 1800000

theorem visible_eq (s : Sieve.Job) (u : Sheet) : visible s u = sheet s u := by
  have h₁ (n c : ℕ) : seg' s.w s.a n c = seg s.w s.a n c := by
    induction n generalizing c with
    | zero => rfl
    | succ n ih => rw [seg',seg,ih] <;> rfl
  have h₂ (n : ℕ) (c : List ℕ) : strip' s.w s.a n c = strip s.w s.a n c := by
    induction c generalizing n with
    | nil => rfl
    | cons a c ih => rw [strip',strip,h₁,ih] <;> rfl
  have h₃ (n : ℕ) (c : Kron.Crop) : box' s.w s.a n c = Sieve.box s.w s.a n c := by
    induction c generalizing n with
    | nil => rfl
    | cons a c ih => rw [box',Sieve.box,h₂,ih] <;> rfl
  unfold visible sheet patch
  simp only [h₃] <;> rfl

theorem fee_eq (w : ℕ) (v : Vec) : fee w v = code (2^w) v := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    obtain ⟨i,c⟩ := t
    rw [fee,code,ih,Int.shiftLeft_eq,pow_mul]
    push_cast; rfl

theorem book_column {v : Stream} {r : ℕ} (hv : book r v = true) :
    mass (column r v) = amount v ∧
    ∀ p : Config, ∀ e : Edge, value (DX p e) (column r v) = evaluate (avg p) v := by
  induction v generalizing r with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons z v ih =>
    obtain ⟨a,x⟩ := z
    rw [book,Bool.and_eq_true] at hv
    obtain ⟨hm,hc⟩ := ih hv.2
    rw [column]
    refine ⟨by rw [mass,hm,amount],?_⟩
    intro p e
    have h := validated p e a _ hv.1
    rw [show r%2^24%4096=r%4096 from Nat.mod_mod_of_dvd r (by decide)] at h
    rw [value,evaluate,h,hc]

theorem Checkout.reflect {w : ℕ} {s : Sieve.Job} {u : Sheet} {q : ℤ}
    (h : Checkout w s u q) :
    admissible s u = true ∧ ∃ v : Vec, code (2^w) v = q ∧ mass v = amount (sheet s u) ∧
      ∀ p : Config, ∀ e : Edge, value (DX p e) v = evaluate (avg p) (sheet s u) := by
  induction h with
  | @first u r q hr =>
    obtain ⟨ha,hb,hc⟩ := hr
    rw [visible_eq] at hb hc
    rw [fee_eq] at hc
    exact ⟨ha,_,hc,book_column hb⟩
  | @merge u v x y z _ _ he hu hv =>
    obtain ⟨ha,A,hx,hm,hp⟩ := hu
    obtain ⟨hb,B,hy,hn,hq⟩ := hv
    refine ⟨?_,A++B,?_,?_,?_⟩
    · rw [admissible,List.all_append,Bool.and_eq_true]
      exact ⟨ha,hb⟩
    · rw [Kron.code_append,hx,hy,he]
    · simp only [Kron.mass_append,hm,hn,sheet,List.flatMap_append,amount_add]
    · intro p e
      simp only [value_append,hp,hq,sheet,List.flatMap_append,eval_add]

theorem Amount.reflect {p : Plane} {s : Sieve.Job} {u : Sheet} {q : ℤ}
    (h : Amount p s u q) : amountSheet p s u ≡ q [ZMOD modulus p (2^s.w)] := by
  induction h with
  | first u x hx =>
    have hr := route_ok p s 5 0 ((p.q+1)/2) u (fun z _ => Nat.zero_le _)
    simp only [mul_zero,pow_zero,mul_one] at hr
    rw [← hx,svalue,hr,cycle]
    exact (Int.mod_modEq _ _).symm
  | merge _ _ hxy hx hy =>
    rw [amountSheet,List.map_append,List.sum_append,← hxy,cycle]
    exact (hx.add hy).trans (Int.mod_modEq _ _).symm

theorem mean {p : Config} (v : Poly) :
    evaluate (avg p) v = orbit (fun i => evaluate (ev · (angles p i)) v) := by
  induction v with
  | nil => simp [evaluate,orbit]
  | cons t v ih =>
    obtain ⟨a,c⟩ := t
    rw [evaluate,ih]
    simp only [avg,evaluate,orbit,sum_add_distrib,← mul_sum]
    ring

theorem price_vector {p : Config} {e : Edge} {w : ℕ} {s : Sieve.Job} {u : Sheet}
    {q : ℤ} {v : Vec} {Q D : ℕ} (hq : 0 < Q) (hd : 0 < D)
    (h : Checkout w s u q) (hs : s.a < s.w)
    (hm : mass (scale D v) + Q*(u.length*(s.n^3*2^s.a)) < 2^w)
    (hx : code (2^w) (scale D v) = Q*q)
    (hp : ∀ i : Inj 4, 0 ≤ evaluate (ev · (angles p i)) (sheet s u)) :
    0 ≤ value (DX p e) v := by
  obtain ⟨ha,z,hz,hmz,hp'⟩ := h.reflect
  have hh := (sheet_correct (⟨1,1,1,1,0⟩) hs ha).2.1
  have hc : certificate (2^w) (scale D v) (scale Q z) := by
    unfold certificate
    rw [Kron.mass_scale (Q:ℤ),Int.natAbs_natCast,hx,Kron.code_scale,hz]
    exact ⟨lt_of_le_of_lt (Nat.add_le_add le_rfl
      (Nat.mul_le_mul_left Q (hmz.le.trans hh))) hm,rfl⟩
  have he := Radix.sound hc (DX p e)
  rw [value_scale,value_scale,hp',mean] at he
  have hz' : 0 ≤ orbit (fun i : Inj 4 => evaluate (ev · (angles p i)) (sheet s u)) :=
    div_nonneg (sum_nonneg (fun i _ => hp i)) (by positivity)
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < ((D:ℤ):ℝ) by positivity)
  rw [he]
  exact mul_nonneg (by positivity) hz'

end
end Thomson.DigitRoute

-- Begin PairModelRouteFinal.lean

/-! The physical localizer implication for a D4 arm.  The proof
composes signed-plane matching with physical nonnegativity and then
pushes the ordered quadruple average down to orbit slots. -/
namespace Thomson.DigitRoute
open Thomson.Radix Thomson.Radix.Sieve Thomson.Radix.Ideal
open Thomson.PairEdge Thomson.PairModel Thomson.Radix.Collection
noncomputable section
set_option maxHeartbeats 1800000

theorem local4 {h : Atlas} (hh : approved h = true)
    {s : Sieve.Job} (hn : s.n ≤ 17) (hs : s.a < s.w)
    {da db dc ma mb mc : ℕ} {r t k : Plane → ℤ}
    (ha : Lift h s.w da ma r) (hb : Lift h s.w db mb t) (hc : Lift h s.w dc mc k)
    (hd : da ≤ 16 ∧ db ≤ 14 ∧ dc ≤ 13)
    {u : Sheet} {q : ℤ} {y : Arm} {w D : ℕ}
    (hq : 0 < D) (hp : Checkout w s u q)
    (hm : ma + amount edge*mb + amount triangle*mc + u.length*(s.n^3*2^s.a) + 1 < 2^s.w)
    (hk : ∀ f, Member h f → 0 < f.q ∧ ∃ z : ℤ, Amount f s u z ∧
        r f + raw f (2^s.w) edge * t f + raw f (2^s.w) triangle * k f ≡
        z [ZMOD modulus f (2^s.w)])
    (hx : mass (scale D y.2) + u.length*(s.n^3*2^s.a) < 2^w)
    (hy : code (2^w) (scale D y.2) = q)
    {p : Config} (hu : OnUnitSphere p) (e : Edge) : 0 ≤ price (B6.DX p e) y := by
  have adm := hp.reflect.1
  have hc' := sheet_correct h.a hs adm
  have hv : under 16 (sheet s u) := by
    intro z hz
    have h' := hc'.1 z hz
    omega
  have hsmall : ma + amount edge*mb + amount triangle*mc + amount (sheet s u) + 1 < 2^s.w :=
    lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add le_rfl hc'.2.1) le_rfl) hm
  have price_local : ∀ i : Inj 4, 0 ≤ evaluate (ev · (angles p i)) (sheet s u) := by
    intro i
    apply lift_price hh ha hb hc hd hv hsmall _ hu i
    intro f hf
    obtain ⟨hfq,z,hz,hz'⟩ := hk f hf
    exact ⟨hfq,hz'.trans (Int.ModEq.symm (((sheet_correct f hs adm).2.2).trans hz.reflect))⟩
  apply div_nonneg _ (by positivity)
  exact price_vector (Q:=1) (by decide) hq hp hs (by simpa using hx)
    (by simpa using hy) price_local

end
end Thomson.DigitRoute
#print axioms Thomson.DigitRoute.local4
