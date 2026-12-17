import ShellPhysicalKLCBase
import ShellPhysicalKLCombine
import ShellPhysicalKLCEarly
import ShellPhysicalKLCLate
import ShellPhysicalKLStencilData
namespace Thomson.PackedShell.Convolution
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 700000

def key (i j k l : ℕ) := 9261*i+(441*j+(21*l+k))
def tuple (i : ℕ) := (i/9261,(i/441)%21,i%21,(i/21)%21)
def digit (i : ℕ) (n : ℕ) : Prop :=
  i/9261 ≤ n ∧ (i/441)%21 ≤ n ∧ i%21 ≤ n ∧ (i/21)%21 ≤ n

def fits (n : ℕ) (v : R) := ∀ i, v i ≠ 0 → digit i.val n

def mon (i : ℕ) (u : Fin 4 → ℝ) :=
  (u 0)^(i/9261) * (u 1)^((i/441)%21) * (u 2)^(i%21) * (u 3)^((i/21)%21)
def atPt (v : R) (u : Fin 4 → ℝ) := ∑ i, v i * mon i.val u
def unpack (v : R) : Tensor :=
  fun i j k l => if h : key i j k l < dim then v ⟨_,h⟩ else 0

theorem key_of_tuple (i : ℕ) :
    key (i/9261) ((i/441)%21) (i%21) ((i/21)%21) = i := by unfold key;omega

theorem unpacked {i j k l : ℕ} (hi : i < 21) (hj : j < 21) (hk : k < 21) (hl : l < 21) :
    key i j k l < dim ∧ (key i j k l)/9261 = i ∧ ((key i j k l)/441)%21 = j ∧
    (key i j k l)%21 = k ∧ ((key i j k l)/21)%21 = l := by
  unfold key dim;omega

theorem unpack_bounds {p q : Bank} {v : R} (hp : FitsBank p) (hq : FitsBank q)
    (h : ∀ i, (coeff p i:ℝ) ≤ v i ∧ v i ≤ -(coeff q i:ℝ)) :
    bounds p q (unpack v) := by
  intro i hi j hj k hk l hl
  have hk' := (unpacked hi hj hk hl).1
  let m : Fin dim := ⟨key i j k l,hk'⟩
  have hu : 441*j+(21*l+k) < 9261 := by omega
  have eq (a : Bank) (ha : FitsBank a) : (coeff a m:ℝ) = read0 a i j k l := by
    change ((raw (join a) (9261*i+(441*j+(21*l+k))) - 2^50:ℤ):ℝ) = _
    rw [join_slot ha _ _ hi hu,raw,read0,val]
    unfold width
    push_cast
    rfl
  rw [unpack,dif_pos hk',←eq p hp,←eq q hq]
  exact ⟨(h m).1,le_neg.mpr (h m).2⟩

def box : (Fin 21 × Fin 21 × Fin 21 × Fin 21) ≃ Fin dim where
  toFun := fun ⟨i,j,k,l⟩ => ⟨key i.val j.val k.val l.val,
      (unpacked i.isLt j.isLt k.isLt l.isLt).1⟩
  invFun := fun n => (⟨n.val/9261,by have h := n.isLt; unfold dim at h; omega⟩,
    ⟨(n.val/441)%21,by omega⟩,⟨n.val%21,by omega⟩,⟨(n.val/21)%21,by omega⟩)
  left_inv := by
    rintro ⟨i,j,k,l⟩
    obtain ⟨_,a,b,c,d⟩ := unpacked i.isLt j.isLt k.isLt l.isLt
    exact Prod.ext (Fin.ext a) (Prod.ext (Fin.ext b) (Prod.ext (Fin.ext c) (Fin.ext d)))
  right_inv := by intro n;exact Fin.ext (key_of_tuple n.val)

theorem unpack_eval (v : R) (u : Fin 4 → ℝ) :
    poly (unpack v) (u 0) (u 1) (u 2) (u 3) = atPt v u := by
  unfold poly eval4 P line atPt
  rw [← Equiv.sum_comp box]
  simp only [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  obtain ⟨h,a,b,c,d⟩ := unpacked i.isLt j.isLt k.isLt l.isLt
  rw [unpack,dif_pos h,mon]
  change _ = v ⟨key i j k l,h⟩ * (_ ^ (key i j k l/9261) * _ ^ (key i j k l/441%21) *
    _ ^ (key i j k l%21) * _ ^ (key i j k l/21%21))
  rw [a,b,c,d]
  ring

theorem add_digits {i j a b : ℕ} (hi : digit i a) (hj : digit j b) (h : a+b ≤ 20) :
    i+j < dim ∧ digit (i+j) (a+b) ∧ (i+j)/9261 = i/9261+j/9261 ∧
    (i+j)/441%21 = i/441%21+j/441%21 ∧ (i+j)%21 = i%21+j%21 ∧
    (i+j)/21%21 = i/21%21+j/21%21 := by
  have a1 := Nat.add_le_add hi.1 hj.1
  have a2 := Nat.add_le_add hi.2.1 hj.2.1
  have a3 := Nat.add_le_add hi.2.2.1 hj.2.2.1
  have a4 := Nat.add_le_add hi.2.2.2 hj.2.2.2
  have hh : a+b < 21 := Nat.lt_succ_of_le h
  have hun := unpacked (a1.trans_lt hh) (a2.trans_lt hh) (a3.trans_lt hh) (a4.trans_lt hh)
  have key_add (w x y z c d e f : ℕ) : key (w+c) (x+d) (y+e) (z+f) =
      key w x y z + key c d e f := by
    simp only [key,Nat.mul_add]
    ac_rfl
  rw [key_add,key_of_tuple,key_of_tuple] at hun
  obtain ⟨h0,h1,h2,h3,h4⟩ := hun
  refine ⟨h0,?_,h1,h2,h3,h4⟩
  unfold digit
  rw [h1,h2,h3,h4]
  exact ⟨a1,a2,a3,a4⟩

theorem mon_mul {i j a b : ℕ} (hi : digit i a) (hj : digit j b)
    (h : a+b ≤ 20) (u : Fin 4 → ℝ) :
    mon (i+j) u = mon i u * mon j u := by
  obtain ⟨_,_,e,f,g,k⟩ := add_digits hi hj h
  unfold mon
  rw [e,f,g,k,pow_add,pow_add,pow_add,pow_add]
  ring

end
end Thomson.PackedShell.Convolution

namespace Thomson.PackedShell.Convolution
open Finset
noncomputable section
set_option maxHeartbeats 2400000

theorem fits_cut {a b : ℕ} {f g : R} (ha : fits a f) (hb : fits b g)
    (h : a+b ≤ 20) : fits (a+b) (cut f g) := by
  intro k hk
  by_contra hn
  apply hk
  unfold cut conv
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  split
  · rename_i he
    by_cases hi : f i = 0
    · rw [hi,zero_mul]
    by_cases hj : g j = 0
    · rw [hj,mul_zero]
    have hh := (add_digits (ha i hi) (hb j hj) h).2.1
    have e : i.val + j.val = k.val := congrArg Fin.val he
    exact (hn (e ▸ hh)).elim
  · rfl

theorem cut_eval {a b : ℕ} {f g : R} (ha : fits a f) (hb : fits b g)
    (h : a+b ≤ 20) (u : Fin 4 → ℝ) :
    atPt (cut f g) u = atPt f u * atPt g u := by
  let P : R := fun i => mon i.val u
  calc
    _ = ∑ k, conv f g k * pad P k := by
      rw [Fin.sum_univ_add]
      have one (i : Fin dim) : pad P (Fin.castAdd dim i) = P i := by simp [pad,i.isLt]
      have two (i : Fin dim) : pad P (Fin.natAdd dim i) = 0 := by simp [pad]
      simp only [one,two,mul_zero,sum_const_zero,add_zero]
      rfl
    _ = _ := by
      rw [conv_apply,atPt,atPt,Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases hi : f i = 0
      · rw [hi];ring
      by_cases hj : g j = 0
      · rw [hj];ring
      have hh : (plusIndex i j).val < dim := (add_digits (ha i hi) (hb j hj) h).1
      rw [pad,dif_pos hh]
      change _ * mon (i.val+j.val) u = _
      rw [mon_mul (ha i hi) (hb j hj) h]
      ring

theorem fits_sq {f : R} (hf : fits 6 f) : fits 12 (sq f) := by
  intro i hi
  exact fits_cut hf hf (by decide) i (fun he => hi (by rw [sq,he,zero_div]))

theorem sq_eval {f : R} (hf : fits 6 f) (u : Fin 4 → ℝ) :
    atPt (sq f) u = (atPt f u)^2 / grid := by
  simp only [atPt,sq,div_mul_eq_mul_div]
  rw [←Finset.sum_div]
  change atPt (cut f f) u / _ = _
  rw [cut_eval hf hf (by decide),pow_two]
  rfl
theorem atom_eval (u : Fin 4 → ℝ) : atPt (atom dim) u = 1 := by
  let k : Fin dim := ⟨0,by decide⟩
  have h (i : Fin dim) : i.val = 0 ↔ i = k := by rw [Fin.ext_iff]
  simp [atPt,atom,h,k,ite_mul,mon]

theorem price_eval {f g : R} (hf : fits 6 f) (hg : fits 8 g)
    (u : Fin 4 → ℝ) :
    atPt (pricePoly f g) u = (grid:ℝ) + 2 * ((atPt f u)^2 / grid * atPt g u) / grid := by
  rw [← sq_eval hf,← cut_eval (fits_sq hf) hg (by decide)]
  calc
    _ = (grid:ℝ)*atPt (atom dim) u + 2*atPt (cut (sq f) g) u/grid := by
      simp only [pricePoly,atPt,add_mul,div_mul_eq_mul_div,mul_assoc,Finset.sum_add_distrib,
        ← Finset.sum_div,← Finset.mul_sum]
    _ = _ := by rw [atom_eval,mul_one]

end
end Thomson.PackedShell.Convolution
#print axioms Thomson.PackedShell.Convolution.price_eval
namespace Thomson.PackedShell.Convolution
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 2000000

def scales (p : R) (H : ℝ) (q : (Fin 4 → ℝ) → ℝ) :=
  ∀ y : Fin 4 → ℝ, atPt p (fun i => y i / H) = grid*q y

theorem physical {x y z : Ends} {p q : Bank} {f g : R}
    {e : Entry} {H : ℝ} {Q : (Fin 4 → ℝ) → ℝ}
    (a : Certified x) (b : Certified y) (c : Certified z)
    (hp : FitsBank p) (hq : FitsBank q)
    (hxa : squareLo x y = true) (hxb : squareHi x y = true)
    (hya : lowPrice y z p = true) (hyb : highPrice y z q = true)
    (hf : Inside x f) (hg : Inside z g)
    (hhf : fits 6 f) (hhg : fits 8 g)
    (sf : scales f H Q) (sg : scales g H (fun y => dotMinorant e H y - 1)) :
    sourceInside e H p q Q := by
  refine ⟨unpack (pricePoly f g),unpack_bounds hp hq
    (price_inside a b c hp hq hxa hxb hya hyb hf hg),?_⟩
  intro t
  unfold scaled
  rw [unpack_eval (pricePoly f g) (fun i => t i/H),price_eval hhf hhg,
    sf t,sg t,grid]
  push_cast
  ring

end
end Thomson.PackedShell.Convolution

namespace Thomson.PackedShell.P02
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Convolution
set_option maxHeartbeats 2000000

theorem from_source {f g : R} {Q : (Fin 4 → ℝ) → ℝ}
    (hf : Inside q f) (hg : Inside neg g)
    (hhf : fits 6 f) (hhg : fits 8 g)
    (sf : scales f full Q) (sg : scales g full (fun y => dotMinorant (pick 2) full y - 1)) :
    sourceInside (pick 2) full P M Q :=
  physical (certified good_q) (certified good_sq) (certified good_neg) fitP fitM
    sq_low sq_high price_low price_high hf hg hhf hhg sf sg

end Thomson.PackedShell.P02
#print axioms Thomson.PackedShell.P02.from_source

namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000

def encloses (z : ℤ) (x : ℝ) := (z:ℝ) ≤ x*scale ∧ x*scale ≤ z+1

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]
theorem bot_pos : 0 < (bot:ℝ) := by norm_num [bot]
theorem top_pos : 0 < (top:ℝ) := by norm_num [top]

theorem radBound {x z d b : ℤ} (hz : 0 ≤ (z:ℝ)) (hd : 0 < (d:ℝ))
    (h : angle x z d b) : encloses b (x * Real.sqrt z / Real.sqrt d) := by
  have h1 := compareZ hd.le hz h.1
  have h2 := compareZ hz hd.le h.2
  push_cast at h1 h2
  have hp := Real.sqrt_pos.mpr hd
  rw [encloses,div_mul_eq_mul_div,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [h1,h2]

theorem angleBound {e : Entry} {u : Bin} (he : KL.valid e) (h : verified e u) :
    encloses u.c (cosine e) ∧ encloses u.s (sine e) ∧ encloses u.v (Real.sqrt 2) := by
  have H : 0 < ((N e.i*N e.j:ℤ):ℝ) := by
    rw [Int.cast_mul];exact mul_pos (N_pos _) (N_pos _)
  have a := radBound (by norm_num) H h.1
  have b := radBound (area_pos he).le H h.2.1
  have c := radBound (by norm_num) (by norm_num) h.2.2
  rw [cos_formula,sine,sin_square,Real.sqrt_div (area_pos he).le]
  rw [Int.cast_mul,Real.sqrt_mul (N_pos _).le] at a b
  rw [Real.sqrt_mul (N_pos _).le]
  simp only [Int.cast_one,Int.cast_ofNat,Real.sqrt_one,one_mul,mul_one,div_one] at a b c
  exact ⟨a,b,c⟩

theorem mult_encloses {a : ℤ} {z : ℝ} (h : encloses a z) (k : ℤ) :
    (left k a:ℝ) ≤ k * (z*scale) ∧ k * (z*scale) ≤ (right k a:ℝ) := by
  rw [left,right,Int.cast_min,Int.cast_max]
  push_cast
  rcases le_total 0 (k:ℝ) with hk|hk
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h.1 hk),
      (mul_le_mul_of_nonneg_left h.2 hk).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h.2 hk),
      (mul_le_mul_of_nonpos_left h.1 hk).trans (le_max_left _ _)⟩

def radius : ℝ := (top:ℝ)/bot
def value (c s r : ℝ) (t : Row) : ℝ :=
  ((t.a:ℝ)*c+(t.b:ℝ)*s+t.c+(t.r:ℝ)*r*radius)/t.d
def price (c s r : ℝ) (t : Row) :=
  (Convolution.grid:ℝ)*value c s r t * radius^deg t

theorem round_int {n d : ℤ} (hd : 0 < (d:ℝ)) :
    ((n/d:ℤ):ℝ)*d ≤ n ∧ (n:ℝ) ≤ ((-(-n/d):ℤ):ℝ)*d := by
  have h : 0 < d := by exact_mod_cast hd
  have le (u : ℤ) : u / d * d ≤ u := by
    exact Int.ediv_mul_le _ h.ne'
  constructor
  · exact_mod_cast le n
  · have hh : (-n/d:ℤ) * d ≤ -n := le (-n)
    rw [Int.cast_neg,neg_mul,le_neg]
    exact_mod_cast hh

theorem enclosure {e : Entry} {u : Bin} (he : KL.valid e) (h : verified e u)
    (t : Row) (hd : 0 < t.d) :
    (lo u t:ℝ) ≤ price (cosine e) (sine e) (Real.sqrt 2) t ∧
    price (cosine e) (sine e) (Real.sqrt 2) t ≤ (hi u t:ℝ) := by
  obtain ⟨C,S,V⟩ := angleBound he h
  have c := mult_encloses C t.a
  have s := mult_encloses S t.b
  have v := mult_encloses V t.r
  have hp := bot_pos
  have ht := top_pos
  have hs := scale_pos
  have hg : 0 < (Convolution.grid:ℝ) := by norm_num [Convolution.grid]
  have hx : 0 < (t.d:ℝ) := by exact_mod_cast hd
  have hp' : 0 < (den t:ℝ) := by unfold den;push_cast;positivity
  rw [lo,hi]
  have hf : price (cosine e) (sine e) (Real.sqrt 2) t * (den t:ℝ) =
      ((((t.a:ℝ)*(cosine e*scale)+(t.b:ℝ)*(sine e*scale)+t.c*scale)*bot+
        (t.r:ℝ)*(Real.sqrt 2*scale)*top)*Convolution.grid)*(top:ℝ)^deg t := by
    unfold den price value radius
    push_cast
    rw [div_pow]
    field_simp
  constructor <;> rw [← mul_le_mul_iff_left₀ hp',hf]
  · refine (round_int (n:=num left u t) hp').1.trans ?_
    unfold num;push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add (add_le_add c.1 s.1) le_rfl) hp.le)
      (mul_le_mul_of_nonneg_right v.1 ht.le)) hg.le) (pow_nonneg ht.le _)
  · refine le_trans ?_ (round_int (n:=num right u t) hp').2
    unfold num;push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add (add_le_add c.2 s.2) le_rfl) hp.le)
      (mul_le_mul_of_nonneg_right v.2 ht.le)) hg.le) (pow_nonneg ht.le _)

end
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.enclosure
namespace Thomson.PackedShell.Stencil
open Finset EarlyJet.Packed Convolution
noncomputable section
set_option maxHeartbeats 2100000

def coefs {α : Type} [Add α] [Zero α] (f : Row → α) : Tree → Fin dim → α
  | .tip t, k => if key t = k.val then f t else 0
  | .fork l r, k => coefs f l k + coefs f r k

def valueVector (c s r : ℝ) (t : Tree) : R := coefs (price c s r) t

theorem start_le_left (l r : Tree) : start (.fork l r) ≤ start l := min_le_left _ _
theorem start_le_right (l r : Tree) : start (.fork l r) ≤ start r := min_le_right _ _

theorem packet_fork (v : Row → ℕ) (l r : Tree) :
    packet v (.fork l r) = packet v l + packet v r := by
  simp only [packet,pack,start,Nat.shiftLeft_eq,add_mul,mul_assoc,←pow_add,
    ←Nat.left_distrib,Nat.sub_add_cancel (min_le_left _ _),Nat.sub_add_cancel (min_le_right _ _)]

theorem checks {t : Row} {u : Bin} {n : ℕ}
    (h : good n u (.tip t) = true) :
    deg t ≤ n ∧ 0 < t.d ∧ (lo u t).natAbs < 2^52 ∧ (hi u t).natAbs < 2^52 := by
  exact of_decide_eq_true h

theorem key_restrict {t : Row} {n : ℕ} (hn : n ≤ 8) (ht : deg t ≤ n) :
    key t < dim ∧ digit (key t) n ∧ ∀ u : Fin 4 → ℝ,
      mon (key t) u = u 0 ^ t.i * u 1 ^ t.j * u 2 ^ t.k * u 3 ^ t.l := by
  unfold deg at ht
  have he := unpacked (show t.i < 21 by omega) (show t.j < 21 by omega)
    (show t.k < 21 by omega) (show t.l < 21 by omega)
  unfold key
  change Convolution.key t.i t.j t.k t.l < dim ∧ digit (Convolution.key t.i t.j t.k t.l) n ∧
    ∀ u : Fin 4 → ℝ, mon (Convolution.key t.i t.j t.k t.l) u = _
  obtain ⟨a,b,c,d,e⟩ := he
  refine ⟨a,?_,?_⟩
  · unfold digit;rw [b,c,d,e];omega
  intro u;unfold mon;rw [b,c,d,e]

theorem tree_fits {t : Tree} {n : ℕ} {u : Bin} (hn : n ≤ 8) (ht : good n u t = true)
    (f : Row → ℝ) : fits n (coefs f t) := by
  induction t with
  | tip w =>
    intro k hk
    rw [coefs] at hk
    split at hk
    · rename_i he
      rw [← he];exact (key_restrict hn (checks ht).1).2.1
    · contradiction
  | fork a b ha hb =>
    rw [good,Bool.and_eq_true] at ht
    intro k hk
    rw [coefs] at hk
    by_cases h : coefs f a k = 0
    · rw [h,zero_add] at hk;exact hb ht.2 k hk
    · exact ha ht.1 k h

theorem tree_code {t : Tree} {n : ℕ} {u : Bin} (hn : n ≤ 8) (ht : good n u t = true)
    (f : Row → ℤ) :
    code base (coefs f t) = (packet (pos f) t:ℤ) - packet (minus f) t := by
  induction t with
  | tip w =>
    let k : Fin dim := ⟨key w,(key_restrict hn (checks ht).1).1⟩
    have eq (i : Fin dim) : key w = i.val ↔ k = i := by rw [Fin.ext_iff]
    have he : (Int.toNat (f w):ℤ) - Int.toNat (-f w) = f w := by omega
    simp only [code,coefs,eq,ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true,
      packet,pack,start,base,Nat.shiftLeft_eq,pow_mul,pos,minus]
    push_cast
    rw [← sub_mul,he]
  | fork a b ha hb =>
    rw [good,Bool.and_eq_true] at ht
    change code base (fun i => coefs f a i + coefs f b i) = _
    rw [code_plus,ha ht.1,hb ht.2,packet_fork,packet_fork]
    push_cast
    ring

def admissible (u : Bin) (f : Row → ℤ) := ∀ t : Row, f t = lo u t ∨ f t = hi u t

theorem tree_size {t : Tree} {n : ℕ} {u : Bin} {f : Row → ℤ}
    (ht : good n u t = true) (hf : admissible u f) (i : Fin dim) :
    |coefs f t i| ≤ (size t:ℤ) * 2^52 := by
  induction t with
  | tip w =>
    obtain ⟨_,_,p,q⟩ := checks ht
    rw [coefs,size]
    split
    · rcases hf w with h|h <;> rw [h,← Int.natCast_natAbs] <;> omega
    · norm_num
  | fork a b ha hb =>
    rw [good,Bool.and_eq_true] at ht
    rw [coefs,size,Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (ha ht.1) (hb ht.2))

theorem tree_fit {t : Tree} {n : ℕ} {u : Bin} {f : Row → ℤ}
    (ht : good n u t = true) (hn : size t ≤ 512) (hf : admissible u f) (i : Fin dim) :
    2 * |coefs f t i| < base := by
  have a := tree_size ht hf i
  unfold base width
  omega

theorem endpoints {t : Tree} {n : ℕ} {u : Bin} {x : Ends}
    (hn : n ≤ 8) (hx : Certified x) (h : replay n u x t) :
    coefs (lo u) t = intervalLo x ∧ coefs (hi u) t = intervalHi x := by
  obtain ⟨hs,hg,hl,hh,hp,hq⟩ := h
  constructor
  · apply code_injective base_pos _ _ (tree_fit hg hs (fun _ => Or.inl rfl))
    · intro i
      have a := hx.lp_size i
      have b := hx.hn_size i
      unfold intervalLo base width
      unfold Convolution.small at a b
      rw [abs_eq_max_neg];omega
    · unfold intervalLo
      rw [tree_code hn hg,hl,hh,code_minus,hx.lp_code,hx.hn_code]
  · apply code_injective base_pos _ _ (tree_fit hg hs (fun _ => Or.inr rfl))
    · intro i
      have a := hx.hp_size i
      have b := hx.ln_size i
      unfold intervalHi base width
      unfold Convolution.small at a b
      rw [abs_eq_max_neg];omega
    · unfold intervalHi
      rw [tree_code hn hg,hp,hq,code_minus,hx.hp_code,hx.ln_code]

end
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.endpoints
namespace Thomson.PackedShell.Stencil
open Finset EarlyJet.Packed Convolution
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain
noncomputable section
set_option maxHeartbeats 2600000

def treeValue (c s v : ℝ) (y : Fin 4 → ℝ) : Tree → ℝ
  | .tip p => value c s v p * (y 0 ^ p.i * y 1 ^ p.j * y 2 ^ p.k * y 3 ^ p.l)
  | .fork l r => treeValue c s v y l + treeValue c s v y r

theorem tree_inside {e : Entry} {t : Tree} {n : ℕ} {u : Bin}
    (he : KL.valid e) (hu : verified e u) (h : good n u t = true)
    (i : Fin dim) :
    ((coefs (lo u) t i:ℤ):ℝ) ≤ coefs (price (cosine e) (sine e) (Real.sqrt 2)) t i ∧
    coefs (price (cosine e) (sine e) (Real.sqrt 2)) t i ≤ ((coefs (hi u) t i:ℤ):ℝ) := by
  induction t with
  | tip w =>
    simp only [coefs]
    split
    · exact enclosure he hu w (checks h).2.1
    · norm_num
  | fork l r hl hr =>
    rw [good,Bool.and_eq_true] at h
    simp only [coefs,Int.cast_add]
    exact ⟨add_le_add (hl h.1).1 (hr h.2).1,add_le_add (hl h.1).2 (hr h.2).2⟩

theorem inside {e : Entry} {t : Tree} {n : ℕ} {u : Bin} {x : Ends}
    (he : KL.valid e) (hu : verified e u) (hn : n ≤ 8) (hx : Certified x)
    (h : replay n u x t) :
    Inside x (valueVector (cosine e) (sine e) (Real.sqrt 2) t) := by
  obtain ⟨ha,hb⟩ := endpoints hn hx h
  intro i
  rw [← ha,←hb]
  exact tree_inside he hu h.2.1 i

theorem scales_price (c s v : ℝ) (p : Row) (y : Fin 4 → ℝ) :
    price c s v p *
      ((y 0/radius)^p.i * (y 1/radius)^p.j * (y 2/radius)^p.k * (y 3/radius)^p.l)
    = (grid:ℝ)*value c s v p * ((y 0)^p.i * (y 1)^p.j * (y 2)^p.k * (y 3)^p.l) := by
  have h : radius ≠ 0 := (div_pos top_pos bot_pos).ne'
  rw [price,deg,pow_add,pow_add,pow_add,div_pow,div_pow,div_pow,div_pow]
  field_simp

theorem tree_eval {t : Tree} {n : ℕ} {u : Bin} (hn : n ≤ 8) (h : good n u t = true)
    (c s v : ℝ) (y : Fin 4 → ℝ) :
    atPt (coefs (price c s v) t) (fun i => y i / radius) = grid * treeValue c s v y t := by
  induction t with
  | tip w =>
    have ht := key_restrict hn (checks h).1
    let k : Fin dim := ⟨key w,ht.1⟩
    have eq (i : Fin dim) : key w = i.val ↔ k = i := by rw [Fin.ext_iff]
    simp only [atPt,coefs,eq,ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true,treeValue]
    change price c s v w * mon (key w) _ = _
    rw [ht.2.2,scales_price,mul_assoc]
  | fork l r hl hr =>
    rw [good,Bool.and_eq_true] at h
    rw [treeValue,mul_add,←hl h.1,←hr h.2]
    simp only [atPt,coefs,add_mul,sum_add_distrib]

end
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.tree_eval
