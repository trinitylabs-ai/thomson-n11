import Deg78.Core7

/-! # Degree-8 core (Claude, 2026-12-11)

The shared semantic layer, bridges and convex-turn files come from the degree-7 core module; this module adds only the degree-8 star instance and its bridges. -/

/-! # The star instance, part 2 (degree 8): samples, the moment vector, moment semantics

Claude, 2026-12-11. A degree-8 star has a centre `P`, its link `c 0 … c 7` in cyclic order and two
outside sites `o 0, o 1`. Chord types (scheme order): `0 C` spokes to the link, `1 O` spokes to the
outside, `2..5 s1..s4` link pairs at cyclic offset `d` (both orientations), `6 co`, `7 oo`.
The moment vector `yv` is defined from these samples; `momsem8` proves that every moment row of the
scheme (`Scheme.mom`) evaluates to its average, given only that all sample dots are `< 1`. -/

namespace Thomson.StarInst
open Thomson.Sem Thomson.Star Finset
open Thomson.DualCert (Row rval PSDn ext)

structure Star8 where
  P : V3
  c : Fin 8 → V3
  o : Fin 2 → V3

def m8 (m : ℕ) : Fin 8 := ⟨m % 8, Nat.mod_lt _ (by norm_num)⟩

namespace Star8
variable (s : Star8)
def cy (m : ℕ) : V3 := s.c (m8 m)
def sC : List (V3 × V3) := (List.range 8).map (fun m => (s.P, s.cy m))
def sO : List (V3 × V3) := [(s.P, s.o 0), (s.P, s.o 1)]
def sS (d : ℕ) : List (V3 × V3) :=
  (List.range 8).flatMap (fun m => [(s.cy m, s.cy (m + d)), (s.cy m, s.cy (m + 8 - d))])
def sCO : List (V3 × V3) := (List.range 8).flatMap (fun m => [(s.cy m, s.o 0), (s.cy m, s.o 1)])
def sOO : List (V3 × V3) := [(s.o 0, s.o 1), (s.o 1, s.o 0)]
def samp (g : ℕ) : List (V3 × V3) :=
  if g = 0 then s.sC else if g = 1 then s.sO else if g = 2 then s.sS 1 else if g = 3 then s.sS 2
  else if g = 4 then s.sS 3 else if g = 5 then s.sS 4 else if g = 6 then s.sCO else s.sOO
end Star8

theorem range8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl

/-! ## Combinatorics of the sample lists -/

section comb
variable (s : Star8) (f : ℝ → ℝ) (F : V3 → V3 → ℝ)

theorem unif_S1_1 : avg (s.sS 1) (fun q => f (dot3 s.P q.1)) = avg s.sC (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

theorem unif_S1_2 : avg (s.sS 1) (fun q => f (dot3 s.P q.2)) = avg s.sC (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

theorem sym_S1 : avg (s.sS 1) (fun q => F q.1 q.2) = avg (s.sS 1) (fun q => F q.2 q.1) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

theorem unif_S2_1 : avg (s.sS 2) (fun q => f (dot3 s.P q.1)) = avg s.sC (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

theorem unif_S2_2 : avg (s.sS 2) (fun q => f (dot3 s.P q.2)) = avg s.sC (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

theorem sym_S2 : avg (s.sS 2) (fun q => F q.1 q.2) = avg (s.sS 2) (fun q => F q.2 q.1) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

theorem unif_S3_1 : avg (s.sS 3) (fun q => f (dot3 s.P q.1)) = avg s.sC (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

theorem unif_S3_2 : avg (s.sS 3) (fun q => f (dot3 s.P q.2)) = avg s.sC (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

theorem sym_S3 : avg (s.sS 3) (fun q => F q.1 q.2) = avg (s.sS 3) (fun q => F q.2 q.1) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

theorem unif_S4_1 : avg (s.sS 4) (fun q => f (dot3 s.P q.1)) = avg s.sC (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

theorem unif_S4_2 : avg (s.sS 4) (fun q => f (dot3 s.P q.2)) = avg s.sC (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

theorem sym_S4 : avg (s.sS 4) (fun q => F q.1 q.2) = avg (s.sS 4) (fun q => F q.2 q.1) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

theorem unif_CO_1 : avg s.sCO (fun q => f (dot3 s.P q.1)) = avg s.sC (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

theorem unif_CO_2 : avg s.sCO (fun q => f (dot3 s.P q.2)) = avg s.sO (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

theorem unif_OO_1 : avg s.sOO (fun q => f (dot3 s.P q.1)) = avg s.sO (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

theorem unif_OO_2 : avg s.sOO (fun q => f (dot3 s.P q.2)) = avg s.sO (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

theorem sym_OO : avg s.sOO (fun q => F q.1 q.2) = avg s.sOO (fun q => F q.2 q.1) := by
  simp only [avg, Star8.sS, Star8.sC, Star8.sO, Star8.sCO, Star8.sOO, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star8.cy, m8]
  all_goals (try norm_num)
  all_goals ring

end comb


theorem samp_ne_nil (s : Star8) (g : ℕ) : s.samp g ≠ [] := by
  unfold Star8.samp
  split_ifs <;> simp [Star8.sC, Star8.sO, Star8.sS, Star8.sCO, Star8.sOO, range8]


/-! ## The moment vector -/

def paL : List ℕ := [0, 1, 0, 0, 0, 0, 0, 1]
def pbL : List ℕ := [0, 1, 0, 0, 0, 0, 1, 1]

noncomputable def crdG (sc : Scheme) (s : Star8) (g : ℕ) (q : V3 × V3) : ℝ × ℝ × ℝ :=
  if g < 2 then (nx sc g (dot3 q.1 q.2), 0, 0)
  else (nx sc (paL.getD g 0) (dot3 s.P q.1), nx sc (pbL.getD g 0) (dot3 s.P q.2), nx sc g (dot3 q.1 q.2))

noncomputable def Sx (s : Star8) (st : ℕ) : List (V3 × V3) := s.samp (if st < 8 then st else st - 8)
noncomputable def Ox (st : ℕ) (q : V3 × V3) : ℝ := if st < 8 then 1 else 1 / chd q.1 q.2
noncomputable def Cx (sc : Scheme) (s : Star8) (st : ℕ) (q : V3 × V3) : ℝ × ℝ × ℝ :=
  if st < 8 then crdG sc s st q else (sh sc (st - 8) q.1 q.2, 0, 0)

def dec (D n : ℕ) : K3 := (n / (D * D), n / D % D, n % D)

noncomputable def yv (sc : Scheme) (s : Star8) (j : ℕ) : ℝ :=
  if j / sc.BLK < 8 then
    (if j % sc.BLK ≤ sc.A then
      (if j % sc.BLK = 1 then 0 else
        avg (s.samp (j / sc.BLK)) (fun q => cheb (j % sc.BLK) (sh sc (j / sc.BLK) q.1 q.2) / chd q.1 q.2))
     else avg (s.samp (j / sc.BLK)) (fun q => m3 (dec sc.D (j % sc.BLK - (sc.A + 1)))
        (crdG sc s (j / sc.BLK) q).1 (crdG sc s (j / sc.BLK) q).2.1 (crdG sc s (j / sc.BLK) q).2.2))
  else 0

/-- Facts about the degree-8 scheme data (checked by `decide` on the data). -/
structure SC8 (sc : Scheme) : Prop where
  ng : sc.ng = 8
  isG : sc.isG = [true, true, false, false, false, false, false, false]
  pa : sc.pa = paL
  pb : sc.pb = pbL
  sy : sc.sy = [false, false, true, true, true, true, false, true]
  D : sc.D = 2 * sc.h + 1
  mA : sc.maxd ≤ sc.A
  pos : ∀ g < 8, (sc.cst g).2.1 ≠ 0 ∧ (sc.cst g).2.2.2 ≠ 0
  keys : ∀ g < 8, ∀ t ≤ sc.maxd, (nrm1 (mul1 [(0, (sc.cst g).2.2.1), (1, (sc.cst g).2.2.2)]
    (sc.tpair g t).1)).all (fun e => decide (e.1 ≤ sc.A)) = true

/-- Distinct sample points (all sample dots `< 1`). -/
def Good8 (s : Star8) : Prop := ∀ g < 8, ∀ q ∈ s.samp g, dot3 q.1 q.2 < 1

theorem dec_enc (D i j z : ℕ) (hi : i < D) (hj : j < D) (hz : z < D) :
    dec D (i * D * D + j * D + z) = (i, j, z) := by
  have hD : 0 < D := by omega
  unfold dec
  have e1 : i * D * D + j * D + z = (j * D + z) + i * (D * D) := by ring
  have hjz : j * D + z < D * D := by nlinarith
  have e2 : i * D * D + j * D + z = z + (j + i * D) * D := by ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (i * D * D + j * D + z) / (D * D) = i
    rw [e1, Nat.add_mul_div_right _ _ (Nat.mul_pos hD hD), Nat.div_eq_of_lt hjz, zero_add]
  · show (i * D * D + j * D + z) / D % D = j
    rw [e2, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hz, zero_add, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hj]
  · show (i * D * D + j * D + z) % D = z
    rw [e2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz]

theorem ext_colT (sc : Scheme) (s : Star8) (g a : ℕ) (hg : g < 8) (ha : a ≤ sc.A) :
    ext (yv sc s) (sc.colT g a) =
      if a = 1 then 0 else avg (s.samp g) (fun q => cheb a (sh sc g q.1 q.2) / chd q.1 q.2) := by
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  have haB : a < sc.BLK := by unfold Scheme.BLK; omega
  have e : sc.colT g a = (a + g * sc.BLK) + 1 := by unfold Scheme.colT; ring
  rw [e]
  show yv sc s (a + g * sc.BLK) = _
  have h1 : (a + g * sc.BLK) / sc.BLK = g := by
    rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt haB, zero_add]
  have h2 : (a + g * sc.BLK) % sc.BLK = a := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt haB]
  unfold yv
  rw [h1, h2, if_pos hg, if_pos ha]

theorem ext_colM (sc : Scheme) (s : Star8) (g : ℕ) (k : K3) (hg : g < 8)
    (h1 : k.1 < sc.D) (h2 : k.2.1 < sc.D) (h3 : k.2.2 < sc.D) :
    ext (yv sc s) (sc.colM g k) =
      avg (s.samp g) (fun q => m3 k (crdG sc s g q).1 (crdG sc s g q).2.1 (crdG sc s g q).2.2) := by
  have hD : 0 < sc.D := by omega
  set idx := k.1 * sc.D * sc.D + k.2.1 * sc.D + k.2.2 with hidx
  have hidxlt : idx < sc.D ^ 3 := by
    have : k.2.1 * sc.D + k.2.2 < sc.D * sc.D := by nlinarith
    have : idx < (k.1 + 1) * (sc.D * sc.D) := by rw [hidx]; nlinarith
    calc idx < (k.1 + 1) * (sc.D * sc.D) := this
      _ ≤ sc.D * (sc.D * sc.D) := Nat.mul_le_mul_right _ (by omega)
      _ = sc.D ^ 3 := by ring
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  have hrB : sc.A + 1 + idx < sc.BLK := by unfold Scheme.BLK; omega
  have e : sc.colM g k = ((sc.A + 1 + idx) + g * sc.BLK) + 1 := by unfold Scheme.colM; rw [hidx]; ring
  rw [e]
  show yv sc s ((sc.A + 1 + idx) + g * sc.BLK) = _
  have e1 : ((sc.A + 1 + idx) + g * sc.BLK) / sc.BLK = g := by
    rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hrB, zero_add]
  have e2 : ((sc.A + 1 + idx) + g * sc.BLK) % sc.BLK = sc.A + 1 + idx := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrB]
  unfold yv
  rw [e1, e2, if_pos hg, if_neg (by omega), show sc.A + 1 + idx - (sc.A + 1) = idx by omega, hidx,
    dec_enc sc.D k.1 k.2.1 k.2.2 h1 h2 h3]

theorem avg_const {α : Type*} (L : List α) (hL : L ≠ []) (c : ℝ) : avg L (fun _ => c) = c := by
  unfold avg
  have hl : (L.length : ℝ) ≠ 0 := by
    have : 0 < L.length := List.length_pos_iff.mpr hL
    exact_mod_cast this.ne'
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul]; field_simp

theorem chordRow_val (sc : Scheme) (h8 : SC8 sc) (s : Star8) (hs : Good8 s) (g a : ℕ) (hg : g < 8)
    (ha : a ≤ sc.A) :
    rval (sc.chordRow g a) (ext (yv sc s)) = avg (s.samp g) (fun q => cheb a (sh sc g q.1 q.2) / chd q.1 q.2) := by
  unfold Scheme.chordRow
  split_ifs with h1
  · subst h1
    rw [rval_nrmR]
    simp only [rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ext_colT sc s g 0 hg (by omega), if_neg (by norm_num)]
    have hw := (h8.pos g hg).2
    have hw' : ((sc.cst g).2.2.2 : ℝ) ≠ 0 := by exact_mod_cast hw
    have hx0 : ext (yv sc s) 0 = 1 := rfl
    rw [hx0]
    have hpt : ∀ q ∈ s.samp g, cheb 1 (sh sc g q.1 q.2) / chd q.1 q.2 =
        1 / (sc.cst g).2.2.2 + (-(sc.cst g).2.2.1 / (sc.cst g).2.2.2) * (cheb 0 (sh sc g q.1 q.2) / chd q.1 q.2) := by
      intro q hq
      have hd := (chd_pos q.1 q.2 (hs g hg q hq)).ne'
      rw [cheb_one, cheb_zero, sh]; field_simp; ring
    rw [avg_congr _ _ _ hpt, avg_add, avg_mul, avg_const _ (samp_ne_nil s g)]
    push_cast; ring
  · simp only [rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ext_colT sc s g a hg ha, if_neg h1]; push_cast; ring


/-! ## Marginal and symmetry facts by type -/

theorem samp_eq (s : Star8) (g : ℕ) :
    s.samp g = (if g = 0 then s.sC else if g = 1 then s.sO else if g = 2 then s.sS 1 else if g = 3 then s.sS 2
      else if g = 4 then s.sS 3 else if g = 5 then s.sS 4 else if g = 6 then s.sCO else s.sOO) := rfl

theorem marg_u (s : Star8) (st : ℕ) (h2 : 2 ≤ st) (h8 : st < 8) (f : ℝ → ℝ) :
    avg (s.samp st) (fun q => f (dot3 s.P q.1)) = avg (s.samp (paL.getD st 0)) (fun q => f (dot3 q.1 q.2)) := by
  interval_cases st <;> simp only [samp_eq, paL] <;> norm_num
  · exact unif_S1_1 s f
  · exact unif_S2_1 s f
  · exact unif_S3_1 s f
  · exact unif_S4_1 s f
  · exact unif_CO_1 s f
  · exact unif_OO_1 s f

theorem marg_v (s : Star8) (st : ℕ) (h2 : 2 ≤ st) (h8 : st < 8) (f : ℝ → ℝ) :
    avg (s.samp st) (fun q => f (dot3 s.P q.2)) = avg (s.samp (pbL.getD st 0)) (fun q => f (dot3 q.1 q.2)) := by
  interval_cases st <;> simp only [samp_eq, pbL] <;> norm_num
  · exact unif_S1_2 s f
  · exact unif_S2_2 s f
  · exact unif_S3_2 s f
  · exact unif_S4_2 s f
  · exact unif_CO_2 s f
  · exact unif_OO_2 s f

theorem symm_samp (s : Star8) (st : ℕ) (h2 : 2 ≤ st) (h8 : st < 8) (hsy : st ≠ 6) (F : V3 → V3 → ℝ) :
    avg (s.samp st) (fun q => F q.1 q.2) = avg (s.samp st) (fun q => F q.2 q.1) := by
  interval_cases st <;> simp only [samp_eq] <;> norm_num
  · exact sym_S1 s F
  · exact sym_S2 s F
  · exact sym_S3 s F
  · exact sym_S4 s F
  · exact absurd rfl hsy
  · exact sym_OO s F

theorem dot3_comm (a b : V3) : dot3 a b = dot3 b a := by
  unfold dot3; apply Finset.sum_congr rfl; intro i _; ring

/-! ## Moment semantics -/

theorem group_val (sc : Scheme) (h8 : SC8 sc) (s : Star8) (hs : Good8 s) (g t : ℕ) (hg : g < 8)
    (ht : t ≤ sc.maxd) :
    rval (sc.unimomRow g t) (ext (yv sc s)) = avg (s.samp g) (fun q => cheb t (nx sc g (dot3 q.1 q.2))) := by
  by_cases h0 : t = 0
  · subst h0
    simp only [Scheme.unimomRow, if_true, rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show ext (yv sc s) 0 = 1 from rfl]
    simp only [cheb_zero]
    rw [avg_const _ (samp_ne_nil s g)]; push_cast; ring
  · exact unimom_val sc g t h0 _ (s.samp g) (h8.pos g hg).1 (h8.pos g hg).2
      (fun a ha => chordRow_val sc h8 s hs g a hg ha) (h8.keys g hg t ht) (hs g hg)

theorem m3_swap (k : K3) (x y z : ℝ) : m3 (k.2.1, k.1, k.2.2) y x z = m3 k x y z := by
  unfold m3; ring

theorem momsem8 (sc : Scheme) (h8 : SC8 sc) (s : Star8) (hs : Good8 s) :
    MomSem (Sx s) Ox (Cx sc s) sc.mom sc.supp (ext (yv sc s)) := by
  intro st k hk
  obtain ⟨k1, k2, k3⟩ := k
  unfold Scheme.supp at hk
  unfold Scheme.mom
  rw [h8.ng] at hk ⊢
  by_cases h16 : 2 * 8 ≤ st
  · simp [h16] at hk
  rw [if_neg h16] at hk
  by_cases h8' : 8 ≤ st
  · rw [if_pos h8'] at hk ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
    obtain ⟨⟨hk2, hk3⟩, hk1⟩ := hk
    subst hk2; subst hk3
    have hg : st - 8 < 8 := by omega
    rw [chordRow_val sc h8 s hs (st - 8) k1 hg hk1]
    simp only [Sx, Ox, Cx, if_neg (show ¬ st < 8 by omega)]
    apply avg_congr; intro q _
    simp only [m3, cheb_zero]; ring
  · rw [if_neg h8'] at hk ⊢
    have hst : st < 8 := by omega
    simp only [Sx, Ox, Cx, if_pos hst]
    by_cases hG : st < 2
    · have hig : sc.isG.getD st false = true := by rw [h8.isG]; interval_cases st <;> rfl
      rw [if_pos hig] at hk ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
      obtain ⟨⟨hk2, hk3⟩, hk1⟩ := hk
      subst hk2; subst hk3
      rw [group_val sc h8 s hs st k1 hst hk1]
      apply avg_congr; intro q _
      simp only [crdG, if_pos hG, m3, cheb_zero]; ring
    · have hig : sc.isG.getD st false = false := by rw [h8.isG]; interval_cases st <;> rfl
      rw [if_neg (by rw [hig]; decide)] at hk ⊢
      have hcr : ∀ q : V3 × V3, crdG sc s st q =
          (nx sc (paL.getD st 0) (dot3 s.P q.1), nx sc (pbL.getD st 0) (dot3 s.P q.2), nx sc st (dot3 q.1 q.2)) := by
        intro q; simp only [crdG, if_neg hG]
      simp only [hcr]
      have hpa : paL.getD st 0 < 8 := by interval_cases st <;> decide
      have hpb : pbL.getD st 0 < 8 := by interval_cases st <;> decide
      simp only at hk ⊢
      by_cases c1 : k1 + k2 = 0
      · rw [if_pos c1] at hk ⊢
        obtain ⟨rfl, rfl⟩ : k1 = 0 ∧ k2 = 0 := by omega
        rw [group_val sc h8 s hs st k3 hst (by simpa using hk)]
        apply avg_congr; intro q _
        simp only [m3, cheb_zero]; ring
      · rw [if_neg c1] at hk ⊢
        by_cases c2 : k2 + k3 = 0
        · rw [if_pos c2] at hk ⊢
          obtain ⟨rfl, rfl⟩ : k2 = 0 ∧ k3 = 0 := by omega
          rw [h8.pa, group_val sc h8 s hs _ k1 hpa (by simpa using hk),
            ← marg_u s st (by omega) hst (fun t => cheb k1 (nx sc (paL.getD st 0) t))]
          apply avg_congr; intro q _
          simp only [m3, cheb_zero]; ring
        · rw [if_neg c2] at hk ⊢
          by_cases c3 : k1 + k3 = 0
          · rw [if_pos c3] at hk ⊢
            obtain ⟨rfl, rfl⟩ : k1 = 0 ∧ k3 = 0 := by omega
            rw [h8.pb, group_val sc h8 s hs _ k2 hpb (by simpa using hk),
              ← marg_v s st (by omega) hst (fun t => cheb k2 (nx sc (pbL.getD st 0) t))]
            apply avg_congr; intro q _
            simp only [m3, cheb_zero]; ring
          · rw [if_neg c3] at hk ⊢
            have hdeg : k1 + k2 + k3 ≤ 2 * sc.h := by simpa using hk
            have hD := h8.D
            simp only [rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            push_cast; rw [one_mul]
            split_ifs with hsw
            · -- swapped key on a symmetric type
              rw [ext_colM sc s st _ hst (by simp; omega) (by simp; omega) (by simp; omega)]
              have hsy : st ≠ 6 := by
                intro h6; subst h6; rw [h8.sy] at hsw; simp at hsw
              have hpab : paL.getD st 0 = pbL.getD st 0 := by
                interval_cases st <;> first | rfl | exact absurd rfl hsy
              simp only [hcr]
              rw [symm_samp s st (by omega) hst hsy (fun a b => m3 (k2, k1, k3) (nx sc (paL.getD st 0) (dot3 s.P a))
                (nx sc (pbL.getD st 0) (dot3 s.P b)) (nx sc st (dot3 a b)))]
              apply avg_congr; intro q _
              simp only [one_mul]
              rw [← hpab, dot3_comm q.2 q.1]
              exact m3_swap (k1, k2, k3) _ _ _
            · rw [ext_colM sc s st _ hst (by simp; omega) (by simp; omega) (by simp; omega)]
              simp only [hcr]
              apply avg_congr; intro q _; ring

end Thomson.StarInst

/-! # The star instance, part 4 (degree 8): positive semidefiniteness of the local block families

Claude, 2026-12-11. Chord, pair-law mass, face-height and convex-turn blocks: every block checked by
`blockOK` against a local specification is PSD at the moment vector `yv sc s`, given the sign of its
sample weights (chord: `|ŝ| ≤ 1`; mass: nothing; face height and convex turn: geometric weights). -/

namespace Thomson.StarInst
open Thomson.Sem Thomson.Star Finset
open Thomson.DualCert (Row rval PSDn ext)

theorem chord_psd8 (sc : Scheme) (h8 : SC8 sc) (s : Star8) (hs : Good8 s) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n g : ℕ) (basis : List K3) (w : ℕ) (σ : ℚ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc (8 + g) basis w) = true) (hg : g < 8)
    (hW : W.getD w [] = [((0, 0, 0), 1), ((1, 0, 0), σ)]) (hσ : σ = 1 ∨ σ = -1)
    (hsh : ∀ q ∈ s.samp g, |sh sc g q.1 q.2| ≤ 1) :
    PSDn (matOf rows cols (ext (yv sc s))) n := by
  apply loc_psd (Sx s) Ox (Cx sc s) sc.mom sc.supp _ (momsem8 sc h8 s hs) W cols rows n (8 + g) basis w hok
  intro q hq
  have h1 : ¬ 8 + g < 8 := by omega
  have h2 : 8 + g - 8 = g := by omega
  simp only [Sx, Ox, Cx, if_neg h1, h2] at hq ⊢
  rw [hW]
  simp only [ev3, m3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cheb_zero, cheb_one]
  have hd := chd_pos q.1 q.2 (hs g hg q hq)
  have hb := abs_le.mp (hsh q hq)
  apply mul_nonneg (by positivity)
  rcases hσ with rfl | rfl <;> push_cast <;> nlinarith [hb.1, hb.2]

theorem mass_psd8 (sc : Scheme) (h8 : SC8 sc) (s : Star8) (hs : Good8 s) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n g : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc g basis w) = true) (hg : g < 8)
    (hW : W.getD w [] = one3) :
    PSDn (matOf rows cols (ext (yv sc s))) n := by
  apply loc_psd (Sx s) Ox (Cx sc s) sc.mom sc.supp _ (momsem8 sc h8 s hs) W cols rows n g basis w hok
  intro q _
  simp only [Ox, if_pos hg, hW, ev3_one]; norm_num

/-- Coordinates of a mixed sample evaluate back to the actual dots. -/
theorem ev3_uvt (sc : Scheme) (h8 : SC8 sc) (s : Star8) (g a b : ℕ) (hg2 : 2 ≤ g) (hg : g < 8)
    (ha : paL.getD g 0 = a) (hb : pbL.getD g 0 = b) (q : V3 × V3) :
    ev3 (uvt sc a b g).u (crdG sc s g q).1 (crdG sc s g q).2.1 (crdG sc s g q).2.2 = dot3 s.P q.1 ∧
    ev3 (uvt sc a b g).v (crdG sc s g q).1 (crdG sc s g q).2.1 (crdG sc s g q).2.2 = dot3 s.P q.2 ∧
    ev3 (uvt sc a b g).t (crdG sc s g q).1 (crdG sc s g q).2.1 (crdG sc s g q).2.2 = dot3 q.1 q.2 := by
  have hpa : paL.getD g 0 < 8 := by interval_cases g <;> decide
  have hpb : pbL.getD g 0 < 8 := by interval_cases g <;> decide
  have hc : crdG sc s g q = (nx sc (paL.getD g 0) (dot3 s.P q.1), nx sc (pbL.getD g 0) (dot3 s.P q.2),
      nx sc g (dot3 q.1 q.2)) := by simp only [crdG, if_neg (show ¬ g < 2 by omega)]
  rw [hc]
  subst ha; subst hb
  refine ⟨?_, ?_, ?_⟩
  · exact ev3_crd3 sc _ 0 (h8.pos _ hpa).1 _ _ _ _ (by simp)
  · exact ev3_crd3 sc _ 1 (h8.pos _ hpb).1 _ _ _ _ (by simp)
  · exact ev3_crd3 sc _ 2 (h8.pos _ hg).1 _ _ _ _ (by simp)

theorem face_psd8 (sc : Scheme) (h8 : SC8 sc) (s : Star8) (hs : Good8 s) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ) (c2 : ℚ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 2 basis w) = true)
    (hW : W.getD w [] = (uvt sc 0 0 2).face c2)
    (hface : ∀ q ∈ s.samp 2, 0 ≤ (1 + 2 * dot3 s.P q.1 * dot3 s.P q.2 * dot3 q.1 q.2 - dot3 s.P q.1 ^ 2 -
      dot3 s.P q.2 ^ 2 - dot3 q.1 q.2 ^ 2) - c2 * (4 * (1 - dot3 s.P q.1) * (1 - dot3 s.P q.2) -
      (1 - dot3 s.P q.1 - dot3 s.P q.2 + dot3 q.1 q.2) ^ 2)) :
    PSDn (matOf rows cols (ext (yv sc s))) n := by
  apply loc_psd (Sx s) Ox (Cx sc s) sc.mom sc.supp _ (momsem8 sc h8 s hs) W cols rows n 2 basis w hok
  intro q hq
  simp only [Sx, Ox, Cx, if_pos (show (2 : ℕ) < 8 by norm_num)] at hq ⊢
  rw [hW, one_mul]
  obtain ⟨hu, hv, ht⟩ := ev3_uvt sc h8 s 2 0 0 le_rfl (by norm_num) rfl rfl q
  rw [ev3_face _ _ _ _ _ _ _ hu hv ht]
  exact hface q hq


/-- Convex-turn blocks: the samples of `s1` group by their first member (two neighbours each). -/
theorem cvx_psd8 (sc : Scheme) (h8 : SC8 sc) (s : Star8) (hs : Good8 s) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 2 basis w) = true)
    (hbasis : ∀ i < n, basis.getD i (0, 0, 0) = (i, 0, 0))
    (hturn : ∀ m ∈ List.range 8,
      0 ≤ ev3 (W.getD w []) (crdG sc s 2 (s.cy m, s.cy (m + 1))).1 (crdG sc s 2 (s.cy m, s.cy (m + 1))).2.1
            (crdG sc s 2 (s.cy m, s.cy (m + 1))).2.2 +
          ev3 (W.getD w []) (crdG sc s 2 (s.cy m, s.cy (m + 8 - 1))).1 (crdG sc s 2 (s.cy m, s.cy (m + 8 - 1))).2.1
            (crdG sc s 2 (s.cy m, s.cy (m + 8 - 1))).2.2) :
    PSDn (matOf rows cols (ext (yv sc s))) n := by
  set F : V3 × V3 → ℝ := fun q => ev3 (W.getD w []) (crdG sc s 2 q).1 (crdG sc s 2 q).2.1 (crdG sc s 2 q).2.2
  set G : List (V3 × List (V3 × V3)) :=
    (List.range 8).map (fun m => (s.cy m, [(s.cy m, s.cy (m + 1)), (s.cy m, s.cy (m + 8 - 1))]))
  apply matOf_psd_groups rows cols _ n G (fun q => F q / 16) (fun i c => cheb i (nx sc 0 (dot3 s.P c)))
  · intro g hg
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have := hturn m hm
    linarith
  · intro i j hij hj
    rw [blockOK_entry (Sx s) Ox (Cx sc s) sc.mom sc.supp _ (momsem8 sc h8 s hs) W cols rows n _ hok hij hj]
    simp only [BSpec.parts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal]
    rw [hbasis i (by omega), hbasis j hj]
    simp only [Sx, Ox, Cx, if_pos (show (2 : ℕ) < 8 by norm_num)]
    push_cast; rw [one_mul]
    have hcr : ∀ q : V3 × V3, (crdG sc s 2 q).1 = nx sc 0 (dot3 s.P q.1) ∧ (crdG sc s 2 q).2.1 = nx sc 0 (dot3 s.P q.2) := by
      intro q; simp [crdG, paL, pbL]
    have hm3 : ∀ (k : ℕ) (q : V3 × V3), m3 (k, 0, 0) (crdG sc s 2 q).1 (crdG sc s 2 q).2.1 (crdG sc s 2 q).2.2 =
        cheb k (nx sc 0 (dot3 s.P q.1)) := by
      intro k q; simp only [m3, cheb_zero, (hcr q).1]; ring
    have hsamp : s.samp 2 = G.flatMap (fun g => g.2) := by
      simp only [Star8.samp, Star8.sS, G, List.flatMap_map]; norm_num
    have hlen : ((G.flatMap (fun g => g.2)).length : ℝ) = 16 := by
      simp [G, range8]
    rw [avg_eq_sum, hsamp, List.map_flatMap, sum_flatMap', hlen]
    simp only [G, List.map_map]
    apply sum_map_congr; intro m _
    simp only [Function.comp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hm3, F]
    ring

end Thomson.StarInst

/-! # The star instance, part 5 (degree 8): BV Fourier blocks are Gram matrices

Claude, 2026-12-11. Tangent-plane complex coordinates `z(x) = (x·e₁, x·e₂)` for a frame of `P^⊥`;
`Re(z_m conj z_n) = ρ (t - u v)`, so `Re((z_m conj z_n)^l) = ρ^l q_l(u, v, t)` with the BV kernels `q_l`.
A Hadamard product of a PSD circulant (given by an exact LDLᵀ) and this Gram kernel is PSD. -/

namespace Thomson.StarInst
open Thomson.Sem Thomson.Star Finset ComplexConjugate
open Thomson.DualCert (Row rval PSDn ext)

noncomputable def fe1 (P A : V3) : V3 := fun k => A k - dot3 P A * P k
noncomputable def fe2 (P A : V3) : V3
  | 0 => P 1 * A 2 - P 2 * A 1
  | 1 => P 2 * A 0 - P 0 * A 2
  | 2 => P 0 * A 1 - P 1 * A 0

theorem frame_dot3 (P A x y : V3) (hP : dot3 P P = 1) (hA : dot3 A A = 1) :
    dot3 x (fe1 P A) * dot3 y (fe1 P A) + dot3 x (fe2 P A) * dot3 y (fe2 P A) =
      (1 - dot3 P A ^ 2) * (dot3 x y - dot3 x P * dot3 y P) := by
  simp only [dot3, Fin.sum_univ_three, fe1, fe2] at hP hA ⊢
  linear_combination (-(A 0)^2*(x 0)*(y 0) + (A 0)^2*(x 1)*(y 1) + (A 0)^2*(x 2)*(y 2) - (A 0)*(A 1)*(x 0)*(y 1) - (A 0)*(A 1)*(x 1)*(y 0) - (A 0)*(A 2)*(x 0)*(y 2) - (A 0)*(A 2)*(x 2)*(y 0) + (A 1)^2*(x 2)*(y 2) - (A 1)*(A 2)*(x 1)*(y 2) - (A 1)*(A 2)*(x 2)*(y 1) + (A 2)^2*(x 1)*(y 1) + (x 0)*(y 0)) * hP + (-(P 0)*(P 1)*(x 0)*(y 1) - (P 0)*(P 1)*(x 1)*(y 0) - (P 0)*(P 2)*(x 0)*(y 2) - (P 0)*(P 2)*(x 2)*(y 0) + (P 1)^2*(x 0)*(y 0) - (P 1)^2*(x 1)*(y 1) - (P 1)*(P 2)*(x 1)*(y 2) - (P 1)*(P 2)*(x 2)*(y 1) + (P 2)^2*(x 0)*(y 0) - (P 2)^2*(x 2)*(y 2) + (x 1)*(y 1) + (x 2)*(y 2)) * hA

noncomputable def ze (P A x : V3) : ℂ := ⟨dot3 x (fe1 P A), dot3 x (fe2 P A)⟩

theorem ze_re (P A x y : V3) (hP : dot3 P P = 1) (hA : dot3 A A = 1) :
    (ze P A x * conj (ze P A y)).re = (1 - dot3 P A ^ 2) * (dot3 x y - dot3 P x * dot3 P y) := by
  have h := frame_dot3 P A x y hP hA
  simp only [ze, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [dot3_comm P x, dot3_comm P y]; linear_combination h

theorem sq_re_form (a : ℂ) : a ^ 2 = 2 * (a.re : ℂ) * a - (Complex.normSq a : ℂ) := by
  apply Complex.ext <;> simp [sq, Complex.normSq, Complex.mul_re, Complex.mul_im] <;> ring

theorem pow_re_rec (a : ℂ) (l : ℕ) :
    (a ^ (l + 2)).re = 2 * a.re * (a ^ (l + 1)).re - Complex.normSq a * (a ^ l).re := by
  have : a ^ (l + 2) = 2 * (a.re : ℂ) * a ^ (l + 1) - (Complex.normSq a : ℂ) * a ^ l := by
    rw [show l + 2 = l + 1 + 1 by ring, pow_succ, show a ^ (l + 1) * a = a ^ l * a ^ 2 by ring, sq_re_form]
    ring
  rw [this, Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.mul_re]
  simp [Complex.ofReal_re, Complex.ofReal_im]

theorem qreal_pow (a : ℂ) (ρ U V T : ℝ) (h1 : a.re = ρ * (T - U * V))
    (h2 : Complex.normSq a = ρ ^ 2 * ((1 - U ^ 2) * (1 - V ^ 2))) :
    ∀ l, (a ^ l).re = ρ ^ l * (qreal U V T l).1 ∧ (a ^ (l + 1)).re = ρ ^ (l + 1) * (qreal U V T l).2 := by
  intro l
  induction l with
  | zero => simp [qreal, h1]
  | succ l ih =>
    refine ⟨by simp only [qreal]; exact ih.2, ?_⟩
    rw [pow_re_rec, ih.1, ih.2, h1, h2]
    simp only [qreal]; ring

theorem qreal_diag (U : ℝ) : ∀ l, (qreal U U 1 l).1 = (1 - U ^ 2) ^ l ∧ (qreal U U 1 l).2 = (1 - U ^ 2) ^ (l + 1) := by
  intro l
  induction l with
  | zero => constructor <;> simp [qreal] <;> ring
  | succ l ih =>
    refine ⟨by simp only [qreal]; exact ih.2, ?_⟩
    simp only [qreal]; rw [ih.1, ih.2]; ring

/-- `Re(w_m conj w_n)` for `w = z^l` is `ρ^l` times the BV kernel (diagonal: `(1-u²)^l`). -/
theorem gram_q (P A x y : V3) (hP : dot3 P P = 1) (hA : dot3 A A = 1) (hx : dot3 x x = 1) (hy : dot3 y y = 1)
    (l : ℕ) :
    ((ze P A x) ^ l * conj ((ze P A y) ^ l)).re =
      (1 - dot3 P A ^ 2) ^ l * (qreal (dot3 P x) (dot3 P y) (dot3 x y) l).1 := by
  set ρ := 1 - dot3 P A ^ 2
  have e : (ze P A x) ^ l * conj ((ze P A y) ^ l) = (ze P A x * conj (ze P A y)) ^ l := by
    rw [map_pow, mul_pow]
  rw [e]
  refine (qreal_pow _ ρ (dot3 P x) (dot3 P y) (dot3 x y) (ze_re P A x y hP hA) ?_ l).1
  have hxx := ze_re P A x x hP hA
  have hyy := ze_re P A y y hP hA
  rw [hx] at hxx; rw [hy] at hyy
  rw [Complex.normSq_mul, Complex.normSq_conj]
  have nx' : Complex.normSq (ze P A x) = ρ * (1 - dot3 P x ^ 2) := by
    rw [Complex.normSq_apply]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hxx
    linear_combination hxx
  have ny' : Complex.normSq (ze P A y) = ρ * (1 - dot3 P y ^ 2) := by
    rw [Complex.normSq_apply]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hyy
    linear_combination hyy
  rw [nx', ny']; ring

/-! ## PSD of a circulant–Gram Hadamard product -/

theorem gram_had_psd (N : ℕ) (C : ℕ → ℕ → ℝ) (Ld : List (ℝ × (ℕ → ℝ)))
    (hC : ∀ m < N, ∀ n < N, C m n = (Ld.map (fun t => t.1 * t.2 m * t.2 n)).sum) (hd : ∀ t ∈ Ld, 0 ≤ t.1)
    (w : ℕ → ℂ) (f : ℕ → ℝ) :
    0 ≤ ∑ m ∈ range N, ∑ n ∈ range N, C m n * (w m * conj (w n)).re * f m * f n := by
  have e : ∑ m ∈ range N, ∑ n ∈ range N, C m n * (w m * conj (w n)).re * f m * f n =
      (Ld.map (fun t => t.1 * ((∑ m ∈ range N, t.2 m * (w m).re * f m) ^ 2 +
        (∑ m ∈ range N, t.2 m * (w m).im * f m) ^ 2))).sum := by
    have h1 : ∀ t : ℝ × (ℕ → ℝ), t.1 * ((∑ m ∈ range N, t.2 m * (w m).re * f m) ^ 2 +
        (∑ m ∈ range N, t.2 m * (w m).im * f m) ^ 2) =
        ∑ m ∈ range N, ∑ n ∈ range N, t.1 * t.2 m * t.2 n * (w m * conj (w n)).re * f m * f n := by
      intro t
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [List.map_congr_left (fun t _ => h1 t), list_sum_double]
    apply Finset.sum_congr rfl; intro m hm
    apply Finset.sum_congr rfl; intro n hn
    rw [hC m (Finset.mem_range.mp hm) n (Finset.mem_range.mp hn), ← sum_map_mul_r, ← sum_map_mul_r,
      ← sum_map_mul_r]
  rw [e]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (hd t ht) (by positivity)


/-! ## BV frequency entries -/

/-- Parts of a BV frequency entry (diagonal spoke term and the four link offsets). -/
def fparts (cv : List ℚ) (wd : ℕ) (wk : List ℕ) (i j : ℕ) : List Part :=
  [⟨cv.getD 0 0 / 8, 0, (i, 0, 0), (j, 0, 0), wd⟩,
   ⟨2 * cv.getD 1 0 / 8, 2, (i, 0, 0), (0, j, 0), wk.getD 0 0⟩,
   ⟨2 * cv.getD 2 0 / 8, 3, (i, 0, 0), (0, j, 0), wk.getD 1 0⟩,
   ⟨2 * cv.getD 3 0 / 8, 4, (i, 0, 0), (0, j, 0), wk.getD 2 0⟩,
   ⟨cv.getD 4 0 / 8, 5, (i, 0, 0), (0, j, 0), wk.getD 3 0⟩]

def dmin8 (d : ℕ) : ℕ := min d (8 - d)
def cvAt (cv : List ℚ) (m n : ℕ) : ℚ := cv.getD (dmin8 ((n + 8 - m) % 8)) 0

noncomputable def um (s : Star8) (m : ℕ) : ℝ := dot3 s.P (s.cy m)
noncomputable def Qf (s : Star8) (l m n : ℕ) : ℝ :=
  if m = n then (1 - um s m ^ 2) ^ l else (qreal (um s m) (um s n) (dot3 (s.cy m) (s.cy n)) l).1

theorem ev3_dgp (sc : Scheme) (a l : ℕ) (x y z X : ℝ) (hx : ev3 (crd3 sc a 0) x y z = X) :
    ev3 (dgp sc a l) x y z = (1 - X ^ 2) ^ l := by
  induction l with
  | zero => simp [dgp, ev3_one]
  | succ l ih => rw [dgp, ev3_mulN, ih, ev3_linN]; simp [ev3_mulN, hx, ev3_one]; ring

theorem fourier_val (sc : Scheme) (h8 : SC8 sc) (s : Star8) (l : ℕ) (cv : List ℚ) (wd : ℕ) (wk : List ℕ)
    (W : List CS3) (i j : ℕ) (hwd : W.getD wd [] = dgp sc 0 l)
    (hw1 : W.getD (wk.getD 0 0) [] = (uvt sc 0 0 2).q l) (hw2 : W.getD (wk.getD 1 0) [] = (uvt sc 0 0 3).q l)
    (hw3 : W.getD (wk.getD 2 0) [] = (uvt sc 0 0 4).q l) (hw4 : W.getD (wk.getD 3 0) [] = (uvt sc 0 0 5).q l) :
    ((fparts cv wd wk i j).map (fun p => partVal (Sx s) Ox (Cx sc s) W p)).sum =
      (1 / 64) * ∑ m ∈ range 8, ∑ n ∈ range 8,
        (cvAt cv m n : ℝ) * Qf s l m n * cheb i (nx sc 0 (um s m)) * cheb j (nx sc 0 (um s n)) := by
  -- pointwise values of the five averages
  have hC : avg (Sx s 0) (fun q => Ox 0 q * ev3 (W.getD wd []) (Cx sc s 0 q).1 (Cx sc s 0 q).2.1 (Cx sc s 0 q).2.2 *
      m3 (i, 0, 0) (Cx sc s 0 q).1 (Cx sc s 0 q).2.1 (Cx sc s 0 q).2.2 * m3 (j, 0, 0) (Cx sc s 0 q).1 (Cx sc s 0 q).2.1 (Cx sc s 0 q).2.2) =
      avg s.sC (fun q => (1 - dot3 q.1 q.2 ^ 2) ^ l * cheb i (nx sc 0 (dot3 q.1 q.2)) * cheb j (nx sc 0 (dot3 q.1 q.2))) := by
    simp only [Sx, Ox, Cx, if_pos (show (0 : ℕ) < 8 by norm_num), Star8.samp, if_pos rfl]
    apply avg_congr; intro q _
    have hc : crdG sc s 0 q = (nx sc 0 (dot3 q.1 q.2), 0, 0) := by simp [crdG]
    rw [hc, hwd, ev3_dgp sc 0 l _ _ _ (dot3 q.1 q.2) (ev3_crd3 sc 0 0 (h8.pos 0 (by norm_num)).1 _ _ _ _ (by simp))]
    simp only [m3, cheb_zero]; ring
  have hS : ∀ (d : ℕ) (g : ℕ), g = d + 1 → 2 ≤ g → g < 6 → ∀ w : ℕ, W.getD w [] = (uvt sc 0 0 g).q l →
      avg (Sx s g) (fun q => Ox g q * ev3 (W.getD w []) (Cx sc s g q).1 (Cx sc s g q).2.1 (Cx sc s g q).2.2 *
        m3 (i, 0, 0) (Cx sc s g q).1 (Cx sc s g q).2.1 (Cx sc s g q).2.2 * m3 (0, j, 0) (Cx sc s g q).1 (Cx sc s g q).2.1 (Cx sc s g q).2.2) =
      avg (s.samp g) (fun q => (qreal (dot3 s.P q.1) (dot3 s.P q.2) (dot3 q.1 q.2) l).1 *
        cheb i (nx sc 0 (dot3 s.P q.1)) * cheb j (nx sc 0 (dot3 s.P q.2))) := by
    intro d g _ hg2 hg6 w hw
    have hg8 : g < 8 := by omega
    simp only [Sx, Ox, Cx, if_pos hg8]
    apply avg_congr; intro q _
    have hpa : paL.getD g 0 = 0 := by interval_cases g <;> rfl
    have hpb : pbL.getD g 0 = 0 := by interval_cases g <;> rfl
    obtain ⟨hu, hv, ht⟩ := ev3_uvt sc h8 s g 0 0 hg2 hg8 hpa hpb q
    rw [hw, UVT.q, (ev3_qpair _ _ _ _ _ _ _ hu hv ht l).1]
    have hc1 : (crdG sc s g q).1 = nx sc 0 (dot3 s.P q.1) := by
      simp only [crdG, if_neg (show ¬ g < 2 by omega), hpa]
    have hc2 : (crdG sc s g q).2.1 = nx sc 0 (dot3 s.P q.2) := by
      simp only [crdG, if_neg (show ¬ g < 2 by omega), hpb]
    simp only [m3, cheb_zero, hc1, hc2]; ring
  simp only [fparts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal]
  rw [hC, hS 1 2 rfl (by norm_num) (by norm_num) _ hw1, hS 2 3 rfl (by norm_num) (by norm_num) _ hw2,
    hS 3 4 rfl (by norm_num) (by norm_num) _ hw3, hS 4 5 rfl (by norm_num) (by norm_num) _ hw4]
  simp only [Star8.samp, Star8.sC, Star8.sS, avg, range8, List.flatMap_cons, List.flatMap_nil, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons,
    List.length_nil, Star8.cy, m8, Finset.sum_range_succ, Finset.sum_range_zero, Qf, um, cvAt, dmin8]
  norm_num
  ring


theorem qreal_symm (U V T : ℝ) : ∀ l, qreal U V T l = qreal V U T l := by
  intro l
  induction l with
  | zero => simp [qreal]; ring
  | succ l ih => simp only [qreal, ih]; ring_nf

theorem cvAt_symm (cv : List ℚ) (m n : ℕ) (hm : m < 8) (hn : n < 8) : cvAt cv m n = cvAt cv n m := by
  have : dmin8 ((n + 8 - m) % 8) = dmin8 ((m + 8 - n) % 8) := by
    interval_cases m <;> interval_cases n <;> rfl
  unfold cvAt; rw [this]

theorem Qf_symm (s : Star8) (l m n : ℕ) : Qf s l m n = Qf s l n m := by
  unfold Qf
  by_cases h : m = n
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), qreal_symm, dot3_comm]

/-- Value of the BV frequency matrix, symmetric form. -/
noncomputable def Ef (cv : List ℚ) (sc : Scheme) (s : Star8) (l i j : ℕ) : ℝ :=
  (1 / 64) * ∑ m ∈ range 8, ∑ n ∈ range 8,
    (cvAt cv m n : ℝ) * Qf s l m n * cheb i (nx sc 0 (um s m)) * cheb j (nx sc 0 (um s n))

theorem Ef_symm (cv : List ℚ) (sc : Scheme) (s : Star8) (l i j : ℕ) : Ef cv sc s l i j = Ef cv sc s l j i := by
  unfold Ef
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m hm
  apply Finset.sum_congr rfl; intro n hn
  rw [cvAt_symm cv n m (Finset.mem_range.mp hn) (Finset.mem_range.mp hm), Qf_symm]; ring

theorem freq_psd8 (sc : Scheme) (h8 : SC8 sc) (s : Star8) (hs : Good8 s)
    (hP : dot3 s.P s.P = 1) (hcu : ∀ m, dot3 (s.cy m) (s.cy m) = 1) (A : V3) (hA : dot3 A A = 1)
    (hρ : 0 < 1 - dot3 s.P A ^ 2)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n l : ℕ) (cv : List ℚ) (wd : ℕ) (wk : List ℕ)
    (P : List (List (List Part)))
    (hok : blockOK sc.mom sc.supp W cols rows n (.gen P) = true)
    (hPP : ∀ j < n, ∀ i ≤ j, (P.getD j []).getD i [] = fparts cv wd wk i j)
    (hwd : W.getD wd [] = dgp sc 0 l)
    (hw1 : W.getD (wk.getD 0 0) [] = (uvt sc 0 0 2).q l) (hw2 : W.getD (wk.getD 1 0) [] = (uvt sc 0 0 3).q l)
    (hw3 : W.getD (wk.getD 2 0) [] = (uvt sc 0 0 4).q l) (hw4 : W.getD (wk.getD 3 0) [] = (uvt sc 0 0 5).q l)
    (Ld : List (ℚ × List ℚ))
    (hLd : ∀ m < 8, ∀ n < 8, cvAt cv m n = (Ld.map (fun t => t.1 * t.2.getD m 0 * t.2.getD n 0)).sum)
    (hd : ∀ t ∈ Ld, 0 ≤ t.1) :
    PSDn (matOf rows cols (ext (yv sc s))) n := by
  have hE : ∀ i j, i < n → j < n → matOf rows cols (ext (yv sc s)) i j = Ef cv sc s l i j := by
    have key : ∀ i j, i ≤ j → j < n → rval (rowAt rows i j) (fun k => ext (yv sc s) (cols.getD k 0)) = Ef cv sc s l i j := by
      intro i j hij hj
      rw [blockOK_entry (Sx s) Ox (Cx sc s) sc.mom sc.supp _ (momsem8 sc h8 s hs) W cols rows n _ hok hij hj]
      simp only [BSpec.parts]
      rw [hPP j hj i hij, fourier_val sc h8 s l cv wd wk W i j hwd hw1 hw2 hw3 hw4]
      rfl
    intro i j hi hj
    unfold matOf
    split_ifs with h
    · exact key i j h hj
    · rw [key j i (by omega) hi, Ef_symm]
  intro v
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => by
    rw [hE i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]))]
  set w : ℕ → ℂ := fun m => (ze s.P A (s.cy m)) ^ l
  set f : ℕ → ℝ := fun m => ∑ i ∈ range n, v i * cheb i (nx sc 0 (um s m))
  have hρl : (1 - dot3 s.P A ^ 2) ^ l ≠ 0 := pow_ne_zero _ hρ.ne'
  have hQ : ∀ m k, Qf s l m k = (w m * conj (w k)).re / (1 - dot3 s.P A ^ 2) ^ l := by
    intro m k
    simp only [w]
    rw [gram_q s.P A (s.cy m) (s.cy k) hP hA (hcu m) (hcu k) l]
    unfold Qf um
    split_ifs with hmn
    · subst hmn; rw [hcu m, (qreal_diag _ l).1]; field_simp
    · field_simp
  have swap4 : ∀ (F : ℕ → ℕ → ℕ → ℕ → ℝ), ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range 8, ∑ d ∈ range 8, F a b c d =
      ∑ c ∈ range 8, ∑ d ∈ range 8, ∑ b ∈ range n, ∑ a ∈ range n, F a b c d := by
    intro F
    calc _ = ∑ a ∈ range n, ∑ c ∈ range 8, ∑ b ∈ range n, ∑ d ∈ range 8, F a b c d := by
            apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = ∑ a ∈ range n, ∑ c ∈ range 8, ∑ d ∈ range 8, ∑ b ∈ range n, F a b c d := by
            apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro c _; exact Finset.sum_comm
      _ = ∑ c ∈ range 8, ∑ a ∈ range n, ∑ d ∈ range 8, ∑ b ∈ range n, F a b c d := Finset.sum_comm
      _ = ∑ c ∈ range 8, ∑ d ∈ range 8, ∑ a ∈ range n, ∑ b ∈ range n, F a b c d := by
            apply Finset.sum_congr rfl; intro c _; exact Finset.sum_comm
      _ = _ := by
            apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro d _; exact Finset.sum_comm
  have e : ∑ i ∈ range n, ∑ j ∈ range n, v i * Ef cv sc s l i j * v j =
      (1 / 64) / (1 - dot3 s.P A ^ 2) ^ l *
        ∑ m ∈ range 8, ∑ k ∈ range 8, ((cvAt cv m k : ℚ) : ℝ) * (w m * conj (w k)).re * f m * f k := by
    unfold Ef
    simp only [f, hQ, Finset.mul_sum, Finset.sum_mul]
    rw [swap4]
    apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    field_simp
    all_goals ring
  rw [e]
  apply mul_nonneg (div_nonneg (by norm_num) (pow_nonneg hρ.le _))
  apply gram_had_psd 8 (fun m k => ((cvAt cv m k : ℚ) : ℝ))
    (Ld.map (fun t => (((t.1 : ℚ) : ℝ), (fun m => ((t.2.getD m 0 : ℚ) : ℝ)))))
  · intro m hm k hk
    rw [hLd m hm k hk, Rat.cast_list_sum, List.map_map, List.map_map]
    apply sum_map_congr; intro t _
    simp
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    show (0 : ℝ) ≤ ((t'.1 : ℚ) : ℝ)
    exact_mod_cast hd t' ht'

end Thomson.StarInst

/-! # The star instance, part 6 (degree 8): BV collective blocks are Gram matrices

Claude, 2026-12-11. Labels `P` (constant, only for `l = 0`), `C s`, `O s`; the collective block at
order `l` is `ρ^{-l} Re⟨V_a, V_b⟩` with `V_P = 1`, `V_{C s} = (1/8) Σ_m T_s(x̂_m) z_m^l`,
`V_{O s} = (1/2) Σ_j T_s(x̂_{o_j}) z_{o_j}^l`. -/

namespace Thomson.StarInst
open Thomson.Sem Thomson.Star Finset ComplexConjugate
open Thomson.DualCert (Row rval PSDn ext)

inductive Lab
  | P
  | C (s : ℕ)
  | O (s : ℕ)

def labs (l size : ℕ) : List Lab :=
  (if l = 0 then [Lab.P] else []) ++ (List.range size).map Lab.C ++ (List.range size).map Lab.O

def cparts (wone wdC wdO : ℕ) (wk : List ℕ) (wco woo : ℕ) : Lab → Lab → List Part
  | .P, .P => [⟨1, 0, (0, 0, 0), (0, 0, 0), wone⟩]
  | .P, .C t => [⟨1, 0, (t, 0, 0), (0, 0, 0), wone⟩]
  | .P, .O t => [⟨1, 1, (t, 0, 0), (0, 0, 0), wone⟩]
  | .C s, .C t => fparts [1, 1, 1, 1, 1] wdC wk s t
  | .O s, .O t => [⟨1 / 2, 1, (s, 0, 0), (t, 0, 0), wdO⟩, ⟨1 / 2, 7, (s, 0, 0), (0, t, 0), woo⟩]
  | .C s, .O t => [⟨1, 6, (s, 0, 0), (0, t, 0), wco⟩]
  | _, _ => []

noncomputable def xC (sc : Scheme) (s : Star8) (m : ℕ) : ℝ := nx sc 0 (dot3 s.P (s.cy m))
noncomputable def xO (sc : Scheme) (s : Star8) (j : Fin 2) : ℝ := nx sc 1 (dot3 s.P (s.o j))

noncomputable def oo2 (s : Star8) (j : ℕ) : V3 := if j = 0 then s.o 0 else s.o 1

noncomputable def Vg (sc : Scheme) (s : Star8) (A : V3) (l : ℕ) : Lab → ℂ
  | .P => 1
  | .C t => ((1 / 8 : ℝ) : ℂ) * ∑ m ∈ range 8, (cheb t (xC sc s m) : ℂ) * (ze s.P A (s.cy m)) ^ l
  | .O t => ((1 / 2 : ℝ) : ℂ) * ∑ j ∈ range 2, (cheb t (nx sc 1 (dot3 s.P (oo2 s j))) : ℂ) * (ze s.P A (oo2 s j)) ^ l

/-- Gram matrices of complex vectors (real parts) are PSD. -/
theorem gram_re_psd (n : ℕ) (V : ℕ → ℂ) (M : ℕ → ℕ → ℝ) (hM : ∀ i < n, ∀ j < n, M i j = (V i * conj (V j)).re) :
    PSDn M n := by
  intro v
  have e : ∑ i ∈ range n, ∑ j ∈ range n, v i * M i j * v j =
      (∑ i ∈ range n, v i * (V i).re) ^ 2 + (∑ i ∈ range n, v i * (V i).im) ^ 2 := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj
    rw [hM i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [e]; positivity


def labAt (l size i : ℕ) : Lab :=
  if l = 0 then (if i = 0 then .P else if i - 1 < size then .C (i - 1) else .O (i - 1 - size))
  else (if i < size then .C i else .O (i - size))

def Lab.kind : Lab → ℕ
  | .P => 0
  | .C _ => 1
  | .O _ => 2

theorem labAt_mono (l size i j : ℕ) (hij : i ≤ j) : (labAt l size i).kind ≤ (labAt l size j).kind := by
  unfold labAt
  split_ifs <;> simp [Lab.kind] <;> omega

/-! ## Values of the collective entries -/

section coll
variable (sc : Scheme) (h8 : SC8 sc) (s : Star8) (A : V3) (hP : dot3 s.P s.P = 1) (hA : dot3 A A = 1)
  (hcu : ∀ m, dot3 (s.cy m) (s.cy m) = 1) (hou : ∀ j, dot3 (s.o j) (s.o j) = 1)
  (l : ℕ) (W : List CS3) (wone wdC wdO wco woo : ℕ) (wk : List ℕ)
  (hwone : W.getD wone [] = one3) (hwdC : W.getD wdC [] = dgp sc 0 l) (hwdO : W.getD wdO [] = dgp sc 1 l)
  (hw1 : W.getD (wk.getD 0 0) [] = (uvt sc 0 0 2).q l) (hw2 : W.getD (wk.getD 1 0) [] = (uvt sc 0 0 3).q l)
  (hw3 : W.getD (wk.getD 2 0) [] = (uvt sc 0 0 4).q l) (hw4 : W.getD (wk.getD 3 0) [] = (uvt sc 0 0 5).q l)
  (hwco : W.getD wco [] = (uvt sc 0 1 6).q l) (hwoo : W.getD woo [] = (uvt sc 1 1 7).q l)

include hP hA in
theorem ze_gram (x y : V3) (hx : dot3 x x = 1) (hy : dot3 y y = 1) :
    ((ze s.P A x) ^ l * conj ((ze s.P A y) ^ l)).re =
      (1 - dot3 s.P A ^ 2) ^ l * (qreal (dot3 s.P x) (dot3 s.P y) (dot3 x y) l).1 :=
  gram_q s.P A x y hP hA hx hy l

include h8 hwdO hwoo in
theorem coll_OO (t u : ℕ) :
    ((cparts wone wdC wdO wk wco woo (.O t) (.O u)).map (fun p => partVal (Sx s) Ox (Cx sc s) W p)).sum =
      (1 / 4) * ((1 - dot3 s.P (s.o 0) ^ 2) ^ l * cheb t (xO sc s 0) * cheb u (xO sc s 0) +
        (1 - dot3 s.P (s.o 1) ^ 2) ^ l * cheb t (xO sc s 1) * cheb u (xO sc s 1) +
        (qreal (dot3 s.P (s.o 0)) (dot3 s.P (s.o 1)) (dot3 (s.o 0) (s.o 1)) l).1 * cheb t (xO sc s 0) * cheb u (xO sc s 1) +
        (qreal (dot3 s.P (s.o 1)) (dot3 s.P (s.o 0)) (dot3 (s.o 1) (s.o 0)) l).1 * cheb t (xO sc s 1) * cheb u (xO sc s 0)) := by
  simp only [cparts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal]
  simp only [Sx, Ox, Cx, if_pos (show (1 : ℕ) < 8 by norm_num), if_pos (show (7 : ℕ) < 8 by norm_num), hwdO, hwoo]
  have h1 : ∀ q : V3 × V3, crdG sc s 1 q = (nx sc 1 (dot3 q.1 q.2), 0, 0) := by intro q; simp [crdG]
  have hO := ev3_uvt sc h8 s 7 1 1 (by norm_num) (by norm_num) rfl rfl
  have hc7 : ∀ q : V3 × V3, (crdG sc s 7 q).1 = nx sc 1 (dot3 s.P q.1) ∧ (crdG sc s 7 q).2.1 = nx sc 1 (dot3 s.P q.2) := by
    intro q; simp only [crdG, if_neg (show ¬ (7 : ℕ) < 2 by norm_num)]; exact ⟨rfl, rfl⟩
  rw [avg_congr (s.samp 1) _ (fun q => (1 - dot3 q.1 q.2 ^ 2) ^ l * cheb t (nx sc 1 (dot3 q.1 q.2)) * cheb u (nx sc 1 (dot3 q.1 q.2)))
    (fun q _ => by
      rw [h1, ev3_dgp sc 1 l _ _ _ (dot3 q.1 q.2) (ev3_crd3 sc 1 0 (h8.pos 1 (by norm_num)).1 _ _ _ _ (by simp))]
      simp only [m3, cheb_zero]; ring)]
  rw [avg_congr (s.samp 7) _ (fun q => (qreal (dot3 s.P q.1) (dot3 s.P q.2) (dot3 q.1 q.2) l).1 * cheb t (nx sc 1 (dot3 s.P q.1)) *
      cheb u (nx sc 1 (dot3 s.P q.2)))
    (fun q _ => by
      obtain ⟨hu, hv, ht⟩ := hO q
      rw [UVT.q, (ev3_qpair _ _ _ _ _ _ _ hu hv ht l).1]
      simp only [m3, cheb_zero, (hc7 q).1, (hc7 q).2]; ring)]
  simp only [Star8.samp, Star8.sO, Star8.sOO, avg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, xO]
  norm_num
  ring


include h8 hwco in
theorem coll_CO (t u : ℕ) :
    ((cparts wone wdC wdO wk wco woo (.C t) (.O u)).map (fun p => partVal (Sx s) Ox (Cx sc s) W p)).sum =
      (1 / 16) * ∑ m ∈ range 8, ((qreal (dot3 s.P (s.cy m)) (dot3 s.P (s.o 0)) (dot3 (s.cy m) (s.o 0)) l).1 *
        cheb t (xC sc s m) * cheb u (xO sc s 0) +
        (qreal (dot3 s.P (s.cy m)) (dot3 s.P (s.o 1)) (dot3 (s.cy m) (s.o 1)) l).1 * cheb t (xC sc s m) * cheb u (xO sc s 1)) := by
  simp only [cparts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal]
  simp only [Sx, Ox, Cx, if_pos (show (6 : ℕ) < 8 by norm_num), hwco]
  have hO := ev3_uvt sc h8 s 6 0 1 (by norm_num) (by norm_num) rfl rfl
  have hc6 : ∀ q : V3 × V3, (crdG sc s 6 q).1 = nx sc 0 (dot3 s.P q.1) ∧ (crdG sc s 6 q).2.1 = nx sc 1 (dot3 s.P q.2) := by
    intro q; simp only [crdG, if_neg (show ¬ (6 : ℕ) < 2 by norm_num)]; exact ⟨rfl, rfl⟩
  rw [avg_congr (s.samp 6) _ (fun q => (qreal (dot3 s.P q.1) (dot3 s.P q.2) (dot3 q.1 q.2) l).1 * cheb t (nx sc 0 (dot3 s.P q.1)) *
      cheb u (nx sc 1 (dot3 s.P q.2)))
    (fun q _ => by
      obtain ⟨hu, hv, ht⟩ := hO q
      rw [UVT.q, (ev3_qpair _ _ _ _ _ _ _ hu hv ht l).1]
      simp only [m3, cheb_zero, (hc6 q).1, (hc6 q).2]; ring)]
  simp only [Star8.samp, Star8.sCO, avg, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, xC, xO, Star8.cy, m8]
  norm_num
  ring

include hwone in
theorem coll_PP :
    ((cparts wone wdC wdO wk wco woo .P .P).map (fun p => partVal (Sx s) Ox (Cx sc s) W p)).sum = 1 := by
  simp only [cparts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal, hwone]
  simp only [Sx, Ox, if_pos (show (0 : ℕ) < 8 by norm_num), ev3_one, m3, cheb_zero]
  rw [show (fun _ : V3 × V3 => (1 : ℝ) * 1 * (1 * 1 * 1) * (1 * 1 * 1)) = (fun _ => (1 : ℝ)) by funext; ring,
    avg_const _ (samp_ne_nil s 0)]
  norm_num

include hwone in
theorem coll_PC (t : ℕ) :
    ((cparts wone wdC wdO wk wco woo .P (.C t)).map (fun p => partVal (Sx s) Ox (Cx sc s) W p)).sum =
      (1 / 8) * ∑ m ∈ range 8, cheb t (xC sc s m) := by
  simp only [cparts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal, hwone]
  simp only [Sx, Ox, Cx, if_pos (show (0 : ℕ) < 8 by norm_num), ev3_one]
  simp only [Star8.samp, Star8.sC, avg, range8, crdG, if_pos (show (0 : ℕ) < 2 by norm_num), m3, cheb_zero,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, xC, Star8.cy, m8, if_true]
  norm_num
  ring

include hwone in
theorem coll_PO (t : ℕ) :
    ((cparts wone wdC wdO wk wco woo .P (.O t)).map (fun p => partVal (Sx s) Ox (Cx sc s) W p)).sum =
      (1 / 2) * (cheb t (xO sc s 0) + cheb t (xO sc s 1)) := by
  simp only [cparts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal, hwone]
  simp only [Sx, Ox, Cx, if_pos (show (1 : ℕ) < 8 by norm_num), ev3_one]
  simp only [Star8.samp, Star8.sO, avg, crdG, if_pos (show (1 : ℕ) < 2 by norm_num), m3, cheb_zero,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, xO]
  norm_num
  ring


theorem re_cmul (c d : ℝ) (X Y : ℂ) : (((c : ℂ) * X) * conj ((d : ℂ) * Y)).re = c * d * (X * conj Y).re := by
  simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem re_sum_sum (S T : Finset ℕ) (a b : ℕ → ℝ) (w v : ℕ → ℂ) :
    ((∑ m ∈ S, (a m : ℂ) * w m) * conj (∑ n ∈ T, (b n : ℂ) * v n)).re =
      ∑ m ∈ S, ∑ n ∈ T, a m * b n * (w m * conj (v n)).re := by
  rw [map_sum, Finset.sum_mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl; intro m _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro n _
  have := re_cmul (a m) (b n) (w m) (v n)
  rw [map_mul, Complex.conj_ofReal] at this ⊢
  rw [← this]

include hP hA in
theorem gq (x y : V3) (hx : dot3 x x = 1) (hy : dot3 y y = 1) :
    ((ze s.P A x) ^ l * conj ((ze s.P A y) ^ l)).re =
      (1 - dot3 s.P A ^ 2) ^ l * (if x = y then (1 - dot3 s.P x ^ 2) ^ l else (qreal (dot3 s.P x) (dot3 s.P y) (dot3 x y) l).1) := by
  rw [gram_q s.P A x y hP hA hx hy l]
  split_ifs with h
  · subst h; rw [hx, (qreal_diag _ l).1]
  · rfl

end coll



theorem Qf_eq (s : Star8) (hcu : ∀ m, dot3 (s.cy m) (s.cy m) = 1) (l m n : ℕ) :
    Qf s l m n = (qreal (um s m) (um s n) (dot3 (s.cy m) (s.cy n)) l).1 := by
  unfold Qf
  split_ifs with h
  · subst h; rw [hcu m, (qreal_diag _ l).1]
  · rfl

theorem cvAt_ones (m n : ℕ) (hm : m < 8) (hn : n < 8) : cvAt [1, 1, 1, 1, 1] m n = 1 := by
  interval_cases m <;> interval_cases n <;> rfl

section collg
variable (sc : Scheme) (h8 : SC8 sc) (s : Star8) (A : V3) (hP : dot3 s.P s.P = 1) (hA : dot3 A A = 1)
  (hcu : ∀ m, dot3 (s.cy m) (s.cy m) = 1) (hou : ∀ j, dot3 (s.o j) (s.o j) = 1)
  (l : ℕ) (W : List CS3) (wone wdC wdO wco woo : ℕ) (wk : List ℕ)
  (hwone : W.getD wone [] = one3) (hwdC : W.getD wdC [] = dgp sc 0 l) (hwdO : W.getD wdO [] = dgp sc 1 l)
  (hw1 : W.getD (wk.getD 0 0) [] = (uvt sc 0 0 2).q l) (hw2 : W.getD (wk.getD 1 0) [] = (uvt sc 0 0 3).q l)
  (hw3 : W.getD (wk.getD 2 0) [] = (uvt sc 0 0 4).q l) (hw4 : W.getD (wk.getD 3 0) [] = (uvt sc 0 0 5).q l)
  (hwco : W.getD wco [] = (uvt sc 0 1 6).q l) (hwoo : W.getD woo [] = (uvt sc 1 1 7).q l)

set_option maxHeartbeats 4000000 in
include h8 hP hA hcu hou hwone hwdC hwdO hw1 hw2 hw3 hw4 hwco hwoo in
theorem coll_gram (a b : Lab) (hab : a.kind ≤ b.kind) (hPa : a = .P → l = 0) (hPb : b = .P → l = 0) :
    ((cparts wone wdC wdO wk wco woo a b).map (fun p => partVal (Sx s) Ox (Cx sc s) W p)).sum *
      (1 - dot3 s.P A ^ 2) ^ l = (Vg sc s A l a * conj (Vg sc s A l b)).re := by
  have hoo : ∀ j, dot3 (oo2 s j) (oo2 s j) = 1 := by intro j; unfold oo2; split_ifs <;> exact hou _
  have ho0 : oo2 s 0 = s.o 0 := rfl
  have ho1 : oo2 s 1 = s.o 1 := rfl
  have gq' : ∀ x y : V3, dot3 x x = 1 → dot3 y y = 1 → ((ze s.P A x) ^ l * conj ((ze s.P A y) ^ l)).re =
      (1 - dot3 s.P A ^ 2) ^ l * (qreal (dot3 s.P x) (dot3 s.P y) (dot3 x y) l).1 :=
    fun x y hx hy => gram_q s.P A x y hP hA hx hy l
  cases a with
  | P =>
    have hl := hPa rfl; subst hl
    cases b with
    | P => rw [coll_PP sc s W wone wdC wdO wco woo wk hwone]; simp [Vg]
    | C t =>
      rw [coll_PC sc s W wone wdC wdO wco woo wk hwone]
      simp only [Vg, pow_zero, mul_one, one_mul, map_mul, Complex.conj_ofReal, map_sum]
      rw [Complex.mul_re, Complex.re_sum, Complex.im_sum]
      simp [Complex.ofReal_re, Complex.ofReal_im, Finset.mul_sum]
    | O t =>
      rw [coll_PO sc s W wone wdC wdO wco woo wk hwone]
      simp only [Vg, pow_zero, mul_one, one_mul, map_mul, Complex.conj_ofReal, map_sum]
      rw [Complex.mul_re, Complex.re_sum, Complex.im_sum]
      simp [Complex.ofReal_re, Complex.ofReal_im, Finset.sum_range_succ, oo2, xO] <;> ring
  | C t =>
    cases b with
    | P => simp [Lab.kind] at hab
    | C u =>
      show ((fparts [1, 1, 1, 1, 1] wdC wk t u).map (fun p => partVal (Sx s) Ox (Cx sc s) W p)).sum * _ = _
      rw [fourier_val sc h8 s l [1, 1, 1, 1, 1] wdC wk W t u hwdC hw1 hw2 hw3 hw4]
      simp only [Vg]
      rw [re_cmul, re_sum_sum]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m hm
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n hn
      rw [gq' _ _ (hcu m) (hcu n), cvAt_ones m n (Finset.mem_range.mp hm) (Finset.mem_range.mp hn), Qf_eq s hcu]
      simp only [um, xC]; push_cast; ring
    | O u =>
      rw [coll_CO sc h8 s l W wone wdC wdO wco woo wk hwco]
      simp only [Vg]
      rw [re_cmul, re_sum_sum]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ho0, ho1]
      simp only [gq' _ _ (hcu _) (hou _), xC, xO]
      ring
  | O t =>
    cases b with
    | P => simp [Lab.kind] at hab
    | C u => simp [Lab.kind] at hab
    | O u =>
      rw [coll_OO sc h8 s l W wone wdC wdO wco woo wk hwdO hwoo]
      simp only [Vg]
      rw [re_cmul, re_sum_sum]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ho0, ho1]
      simp only [gq' _ _ (hou _) (hou _), hou, xO]
      rw [(qreal_diag (dot3 s.P (s.o 0)) l).1, (qreal_diag (dot3 s.P (s.o 1)) l).1]
      ring

end collg


theorem labAt_P (l size i : ℕ) (h : labAt l size i = .P) : l = 0 := by
  unfold labAt at h
  split_ifs at h with h1 <;> first | exact h1 | cases h

set_option maxHeartbeats 1000000 in
theorem coll_psd8 (sc : Scheme) (h8 : SC8 sc) (s : Star8) (hs : Good8 s) (A : V3)
    (hP : dot3 s.P s.P = 1) (hA : dot3 A A = 1) (hcu : ∀ m, dot3 (s.cy m) (s.cy m) = 1)
    (hou : ∀ j, dot3 (s.o j) (s.o j) = 1) (hρ : 0 < 1 - dot3 s.P A ^ 2)
    (l size n : ℕ) (W : List CS3) (cols : List ℕ) (rows : List (List Row))
    (wone wdC wdO wco woo : ℕ) (wk : List ℕ)
    (hwone : W.getD wone [] = one3) (hwdC : W.getD wdC [] = dgp sc 0 l) (hwdO : W.getD wdO [] = dgp sc 1 l)
    (hw1 : W.getD (wk.getD 0 0) [] = (uvt sc 0 0 2).q l) (hw2 : W.getD (wk.getD 1 0) [] = (uvt sc 0 0 3).q l)
    (hw3 : W.getD (wk.getD 2 0) [] = (uvt sc 0 0 4).q l) (hw4 : W.getD (wk.getD 3 0) [] = (uvt sc 0 0 5).q l)
    (hwco : W.getD wco [] = (uvt sc 0 1 6).q l) (hwoo : W.getD woo [] = (uvt sc 1 1 7).q l)
    (P : List (List (List Part))) (hok : blockOK sc.mom sc.supp W cols rows n (.gen P) = true)
    (hPP : ∀ j < n, ∀ i ≤ j, (P.getD j []).getD i [] =
      cparts wone wdC wdO wk wco woo (labAt l size i) (labAt l size j)) :
    PSDn (matOf rows cols (ext (yv sc s))) n := by
  have hρl : 0 < (1 - dot3 s.P A ^ 2) ^ l := pow_pos hρ l
  have kij : ∀ i j, i ≤ j → j < n →
      rval (rowAt rows i j) (fun k => ext (yv sc s) (cols.getD k 0)) * (1 - dot3 s.P A ^ 2) ^ l =
        (Vg sc s A l (labAt l size i) * conj (Vg sc s A l (labAt l size j))).re := by
    intro i j hij hj
    rw [blockOK_entry (Sx s) Ox (Cx sc s) sc.mom sc.supp _ (momsem8 sc h8 s hs) W cols rows n _ hok hij hj]
    simp only [BSpec.parts]
    rw [hPP j hj i hij]
    exact coll_gram sc h8 s A hP hA hcu hou l W wone wdC wdO wco woo wk hwone hwdC hwdO hw1 hw2 hw3 hw4 hwco hwoo
      (labAt l size i) (labAt l size j) (labAt_mono l size i j hij) (labAt_P l size i) (labAt_P l size j)
  have key : ∀ i j, i < n → j < n → matOf rows cols (ext (yv sc s)) i j =
      (Vg sc s A l (labAt l size i) * conj (Vg sc s A l (labAt l size j))).re / (1 - dot3 s.P A ^ 2) ^ l := by
    intro i j hi hj
    rw [eq_div_iff hρl.ne']
    unfold matOf
    split_ifs with h
    · exact kij i j h hj
    · rw [kij j i (by omega) hi, ← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
  set c : ℝ := 1 / Real.sqrt ((1 - dot3 s.P A ^ 2) ^ l)
  have hc : c * c = 1 / (1 - dot3 s.P A ^ 2) ^ l := by
    simp only [c]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hρl.le]
  apply gram_re_psd n (fun i => Vg sc s A l (labAt l size i) * (c : ℂ))
  intro i hi j hj
  rw [key i j hi hj, map_mul, Complex.conj_ofReal]
  have e : Vg sc s A l (labAt l size i) * (c : ℂ) * (conj (Vg sc s A l (labAt l size j)) * (c : ℂ)) =
      (Vg sc s A l (labAt l size i) * conj (Vg sc s A l (labAt l size j))) * ((c * c : ℝ) : ℂ) := by
    push_cast; ring
  have hre : ∀ (z : ℂ) (r : ℝ), (z * (r : ℂ)).re = z.re * r := fun z r => by simp [Complex.mul_re]
  rw [e, hre, hc]
  ring

end Thomson.StarInst

/-! # The star instance, part 7 (degree 8): angle row, convex turns in value form, boxes, objective

Claude, 2026-12-11. The remaining ingredients of the degree-8 assembly: the angle row is nonnegative
given the angle-sum bound, convex-turn blocks given the turn inequality in actual dots, every variable
of the moment vector lies in its box, and the objective evaluates to the star energy. -/

namespace Thomson.StarInst
open Thomson.Sem Thomson.Star Finset
open Thomson.DualCert (Row rval PSDn ext lev Mf loc PB)

/-- Value of a part with trivial Chebyshev factors on a non-chord type. -/
theorem partVal00 (sc : Scheme) (s : Star8) (W : List CS3) (c : ℚ) (g w : ℕ) (hg : g < 8) :
    partVal (Sx s) Ox (Cx sc s) W ⟨c, g, (0, 0, 0), (0, 0, 0), w⟩ =
      c * avg (s.samp g) (fun q => ev3 (W.getD w []) (crdG sc s g q).1 (crdG sc s g q).2.1 (crdG sc s g q).2.2) := by
  unfold partVal
  simp only [Sx, Ox, Cx, if_pos hg]
  congr 1
  apply avg_congr; intro q _
  simp [m3, cheb_zero]

/-! ## The angle row -/

noncomputable def angF (s : Star8) (terms : List (ℕ × ℕ × ℕ × ℚ)) (q : V3 × V3) : ℝ :=
  (terms.map (fun t => (t.2.2.2 : ℝ) *
    ((dot3 s.P q.1 ^ t.1 * dot3 s.P q.2 ^ t.2.1 + dot3 s.P q.1 ^ t.2.1 * dot3 s.P q.2 ^ t.1) / 2 *
      (dot3 q.1 q.2 - dot3 s.P q.1 * dot3 s.P q.2) ^ t.2.2.1))).sum

theorem angle_nn8 (sc : Scheme) (h8 : SC8 sc) (s : Star8) (hs : Good8 s) (W : List CS3) (K : ℚ)
    (wone wang : ℕ) (terms : List (ℕ × ℕ × ℕ × ℚ)) (row : Row)
    (hwone : W.getD wone [] = one3) (hwang : W.getD wang [] = (uvt sc 0 0 2).angle terms)
    (hrow : (partsOK sc.supp W [⟨K, 0, (0, 0, 0), (0, 0, 0), wone⟩, ⟨-1, 2, (0, 0, 0), (0, 0, 0), wang⟩] &&
      row == entryRow sc.mom W [⟨K, 0, (0, 0, 0), (0, 0, 0), wone⟩, ⟨-1, 2, (0, 0, 0), (0, 0, 0), wang⟩]) = true)
    (hang : avg (s.samp 2) (angF s terms) ≤ K) :
    0 ≤ rval row (ext (yv sc s)) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hrow
  obtain ⟨hok, hr⟩ := hrow
  rw [hr, rval_entryRow (Sx s) Ox (Cx sc s) sc.mom sc.supp _ (momsem8 sc h8 s hs) W _ hok]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [partVal00 sc s W K 0 wone (by norm_num), partVal00 sc s W (-1) 2 wang (by norm_num), hwone, hwang]
  rw [avg_congr (s.samp 0) _ (fun _ => (1 : ℝ)) (fun q _ => ev3_one _ _ _), avg_const _ (samp_ne_nil s 0)]
  rw [avg_congr (s.samp 2) _ (angF s terms) (fun q _ => by
      obtain ⟨hu, hv, ht⟩ := ev3_uvt sc h8 s 2 0 0 le_rfl (by norm_num) rfl rfl q
      rw [ev3_angle _ _ _ _ _ _ _ hu hv ht]; rfl)]
  push_cast
  linarith

/-! ## Convex turns with the hypothesis in actual dots -/

/-- `(1 + u - v - t) · Q(v̂, t̂) + e` for a pair `(a, b)` of link points. -/
noncomputable def turnV (sc : Scheme) (s : Star8) (d : List ((ℕ × ℕ) × ℚ) × ℚ) (a b : V3) : ℝ :=
  (1 + dot3 s.P a - dot3 s.P b - dot3 a b) *
    (d.1.map (fun t => (t.2 : ℝ) * (cheb t.1.1 (nx sc 0 (dot3 s.P b)) * cheb t.1.2 (nx sc 2 (dot3 a b))))).sum + d.2

theorem cvx_psd8' (sc : Scheme) (h8 : SC8 sc) (s : Star8) (hs : Good8 s) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ) (d : List ((ℕ × ℕ) × ℚ) × ℚ) (σ : ℚ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 2 basis w) = true)
    (hbasis : ∀ i < n, basis.getD i (0, 0, 0) = (i, 0, 0))
    (hW : W.getD w [] = (uvt sc 0 0 2).cvx d.1 d.2 σ) (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1)
    (hu : ∀ m, |nx sc 0 (dot3 s.P (s.cy m))| ≤ 1)
    (hturn : ∀ m ∈ List.range 8,
      0 ≤ turnV sc s d (s.cy m) (s.cy (m + 1)) + turnV sc s d (s.cy m) (s.cy (m + 8 - 1))) :
    PSDn (matOf rows cols (ext (yv sc s))) n := by
  apply cvx_psd8 sc h8 s hs W cols rows n basis w hok hbasis
  intro m hm
  have hval : ∀ q : V3 × V3, q.1 = s.cy m →
      ev3 (W.getD w []) (crdG sc s 2 q).1 (crdG sc s 2 q).2.1 (crdG sc s 2 q).2.2 =
        turnV sc s d q.1 q.2 * (if σ = 0 then 1 else 1 + σ * nx sc 0 (dot3 s.P (s.cy m))) := by
    intro q hq
    obtain ⟨hu', hv', ht'⟩ := ev3_uvt sc h8 s 2 0 0 le_rfl (by norm_num) rfl rfl q
    rw [hW, ev3_cvx _ _ _ _ _ _ _ hu' hv' ht']
    have hc : crdG sc s 2 q = (nx sc 0 (dot3 s.P q.1), nx sc 0 (dot3 s.P q.2), nx sc 2 (dot3 q.1 q.2)) := by
      simp only [crdG, if_neg (show ¬ (2 : ℕ) < 2 by norm_num)]; rfl
    rw [hc]
    simp only [turnV, hq]
  rw [hval (s.cy m, s.cy (m + 1)) rfl, hval (s.cy m, s.cy (m + 8 - 1)) rfl]
  dsimp only
  have hf : 0 ≤ (if σ = 0 then (1 : ℝ) else 1 + σ * nx sc 0 (dot3 s.P (s.cy m))) := by
    have hb := abs_le.mp (hu m)
    rcases hσ with rfl | rfl | rfl <;> simp <;> linarith
  have := hturn m hm
  nlinarith [mul_nonneg hf this]

/-! ## Box bounds -/

theorem avg_le_of {α : Type*} (L : List α) (hL : L ≠ []) (f : α → ℝ) (c : ℝ) (h : ∀ q ∈ L, f q ≤ c) :
    avg L f ≤ c := by
  have hl : (0 : ℝ) < L.length := by exact_mod_cast List.length_pos_iff.mpr hL
  have hs : (L.map f).sum ≤ (L.map (fun _ => c)).sum := List.sum_le_sum h
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul] at hs
  unfold avg
  rw [div_le_iff₀ hl]
  linarith

theorem abs_avg_le {α : Type*} (L : List α) (hL : L ≠ []) (f : α → ℝ) (c : ℝ) (h : ∀ q ∈ L, |f q| ≤ c) :
    |avg L f| ≤ c := by
  rw [abs_le]
  constructor
  · have h1 : avg L (fun q => (-1) * f q) ≤ c :=
      avg_le_of L hL _ c (fun q hq => by have := abs_le.mp (h q hq); linarith)
    rw [avg_mul] at h1
    linarith
  · exact avg_le_of L hL f c (fun q hq => (abs_le.mp (h q hq)).2)

theorem m3_abs_le (k : K3) (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) : |m3 k x y z| ≤ 1 := by
  unfold m3
  rw [abs_mul, abs_mul]
  have h1 := cheb_abs_le x hx k.1
  have h2 := cheb_abs_le y hy k.2.1
  have h3 := cheb_abs_le z hz k.2.2
  have hab : |cheb k.1 x| * |cheb k.2.1 y| ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (abs_nonneg (cheb k.2.1 y)), abs_nonneg (cheb k.1 x)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (abs_nonneg (cheb k.2.2 z)), abs_nonneg (cheb k.2.2 z),
    mul_nonneg (abs_nonneg (cheb k.1 x)) (abs_nonneg (cheb k.2.1 y))]

theorem div8 (sc : Scheme) (j : ℕ) (hj : j < 8 * sc.BLK) : j / sc.BLK < 8 := by
  apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_comm]; exact hj

theorem box8 (sc : Scheme) (h8 : SC8 sc) (s : Star8) (hs : Good8 s) (limT : ℚ) (hlim1 : 1 ≤ limT)
    (hw : ∀ g < 8, 0 < (sc.cst g).2.2.2 ∧ 0 < (sc.cst g).2.2.1 - (sc.cst g).2.2.2 ∧
      1 / ((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ≤ limT)
    (hsh : ∀ g < 8, ∀ q ∈ s.samp g, |sh sc g q.1 q.2| ≤ 1)
    (hcrd : ∀ g < 8, ∀ q ∈ s.samp g, |(crdG sc s g q).1| ≤ 1 ∧ |(crdG sc s g q).2.1| ≤ 1 ∧ |(crdG sc s g q).2.2| ≤ 1) :
    ∀ j < 8 * sc.BLK, |yv sc s j| ≤ (((if j % sc.BLK ≤ sc.A then limT else 1 : ℚ)) : ℝ) := by
  intro j hj
  have hg : j / sc.BLK < 8 := div8 sc j hj
  have hT1 : (1 : ℝ) ≤ limT := by exact_mod_cast hlim1
  unfold yv
  rw [if_pos hg]
  by_cases hA : j % sc.BLK ≤ sc.A
  · simp only [if_pos hA]
    by_cases h1 : j % sc.BLK = 1
    · simp only [if_pos h1, abs_zero]; linarith
    · simp only [if_neg h1]
      apply abs_avg_le _ (samp_ne_nil s _)
      intro q hq
      obtain ⟨hw0, hd, hT⟩ := hw _ hg
      have hsq := abs_le.mp (hsh _ hg q hq)
      have hpos := chd_pos q.1 q.2 (hs _ hg q hq)
      have e := sh_chd sc (j / sc.BLK) (ne_of_gt hw0) q.1 q.2
      have hw0' : (0 : ℝ) < (sc.cst (j / sc.BLK)).2.2.2 := by exact_mod_cast hw0
      have hd' : (0 : ℝ) < ((sc.cst (j / sc.BLK)).2.2.1 : ℝ) - (sc.cst (j / sc.BLK)).2.2.2 := by
        have : ((0 : ℚ) : ℝ) < (((sc.cst (j / sc.BLK)).2.2.1 - (sc.cst (j / sc.BLK)).2.2.2 : ℚ) : ℝ) := by
          exact_mod_cast hd
        push_cast at this; exact this
      have hchd : ((sc.cst (j / sc.BLK)).2.2.1 : ℝ) - (sc.cst (j / sc.BLK)).2.2.2 ≤ chd q.1 q.2 := by
        nlinarith [mul_nonneg hw0'.le (show (0 : ℝ) ≤ sh sc (j / sc.BLK) q.1 q.2 + 1 by linarith [hsq.1])]
      have hT' : (1 : ℝ) / (((sc.cst (j / sc.BLK)).2.2.1 : ℝ) - (sc.cst (j / sc.BLK)).2.2.2) ≤ limT := by
        have : (((1 / ((sc.cst (j / sc.BLK)).2.2.1 - (sc.cst (j / sc.BLK)).2.2.2) : ℚ)) : ℝ) ≤ ((limT : ℚ) : ℝ) := by
          exact_mod_cast hT
        push_cast at this; exact this
      rw [abs_div, abs_of_pos hpos]
      have hc := cheb_abs_le _ (hsh _ hg q hq) (j % sc.BLK)
      calc |cheb (j % sc.BLK) (sh sc (j / sc.BLK) q.1 q.2)| / chd q.1 q.2 ≤ 1 / chd q.1 q.2 := by
            rw [div_le_div_iff_of_pos_right hpos]; exact hc
        _ ≤ 1 / (((sc.cst (j / sc.BLK)).2.2.1 : ℝ) - (sc.cst (j / sc.BLK)).2.2.2) :=
            one_div_le_one_div_of_le hd' hchd
        _ ≤ limT := hT'
  · simp only [if_neg hA]
    push_cast
    apply abs_avg_le _ (samp_ne_nil s _)
    intro q hq
    obtain ⟨a, b, c⟩ := hcrd _ hg q hq
    exact m3_abs_le _ _ _ _ a b c

/-! ## Objective and box lists -/

def objL (sc : Scheme) (cnt : List ℚ) : List ℚ :=
  (List.range (8 * sc.BLK)).map (fun j => if j % sc.BLK = 0 then cnt.getD (j / sc.BLK) 0 else 0)
def limL (sc : Scheme) (limT : ℚ) : List ℚ :=
  (List.range (8 * sc.BLK)).map (fun j => if j % sc.BLK ≤ sc.A then limT else 1)

theorem getD_map_range (N : ℕ) (f : ℕ → ℚ) (j : ℕ) (hj : j < N) : ((List.range N).map f).getD j 0 = f j := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem objL_len (sc : Scheme) (cnt : List ℚ) : (objL sc cnt).length = 8 * sc.BLK := by simp [objL]

theorem sum_range_mul8 (B : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (8 * B), f j = ∑ g ∈ range 8, ∑ r ∈ range B, f (g * B + r) := by
  have : ∀ a, ∑ j ∈ range (a * B), f j = ∑ g ∈ range a, ∑ r ∈ range B, f (g * B + r) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih => rw [add_mul, one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  exact this 8

theorem idx_lt (B g r : ℕ) (hg : g < 8) (hr : r < B) : g * B + r < 8 * B := by
  calc g * B + r < g * B + B := by omega
    _ = (g + 1) * B := by ring
    _ ≤ 8 * B := Nat.mul_le_mul_right _ (by omega)

theorem obj_eval (sc : Scheme) (cnt : List ℚ) (y : ℕ → ℝ) :
    lev (objL sc cnt) y 0 = ∑ g ∈ range 8, (cnt.getD g 0 : ℝ) * y (g * sc.BLK) := by
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  rw [Thomson.DualCert.lev_eq_sum, objL_len, sum_range_mul8]
  apply Finset.sum_congr rfl; intro g hg
  have hg8 := Finset.mem_range.mp hg
  rw [Finset.sum_eq_single 0]
  · rw [objL, getD_map_range _ _ _ (idx_lt _ _ _ hg8 hB)]
    simp [Nat.mul_div_cancel _ hB]
  · intro r hr hr0
    have hr' := Finset.mem_range.mp hr
    rw [objL, getD_map_range _ _ _ (idx_lt _ _ _ hg8 hr')]
    have : (g * sc.BLK + r) % sc.BLK = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
    simp [this, hr0]
  · intro h; exact absurd (Finset.mem_range.mpr hB) h

theorem yv_T0 (sc : Scheme) (s : Star8) (g : ℕ) (hg : g < 8) :
    yv sc s (g * sc.BLK) = avg (s.samp g) (fun q => 1 / chd q.1 q.2) := by
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  have e1 : g * sc.BLK / sc.BLK = g := Nat.mul_div_cancel _ hB
  have e2 : g * sc.BLK % sc.BLK = 0 := by simp
  unfold yv
  rw [e1, e2, if_pos hg, if_pos (Nat.zero_le _), if_neg (show ¬ (0 : ℕ) = 1 by norm_num)]
  apply avg_congr; intro q _; rw [cheb_zero]

/-! ## Block lists, matrices, frames -/

def genP (n : ℕ) (f : ℕ → ℕ → List Part) : List (List (List Part)) :=
  (List.range n).map (fun j => (List.range (j + 1)).map (fun i => f i j))

theorem genP_get (n : ℕ) (f : ℕ → ℕ → List Part) (j i : ℕ) (hj : j < n) (hi : i ≤ j) :
    ((genP n f).getD j []).getD i [] = f i j := by
  simp [genP, List.getD_eq_getElem?_getD, hj, Nat.lt_succ_of_le hi]

theorem Mf_loc (b : PB) (x : ℕ → ℝ) : Mf b (loc b x) = matOf b.rows b.cols x := by
  funext i j; rfl

theorem allPSD_cons {y : ℕ → ℝ} {b : PB} {l : List PB} (h : PSDn (Mf b (loc b y)) b.n)
    (hl : ∀ b ∈ l, PSDn (Mf b (loc b y)) b.n) : ∀ b' ∈ b :: l, PSDn (Mf b' (loc b' y)) b'.n :=
  List.forall_mem_cons.mpr ⟨h, hl⟩

theorem exists_frame (P : V3) (hP : dot3 P P = 1) : ∃ A : V3, dot3 A A = 1 ∧ 0 < 1 - dot3 P A ^ 2 := by
  have hs : P 0 * P 0 + P 1 * P 1 + P 2 * P 2 = 1 := by simpa [dot3, Fin.sum_univ_three] using hP
  by_cases h0 : P 0 * P 0 < 1
  · refine ⟨fun k => if k = 0 then 1 else 0, ?_, ?_⟩
    · simp [dot3, Fin.sum_univ_three]
    · have hd : dot3 P (fun k => if k = 0 then 1 else 0) = P 0 := by simp [dot3, Fin.sum_univ_three]
      rw [hd]; nlinarith
  · refine ⟨fun k => if k = 1 then 1 else 0, ?_, ?_⟩
    · simp [dot3, Fin.sum_univ_three]
    · have hd : dot3 P (fun k => if k = 1 then 1 else 0) = P 1 := by simp [dot3, Fin.sum_univ_three]
      rw [hd]; nlinarith [mul_self_nonneg (P 1), mul_self_nonneg (P 2)]

/-! ## Geometric hypotheses of the degree-8 star -/

/-- Face-height value of an `s1` sample. -/
noncomputable def faceV (s : Star8) (c2 : ℚ) (q : V3 × V3) : ℝ :=
  (1 + 2 * dot3 s.P q.1 * dot3 s.P q.2 * dot3 q.1 q.2 - dot3 s.P q.1 ^ 2 - dot3 s.P q.2 ^ 2 - dot3 q.1 q.2 ^ 2) -
    c2 * (4 * (1 - dot3 s.P q.1) * (1 - dot3 s.P q.2) - (1 - dot3 s.P q.1 - dot3 s.P q.2 + dot3 q.1 q.2) ^ 2)

structure Hyp8 (sc : Scheme) (s : Star8) (c2 : ℚ) (cvxD : List (List ((ℕ × ℕ) × ℚ) × ℚ))
    (terms : List (ℕ × ℕ × ℕ × ℚ)) (K : ℚ) : Prop where
  good : Good8 s
  uP : dot3 s.P s.P = 1
  uC : ∀ m, dot3 (s.cy m) (s.cy m) = 1
  uO : ∀ j, dot3 (s.o j) (s.o j) = 1
  sh : ∀ g < 8, ∀ q ∈ s.samp g, |sh sc g q.1 q.2| ≤ 1
  crd : ∀ g < 8, ∀ q ∈ s.samp g, |(crdG sc s g q).1| ≤ 1 ∧ |(crdG sc s g q).2.1| ≤ 1 ∧ |(crdG sc s g q).2.2| ≤ 1
  uC1 : ∀ m, |nx sc 0 (dot3 s.P (s.cy m))| ≤ 1
  face : ∀ q ∈ s.samp 2, 0 ≤ faceV s c2 q
  turn : ∀ i < cvxD.length, ∀ m ∈ List.range 8,
    0 ≤ turnV sc s (cvxD.getD i ([], 0)) (s.cy m) (s.cy (m + 1)) +
      turnV sc s (cvxD.getD i ([], 0)) (s.cy m) (s.cy (m + 8 - 1))
  ang : avg (s.samp 2) (angF s terms) ≤ K

/-- Star energy in sample form: `Σ_g count_g · avg_g (1/chord)`. -/
noncomputable def starE (s : Star8) (cnt : List ℚ) : ℝ :=
  ∑ g ∈ range 8, (cnt.getD g 0 : ℝ) * avg (s.samp g) (fun q => 1 / chd q.1 q.2)

theorem obj_star (sc : Scheme) (s : Star8) (cnt : List ℚ) :
    lev (objL sc cnt) (yv sc s) 0 = starE s cnt := by
  rw [obj_eval]
  unfold starE
  apply Finset.sum_congr rfl; intro g hg
  rw [yv_T0 sc s g (Finset.mem_range.mp hg)]

end Thomson.StarInst

/-! # The star instance, part 8 (degree 8): sample ranges from dot ranges

Claude, 2026-12-11. The range hypotheses of `Hyp8` (`|ŝ| ≤ 1`, coordinates in `[-1, 1]`) follow from one
geometric input: every dot of a type lies in the rational interval `[c - r, c + r]` of that type (the
type's own dot for chords, the group intervals for the spoke dots of mixed types). The chord interval
`[wc - wr, wc + wr]` encloses the chords of the dot interval (kernel-checked facts `RngData`). -/

namespace Thomson.StarInst
open Thomson.Sem Thomson.Star Finset
open Thomson.DualCert (Row rval PSDn ext)

/-- `t` lies in the dot interval of type `g`. -/
def inR (sc : Scheme) (g : ℕ) (t : ℝ) : Prop := ((sc.cst g).1 : ℝ) - (sc.cst g).2.1 ≤ t ∧ t ≤ ((sc.cst g).1 : ℝ) + (sc.cst g).2.1

/-- Facts on the normalisation constants (decidable; checked by `decide` on the data). -/
def rngOK (sc : Scheme) (g : ℕ) : Prop :=
  0 < (sc.cst g).2.1 ∧ 0 < (sc.cst g).2.2.2 ∧ 0 ≤ (sc.cst g).2.2.1 - (sc.cst g).2.2.2 ∧
  (sc.cst g).1 + (sc.cst g).2.1 ≤ 1 ∧
  ((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ^ 2 ≤ 2 - 2 * ((sc.cst g).1 + (sc.cst g).2.1) ∧
  2 - 2 * ((sc.cst g).1 - (sc.cst g).2.1) ≤ ((sc.cst g).2.2.1 + (sc.cst g).2.2.2) ^ 2

theorem nx_abs (sc : Scheme) (g : ℕ) (t : ℝ) (hr : 0 < (sc.cst g).2.1) (h : inR sc g t) : |nx sc g t| ≤ 1 := by
  have hr' : (0 : ℝ) < (sc.cst g).2.1 := by exact_mod_cast hr
  unfold nx
  rw [abs_div, abs_of_pos hr', div_le_one hr', abs_le]
  obtain ⟨h1, h2⟩ := h
  constructor <;> linarith

theorem sh_abs (sc : Scheme) (g : ℕ) (a b : V3) (hd : rngOK sc g) (h : inR sc g (dot3 a b)) :
    |sh sc g a b| ≤ 1 := by
  obtain ⟨hr, hw, hd0, hc1, hlo, hhi⟩ := hd
  obtain ⟨h1, h2⟩ := h
  have hw' : (0 : ℝ) < (sc.cst g).2.2.2 := by exact_mod_cast hw
  have hd0' : (0 : ℝ) ≤ ((sc.cst g).2.2.1 : ℝ) - (sc.cst g).2.2.2 := by
    have : ((0 : ℚ) : ℝ) ≤ (((sc.cst g).2.2.1 - (sc.cst g).2.2.2 : ℚ) : ℝ) := by exact_mod_cast hd0
    push_cast at this; exact this
  have hc1' : ((sc.cst g).1 : ℝ) + (sc.cst g).2.1 ≤ 1 := by
    have : (((sc.cst g).1 + (sc.cst g).2.1 : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by exact_mod_cast hc1
    push_cast at this; exact this
  have hlo' : (((sc.cst g).2.2.1 : ℝ) - (sc.cst g).2.2.2) ^ 2 ≤ 2 - 2 * (((sc.cst g).1 : ℝ) + (sc.cst g).2.1) := by
    have : (((((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ^ 2 : ℚ)) : ℝ) ≤ (((2 - 2 * ((sc.cst g).1 + (sc.cst g).2.1) : ℚ)) : ℝ) := by
      exact_mod_cast hlo
    push_cast at this; exact this
  have hhi' : 2 - 2 * (((sc.cst g).1 : ℝ) - (sc.cst g).2.1) ≤ (((sc.cst g).2.2.1 : ℝ) + (sc.cst g).2.2.2) ^ 2 := by
    have : (((2 - 2 * ((sc.cst g).1 - (sc.cst g).2.1) : ℚ)) : ℝ) ≤ (((((sc.cst g).2.2.1 + (sc.cst g).2.2.2) ^ 2 : ℚ)) : ℝ) := by
      exact_mod_cast hhi
    push_cast at this; exact this
  have hdot1 : dot3 a b ≤ 1 := by linarith
  have hc2 := chd_sq a b hdot1
  have hc0 : 0 ≤ chd a b := Real.sqrt_nonneg _
  have e := sh_chd sc g (ne_of_gt hw) a b
  have hlow : ((sc.cst g).2.2.1 : ℝ) - (sc.cst g).2.2.2 ≤ chd a b := by
    by_contra hc
    push_neg at hc
    have := mul_self_lt_mul_self hc0 hc
    nlinarith
  have hup : chd a b ≤ ((sc.cst g).2.2.1 : ℝ) + (sc.cst g).2.2.2 := by
    by_contra hc
    push_neg at hc
    have h0 : (0 : ℝ) ≤ ((sc.cst g).2.2.1 : ℝ) + (sc.cst g).2.2.2 := by linarith
    have := mul_self_lt_mul_self h0 hc
    nlinarith
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-! ## Degree-8 samples -/

theorem cy_mod (s : Star8) (m : ℕ) : s.cy m = s.cy (m % 8) := by
  simp [Star8.cy, m8, Nat.mod_mod]

theorem sC_mem (s : Star8) (m : ℕ) : (s.P, s.cy m) ∈ s.samp 0 := by
  rw [cy_mod]
  show (s.P, s.cy (m % 8)) ∈ s.sC
  simp only [Star8.sC, List.mem_map, List.mem_range]
  exact ⟨m % 8, Nat.mod_lt _ (by norm_num), rfl⟩

/-- Dot ranges of a degree-8 star: the pair dot of every sample lies in its type's interval, and for a
mixed type the two spoke dots lie in the intervals of the two groups. -/
def Rng8 (sc : Scheme) (s : Star8) : Prop :=
  ∀ g < 8, ∀ q ∈ s.samp g, inR sc g (dot3 q.1 q.2) ∧
    (2 ≤ g → inR sc (paL.getD g 0) (dot3 s.P q.1) ∧ inR sc (pbL.getD g 0) (dot3 s.P q.2))

theorem rng_sh (sc : Scheme) (s : Star8) (hd : ∀ g < 8, rngOK sc g) (h : Rng8 sc s) :
    ∀ g < 8, ∀ q ∈ s.samp g, |sh sc g q.1 q.2| ≤ 1 :=
  fun g hg q hq => sh_abs sc g q.1 q.2 (hd g hg) (h g hg q hq).1

theorem rng_crd (sc : Scheme) (s : Star8) (hd : ∀ g < 8, rngOK sc g) (h : Rng8 sc s) :
    ∀ g < 8, ∀ q ∈ s.samp g, |(crdG sc s g q).1| ≤ 1 ∧ |(crdG sc s g q).2.1| ≤ 1 ∧ |(crdG sc s g q).2.2| ≤ 1 := by
  intro g hg q hq
  obtain ⟨h0, h2⟩ := h g hg q hq
  by_cases hG : g < 2
  · simp only [crdG, if_pos hG, abs_zero, zero_le_one, and_true]
    exact nx_abs sc g _ (hd g hg).1 h0
  · obtain ⟨ha, hb⟩ := h2 (by omega)
    have hpa : paL.getD g 0 < 8 := by interval_cases g <;> decide
    have hpb : pbL.getD g 0 < 8 := by interval_cases g <;> decide
    simp only [crdG, if_neg hG]
    exact ⟨nx_abs sc _ _ (hd _ hpa).1 ha, nx_abs sc _ _ (hd _ hpb).1 hb, nx_abs sc g _ (hd g hg).1 h0⟩

theorem rng_uC1 (sc : Scheme) (s : Star8) (hd : ∀ g < 8, rngOK sc g) (h : Rng8 sc s) :
    ∀ m, |nx sc 0 (dot3 s.P (s.cy m))| ≤ 1 :=
  fun m => nx_abs sc 0 _ (hd 0 (by norm_num)).1 (h 0 (by norm_num) _ (sC_mem s m)).1

/-- The geometric hypotheses with the ranges given as dot intervals. -/
structure Geo8 (sc : Scheme) (s : Star8) (c2 : ℚ) (cvxD : List (List ((ℕ × ℕ) × ℚ) × ℚ))
    (terms : List (ℕ × ℕ × ℕ × ℚ)) (K : ℚ) : Prop where
  good : Good8 s
  uP : dot3 s.P s.P = 1
  uC : ∀ m, dot3 (s.cy m) (s.cy m) = 1
  uO : ∀ j, dot3 (s.o j) (s.o j) = 1
  rng : Rng8 sc s
  face : ∀ q ∈ s.samp 2, 0 ≤ faceV s c2 q
  turn : ∀ i < cvxD.length, ∀ m ∈ List.range 8,
    0 ≤ turnV sc s (cvxD.getD i ([], 0)) (s.cy m) (s.cy (m + 1)) +
      turnV sc s (cvxD.getD i ([], 0)) (s.cy m) (s.cy (m + 8 - 1))
  ang : avg (s.samp 2) (angF s terms) ≤ K

theorem hyp_of_geo (sc : Scheme) (s : Star8) (c2 : ℚ) (cvxD : List (List ((ℕ × ℕ) × ℚ) × ℚ))
    (terms : List (ℕ × ℕ × ℕ × ℚ)) (K : ℚ) (hd : ∀ g < 8, rngOK sc g) (h : Geo8 sc s c2 cvxD terms K) :
    Hyp8 sc s c2 cvxD terms K :=
  ⟨h.good, h.uP, h.uC, h.uO, rng_sh sc s hd h.rng, rng_crd sc s hd h.rng, rng_uC1 sc s hd h.rng, h.face, h.turn, h.ang⟩

end Thomson.StarInst

/-! # The star instance, part 9 (degree 8): the star energy is the pair energy of the eleven points

Claude, 2026-12-11. `starE s cnt8 = Σ_{i<j} 1/|x_i - x_j|` over the list `P, c 0 … c 7, o 0, o 1`
(chord `chd a b = √(2 - 2 a·b)`). -/

namespace Thomson.StarInst
open Thomson.Sem Thomson.Star Finset

/-- Sum of `1/chord` over the unordered pairs of a list. -/
noncomputable def pairE : List V3 → ℝ
  | [] => 0
  | a :: L => (L.map (fun b => 1 / chd a b)).sum + pairE L

def pts8 (s : Star8) : List V3 :=
  [s.P, s.cy 0, s.cy 1, s.cy 2, s.cy 3, s.cy 4, s.cy 5, s.cy 6, s.cy 7, s.o 0, s.o 1]

def cnt8 : List ℚ := [8, 2, 8, 8, 8, 4, 16, 1]

theorem starE_pairs (s : Star8) : starE s cnt8 = pairE (pts8 s) := by
  simp only [starE, pairE, pts8, cnt8, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.getD_cons_zero, List.getD_cons_succ, samp_eq]
  norm_num [Star8.sC, Star8.sO, Star8.sS, Star8.sCO, Star8.sOO, avg, range8, Star8.cy, m8]
  simp only [chd, dot3, Fin.sum_univ_three]
  ring_nf

end Thomson.StarInst

/-! # Geometry of a supporting face (pure algebra)

Claude, 2026-12-11. For three unit vectors `P, a, b` on a plane `n·x = h` (`n` a unit normal), the Gram
determinant equals `h² ·` (squared cross product of the edges): `det = h² · area`, with
`det = 1 + 2uvt - u² - v² - t²`, `area = 4(1-u)(1-v) - (1-u-v+t)²` (`u = P·a`, `v = P·b`, `t = a·b`).
Hence a face whose plane height is at least `√c2` satisfies the face-height row `det - c2·area ≥ 0`.
The edge identities are those of `Thomson.Frame3D.gram_height_scalar` (Angle78_final). -/

namespace Thomson.StarInst
open Finset

/-- Face-height row for a supporting face of height `h ≥ σ` with `c2 ≤ σ²`, `0 ≤ σ`. -/
theorem faceV_of_support (s : Star8) (c2 : ℚ) (q : V3 × V3) (n : V3) (σ : ℝ)
    (hP : dot3 s.P s.P = 1) (ha : dot3 q.1 q.1 = 1) (hb : dot3 q.2 q.2 = 1) (hn : dot3 n n = 1)
    (hna : dot3 n q.1 = dot3 n s.P) (hnb : dot3 n q.2 = dot3 n s.P)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ dot3 n s.P) (hc : (c2 : ℝ) ≤ σ ^ 2) : 0 ≤ faceV s c2 q := by
  obtain ⟨e, harea⟩ := face_height s.P q.1 q.2 n hP ha hb hn hna hnb
  unfold faceV
  rw [e]
  have hh : (c2 : ℝ) ≤ dot3 n s.P ^ 2 := le_trans hc (by nlinarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) harea]

end Thomson.StarInst

/-! # The star of a degree-8 vertex satisfies the range and face hypotheses (Claude, 2026-12-11)

For a physical triangulating mesh and a vertex `v` of degree 8: the link cycle `c` and the two other
sites `o` form a `Star8` whose pair energy is the Thomson energy, all of whose sample dots lie in the
type intervals of the certificate (`Rng8`), and whose link faces satisfy the face-height row. -/

namespace Thomson.StarBridge
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable SphereTriang Finset Thomson.StarInst Thomson.Sem

def starOf (p : Configuration 11) (v : Fin 11) (c : Fin 8 → Fin 11) (o : Fin 2 → Fin 11) : Star8 :=
  ⟨p v, fun m => p (c m), fun j => p (o j)⟩

/-- `c` is the link cycle of `v` (consecutive pairs span faces) and `o` the two other sites. -/
structure IsStar8 (fs : List Face) (v : Fin 11) (c : Fin 8 → Fin 11) (o : Fin 2 → Fin 11) : Prop where
  cinj : Function.Injective c
  oinj : Function.Injective o
  cv : ∀ k, c k ≠ v
  ov : ∀ j, o j ≠ v
  oc : ∀ j k, o j ≠ c k
  face : ∀ k : Fin 8, ∃ g ∈ fs, faceToFinset g = {v, c k, c (k + 1)}
  allf : ∀ g ∈ fs, v ∈ faceToFinset g → ∃ k : Fin 8, faceToFinset g = {v, c k, c (k + 1)}
  nonnb : ∀ j, o j ∉ neighbors fs v

theorem exists_star8 {p : Configuration 11} {fs : List Face} (ht : Triangulates p fs) (v : Fin 11)
    (h8 : (neighbors fs v).card = 8) : ∃ c o, IsStar8 fs v c o := by
  obtain ⟨c0, hd, hcv, hface, hall, hnb⟩ := link_len ht v
  let c : Fin 8 → Fin 11 := fun k => c0 (Fin.cast h8.symm k)
  have hnx : ∀ k : Fin 8, nxt (by omega) (Fin.cast h8.symm k) = Fin.cast h8.symm (k + 1) := by
    intro k; ext; simp [nxt, Fin.val_add, h8]
  have hsub : neighbors fs v ⊆ univ.erase v := by
    intro j hj
    rw [mem_neighbors'] at hj
    exact Finset.mem_erase.mpr ⟨fun h => hj.1 h.symm, Finset.mem_univ _⟩
  set O := (univ.erase v) \ neighbors fs v with hO
  have hcardO : O.card = 2 := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [h8, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h
    rw [hO]; omega
  let o : Fin 2 → Fin 11 := fun j => O.orderEmbOfFin hcardO j
  have hoO : ∀ j, o j ∈ O := fun j => Finset.orderEmbOfFin_mem O hcardO j
  refine ⟨c, o, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b h; exact Fin.cast_injective _ (c0.injective h)
  · intro a b h; exact (O.orderEmbOfFin hcardO).injective h
  · intro k; exact hcv _
  · intro j h; have := hoO j; rw [hO, Finset.mem_sdiff, Finset.mem_erase] at this; exact this.1.1 h
  · intro j k h
    have := hoO j
    rw [hO, Finset.mem_sdiff] at this
    apply this.2
    rw [hnb, h]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · intro k
    obtain ⟨g, hg, hgk⟩ := hface (Fin.cast h8.symm k)
    exact ⟨g, hg, by rw [hgk, hnx]⟩
  · intro g hg hvg
    obtain ⟨k, hk⟩ := hall g hg hvg
    refine ⟨Fin.cast h8 k, ?_⟩
    have e1 : c (Fin.cast h8 k) = c0 k := by simp [c]
    have e2 : nxt (by omega) k = Fin.cast h8.symm (Fin.cast h8 k + 1) := by
      rw [← hnx]; simp
    rw [hk, e1, e2]
  · intro j; have := hoO j; rw [hO, Finset.mem_sdiff] at this; exact this.2

/-! ## Dots of the sites -/

section dots
variable {p : Configuration 11} {fs : List Face}

end dots

/-! ## The star: samples, ranges, faces -/

section star
variable {p : Configuration 11} {fs : List Face} {v : Fin 11} {c : Fin 8 → Fin 11} {o : Fin 2 → Fin 11}

theorem m8_add (m d : ℕ) : m8 (m + d) = m8 m + m8 d := by
  ext; simp [m8, Fin.val_add, Nat.add_mod]

theorem m8_ne (m d : ℕ) (h1 : 1 ≤ d) (h7 : d ≤ 7) : m8 (m + d) ≠ m8 m := by
  intro h; have := congrArg Fin.val h; simp [m8] at this; omega

/-- Everything about one sample pair, by type. -/
theorem samp_facts (hs : OnUnitSphere p) (hsup : ∀ g ∈ fs, support p g)
    (hσ : ∀ (n : Fin 3 → ℝ) (s : ℝ), Thomson.dot n n = 1 → (∀ k, Thomson.dot n (p k) ≤ s) → 6222 / 10000 ≤ s)
    (hcap : ∀ j k : Fin 11, j ≠ k → dot3 (p j) (p k) ≤ 283449 / 500000)
    (hnn : ∀ j, dot3 (p v) (p (o j)) ≤ 2 * (283449 / 500000) - 1)
    (hst : IsStar8 fs v c o) (sc : Thomson.Star.Scheme)
    (hlo : ∀ g < 8, (sc.cst g).1 - (sc.cst g).2.1 ≤ (if g = 0 ∨ g = 2 then -2258 / 10000 else -1))
    (hhi : ∀ g < 8, (if g = 1 then 2 * (283449 / 500000) - 1 else 283449 / 500000) ≤ (sc.cst g).1 + (sc.cst g).2.1) :
    ∀ g < 8, ∀ q ∈ (starOf p v c o).samp g, dot3 q.1 q.2 < 1 ∧ inR sc g (dot3 q.1 q.2) ∧
      (2 ≤ g → inR sc (paL.getD g 0) (dot3 (starOf p v c o).P q.1) ∧ inR sc (pbL.getD g 0) (dot3 (starOf p v c o).P q.2)) := by
  have lo : ∀ g < 8, ((sc.cst g).1 : ℝ) - (sc.cst g).2.1 ≤ (if g = 0 ∨ g = 2 then -2258 / 10000 else -1) := by
    intro g hg
    have := hlo g hg
    split_ifs at this ⊢ <;> [exact_mod_cast this; exact_mod_cast this]
  have hi : ∀ g < 8, (if g = 1 then 2 * (283449 / 500000) - 1 else 283449 / 500000 : ℝ) ≤ ((sc.cst g).1 : ℝ) + (sc.cst g).2.1 := by
    intro g hg
    have := hhi g hg
    split_ifs at this ⊢
    · have h' : ((2 * (283449 / 500000) - 1 : ℚ) : ℝ) ≤ (((sc.cst g).1 + (sc.cst g).2.1 : ℚ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢; linarith
    · have h' : ((283449 / 500000 : ℚ) : ℝ) ≤ (((sc.cst g).1 + (sc.cst g).2.1 : ℚ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢; linarith
  -- index-level bounds
  have anyB : ∀ a b : Fin 11, a ≠ b → -1 ≤ dot3 (p a) (p b) ∧ dot3 (p a) (p b) ≤ 283449 / 500000 :=
    fun a b h => ⟨dot_ge_neg_one hs a b, hcap a b h⟩
  have faceB : ∀ k : Fin 8, ∀ a b : Fin 11, a ∈ ({v, c k, c (k + 1)} : Finset (Fin 11)) →
      b ∈ ({v, c k, c (k + 1)} : Finset (Fin 11)) → -2258 / 10000 ≤ dot3 (p a) (p b) := by
    intro k a b ha hb
    obtain ⟨g, hg, hgk⟩ := hst.face k
    exact (face_corner_dot hs hsup hσ hg (hgk ▸ ha) (hgk ▸ hb)).1
  have cB : ∀ k : Fin 8, -2258 / 10000 ≤ dot3 (p v) (p (c k)) ∧ dot3 (p v) (p (c k)) ≤ 283449 / 500000 :=
    fun k => ⟨faceB k v (c k) (by simp) (by simp), hcap v (c k) (fun h => hst.cv k h.symm)⟩
  have oB : ∀ j, -1 ≤ dot3 (p v) (p (o j)) ∧ dot3 (p v) (p (o j)) ≤ 2 * (283449 / 500000) - 1 :=
    fun j => ⟨dot_ge_neg_one hs v (o j), hnn j⟩
  have inC : ∀ t : ℝ, -2258 / 10000 ≤ t → t ≤ 283449 / 500000 → ∀ g, g < 8 → (g = 0 ∨ g = 2) →
      g ≠ 1 → inR sc g t := by
    intro t h1 h2 g hg hg02 hg1
    have l := lo g hg; have u := hi g hg
    rw [if_pos hg02] at l; rw [if_neg hg1] at u
    exact ⟨by linarith, by linarith⟩
  have inO : ∀ t : ℝ, -1 ≤ t → t ≤ 2 * (283449 / 500000) - 1 → inR sc 1 t := by
    intro t h1 h2
    have l := lo 1 (by norm_num); have u := hi 1 (by norm_num)
    rw [if_neg (by norm_num)] at l; rw [if_pos rfl] at u
    exact ⟨by linarith, by linarith⟩
  have inA : ∀ t : ℝ, -1 ≤ t → t ≤ 283449 / 500000 → ∀ g, g < 8 → 3 ≤ g → inR sc g t := by
    intro t h1 h2 g hg hg3
    have l := lo g hg; have u := hi g hg
    rw [if_neg (by omega)] at l; rw [if_neg (by omega)] at u
    exact ⟨by linarith, by linarith⟩
  have M1 : (283449 / 500000 : ℝ) < 1 := by norm_num
  have cyE : ∀ m, (starOf p v c o).cy m = p (c (m8 m)) := fun m => rfl
  have PE : (starOf p v c o).P = p v := rfl
  have oE : ∀ j, (starOf p v c o).o j = p (o j) := fun j => rfl
  have cne : ∀ m d, 1 ≤ d → d ≤ 7 → c (m8 m) ≠ c (m8 (m + d)) :=
    fun m d h1 h7 h => m8_ne m d h1 h7 (hst.cinj h).symm
  intro g hg q hq
  have hg' : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- C
    change q ∈ (starOf p v c o).sC at hq
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hq
    simp only [PE, cyE]
    obtain ⟨b1, b2⟩ := cB (m8 m)
    exact ⟨by linarith, inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), fun h => absurd h (by norm_num)⟩
  · -- O
    change q ∈ (starOf p v c o).sO at hq
    simp only [Star8.sO, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl <;> simp only [PE, oE]
    · exact ⟨by linarith [(oB 0).2], inO _ (oB 0).1 (oB 0).2, fun h => absurd h (by norm_num)⟩
    · exact ⟨by linarith [(oB 1).2], inO _ (oB 1).1 (oB 1).2, fun h => absurd h (by norm_num)⟩
  · -- s1
    change q ∈ (starOf p v c o).sS 1 at hq
    simp only [Star8.sS, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hq
    obtain ⟨m, _, hq⟩ := hq
    have e1 : m8 (m + 1) = m8 m + 1 := by rw [m8_add]; rfl
    have e7 : m8 (m + 7) = m8 m + 7 := by rw [m8_add]; rfl
    have e71 : m8 m + 7 + 1 = m8 m := by ext; simp [m8, Fin.val_add]; omega
    have hm7 : m + 8 - 1 = m + 7 := by omega
    obtain ⟨b1, b2⟩ := cB (m8 m)
    rcases hq with rfl | rfl
    · simp only [cyE, PE]
      obtain ⟨b3, b4⟩ := cB (m8 (m + 1))
      have hlow : -2258 / 10000 ≤ dot3 (p (c (m8 m))) (p (c (m8 (m + 1)))) := by
        rw [e1]; exact faceB (m8 m) _ _ (by simp) (by simp)
      have hup := hcap _ _ (cne m 1 (by norm_num) (by norm_num))
      exact ⟨by linarith, inC _ hlow hup 2 (by norm_num) (Or.inr rfl) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inC _ b3 b4 0 (by norm_num) (Or.inl rfl) (by norm_num)⟩⟩
    · simp only [cyE, PE, hm7]
      obtain ⟨b3, b4⟩ := cB (m8 (m + 7))
      have hlow : -2258 / 10000 ≤ dot3 (p (c (m8 m))) (p (c (m8 (m + 7)))) := by
        rw [e7]
        have := faceB (m8 m + 7) (c (m8 m)) (c (m8 m + 7)) (by rw [e71]; simp) (by simp)
        exact this
      have hup := hcap _ _ (cne m 7 (by norm_num) (by norm_num))
      exact ⟨by linarith, inC _ hlow hup 2 (by norm_num) (Or.inr rfl) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inC _ b3 b4 0 (by norm_num) (Or.inl rfl) (by norm_num)⟩⟩
  · -- s2
    change q ∈ (starOf p v c o).sS 2 at hq
    simp only [Star8.sS, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hq
    obtain ⟨m, _, hq⟩ := hq
    have hmd : m + 8 - 2 = m + 6 := by omega
    obtain ⟨b1, b2⟩ := cB (m8 m)
    rcases hq with rfl | rfl
    · simp only [cyE, PE]
      obtain ⟨b3, b4⟩ := cB (m8 (m + 2))
      obtain ⟨l, u⟩ := anyB _ _ (cne m 2 (by norm_num) (by norm_num))
      exact ⟨by linarith, inA _ l u 3 (by norm_num) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inC _ b3 b4 0 (by norm_num) (Or.inl rfl) (by norm_num)⟩⟩
    · simp only [cyE, PE, hmd]
      obtain ⟨b3, b4⟩ := cB (m8 (m + 6))
      obtain ⟨l, u⟩ := anyB _ _ (cne m 6 (by norm_num) (by norm_num))
      exact ⟨by linarith, inA _ l u 3 (by norm_num) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inC _ b3 b4 0 (by norm_num) (Or.inl rfl) (by norm_num)⟩⟩
  · -- s3
    change q ∈ (starOf p v c o).sS 3 at hq
    simp only [Star8.sS, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hq
    obtain ⟨m, _, hq⟩ := hq
    have hmd : m + 8 - 3 = m + 5 := by omega
    obtain ⟨b1, b2⟩ := cB (m8 m)
    rcases hq with rfl | rfl
    · simp only [cyE, PE]
      obtain ⟨b3, b4⟩ := cB (m8 (m + 3))
      obtain ⟨l, u⟩ := anyB _ _ (cne m 3 (by norm_num) (by norm_num))
      exact ⟨by linarith, inA _ l u 4 (by norm_num) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inC _ b3 b4 0 (by norm_num) (Or.inl rfl) (by norm_num)⟩⟩
    · simp only [cyE, PE, hmd]
      obtain ⟨b3, b4⟩ := cB (m8 (m + 5))
      obtain ⟨l, u⟩ := anyB _ _ (cne m 5 (by norm_num) (by norm_num))
      exact ⟨by linarith, inA _ l u 4 (by norm_num) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inC _ b3 b4 0 (by norm_num) (Or.inl rfl) (by norm_num)⟩⟩
  · -- s4
    change q ∈ (starOf p v c o).sS 4 at hq
    simp only [Star8.sS, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hq
    obtain ⟨m, _, hq⟩ := hq
    have hmd : m + 8 - 4 = m + 4 := by omega
    obtain ⟨b1, b2⟩ := cB (m8 m)
    rcases hq with rfl | rfl
    · simp only [cyE, PE]
      obtain ⟨b3, b4⟩ := cB (m8 (m + 4))
      obtain ⟨l, u⟩ := anyB _ _ (cne m 4 (by norm_num) (by norm_num))
      exact ⟨by linarith, inA _ l u 5 (by norm_num) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inC _ b3 b4 0 (by norm_num) (Or.inl rfl) (by norm_num)⟩⟩
    · simp only [cyE, PE, hmd]
      obtain ⟨b3, b4⟩ := cB (m8 (m + 4))
      obtain ⟨l, u⟩ := anyB _ _ (cne m 4 (by norm_num) (by norm_num))
      exact ⟨by linarith, inA _ l u 5 (by norm_num) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inC _ b3 b4 0 (by norm_num) (Or.inl rfl) (by norm_num)⟩⟩
  · -- co
    change q ∈ (starOf p v c o).sCO at hq
    simp only [Star8.sCO, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hq
    obtain ⟨m, _, hq⟩ := hq
    obtain ⟨b1, b2⟩ := cB (m8 m)
    rcases hq with rfl | rfl
    · simp only [cyE, PE, oE]
      obtain ⟨l, u⟩ := anyB (c (m8 m)) (o 0) (fun h => hst.oc 0 (m8 m) h.symm)
      exact ⟨by linarith, inA _ l u 6 (by norm_num) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inO _ (oB 0).1 (oB 0).2⟩⟩
    · simp only [cyE, PE, oE]
      obtain ⟨l, u⟩ := anyB (c (m8 m)) (o 1) (fun h => hst.oc 1 (m8 m) h.symm)
      exact ⟨by linarith, inA _ l u 6 (by norm_num) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inO _ (oB 1).1 (oB 1).2⟩⟩
  · -- oo
    change q ∈ (starOf p v c o).sOO at hq
    simp only [Star8.sOO, List.mem_cons, List.mem_nil_iff, or_false] at hq
    have h01 : o 0 ≠ o 1 := fun h => absurd (hst.oinj h) (by decide)
    rcases hq with rfl | rfl <;> simp only [oE, PE]
    · obtain ⟨l, u⟩ := anyB _ _ h01
      exact ⟨by linarith, inA _ l u 7 (by norm_num) (by norm_num),
        fun _ => ⟨inO _ (oB _).1 (oB _).2, inO _ (oB _).1 (oB _).2⟩⟩
    · obtain ⟨l, u⟩ := anyB _ _ (Ne.symm h01)
      exact ⟨by linarith, inA _ l u 7 (by norm_num) (by norm_num),
        fun _ => ⟨inO _ (oB _).1 (oB _).2, inO _ (oB _).1 (oB _).2⟩⟩

/-- Face-height rows of the link faces. -/
theorem face_of_star (hs : OnUnitSphere p) (hsup : ∀ g ∈ fs, support p g)
    (hσ : ∀ (n : Fin 3 → ℝ) (s : ℝ), Thomson.dot n n = 1 → (∀ k, Thomson.dot n (p k) ≤ s) → 6222 / 10000 ≤ s)
    (hst : IsStar8 fs v c o) (c2 : ℚ) (hc2 : (c2 : ℝ) ≤ (6222 / 10000) ^ 2) :
    ∀ q ∈ (starOf p v c o).samp 2, 0 ≤ faceV (starOf p v c o) c2 q := by
  intro q hq
  change q ∈ (starOf p v c o).sS 1 at hq
  simp only [Star8.sS, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hq
  obtain ⟨m, _, hq⟩ := hq
  have e1 : m8 (m + 1) = m8 m + 1 := by rw [m8_add]; rfl
  have e7 : m8 (m + 7) = m8 m + 7 := by rw [m8_add]; rfl
  have e71 : m8 m + 7 + 1 = m8 m := by ext; simp [m8, Fin.val_add]; omega
  have hm7 : m + 8 - 1 = m + 7 := by omega
  have use : ∀ (k : Fin 8) (a b : Fin 11), a ∈ ({v, c k, c (k + 1)} : Finset (Fin 11)) →
      b ∈ ({v, c k, c (k + 1)} : Finset (Fin 11)) → 0 ≤ faceV (starOf p v c o) c2 (p a, p b) := by
    intro k a b ha hb
    obtain ⟨g, hg, hgk⟩ := hst.face k
    obtain ⟨n, h, hn, hh, hall⟩ := face_normal hsup hσ hg
    have hv : Thomson.dot n (p v) = h := hall v (by rw [hgk]; simp)
    have hav : Thomson.dot n (p a) = h := hall a (hgk ▸ ha)
    have hbv : Thomson.dot n (p b) = h := hall b (hgk ▸ hb)
    exact faceV_of_support (starOf p v c o) c2 (p a, p b) n (6222 / 10000) (unit_of hs v) (unit_of hs a)
      (unit_of hs b) hn (by show Thomson.dot n (p a) = Thomson.dot n (p v); rw [hav, hv])
      (by show Thomson.dot n (p b) = Thomson.dot n (p v); rw [hbv, hv])
      (by norm_num) (by show (6222 / 10000 : ℝ) ≤ Thomson.dot n (p v); rw [hv]; exact hh) hc2
  rcases hq with rfl | rfl
  · show 0 ≤ faceV (starOf p v c o) c2 (p (c (m8 m)), p (c (m8 (m + 1))))
    rw [e1]; exact use (m8 m) _ _ (by simp) (by simp)
  · show 0 ≤ faceV (starOf p v c o) c2 (p (c (m8 m)), p (c (m8 (m + 8 - 1))))
    rw [hm7, e7]; exact use (m8 m + 7) _ _ (by rw [e71]; simp) (by simp)

/-- The geometric hypotheses `Geo8` for the star of a degree-8 vertex, except the convex-turn and
angle rows, which are passed through. -/
theorem geo8_of_star (hs : OnUnitSphere p) (hsup : ∀ g ∈ fs, support p g)
    (hσ : ∀ (n : Fin 3 → ℝ) (s : ℝ), Thomson.dot n n = 1 → (∀ k, Thomson.dot n (p k) ≤ s) → 6222 / 10000 ≤ s)
    (hcap : ∀ j k : Fin 11, j ≠ k → dot3 (p j) (p k) ≤ 283449 / 500000)
    (hnn : ∀ j, dot3 (p v) (p (o j)) ≤ 2 * (283449 / 500000) - 1)
    (hst : IsStar8 fs v c o) (sc : Thomson.Star.Scheme)
    (hlo : ∀ g < 8, (sc.cst g).1 - (sc.cst g).2.1 ≤ (if g = 0 ∨ g = 2 then -2258 / 10000 else -1))
    (hhi : ∀ g < 8, (if g = 1 then 2 * (283449 / 500000) - 1 else 283449 / 500000) ≤ (sc.cst g).1 + (sc.cst g).2.1)
    (c2 : ℚ) (hc2 : (c2 : ℝ) ≤ (6222 / 10000) ^ 2) (cvxD : List (List ((ℕ × ℕ) × ℚ) × ℚ))
    (terms : List (ℕ × ℕ × ℕ × ℚ)) (K : ℚ)
    (hturn : ∀ i < cvxD.length, ∀ m ∈ List.range 8,
      0 ≤ turnV sc (starOf p v c o) (cvxD.getD i ([], 0)) ((starOf p v c o).cy m) ((starOf p v c o).cy (m + 1)) +
        turnV sc (starOf p v c o) (cvxD.getD i ([], 0)) ((starOf p v c o).cy m) ((starOf p v c o).cy (m + 8 - 1)))
    (hang : avg ((starOf p v c o).samp 2) (angF (starOf p v c o) terms) ≤ K) :
    Geo8 sc (starOf p v c o) c2 cvxD terms K := by
  have F := samp_facts hs hsup hσ hcap hnn hst sc hlo hhi
  exact ⟨fun g hg q hq => (F g hg q hq).1, unit_of hs v, fun m => unit_of hs _, fun j => unit_of hs _,
    fun g hg q hq => (F g hg q hq).2, face_of_star hs hsup hσ hst c2 hc2, hturn, hang⟩

/-- The labelling `P, c 0 … c 7, o 0, o 1` of the eleven sites. -/
def lab8 (v : Fin 11) (c : Fin 8 → Fin 11) (o : Fin 2 → Fin 11) : Fin 11 → Fin 11 :=
  ![v, c (m8 0), c (m8 1), c (m8 2), c (m8 3), c (m8 4), c (m8 5), c (m8 6), c (m8 7), o 0, o 1]

theorem lab8_inj (hst : IsStar8 fs v c o) : Function.Injective (lab8 v c o) := by
  have h1 : ∀ k, v ≠ c k := fun k h => hst.cv k h.symm
  have h2 : ∀ j, v ≠ o j := fun j h => hst.ov j h.symm
  have h3 : ∀ j k, c k ≠ o j := fun j k h => hst.oc j k h.symm
  have h4 : ∀ j k, o j ≠ c k := hst.oc
  have h5 : ∀ k, c k ≠ v := hst.cv
  have h6 : ∀ j, o j ≠ v := hst.ov
  have hc : ∀ a b, c a = c b ↔ a = b := fun a b => hst.cinj.eq_iff
  have ho : ∀ a b, o a = o b ↔ a = b := fun a b => hst.oinj.eq_iff
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [lab8, m8, h1, h2, h3, h4, h5, h6, hc, ho] at h ⊢

theorem energy_star (hs : OnUnitSphere p) (hst : IsStar8 fs v c o) :
    Thomson.energy p = pairE (pts8 (starOf p v c o)) := by
  have hinj := lab8_inj hst
  rw [energy_pairE p hs (Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)]
  congr 1
  all_goals simp [List.ofFn_succ, pts8, starOf, Star8.cy, lab8]

end star

end Thomson.StarBridge

/-! # Link sums: the `s1` sample average and the sum over the faces at `v` (Claude, 2026-12-11)

For `Φ` symmetric in the two members of a pair: the average over the sixteen `s1` samples of the star of a
degree-8 vertex is `(1/8) Σ_k Φ` over the eight link edges `(c k, c (k+1))`; and the sum over the faces of
the mesh at `v` of a function of the two other corners (in either order) is the same sum over link edges. -/

namespace Thomson.StarBridge
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable SphereTriang Finset Thomson.StarInst Thomson.Sem

section ang
variable {p : Configuration 11} {fs : List Face} {v : Fin 11} {c : Fin 8 → Fin 11} {o : Fin 2 → Fin 11}

theorem fin8_a : ∀ k : Fin 8, k + 1 + 1 ≠ k := by decide
theorem fin8_b : ∀ k : Fin 8, k + 1 ≠ k := by decide

theorem m8_val (k : Fin 8) : m8 k.val = k := by ext; simp [m8, Nat.mod_eq_of_lt k.isLt]

theorem m8_val_succ (k : Fin 8) : m8 (k.val + 1) = k + 1 := by
  rw [m8_add, m8_val]; rfl

/-- The `s1` average of a pair function symmetric in its two members. -/
theorem avg_link (Φ : V3 × V3 → ℝ) (hΦ : ∀ a b, Φ (a, b) = Φ (b, a)) :
    avg ((starOf p v c o).samp 2) Φ = (1 / 8) * ∑ k : Fin 8, Φ (p (c k), p (c (k + 1))) := by
  set s := starOf p v c o with hsdef
  have hlist : s.samp 2 = (List.range 8).flatMap (fun m => [(s.cy m, s.cy (m + 1)), (s.cy m, s.cy (m + 8 - 1))]) := rfl
  have hR : ∑ k : Fin 8, Φ (p (c k), p (c (k + 1))) = ∑ m ∈ range 8, Φ (s.cy m, s.cy (m + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => Φ (s.cy m, s.cy (m + 1))) 8]
    apply Finset.sum_congr rfl; intro k _
    show Φ (p (c k), p (c (k + 1))) = Φ (p (c (m8 k.val)), p (c (m8 (k.val + 1))))
    rw [m8_val, m8_val_succ]
  rw [hR, hlist]
  simp only [avg, range8, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.sum_range_zero]
  rw [hΦ (s.cy 0) (s.cy (0 + 8 - 1)), hΦ (s.cy 1) (s.cy (1 + 8 - 1)), hΦ (s.cy 2) (s.cy (2 + 8 - 1)),
    hΦ (s.cy 3) (s.cy (3 + 8 - 1)), hΦ (s.cy 4) (s.cy (4 + 8 - 1)), hΦ (s.cy 5) (s.cy (5 + 8 - 1)),
    hΦ (s.cy 6) (s.cy (6 + 8 - 1)), hΦ (s.cy 7) (s.cy (7 + 8 - 1))]
  simp only [hsdef, starOf, Star8.cy, m8]
  norm_num
  ring

/-- Faces through `v` ↔ link edges. `oth g` lists the two corners of `g` other than `v`. -/
theorem facesum_link {p : Configuration 11} (ht : Triangulates p fs) (hst : IsStar8 fs v c o)
    (oth : Face → Fin 11 × Fin 11)
    (hoth : ∀ g ∈ fs, v ∈ faceToFinset g → faceToFinset g = {v, (oth g).1, (oth g).2} ∧ (oth g).1 ≠ v ∧ (oth g).2 ≠ v)
    (H : Fin 11 → Fin 11 → ℝ) (hH : ∀ a b, H a b = H b a) :
    ∑ g ∈ (fs.filter (fun g => hasVertex g v)).toFinset, H (oth g).1 (oth g).2 =
      ∑ k : Fin 8, H (c k) (c (k + 1)) ∧ ((fs.filter (fun g => hasVertex g v)).toFinset).card = 8 := by
  classical
  choose e he hek using hst.face
  have hinjF : ∀ g ∈ fs, ∀ g' ∈ fs, faceToFinset g = faceToFinset g' → g = g' :=
    fun g hg g' hg' h => List.inj_on_of_nodup_map ht.1 hg hg' h
  -- the three sets of a link face
  have hcv : ∀ k, c k ≠ v := hst.cv
  have e_inj : Function.Injective e := by
    intro k k' h
    have hs : ({v, c k, c (k + 1)} : Finset (Fin 11)) = {v, c k', c (k' + 1)} := by rw [← hek k, ← hek k', h]
    have m1 : c k ∈ ({v, c k', c (k' + 1)} : Finset (Fin 11)) := by rw [← hs]; simp
    have m2 : c (k + 1) ∈ ({v, c k', c (k' + 1)} : Finset (Fin 11)) := by rw [← hs]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
    rcases m1 with h1 | h1 | h1
    · exact absurd h1 (hcv k)
    · exact hst.cinj h1
    · have hk : k = k' + 1 := hst.cinj h1
      rcases m2 with h2 | h2 | h2
      · exact absurd h2 (hcv _)
      · have h3 : k + 1 = k' := hst.cinj h2
        rw [hk] at h3
        exact absurd h3 (fin8_a k')
      · have h3 : k + 1 = k' + 1 := hst.cinj h2
        rw [hk] at h3
        exact absurd (add_right_cancel h3) (fin8_b k')
  have hT : (fs.filter (fun g => hasVertex g v)).toFinset = univ.image e := by
    ext g
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hg, hgv⟩
      rw [hasVertex_iff'] at hgv
      obtain ⟨k, hk⟩ := hst.allf g hg hgv
      exact ⟨k, hinjF _ (he k) _ hg (by rw [hek k, hk])⟩
    · rintro ⟨k, rfl⟩
      refine ⟨he k, ?_⟩
      rw [hasVertex_iff', hek k]; simp
  rw [hT, Finset.sum_image (fun k _ k' _ h => e_inj h), Finset.card_image_of_injective _ e_inj]
  refine ⟨?_, by simp⟩
  apply Finset.sum_congr rfl; intro k _
  obtain ⟨hset, h1, h2⟩ := hoth (e k) (he k) (by rw [hek k]; simp)
  rw [hek k] at hset
  -- {(oth).1, (oth).2} = {c k, c (k+1)}
  have a1 : (oth (e k)).1 ∈ ({v, c k, c (k + 1)} : Finset (Fin 11)) := by rw [hset]; simp
  have a2 : (oth (e k)).2 ∈ ({v, c k, c (k + 1)} : Finset (Fin 11)) := by rw [hset]; simp
  have b1 : c k ∈ ({v, (oth (e k)).1, (oth (e k)).2} : Finset (Fin 11)) := by rw [← hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at a1 a2 b1
  have hne : c k ≠ c (k + 1) := fun h => fin8_b k (hst.cinj h).symm
  have b2 : c (k + 1) ∈ ({v, (oth (e k)).1, (oth (e k)).2} : Finset (Fin 11)) := by rw [← hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at b2
  rcases a1 with a1 | a1 | a1
  · exact absurd a1 h1
  · rcases a2 with a2 | a2 | a2
    · exact absurd a2 h2
    · exfalso
      rcases b2 with b2 | b2 | b2
      · exact hcv _ b2
      · exact hne (b2.trans a1).symm
      · exact hne (b2.trans a2).symm
    · rw [a1, a2]
  · rcases a2 with a2 | a2 | a2
    · exact absurd a2 h2
    · rw [a1, a2, hH]
    · exfalso
      rcases b1 with b1 | b1 | b1
      · exact hcv k b1
      · exact hne (b1.trans a1)
      · exact hne (b1.trans a2)

end ang

end Thomson.StarBridge

/-! # The convex-turn rows of a degree-8 star (Claude, 2026-12-11)

For a physical mesh and the star of a degree-8 vertex: at each link vertex `a = c k` with link
neighbours `b1 = c (k+1)`, `b2 = c (k+7)`,
* the two link faces at `a` have supporting normals (`support`), giving the face hypotheses of `turn_geom`;
* `b1`, `b2` lie weakly on opposite sides of the plane `0, P, a`: otherwise `same_side_cone` gives a unit
  direction in the open cones of both faces, against the uniqueness part of `physical`;
* `turn_geom` gives `Σ D / (|P - b| |a - b|) ≥ 0` and `turn_recip` (the checked reciprocal-product
  certificate) bounds each `turnV` row from below by the corresponding term.
Hence every convex-turn row of the certificate holds at the star. -/

namespace Thomson.StarBridge
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable SphereTriang Finset Thomson.StarInst
open Thomson.StarTurn Thomson.Recip Thomson.Sem

section turn
variable {p : Configuration 11} {fs : List Face}

set_option maxHeartbeats 4000000 in
theorem fin8_ne1 : ∀ k : Fin 8, k + 1 ≠ k := by decide
theorem fin8_ne7 : ∀ k : Fin 8, k + 7 ≠ k := by decide
theorem fin8_ne17 : ∀ k : Fin 8, k + 1 ≠ k + 7 := by decide
theorem fin8_71 : ∀ k : Fin 8, k + 7 + 1 = k := by decide

set_option maxHeartbeats 4000000 in
/-- The two link neighbours of `c k` lie weakly on opposite sides of the plane `0, P, c k`. -/
theorem opp_of_star (hs : OnUnitSphere p) (hsup : ∀ g ∈ fs, support p g)
    (hcone : ∀ y : Fin 3 → ℝ, Thomson.dot y y = 1 → ∀ f ∈ fs, ∀ g ∈ fs, cone p f y true → cone p g y true → f = g)
    {v : Fin 11} {c : Fin 8 → Fin 11} {o : Fin 2 → Fin 11} (hst : IsStar8 fs v c o) (k : Fin 8)
    (hPa : dot3 (p v) (p (c k)) ^ 2 < 1) :
    det3 (p v) (p (c k)) (p (c (k + 1))) * det3 (p v) (p (c k)) (p (c (k + 7))) ≤ 0 := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨Y, ⟨A1, B1, C1, hA1, hB1, hC1, hY1⟩, ⟨A2, B2, C2, hA2, hB2, hC2, hY2⟩⟩ :=
    same_side_cone (p v) (p (c k)) (p (c (k + 1))) (p (c (k + 7))) (unit_of hs v) (unit_of hs _) hPa hneg
  obtain ⟨g1, hg1, hgk1⟩ := hst.face k
  obtain ⟨g2, hg2, hgk2⟩ := hst.face (k + 7)
  rw [fin8_71] at hgk2
  have dvk : v ≠ c k := fun h => hst.cv k h.symm
  have dv1 : v ≠ c (k + 1) := fun h => hst.cv _ h.symm
  have dv7 : v ≠ c (k + 7) := fun h => hst.cv _ h.symm
  have dk1 : c k ≠ c (k + 1) := fun h => fin8_ne1 k (hst.cinj h).symm
  have d7k : c (k + 7) ≠ c k := fun h => fin8_ne7 k (hst.cinj h)
  have d17 : c (k + 1) ≠ c (k + 7) := fun h => fin8_ne17 k (hst.cinj h)
  obtain ⟨n, hna, hnb, -, hnp⟩ := face_sup hsup hg1 hgk1
  have hnY : 0 < Thomson.dot n Y := by
    have e : Thomson.dot n Y = (A1 + B1 + C1) * Thomson.dot n (p v) := by
      have hna' : Thomson.dot n (p (c k)) = Thomson.dot n (p v) := hna
      have hnb' : Thomson.dot n (p (c (k + 1))) = Thomson.dot n (p v) := hnb
      simp only [Thomson.dot, Fin.sum_univ_three] at hna' hnb' ⊢
      rw [hY1 0, hY1 1, hY1 2]
      linear_combination B1 * hna' + C1 * hnb'
    rw [e]; exact mul_pos (by linarith) hnp
  have hYY : 0 < Thomson.dot Y Y := by
    by_contra h0
    push_neg at h0
    simp only [Thomson.dot, Fin.sum_univ_three] at h0 hnY
    have q0 : Y 0 * Y 0 = 0 :=
      le_antisymm (by nlinarith [mul_self_nonneg (Y 1), mul_self_nonneg (Y 2)]) (mul_self_nonneg _)
    have q1 : Y 1 * Y 1 = 0 :=
      le_antisymm (by nlinarith [mul_self_nonneg (Y 0), mul_self_nonneg (Y 2)]) (mul_self_nonneg _)
    have q2 : Y 2 * Y 2 = 0 :=
      le_antisymm (by nlinarith [mul_self_nonneg (Y 0), mul_self_nonneg (Y 1)]) (mul_self_nonneg _)
    rw [mul_self_eq_zero.mp q0, mul_self_eq_zero.mp q1, mul_self_eq_zero.mp q2] at hnY
    simp at hnY
  have hs0 : 0 < Real.sqrt (Thomson.dot Y Y) := Real.sqrt_pos.mpr hYY
  have c1 : cone p g1 (fun j => Y j / Real.sqrt (Thomson.dot Y Y)) true :=
    cone_of_finset g1 v (c k) (c (k + 1)) hgk1 dvk dv1 dk1 _ (A1 / Real.sqrt (Thomson.dot Y Y))
      (B1 / Real.sqrt (Thomson.dot Y Y)) (C1 / Real.sqrt (Thomson.dot Y Y))
      (div_pos hA1 hs0) (div_pos hB1 hs0) (div_pos hC1 hs0) (fun j => by simp only [hY1 j]; ring)
  have c2 : cone p g2 (fun j => Y j / Real.sqrt (Thomson.dot Y Y)) true :=
    cone_of_finset g2 v (c (k + 7)) (c k) hgk2 dv7 dvk d7k _ (A2 / Real.sqrt (Thomson.dot Y Y))
      (C2 / Real.sqrt (Thomson.dot Y Y)) (B2 / Real.sqrt (Thomson.dot Y Y))
      (div_pos hA2 hs0) (div_pos hC2 hs0) (div_pos hB2 hs0) (fun j => by simp only [hY2 j]; ring)
  have heq := hcone _ (unit_scale Y hYY) g1 hg1 g2 hg2 c1 c2
  subst heq
  rw [hgk1] at hgk2
  have hm : c (k + 1) ∈ ({v, c (k + 7), c k} : Finset (Fin 11)) := by rw [← hgk2]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h
  · exact dv1 h.symm
  · exact d17 h
  · exact dk1 h.symm

/-- One `turnV` term dominates its geometric counterpart. -/
theorem turnV_ge (sc : Thomson.Star.Scheme) (s : Star8) (R : RecipData) (d : ℕ) (row : List ((ℕ × ℕ) × ℚ) × ℚ)
    (hb : R.baseOK = true) (h1 : R.oneAll d = true) (hrow : R.rowOK d row = true)
    (hc0 : (sc.cst 0).1 = R.c) (hr0 : (sc.cst 0).2.1 = R.r) (hc2 : (sc.cst 2).1 = R.c) (hr2 : (sc.cst 2).2.1 = R.r)
    (a b : V3) (hu : inR sc 0 (dot3 s.P a)) (hv : inR sc 0 (dot3 s.P b)) (ht : inR sc 2 (dot3 a b)) :
    Dt s.P a b / (chd s.P b * chd a b) ≤ turnV sc s row a b := by
  unfold inR at hu hv ht
  rw [hc0, hr0] at hu hv
  rw [hc2, hr2] at ht
  have key := turn_recip R d row hb h1 hrow _ _ _ hu.1 hu.2 hv.1 hv.2 ht.1 ht.2
  have e2 : Dt s.P a b / (chd s.P b * chd a b) =
      (1 + dot3 s.P a - dot3 s.P b - dot3 a b) * (Fr (dot3 s.P b) * Fr (dot3 a b)) := by
    unfold Fr Dt chd
    rw [one_div_mul_one_div, mul_one_div]
  rw [e2]
  unfold turnV nx
  rw [hc0, hr0, hc2, hr2]
  exact key

set_option maxHeartbeats 4000000 in
/-- **The convex-turn rows hold at the star of a degree-8 vertex.** -/
theorem turn_of_star (hs : OnUnitSphere p) (hsup : ∀ g ∈ fs, support p g)
    (hσ : ∀ (n : Fin 3 → ℝ) (s : ℝ), Thomson.dot n n = 1 → (∀ k, Thomson.dot n (p k) ≤ s) → 6222 / 10000 ≤ s)
    (hcone : ∀ y : Fin 3 → ℝ, Thomson.dot y y = 1 → ∀ f ∈ fs, ∀ g ∈ fs, cone p f y true → cone p g y true → f = g)
    (hcap : ∀ j k : Fin 11, j ≠ k → dot3 (p j) (p k) ≤ 283449 / 500000)
    {v : Fin 11} {c : Fin 8 → Fin 11} {o : Fin 2 → Fin 11}
    (hnn : ∀ j, dot3 (p v) (p (o j)) ≤ 2 * (283449 / 500000) - 1)
    (hst : IsStar8 fs v c o) (sc : Thomson.Star.Scheme)
    (hlo : ∀ g < 8, (sc.cst g).1 - (sc.cst g).2.1 ≤ (if g = 0 ∨ g = 2 then -2258 / 10000 else -1))
    (hhi : ∀ g < 8, (if g = 1 then 2 * (283449 / 500000) - 1 else 283449 / 500000) ≤ (sc.cst g).1 + (sc.cst g).2.1)
    (R : RecipData) (cvxD : List (List ((ℕ × ℕ) × ℚ) × ℚ))
    (hb : R.baseOK = true) (hone : R.oneAll cvxD.length = true)
    (hrows : ∀ i < cvxD.length, R.rowOK (i + 1) (cvxD.getD i ([], 0)) = true)
    (hc0 : (sc.cst 0).1 = R.c) (hr0 : (sc.cst 0).2.1 = R.r) (hc2 : (sc.cst 2).1 = R.c) (hr2 : (sc.cst 2).2.1 = R.r)
    (hM : R.c + R.r < 1) (hL : -1 < R.c - R.r) :
    ∀ i < cvxD.length, ∀ m ∈ List.range 8,
      0 ≤ turnV sc (starOf p v c o) (cvxD.getD i ([], 0)) ((starOf p v c o).cy m) ((starOf p v c o).cy (m + 1)) +
        turnV sc (starOf p v c o) (cvxD.getD i ([], 0)) ((starOf p v c o).cy m) ((starOf p v c o).cy (m + 8 - 1)) := by
  intro i hi m hm
  have F := samp_facts hs hsup hσ hcap hnn hst sc hlo hhi 2 (by norm_num)
  have mem1 : ((starOf p v c o).cy m, (starOf p v c o).cy (m + 1)) ∈ (starOf p v c o).samp 2 := by
    show _ ∈ (starOf p v c o).sS 1
    simp only [Star8.sS, List.mem_flatMap, List.mem_range]
    exact ⟨m, List.mem_range.mp hm, by simp⟩
  have mem2 : ((starOf p v c o).cy m, (starOf p v c o).cy (m + 8 - 1)) ∈ (starOf p v c o).samp 2 := by
    show _ ∈ (starOf p v c o).sS 1
    simp only [Star8.sS, List.mem_flatMap, List.mem_range]
    exact ⟨m, List.mem_range.mp hm, by simp⟩
  obtain ⟨l1, r1, hp1⟩ := F _ mem1
  obtain ⟨pa1, pb1⟩ := hp1 le_rfl
  obtain ⟨l2, r2, hp2⟩ := F _ mem2
  obtain ⟨pa2, pb2⟩ := hp2 le_rfl
  have ecy0 : (starOf p v c o).cy m = p (c (m8 m)) := rfl
  have ecy1 : (starOf p v c o).cy (m + 1) = p (c (m8 m + 1)) := by
    show p (c (m8 (m + 1))) = _; rw [m8_add]; rfl
  have ecy7 : (starOf p v c o).cy (m + 8 - 1) = p (c (m8 m + 7)) := by
    show p (c (m8 (m + 8 - 1))) = _; rw [show m + 8 - 1 = m + 7 by omega, m8_add]; rfl
  have eP : (starOf p v c o).P = p v := rfl
  have hpa : paL.getD 2 0 = 0 := rfl
  have hpb : pbL.getD 2 0 = 0 := rfl
  rw [hpa] at pa1 pa2
  rw [hpb] at pb1 pb2
  have t1 := turnV_ge sc (starOf p v c o) R (i + 1) _ hb (oneAll_mono R hone (by omega)) (hrows i hi)
    hc0 hr0 hc2 hr2 _ _ pa1 pb1 r1
  have t2 := turnV_ge sc (starOf p v c o) R (i + 1) _ hb (oneAll_mono R hone (by omega)) (hrows i hi)
    hc0 hr0 hc2 hr2 _ _ pa2 pb2 r2
  simp only [ecy0, ecy1, ecy7, eP] at l1 l2 r1 r2 pa1 pa2 pb1 pb2 t1 t2 ⊢
  -- geometry at `a = c (m8 m)`
  have hM' : (R.c : ℝ) + R.r < 1 := by exact_mod_cast hM
  have hL' : -1 < (R.c : ℝ) - R.r := by exact_mod_cast hL
  have rng : ∀ g, (g = 0 ∨ g = 2) → ∀ t : ℝ, inR sc g t → -1 < t ∧ t < 1 := by
    intro g hg t ht
    unfold inR at ht
    rcases hg with rfl | rfl
    · rw [hc0, hr0] at ht; constructor <;> linarith [ht.1, ht.2]
    · rw [hc2, hr2] at ht; constructor <;> linarith [ht.1, ht.2]
  obtain ⟨hu0, hu⟩ := rng 0 (Or.inl rfl) _ pa1
  obtain ⟨_, hv1⟩ := rng 0 (Or.inl rfl) _ pb1
  obtain ⟨_, hv2⟩ := rng 0 (Or.inl rfl) _ pb2
  have hPa : dot3 (p v) (p (c (m8 m))) ^ 2 < 1 := by nlinarith
  obtain ⟨g1, hg1, hgk1⟩ := hst.face (m8 m)
  obtain ⟨g2, hg2, hgk2⟩ := hst.face (m8 m + 7)
  rw [fin8_71] at hgk2
  obtain ⟨n1, f1a, f1b, f1up, h1p⟩ := face_sup hsup hg1 hgk1
  obtain ⟨n2, f2b, f2a, f2up, h2p⟩ := face_sup hsup hg2 hgk2
  have hopp := opp_of_star hs hsup hcone hst (m8 m) hPa
  have tg := turn_geom (p v) (p (c (m8 m))) (p (c (m8 m + 1))) (p (c (m8 m + 7))) n1 n2 (unit_of hs v)
    (unit_of hs _) (unit_of hs _) (unit_of hs _) hu hv1 hv2 l1 l2 f1a f1b (f1up _) h1p f2a f2b (f2up _) h2p hopp
  linarith

end turn

end Thomson.StarBridge

