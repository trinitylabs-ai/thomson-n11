import EarlyJetEncode
namespace Thomson.EarlyJet.Packed
open Packet Finset
set_option maxHeartbeats 650000

variable (M N : Mat) (t : ℤ) (a b : SiteRow) (e : PairRow) (s : S → SiteRow)
abbrev Vec := C → ℤ
def outer (x y : Vec) : Mat := fun i j => x i*y j

theorem enc_add : encode (fun i j => M i j + N i j) = encode M + encode N := by
  simp only [encode,code,add_mul,sum_add_distrib]
theorem enc_sub : encode (fun i j => M i j - N i j) = encode M - encode N := by
  simp only [encode,code,sub_mul,sum_sub_distrib]
theorem enc_mul : encode (fun i j => t * M i j) = t * encode M := by
  simp only [encode,code,mul_assoc,← mul_sum]

theorem enc_outer (x y : Vec) :
    encode (outer x y) = code rowBase x * code radix y := by
  unfold encode code outer
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul,mul_sum]
  exact sum_congr rfl fun j _ => by ring

def item (l : List ℤ) : Vec := fun i => l.getD i.val 0

def gramM : Mat := fun i j => outer (item a.v0) (item b.v0) i j +
  outer (item a.v1) (item b.v1) i j + outer (item a.v2) (item b.v2) i j
def Xmat : Mat := gramM (s e.i) (s e.i)
def Ymat : Mat := gramM (s e.j) (s e.j)
def mixM : Mat := fun i j =>
  scale * (gramM (s e.i) (s e.j) i j + gramM (s e.j) (s e.i) i j)
   - e.c * (Xmat e s i j + Ymat e s i j)
def TL (e : PairRow) : Vec := fun k => e.L k + e.R k
def sqM (e : PairRow) : Mat := outer (TL e) (TL e)
def quadM : Mat := fun i j => e.k₁ * mixM e s i j + (2 * e.k₂ * scale) * sqM e i j
def commonM : Mat := fun i j => (6 * e.k₂) * mixM e s i j + (6 * e.k₃ * scale) * sqM e i j
def leftM : Mat := fun i j => commonM e s i j - (e.k₁ * scale) * (Xmat e s i j + 3 * Ymat e s i j)
def rightM : Mat := fun i j => commonM e s i j - (e.k₁ * scale) * (3 * Xmat e s i j + Ymat e s i j)
def cubicM (p : C) : Mat := fun i j => e.L p * leftM e s i j + e.R p * rightM e s i j

def siteSmall (x : SiteRow) := ∀ k : V, small (2*scale) (x.channel k) = true
def ok (e : PairRow) := small (2*scale) e.l = true ∧ small (2*scale) e.w = true ∧
  |e.c| ≤ 2*scale ∧ |e.k₁| ≤ 2*scale ∧ |e.k₂| ≤ 2*scale ∧ |e.k₃| ≤ 3*scale

theorem matchGram (ha : siteSmall a) (hb : siteSmall b) :
    encode (gramM a b) = gram a b := by
  have h (x : SiteRow) (hs : siteSmall x) (k : V) : (x.channel k).length = 19 :=
    eq_of_beq (Bool.and_eq_true_iff.mp (hs k)).1
  have a0 : a.v0.length = 19 := h a ha 0
  have a1 : a.v1.length = 19 := h a ha 1
  have a2 : a.v2.length = 19 := h a ha 2
  have b0 : b.v0.length = 19 := h b hb 0
  have b1 : b.v1.length = 19 := h b hb 1
  have b2 : b.v2.length = 19 := h b hb 2
  unfold gramM gram
  rw [enc_add,enc_add,enc_outer,enc_outer,enc_outer,
    horner_sum _ _ a0,horner_sum _ _ a1,horner_sum _ _ a2,
    horner_sum _ _ b0,horner_sum _ _ b1,horner_sum _ _ b2]
  rfl

theorem matchTL (he : ok e) (d : ℤ) : code d (TL e) = e.T d := by
  have h (l : List ℤ) (hl : small (2*scale) l = true) : l.length = 19 :=
    eq_of_beq (Bool.and_eq_true_iff.mp hl).1
  unfold PairRow.T
  rw [horner_sum _ _ (h e.l he.1),horner_sum _ _ (h e.w he.2.1)]
  simp only [code,TL,PairRow.L,PairRow.R,add_mul,sum_add_distrib]

theorem matchAll (hs : ∀ i, siteSmall (s i)) (he : ok e) :
    encode (quadM e s) = quad s e ∧ ∀ p : C, encode (cubicM e s p) = cubic s p e := by
  have gram' (i j : S) := matchGram (s i) (s j) (hs i) (hs j)
  have hx : encode (Xmat e s) = X s e := gram' _ _
  have hy : encode (Ymat e s) = Y s e := gram' _ _
  have hm : encode (mixM e s) = mix s e := by
    unfold mixM mix
    rw [enc_sub,enc_mul, enc_add, enc_mul,enc_add, hx,hy, gram',gram']
  have ht : encode (sqM e) = e.T rowBase * e.T radix := by
    rw [sqM,enc_outer,matchTL e he,matchTL e he]
  have hc : encode (commonM e s) = common s e := by
    unfold commonM common
    rw [enc_add,enc_mul,enc_mul,hm,ht,← mul_assoc _ (e.T rowBase)]
  constructor
  · unfold quadM quad
    rw [enc_add,enc_mul,enc_mul,hm,ht,← mul_assoc _ (e.T rowBase)]
  · intro p
    have hl : encode (leftM e s) = left s e := by
      unfold leftM left
      rw [enc_sub,enc_mul,enc_add,enc_mul,hc,hx,hy]
    have hr : encode (rightM e s) = right s e := by
      unfold rightM right
      rw [enc_sub,enc_mul,enc_add,enc_mul,hc,hx,hy]
    unfold cubicM cubic
    rw [enc_add,enc_mul,enc_mul,hl,hr]

theorem matchSum (l : List PairRow) (f : PairRow → Mat) :
    encode (fun i j => (l.map (fun a => f a i j)).sum) = (l.map fun a => encode (f a)).sum := by
  induction l with
  | nil => simp [encode,code]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [enc_add,ih]

end Thomson.EarlyJet.Packed
