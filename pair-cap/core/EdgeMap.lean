import FuseNative
import MarkedChordBridge

namespace Thomson.FixedRows.B6
open PairModel MarkedChord Sem PairEdge
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800

/-- The physical marked window. The second window is used only to bound
coordinates *outside* the 49 marked slots. -/
def wB : Window := ⟨57/100,29/50,(L:ℚ)/Q,(H:ℚ)/Q⟩
def loose : Window := ⟨5667263/10000000,29/50,9/10,1⟩
theorem wb : wB.ok := by decide +kernel
theorem wl : loose.ok := by decide +kernel

def Dval (p : Config) (e : Edge) (j : ℕ) := Mode.eval loose p e (d16Mode e j)
def Tval (p : Config) (e : Edge) (j : ℕ) := Mode.eval wB p e (t24Mode e j)
def Trest (p : Config) (e : Edge) (j : ℕ) := Mode.eval loose p e (t24Mode e j)

theorem support_here {w : Window} (hw : w.ok) {p : Config} {m : ℝ} {e : Edge}
    (s : OnUnitSphere p) (c : NoCollisions p) (hm : CapChain.IsMaxDot p m)
    (lo : (w.a:ℝ) ≤ m) (hi : m ≤ (w.b:ℝ)) (he : e ∈ edges)
    (heq : dt p e = m) (hE : energy p ≤ 55) : Support w p m e := by
  have a := chord_floor hw s hm hi he
  have b := chord_ceil hw s lo heq
  refine ⟨s,c,hm,⟨lo,hi⟩,he,heq,hE,?_,marked_abs hw a b,nu_one c,marked_pivot hw a⟩
  intro k
  exact le_trans (nu_abs s c hE k) (by norm_num)

theorem support_wide {p : Config} {m : ℝ} {e : Edge}
    (s : OnUnitSphere p) (c : NoCollisions p) (hm : CapChain.IsMaxDot p m)
    (lo : 5667263/10000000 ≤ m) (hi : m ≤ 29/50) (he : e ∈ edges)
    (heq : dt p e = m) (hE : energy p ≤ 55) : Support loose p m e := by
  apply support_here wl s c hm _ _ he heq hE <;> norm_num [loose] <;> assumption

theorem triple_id (p : Config) (e : Edge) (k : ℕ) (hk : k < 550) :
    Trest p e (1+k) = Mix.rawT p k := by
  have a : 1+k ≤ 599 := by omega
  have b : 1+k ≤ 550 := by omega
  rw [Trest,t24Mode,if_pos a,t24Global,if_neg (by omega),if_pos b,
    show 1+k-1 = k by omega]
  simp only [avgMode_eval,evalMon,dt,Mix.rawT,Mix.tripleTerm,Mix.factorT,Mix.seqT,orbit,mul_one,
      mul_assoc]

theorem T_agrees (p : Config) (e : Edge) (j : ℕ) (hj : j < 600 ∨ 649 ≤ j) :
    Tval p e j = Trest p e j := by
  unfold Tval Trest
  rcases hj with h|h
  · rw [t24Mode,if_pos (by omega),t24Global]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    split <;> rfl
  · rw [t24Mode,if_neg (by omega),if_neg (by omega)]
    split <;> rfl

theorem z_wB (r : ℝ) : wB.z r = z r := by
  rw [z_eq,Window.z,Window.center,Window.half,wB]
  push_cast
  rfl

def Cseq (r : ℝ) : ℕ → ℝ := fun k => cheb k (z r)
theorem CseqOK (r : ℝ) : Cheb (z r) (Cseq r) := by
  refine ⟨rfl,rfl,?_⟩
  intro n
  simp only [Cseq,cheb_succ_succ]

theorem T_marked (p : Config) (e : Edge) (j : ℕ) (lo : 1 ≤ j) (hi : j < 50) :
    Tval p e (599+j) = ((L:ℝ)/Q / d p e)*Cseq (d p e) j := by
  rw [Tval,t24Mode,if_neg (by omega),if_pos (by omega),Mode.eval,
    show 599+j-599 = j by omega,Window.q,z_wB,Cseq]
  change (((L:ℚ)/Q:ℚ):ℝ) * _ = _
  push_cast
  ring

theorem chunkEquiv (f g : ℕ → ℝ) (a b : ℕ) (k : ℝ) (c : Chunk)
    (h : ∀ j, j < c.length → f (a+j) = k * g (b+j)) :
    evalChunk f a c = k * evalChunk g b c := by
  induction c generalizing a b with
  | nil => simp [evalChunk]
  | cons x xs ih =>
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero] at h0
    rw [evalChunk,evalChunk,h0,ih (a+1) (b+1)]
    · ring
    · intro j hj
      rw [Nat.add_assoc,Nat.add_assoc b,add_comm 1 j]
      exact h (j+1) (by simpa using hj)

theorem termEquiv (f g : ℕ → ℝ) (a b : ℕ) (k : ℝ) (c : Terms)
    (h : ∀ j, j < size c → f (a+j) = k * g (b+j)) :
    evalTerms f a c = k * evalTerms g b c := by
  induction c generalizing a b with
  | nil => simp [evalTerms]
  | cons x xs ih =>
    rw [show size (x::xs) = x.length + size xs by simp [size]] at h
    have hx := chunkEquiv f g a b k x (fun j hj => h j (by omega))
    rw [evalTerms,evalTerms,hx,ih (a+x.length) (b+x.length),mul_add]
    intro j hj
    rw [Nat.add_assoc,Nat.add_assoc b]
    exact h (x.length+j) (by omega)

theorem contract_marked (p : Config) (e : Edge) :
    three.value (Tval p e) = restValue (Trest p e) + MarkedChord.signed (d p e) := by
  have a := termEquiv (Tval p e) (Trest p e) 1 1 1 ordinary3 (by
    intro j hj;rw [ordinary3_size] at hj;rw [one_mul]; exact T_agrees _ _ _ (by omega))
  have b := termEquiv (Tval p e) (Cseq (d p e)) 600 1 ((L:ℝ)/Q / d p e) marked49 (by
    intro j hj;rw [marked49_size] at hj
    rw [show 600+j=599+(1+j) by omega]
    exact T_marked _ _ _ (by omega) (by omega))
  have c := termEquiv (Tval p e) (Trest p e) 649 649 1 marked17 (by
    intro j _;rw [one_mul]; exact T_agrees _ _ _ (by omega))
  have hh : three.coeff = ordinary3 ++ marked49 ++ marked17 := rfl
  rw [Row.value,hh,evalTerms_append,evalTerms_append,
    show size (ordinary3 ++ marked49) = 648 by decide +kernel,
    ordinary3_size]
  change ((three.base:ℝ) + (evalTerms _ 1 ordinary3 + evalTerms _ 600 marked49 +
    evalTerms _ 649 marked17)) / three.den = _
  rw [a,b,c,restValue,MarkedChord.signed,MarkedChord.signed_eval (CseqOK (d p e))]
  ring

end
end Thomson.FixedRows.B6
#print axioms Thomson.FixedRows.B6.contract_marked
#print axioms Thomson.FixedRows.B6.triple_id
