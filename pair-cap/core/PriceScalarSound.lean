import PriceScalar
import PriceEmbedSound
import ThirdSite
namespace Thomson.Radix.Small
open Collection Thomson.PairModel Thomson.PairEdge Thomson.FixedRows
open Thomson.FixedRows.B6 Thomson.FixedRows.B6.Bank GridPoly MarkedChord Finset
open Collection.B6 (DX)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500

theorem leg_eq (p : Config) (e : Edge) (w : Window) {v : Vec} {q : ℕ} {a : Arm}
    (h : Leg a q v) : Collection.price (Free.y w p e) a = Curve.pay p q v := by
  obtain ⟨hv,ha,hb,h⟩ := h
  have ht : value (Free.y w p e ∘ legSlot) v = value (Curve.arg p) v := by
    apply Free.value_eq (f:=fun i => decide (i ≤ 49)) hv
    intro i hi
    rw [decide_eq_true_eq] at hi
    rw [Function.comp_apply]
    by_cases hz : i = 0
    · subst i; rfl
    rw [legSlot,if_neg hz,Free.y,withOne,if_neg (by omega)]
    have hs := Curve.localArg_eq w p e i hi
    rw [Curve.localArg,if_neg hz] at hs
    exact hs
  have hh := sound h (Free.y w p e)
  rw [value_scale,value_scale,Free.embed_value,ht] at hh
  have hd : (0:ℝ) < Curve.scaleL*q := by exact_mod_cast hb
  rw [Collection.price,Curve.pay,div_eq_div_iff (Nat.cast_pos.mpr ha).ne' hd.ne']
  push_cast at hh
  rw [mul_comm, mul_comm _ (a.1:ℝ)]
  exact hh

def Aligned (w : Window) (l h : ℕ) : Prop :=
  w.lo = (l:ℚ) / Q ∧ w.hi = (h:ℚ) / Q
theorem qp : 0 < (Q:ℝ) := Nat.cast_pos.mpr (by decide)
theorem Aligned.coord {w : Window} {l h : ℕ} (a : Aligned w l h) (hh : l < h) (r : ℝ) :
    ev (phase l h) (Q*r) = w.z r := by
  rw [phase,ev_prod,ev_c _ _ (Nat.sub_pos_of_lt hh),ev_minus,ev_prod,
    ev_c _ _ (by decide),ev_x _ (by decide),ev_c _ _ (by decide),Window.z,
    Window.center,Window.half,a.1,a.2,Nat.cast_sub hh.le]
  have q0 := qp.ne'
  have h0 : 0 < (h:ℝ) - l := sub_pos.mpr (Nat.cast_lt.mpr hh)
  push_cast
  rw [← sub_div]
  field_simp
  <;> ring

theorem edge_val (r : ℝ) : ev edgeVar (Q*r) = r := by
  rw [edgeVar,ev_x _ (by decide),mul_div_cancel_left₀ _ qp.ne']

theorem normal (r : ℝ) : ev zedge (Q*r) = r-1 := by
  rw [zedge,ev_minus,edge_val,ev_c _ _ (by decide),Nat.cast_one,Int.cast_one,div_one]

theorem grid_pay (f : Form) (l h : ℤ) {ks : List ℤ}
    (ht : chain f.num h l ks = true) {r : ℝ} (a : (l:ℝ) ≤ Q*r) (b : (Q:ℝ)*r < h) :
    0 ≤ ev f (Q*r) :=
  div_nonneg (chain_sound _ _ _ _ ht _ a b) (den_pos f).le

theorem selected_value {w : Window} {l h d0 : ℕ} (a : Aligned w l h)
    (hh : l < h) (hd : 0 < d0) (cs : Poly) (r : ℝ) :
    ev (prod (C l Q) (atFrac (powerCoeffs (0::cs)) d0 (phase l h))) (Q*r) =
    (w.lo:ℝ) * (evalChunk (trig0 (w.z r)) 1 cs / d0) := by
  rw [ev_prod,ev_c _ _ (by decide),ev_frac _ _ hd,a.coord hh,power_eval (tok _),evalChunk,a.1]
  push_cast
  ring

theorem marked_chunk (w : Window) (p : Config) (e : Edge) (cs : Poly) (hh : cs.length ≤ 49) :
    value (Free.y w p e) (seq mapM 1 cs) =
      (w.lo:ℝ) / d p e * evalChunk (trig0 (w.z (d p e))) 1 cs := by
  rw [seq_eval]
  apply chunkEquiv
  intro j hj
  rw [mapM,Free.y,withOne,if_neg (by omega),Free.t,t24Mode,if_neg (by omega),if_pos (by omega),Mode.eval,
    show 599+(1+j)-599=1+j by omega, Window.q,trig0]
  ring

theorem priceD {a : Packet} (s : a.da.length ≤ 34) (p : Config) (e : Edge) :
    value (DX p e) a.dataD = evalChunk (nu p) 0 a.da := by
  rw [Packet.dataD,rev,seq_eval]
  simpa only [one_mul] using chunkEquiv (fun i => DX p e (mapD i)) (nu p) 0 0 1 a.da (by
      intro j hj
      dsimp only [DX,withOne,Dval,mapD]
      rw [Nat.zero_add, if_neg (by omega),d16Mode,if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega),if_pos (by omega),
        Nat.sub_sub_self (by omega : j ≤ 3934),Mode.eval,one_mul])

theorem priceT {a : Packet} (s : a.tailT.length ≤ 48) (ht : a.mark.length ≤ 49)
    (w : Window) (p : Config) (e : Edge) :
    value (Free.y w p e) a.dataT =
      (a.k0:ℝ) + (evalChunk (nu p) 0 a.ta +
        (w.lo:ℝ)/d p e * evalChunk (trig0 (w.z (d p e))) 1 a.mark) := by
  have hh : value (Free.y w p e) (seq mapT 2 a.tailT) = evalChunk (nu p) 2 a.tailT := by
    rw [seq_eval]
    simpa only [one_mul] using chunkEquiv (fun i => Free.y w p e (mapT i)) (nu p) 2 2 1 a.tailT (by
      intro j hj
      dsimp only [Free.y,withOne,Free.t,mapT]
      rw [if_neg (by omega : 2+j ≠ 0), if_neg (by omega : 550+(2+j) ≠ 0),t24Mode,if_pos (by omega),t24Global,
        if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
        show 550+(2+j)-550=2+j by omega,Mode.eval,one_mul])
  simp only [Packet.dataT,value_append,List.cons_append,value,hh,marked_chunk w p e _ ht,Packet.ta,evalChunk,
    show Free.y w p e 0 = 1 from rfl,show Free.y w p e 551 = nu p 0 from rfl]
  push_cast
  ring
end
end Thomson.Radix.Small
#print axioms Thomson.Radix.Small.leg_eq
#print axioms Thomson.Radix.Small.priceT
