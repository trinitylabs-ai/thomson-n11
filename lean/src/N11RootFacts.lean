import Mathlib
import N11LocalBridge
import N11RootBridgeB
import N11RootKernelB1
import N11RootKernelB2
import N11RootKernelB3
import N11RootKernelB4
import N11RootKernelB5
import N11RootKernelB6
import N11RootKernelV1
import N11RootKernelV2
import N11RootKernelV3
import N11RootKernelV4
import N11RootKernelM
import IntervalJetConvex

/-!
# N=11 root: what the kernel checks say about the chart energy

`E` is the chart energy as an expression sum with derivative tensors
(`energy_eq`: its value at `ext z` is `Thomson.energy (configuration z)`).
This file turns each kernel-checked Boolean into a statement about `E`:

* on the tiny cube (radius `10^-18`), at the center, and on the broad cube
  (radius `19/20000`), the terms are in their domain and their jets are
  enclosed by the literal jets (`tinyOK`, `centerOK`, `broadOK`);
* entrywise enclosures of gradient, Hessian and third derivatives.

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet ThomsonN11ChartData

noncomputable section

/-- The chart energy as a sum of expressions, with derivative tensors. -/
def E : SJ := totalSJ rho terms

/-- Cube of radius `r` around the chart center, in chart parameters. -/
abbrev cube (r : ℝ) : Set Parameters :=
  ThomsonBoxRoot.closedCube ThomsonN11ChartData.center r

/-- Radius of the tiny cube of root 327. -/
def rT : ℝ := 1 / 10 ^ 18
/-- Radius of the broad cube of broad 332. -/
def rB : ℝ := 19 / 20000

theorem rT_le : rT * (S : ℝ) ≤ (rTiny : ℝ) := by norm_num [rT, S, rTiny]
theorem rB_le : rB * (S : ℝ) ≤ (rBroad : ℝ) := by norm_num [rB, S, rBroad]

theorem tinyOK {z : Parameters} (hz : z ∈ cube rT) :
    TermsOK 19 rho (ext z) false terms jetsTinyLit :=
  checkTerms_sound rho_table (box_mem z rTiny rT rT_le hz) terms jetsTinyLit terms_vars tiny_ok

theorem centerOK :
    TermsOK 19 rho (ext ThomsonN11ChartData.center) false terms jetsCenterLit :=
  checkTerms_sound rho_table
    (box_mem ThomsonN11ChartData.center 0 0 (by simp) (fun j => by simp))
    terms jetsCenterLit terms_vars center_ok

theorem vars1 : ∀ t, t ∈ pairIdx1.map pairTerm → ∀ k, k ∈ t.vs → k < 19 := by decide +kernel
theorem vars2 : ∀ t, t ∈ pairIdx2.map pairTerm → ∀ k, k ∈ t.vs → k < 19 := by decide +kernel
theorem vars3 : ∀ t, t ∈ pairIdx3.map pairTerm → ∀ k, k ∈ t.vs → k < 19 := by decide +kernel
theorem vars4 : ∀ t, t ∈ pairIdx4.map pairTerm → ∀ k, k ∈ t.vs → k < 19 := by decide +kernel
theorem vars5 : ∀ t, t ∈ pairIdx5.map pairTerm → ∀ k, k ∈ t.vs → k < 19 := by decide +kernel
theorem vars6 : ∀ t, t ∈ pairIdx6.map pairTerm → ∀ k, k ∈ t.vs → k < 19 := by decide +kernel

theorem terms_split : terms = pairIdx1.map pairTerm ++ pairIdx2.map pairTerm
    ++ pairIdx3.map pairTerm ++ pairIdx4.map pairTerm ++ pairIdx5.map pairTerm
    ++ pairIdx6.map pairTerm := by
  simp only [terms, pairIdx, List.map_append]

theorem broadOK {z : Parameters} (hz : z ∈ cube rB) :
    TermsOK 19 rho (ext z) true terms jetsBroadLit := by
  have hb := box_mem z rBroad rB rB_le hz
  rw [terms_split]
  unfold jetsBroadLit
  exact (((((checkTerms_sound rho_table hb _ _ vars1 broad_ok_1).append
    (checkTerms_sound rho_table hb _ _ vars2 broad_ok_2)).append
    (checkTerms_sound rho_table hb _ _ vars3 broad_ok_3)).append
    (checkTerms_sound rho_table hb _ _ vars4 broad_ok_4)).append
    (checkTerms_sound rho_table hb _ _ vars5 broad_ok_5)).append
    (checkTerms_sound rho_table hb _ _ vars6 broad_ok_6)

/-! ### Entrywise enclosures -/

theorem grad_mem {z : Parameters} {d3 : Bool} {Ls : List Jet}
    (h : TermsOK 19 rho (ext z) d3 terms Ls) {i : ℕ} (hi : i < 19) :
    mem (E.g (ext z) i) (nth I.zero (gradOf N terms Ls) i) := by
  show mem _ (nth I.zero (gradOf 19 terms Ls) i)
  rw [nth_gradOf terms Ls hi]
  exact total_g h i

theorem hess_mem {z : Parameters} {d3 : Bool} {Ls : List Jet}
    (h : TermsOK 19 rho (ext z) d3 terms Ls) {i j : ℕ} (hi : i < 19) (hj : j < 19) :
    mem (E.h (ext z) i j) (matI (hessOf N terms Ls) i j) := by
  show mem _ (matI (hessOf 19 terms Ls) i j)
  rw [matI_hessOf terms Ls hi hj]
  exact total_h h i j

theorem third_mem {z : Parameters} {Ls : List Jet}
    (h : TermsOK 19 rho (ext z) true terms Ls) (k : ℕ) {i j : ℕ} (hi : i < 19) (hj : j < 19) :
    mem (E.t (ext z) i j k) (matI (sliceOf N k terms Ls) i j) := by
  show mem _ (matI (sliceOf 19 k terms Ls) i j)
  rw [matI_sliceOf k terms Ls hi hj]
  exact total_t h i j k

theorem E_exact_tiny {z : Parameters} (hz : z ∈ cube rT) : E.Exact 19 (ext z) :=
  total_exact (tinyOK hz)

theorem E_exact_broad {z : Parameters} (hz : z ∈ cube rB) : E.Exact 19 (ext z) :=
  total_exact (broadOK hz)

theorem E_symm (z : Parameters) : E.Symm (ext z) := total_symm rho (ext z) terms

/-! ### Fin sums and range sums -/

theorem fin_row_sum {n : ℕ} (A H : ℕ → ℕ → ℝ) (i : Fin n) :
    ∑ j : Fin n, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin n, A i k * H k j|
      = ∑ j ∈ Finset.range n,
          |(if (i : ℕ) = j then (1 : ℝ) else 0) - ∑ k ∈ Finset.range n, A i k * H k j| := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => |(if (i : ℕ) = j then (1 : ℝ) else 0)
      - ∑ k ∈ Finset.range n, A i k * H k j|) n]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun k => A i k * H k j) n]
  simp only [Fin.ext_iff]

theorem var_ok_all : ∀ k, k < 19 →
    checkVar N cong (sliceOf N k terms jetsBroadLit) (nth [] varLits k) = true := by
  intro k hk
  interval_cases k
  · exact var_ok_0
  · exact var_ok_1
  · exact var_ok_2
  · exact var_ok_3
  · exact var_ok_4
  · exact var_ok_5
  · exact var_ok_6
  · exact var_ok_7
  · exact var_ok_8
  · exact var_ok_9
  · exact var_ok_10
  · exact var_ok_11
  · exact var_ok_12
  · exact var_ok_13
  · exact var_ok_14
  · exact var_ok_15
  · exact var_ok_16
  · exact var_ok_17
  · exact var_ok_18

end

end N11Root

#print axioms N11Root.tinyOK
#print axioms N11Root.centerOK
#print axioms N11Root.broadOK
#print axioms N11Root.var_ok_all
