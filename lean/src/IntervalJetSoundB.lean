import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic
import IntervalJetCore

/-!
# Interval jets, soundness part B: the exact derivatives of an expression

No interval arithmetic occurs here.  For every expression `e` we define real
functions `(e.sj ρ).v`, `.g`, `.h`, `.t` (value, gradient, Hessian, third
derivatives) by the product and chain rules, and prove that they are the
derivatives of each other *along every line*:

* `d/ds v(z + s u) = Σ_i g(z)_i u_i`,
* `d/ds g(z + s u)_i = Σ_j h(z)_ij u_j`,
* `d/ds h(z + s u)_ij = Σ_k t(z)_ijk u_k`.

Variables are indexed by natural numbers `< N`; `ρ` gives the values of the
named constants (`atom`s).

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace IJet

noncomputable section
open Finset

/-- A real function of the variables with candidate derivative tensors. -/
structure SJ where
  v : (ℕ → ℝ) → ℝ
  g : (ℕ → ℝ) → ℕ → ℝ
  h : (ℕ → ℝ) → ℕ → ℕ → ℝ
  t : (ℕ → ℝ) → ℕ → ℕ → ℕ → ℝ

namespace SJ

def const (c : ℝ) : SJ := ⟨fun _ => c, fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0⟩

def var (k : ℕ) : SJ :=
  ⟨fun z => z k, fun _ i => if i = k then 1 else 0, fun _ _ _ => 0, fun _ _ _ _ => 0⟩

def add (F G : SJ) : SJ :=
  ⟨fun z => F.v z + G.v z, fun z i => F.g z i + G.g z i,
    fun z i j => F.h z i j + G.h z i j, fun z i j k => F.t z i j k + G.t z i j k⟩

def sub (F G : SJ) : SJ :=
  ⟨fun z => F.v z - G.v z, fun z i => F.g z i - G.g z i,
    fun z i j => F.h z i j - G.h z i j, fun z i j k => F.t z i j k - G.t z i j k⟩

def mul (F G : SJ) : SJ :=
  ⟨fun z => F.v z * G.v z,
    fun z i => F.v z * G.g z i + G.v z * F.g z i,
    fun z i j => (F.v z * G.h z i j + G.v z * F.h z i j)
      + (F.g z i * G.g z j + F.g z j * G.g z i),
    fun z i j k => ((F.v z * G.t z i j k + G.v z * F.t z i j k)
        + ((F.g z i * G.h z j k + F.g z j * G.h z i k) + F.g z k * G.h z i j))
      + ((G.g z i * F.h z j k + G.g z j * F.h z i k) + G.g z k * F.h z i j)⟩

/-- Composition with a scalar function `c0` whose derivatives are `c1, c2, c3`. -/
def chain (c0 c1 c2 c3 : ℝ → ℝ) (F : SJ) : SJ :=
  ⟨fun z => c0 (F.v z),
    fun z i => c1 (F.v z) * F.g z i,
    fun z i j => c1 (F.v z) * F.h z i j + c2 (F.v z) * (F.g z i * F.g z j),
    fun z i j k => (c1 (F.v z) * F.t z i j k
        + c2 (F.v z) * ((F.g z i * F.h z j k + F.g z j * F.h z i k) + F.g z k * F.h z i j))
      + c3 (F.v z) * (F.g z i * (F.g z j * F.g z k))⟩

/-- The tensors are the derivatives of each other along every line through `z`. -/
def Exact (N : ℕ) (F : SJ) (z : ℕ → ℝ) : Prop :=
  (∀ u : ℕ → ℝ, HasDerivAt (fun s : ℝ => F.v (z + s • u))
      (∑ i ∈ range N, F.g z i * u i) 0)
  ∧ (∀ (u : ℕ → ℝ) (i : ℕ), HasDerivAt (fun s : ℝ => F.g (z + s • u) i)
      (∑ j ∈ range N, F.h z i j * u j) 0)
  ∧ (∀ (u : ℕ → ℝ) (i j : ℕ), HasDerivAt (fun s : ℝ => F.h (z + s • u) i j)
      (∑ k ∈ range N, F.t z i j k * u k) 0)

/-- The Hessian tensor is symmetric at `z`. -/
def Symm (F : SJ) (z : ℕ → ℝ) : Prop := ∀ i j, F.h z i j = F.h z j i

end SJ

/-! ### One-dimensional helpers -/

theorem line_zero (z u : ℕ → ℝ) : z + (0 : ℝ) • u = z := by simp

theorem lin_add {N : ℕ} {u : ℕ → ℝ} {f g : ℝ → ℝ} {a b : ℕ → ℝ}
    (hf : HasDerivAt f (∑ i ∈ range N, a i * u i) 0)
    (hg : HasDerivAt g (∑ i ∈ range N, b i * u i) 0) :
    HasDerivAt (fun s => f s + g s) (∑ i ∈ range N, (a i + b i) * u i) 0 := by
  have h : HasDerivAt (fun s => f s + g s)
      ((∑ i ∈ range N, a i * u i) + ∑ i ∈ range N, b i * u i) 0 := hf.add hg
  convert h using 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem lin_sub {N : ℕ} {u : ℕ → ℝ} {f g : ℝ → ℝ} {a b : ℕ → ℝ}
    (hf : HasDerivAt f (∑ i ∈ range N, a i * u i) 0)
    (hg : HasDerivAt g (∑ i ∈ range N, b i * u i) 0) :
    HasDerivAt (fun s => f s - g s) (∑ i ∈ range N, (a i - b i) * u i) 0 := by
  have h : HasDerivAt (fun s => f s - g s)
      ((∑ i ∈ range N, a i * u i) - ∑ i ∈ range N, b i * u i) 0 := hf.sub hg
  convert h using 1
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem lin_mul {N : ℕ} {u : ℕ → ℝ} {f g : ℝ → ℝ} {a b : ℕ → ℝ} {A B : ℝ}
    (hf : HasDerivAt f (∑ i ∈ range N, a i * u i) 0)
    (hg : HasDerivAt g (∑ i ∈ range N, b i * u i) 0) (hA : f 0 = A) (hB : g 0 = B) :
    HasDerivAt (fun s => f s * g s) (∑ i ∈ range N, (a i * B + A * b i) * u i) 0 := by
  have h : HasDerivAt (fun s => f s * g s)
      ((∑ i ∈ range N, a i * u i) * g 0 + f 0 * ∑ i ∈ range N, b i * u i) 0 := hf.mul hg
  rw [hA, hB] at h
  convert h using 1
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem lin_comp {N : ℕ} {u : ℕ → ℝ} {f : ℝ → ℝ} {a : ℕ → ℝ} {c : ℝ → ℝ} {d A : ℝ}
    (hc : HasDerivAt c d A) (hf : HasDerivAt f (∑ i ∈ range N, a i * u i) 0) (hA : f 0 = A) :
    HasDerivAt (fun s => c (f s)) (∑ i ∈ range N, (d * a i) * u i) 0 := by
  rw [← hA] at hc
  have h : HasDerivAt (fun s => c (f s)) (d * ∑ i ∈ range N, a i * u i) 0 :=
    HasDerivAt.comp (0 : ℝ) hc hf
  convert h using 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem lin_const {N : ℕ} {u : ℕ → ℝ} (c : ℝ) :
    HasDerivAt (fun _ : ℝ => c) (∑ i ∈ range N, (0 : ℝ) * u i) 0 := by
  simpa using hasDerivAt_const (0 : ℝ) c

/-! ### Exactness of the combinators -/

namespace SJ

theorem exact_const (N : ℕ) (c : ℝ) (z : ℕ → ℝ) : (SJ.const c).Exact N z :=
  ⟨fun _ => lin_const c, fun _ _ => lin_const 0, fun _ _ _ => lin_const 0⟩

theorem exact_var (N k : ℕ) (z : ℕ → ℝ) (hk : k < N) : (SJ.var k).Exact N z := by
  refine ⟨fun u => ?_, fun u i => ?_, fun u i j => lin_const 0⟩
  · show HasDerivAt (fun s : ℝ => (z + s • u) k)
      (∑ i ∈ range N, (if i = k then (1 : ℝ) else 0) * u i) 0
    have hsum : ∑ i ∈ range N, (if i = k then (1 : ℝ) else 0) * u i = u k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (Finset.mem_range.mpr hk) h
    rw [hsum]
    have h : HasDerivAt (fun s : ℝ => z k + s * u k) (u k) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (u k)).const_add (z k)
    have hfun : (fun s : ℝ => (z + s • u) k) = fun s : ℝ => z k + s * u k := by
      funext s
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    exact h
  · show HasDerivAt (fun _ : ℝ => (if i = k then (1 : ℝ) else 0))
      (∑ j ∈ range N, (0 : ℝ) * u j) 0
    exact lin_const _

theorem exact_add {N : ℕ} {F G : SJ} {z : ℕ → ℝ} (hF : F.Exact N z) (hG : G.Exact N z) :
    (SJ.add F G).Exact N z :=
  ⟨fun u => lin_add (hF.1 u) (hG.1 u), fun u i => lin_add (hF.2.1 u i) (hG.2.1 u i),
    fun u i j => lin_add (hF.2.2 u i j) (hG.2.2 u i j)⟩

theorem exact_sub {N : ℕ} {F G : SJ} {z : ℕ → ℝ} (hF : F.Exact N z) (hG : G.Exact N z) :
    (SJ.sub F G).Exact N z :=
  ⟨fun u => lin_sub (hF.1 u) (hG.1 u), fun u i => lin_sub (hF.2.1 u i) (hG.2.1 u i),
    fun u i j => lin_sub (hF.2.2 u i j) (hG.2.2 u i j)⟩

theorem exact_mul {N : ℕ} {F G : SJ} {z : ℕ → ℝ} (hF : F.Exact N z) (hG : G.Exact N z) :
    (SJ.mul F G).Exact N z := by
  refine ⟨fun u => ?_, fun u i => ?_, fun u i j => ?_⟩
  · have h := lin_mul (hF.1 u) (hG.1 u) (by rw [line_zero]) (by rw [line_zero])
        (A := F.v z) (B := G.v z)
    show HasDerivAt (fun s : ℝ => F.v (z + s • u) * G.v (z + s • u))
      (∑ i ∈ range N, (F.v z * G.g z i + G.v z * F.g z i) * u i) 0
    convert h using 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · have h1 := lin_mul (hF.1 u) (hG.2.1 u i) (by rw [line_zero]) (by rw [line_zero])
        (A := F.v z) (B := G.g z i)
    have h2 := lin_mul (hG.1 u) (hF.2.1 u i) (by rw [line_zero]) (by rw [line_zero])
        (A := G.v z) (B := F.g z i)
    have h := lin_add h1 h2
    show HasDerivAt (fun s : ℝ => F.v (z + s • u) * G.g (z + s • u) i
        + G.v (z + s • u) * F.g (z + s • u) i)
      (∑ j ∈ range N, ((F.v z * G.h z i j + G.v z * F.h z i j)
        + (F.g z i * G.g z j + F.g z j * G.g z i)) * u j) 0
    convert h using 1
    exact Finset.sum_congr rfl (fun j _ => by ring)
  · have h1 := lin_mul (hF.1 u) (hG.2.2 u i j) (by rw [line_zero]) (by rw [line_zero])
        (A := F.v z) (B := G.h z i j)
    have h2 := lin_mul (hG.1 u) (hF.2.2 u i j) (by rw [line_zero]) (by rw [line_zero])
        (A := G.v z) (B := F.h z i j)
    have h3 := lin_mul (hF.2.1 u i) (hG.2.1 u j) (by rw [line_zero]) (by rw [line_zero])
        (A := F.g z i) (B := G.g z j)
    have h4 := lin_mul (hF.2.1 u j) (hG.2.1 u i) (by rw [line_zero]) (by rw [line_zero])
        (A := F.g z j) (B := G.g z i)
    have h := lin_add (lin_add h1 h2) (lin_add h3 h4)
    show HasDerivAt (fun s : ℝ => (F.v (z + s • u) * G.h (z + s • u) i j
        + G.v (z + s • u) * F.h (z + s • u) i j)
        + (F.g (z + s • u) i * G.g (z + s • u) j + F.g (z + s • u) j * G.g (z + s • u) i))
      (∑ k ∈ range N, (((F.v z * G.t z i j k + G.v z * F.t z i j k)
          + ((F.g z i * G.h z j k + F.g z j * G.h z i k) + F.g z k * G.h z i j))
        + ((G.g z i * F.h z j k + G.g z j * F.h z i k) + G.g z k * F.h z i j)) * u k) 0
    convert h using 1
    exact Finset.sum_congr rfl (fun k _ => by ring)

theorem exact_chain {N : ℕ} {F : SJ} {z : ℕ → ℝ} {c0 c1 c2 c3 : ℝ → ℝ}
    (hF : F.Exact N z) (h0 : HasDerivAt c0 (c1 (F.v z)) (F.v z))
    (h1 : HasDerivAt c1 (c2 (F.v z)) (F.v z)) (h2 : HasDerivAt c2 (c3 (F.v z)) (F.v z)) :
    (SJ.chain c0 c1 c2 c3 F).Exact N z := by
  refine ⟨fun u => ?_, fun u i => ?_, fun u i j => ?_⟩
  · exact lin_comp h0 (hF.1 u) (by rw [line_zero])
  · have hc := lin_comp h1 (hF.1 u) (by rw [line_zero])
    have h := lin_mul hc (hF.2.1 u i) (by rw [line_zero]) (by rw [line_zero])
        (A := c1 (F.v z)) (B := F.g z i)
    show HasDerivAt (fun s : ℝ => c1 (F.v (z + s • u)) * F.g (z + s • u) i)
      (∑ j ∈ range N, (c1 (F.v z) * F.h z i j + c2 (F.v z) * (F.g z i * F.g z j)) * u j) 0
    convert h using 1
    exact Finset.sum_congr rfl (fun j _ => by ring)
  · have hc1 := lin_comp h1 (hF.1 u) (by rw [line_zero])
    have hc2 := lin_comp h2 (hF.1 u) (by rw [line_zero])
    have q1 := lin_mul hc1 (hF.2.2 u i j) (by rw [line_zero]) (by rw [line_zero])
        (A := c1 (F.v z)) (B := F.h z i j)
    have r := lin_mul (hF.2.1 u i) (hF.2.1 u j) (by rw [line_zero]) (by rw [line_zero])
        (A := F.g z i) (B := F.g z j)
    have q2 := lin_mul hc2 r (by rw [line_zero]) (by rw [line_zero])
        (A := c2 (F.v z)) (B := F.g z i * F.g z j)
    have h := lin_add q1 q2
    show HasDerivAt (fun s : ℝ => c1 (F.v (z + s • u)) * F.h (z + s • u) i j
        + c2 (F.v (z + s • u)) * (F.g (z + s • u) i * F.g (z + s • u) j))
      (∑ k ∈ range N, ((c1 (F.v z) * F.t z i j k
          + c2 (F.v z) * ((F.g z i * F.h z j k + F.g z j * F.h z i k) + F.g z k * F.h z i j))
        + c3 (F.v z) * (F.g z i * (F.g z j * F.g z k))) * u k) 0
    convert h using 1
    exact Finset.sum_congr rfl (fun k _ => by ring)

theorem symm_const (c : ℝ) (z : ℕ → ℝ) : (SJ.const c).Symm z := fun _ _ => rfl
theorem symm_var (k : ℕ) (z : ℕ → ℝ) : (SJ.var k).Symm z := fun _ _ => rfl

theorem symm_add {F G : SJ} {z : ℕ → ℝ} (hF : F.Symm z) (hG : G.Symm z) :
    (SJ.add F G).Symm z := by
  intro i j
  show F.h z i j + G.h z i j = F.h z j i + G.h z j i
  rw [hF i j, hG i j]

theorem symm_sub {F G : SJ} {z : ℕ → ℝ} (hF : F.Symm z) (hG : G.Symm z) :
    (SJ.sub F G).Symm z := by
  intro i j
  show F.h z i j - G.h z i j = F.h z j i - G.h z j i
  rw [hF i j, hG i j]

theorem symm_mul {F G : SJ} {z : ℕ → ℝ} (hF : F.Symm z) (hG : G.Symm z) :
    (SJ.mul F G).Symm z := by
  intro i j
  show (F.v z * G.h z i j + G.v z * F.h z i j) + (F.g z i * G.g z j + F.g z j * G.g z i)
    = (F.v z * G.h z j i + G.v z * F.h z j i) + (F.g z j * G.g z i + F.g z i * G.g z j)
  rw [hF i j, hG i j]
  ring

theorem symm_chain {F : SJ} {z : ℕ → ℝ} (c0 c1 c2 c3 : ℝ → ℝ) (hF : F.Symm z) :
    (SJ.chain c0 c1 c2 c3 F).Symm z := by
  intro i j
  show c1 (F.v z) * F.h z i j + c2 (F.v z) * (F.g z i * F.g z j)
    = c1 (F.v z) * F.h z j i + c2 (F.v z) * (F.g z j * F.g z i)
  rw [hF i j]
  ring

end SJ

/-! ### The scalar functions: square root and reciprocal -/

def sqC1 (A : ℝ) : ℝ := (Real.sqrt A)⁻¹ * (1 / 2)
def sqC2 (A : ℝ) : ℝ :=
  -((Real.sqrt A)⁻¹ * ((Real.sqrt A)⁻¹ * (Real.sqrt A)⁻¹) * (1 / 4))
def sqC3 (A : ℝ) : ℝ :=
  (Real.sqrt A)⁻¹ * ((Real.sqrt A)⁻¹ * (Real.sqrt A)⁻¹)
    * ((Real.sqrt A)⁻¹ * (Real.sqrt A)⁻¹) * (3 / 8)
def invC1 (A : ℝ) : ℝ := -(A⁻¹ * A⁻¹)
def invC2 (A : ℝ) : ℝ := A⁻¹ * (A⁻¹ * A⁻¹) * 2
def invC3 (A : ℝ) : ℝ := -((A⁻¹ * A⁻¹) * (A⁻¹ * A⁻¹) * 6)

theorem hasDerivAt_rsqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun A : ℝ => (Real.sqrt A)⁻¹)
      (-((Real.sqrt x)⁻¹ * ((Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹)) * (1 / 2)) x := by
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h := (Real.hasDerivAt_sqrt hx.ne').inv hs
  convert h using 1
  field_simp

theorem hasDerivAt_sqrt0 {x : ℝ} (hx : 0 < x) : HasDerivAt Real.sqrt (sqC1 x) x := by
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h := Real.hasDerivAt_sqrt hx.ne'
  convert h using 1
  simp only [sqC1]
  field_simp

theorem hasDerivAt_sqC1 {x : ℝ} (hx : 0 < x) : HasDerivAt sqC1 (sqC2 x) x := by
  have h := (hasDerivAt_rsqrt hx).mul_const (1 / 2)
  have hfun : sqC1 = fun A : ℝ => (Real.sqrt A)⁻¹ * (1 / 2) := rfl
  rw [hfun]
  convert h using 1
  simp only [sqC2]
  ring

theorem hasDerivAt_sqC2 {x : ℝ} (hx : 0 < x) : HasDerivAt sqC2 (sqC3 x) x := by
  have hw := hasDerivAt_rsqrt hx
  have h := (((hw.mul (hw.mul hw)).mul_const (1 / 4))).neg
  have hfun : sqC2 = fun A : ℝ =>
      -((Real.sqrt A)⁻¹ * ((Real.sqrt A)⁻¹ * (Real.sqrt A)⁻¹) * (1 / 4)) := rfl
  rw [hfun]
  convert h using 1
  simp only [sqC3, Pi.mul_apply]
  ring

theorem hasDerivAt_inv0 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun A : ℝ => A⁻¹) (invC1 x) x := by
  have h := hasDerivAt_inv hx
  convert h using 1
  simp only [invC1]
  field_simp

theorem hasDerivAt_invC1 {x : ℝ} (hx : x ≠ 0) : HasDerivAt invC1 (invC2 x) x := by
  have hv := hasDerivAt_inv0 hx
  have h := (hv.mul hv).neg
  have hfun : invC1 = fun A : ℝ => -(A⁻¹ * A⁻¹) := rfl
  rw [hfun]
  convert h using 1
  simp only [invC1, invC2]
  ring

theorem hasDerivAt_invC2 {x : ℝ} (hx : x ≠ 0) : HasDerivAt invC2 (invC3 x) x := by
  have hv := hasDerivAt_inv0 hx
  have h := (hv.mul (hv.mul hv)).mul_const 2
  have hfun : invC2 = fun A : ℝ => A⁻¹ * (A⁻¹ * A⁻¹) * 2 := rfl
  rw [hfun]
  convert h using 1
  simp only [invC1, invC3, Pi.mul_apply]
  ring

/-! ### Expressions -/

/-- Value and derivative tensors of an expression. -/
def Expr.sj (ρ : ℕ → ℝ) : Expr → SJ
  | .const n => SJ.const ((n : ℝ) / (S : ℝ))
  | .atom k => SJ.const (ρ k)
  | .var k => SJ.var k
  | .add a b => SJ.add (a.sj ρ) (b.sj ρ)
  | .sub a b => SJ.sub (a.sj ρ) (b.sj ρ)
  | .mul a b => SJ.mul (a.sj ρ) (b.sj ρ)
  | .sq a => SJ.mul (a.sj ρ) (a.sj ρ)
  | .sqrt a => SJ.chain Real.sqrt sqC1 sqC2 sqC3 (a.sj ρ)
  | .inv a => SJ.chain (fun A : ℝ => A⁻¹) invC1 invC2 invC3 (a.sj ρ)

/-- All variables are below `N`, and every square root and reciprocal is
taken of a positive number. -/
def Expr.dom (N : ℕ) (ρ : ℕ → ℝ) : Expr → (ℕ → ℝ) → Prop
  | .const _, _ => True
  | .atom _, _ => True
  | .var k, _ => k < N
  | .add a b, z => a.dom N ρ z ∧ b.dom N ρ z
  | .sub a b, z => a.dom N ρ z ∧ b.dom N ρ z
  | .mul a b, z => a.dom N ρ z ∧ b.dom N ρ z
  | .sq a, z => a.dom N ρ z
  | .sqrt a, z => a.dom N ρ z ∧ 0 < (a.sj ρ).v z
  | .inv a, z => a.dom N ρ z ∧ 0 < (a.sj ρ).v z

theorem Expr.exact (N : ℕ) (ρ : ℕ → ℝ) (z : ℕ → ℝ) :
    ∀ e : Expr, e.dom N ρ z → (e.sj ρ).Exact N z
  | .const _, _ => SJ.exact_const N _ z
  | .atom _, _ => SJ.exact_const N _ z
  | .var k, h => SJ.exact_var N k z h
  | .add a b, h => SJ.exact_add (Expr.exact N ρ z a h.1) (Expr.exact N ρ z b h.2)
  | .sub a b, h => SJ.exact_sub (Expr.exact N ρ z a h.1) (Expr.exact N ρ z b h.2)
  | .mul a b, h => SJ.exact_mul (Expr.exact N ρ z a h.1) (Expr.exact N ρ z b h.2)
  | .sq a, h => SJ.exact_mul (Expr.exact N ρ z a h) (Expr.exact N ρ z a h)
  | .sqrt a, h => SJ.exact_chain (Expr.exact N ρ z a h.1) (hasDerivAt_sqrt0 h.2)
      (hasDerivAt_sqC1 h.2) (hasDerivAt_sqC2 h.2)
  | .inv a, h => SJ.exact_chain (Expr.exact N ρ z a h.1) (hasDerivAt_inv0 h.2.ne')
      (hasDerivAt_invC1 h.2.ne') (hasDerivAt_invC2 h.2.ne')

theorem Expr.symm (ρ : ℕ → ℝ) (z : ℕ → ℝ) : ∀ e : Expr, (e.sj ρ).Symm z
  | .const _ => SJ.symm_const _ z
  | .atom _ => SJ.symm_const _ z
  | .var k => SJ.symm_var k z
  | .add a b => SJ.symm_add (Expr.symm ρ z a) (Expr.symm ρ z b)
  | .sub a b => SJ.symm_sub (Expr.symm ρ z a) (Expr.symm ρ z b)
  | .mul a b => SJ.symm_mul (Expr.symm ρ z a) (Expr.symm ρ z b)
  | .sq a => SJ.symm_mul (Expr.symm ρ z a) (Expr.symm ρ z a)
  | .sqrt a => SJ.symm_chain _ _ _ _ (Expr.symm ρ z a)
  | .inv a => SJ.symm_chain _ _ _ _ (Expr.symm ρ z a)

end

end IJet

#print axioms IJet.Expr.exact
#print axioms IJet.Expr.symm
