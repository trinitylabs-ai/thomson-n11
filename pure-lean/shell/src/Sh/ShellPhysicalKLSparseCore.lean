import ShellPhysicalKLStencilBound
import ShellPhysicalKLSparsePackets
namespace Thomson.PackedShell.Sparse
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Convolution Stencil
noncomputable section
set_option maxHeartbeats 1200000

theorem empty_limit {p : ℕ → Prop} : ∀ i < 0, p i := by omega
theorem next_limit {p : ℕ → Prop} {n : ℕ} (h : ∀ i < n, p i) (h1 : p n) :
    ∀ i < n+1, p i := by
  intro i hi
  rcases (show i ≤ n by omega).eq_or_lt with rfl|hlt
  · exact h1
  · exact h i hlt

theorem of_triple {v : Bank} {g : ℕ}
    (h : ∀ j < 7, slabBlock v (3*j) g = true) (i : ℕ) (hi : i < 21) :
    trial v i g = true := by
  have h' := h (i/3) (by omega)
  unfold slabBlock at h'
  have ht := foldAnd_ok h' (i%3) (by omega)
  rwa [show 3*(i/3)+i%3=i by omega] at ht

theorem of_trials {b d : Bank} {g : ℕ} (hf : FitsBank b) (hg : FitsBank d)
    (h : g ≤ 2^40)
    (ht : ∀ f < 16, ∀ i < 21, trial (signed b d f) i g = true) : boundedAt b d g := by
  intro v hv x y z t hx hy hz ht'
  exact polynomial_guard hv (fun f hf' _ _ _ _ hx' hy' hz' ht'' =>
    slab_to_real (signed_fit hf hg f) h (ht f hf') hx' hy' hz' ht'') hx hy hz ht'

/-- Arithmetic, Taylor and coefficient comparison obligations common to
all 55 prices, including those which need a restricted domain. -/
theorem of_source {e : Entry} {u : Bin} {b d : Bank} {f j : Tree}
    {x y z : Ends} {H : ℝ}
    (he : KL.valid e) (hb : FitsBank b) (hd : FitsBank d)
    (hx : Convolution.valid x = true) (hy : Convolution.valid y = true) (hz : Convolution.valid z = true)
    (ha : squareLo x y = true) (hc : squareHi x y = true)
    (hp : lowPrice y z b = true) (hm : highPrice y z d = true)
    (hu : verified e u) (hs : replay 6 u x f) (hj : replay 8 u z j)
    (sf : scales (vector e f) H (Q e f))
    (sj : scales (vector e j) H (fun t => dotMinorant e H t - 1)) :
    sourceInside e H b d (Q e f) :=
  physical (certified hx) (certified hy) (certified hz) hb hd ha hc hp hm
    (inside he hu (by decide : 6 ≤ 8) (certified hx) hs)
    (inside he hu le_rfl (certified hz) hj)
    (tree_fits (by decide : 6 ≤ 8) hs.2.1 _)
    (tree_fits le_rfl hj.2.1 _) sf sj

/-- Physical conclusion shared across signed and split Bernstein domains. -/
theorem priced {b d : Bank} {n : Fin 55} {H : ℝ} {f : Tree}
    {g : ℕ} (hg : g ≤ 2^40) (hH : 0 < H)
    (h : sourceInside (pick n) H b d (Q (pick n) f))
    {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000))
    (hy : localNorm (project (pick n) (fun j => r*v j)) ≤ H^2)
    (ht : ∀ a, bounds b d a → (g:ℝ) ≤ scaled a H (project (pick n) (fun j => r*v j))) :
    Q (pick n) f (project (pick n) (fun j => r*v j)) + (g:ℝ)/2^42 ≤
      Native.cost (dot (Archive.chart r v (pick n).i) (Archive.chart r v (pick n).j)) := by
  have he := (Archive.endpoint hv hr (hu.trans (by norm_num)) hc).2.2.1 _ _
    (show (pick n).i < (pick n).j from (valid_pick n).1).ne
  rw [radial_pair (valid_pick n)] at he ⊢
  obtain ⟨a,ha,heq⟩ := h
  rw [show (g:ℝ)/2^42 = (g:ℝ) / 2^40 / 4 by ring]
  refine pay (valid_pick n) hH.le hy (by positivity) ?_ he ?_
  · rw [div_le_iff₀ (by norm_num),one_mul]
    exact_mod_cast hg
  rw [div_le_iff₀' (by norm_num),← heq]
  exact ht _ ha

theorem broad {b d : Bank} {n : Fin 55} {f : Tree}
    {g : ℕ} (hg : g ≤ 2^40)
    (h : sourceInside (pick n) full b d (Q (pick n) f))
    (ht : boundedAt b d g)
    {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    Q (pick n) f (project (pick n) (fun j => r*v j)) + (g:ℝ)/2^42 ≤
      Native.cost (dot (Archive.chart r v (pick n).i) (Archive.chart r v (pick n).j)) := by
  have he := (Archive.endpoint hv hr (hu.trans (by norm_num)) hc).2.2.1 _ _
    (show (pick n).i < (pick n).j from (valid_pick n).1).ne
  rw [radial_pair (valid_pick n)] at he ⊢
  rw [show (g:ℝ)/2^42 = (g:ℝ) / 2^40 / 4 by ring]
  exact apply_guard (valid_pick n) (by norm_num [full]) (Nat.cast_nonneg _) (by exact_mod_cast hg)
    ht h (full_domain (valid_pick n) hv hr hu) he

end
end Thomson.PackedShell.Sparse
#print axioms Thomson.PackedShell.Sparse.priced
#print axioms Thomson.PackedShell.Sparse.of_source
#print axioms Thomson.PackedShell.Sparse.broad
