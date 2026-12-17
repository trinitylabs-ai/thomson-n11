import SideShared731624375

/- The root core and the new closed interval overlap. The exterior and the held
last interval are explicit hypotheses of the two optional interfaces below. -/
namespace Thomson.DelaunayHandoff.RootCover
open ThomsonN11ChartData ThomsonN11Stationarity N11ArchiveKernel
open Thomson.PackedShell.Stencil
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000

theorem inner731624375 :
    ∀ p, Competitive p → InnerAnnulus (WithinRadius (1170599/1600000)) p →
      comparisonU ≤ energy p := by
  intro p hp hin
  obtain ⟨lo,hi⟩ := (inner_annulus_at_radius (1170599/1600000) p).mp hin
  have overlap : (1/10^4 : ℝ)^2 ≤ physicalCoreRadius^2 := by
    norm_num [physicalCoreRadius]
  exact contiguous731624375 p hp (overlap.trans lo.le) hi

theorem global_of_exterior731624375
    (outside : OutsideExcluded (WithinRadius (1170599/1600000))) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) :=
  global_of_outside_and_inner_annulus _ outside inner731624375

private theorem prefix_grid {base den : ℝ} {m : ℕ} (k : ℕ) (hk : k ≤ m)
    (hd : 0 < den) (hl : (1/10^4:ℝ)*den ≤ base)
    (hu : base + (m:ℝ) + 1 ≤ (1170599/1600000:ℝ)*den) :
    Band (grid den base k) (grid den base (k+1)) := by
  have hb : 0 < base := lt_of_lt_of_le (by positivity) hl
  refine band_mono contiguous731624375 (by norm_num) ?_ (by unfold grid; positivity) ?_
  · exact (le_div_iff₀ hd).mpr (hl.trans (le_add_of_nonneg_right (Nat.cast_nonneg k)))
  · simp only [grid,Nat.cast_add,Nat.cast_one]
    exact (div_le_iff₀ hd).mpr (by linarith only [hu,show (k:ℝ) ≤ m by exact_mod_cast hk])

theorem bands_of_last731624375 (tail : Band (1170599/1600000) (37/50)) : ExternalBands where
  early := Thomson.EarlyJet.Kro.Joint.early
  noLocalizer := fun k hk => prefix_grid k hk (by norm_num) (by norm_num) (by norm_num)
  nearestCopy := fun k hk => prefix_grid k hk (by norm_num) (by norm_num) (by norm_num)
  annuli := band_mono contiguous731624375 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  registered := fun k hk => prefix_grid k hk (by norm_num) (by norm_num) (by norm_num)
  november := Thomson.PackedShell.Stencil.november
  bridge := Thomson.PackedShell.Stencil.bridge
  last := tail

end
end Thomson.DelaunayHandoff.RootCover
#print axioms Thomson.DelaunayHandoff.RootCover.inner731624375
#print axioms Thomson.DelaunayHandoff.RootCover.global_of_exterior731624375
#print axioms Thomson.DelaunayHandoff.RootCover.bands_of_last731624375
