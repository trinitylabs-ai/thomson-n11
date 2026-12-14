import Deg78.Angle78
import Deg78.D8_5

namespace Thomson.Exact8S
open Thomson.Recip

def RD : RecipData where
  c := mkRat 3863372160030607 34359738368000000
  r := mkRat 15615094801311857 34359738368000000
  slo := mkRat 1023316363913 1099511627776
  shi := mkRat 1801334395225 1099511627776
  ch := [mkRat 872949189281 1099511627776, mkRat 242815105445 1099511627776, mkRat 50326192727 1099511627776, mkRat 11570667555 1099511627776, mkRat 1395711887 549755813888, mkRat 692442597 1099511627776]
  Es := [mkRat 78958449961735 281474976710656, mkRat 4199430201787 70368744177664, mkRat 1957101292765 140737488355328, mkRat 59506795585 17592186044416, mkRat 237503528611 281474976710656, mkRat 30119023257 140737488355328]
  cells := [([(mkRat 11298603036553 8796093022208, mkRat 3112072125249 8796093022208)], [(mkRat 11298603036553 8796093022208, mkRat 3112072125249 8796093022208)]), ([(mkRat 35858195770465 35184372088832, mkRat 3112072125249 35184372088832), (mkRat 42082340020963 35184372088832, mkRat 3112072125249 35184372088832), (mkRat 48306484271461 35184372088832, mkRat 3112072125249 35184372088832), (mkRat 54530628521959 35184372088832, mkRat 3112072125249 35184372088832)], [(mkRat 1050988028772161 1125899906842624, mkRat 3112072125249 1125899906842624), (mkRat 1057212173022659 1125899906842624, mkRat 3112072125249 1125899906842624), (mkRat 533274194699203 562949953421312, mkRat 3112072125249 562949953421312), (mkRat 271305205537475 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 140320710956611 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 74828463666179 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 42082340020963 35184372088832, mkRat 3112072125249 35184372088832), (mkRat 25709278198355 17592186044416, mkRat 3112072125249 17592186044416)]), ([(mkRat 68604319415681 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 146544855207109 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 152768999457607 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 81052607916677 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 87276752167175 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 48306484271461 35184372088832, mkRat 3112072125249 35184372088832), (mkRat 54530628521959 35184372088832, mkRat 3112072125249 35184372088832)], [(mkRat 527050050448705 562949953421312, mkRat 3112072125249 562949953421312), (mkRat 533274194699203 562949953421312, mkRat 3112072125249 562949953421312), (mkRat 271305205537475 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 140320710956611 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 74828463666179 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 42082340020963 35184372088832, mkRat 3112072125249 35184372088832), (mkRat 48306484271461 35184372088832, mkRat 3112072125249 35184372088832), (mkRat 105949184918669 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 112173329169167 70368744177664, mkRat 3112072125249 70368744177664)]), ([(mkRat 134096566706113 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 140320710956611 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 146544855207109 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 152768999457607 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 42082340020963 35184372088832, mkRat 3112072125249 35184372088832), (mkRat 48306484271461 35184372088832, mkRat 3112072125249 35184372088832), (mkRat 105949184918669 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 221234586213085 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 227458730463583 140737488355328, mkRat 3112072125249 140737488355328)], [(mkRat 527050050448705 562949953421312, mkRat 3112072125249 562949953421312), (mkRat 533274194699203 562949953421312, mkRat 3112072125249 562949953421312), (mkRat 271305205537475 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 140320710956611 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 74828463666179 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 81052607916677 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 87276752167175 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 93500896417673 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 99725040668171 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 54530628521959 35184372088832, mkRat 3112072125249 35184372088832)]), ([(mkRat 265081061286977 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 271305205537475 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 277529349787973 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 283753494038471 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 289977638288969 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 296201782539467 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 152768999457607 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 42082340020963 35184372088832, mkRat 3112072125249 35184372088832), (mkRat 93500896417673 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 99725040668171 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 105949184918669 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 112173329169167 70368744177664, mkRat 3112072125249 70368744177664)], [(mkRat 265081061286977 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 271305205537475 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 140320710956611 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 74828463666179 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 158993143708105 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 165217287958603 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 171441432209101 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 177665576459599 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 48306484271461 35184372088832, mkRat 3112072125249 35184372088832), (mkRat 105949184918669 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 221234586213085 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 451805388801917 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 458029533052415 281474976710656, mkRat 3112072125249 281474976710656)]), ([(mkRat 265081061286977 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 539498338949701 562949953421312, mkRat 3112072125249 562949953421312), (mkRat 545722483200199 562949953421312, mkRat 3112072125249 562949953421312), (mkRat 551946627450697 562949953421312, mkRat 3112072125249 562949953421312), (mkRat 558170771701195 562949953421312, mkRat 3112072125249 562949953421312), (mkRat 283753494038471 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 74828463666179 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 81052607916677 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 87276752167175 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 183889720710097 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 190113864960595 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 99725040668171 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 105949184918669 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 221234586213085 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 451805388801917 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 458029533052415 281474976710656, mkRat 3112072125249 281474976710656)], [(mkRat 265081061286977 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 271305205537475 281474976710656, mkRat 3112072125249 281474976710656), (mkRat 140320710956611 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 146544855207109 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 152768999457607 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 158993143708105 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 165217287958603 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 87276752167175 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 93500896417673 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 99725040668171 70368744177664, mkRat 3112072125249 70368744177664), (mkRat 208786297712089 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 215010441962587 140737488355328, mkRat 3112072125249 140737488355328), (mkRat 112173329169167 70368744177664, mkRat 3112072125249 70368744177664)])]
  G := mkRat 9013217 8388608
  A := mkRat 19335412652976241 8589934592000000

theorem RD_base : RD.baseOK = true := by decide +kernel
theorem RD_one : RD.oneAll 5 = true := by decide +kernel

end Thomson.Exact8S

/-! # Degree 8 excluded (Claude, 2026-12-11)

Assembly: link cycle and outside sites of a degree-8 vertex (`exists_star8`), physical mesh facts
(`physical_of_mesh`), dot ranges (faces, caps, nonneighbor bound), face-height rows, the angle row from
`angle_row8_final`, the convex-turn rows (`turn_of_star`: `turn_geom`, opposite sides from the cone
uniqueness of `physical`, and the reciprocal-product certificate `RD`), the semantic dual certificate (`main8e`)
and the energy identity (`energy_star`). -/

namespace Thomson.Exact8S
open Thomson.DelaunayHandoff ThreePhysicalGraphs BoundaryRegistration CatalogDegreeTable SphereTriang
open Thomson.StarInst Thomson.StarBridge Thomson.Sem

theorem lo_ok : ∀ g < 8, (sc.cst g).1 - (sc.cst g).2.1 ≤ (if g = 0 ∨ g = 2 then -2258 / 10000 else -1) := by
  decide +kernel
theorem hi_ok : ∀ g < 8, (if g = 1 then 2 * (283449 / 500000) - 1 else 283449 / 500000) ≤ (sc.cst g).1 + (sc.cst g).2.1 := by
  decide +kernel
theorem c2_okQ : c2 ≤ (6222 / 10000) ^ 2 := by decide +kernel
theorem c2_ok : (c2 : ℝ) ≤ (6222 / 10000) ^ 2 := by
  have h := (Rat.cast_le (K := ℝ)).mpr c2_okQ
  push_cast at h
  linarith

theorem RD_c0 : (sc.cst 0).1 = RD.c := by decide +kernel
theorem RD_r0 : (sc.cst 0).2.1 = RD.r := by decide +kernel
theorem RD_c2 : (sc.cst 2).1 = RD.c := by decide +kernel
theorem RD_r2 : (sc.cst 2).2.1 = RD.r := by decide +kernel
theorem RD_M : RD.c + RD.r < 1 := by decide +kernel
theorem RD_L : -1 < RD.c - RD.r := by decide +kernel
theorem RD_rows : ∀ i < cvxD.length, RD.rowOK (i + 1) (cvxD.getD i ([], 0)) = true := by decide +kernel
theorem RD_oneL : RD.oneAll cvxD.length = true := by rw [show cvxD.length = 5 from rfl]; exact RD_one

/-- The certificate polynomial of `angle_row8_final` is the halved symmetric form of the angle terms. -/
theorem P8_eq : Thomson.AngleCert.P8 = angT.flatMap (fun t =>
    [(⟨t.2.2.2 / 2, t.1, t.2.2.1, t.2.1, t.2.2.1, t.2.2.1, 0⟩ : Thomson.AngleCert.Mono),
     ⟨t.2.2.2 / 2, t.2.1, t.2.2.1, t.1, t.2.2.1, t.2.2.1, 0⟩]) := by decide +kernel

/-- The angle polynomial in dot form. -/
noncomputable def angV (u v t : ℝ) : ℝ :=
  (angT.map (fun t' => (t'.2.2.2 : ℝ) * ((u ^ t'.1 * v ^ t'.2.1 + u ^ t'.2.1 * v ^ t'.1) / 2 *
    (t - u * v) ^ t'.2.2.1))).sum

theorem pev_eq (u v t : ℝ) : Thomson.AngleRows.pev Thomson.AngleCert.P8 u v t = angV u v t := by
  rw [P8_eq]
  unfold Thomson.AngleRows.pev angV
  rw [List.map_flatMap, sum_flatMap']
  apply sum_map_congr; intro t' _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

theorem angV_symm (u v t : ℝ) : angV u v t = angV v u t := by
  unfold angV; apply sum_map_congr; intro t' _; ring

/-- The convex-turn rows for a star (the one hypothesis not yet proved). -/
def TurnCond8 (s : Star8) : Prop :=
  ∀ i < cvxD.length, ∀ m ∈ List.range 8,
    0 ≤ turnV sc s (cvxD.getD i ([], 0)) (s.cy m) (s.cy (m + 1)) +
      turnV sc s (cvxD.getD i ([], 0)) (s.cy m) (s.cy (m + 8 - 1))

set_option maxHeartbeats 4000000 in
/-- **No vertex of degree 8**, for every physical triangulated configuration with energy at most `U`. -/
theorem no_degree_eight {p : Configuration 11} (hs : OnUnitSphere p) (hn : NoCollisions p)
    {fs : List Face} (hm : BoundaryMesh p fs) (ht : Triangulates p fs)
    (hcap : ∀ i j : Fin 11, i < j → Thomson.dot (p i) (p j) ≤ 5667263 / 10000000)
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (hR : r < 103 / 2)
    (hE : Thomson.energy p ≤ 40596450508190617 / 1000000000000000)
    (v : Fin 11) :
    (neighbors fs v).card ≠ 8 := by
  intro h8
  obtain ⟨c, o, hst⟩ := exists_star8 ht v h8
  have hphys := physical_of_mesh hm hs hn hcap hr hR.le
  have hcapM : ∀ j k : Fin 11, j ≠ k → Thomson.dot (p j) (p k) ≤ 283449 / 500000 := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · linarith [hcap j k h]
    · have := hcap k j h
      have e : Thomson.dot (p j) (p k) = Thomson.dot (p k) (p j) := by
        simp only [Thomson.dot, Fin.sum_univ_three]; ring
      linarith
  have hσ : ∀ (n : Fin 3 → ℝ) (s : ℝ), Thomson.dot n n = 1 → (∀ k, Thomson.dot n (p k) ≤ s) → 6222 / 10000 ≤ s :=
    fun n s hn hup => le_trans (Thomson.Degree9Const.cos_radius_ge hr.1 hR) (Thomson.DegreeHigh.height_ge hr hn hup)
  have hsup : ∀ g ∈ fs, support p g := hm.supports
  have hnn : ∀ j, dot3 (p v) (p (o j)) ≤ 2 * (283449 / 500000) - 1 := fun j =>
    nonneighbor_dot hphys (283449 / 500000) (by norm_num) (by norm_num) hcapM v (o j) (fun h => hst.ov j h.symm)
      (hst.nonnb j)
  -- the angle row
  have hcorner : ∀ g ∈ fs, g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.1 ≠ g.2.2 := fun g hg =>
    Thomson.Degree9.corners_of_card3 (ht.2.all_triangles _ ((mem_F fs _).mpr ⟨g, hg, rfl⟩))
  have hoth : ∀ g ∈ fs, v ∈ faceToFinset g → faceToFinset g = {v, (Thomson.Sectors.others g v).1, (Thomson.Sectors.others g v).2} ∧
      (Thomson.Sectors.others g v).1 ≠ v ∧ (Thomson.Sectors.others g v).2 ≠ v := by
    intro g hg hvg
    have hvg' : g.1 = v ∨ g.2.1 = v ∨ g.2.2 = v := by
      simp only [faceToFinset, Finset.mem_insert, Finset.mem_singleton] at hvg; tauto
    have hrot := Thomson.Sectors.rot_others g v hvg'
    obtain ⟨d1, d2, _⟩ := Thomson.Sectors.rot_distinct hrot (hcorner g hg)
    refine ⟨?_, fun h => d1 h.symm, fun h => d2 h.symm⟩
    ext x
    rw [Thomson.Degree9.rot_mem hrot x]
    simp
  have hH : ∀ a b : Fin 11,
      Thomson.AngleRows.pev Thomson.AngleCert.P8 (Thomson.dot (p v) (p a)) (Thomson.dot (p v) (p b)) (Thomson.dot (p a) (p b)) =
      Thomson.AngleRows.pev Thomson.AngleCert.P8 (Thomson.dot (p v) (p b)) (Thomson.dot (p v) (p a)) (Thomson.dot (p b) (p a)) := by
    intro a b
    rw [pev_eq, pev_eq, angV_symm]
    congr 1
    simp only [Thomson.dot, Fin.sum_univ_three]; ring
  obtain ⟨hfs, hcard⟩ := facesum_link ht hst (fun g => Thomson.Sectors.others g v) hoth
    (fun a b => Thomson.AngleRows.pev Thomson.AngleCert.P8 (Thomson.dot (p v) (p a)) (Thomson.dot (p v) (p b))
      (Thomson.dot (p a) (p b))) hH
  have hrow := Thomson.AngleRows.angle_row8_final hs hm ht hcapM hr hR v
  have hrow' : ∑ g ∈ (fs.filter (fun g => CatalogDegreeTable.hasVertex g v)).toFinset,
      Thomson.AngleRows.pev Thomson.AngleCert.P8 (Thomson.dot (p v) (p (Thomson.Sectors.others g v).1))
        (Thomson.dot (p v) (p (Thomson.Sectors.others g v).2))
        (Thomson.dot (p (Thomson.Sectors.others g v).1) (p (Thomson.Sectors.others g v).2)) ≤
      2 * Real.pi + (((fs.filter (fun g => CatalogDegreeTable.hasVertex g v)).toFinset.card : ℕ) : ℝ) * (2099 / 100000) :=
    hrow
  rw [hfs, hcard] at hrow'
  have hang : avg ((starOf p v c o).samp 2) (angF (starOf p v c o) angT) ≤ angK := by
    have hΦ : ∀ a b, angF (starOf p v c o) angT (a, b) = angF (starOf p v c o) angT (b, a) := by
      intro a b
      unfold angF
      apply sum_map_congr; intro t' _
      simp only
      rw [dot3_comm b a]; ring
    rw [avg_link _ hΦ]
    have hk : ∀ k : Fin 8, angF (starOf p v c o) angT (p (c k), p (c (k + 1))) =
        Thomson.AngleRows.pev Thomson.AngleCert.P8 (Thomson.dot (p v) (p (c k))) (Thomson.dot (p v) (p (c (k + 1))))
          (Thomson.dot (p (c k)) (p (c (k + 1)))) := by
      intro k
      rw [pev_eq]
      rfl
    simp only [hk]
    have hpi := Thomson.Degree9Const.pi_hi
    have hK : (angK : ℝ) = 2 * (3141593 / 1000000) / 8 + 2099 / 100000 := by
      unfold angK; norm_num
    rw [hK]
    push_cast at hrow'
    linarith
  have hturnS := turn_of_star hs hsup hσ hphys.2.2.2.2.1 hcapM hnn hst sc lo_ok hi_ok RD cvxD RD_base RD_oneL
    RD_rows RD_c0 RD_r0 RD_c2 RD_r2 RD_M RD_L
  have hgeo := geo8_of_star hs hsup hσ hcapM hnn hst sc lo_ok hi_ok c2 c2_ok cvxD angT angK hturnS hang
  have hb := main8e (starOf p v c o) hgeo
  rw [← energy_star hs hst, claim_eq, Rat.mkRat_eq_div] at hb
  push_cast at hb
  linarith

end Thomson.Exact8S

#print axioms Thomson.Exact8S.no_degree_eight
