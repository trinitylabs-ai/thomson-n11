import ShellPhysicalPoseInt
namespace Thomson.Frame33.PoseData
set_option maxHeartbeats 0
set_option maxRecDepth 32000

/-- The actual rational center used in the chart has max dot below 0.522.
Only the center entries are used. -/
theorem center_cap :
    ∀ i j : Fin 11, i ≠ j →
    (Norm.total fun k => ((pose 0).w i).c k * ((pose 0).w j).c k) * 1000 ≤
      522 * (((pose 0).w i).m * ((pose 0).w j).m) := by decide +kernel
end Thomson.Frame33.PoseData
#print axioms Thomson.Frame33.PoseData.center_cap
