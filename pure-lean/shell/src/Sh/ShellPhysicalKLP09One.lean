import ShellPhysicalKLP09
namespace Thomson.PackedShell.P09
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
#time theorem batch21 :
    foldAnd (fun i => trial (signed P M 15) i guard) 21 = true := by decide +kernel
#print axioms batch21
end Thomson.PackedShell.P09
