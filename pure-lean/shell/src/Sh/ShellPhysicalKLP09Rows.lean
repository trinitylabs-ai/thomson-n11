import ShellPhysicalKLP09
namespace Thomson.PackedShell.P09
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 50000000
#time theorem boundedP : foldAnd (fitsCheck P) 21 = true := by decide +kernel
#time theorem boundedM : foldAnd (fitsCheck M) 21 = true := by decide +kernel
#time theorem row0 : foldAnd (fun i => trial (signed P M 0) i guard) 21 = true := by decide +kernel
#time theorem row1 : foldAnd (fun i => trial (signed P M 1) i guard) 21 = true := by decide +kernel
#time theorem row2 : foldAnd (fun i => trial (signed P M 2) i guard) 21 = true := by decide +kernel
#time theorem row3 : foldAnd (fun i => trial (signed P M 3) i guard) 21 = true := by decide +kernel
#time theorem row4 : foldAnd (fun i => trial (signed P M 4) i guard) 21 = true := by decide +kernel
#time theorem row5 : foldAnd (fun i => trial (signed P M 5) i guard) 21 = true := by decide +kernel
#time theorem row6 : foldAnd (fun i => trial (signed P M 6) i guard) 21 = true := by decide +kernel
#time theorem row7 : foldAnd (fun i => trial (signed P M 7) i guard) 21 = true := by decide +kernel
#time theorem row8 : foldAnd (fun i => trial (signed P M 8) i guard) 21 = true := by decide +kernel
#time theorem row9 : foldAnd (fun i => trial (signed P M 9) i guard) 21 = true := by decide +kernel
#time theorem row10 : foldAnd (fun i => trial (signed P M 10) i guard) 21 = true := by decide +kernel
#time theorem row11 : foldAnd (fun i => trial (signed P M 11) i guard) 21 = true := by decide +kernel
#time theorem row12 : foldAnd (fun i => trial (signed P M 12) i guard) 21 = true := by decide +kernel
#time theorem row13 : foldAnd (fun i => trial (signed P M 13) i guard) 21 = true := by decide +kernel
#time theorem row14 : foldAnd (fun i => trial (signed P M 14) i guard) 21 = true := by decide +kernel
#print axioms row14
end Thomson.PackedShell.P09
