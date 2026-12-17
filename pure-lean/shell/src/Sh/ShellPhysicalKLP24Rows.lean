import ShellPhysicalKLP24Panel
namespace Thomson.PackedShell.P24
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem boundedP : foldAnd (fitsCheck P) 21 = true := by decide +kernel
#time theorem boundedM : foldAnd (fitsCheck M) 21 = true := by decide +kernel
#time theorem row0 : foldAnd (fun i => trial (signed P M 0) i guard) 21 = true := by decide +kernel
#time theorem row1 : enclosed (signed P M 1) (decode panel1) = true := by decide +kernel
#time theorem row2 : foldAnd (fun i => trial (signed P M 2) i guard) 21 = true := by decide +kernel
#time theorem row3 : enclosed (signed P M 3) (decode panel3) = true := by decide +kernel
#time theorem row4 : enclosed (signed P M 4) (decode panel4) = true := by decide +kernel
#time theorem row5 : foldAnd (fun i => trial (signed P M 5) i guard) 21 = true := by decide +kernel
#time theorem row6 : enclosed (signed P M 6) (decode panel6) = true := by decide +kernel
#time theorem row7 : foldAnd (fun i => trial (signed P M 7) i guard) 21 = true := by decide +kernel
#time theorem row8 : foldAnd (fun i => trial (signed P M 8) i guard) 21 = true := by decide +kernel
#time theorem row9 : enclosed (signed P M 9) (decode panel9) = true := by decide +kernel
#time theorem row10 : foldAnd (fun i => trial (signed P M 10) i guard) 21 = true := by decide +kernel
#time theorem row11 : enclosed (signed P M 11) (decode panel11) = true := by decide +kernel
#time theorem row12 : enclosed (signed P M 12) (decode panel12) = true := by decide +kernel
#time theorem row13 : foldAnd (fun i => trial (signed P M 13) i guard) 21 = true := by decide +kernel
#time theorem row14 : enclosed (signed P M 14) (decode panel14) = true := by decide +kernel
#time theorem row15 : foldAnd (fun i => trial (signed P M 15) i guard) 21 = true := by decide +kernel
#print axioms row15
end Thomson.PackedShell.P24
