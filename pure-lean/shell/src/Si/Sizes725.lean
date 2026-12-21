import Layout725
namespace Thomson.Label725
set_option maxRecDepth 32000
set_option maxHeartbeats 1000000
def sizes357 : List Nat := List.replicate 192 4 ++ List.replicate 110 5 ++ List.replicate 29 10 ++ List.replicate 11 20 ++ List.replicate 11 21 ++ List.replicate 4 29
theorem fits357 : 357 ∈ possible ∧ sizes357 = (layout 357).map arity := by decide +kernel
def sizes376 : List Nat := List.replicate 211 4 ++ List.replicate 110 5 ++ List.replicate 29 10 ++ List.replicate 11 20 ++ List.replicate 11 21 ++ List.replicate 4 29
theorem fits376 : 376 ∈ possible ∧ sizes376 = (layout 376).map arity := by decide +kernel
def sizes378 : List Nat := List.replicate 213 4 ++ List.replicate 110 5 ++ List.replicate 29 10 ++ List.replicate 11 20 ++ List.replicate 11 21 ++ List.replicate 4 29
theorem fits378 : 378 ∈ possible ∧ sizes378 = (layout 378).map arity := by decide +kernel
def sizes379 : List Nat := List.replicate 214 4 ++ List.replicate 110 5 ++ List.replicate 29 10 ++ List.replicate 11 20 ++ List.replicate 11 21 ++ List.replicate 4 29
theorem fits379 : 379 ∈ possible ∧ sizes379 = (layout 379).map arity := by decide +kernel
def sizes381 : List Nat := List.replicate 216 4 ++ List.replicate 110 5 ++ List.replicate 29 10 ++ List.replicate 11 20 ++ List.replicate 11 21 ++ List.replicate 4 29
theorem fits381 : 381 ∈ possible ∧ sizes381 = (layout 381).map arity := by decide +kernel
def sizes383 : List Nat := List.replicate 218 4 ++ List.replicate 110 5 ++ List.replicate 29 10 ++ List.replicate 11 20 ++ List.replicate 11 21 ++ List.replicate 4 29
theorem fits383 : 383 ∈ possible ∧ sizes383 = (layout 383).map arity := by decide +kernel
def sizes384 : List Nat := List.replicate 219 4 ++ List.replicate 110 5 ++ List.replicate 29 10 ++ List.replicate 11 20 ++ List.replicate 11 21 ++ List.replicate 4 29
theorem fits384 : 384 ∈ possible ∧ sizes384 = (layout 384).map arity := by decide +kernel
end Thomson.Label725
#print axioms Thomson.Label725.fits384
