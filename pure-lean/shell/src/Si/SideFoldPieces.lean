import ShellPhysicalKLBank
namespace Thomson.PackedShell.SideFold

theorem append (f : Nat → Bool) (a n m : Nat)
    (h : foldAnd (fun j => f (a + j)) n = true)
    (k : foldAnd (fun j => f ((a+n) + j)) m = true) :
    foldAnd (fun j => f (a+j)) (n+m) = true := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [foldAnd, Bool.and_eq_true] at k
    rw [Nat.add_succ, foldAnd, Bool.and_eq_true]
    exact ⟨ih k.1, by rw [← Nat.add_assoc]; exact k.2⟩

theorem whole (f : Nat → Bool) (n : Nat)
    (h : foldAnd (fun j => f (0 + j)) n = true) : foldAnd f n = true := by
  simpa only [Nat.zero_add] using h

#print axioms append
#print axioms whole
end Thomson.PackedShell.SideFold
