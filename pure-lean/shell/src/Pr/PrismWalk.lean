import PrismBook
namespace Thomson.Prism.Route
def chunk (lo k : Nat) (s : Acc) (n : Nat) :=
  (List.range n).all (fun j => walk frozen k (j+lo) (add frozen s (j+lo)))

theorem zero (lo k : Nat) (s : Acc) : chunk lo k s 0 = true := rfl
theorem more {lo k : Nat} {s : Acc} {n : Nat}
    (h : chunk lo k s n = true)
    (p : walk frozen k (n+lo) (add frozen s (n+lo)) = true) :
    chunk lo k s (n+1) = true := by
  unfold chunk at *
  rw [List.range_succ,List.all_append,h]
  simp [p]

theorem done {lo k : Nat} {s : Acc} (h : chunk lo k s (20-lo) = true) :
    walk frozen (k+1) lo s = true := h

end Thomson.Prism.Route
