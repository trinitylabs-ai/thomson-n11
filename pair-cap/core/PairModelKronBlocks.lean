import PairModelKronDense

namespace Thomson.Radix.Kron

def limit (s : Plan) (xs : List Crop) (out : Crop) : Prop :=
  s.a < s.w ∧ s.b < s.w ∧ s.n ≤ 13 ∧
  s.weight.all (fun t => decide (deg t.1 + 2*(s.n-1) ≤ 24)) = true ∧
  cropOk s.w s.b 25 out = true ∧
  mass s.weight * (xs.length * (budget s.n s.a)^2) + budget 25 s.b < 2^s.w
instance (s : Plan) (xs : List Crop) (out : Crop) : Decidable (limit s xs out) := by
  unfold limit;infer_instance
def portion (s : Plan) (xs : List Crop) (c d : Crop) : Prop :=
  xs.all (cropOk s.w s.a s.n) = true ∧
  crop s.w s.b 25 c + code (2^s.w) s.weight * squares s.w s.a s.n xs = crop s.w s.b 25 d
instance (s : Plan) (xs : List Crop) (c d : Crop) : Decidable (portion s xs c d) := by
  unfold portion;infer_instance

/-- The intermediate slices are equality witnesses in ℤ. Their degree
and magnitude need never be trusted, as only the final slice is decoded. -/
inductive Chunks (s : Plan) : List Crop → Crop → Prop where
  | start : Chunks s [] []
  | add {xs ys : List Crop} {c d : Crop} :
      Chunks s xs c → portion s ys c d → Chunks s (xs ++ ys) d
theorem squares_append (w a n : Nat) (xs ys : List Crop) :
    squares w a n (xs++ys) = squares w a n xs + squares w a n ys := by
  induction xs with
  | nil => simp [squares]
  | cons x xs ih => rw [List.cons_append,squares,squares,ih,Int.add_assoc]

theorem Chunks.running {s : Plan} {xs : List Crop} {c : Crop} (h : Chunks s xs c) :
    xs.all (cropOk s.w s.a s.n) = true ∧
    code (2^s.w) s.weight * squares s.w s.a s.n xs = crop s.w s.b 25 c := by
  induction h with
  | start => simp [squares,crop]
  | add _ h ih =>
    rw [List.all_append,Bool.and_eq_true,squares_append,Int.mul_add,ih.2]
    exact ⟨⟨ih.1,h.1⟩,h.2⟩

theorem Chunks.proved {s : Plan} {xs : List Crop} {c : Crop}
    (h : Chunks s xs c) (hl : limit s xs c) : Checked s xs c := by
  obtain ⟨ha,hb,hn,hg,hv,hm⟩ := hl
  exact ⟨ha,hb,hn,hg,h.running.1,hv,hm,h.running.2⟩

end Thomson.Radix.Kron
#print axioms Thomson.Radix.Kron.Chunks.proved
