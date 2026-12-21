set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace FeeBook
structure Piece where
  n : Nat
  data : Nat

def pieces : List Piece := [
⟨157,0x7ffffffffffffffffffffffff000000fc000000000000000000000000000000000000003fffffffffff7ffc0000000000000000000000000000000⟩,
⟨33,0x7ffffffffffffffffffffffff⟩,
⟨198,0x3ffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffff3ffffffff3fffffffffffffffffe7ffffffffffffffffffffcfc7fff93cffffff9ffffffffffffffffff⟩,
⟨28,0xfffffeff8ffffffffffff⟩,
⟨389,0x7fffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffcfffffffffffffe7ffffffefffffffffffffffffffffffffcfff93fffffffffffffffffffffcffffe7ffffffffffffffffffeffffffe7fffffffffffffffdfff3ff3ffe7ffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffeffffffffffffff9ffffffffffff⟩,
⟨721,0x7e7ffffffffe73ffffffcfffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffffffffffffd2ffffffffffffffffffff9ffffffe7ffffffffffffffffffffffffffffe97fffffffffffffffffffffffffffffffff3fffffffffffffffffffffffe7fffffff3ffffffffff9fffffffffff9fd2fffffffffffa5fffffffffffffa47ee7fffffff3fffcffffffffffe7ffcffff3fffffff9e7ffffe7fffffff3bffffffffffffffffff9e7fffffffffffcffcffffffffffffffcffffe7fff9fffffffffff9ffffffffffffffffffe97ff9df9fcfffffffffffffffffffe7fffffff3ffe7ffffffffffffffff3fffffffffcfffffffffffffffffffffffff⟩,
⟨828,0xfff3ffdf9fffffffffffffffffffc7ffffffdffffffff3fffbffd1ffffffff9ffffffffffffffffffffffffffffffffffffffffffffffff3bffffffff3ffffffffffffffffe7ffffffffffffffffffffff4b9fcf3ffffffffffa5fffffffffffe523fffffe7ffffffffffffffffe7fffffffffffffffffffffffffff9ffffffffffffffffffffffffffffffffffffffffffffffffe7fe974bf3fffffffffffdfffffffffffffffffffffffffffbffffe7fe7fffffffffffffffffffffffffff9fffffffffffcffffffffffffffffffffffffffffffffffffffffffffffff3fffcfffffffffffffffffffffffff3ffff7fffffffff7fffffff9ffffffffffffff7ffffffffffffffffffffffb9fffffffffffffffffffbfffffffff9ff9ffffffffffffff9ffffcfffffffffffffff9fffffffffffffff⟩,
⟨221,0x7fffffffffff9ffffffffffffffffffe7fffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffffff7fff3fffffffffcfffffbffffffffffffffffff9ffffffffffffffffffffffffffffff⟩,
⟨63,0x1cffffffffffff9fffffffffffffffff9fffffffffffffff⟩,
⟨183,0x1ffffffffe7fffffffffffffffffffffffffffffc7fffffffffffffffffffffffffffffffffe7ffffffffffffffffff7fbfffffffffffcffffffffffffffffffffffffffff⟩,
⟨21,0x7fffffffffffffff⟩,
⟨40,0xe000000000000000001fffffffffff⟩,
⟨17,0x1ffffffffffff⟩,
⟨16,0x3fffffffffff⟩,
⟨297,0x73ffffffffffffffffffffffffff1cffffffffffffffffff9ffffffffffffffffffffffffffffffff7ffffffffffff3ffffffffffffffffffffffffffff9fff3ff27ffffff9ffffffffffffffffffffffffffffffffffffffffffe7fff9ffffffffffffffffffe7ffffffffffdfffff⟩,
⟨57,0x7ffffffffffffffffffffffffffffffffffffffffff⟩,
⟨435,0x1ffffffffffffffffffffffffff3f9ffffffffffffffffffffff3fdfffffffffffff9fffffffffffcffffcffdffff3ffffffffe7ffffffffcffffffffffff7ffffffffffffffffffffffffffffffffffffffff3fdfffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7ffffff⟩,
⟨154,0x3ffffffffffffffffffffffffffffffffffffffffffffffffff8fffffffffffff3fffffffffffbffff7ffffffffffffffffffffffffffff7ffff⟩,
⟨35,0x1ffffffffffffffffffffffffff⟩,
⟨131,0x1f8000000000007fffffffffffffffdffffffffe00000000000000000000000000000000000000000000000000000000000⟩,
⟨53,0x7ffffffffffffff9ffffffffffffffffffffffff⟩,
⟨29,0x6fffffffffffffffffffff⟩,
⟨94,0x3ffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff⟩,
⟨95,0x1fffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffff⟩]

def book : List (Nat × Nat) := [(261692,262524), (262519,261765), (263498,260735), (264351,259894), (269401,253712)]
def code (c : Piece) (i : Nat) : Nat := (c.data / 8^i) % 8
def safe (v : Nat × Nat) : Bool := v.1 + v.2 + 1 < 524288

theorem record_count : (pieces.map Piece.n).sum = 4295 := by decide +kernel
theorem selector_bound (p : Piece) (i : Nat) : code p i < 8 :=
  Nat.mod_lt _ (by decide)
theorem book_size : book.length = 5 := by decide +kernel
theorem book_test : book.all safe = true := by decide +kernel

theorem valid (p : Piece) (i : Nat) (h : 3 ≤ code p i) :
    ∃ v, book[code p i - 3]? = some v ∧ v.1 + v.2 + 1 < 524288 := by
  have hh := selector_bound p i
  have hix : code p i - 3 < book.length := by rw [book_size]; omega
  refine ⟨book[code p i - 3], List.getElem?_eq_getElem hix, ?_⟩
  have ht := List.all_eq_true.mp book_test _ (List.getElem_mem hix)
  exact of_decide_eq_true ht

#print axioms record_count
#print axioms valid
end FeeBook
