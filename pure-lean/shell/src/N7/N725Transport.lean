import N725Fast
import Grid
import FullGrid
import Fast15
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000
set_option Elab.async false
namespace N725Transport
theorem abs725 (x : Int) : N725Fast.ab x = |x| := Int.natCast_natAbs x

theorem dotGrid (n : Nat) (a b : List Int) :
    N725Fast.Grid.dot n a b = FastGrid.dot n a b := by
  induction n generalizing a b with
  | zero => simp [N725Fast.Grid.dot,FastGrid.dot]
  | succ n ih => cases a <;> cases b <;> simp [N725Fast.Grid.dot,FastGrid.dot,ih]
theorem readGrid : N725Fast.Grid.read = Grid.read := by rfl
theorem factorGrid : N725Fast.Grid.factors = FastGrid.factors := by rfl
theorem feeGrid (r i j : Nat) : N725Fast.Grid.fee r i j = FastGrid.fee r i j := by
  simp only [N725Fast.Grid.fee,FastGrid.fee,abs725,dotGrid,readGrid,factorGrid]
  <;> rfl
theorem applyGrid (r : Nat) : N725Fast.Grid.check r = FastGrid.check r := by
  have hs : N725Fast.Grid.ordered = FastGrid.ordered := by
    funext l i j
    simp only [N725Fast.Grid.ordered,FastGrid.ordered,feeGrid]
  simp only [N725Fast.Grid.check,FastGrid.check,hs]
  <;> rfl
theorem giveGrid (xs : List Nat) (h : xs.all N725Fast.Grid.check = true) :
    ∀ r ∈ xs, Grid.Good r := by
  rw [show N725Fast.Grid.check = FastGrid.check from funext applyGrid] at h
  exact FastGrid.bundle _ h
#print axioms giveGrid

theorem dotWindow (n : Nat) (a b : List Int) :
    N725Fast.Window.dot n a b = Fast15.dot n a b := by
  induction n generalizing a b with
  | zero => simp [N725Fast.Window.dot,Fast15.dot]
  | succ n ih => cases a <;> cases b <;> simp [N725Fast.Window.dot,Fast15.dot,ih]
theorem readWindow : N725Fast.Window.read = Window.read := by rfl
theorem factorWindow : N725Fast.Window.factors = Fast15.factors := by rfl
theorem feeWindow (r i j : Nat) : N725Fast.Window.fee r i j = Fast15.fee r i j := by
  simp only [N725Fast.Window.fee,Fast15.fee,abs725,dotWindow,readWindow,factorWindow]
  <;> rfl
theorem applyWindow (r : Nat) : N725Fast.Window.check r = Fast15.check r := by
  have hs : N725Fast.Window.ordered = Fast15.ordered := by
    funext l i j
    simp only [N725Fast.Window.ordered,Fast15.ordered,feeWindow]
  simp only [N725Fast.Window.check,Fast15.check,hs]
  <;> rfl
theorem giveWindow (xs : List Nat) (h : xs.all N725Fast.Window.check = true) :
    ∀ r ∈ xs, Window.Good r := by
  rw [show N725Fast.Window.check = Fast15.check from funext applyWindow] at h
  exact Fast15.bundle _ h
#print axioms giveWindow

theorem dotFullGrid (n : Nat) (a b : List Int) :
    N725Fast.FullGrid.dot n a b = FastFullGrid.dot n a b := by
  induction n generalizing a b with
  | zero => simp [N725Fast.FullGrid.dot,FastFullGrid.dot]
  | succ n ih => cases a <;> cases b <;> simp [N725Fast.FullGrid.dot,FastFullGrid.dot,ih]
theorem readFullGrid : N725Fast.FullGrid.read = FullGrid.read := by rfl
theorem factorFullGrid : N725Fast.FullGrid.factors = FastFullGrid.factors := by rfl
theorem feeFullGrid (r i j : Nat) : N725Fast.FullGrid.fee r i j = FastFullGrid.fee r i j := by
  simp only [N725Fast.FullGrid.fee,FastFullGrid.fee,abs725,dotFullGrid,readFullGrid,factorFullGrid]
  <;> rfl
theorem applyFullGrid (r : Nat) : N725Fast.FullGrid.check r = FastFullGrid.check r := by
  have hs : N725Fast.FullGrid.ordered = FastFullGrid.ordered := by
    funext l i j
    simp only [N725Fast.FullGrid.ordered,FastFullGrid.ordered,feeFullGrid]
  simp only [N725Fast.FullGrid.check,FastFullGrid.check,hs]
  <;> rfl
theorem giveFullGrid (xs : List Nat) (h : xs.all N725Fast.FullGrid.check = true) :
    ∀ r ∈ xs, FullGrid.Good r := by
  rw [show N725Fast.FullGrid.check = FastFullGrid.check from funext applyFullGrid] at h
  exact FastFullGrid.bundle _ h
#print axioms giveFullGrid
end N725Transport
