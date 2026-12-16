import FoldKernel
namespace Thomson.CapFast.Fold.B168
open Thomson.CapFast.Fold
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
open W05Span
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

abbrev Chunk := ℤ × Part
def entries (b : SpecBlk) (ij : IJ) :=
  (b.sp.parts ij.1 ij.2).map fun p => (z b ij.1 ij.2, p)
def chunks (b : SpecBlk) := (indices b.n).flatMap (entries b)
def contrib (e : Env) (c : ℕ) (x : Chunk) : ℚ :=
  x.1 * x.2.c * lsumQ (fun k => coeffQ (mom3 e.s e.nt x.2.g k) c) (partE e.W x.2)

def agreed (g w : ℕ) (x : Chunk) : Bool :=
  x.2.g == g && x.2.w == w && (scaleQ 168 x.2.c).isSome
def piece (x : Chunk) : CS3Z :=
  mul3Z [(x.2.k1, x.1 * ((scaleQ 168 x.2.c).getD 0))] [(x.2.k2, 1)]
def collect (xs : List Chunk) := mergeAll3Z 14 (xs.map piece)
theorem piece_ok {g w : ℕ} {x : Chunk} (e : Env) (c : ℕ) (h : agreed g w x = true) :
    lsum3Z (funW e.W w (fun k => coeffQ (mom3 e.s e.nt g k) c)) (piece x)
    = contrib e c x * 168 * 64 := by
  simp only [agreed,Bool.and_eq_true,beq_iff_eq] at h
  cases ha : scaleQ 168 x.2.c with
  | none => simp [ha] at h
  | some a =>
    have hx := scaleQ_sound ha
    let q : Part := ⟨1,g,x.2.k1,x.2.k2,w⟩
    have hp := atom_ok (p:=q) (g:=g) (x.1*a) e.W
      (fun k => coeffQ (mom3 e.s e.nt g k) c) (w:=w) (by simp [test,q])
    simp only [atom, q, Rat.num_one, mul_one, Int.cast_mul, hx, Int.cast_ofNat] at hp
    simp only [piece,ha,Option.getD_some,contrib,partE,h.1.1,h.1.2]
    unfold partE at hp
    rw [hp]
    ring

theorem collect_ok {xs : List Chunk} {g w : ℕ} {e : Env} {r : RowZ}
    (he : OK e) (hm : xs.all (agreed g w) = true)
    (h : finishPoly e g w (collect xs) = some r) (col : ℕ) :
    (coeffZ r col : ℚ) = (xs.map (contrib e col)).sum * (fac e : ℚ) * e.d * 168 := by
  unfold finishPoly at h
  have hw_lt : w < e.W.length := by
    by_contra! hw
    rw [he.ho w hw] at h
    contradiction
  obtain ⟨wz,sw,hwz,hsw,_,hws⟩ := he.hw w hw_lt
  rw [hwz,hsw] at h
  dsimp only at h
  split at h
  · rename_i hd
    have ht : (128 * e.u * sw) * (e.d / (128 * e.u * sw)) = e.d :=
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (beq_iff_eq.mp hd))
    obtain ⟨row,hr,rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := evalOp3Z_sound he.hch he.hut g (mul3Z (collect xs) wz) [] row hr col
    simp only [List.map_nil, List.sum_nil, Int.cast_zero, zero_add] at ho
    let f := fun k => coeffQ (mom3 e.s e.nt g k) col
    have hv : lsum3Z f (mul3Z (collect xs) wz) =
        lsum3Z (funW e.W w f) (collect xs) * (sw : ℚ) := by
      rw [lsum3Z_mul3Z]
      unfold lsum3Z
      rw [← sum_map_mul_rQ]
      apply congrArg List.sum
      apply List.map_congr_left
      intro v _
      change (v.2 : ℚ) * lsum3Z (fun k => ((pr3Keys v.1 k).map f).sum) wz = _
      rw [hws, ← mul_assoc]
      rfl
    have hv' : lsum3Z (funW e.W w f) (collect xs) = (xs.map (contrib e col)).sum * 168 * 64 := by
      rw [collect,lsum3Z_mergeAll3Z,List.map_map,← sum_map_mul_rQ,← sum_map_mul_rQ]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      exact piece_ok e col (List.all_eq_true.mp hm x hx)
    change (coeffZ row col : ℚ) = lsum3Z f (mul3Z (collect xs) wz) * _ at ho
    rw [hv,hv'] at ho
    have ht' := congrArg (fun z : ℤ => (z : ℚ)) ht
    dsimp only at ht'
    push_cast at ht'
    rw [coeffZ_scaleRowZ,Int.cast_mul,ho]
    push_cast
    linear_combination 168 * (xs.map (contrib e col)).sum * (fac e : ℚ) * ht'
  · contradiction
def picked (g w : ℕ) (xs : List Chunk) := xs.filter (agreed g w)
def other (g w : ℕ) (xs : List Chunk) := xs.filter (fun x => !(agreed g w x))

theorem part_add (g w : ℕ) (xs : List Chunk) (v : Chunk → ℚ) :
    ((picked g w xs).map v).sum + ((other g w xs).map v).sum = (xs.map v).sum := by
  induction xs with
  | nil => simp [picked,other]
  | cons x xs ih =>
    unfold picked other at *
    cases ha : agreed g w x <;> simp [ha] <;> linear_combination ih

def blocks (e : Env) (xs : List Chunk) : List (ℕ × ℕ) → Option (List RowZ)
  | [] => if xs.isEmpty then some [] else none
  | (g,w)::js => do
    let r ← finishPoly e g w (collect (picked g w xs))
    let rest ← blocks e (other g w xs) js
    return r :: rest

theorem blocks_ok {e : Env} {xs : List Chunk} {js : List (ℕ × ℕ)} {rs : List RowZ}
    (he : OK e) (h : blocks e xs js = some rs) (c : ℕ) :
    (val rs c : ℚ) = (xs.map (contrib e c)).sum * (fac e : ℚ) * e.d * 168 := by
  induction js generalizing xs rs with
  | nil =>
    cases xs <;> simp [blocks] at h
    subst rs
    simp [val]
  | cons gw js ih =>
    rcases gw with ⟨g,w⟩
    rw [blocks] at h
    cases hr : finishPoly e g w (collect (picked g w xs)) with
    | none => simp [hr] at h
    | some r =>
      cases hs : blocks e (other g w xs) js with
      | none => simp [hr,hs] at h
      | some s =>
        simp [hr,hs] at h
        subst rs
        have hp : (picked g w xs).all (agreed g w) = true := by
          exact List.all_eq_true.mpr fun x hx => (List.mem_filter.mp hx).2
        change ((coeffZ r c + val s c : ℤ) : ℚ) = _
        rw [Int.cast_add,collect_ok he hp hr,ih hs,← part_add g w xs]
        ring

theorem entries_ok (b : SpecBlk) (e : Env) (c : ℕ) (ij : IJ) :
    ((entries b ij).map (contrib e c)).sum =
      z b ij.1 ij.2 * coeffQ (entryRow (mom3 e.s e.nt) e.W (b.sp.parts ij.1 ij.2)) c := by
  rw [entries,List.map_map,entryRow,coeffQ_nrmR,coeffQ_rlin,List.map_map,← sum_map_mul_lQ]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  dsimp only [Function.comp_apply,contrib]
  rw [coeffQ_eq_lsumQ,lsumQ_opR]
  simp_rw [coeffQ_eq_lsumQ]
  unfold lsumQ
  ring

theorem blocked {e : Env} {b : SpecBlk} {js : List (ℕ × ℕ)} {r : RowZ}
    (hshape : b.L.length = b.n ∧ ∀ row ∈ b.L, row.length = b.n)
    (h : (blocks e (chunks b) js).map (mergeAllZ 20) = some (scaleRowZ 168 r)) :
    ticket e [b] [r] := by
  intro he hk
  constructor
  · intro x hx
    simp only [mkSpecPBs,List.map_cons,List.map_nil,List.mem_singleton] at hx
    subst x
    unfold shapeOK
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    exact ⟨hshape.2,hshape.1⟩
  · intro c
    obtain ⟨rs,hr,hm⟩ := Option.map_eq_some_iff.mp h
    have hv := blocks_ok he hr c
    rw [← val_merge,hm] at hv
    have hs : ((chunks b).map (contrib e c)).sum * (fac e : ℚ) =
        coeffQ (blkRow (mkPB (mom3 e.s e.nt) e.W b.n b.L b.sp)) c * (e.w : ℚ) := by
      rw [chunks,List.map_flatMap,sum_flatMap_Q,← sum_map_mul_rQ,
          coeffQ_blkRow_mkPB he.sc e.nt e.W b.n b.L b.sp (hk b (by simp)) c]
      have hi : ((indices b.n).map (form e b c)).sum =
          ((List.range b.n).flatMap fun j => (List.range (j + 1)).map fun i =>
             zq (mkPB (mom3 e.s e.nt) e.W b.n b.L b.sp) i j *
             coeffQ (entryRow (mom3 e.s e.nt) e.W (b.sp.parts i j)) c).sum := by
        rw [indices,List.map_flatMap]
        simp only [List.map_map, Function.comp_def,form]
      rw [←hi]
      rw [← sum_map_mul_rQ]
      apply congrArg List.sum
      apply List.map_congr_left
      intro ij _
      dsimp only [Function.comp_apply,form]
      rw [entries_ok]
      linear_combination coeffQ (entryRow (mom3 e.s e.nt) e.W (b.sp.parts ij.1 ij.2)) c *
        z_ok e b ij.1 ij.2 he
    rw [hs] at hv
    simp only [val,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,add_zero,
        coeffZ_scaleRowZ,Int.cast_mul,Int.cast_ofNat,mkSpecPBs] at hv ⊢
    linear_combination hv / 168
end Thomson.CapFast.Fold.B168
