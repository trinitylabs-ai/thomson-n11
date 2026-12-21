import Point725

/- Common scalar signs for dot windows, nonnegative combinations of
   unshifted and shifted Gram determinants and their affine factors. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725
open Thomson.DelaunayHandoff ThreePhysicalGraphs Thomson.Label725
open Thomson.Graph18
set_option Elab.async true
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
noncomputable section

def normalFloor : ℝ := 1830032581774994518407 / 4722366482869645213696
def delta (a b c : ℝ) := 1 + 2*a*b*c - a^2 - b^2 - c^2
def area (a b c : ℝ) := 3-2*a-2*b-2*c-a^2-b^2-c^2+2*a*b+2*a*c+2*b*c
def checkFace (a b c : ℝ) (circ : Bool) : ℝ :=
  delta a b c - (if circ then normalFloor else 0) * area a b c

theorem value_face (a b c : ℝ) (circ : Bool) : checkFace a b c circ =
    shifted (if circ then normalFloor else 0) a b c := by
  unfold checkFace delta area shifted
  ring

theorem lower_face {x : Configuration 11} (hx : physical x Face725) (k : ℕ) (circ : Bool) :
    0 ≤ checkFace (dot (x (face k).1) (x (face k).2.1))
      (dot (x (face k).1) (x (face k).2.2)) (dot (x (face k).2.1) (x (face k).2.2)) circ := by
  rw [value_face]
  have h0 := gram_bounds hx.1 (face k).1 (face k).2.1 (face k).2.2
  cases circ with
  | false => exact h0
  | true =>
    have h1 := (sharp_face hx (face_ok k) (i:=(face k).1) (j:=(face k).2.1) (k:=(face k).2.2)
       (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))).2
    change 0 ≤ shifted normalFloor _ _ _
    unfold shifted normalFloor at *
    linarith only [h0,h1]

inductive Side where
  | unit
  | lower
  | upper
  | both

def wall (l u t : ℝ) : Side → ℝ
  | .unit => 1
  | .lower => t-l
  | .upper => u-t
  | .both => -t^2+(l+u)*t-l*u

theorem wall_sign {l u t : ℝ} (h : l ≤ t ∧ t ≤ u) (s : Side) :
    0 ≤ wall l u t s := by
  cases s with
  | unit => exact zero_le_one
  | lower => exact sub_nonneg.mpr h.1
  | upper => exact sub_nonneg.mpr h.2
  | both =>
    have z := mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)
    unfold wall
    linarith only [z]

def pairSign (d : Packet) (x : Configuration 11) (i j : Fin 11) (s : Side) : ℝ :=
  wall (lo d i j) (hi d i j) (dot (x i) (x j)) s

def faceSign (d : Packet) (x : Configuration 11) (k : ℕ) (circ : Bool) (a : ℕ) (s : Side) : ℝ :=
  let f := face k
  let e := triple f a
  checkFace (dot (x f.1) (x f.2.1)) (dot (x f.1) (x f.2.2)) (dot (x f.2.1) (x f.2.2)) circ *
    pairSign d x e.1 e.2 s

theorem pairSign_nonneg {d : Packet} {x : Configuration 11} (hx : physical x Face725)
    (hd : Supports x d.domain) (i j : Fin 11) (s : Side) : 0 ≤ pairSign d x i j s :=
  wall_sign (within hx.1 hd i j) s

theorem faceSign_nonneg {d : Packet} {x : Configuration 11} (hx : physical x Face725)
    (hd : Supports x d.domain) (k : ℕ) (circ : Bool) (a : ℕ) (s : Side) :
    0 ≤ faceSign d x k circ a s :=
  mul_nonneg (lower_face hx k circ) (pairSign_nonneg hx hd _ _ s)

end
end Thomson.Graph18.Joined.CorridorQ.Physical725
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.pairSign_nonneg
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.faceSign_nonneg
