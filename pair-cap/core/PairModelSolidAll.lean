import PairModelSolid0
import PairModelSolid1
import PairModelSolid2
import PairModelSolid3
import PairModelSolid4
import PairModelSolid5
import PairModelSolid6
import PairModelSolid7
import PairModelSolid8
import PairModelSolid9
import PairModelSolid10
import PairModelSolid11
import PairModelSolid12
import PairModelSolid13
import PairModelSolid14
import PairModelSolid15
import PairModelSolid16

/-! Once per angular degree, shared by all transported four-point pencils. -/
namespace Thomson.Solid
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Entry where
  l : Nat
  q : Nat
  witness : Block
  valid : witness.check l q = true

def entries : List Entry := [
  ⟨0, 0, b0_0, b0_0_ok⟩,
  ⟨1, 1, b1_1, b1_1_ok⟩,
  ⟨2, 0, b2_0, b2_0_ok⟩,
  ⟨2, 2, b2_2, b2_2_ok⟩,
  ⟨3, 1, b3_1, b3_1_ok⟩,
  ⟨3, 3, b3_3, b3_3_ok⟩,
  ⟨4, 0, b4_0, b4_0_ok⟩,
  ⟨4, 2, b4_2, b4_2_ok⟩,
  ⟨5, 1, b5_1, b5_1_ok⟩,
  ⟨5, 3, b5_3, b5_3_ok⟩,
  ⟨6, 0, b6_0, b6_0_ok⟩,
  ⟨6, 2, b6_2, b6_2_ok⟩,
  ⟨7, 1, b7_1, b7_1_ok⟩,
  ⟨7, 3, b7_3, b7_3_ok⟩,
  ⟨8, 0, b8_0, b8_0_ok⟩,
  ⟨8, 2, b8_2, b8_2_ok⟩,
  ⟨9, 1, b9_1, b9_1_ok⟩,
  ⟨9, 3, b9_3, b9_3_ok⟩,
  ⟨10, 0, b10_0, b10_0_ok⟩,
  ⟨10, 2, b10_2, b10_2_ok⟩,
  ⟨11, 1, b11_1, b11_1_ok⟩,
  ⟨11, 3, b11_3, b11_3_ok⟩,
  ⟨12, 0, b12_0, b12_0_ok⟩,
  ⟨12, 2, b12_2, b12_2_ok⟩,
  ⟨13, 1, b13_1, b13_1_ok⟩,
  ⟨13, 3, b13_3, b13_3_ok⟩,
  ⟨14, 0, b14_0, b14_0_ok⟩,
  ⟨14, 2, b14_2, b14_2_ok⟩,
  ⟨15, 1, b15_1, b15_1_ok⟩,
  ⟨15, 3, b15_3, b15_3_ok⟩,
  ⟨16, 0, b16_0, b16_0_ok⟩,
  ⟨16, 2, b16_2, b16_2_ok⟩]

theorem covered : ∀ (l : Fin 17) (q : Fin 4),
    q.val ≤ l.val → l.val % 2 = q.val % 2 →
    (l.val, q.val) ∈ entries.map (fun t => (t.l, t.q)) := by decide +kernel

theorem witness_exists {l q : Nat}
    (hl : l < 17) (hq : q < 4) (hql : q ≤ l) (hp : l % 2 = q % 2) :
    ∃ r : Block, r.check l q = true := by
  obtain ⟨e, _, he⟩ := List.mem_map.mp (covered ⟨l,hl⟩ ⟨q,hq⟩ hql hp)
  change (e.l, e.q) = (l, q) at he
  have eq := Prod.mk.inj he
  exact ⟨e.witness, eq.1 ▸ eq.2 ▸ e.valid⟩

end Thomson.Solid
#print axioms Thomson.Solid.covered
#print axioms Thomson.Solid.witness_exists
