# Symmetry & Branching Notes on G724 and Lessons for N ≥ 13

In `G724` (`|Aut(G₇₂₄)| = 4`, closed across 15 fresh outer pieces totaling **789 exact energy leaves** and **24,615 applied exact rows** in `G724_WHOLE_CLAUDE.json`, plus `E7` empty and 6 QROOT-absorbed pieces):

## 1. What Was Used in the Frozen `G724` Certificates

1. **Preorder-verified ancestor symmetry-restoring tightening (`sym_ancestors`):** When a left child `L = {t_p ≤ m}` of a `Stab(Z)`-stabilized node is already closed earlier in preorder traversal, the right sibling `R` is tightened by the symmetric halfspaces `{t_{g(p)} ≥ m}` for `g ∈ Stab(Z)`. In the archived state files, `sym_ancestors` stages appear **only in `CaseA_H01_E7_lo` (`4` stages, stabilized by `σ₁ = (0 9)(1 10)(2 7)(3 8)`) and `CaseA_H02_E2_lo` (`3` stages, stabilized by `σ₂ = (2 3)(5 6)(7 8)`)**, all 7 citing the piece root split `""`, with **`0` stages in `CaseA_H03` and all other 12 pieces**, and **`0` `sym_closed` leaves across all 15 pieces**. Both tree conformance at `Q = 2^72` ([`rust-verifier/src/graphs_all.rs`](../rust-verifier/src/graphs_all.rs), `replay_g724_fast_tree`) and mathematical soundness (including reflection transport via `FaceRelabel.physical_transport` and universal validity of `lin_root.ip` on `d(x, p*) ≥ 0.74`) have been independently audited; see **[`docs/SYM_ANCESTORS_SOUNDNESS.md`](SYM_ANCESTORS_SOUNDNESS.md)** for the full theorem, proof, and 7-stage table.
2. **Canonical twin / asymmetric primal-cluster splitting:** Implemented in `g724_fast.py` during branch-and-bound search to isolate boundary-clustered SDP pseudo-moment violations (choice of binary split threshold does not affect soundness because both child intervals `[lo, mid]` and `[mid, hi]` are verified at `Q = 2^72`).

## 2. Future Directions for N ≥ 13

1. **Root-Level `Aut(G)`-Symmetric Piece Cuts:** Preserving full `|Stab(B)| = 4` symmetry from depth 0 across all outer piece cuts (avoiding asymmetric initial cascade ordering) compresses OBBT pair orbits from `55 → 19` (`V₄`) or `55 → 31` (`ℤ₂`) throughout upper tree levels.
2. **Incoming-Box `Aut(G)` Subsumption (`sym_closed`) with Outward Overlap Guards:** Caching closed incoming boxes `Y_N` prior to node-local OBBT modulo `Aut(G)` with canonical twin thresholds and a tiny `10⁻¹⁰` outward overlap guard eliminates redundant symmetric subtrees caused by floating-point midpoint drift.
3. **`Stab(B)`-Invariant Block-Diagonal SDP Reduction:** Decomposing the `12 × 12` Gram / three-point SOS blocks into `ℤ₂` or `V₄` isotypic components on symmetry-restored nodes reduces per-solve interior-point cost without weakening the conic relaxation.
