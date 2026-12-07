#!/usr/bin/env python3
"""Collect the exact certificate, receipt, and Layer-3 cold dual-replay files for
`thomson-n11` (all files verified by `thomson_n11_verifier all` plus the zero-solver
Python/C++17 dual-replay scripts and transitive data), generate
`ledgers/CERTIFICATE_MANIFEST_SHA256.txt`, and optionally stream-build the split
GitHub Release archive `thomson-n11-certificates-v1.0.tar.gz(.part_*)`.
"""
from __future__ import annotations
import argparse
import gzip
import hashlib
import json
import pathlib
import tarfile

REL_ROOT = pathlib.Path(__file__).resolve().parent.parent
LAB_ROOT = REL_ROOT.parents[1]


def sha256_file(p: pathlib.Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def collect_required_files(lab: pathlib.Path) -> set[str]:
    side = lab / "side_experiments"
    hand = side / "n11_main_gemini_exact_handoff_20261203"
    anc = side / "n11_main_root074_ancestors_exact_20261203"
    claude = side / "n11_claude_shell_exact_20261122"
    nov = side / "n11_side_whole_shell_073153635_exact_20261125"
    nov_old = side / "n11_main_exact_shell072_20261125"
    core_dir = side / "n11_new_tools_20261202_core6_obbt_closure"
    req: set[str] = set()

    def add(p: pathlib.Path) -> None:
        rp = p.resolve()
        if rp.is_file():
            rel_s = str(rp.relative_to(lab.resolve()))
            if rel_s.startswith("knowledge/"):
                return
            if rel_s.endswith((
                "linroot/LEAF_SOURCES.json",
                "linroot/leaf_sources.py",
                "n11_main_gemini_exact_handoff_20261203/observe.py",
                "build_g724_t16_library_v2.py",
            )):
                return
            req.add(rel_s)

    # Stage 1: degree, caps, ceilings (exact files read by degree.rs and caps_ceilings.rs)
    deg_dir = anc / "degree7_only"
    add(deg_dir / "DEGREE_BOUND.json")
    add(deg_dir / "HIGH_DEGREES.json")
    for k in (7, 8):
        for nm in (f"ANGLE_{k}.json", f"RECIP_{k}.json", f"CORE_{k}.json", f"PHYSICAL_{k}.json"):
            add(deg_dir / nm)
    deg_bound = json.loads((deg_dir / "DEGREE_BOUND.json").read_text())
    for fname in deg_bound.get("sha", {}):
        if not fname.startswith("prior_"):
            add(deg_dir / fname)
    add(side / "n11_side_delaunay_degree7_window_float_20261129/star/facefit_R53.25_h4_n193.json")
    add(side / "n11_side_delaunay_marked_cap_degree7_float_20261129/degree7/angle_R55_h3.json")
    for rdir, apath in (
        (
            side / "n11_side_delaunay_degree7_window_float_20261129/star/runs/R53.25_h4_K20_q2_simpwide_t2",
            side / "n11_side_delaunay_degree7_window_float_20261129/incidence/STAR_R53.25_h4_K20_q2_simpwide_t2.json",
        ),
        (
            side / "n11_side_delaunay_marked_cap_degree7_float_20261129/degree7/runs/R55_k8_h3_K16_strong_q2",
            side / "n11_side_delaunay_marked_cap_degree7_float_20261129/physical/DEGREE_AUDIT.json",
        ),
    ):
        add(apath)
        for nm in ("SOLVE.json", "PENCIL.npz", "SOLUTION.npz"):
            add(rdir / nm)

    cap_chain_p = anc / "cap/CAP_STATIONARY_CHAIN.json"
    add(cap_chain_p)
    add(anc / "cap/CAP_SIX_WINDOWS.json")
    for rel_s in json.loads(cap_chain_p.read_text()).get("prior_inputs", {}):
        add(side / rel_s)
    add(anc / "ceiling/rest/COVERING_SUFFIX.json")
    add(anc / "ceiling/physical/PHYSICAL_CEILING.json")

    # Stage 2A: Root 8 bands + Band 2 witness matrices for cold shell replay
    add(anc / "early_root/EARLY_ROOT.json")
    ej = json.loads((anc / "early_root/EARLY_ROOT.json").read_text())
    for inp in ej.get("inputs", []):
        add(lab / inp["path"])
    add(side / "n11_main_shell070_registration_20261125/registration/FRAME.json")
    add(side / "n11_main_shell070_registration_20261125/native/pair_maps.npy")
    for fn in (
        "assembly/PULLBACK.json",
        "assembly/METRIC.json",
        "assembly/global_pairs.bin",
        "assembly/EXACT_JOIN.json",
        "pairs/proof70/RESULT.json",
        "pairs/COEFFICIENT_INDEX.json",
        "pairs/SCALAR_EXACT.json",
        "claude_exact/localizers/PRICE.json",
    ):
        add(nov_old / fn)
    for a, b in ((22, 24), (24, 26), (26, 28), (28, 30), (30, 32)):
        add(claude / f"root_low_20261204/work/pure_{a}_{b}/EXACT_96.json")
    for j in range(5):
        add(claude / f"root_low_20261204/work/pure_22_24/Bp{j}.npz")
    for a, b in ((32, 34), (34, 36), (36, 38), (38, 40), (40, 42)):
        for p in (hand / f"root_late/work/tight_{a}_{b}").glob("EXACT_*.json"):
            add(p)
    ann_p = hand / "root_late/VERIFIED_ANNULI.json"
    add(ann_p)
    for item in json.loads(ann_p.read_text())["accepted"]:
        for rp in item["receipts"]:
            add(lab / rp)
    reg_p = hand / "root_late/REGISTERED_46_69.json"
    add(reg_p)
    for s in json.loads(reg_p.read_text())["shells"].values():
        add(lab / s["first"])
        add(lab / s["second"])
    cov_p = nov / "COVERAGE.json"
    add(cov_p)
    for seg in json.loads(cov_p.read_text())["segments"]:
        c1 = nov / seg["receipt"]
        add(c1 if c1.exists() else (nov_old / seg["receipt"]))
    add(anc / "narrow_before/STATIONARY.json")
    add(anc / "sector_inside/COMPLETE.json")
    add(anc / "JOINT_BUDGET_V4.json")
    for fn in (
        "residual_grid/TARGET.json",
        "residual_grid/ADOPTED.json",
        "residual_grid/GEOMETRY_PASS.json",
        "residual_grid/original_full_replay/LIVE_CERTIFICATES.json",
        "residual_grid/replay_original_drs/QUEUE.json",
        "residual_grid/replay_original_drs/FROZEN_FINAL.json",
    ):
        add(anc / fn)
    ad = json.loads((anc / "residual_grid/ADOPTED.json").read_text())
    for rel_s in ad["source_sha256"]:
        add((anc / "residual_grid" / rel_s).resolve())

    # Stage 2B: 44 Graphs + G726 & active G426 `.npz` witnesses
    add(lab / "global_n11/results/hull_catalog11_splittrace.json")
    add(lab / "global_n11/hull_catalog_proposer.py")
    add(hand / "census_bridge/LABELS.json")
    e27_p = hand / "receipt_kernel/EARLIER27_LEDGER_V3.json"
    add(e27_p)
    for rel_s in json.loads(e27_p.read_text())["pins"]:
        add(lab / rel_s)
    gws_p = hand / "GRAPH_WHOLE_STATUS.json"
    add(gws_p)
    gws = json.loads(gws_p.read_text())
    for entry in gws["active_whole"].values():
        add(lab / entry["physical_receipt"])
    for rel_s in gws["pins"]:
        add(lab / rel_s)
    for p in sorted((claude / "g426_e3_fresh_20261204/certs").glob("*.npz")):
        add(p)
    fresh_e3_reg = hand / "g426_recovery/FRESH_E3_ON_REGISTERED.json"
    if fresh_e3_reg.is_file():
        for cobj in json.loads(fresh_e3_reg.read_text()).get("cases", {}).values():
            for lf in cobj.get("leaves", []):
                if lf.get("source"):
                    add(lab / lf["source"])
                if lf.get("physical_path"):
                    add(lab / lf["physical_path"])
    for gid in (725, 1155):
        vp = hand / f"core_parents/G{gid}_verify.json"
        add(vp)
        for t in json.loads(vp.read_text())["terminals"]:
            if t["mode"] in ("energy", "farkas"):
                add(hand / f"terminal_inputs/{t['tag']}_PHYSICAL.json")
    g726_p = claude / "fresh_pieces_20261204/WHOLE_G726_CLAUDE.json"
    add(g726_p)
    g726 = json.loads(g726_p.read_text())
    for rel_s in g726["partition"]["inputs"]:
        add(lab / rel_s)
    for pc in g726["pieces"].values():
        for ev in pc["evidence"]:
            if ev.get("closed") and "file" in ev:
                add(lab / ev["file"])
    for st_p in sorted((claude / "fresh_pieces_20261204").glob("STAGED_G726_*.json")):
        add(st_p)
        st_j = json.loads(st_p.read_text())
        if st_j.get("terminal"):
            add(core_dir / st_j["terminal"])
        if st_j.get("terminal_physical_price"):
            en_p = lab / st_j["terminal_physical_price"][1]
            add(en_p)
            if en_p.is_file():
                en_j = json.loads(en_p.read_text())
                for pin_rel in en_j.get("pins", {}):
                    if pin_rel.endswith(("_PHYSICAL.json", ".npz", ".py")):
                        add(lab / pin_rel)

    # G724 exact files + G724_WHOLE_CLAUDE.json + PIECE_RADIUS.json & QROOT witnesses
    w724 = hand / "g724_partition"
    for fn in (
        "CASCADES_FROM_REAL_PARENT.json",
        "PARTITION.json",
        "HALFSPACES.json",
        "PIECE_RADIUS.json",
        "piece_radius.py",
        "E7_EMPTY.json",
        "G724_Q_WHOLE_AUDIT.json",
        "G724_Q_H08_E8_LO_AUDIT.json",
        "G724_Q_H09_E5_HI_AUDIT.json",
        "G724_Q_H10_E3_HI_AUDIT.json",
        "G724_Q_H11_E6_HI_AUDIT.json",
        "G724_Q_H12_E8_HI_AUDIT.json",
    ):
        add(w724 / fn)
    pr_j = json.loads((w724 / "PIECE_RADIUS.json").read_text())
    for rel_s in pr_j.get("inputs_sha256", {}):
        add(lab / rel_s)
    for qtag in (
        "G724_Q_WHOLE",
        "G724_Q_H08_E8_LO",
        "G724_Q_H09_E5_HI",
        "G724_Q_H10_E3_HI",
        "G724_Q_H11_E6_HI",
        "G724_Q_H12_E8_HI",
    ):
        qr_p = hand / f"terminal_inputs/{qtag}_QROOT.json"
        ph_p = hand / f"terminal_inputs/{qtag}_PHYSICAL.json"
        add(qr_p)
        add(ph_p)
        if qr_p.is_file():
            qr_j = json.loads(qr_p.read_text())
            if qr_j.get("source"):
                add(lab / qr_j["source"])

    g724_f = claude / "g724_fresh_20261204"
    add(g724_f / "G724_WHOLE_CLAUDE.json")
    for s_idx in (0, 1, 2, 3, 4, 5, 6, 8):
        add(core_dir / f"G724_R51.50/cascade_cut-0.1060/Sliver_E{s_idx}/STATE.json")
    for p in sorted(g724_f.glob("VERIFY_G724_*.json")):
        add(p)
        vj = json.loads(p.read_text())
        for r_rel in vj.get("receipts", {}):
            add(lab / r_rel)
    for p in sorted(g724_f.glob("FRESH_G724_*.json")) + sorted(g724_f.glob("FAST_G724_*.json")):
        add(p)
        tj = json.loads(p.read_text())
        stages_iter = (
            tj["stages"].values()
            if isinstance(tj.get("stages"), dict)
            else [s for nd in tj.get("nodes", {}).values() for s in nd.get("stages", [])]
        )
        for stg in stages_iter:
            for r in stg.get("rows", {}).values():
                if r.get("used") or r.get("farkas_positive"):
                    for k in ("npz", "physical", "restored"):
                        if r.get(k):
                            add(lab / r[k])
                    if r.get("physical"):
                        lb_name = pathlib.Path(r["physical"]).name.replace("_PHYSICAL.json", "_LINBIND.json")
                        add(g724_f / "linbind" / lb_name)
        for nd in tj.get("nodes", {}).values():
            for t in nd.get("tries", []):
                if t.get("exact_positive"):
                    for k in ("npz", "physical"):
                        if t.get(k):
                            add(lab / t[k])
                    if t.get("physical"):
                        lb_name = pathlib.Path(t["physical"]).name.replace("_PHYSICAL.json", "_LINBIND.json")
                        add(g724_f / "linbind" / lb_name)

    # Layer 3: Complete zero-solver Python (`Fraction`) + C++17 exact dual replay scripts & transitive data
    # 1. C++17 kernels & sources (`angle_t2` and `integer_gram.cpp` / `gram_kernel`)
    add(hand / "angle_grid.cc")
    for fn in ("BUILD.json", "angle_t2", "build.py", "dispatch.py", "hessian.inc", "t2.cc"):
        add(hand / "angle_t2" / fn)
    add(nov / "integer_gram.cpp")
    add(anc / "early_root/gram_kernel")

    # 2. Handoff, G724, G726, Root-shell, and Core6 Python drivers
    for p in sorted(hand.glob("*.py")):
        add(p)
    for sub in ("root_late", "physical_general", "physical_graph", "earlier_graphs/remaining9/rivin"):
        for p in sorted((hand / sub).glob("*")):
            if p.is_file() and p.suffix in (".py", ".json", ".md"):
                add(p)
    for fn in ("audit_q44_grid.py", "GLOBAL_AUDIT.md", "E8_DATA.json.gz"):
        add(hand / "E0" / fn)
    for p in sorted((hand / "linroot").rglob("*")):
        if p.is_file() and "__pycache__" not in p.parts:
            add(p)
    for p in sorted(g724_f.glob("*.py")):
        add(p)
    for p in sorted((claude / "fresh_pieces_20261204").glob("*.py")):
        add(p)
    for p in sorted((claude / "root_low_20261204").glob("*.py")):
        add(p)
    for p in sorted((claude / "coordination/claude_share/b6h_exact_replay/scripts").glob("*.py")):
        add(p)
    for p in sorted(core_dir.glob("*.py")) + sorted(core_dir.glob("_w49_clean_G*_R51.50.pkl")):
        add(p)

    # Registered reference G724 file + STATE.json used by `g724_lin_exact._default_unregistered_binding`
    add(core_dir / "G724_R51.50/cascade_cut-0.1060/Case_A/outer_linroot/CaseA_H01_E7_lo/STATE.json")
    add(core_dir / "G724_R51.50/cascade_cut-0.1060/Case_A/outer_linroot/CaseA_H01_E7_lo/certs_obbt/obbt_r1_e0_min.npz")

    # 3. Transitive model-construction Python modules & shared backbone/localizer data
    for rel_p in (
        "side_experiments/n11_main_root074_ancestors_exact_20261203/c1_collar/check_grams.py",
        "side_experiments/n11_main_root074_ancestors_exact_20261203/c1_collar/model_compare.py",
        "side_experiments/n11_main_root074_ancestors_exact_20261203/c1_collar/physical_join.py",
        "side_experiments/n11_main_root074_ancestors_exact_20261203/ceiling/physical/COLD68_PHYSICAL.json",
        "side_experiments/n11_main_root074_ancestors_exact_20261203/ceiling/physical/COLD68_PHYSICAL_ARM.pkl",
        "side_experiments/n11_main_root074_ancestors_exact_20261203/ceiling/physical/T16.json",
        "side_experiments/n11_main_root074_ancestors_exact_20261203/ceiling/physical/VERIFY_COLD.json",
        "side_experiments/n11_main_threepoint_triple_ladder_float_20261117/engine.py",
        "side_experiments/n11_new_tools_20261201_followup_1b_g127_g265/weighted_4907_bounds.py",
        "side_experiments/n11_new_tools_20261201_track4_lorentzian_hull/diag_audit.py",
        "side_experiments/n11_new_tools_20261201_track4_lorentzian_hull/exp1_lifted_polar_gabriel_lp.py",
        "side_experiments/n11_new_tools_20261201_track4_lorentzian_hull/exp2_gabriel_polar_deg3star.py",
        "side_experiments/n11_new_tools_20261201_track4b_gabriel_bv/pilot_stage1.py",
        "side_experiments/n11_new_tools_20261202_gate2_quad4_hess/obbt_g1169.py",
        "side_experiments/n11_new_tools_20261202_gate2_quad4_hess/obbt_pass2_g1169.py",
        "side_experiments/n11_new_tools_20261202_gate2_quad4_hess/run_gate2_g1169.py",
        "side_experiments/n11_side_backbone_16_24_float_20261130/backbone_16_24.py",
        "side_experiments/n11_side_backbone_16_24_float_20261130/g171_face18_angle2pi_sdp.py",
        "side_experiments/n11_side_backbone_16_24_float_20261130/g172_mf7_varbranch.py",
        "side_experiments/n11_side_backbone_16_24_float_20261130/g_face18_angle2pi_v2.py",
        "side_experiments/n11_side_backbone_16_24_float_20261130/graph_t_sdp_v4.py",
        "side_experiments/n11_side_backbone_16_24_float_20261203",  # skipped if non-file
        "side_experiments/n11_side_backbone_16_24_float_20261130/pair_intervals_55.py",
        "side_experiments/n11_side_backbone_16_24_float_20261130/propagate_intervals_exact.py",
        "side_experiments/n11_side_backbone_16_24_float_20261130/run_marked_face_orbits.py",
        "side_experiments/n11_side_delaunay_graph_elim_float_20261130/graph_t_sdp.py",
        "side_experiments/n11_side_delaunay_graph_elim_float_20261130/graph_t_sdp_v2.py",
        "side_experiments/n11_side_delaunay_graph_elim_float_20261130/triangle_rivin_lp.py",
        "side_experiments/n11_side_stationarity_cap0566898_float_20261128/WINNER_pencil.npz",
        "side_experiments/n11_side_threepoint_highdegree_float_20261117/heartbeat.py",
        "side_experiments/n11_side_threepoint_highdegree_float_20261117/ladder/N11_D20_tuple14/MODEL.json",
        "side_experiments/n11_side_threepoint_highdegree_float_20261117/marked/marked_triples.py",
        "side_experiments/n11_side_threepoint_highdegree_float_20261117/model.py",
        "side_experiments/n11_side_triangle_count_localization_float_20261127/archive.py",
        "side_experiments/n5_fourpoint_reproduction_20261117/precision/symmetry/rational.py",
        "side_experiments/n11_main_fourpoint_d12_precise_float_20261117/d16_background/d16/n11_operator/RAW_NAMES.json",
        "side_experiments/n11_main_fourpoint_d12_precise_float_20261117/joint16t24/SHARED.json",
        "side_experiments/n11_main_fourpoint_d12_precise_float_20261117/joint16t24/cold68_shared_qr/FACTORS.npz",
        "side_experiments/n11_main_fourpoint_d12_precise_float_20261117/joint16t24/cold68_shared_qr/ORIGINAL_DECIMAL.json",
        "side_experiments/n11_main_fourpoint_d12_precise_float_20261117/joint16t24/root_slack_final/selected_BLOCKS.json",
    ):
        add(lab / rel_p)
    fp_d12 = side / "n11_main_fourpoint_d12_precise_float_20261117"
    for p in sorted((fp_d12 / "d16_background/fast26/raw").glob("R*.npz")):
        add(p)
    for p in sorted((fp_d12 / "n11d16_precise/integer_localizers").glob("B*.npz")):
        add(p)

    return req


class SplitPartWriter:
    """Streams bytes directly into `<= max_part_bytes` split files while hashing each part on the fly."""

    def __init__(self, out_dir: pathlib.Path, base_name: str, max_part_bytes: int) -> None:
        self.out_dir = out_dir
        self.base_name = base_name
        self.max_part_bytes = max_part_bytes
        self.parts: list[tuple[pathlib.Path, str, int]] = []
        self._fp = None
        self._cur_path: pathlib.Path | None = None
        self._cur_hash = hashlib.sha256()
        self._cur_size = 0

    def _open_next(self) -> None:
        idx = len(self.parts)
        sfx = chr(ord("a") + idx // 26) + chr(ord("a") + idx % 26)
        pname = f"{self.base_name}.part_{sfx}"
        self._cur_path = self.out_dir / pname
        self._fp = self._cur_path.open("wb")
        self._cur_hash = hashlib.sha256()
        self._cur_size = 0

    def _close_current(self) -> None:
        if self._fp is not None and self._cur_path is not None:
            self._fp.close()
            digest = self._cur_hash.hexdigest()
            self.parts.append((self._cur_path, digest, self._cur_size))
            print(
                f"Packed {self._cur_path.name}: {self._cur_size / (1024**2):.2f} MiB, sha256={digest}",
                flush=True,
            )
            self._fp = None
            self._cur_path = None

    def write(self, data: bytes | memoryview) -> int:
        mv = memoryview(data)
        total = len(mv)
        off = 0
        while off < total:
            if self._fp is None:
                self._open_next()
            room = self.max_part_bytes - self._cur_size
            take = min(room, total - off)
            chunk = mv[off : off + take]
            assert self._fp is not None
            self._fp.write(chunk)
            self._cur_hash.update(chunk)
            self._cur_size += take
            off += take
            if self._cur_size >= self.max_part_bytes:
                self._close_current()
        return total

    def finalize(self) -> list[tuple[str, str]]:
        self._close_current()
        if len(self.parts) == 1:
            p0, h0, sz0 = self.parts[0]
            single = self.out_dir / self.base_name
            p0.replace(single)
            print(f"Renamed single archive -> {single.name} ({sz0 / (1024**2):.2f} MiB)", flush=True)
            return [(single.name, h0)]
        return [(p.name, h) for p, h, _ in self.parts]


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lab", type=pathlib.Path, default=LAB_ROOT)
    ap.add_argument("--pack", action="store_true", help="Write thomson-n11-certificates-v1.0.tar.gz(.part_*)")
    args = ap.parse_args()

    files = sorted(collect_required_files(args.lab))
    total_bytes = sum((args.lab / f).stat().st_size for f in files)
    print(
        f"Referenced proof certificate & dual-replay files: {len(files)} files ({total_bytes / (1024**2):.2f} MiB raw, down from ~23,000 MiB workspace)",
        flush=True,
    )

    ledgers = REL_ROOT / "ledgers"
    ledgers.mkdir(parents=True, exist_ok=True)
    manifest_path = ledgers / "CERTIFICATE_MANIFEST_SHA256.txt"
    manifest_lines = []
    for f in files:
        h = sha256_file(args.lab / f)
        manifest_lines.append(f"{h}  {f}")
    manifest_path.write_text("\n".join(manifest_lines) + "\n")
    print(f"Wrote {manifest_path.relative_to(REL_ROOT)} ({len(manifest_lines)} SHA-256 entries)", flush=True)

    if args.pack:
        archive_name = "thomson-n11-certificates-v1.0.tar.gz"
        for old_p in REL_ROOT.glob(f"{archive_name}*"):
            old_p.unlink()
        max_asset = 1800 * (1024**2)  # 1.8 GiB (< GitHub Releases 2.0 GiB per-asset limit)
        print(f"Streaming compressed archive directly into <= 1800 MiB parts under {REL_ROOT} ...", flush=True)
        writer = SplitPartWriter(REL_ROOT, archive_name, max_asset)
        with gzip.GzipFile(filename="", mode="wb", fileobj=writer, compresslevel=6, mtime=0) as gz:
            with tarfile.open(fileobj=gz, mode="w|") as tf:
                for idx, f in enumerate(files, 1):
                    tf.add(args.lab / f, arcname=f, recursive=False)
                    if idx % 2500 == 0 or idx == len(files):
                        print(f"  archived {idx}/{len(files)} files ...", flush=True)
        part_shas = writer.finalize()
        sha_out = ledgers / "RELEASE_ARCHIVE.sha256"
        sha_out.write_text("\n".join(f"{h}  {nm}" for nm, h in part_shas) + "\n")
        print(f"Wrote {sha_out.relative_to(REL_ROOT)} ({len(part_shas)} part checksum(s))", flush=True)


if __name__ == "__main__":
    main()
