#!/usr/bin/env python3
"""Standalone Layer-3 cold dual-replay runner for representative certificate samples:
  - `g724-plain` : G724 Sliver_E1 plain energy leaf (`ENERGY_1a7b2bdeb5ea.npz`)
  - `g724-lin`   : G724 CaseA_H01_E7_lo_best `lin_root.ip` energy leaf (`TL_LLLLLLL_4ea0a39c84f2.npz`)
  - `gx-g725`    : G725 Case_A_v2sb `gx` compact energy leaf (`T_LLL_20f50a944c80.npz`)
  - `g726`       : G726 Case_A energy leaf (`cert_G726_Case_A_D0_R2.npz`)
  - `g426`       : Active graph G426 Sliver_E3 LR energy leaf (`G426_E3_LR_energy.npz`)
  - `band2`      : Root Band 2 `[0.22, 0.24]` (`pure_22_24`, all 5 Bernstein controls `Bp0..Bp4.npz`)

Calls NO optimization solver. Requires Python 3.10+ with `numpy`, `scipy`, `clarabel`
(top-level import only in `obbt_core6_sealer.py`), and `data/` unpacked via
`scripts/fetch_certificates.sh`. All paths recorded in output JSON are strictly relative.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile
import time
from fractions import Fraction

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
U_REF = Fraction(40596450508190617, 10**15)


def sha256_file(p: pathlib.Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def run_graph_case(
    data_dir: pathlib.Path,
    family: str,
    cmd: list[str],
    npz_rel: str,
    orig_rel: str,
    tag: str,
) -> dict:
    hand = data_dir / "side_experiments/n11_main_gemini_exact_handoff_20261203"
    claude = data_dir / "side_experiments/n11_claude_shell_exact_20261122"
    for p in (hand / "terminal_inputs").glob(f"*{tag}*"):
        p.unlink(missing_ok=True)
    for p in (hand / "physical_general").glob(f"*{tag}*"):
        p.unlink(missing_ok=True)
    for lb_sub in ("g724_fresh_20261204", "g724_compact_minitest_20261207", "g724_strongbranch_20261208"):
        for p in (claude / lb_sub / "linbind").glob(f"*{tag}*"):
            p.unlink(missing_ok=True)

    t0 = time.monotonic()
    subprocess.run(cmd, cwd=str(REPO_ROOT), check=True)
    dt = round(time.monotonic() - t0, 3)

    orig_p = data_dir / orig_rel
    rep_p = hand / f"terminal_inputs/{tag}_PHYSICAL.json"
    orig_j = json.loads(orig_p.read_text())
    rep_j = json.loads(rep_p.read_text())
    assert rep_j["signed_lower"] == orig_j["signed_lower"], (
        family,
        rep_j["signed_lower"],
        orig_j["signed_lower"],
    )
    assert rep_j["zero_objective_lower"] == orig_j["zero_objective_lower"]

    for p in (hand / "terminal_inputs").glob(f"*{tag}*"):
        p.unlink(missing_ok=True)
    for p in (hand / "physical_general").glob(f"*{tag}*"):
        p.unlink(missing_ok=True)
    for lb_sub in ("g724_fresh_20261204", "g724_compact_minitest_20261207", "g724_strongbranch_20261208"):
        for p in (claude / lb_sub / "linbind").glob(f"*{tag}*"):
            p.unlink(missing_ok=True)

    return {
        "family": family,
        "command": " ".join(["python3", "-B"] + cmd[2:]),
        "witness_npz": npz_rel,
        "witness_sha256": sha256_file(data_dir / npz_rel),
        "original_receipt": orig_rel,
        "original_receipt_sha256": sha256_file(orig_p),
        "metric": "signed_lower",
        "original_signed_lower": orig_j["signed_lower"],
        "reproduced_signed_lower": rep_j["signed_lower"],
        "original_zero_objective_lower": orig_j["zero_objective_lower"],
        "reproduced_zero_objective_lower": rep_j["zero_objective_lower"],
        "exact_match": True,
        "E_minus_U_exact": str(Fraction(rep_j["signed_lower"]) - U_REF),
        "wall_seconds": dt,
    }


def run_band2_case(data_dir: pathlib.Path) -> dict:
    import numpy as np

    rl = (data_dir / "side_experiments/n11_main_gemini_exact_handoff_20261203/root_late").resolve()
    sys.modules.pop("archive", None)
    if str(rl) in sys.path:
        sys.path.remove(str(rl))
    sys.path.insert(0, str(rl))
    import dyadic_shell as ds

    pure_rel = "side_experiments/n11_claude_shell_exact_20261122/root_low_20261204/work/pure_22_24"
    pure_dir = (data_dir / pure_rel).resolve()
    orig_p = pure_dir / "EXACT_96.json"
    orig = json.loads(orig_p.read_text())

    t0 = time.monotonic()
    b = ds.mc.Basis()
    a = Fraction(22, 100) - ds.PAD
    bb = Fraction(24, 100) + ds.PAD
    controls = {}
    with tempfile.TemporaryDirectory() as td:
        for j in range(5):
            f_vec, fee, cut, _ps = ds.target(a, bb, j, b, None)
            assert cut is None
            with np.load(pure_dir / f"Bp{j}.npz", allow_pickle=False) as z:
                q = z["Q"]
            val = ds.physical_price(q, b, f_vec, fee, pathlib.Path(td))
            exp_norm = orig["rows"][str(j)]["normalized"]
            print(f"  Band2 control j={j}: exact_match={val['normalized'] == exp_norm}", flush=True)
            assert val["normalized"] == exp_norm, (j, val["normalized"], exp_norm)
            controls[str(j)] = {
                "original_normalized": exp_norm,
                "reproduced_normalized": val["normalized"],
                "exact_match": True,
            }
    ord_e = str(min(Fraction(controls[str(j)]["reproduced_normalized"]) for j in range(5)) * a * a)
    assert ord_e == orig["ordinary_E_minus_U"], (ord_e, orig["ordinary_E_minus_U"])
    dt = round(time.monotonic() - t0, 3)

    return {
        "family": "Root_Band2_pure_22_24_all_5_controls",
        "command": "python3 -B scripts/replay_samples.py --sample band2",
        "witness_npz": f"{pure_rel}/Bp0..Bp4.npz",
        "witness_sha256": {f"Bp{j}.npz": sha256_file(pure_dir / f"Bp{j}.npz") for j in range(5)},
        "original_receipt": f"{pure_rel}/EXACT_96.json",
        "original_receipt_sha256": sha256_file(orig_p),
        "metric": "ordinary_E_minus_U (min over 5 Bernstein controls * a^2)",
        "original_ordinary_E_minus_U": orig["ordinary_E_minus_U"],
        "reproduced_ordinary_E_minus_U": ord_e,
        "controls": controls,
        "exact_match": True,
        "E_minus_U_exact": ord_e,
        "wall_seconds": dt,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--sample",
        choices=["all", "g724-plain", "g724-lin", "gx-g725", "g726", "g426", "band2"],
        default="all",
    )
    ap.add_argument("--data", type=pathlib.Path, default=REPO_ROOT / "data")
    ap.add_argument("--write-ledger", action="store_true")
    args = ap.parse_args()

    data_dir = args.data.resolve()
    if not (data_dir / "side_experiments").is_dir():
        raise SystemExit(f"Missing {data_dir / 'side_experiments'} (run scripts/fetch_certificates.sh first)")

    py = sys.executable
    data_arg = str(data_dir.relative_to(REPO_ROOT)) if data_dir.is_relative_to(REPO_ROOT) else str(data_dir)
    dispatch_s = f"{data_arg}/side_experiments/n11_main_gemini_exact_handoff_20261203/angle_t2/dispatch.py"
    lin_s = f"{data_arg}/side_experiments/n11_claude_shell_exact_20261122/g724_compact_minitest_20261207/g724_lin_exact_mt.py"

    specs = {
        "g724-plain": (
            "G724_plain_energy_Sliver_E1",
            [
                py,
                "-B",
                dispatch_s,
                "terminal_replay.py",
                "724",
                f"{data_arg}/side_experiments/n11_claude_shell_exact_20261122/g724_fresh_20261204/certs/Sliver_E1/ENERGY_1a7b2bdeb5ea.npz",
                "REPLAY_SAMPLE_E1",
                "energy",
            ],
            "side_experiments/n11_claude_shell_exact_20261122/g724_fresh_20261204/certs/Sliver_E1/ENERGY_1a7b2bdeb5ea.npz",
            "side_experiments/n11_main_gemini_exact_handoff_20261203/terminal_inputs/G724F_Sliver_E1_ENERGY_d30b2a40ce_PHYSICAL.json",
            "REPLAY_SAMPLE_E1",
        ),
        "g724-lin": (
            "G724_lin_energy_CaseA_H01_best_LLLLLLL",
            [
                py,
                "-B",
                lin_s,
                f"{data_arg}/side_experiments/n11_claude_shell_exact_20261122/g724_compact_minitest_20261207/certs/CaseA_H01_E7_lo_v2/TL_LLLLLLL_4ea0a39c84f2.npz",
                "REPLAY_SAMPLE_LIN",
                "energy",
            ],
            "side_experiments/n11_claude_shell_exact_20261122/g724_compact_minitest_20261207/certs/CaseA_H01_E7_lo_v2/TL_LLLLLLL_4ea0a39c84f2.npz",
            "side_experiments/n11_main_gemini_exact_handoff_20261203/terminal_inputs/G724MTL_CaseA_H01_E7_lo_v2_TLLLLLLL_ENERGY_fdf643010a_PHYSICAL.json",
            "REPLAY_SAMPLE_LIN",
        ),
        "gx-g725": (
            "GX_G725_energy_Case_A_v2sb_LLL",
            [
                py,
                "-B",
                dispatch_s,
                "terminal_replay.py",
                "725",
                f"{data_arg}/side_experiments/n11_claude_shell_exact_20261122/gx_compact_20261208/certs_G725/Case_A_v2sb/T_LLL_20f50a944c80.npz",
                "REPLAY_SAMPLE_G725",
                "energy",
            ],
            "side_experiments/n11_claude_shell_exact_20261122/gx_compact_20261208/certs_G725/Case_A_v2sb/T_LLL_20f50a944c80.npz",
            "side_experiments/n11_main_gemini_exact_handoff_20261203/terminal_inputs/G725MTF_Case_A_v2sb_TLLL_ENERGY_9c27f0149d_PHYSICAL.json",
            "REPLAY_SAMPLE_G725",
        ),
        "g726": (
            "G726_energy_Case_A_D0_R2",
            [
                py,
                "-B",
                dispatch_s,
                "terminal_replay.py",
                "726",
                f"{data_arg}/side_experiments/n11_new_tools_20261202_core6_obbt_closure/G726_R51.50/cascade_cut+0.0000/Case_A/certs_leaves/cert_G726_Case_A_D0_R2.npz",
                "REPLAY_SAMPLE_G726",
                "energy",
            ],
            "side_experiments/n11_new_tools_20261202_core6_obbt_closure/G726_R51.50/cascade_cut+0.0000/Case_A/certs_leaves/cert_G726_Case_A_D0_R2.npz",
            "side_experiments/n11_claude_shell_exact_20261122/fresh_pieces_20261204/g726_staged_store/terminal_inputs/G726C_089fbd096dadc40fd5f7e5dc_ENERGY_PHYSICAL.json",
            "REPLAY_SAMPLE_G726",
        ),
        "g426": (
            "Active_G426_energy_Sliver_E3_LR",
            [
                py,
                "-B",
                dispatch_s,
                "terminal_replay.py",
                "426",
                f"{data_arg}/side_experiments/n11_claude_shell_exact_20261122/g426_e3_fresh_20261204/certs/G426_E3_LR_energy.npz",
                "REPLAY_SAMPLE_G426",
                "energy",
            ],
            "side_experiments/n11_claude_shell_exact_20261122/g426_e3_fresh_20261204/certs/G426_E3_LR_energy.npz",
            "side_experiments/n11_main_gemini_exact_handoff_20261203/terminal_inputs/G426_FRESH_LR_ROOT_3c061a23bb_PHYSICAL.json",
            "REPLAY_SAMPLE_G426",
        ),
    }

    order = ["g724-plain", "g724-lin", "gx-g725", "g726", "g426", "band2"] if args.sample == "all" else [args.sample]
    results = []
    for key in order:
        if key == "band2":
            results.append(run_band2_case(data_dir))
        else:
            fam, cmd, npz_rel, orig_rel, tag = specs[key]
            results.append(run_graph_case(data_dir, fam, cmd, npz_rel, orig_rel, tag))

    if args.write_ledger:
        import clarabel
        import numpy
        import scipy

        rel_sha_p = REPO_ROOT / "ledgers/RELEASE_ARCHIVE.sha256"
        arch_shas = {}
        if rel_sha_p.is_file():
            for ln in rel_sha_p.read_text().splitlines():
                if "  " in ln:
                    h_s, nm_s = ln.split("  ", 1)
                    arch_shas[nm_s] = h_s
        ledger = {
            "scope": "Six-sample Layer-3 cold dual-replay verification from unpacked release archive (zero solver calls; no face_cache pre-populated). Other historical receipt families were not re-run in this sample check.",
            "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "python_environment": {
                "python": sys.version.split()[0],
                "numpy": numpy.__version__,
                "scipy": scipy.__version__,
                "clarabel_import_only": clarabel.__version__,
            },
            "release_archive_parts_sha256": arch_shas,
            "samples": results,
        }
        out_p = REPO_ROOT / "ledgers/SAMPLE_REPLAY_VERIFICATION.json"
        out_p.write_text(json.dumps(ledger, indent=2) + "\n")
        print(f"Wrote {out_p.relative_to(REPO_ROOT)}", flush=True)

    print("\n=== ALL REQUESTED SAMPLE DUAL REPLAYS MATCHED ARCHIVED RECEIPTS BIT-FOR-BIT ===", flush=True)
    for r in results:
        print(f"  [PASS] {r['family']}: E - U = {float(Fraction(r['E_minus_U_exact'])):.9e} ({r['wall_seconds']}s)", flush=True)


if __name__ == "__main__":
    main()
