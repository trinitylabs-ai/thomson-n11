#!/usr/bin/env python3
"""Strict pre-push security & confidentiality audit for `trinitylabs-ai/thomson-n11`.

Fails with exit code 1 if ANY file path or text content inside the release staging
directory (or certificate manifest) contains:
  - Private company strategy / financial / pitch documents (`docs/company`, `PITCH_DECK`, `FINANCIAL_PLAN`, etc.)
  - Internal research SQLite database or CLI (`research.sqlite3`, `research_db`)
  - Unfinished / non-N=11 experiment paths or Lean modules (`N10`, `N32`, `prior_work`, etc.)
  - Local machine usernames / absolute home paths (`/Users/...`)
  - API keys, tokens, or private credentials (`ghp_`, `github_pat_`, `sk-`, `PRIVATE KEY`)
"""
from __future__ import annotations
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SELF_PATH = pathlib.Path(__file__).resolve()

FORBIDDEN_PATH_PATTERNS = [
    re.compile(r"(^|/)docs/company(/|$)", re.I),
    re.compile(r"(^|/)knowledge(/|$)", re.I),
    re.compile(r"PITCH_DECK|FINANCIAL_PLAN|TECHNICAL_THESIS|DECISIONS\.md|VISION\.md", re.I),
    re.compile(r"\.sqlite3?$", re.I),
    re.compile(r"(^|/)research_db(/|$)", re.I),
    re.compile(r"(^|/)(n32|global_n10|certification_n10|localization_n10|structural_n10|prior_work)(/|$)", re.I),
    re.compile(r"N(5|6|7|8|9|10|32)[A-Z_a-z0-9]*\.lean$"),
]

# Construct dynamically so scanning or reading neighboring files never false-triggers
USER_HOME_RE = re.compile(r"/" + "Users" + r"/[A-Za-z0-9._-]+")
SECRET_RE = re.compile(
    r"(ghp_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|sk-[A-Za-z0-9]{20,}|BEGIN [A-Z ]*PRIVATE KEY)"
)
COMPANY_DOC_RE = re.compile(r"docs/company/|FINANCIAL_PLAN\.md|PITCH_DECK\.md|research\.sqlite3")
MISSPELLING_RE = re.compile(r"thom" + r"pson", re.I)

SKIP_DIRS = {".git", "target", ".lake", "data", "__pycache__"}


def main() -> int:
    errors: list[str] = []
    checked_files = 0

    for p in sorted(ROOT.rglob("*")):
        rel = p.relative_to(ROOT)
        if any(part in SKIP_DIRS for part in rel.parts):
            continue
        rel_s = str(rel).replace("\\", "/")
        for pat in FORBIDDEN_PATH_PATTERNS:
            if pat.search(rel_s):
                errors.append(f"FORBIDDEN PATH: {rel_s} matched {pat.pattern}")

        if not p.is_file() or p.resolve() == SELF_PATH:
            continue
        checked_files += 1
        try:
            txt = p.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue

        if USER_HOME_RE.search(txt):
            errors.append(f"LOCAL HOME PATH LEAK in {rel_s}")
        if SECRET_RE.search(txt):
            errors.append(f"POTENTIAL SECRET/TOKEN LEAK in {rel_s}")
        if COMPANY_DOC_RE.search(txt):
            errors.append(f"INTERNAL COMPANY/DB REFERENCE LEAK in {rel_s}")
        if MISSPELLING_RE.search(txt):
            errors.append(f"MISSPELLED 'thompson' FOUND in {rel_s}")

    # Also audit certificate manifest paths AND byte contents of all manifest files if workspace is present
    LAB_ROOT = ROOT.parents[1]
    USER_HOME_BYTES_RE = re.compile((r"/" + "Users" + r"/[A-Za-z0-9._-]+").encode("ascii"))
    GEMINI_BRAIN_BYTES_RE = re.compile(rb"\.gemini/antigravity/brain")
    manifest = ROOT / "ledgers/CERTIFICATE_MANIFEST_SHA256.txt"
    scanned_manifest_contents = 0
    if manifest.is_file():
        for line in manifest.read_text().splitlines():
            if not line.strip():
                continue
            _, mpath = line.split("  ", 1)
            for pat in FORBIDDEN_PATH_PATTERNS:
                if pat.search(mpath):
                    errors.append(f"FORBIDDEN MANIFEST ENTRY: {mpath}")
            if USER_HOME_RE.search(mpath):
                errors.append(f"HOME PATH IN MANIFEST: {mpath}")
            src_f = LAB_ROOT / mpath
            if src_f.is_file():
                scanned_manifest_contents += 1
                raw = src_f.read_bytes()
                if USER_HOME_BYTES_RE.search(raw):
                    errors.append(f"LOCAL HOME PATH INSIDE ARCHIVED FILE: {mpath}")
                if GEMINI_BRAIN_BYTES_RE.search(raw):
                    errors.append(f"AGENT SCRATCH PATH INSIDE ARCHIVED FILE: {mpath}")

    if errors:
        print("SECURITY AUDIT FAILED:", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1

    print(
        f"[PASS] Security & confidentiality audit passed ({checked_files} repo files + {scanned_manifest_contents} archived certificate files scanned, 0 leaks)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
