#!/usr/bin/env bash
# Stream-download, SHA-256-verify, and unpack the exact certificate bundle from GitHub Releases
# directly into `data/` without storing the ~6.0 GiB compressed archive on disk alongside `data/`.
# If any download, extraction, or SHA-256 check fails, `data/` is immediately deleted and exit code 1 is returned.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO="${GITHUB_REPO:-trinitylabs-ai/thomson-n11}"
TAG="${RELEASE_TAG:-v1.0.0}"
SHA_FILE="$ROOT/ledgers/RELEASE_ARCHIVE.sha256"

if [ -d "$ROOT/data/side_experiments" ] && [ -d "$ROOT/data/global_n11" ]; then
  echo "Certificates already unpacked under data/."
  exit 0
fi

if [ ! -f "$SHA_FILE" ]; then
  echo "ERROR: Missing $SHA_FILE" >&2
  exit 1
fi

hash_stdin() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum | awk '{print $1}'
  else
    shasum -a 256 | awk '{print $1}'
  fi
}

STATUS_DIR="$(mktemp -d)"
cleanup() {
  rm -rf "$STATUS_DIR"
}
trap cleanup EXIT

SHAS=()
ASSETS=()
while IFS= read -r line; do
  [ -z "$line" ] && continue
  SHAS+=("${line%%  *}")
  ASSETS+=("${line#*  }")
done < "$SHA_FILE"

if [ "${#ASSETS[@]}" -eq 0 ]; then
  echo "ERROR: Empty $SHA_FILE" >&2
  exit 1
fi

rm -rf "$ROOT/data"
mkdir -p "$ROOT/data"

stream_parts() {
  for i in "${!ASSETS[@]}"; do
    local fname="${ASSETS[$i]}"
    local exp_sha="${SHAS[$i]}"
    local url="https://github.com/${REPO}/releases/download/${TAG}/${fname}"
    local fifo="$STATUS_DIR/fifo_$i"
    local sha_out="$STATUS_DIR/sha_$i"
    mkfifo "$fifo"
    hash_stdin < "$fifo" > "$sha_out" &
    local hpid=$!

    if [ -f "$ROOT/$fname" ]; then
      echo "Streaming local asset $fname ..." >&2
      if ! tee "$fifo" < "$ROOT/$fname"; then
        wait "$hpid" || true
        echo "READ_FAIL:$fname" > "$STATUS_DIR/error"
        return 1
      fi
    elif [ -n "${GH_TOKEN:-${GITHUB_TOKEN:-}}" ] && command -v gh >/dev/null 2>&1; then
      echo "Streaming release asset $fname from $REPO ($TAG) via gh ..." >&2
      if ! GH_TOKEN="${GH_TOKEN:-${GITHUB_TOKEN:-}}" gh release download "$TAG" --repo "$REPO" --pattern "$fname" --output - | tee "$fifo"; then
        wait "$hpid" || true
        echo "DOWNLOAD_FAIL:$fname" > "$STATUS_DIR/error"
        return 1
      fi
    else
      echo "Streaming $url ..." >&2
      if ! curl -fL "$url" | tee "$fifo"; then
        wait "$hpid" || true
        echo "DOWNLOAD_FAIL:$fname" > "$STATUS_DIR/error"
        return 1
      fi
    fi

    wait "$hpid"
    local actual_sha
    actual_sha="$(cat "$sha_out")"
    if [ "$actual_sha" != "$exp_sha" ]; then
      echo "ERROR: SHA-256 mismatch for $fname (expected $exp_sha, got $actual_sha)" >&2
      echo "SHA_MISMATCH:$fname" > "$STATUS_DIR/error"
      return 1
    fi
    echo "Verified SHA-256 for $fname ($actual_sha)" >&2
  done
}

set +e
stream_parts | tar -xzf - -C "$ROOT/data"
PIPE_RC=$?
set -e

if [ "$PIPE_RC" -ne 0 ] || [ -f "$STATUS_DIR/error" ]; then
  echo "ERROR: Archive download, extraction, or SHA-256 verification failed. Removing partial data/ ..." >&2
  rm -rf "$ROOT/data"
  exit 1
fi

echo "All ${#ASSETS[@]} archive part(s) verified by SHA-256 and unpacked into data/."
