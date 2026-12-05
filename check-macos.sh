#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if [[ "$(uname -s)" != Darwin ]]; then
  printf 'This helper is for macOS. Run ./check.sh on other systems.\n' >&2
  exit 2
fi
if ! command -v lean >/dev/null; then
  printf 'Install Elan and make sure lean is on PATH.\n' >&2
  exit 2
fi
xcrun --find clang >/dev/null
export COVERING_LEAN_LIB="$(lean --print-prefix)/lib"

wrapper_dir="$(mktemp -d "${TMPDIR:-/tmp}/covering-lean-cc.XXXXXX")"
trap 'rm -f "$wrapper_dir/clang"; rmdir "$wrapper_dir"' EXIT
cat > "$wrapper_dir/clang" <<'WRAPPER'
#!/bin/sh
exec /usr/bin/clang -L"$COVERING_LEAN_LIB" "$@"
WRAPPER
chmod +x "$wrapper_dir/clang"
LEAN_CC="$wrapper_dir/clang" ./check.sh
