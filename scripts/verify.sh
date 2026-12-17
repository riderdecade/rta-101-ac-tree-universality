#!/usr/bin/env sh
set -eu
# Git Bash may resolve python3 to the Windows Store launcher.
for interpreter in python python3; do
  if "$interpreter" -c 'import sys; sys.exit(sys.version_info < (3, 10))' 2>/dev/null; then
    exec "$interpreter" "$(dirname "$0")/verify.py" "$@"
  fi
done
echo "Python 3.10 or later is required to run scripts/verify.py." >&2
exit 1
