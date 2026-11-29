#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
result="$HOME/pilot-progress.json"
(while true; do python3 "$here/snapshot.py" "$result" || true; sleep 20; done) &
watcher=$!
finish() {
  status=$?
  kill "$watcher" 2>/dev/null || true
  wait "$watcher" 2>/dev/null || true
  python3 "$here/snapshot.py" "$result" "$status"
}
trap finish EXIT
if [[ ! -x /usr/bin/time ]]; then sudo apt-get -qq update && sudo apt-get -qq install -y time; fi
sudo bash "$repo/boat/compact/install-toolchain.sh" /opt/lean435
sudo bash "$here/run.sh" full /opt/import-pilot /opt/lean435 28G
