#!/bin/bash
set -euo pipefail
cd "$HOME"
date -u +%FT%TZ > bench-start
# Fixed public inputs. No notification or publication credentials.
rev=5925c715d7dc794204a8b6137fd23756b4fda183
digest=bc6e809ab436b63674292783453d04035ef844ba1bcc80f7e250d093cf2d95bf
git init -q riemann-site
git -C riemann-site fetch -q --depth=1 https://github.com/josusanmartin/riemann.git "$rev"
git -C riemann-site checkout -q --detach FETCH_HEAD
test "$(git -C riemann-site rev-parse HEAD)" = "$rev"
url=https://raw.githubusercontent.com/josusanmartin/riemann/9fdccc617e9b50faf0fcc945fa6373c094df0988/submissions/beiyi-knausgard-localised-36
mkdir -m 700 riemann-incoming
curl -fsSL --retry 3 "$url/submission.json" -o riemann-incoming/manifest
curl -fsSL --retry 3 "$url/proof/Solution.lean" -o riemann-incoming/solution
actual=$({ printf 'submission.json\0'; cat riemann-incoming/manifest; printf 'proof/Solution.lean\0'; cat riemann-incoming/solution; } | sha256sum | cut -d' ' -f1)
test "$actual" = "$digest"
touch riemann-incoming/ready
cat > bench.py <<'PY'
import os, json, statistics, subprocess, time, pathlib
home = pathlib.Path.home()
lean = '/opt/riemann-boat/lean/bin/lean'
src = home/'Micro.lean'
src.write_text("import Std\n" + ''.join(
 f'theorem step{i} (a b : Nat) (h : a ≤ b) : {i} * a + 1 ≤ {i} * b + 1 := by omega\n' for i in range(2, 602)))
def run(j):
 t=time.monotonic()
 subprocess.run([lean,'-j'+str(j),str(src)],cwd=home,check=True)
 return round(time.monotonic()-t,4)
cpu=next(line.split(':',1)[1].strip() for line in open('/proc/cpuinfo') if line.startswith('model name'))
out={'cpu':cpu,'cores':os.cpu_count(),'warmup':run(2),'j1':[],'j2':[]}
for j in (1,2,2,1,1,2):
 out['j'+str(j)].append(run(j))
(home/'bench.tmp').write_text(json.dumps(out))
(home/'bench.tmp').rename(home/'bench.json')
PY
# Preserve the pinned worker and proof scripts. Add the same timed Lean workload to each bootstrap.
sed -e '/^enter_stage foundation/i python3 "$HOME/bench.py" || echo "microbenchmark failed" > "$HOME/bench-failed"' \
    -e '/^source .*nvm.sh/i if [[ -f "$HOME/.nvm/nvm.sh" ]]; then' \
    -e '/^nvm use 22/a else node -v | grep -q "^v22[.]"; fi' \
    riemann-site/boat/verify-job.sh > riemann-site/boat/shadow-launch.sh
test ! -e riemann-incoming/notification
exec bash riemann-site/boat/shadow-launch.sh "$digest" competitive 28G
