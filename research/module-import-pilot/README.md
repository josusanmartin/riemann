# Reusing a verified Lean development

This non-ranked experiment replays Kristian Muri Knausgård’s published 71.338% simple-zero result in both height intervals. The bundled arm uses his original 1,777,266-byte submission. The imported arm builds the mathematical development from his 85.669% distinct-zero record into `RecordLib.Prior` once. A 2,735-byte follow-on imports it, adds the counting lemmas from the later submission, and uses its original leaderboard declarations.

The parent and child source files are checked by SHA-256 before preparation. The historical incumbent is taken from the child’s published receipt. Both arms use the same generated reference statements. The dependency is compiled under the proof account, transferred to a supervisor-owned cache, verified by hash and mounted read-only for an independent consumer invocation. The consumer’s workspace holds the compiled dependency. The comparator, axiom audit, nanoda 0.4.32 and Lean’s default kernel check the complete reachable export.

- [Original distinct-zero submission](https://github.com/josusanmartin/riemann/tree/55ef2fcfdc1b7cc9b115af5f3d45b51322ba292c/submissions/knausgard-rh-localised-85669)
- [Original simple-zero submission](https://github.com/josusanmartin/riemann/tree/ce5748d/submissions/knausgard-rh-localised-simple-71338)
- [Isolated control and standard-runner A/B](https://github.com/josusanmartin/riemann/actions/runs/46287429707)
- [Single-sandbox 32 GB benchmark](https://github.com/josusanmartin/riemann/actions/runs/46288598397)

## Run in a fresh, disposable x86-64 Linux VM

Use Ubuntu with systemd and cgroup v2, curl, Python 3, zstd, GNU time, and the normal isolated-worker prerequisites. From the repository root:

```sh
sudo bash boat/compact/install-toolchain.sh /opt/lean435
sudo bash research/module-import-pilot/run.sh control /opt/import-control /opt/lean435 12G
sudo bash research/module-import-pilot/run.sh full /opt/import-full /opt/lean435 28G
```

Each destination must be fresh. The control exercises the successful import, a modified cached object, and a dependency containing an unproved theorem. Both negative cases must be rejected. The full run’s `results` directory contains separate receipts and stage measurements. Each metrics row gives elapsed seconds and maximum process resident memory in KiB. Producer timing is a one-time cache build cost. Consumer timing measures elaboration for the new submission. Export, comparison, and both kernel replays still run for each submission. These figures do not measure whole-VM peak memory.

This experiment uses one dependency from two pinned accepted submissions. The import is available inside the experiment. A public registry, dependency metadata in ranking receipts, cross-version rebuild policy and support for combining multiple records would be separate production work.
