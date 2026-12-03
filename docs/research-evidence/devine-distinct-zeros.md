# Distinct-zero bound under RH in two height windows

Michael Devine | mike@circumjovial.com | https://circumjovial.com

A five-class multiplicity certificate gives a lower limiting proportion of **85.75041244%**, equivalently 8575041244/10000000000. The numerator counts distinct zero locations once each. Under RH all of those locations lie on the critical line.

- [Lean statement and proof](https://github.com/MichaelDevine/riemann-lean-proofs/blob/75ac431ae8fcc74807d1a4891886872c89641b7d/Proofs/DistinctDirect/src/FrontierDistinctFinal5.lean).
- [Axiom audit](https://github.com/MichaelDevine/riemann-lean-proofs/blob/75ac431ae8fcc74807d1a4891886872c89641b7d/Proofs/DistinctDirect/axioms.txt), [replay instructions](https://github.com/MichaelDevine/riemann-lean-proofs/tree/75ac431ae8fcc74807d1a4891886872c89641b7d/Proofs/DistinctDirect) and [attribution](https://github.com/MichaelDevine/riemann-lean-proofs/blob/75ac431ae8fcc74807d1a4891886872c89641b7d/Proofs/DistinctDirect/NOTICE.md).

For each stated rational c and each of the windows (0,T] and (T,2T], every positive ε admits a threshold beyond which the corresponding numerator is at least (c − ε) times the total count with multiplicity. The Lean statements take the Riemann hypothesis explicitly. The formal statement is `FrontierDistinctFinal5.distinctWindows5_10d`.

The author’s Lean 4.35.0 audits report `propext`, `Classical.choice` and `Quot.sound`. The Lean commit is `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The compact runtime is `compact-runtime-build-435-03` and the Zeta23 release is `compact-zeta-build-435-01`. The proof sources carry Apache-2.0 notices. [Published paper and source archive](https://doi.org/10.5281/zenodo.24769703).

This is external research evidence. Competitive verification and promotion are governed by the [contribution guide](../../CONTRIBUTING.md#research-evidence).
