# Simple-zero bounds under RH in two height windows

Michael Devine | mike@circumjovial.com | https://circumjovial.com

The published simple-zero floor is **71.50082488%**, equivalently the proportion 7150082488/10000000000. The finite inequality 2D ≤ N + S gives the result from the distinct-zero bound with D counting distinct locations, S simple locations and N counting multiplicity. A separate direct calculation with 580 prime polynomials and 146 mollified derivatives gives the proportion 7150076642864270/10000000000000000, or **71.50076642864270%**.

- Counting corollary: [Lean statement and proof](https://github.com/MichaelDevine/riemann-lean-proofs/blob/75ac431ae8fcc74807d1a4891886872c89641b7d/Proofs/SimpleFromDistinct/SimpleFromDistinct.lean), [axioms](https://github.com/MichaelDevine/riemann-lean-proofs/blob/75ac431ae8fcc74807d1a4891886872c89641b7d/Proofs/SimpleFromDistinct/axioms.txt), [replay](https://github.com/MichaelDevine/riemann-lean-proofs/tree/75ac431ae8fcc74807d1a4891886872c89641b7d/Proofs/SimpleFromDistinct).
- Independent direct bound: [Lean statement and proof](https://github.com/MichaelDevine/riemann-lean-proofs/blob/75ac431ae8fcc74807d1a4891886872c89641b7d/Proofs/SimpleDirect/src/FrontierSimpleFinal5.lean), [axioms](https://github.com/MichaelDevine/riemann-lean-proofs/blob/75ac431ae8fcc74807d1a4891886872c89641b7d/Proofs/SimpleDirect/axioms.txt), [replay and attribution](https://github.com/MichaelDevine/riemann-lean-proofs/tree/75ac431ae8fcc74807d1a4891886872c89641b7d/Proofs/SimpleDirect).

For each stated rational c and each of the windows (0,T] and (T,2T], every positive ε admits a threshold beyond which the corresponding numerator is at least (c − ε) times the total count with multiplicity. The Lean statements take the Riemann hypothesis explicitly. The formal statements are `DevineSimpleFromDistinct.simpleWindows7150082488` and `FrontierSimpleFinal5.simpleWindows5_16d`.

The author’s Lean 4.35.0 audits report `propext`, `Classical.choice` and `Quot.sound`. The Lean commit is `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The compact runtime is `compact-runtime-build-435-03` and the Zeta23 release is `compact-zeta-build-435-01`. The proof sources carry Apache-2.0 notices. [Published paper and source archive](https://doi.org/10.5281/zenodo.24769703).

This is external research evidence. Competitive verification and promotion are governed by the [contribution guide](../../CONTRIBUTING.md#research-evidence).
