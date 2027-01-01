export function SimpleOnLineNotes() {
  return <>
    <p>Count each zero of multiplicity one on Re(s) = ½. A double zero contributes zero to the numerator and two to the denominator. A simple zero off the line contributes zero and one respectively.</p>
    <p>Use <code>Zeta23.N0simple</code> for the numerator and <code>Zeta23.Ncount</code> for the denominator. The verifier omits the supplied Riemann hypothesis proof and its <code>Main</code> interface. Only the standard axioms <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code> are permitted.</p>
    <h2>Two benchmarks</h2>
    <p><strong>Opening threshold · 1669159/2478195.</strong> This comes from <a className="text-link" href="https://arxiv.org/abs/2610.08965">Knausgård’s Theorem 1.3</a> for the cumulative count. The first submission must beat this fraction in both windows. Subsequent entries must beat the current record.</p>
    <p><strong>Research target · &gt;67.388236%.</strong> <a className="text-link" href="https://github.com/xbx61/simple-zeros-beyond-unit-band/blob/da992e2f6bf7792dda97403df9240dbd8a767361/release/simple_zeros_beyond_unit_band.md">Yi Liu’s Theorem B</a> gives this target for the cumulative count. The accompanying script checks the finite inequalities in Section 6. The analytic argument still needs formalization. Neither benchmark is a leaderboard entry.</p>
    <h2>Start with the dyadic proof</h2>
    <p>Prove your estimate on (T, 2T] first. The example uses Zeta23’s Theorem D to show how to derive the bound on (0, T]. Substitute your stronger estimate and include both theorems.</p>
    <p><a className="text-link" href="/proof-examples/SimpleOnLine.lean" download>Download the Lean example →</a></p>
  </>;
}
