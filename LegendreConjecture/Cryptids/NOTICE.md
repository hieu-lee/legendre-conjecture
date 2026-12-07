# Google DeepMind Cryptids port

Copyright 2026 Google LLC. See [LICENSE](LICENSE).

The source snapshot is [google-deepmind/cryptids at 43a2f744](https://github.com/google-deepmind/cryptids/tree/43a2f744048badce31b36be64d0b0a3832ed06e2). The Legendre and Oppermann machines and proofs are by Daniel Veljjanoski with Claude. The original source files document the provenance of the shared Goldbach primality-test machinery.

This port changes module paths, keeps the two machine proofs and their shared support, and writes the four upstream transition tables as Lean data. It removes unrelated machines and mathematical statements. `Propositions.lean` keeps the source statements for the two machines. `Semantics/Goldbach.lean` keeps the primality equivalence used to express the halting results in Mathlib's terms.

Import `LegendreConjecture.Frontier.Cryptids` for the bridge to this project's Legendre statement. The separate import keeps the port's tactic and instance settings local to consumers of the machine proofs.
