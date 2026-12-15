# Iwaniec's linear sieve for Lean 4.36

This directory contains the dependencies of `IwaniecLinearSieve.theorem4` from
[Jason Davies's Lean formalization at 84dfeff](https://github.com/jasondavies/iwaniec-linear-sieve/tree/84dfeff69393f31bbdcd126531f0ad8976069dad).
The theorem bounds the error in the linear sieve in H. Iwaniec,
[On the error term in the linear sieve](https://doi.org/10.4064/aa-19-1-1-30), Theorem 4.
[Erdos385Rosser.lean](../../LegendreConjecture/Erdos385Rosser.lean) uses this result,
Lemma 5 and the combinatorial lower sieve. The separate Jacobsthal application is omitted.

The sieve is distributed under the [Apache 2.0 license](LICENSE).
The [prime number theorem sources](IwaniecLinearSieveVendor/) come from
[the same snapshot's strong-pnt package](https://github.com/jasondavies/iwaniec-linear-sieve/tree/84dfeff69393f31bbdcd126531f0ad8976069dad/vendor/strong-pnt),
based on [PrimeNumberTheoremAnd at 127b50e](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/127b50e33f6033e2147921167a117af96d9ba4ea)
under [Apache 2.0](IwaniecLinearSieveVendor/LICENSE). Its `Architect` module ignores
blueprint annotations. The original module mappings and hashes are recorded in the
[upstream manifest](https://github.com/jasondavies/iwaniec-linear-sieve/blob/84dfeff69393f31bbdcd126531f0ad8976069dad/vendor/strong-pnt/UPSTREAM.json).

The port combines the two libraries in a local Lake package, updates Lean and Mathlib
from 4.35 to 4.36, narrows broad imports in [Imports.lean](IwaniecLinearSieve/Imports.lean)
and adapts proofs to changes in Mathlib and Lean's elaborator and tactics.
The repository's manifest pins the dependencies. From the repository root, run
`lake --wfail build +IwaniecLinearSieve.LinearSieve.TheoremFour` to rebuild this slice
and `lake build +CheckAxioms` to audit the declarations along with the project.
