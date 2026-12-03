# PC-385 work log

1. Searched the Physics Commons issues and pull requests for PC-385, PC-000385 and the problem title. The related PC-384 submission studies a two-use discrimination problem. [PC-384 issue](https://github.com/OpenRSI-Foundation/physics-commons/issues/28)
2. Derived the detector bias by summing the thermal Fock amplitudes. As a numerical cross-check, `python3 check.py` gives present-hypothesis success probabilities 0.530574360477 and 0.745074012352 for the weak and strong probes. Lean sums the entire bath law.
3. Formalized the preparation isometries, conditional record weights, photon mean and both final measurement effects. Identified the record distribution with two blocks of Bernoulli trials and applied one-sided concentration bounds separately under each hypothesis.
4. Assembled the proofs against the frozen official statement. The first full check identified the order of the two summands in the background denominator in the final witness. Rewriting by commutativity closed that obligation. The second run accepted 1/1 targets in 159 seconds and the Harbor wrapper returned reward 1.0.

5. Packaged a standalone input with a public mathematical interface for direct intake. The first standalone build compiled but the comparator found a declaration mismatch. After aligning the declarations, the unmodified checker accepted the standalone file in 314 seconds. [Standalone solution](submission/Solution.lean) · [Raw output](check_output.txt)

The proof and its Lean implementation were developed with OpenAI Codex. Python was used for an independent numerical cross-check and deterministic assembly. The verification used Lean 4.35.0, Mathlib, PhysLean and the Physics Commons V1 comparator.
