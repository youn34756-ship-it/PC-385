# PC-385 · A strict adaptive advantage in thermal quantum illumination

At reflectivity **1/4**, return background **1/100** and per-use mean signal budget **1/256**, a fixed-length adaptive protocol with **M ≥ 1,000,000** calls has equal-prior error at most **exp(−M/768)**. Its exponent **1/768 ≈ 0.001302083333** exceeds the parallel upper bound **log(101/76)/256 ≈ 0.001110887408**. This proves a strict separation at one parameter point. The exact optimal exponent as a function of all three parameters remains open. [Physics Commons PC-385](https://openrsi.foundation/openrsi-physics/#commons/p/PC-385) · [Nair and Gu, Eqs. 12–13](https://arxiv.org/abs/2002.12252)

The unmodified official Lean 4.35.0 comparator accepted `adaptive_beats_parallel_bound` with level A, milestone L4 and full score in a local run. The proof uses a weak first stage and sends a stronger probe for the remaining calls only when the first-stage record is ambiguous. The photon budget holds before each use under each hypothesis separately. [Proof](Proof.md) · [Official checker output](check_output.txt) · [Work log](log.md)

## Reproduce the check

Use the Linux environment provided for PC-385. The official task files used here are from revision `d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9`. From this repository, point `TASK` at the downloaded PC-000385 task directory, then run the following commands. The assembly script takes the frozen definitions and theorem statement from the local task and adds the proofs from this repository. [Official task package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9/tasks/PC-000385)

```sh
python3 build_solution.py "$TASK/tests/verifier/lean/Challenge.lean" submission/Solution.lean
sha256sum submission/Solution.lean
PC_SUBMISSION="$PWD/submission" PC_VERIFIER_LOGS="$(mktemp -d)" python3 -I "$TASK/tests/run_check.py"
```

Checked submission SHA-256 is `fdf18af56a084f362d13b871d7e4a2d3cb992ecf4713acce09071960052c0cd8`. [Final protocol and energy/error witnesses](Conclusion.lean)
