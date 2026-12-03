# PC-385 · A strict adaptive advantage in thermal quantum illumination

At reflectivity **1/4**, return background **1/100** and per-use mean signal budget **1/256**, a fixed-length adaptive protocol with **M ≥ 1,000,000** calls has equal-prior error at most **exp(−M/768)**. Its exponent **1/768 ≈ 0.001302083333** exceeds the parallel upper bound **log(101/76)/256 ≈ 0.001110887408**. This proves a strict separation at one parameter point. The exact optimal exponent as a function of all three parameters remains open. [Physics Commons PC-385](https://openrsi.foundation/openrsi-physics/#commons/p/PC-385) · [Nair and Gu, Eqs. 12–13](https://arxiv.org/abs/2002.12252)

The unmodified official Lean 4.35.0 comparator accepted `adaptive_beats_parallel_bound` with level A, milestone L4 and full score in a local run. The proof uses a weak first stage and sends a stronger probe for the remaining calls only when the first-stage record is ambiguous. The photon budget holds before each use under each hypothesis separately. [Proof](Proof.md) · [Official checker output](check_output.txt) · [Work log](log.md)

## Reproduce the check

The official intake can read [submission/Solution.lean](submission/Solution.lean) directly. Use the Linux environment provided for PC-385 and point `TASK` at the downloaded PC-000385 task directory. The local checker uses dataset revision `d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9`. [Official task package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9/tasks/PC-000385)

```sh
PC_SUBMISSION="$PWD/submission" PC_VERIFIER_LOGS="$(mktemp -d)" python3 -I "$TASK/tests/run_check.py"
```

To rebuild the standalone file from the repository modules, run `python3 build_solution.py submission/Solution.lean`. Its SHA-256 is `9308d50b593a455c4694195a2523fb3cf880d8b9e1531d8f6cb4c31971c18af3`. [Channel and protocol interface](Model.lean) · [Final protocol and error bound](Conclusion.lean)
