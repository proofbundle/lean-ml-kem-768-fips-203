# ML-KEM-768 in Lean 4

ML-KEM-768 (FIPS 203) written in Lean 4 (v4.34.0) without Mathlib, with Keccak-f, SHA3-256, SHA3-512, SHAKE128 and SHAKE256 in the same package.

`lean/MLKEM.lean` defines the number-theoretic transform and its inverse, base multiplication, byte encoding, compression, sampling, matrix generation, K-PKE, and ML-KEM key generation, encapsulation and decapsulation with their input checks. Coefficient-domain and NTT-domain polynomials have different types.

## What is proved

44 arithmetic lemmas on natural numbers (`lean/MLKEMArith.lean`): division and remainder, right shift as division by a power of two, list lengths. No theorem here is about the output of ML-KEM.

## What is tested

On 15 December 2026 the specification was run on every ML-KEM-768 case in the NIST ACVP files `ML-KEM-keyGen-FIPS203` and `ML-KEM-encapDecap-FIPS203` (internal projection, usnistgov/ACVP-Server commit `c719d09`). 80 of 80 match: 25 key generation, 25 encapsulation, 10 decapsulation (5 with modified ciphertexts), 10 encapsulation-key checks and 10 decapsulation-key checks.

- `lean/EvalHarness.lean` reads test inputs as hex and prints the specification's output. It does not compare anything.
- `records/2026-12-15_acvp/run_acvp_mlkem768.py` feeds it the test files and compares the output with the expected values. The only edit since the run changes its two file paths to paths inside this repository.
- `records/2026-12-15_acvp/run_A.log` and `run_B.log` are the two runs' output.
- `ground-truths/acvp/` holds the two test files. Their SHA-256 digests are `1708c2d5…d713` (keyGen) and `42d4cf08…f055` (encapDecap).

This is a test against NIST's expected values, not a proof.

## Axiom audit

`records/2026-11-14_axiom-audit-mlkem768.out` is the output of `records/2026-11-14_axiom-audit-mlkem768.lean`: 44 theorems, each `does not depend on any axioms`. On 17 December 2026 the package was built from scratch (`records/2026-12-17_lake-build.txt`, exit 0) and the audit run again. `records/2026-12-17_axiom-audit-mlkem768_rerun.out` is identical.

Those runs were on the sources at commit `abed343`. Later commits change comments, README text and the lakefile, and add the harness and the ACVP records.

## Build

```
lake build
lake env lean records/2026-11-14_axiom-audit-mlkem768.lean
lake build evalharness
python3 records/2026-12-15_acvp/run_acvp_mlkem768.py
```

## License

Apache-2.0 OR MIT, at your choice; the texts are in `LICENSE-APACHE` and `LICENSE-MIT`. The documents in `ground-truths/` are published by NIST and the IETF, keep their publishers' terms, and are not covered by this license.
