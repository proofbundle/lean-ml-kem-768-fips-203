# ML-KEM-768 (FIPS 203) in Lean 4: executable specification

ML-KEM-768 as specified in NIST FIPS 203, written in Lean 4 (v4.34.0) over Nat words, with Keccak-f, SHA3-256, SHA3-512, SHAKE128 and SHAKE256 in the same package. No Mathlib; nothing imported from outside the package.

The specification defines the number-theoretic transform, its inverse and the base multiplication; byte encoding, compression and decompression; centred binomial and uniform sampling; matrix generation; K-PKE key generation, encryption and decryption; ML-KEM key generation, encapsulation and decapsulation; the input checks on encapsulation keys, ciphertexts and decapsulation keys; and a schoolbook negacyclic product as reference for the transform. Coefficient-domain and NTT-domain polynomials are distinct types, so the base multiplication cannot be applied to coefficient-domain inputs without an explicit conversion.

## Result

The 44 theorems in `lean/`, the arithmetic lemmas the specification relies on (division and remainder, right shift as division by a power of two, list lengths), depend on no axioms.

[`records/2026-11-14_axiom-audit-mlkem768.out`](records/2026-11-14_axiom-audit-mlkem768.out) is the audit of 14 November 2026, produced by [`records/2026-11-14_axiom-audit-mlkem768.lean`](records/2026-11-14_axiom-audit-mlkem768.lean). On 17 December 2026 the package was rebuilt from these sources (9 jobs, exit 0: [`records/2026-12-17_lake-build.txt`](records/2026-12-17_lake-build.txt)) and the driver rerun; the output, [`records/2026-12-17_axiom-audit-mlkem768_rerun.out`](records/2026-12-17_axiom-audit-mlkem768_rerun.out), is byte-identical: SHA-256 `fa1c29fea839803b5c6452f557b33b7cfc20531cee395fb390934154467dfae8`.

The sources contain no `sorry`, `admit`, `axiom`, `native_decide`, `propext`, `Classical`, `simp` or `omega`.

## Build

```
lake build
lake env lean records/2026-11-14_axiom-audit-mlkem768.lean
```

## Dates

Sources carry their original dates of 11 October 2026; `lean/MLKEMArith.lean` carries 14 November 2026, the day line 269 was corrected to name the remainder it left open. `MANIFEST.tsv` lists SHA-256, SHA3-384 and BLAKE3 for every file; `MANIFEST.tsv.ots` is an OpenTimestamps proof over it.

## License

GPL-3.0-or-later.

ProofBundle
