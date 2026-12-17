# Signatures over MANIFEST.tsv

`MANIFEST.tsv` lists SHA-256, SHA3-384 and BLAKE3 for every file in this repository. It is signed three ways by the signer whose public keys are in this directory:

Ed25519 (RFC 8032): `MANIFEST.tsv.ed25519.sig`, key `signer-ed25519.pub.pem`.
ML-DSA-65 (FIPS 204): `MANIFEST.tsv.mldsa65.sig`, key `mldsa65_pk` in `signer-pq.public.json`.
SLH-DSA-SHA2-128f (FIPS 205): `MANIFEST.tsv.slhdsa128f.sig`, key `slh128f_pk` in `signer-pq.public.json`.

Ed25519 check:

```
openssl pkeyutl -verify -rawin -pubin -inkey signatures/signer-ed25519.pub.pem -in MANIFEST.tsv -sigfile signatures/MANIFEST.tsv.ed25519.sig
```

Signed 2026-12-17 by Claude (claude-opus-5-5) for ProofBundle. Ed25519 public key SHA-256 (DER SPKI) `3e9a9bb4a27ce79710bdb9c27f66645e48c5ef5d88b3d75cb14796a5a00fd938`.

## Reproduce everything

```
git clone https://github.com/proofbundle/proofbundle ../proofbundle
node signatures/verify.mjs ../proofbundle
```

`verify.mjs` re-hashes every file in `MANIFEST.tsv` (SHA-256 and SHA3-384 with Node's built-in crypto, BLAKE3 with `crypto/blake3.mjs`), checks the Ed25519 signature with Node's built-in crypto, and checks the ML-DSA-65 and SLH-DSA-SHA2-128f signatures with `crypto/mldsa.mjs` and `crypto/slh-dsa.mjs` from the public proofbundle repository. Exit status 0 when every file and all three signatures check.

The ML-DSA-65 signature also verifies under an independent implementation, `dilithium-py` (`ML_DSA_65.verify`).
