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
