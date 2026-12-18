-- SPDX-License-Identifier: Apache-2.0 OR MIT
import MLKEMKeccak
import MLKEMConsts
/-!
# ML-KEM-768 (NIST FIPS 203) — executable specification on own inductive types

Prelude only. `Zq` is a structure over `Nat` (intended `v < q`), `Poly` holds the 256 coefficients of
an element of `R_q` (coefficient domain) and the distinct type `NttPoly` holds an element of `T_q`
(NTT domain), so that `nttMul` (Algorithms 11/12) cannot be applied to coefficient-domain inputs and
coefficient arithmetic cannot be applied to NTT images without an explicit conversion (`ntt` /
`invNtt`). Byte encodings use the little-endian integer view of FIPS 203's bit strings: the bit
string of ByteEncode_d is the binary expansion of Σ_i a_i 2^(d·i), so the 32d output bytes are the
little-endian bytes of that integer (Algorithms 3–6). The derandomised internal algorithms 13–18
take d, z, m as inputs. Every heavy call (G, H, J, PRF, XOF) is reached through a staged function so
that known-answer proofs can rewrite the hash outputs with separately checked lemmas.
-/

namespace MLKEM

def q : Nat := Consts.q

/-- An element of Z_q as a residue: intended `v < q` (`Zq.wf`). -/
structure Zq where
  v : Nat

def Zq.wf (a : Zq) : Prop := a.v < q

instance : DecidableEq Zq := fun a b =>
  if h : a.v = b.v then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (congrArg Zq.v e))

namespace Zq
def add (a b : Zq) : Zq := ⟨(a.v + b.v) % q⟩
/-- `a - b` in Z_q, computed as `a + (q - b)` (no truncation for well-formed `b`). -/
def sub (a b : Zq) : Zq := ⟨(a.v + (q - b.v)) % q⟩
def mul (a b : Zq) : Zq := ⟨(a.v * b.v) % q⟩
def zero : Zq := ⟨0⟩
end Zq

def zqOf : List Nat → List Zq
  | [] => []
  | n :: ns => ⟨n⟩ :: zqOf ns

/-- ζ^BitRev7(i) for i = 0..127 (FIPS 203 Appendix A, generated). -/
def zetaList : List Zq := zqOf Consts.zetas
/-- ζ^(2·BitRev7(i)+1) for i = 0..127 (FIPS 203 Appendix A, generated). -/
def gammaList : List Zq := zqOf Consts.gammas

/-! ## Coefficient lists -/

def takeZ : Nat → List Zq → List Zq
  | 0, _ => []
  | _+1, [] => []
  | n+1, x :: xs => x :: takeZ n xs

def dropZ : Nat → List Zq → List Zq
  | 0, l => l
  | _+1, [] => []
  | n+1, _ :: xs => dropZ n xs

def zipAdd : List Zq → List Zq → List Zq
  | a :: as, b :: bs => Zq.add a b :: zipAdd as bs
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []

def zipSub : List Zq → List Zq → List Zq
  | a :: as, b :: bs => Zq.sub a b :: zipSub as bs
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []

def scale (c : Zq) : List Zq → List Zq
  | [] => []
  | a :: as => Zq.mul c a :: scale c as

def reverseZq : List Zq → List Zq → List Zq
  | [], acc => acc
  | a :: as, acc => reverseZq as (a :: acc)

def mapNat (g : Nat → Nat) : List Zq → List Zq
  | [] => []
  | a :: as => ⟨g a.v⟩ :: mapNat g as

/-- An element of R_q = Z_q[X]/(X^256 + 1) by its 256 coefficients (coefficient domain). -/
structure Poly where
  c : List Zq

/-- An element of T_q, the NTT image (Algorithm 9): 128 pairs (f̂_{2i}, f̂_{2i+1}). A distinct type from
`Poly`, so that cross-domain arithmetic is a type error. -/
structure NttPoly where
  c : List Zq

instance : DecidableEq Poly := fun a b =>
  if h : a.c = b.c then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (congrArg Poly.c e))

instance : DecidableEq NttPoly := fun a b =>
  if h : a.c = b.c then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (congrArg NttPoly.c e))

def Poly.add (f g : Poly) : Poly := ⟨zipAdd f.c g.c⟩
def Poly.sub (f g : Poly) : Poly := ⟨zipSub f.c g.c⟩
def NttPoly.add (f g : NttPoly) : NttPoly := ⟨zipAdd f.c g.c⟩

/-! ## Byte encodings (FIPS 203 Algorithms 3–6) -/

/-- Little-endian integer of a byte string (BytesToBits read as a binary expansion). -/
def bytesToNat : List Byte → Nat
  | [] => 0
  | b :: bs => b.v + 256 * bytesToNat bs

/-- The `count` little-endian bytes of `x`. -/
def natToBytes : Nat → Nat → List Byte
  | 0, _ => []
  | c+1, x => ⟨x % 256⟩ :: natToBytes c (x / 256)

/-- Σ_i a_i m^i for the coefficient list (m = 2^d). -/
def coeffsToNat (m : Nat) : List Zq → Nat
  | [] => 0
  | a :: as => a.v + m * coeffsToNat m as

/-- `count` base-`m` digits of `x`, each reduced modulo `r` (r = 2^d, or q when d = 12). -/
def natToCoeffs (m r : Nat) : Nat → Nat → List Zq
  | 0, _ => []
  | c+1, x => ⟨(x % m) % r⟩ :: natToCoeffs m r c (x / m)

/-- ByteEncode_d for d < 12 (coefficients in Z_{2^d}; coefficient domain). -/
def byteEncode (d : Nat) (f : Poly) : List Byte := natToBytes (32 * d) (coeffsToNat (2 ^ d) f.c)
/-- ByteDecode_d for d < 12. -/
def byteDecode (d : Nat) (b : List Byte) : Poly := ⟨natToCoeffs (2 ^ d) (2 ^ d) 256 (bytesToNat b)⟩
/-- ByteEncode_12 of an NTT-domain element (keys carry NTT images). -/
def byteEncode12 (f : NttPoly) : List Byte := natToBytes 384 (coeffsToNat 4096 f.c)
/-- ByteDecode_12: each 12-bit value is reduced modulo q (Algorithm 6, m = q). -/
def byteDecode12 (b : List Byte) : NttPoly := ⟨natToCoeffs 4096 q 256 (bytesToNat b)⟩

/-! ## Compression (FIPS 203 §4.2.1, eq. 4.7 / 4.8) -/

/-- Compress_d(x) = ⌈(2^d/q)·x⌉ mod 2^d with round-half-up, as ⌊(2·x·2^d + q)/(2q)⌋ mod 2^d. -/
def compressN (d x : Nat) : Nat := ((2 * x * 2 ^ d + q) / (2 * q)) % 2 ^ d
/-- Decompress_d(y) = ⌈(q/2^d)·y⌉ with round-half-up, as ⌊(2·y·q + 2^d)/2^(d+1)⌋. -/
def decompressN (d y : Nat) : Nat := (2 * y * q + 2 ^ d) / 2 ^ (d + 1)

def Poly.compress (d : Nat) (f : Poly) : Poly := ⟨mapNat (compressN d) f.c⟩
def Poly.decompress (d : Nat) (f : Poly) : Poly := ⟨mapNat (decompressN d) f.c⟩

/-- The mod-q distance |a − b mod± q|. -/
def distQ (a b : Nat) : Nat :=
  let e := (a + (q - b % q)) % q
  Nat.min e (q - e)

/-! ## Sampling (FIPS 203 Algorithms 7, 8) -/

/-- SamplePolyCBD_2 coefficients from the little-endian integer of the 128 PRF bytes: coefficient i is
(b_{4i} + b_{4i+1}) − (b_{4i+2} + b_{4i+3}) mod q. -/
def cbd2Coeffs : Nat → Nat → List Zq
  | 0, _ => []
  | c+1, x =>
      let nb := x % 16
      ⟨(nb % 2 + (nb / 2) % 2 + (q - ((nb / 4) % 2 + (nb / 8) % 2))) % q⟩ :: cbd2Coeffs c (x / 16)

def samplePolyCBD2 (b : List Byte) : Poly := ⟨cbd2Coeffs 256 (bytesToNat b)⟩

/-- Accumulator of SampleNTT: the number of accepted coefficients and the accepted list, most recent
first. -/
structure SampAcc where
  cnt : Nat
  rev : List Zq

/-- Accept candidate `d` if `d < q` and fewer than 256 coefficients have been accepted. -/
def pushCand (s : SampAcc) (d : Nat) : SampAcc :=
  if d < q then (if s.cnt < 256 then ⟨s.cnt + 1, ⟨d⟩ :: s.rev⟩ else s) else s

/-- Algorithm 7 steps 5–13 over the triples of one XOF block: d1 = C0 + 256·(C1 mod 16),
d2 = ⌊C1/16⌋ + 16·C2. The fuel is the number of triples (56 for a 168-byte block). -/
def sampleTriples : Nat → List Byte → SampAcc → SampAcc
  | 0, _, s => s
  | _+1, [], s => s
  | _+1, [_], s => s
  | _+1, [_, _], s => s
  | n+1, b0 :: b1 :: b2 :: rest, s =>
      sampleTriples n rest (pushCand (pushCand s (b0.v + 256 * (b1.v % 16))) (b1.v / 16 + 16 * b2.v))

/-- Consume XOF blocks until 256 coefficients are accepted (blocks after that are never inspected). -/
def sampleStream : List (List Byte) → SampAcc → SampAcc
  | [], s => s
  | blk :: rest, s => if s.cnt = 256 then s else sampleStream rest (sampleTriples 56 blk s)

/-- Upper bound on the number of 168-byte SHAKE128 blocks a sampler may consume (fuel). -/
def xofBlocks : Nat := 16

/-- XOF input ρ ‖ j ‖ i of Algorithm 13/14 step 6 (the bytes are j then i). -/
def xofInput (ρ : List Byte) (j i : Nat) : List Byte := ρ ++ [⟨j⟩, ⟨i⟩]

/-- SampleNTT (Algorithm 7) with the XOF realised as SHAKE128 absorbed once and squeezed blockwise. -/
def sampleNTT (seed : List Byte) : NttPoly :=
  ⟨reverseZq (sampleStream (squeezeBlocks keccakF 168 xofBlocks (absorb keccakF 168 (pad 168 0x1F seed)))
      ⟨0, []⟩).rev []⟩

/-! ## NTT and its inverse (FIPS 203 Algorithms 9, 10) -/

/-- One NTT layer with butterfly width `len` over `chunks` consecutive chunks of 2·len coefficients:
(a, b) ↦ (a + ζb, a − ζb) with one zeta per chunk. -/
def nttLayer (len : Nat) : Nat → List Zq → List Zq → List Zq
  | 0, _, f => f
  | _+1, [], f => f
  | c+1, z :: zs, f =>
      let a := takeZ len f
      let t := scale z (takeZ len (dropZ len f))
      zipAdd a t ++ (zipSub a t ++ nttLayer len c zs (dropZ (2 * len) f))

/-- One inverse layer: (a, b) ↦ (a + b, ζ·(b − a)). -/
def invLayer (len : Nat) : Nat → List Zq → List Zq → List Zq
  | 0, _, f => f
  | _+1, [], f => f
  | c+1, z :: zs, f =>
      let a := takeZ len f
      let b := takeZ len (dropZ len f)
      zipAdd a b ++ (scale z (zipSub b a) ++ invLayer len c zs (dropZ (2 * len) f))

/-- Zetas ζ^BitRev7(i) for i = start .. start+count−1. -/
def zetaSlice (start count : Nat) : List Zq := takeZ count (dropZ start zetaList)
def zetaSliceRev (start count : Nat) : List Zq := reverseZq (zetaSlice start count) []

/-- NTT (Algorithm 9): layers len = 128, 64, ..., 2 with i = 1, 2–3, 4–7, ..., 64–127. -/
def ntt (f : Poly) : NttPoly :=
  ⟨nttLayer 2 64 (zetaSlice 64 64) (nttLayer 4 32 (zetaSlice 32 32) (nttLayer 8 16 (zetaSlice 16 16)
    (nttLayer 16 8 (zetaSlice 8 8) (nttLayer 32 4 (zetaSlice 4 4) (nttLayer 64 2 (zetaSlice 2 2)
    (nttLayer 128 1 (zetaSlice 1 1) f.c))))))⟩

/-- NTT⁻¹ (Algorithm 10): layers len = 2, 4, ..., 128 with i = 127 down to 1, then scaling by 128⁻¹. -/
def invNtt (f : NttPoly) : Poly :=
  ⟨scale ⟨Consts.inv128⟩ (invLayer 128 1 (zetaSlice 1 1) (invLayer 64 2 (zetaSliceRev 2 2)
    (invLayer 32 4 (zetaSliceRev 4 4) (invLayer 16 8 (zetaSliceRev 8 8) (invLayer 8 16 (zetaSliceRev 16 16)
    (invLayer 4 32 (zetaSliceRev 32 32) (invLayer 2 64 (zetaSliceRev 64 64) f.c)))))))⟩

/-! ## Multiplication in T_q (FIPS 203 Algorithms 11, 12) -/

/-- BaseCaseMultiply on consecutive pairs with γ = ζ^(2·BitRev7(i)+1):
(c0, c1) = (a0 b0 + a1 b1 γ, a0 b1 + a1 b0). -/
def baseMul : List Zq → List Zq → List Zq → List Zq
  | a0 :: a1 :: as, b0 :: b1 :: bs, g :: gs =>
      Zq.add (Zq.mul a0 b0) (Zq.mul (Zq.mul a1 b1) g) ::
        (Zq.add (Zq.mul a0 b1) (Zq.mul a1 b0) :: baseMul as bs gs)
  | [], _, _ => []
  | [_], _, _ => []
  | _ :: _ :: _, [], _ => []
  | _ :: _ :: _, [_], _ => []
  | _ :: _ :: _, _ :: _ :: _, [] => []

/-- MultiplyNTTs (Algorithm 11); defined on `NttPoly` only. -/
def nttMul (f g : NttPoly) : NttPoly := ⟨baseMul f.c g.c gammaList⟩

/-! ## Vectors and matrices for k = 3 -/

structure Vec3 where
  v0 : Poly
  v1 : Poly
  v2 : Poly

structure NVec3 where
  v0 : NttPoly
  v1 : NttPoly
  v2 : NttPoly

/-- Â with `aIJ` = Â[i][j]. -/
structure Mat3 where
  a00 : NttPoly
  a01 : NttPoly
  a02 : NttPoly
  a10 : NttPoly
  a11 : NttPoly
  a12 : NttPoly
  a20 : NttPoly
  a21 : NttPoly
  a22 : NttPoly

def nttVec (v : Vec3) : NVec3 := ⟨ntt v.v0, ntt v.v1, ntt v.v2⟩
def invNttVec (v : NVec3) : Vec3 := ⟨invNtt v.v0, invNtt v.v1, invNtt v.v2⟩
def addVec (a b : Vec3) : Vec3 := ⟨Poly.add a.v0 b.v0, Poly.add a.v1 b.v1, Poly.add a.v2 b.v2⟩
def addNVec (a b : NVec3) : NVec3 := ⟨NttPoly.add a.v0 b.v0, NttPoly.add a.v1 b.v1, NttPoly.add a.v2 b.v2⟩

/-- Â ∘ ŝ. -/
def matVec (A : Mat3) (s : NVec3) : NVec3 :=
  ⟨NttPoly.add (NttPoly.add (nttMul A.a00 s.v0) (nttMul A.a01 s.v1)) (nttMul A.a02 s.v2),
   NttPoly.add (NttPoly.add (nttMul A.a10 s.v0) (nttMul A.a11 s.v1)) (nttMul A.a12 s.v2),
   NttPoly.add (NttPoly.add (nttMul A.a20 s.v0) (nttMul A.a21 s.v1)) (nttMul A.a22 s.v2)⟩

/-- Âᵀ ∘ ŷ. -/
def matTVec (A : Mat3) (y : NVec3) : NVec3 :=
  ⟨NttPoly.add (NttPoly.add (nttMul A.a00 y.v0) (nttMul A.a10 y.v1)) (nttMul A.a20 y.v2),
   NttPoly.add (NttPoly.add (nttMul A.a01 y.v0) (nttMul A.a11 y.v1)) (nttMul A.a21 y.v2),
   NttPoly.add (NttPoly.add (nttMul A.a02 y.v0) (nttMul A.a12 y.v1)) (nttMul A.a22 y.v2)⟩

/-- t̂ᵀ ∘ ŷ. -/
def dotNVec (t y : NVec3) : NttPoly :=
  NttPoly.add (NttPoly.add (nttMul t.v0 y.v0) (nttMul t.v1 y.v1)) (nttMul t.v2 y.v2)

def encodeVec12 (v : NVec3) : List Byte := byteEncode12 v.v0 ++ (byteEncode12 v.v1 ++ byteEncode12 v.v2)
def decodeVec12 (b : List Byte) : NVec3 :=
  ⟨byteDecode12 (takeN 384 b), byteDecode12 (takeN 384 (dropN 384 b)), byteDecode12 (takeN 384 (dropN 768 b))⟩
def encodeVec (d : Nat) (v : Vec3) : List Byte := byteEncode d v.v0 ++ (byteEncode d v.v1 ++ byteEncode d v.v2)
def decodeVec (d : Nat) (b : List Byte) : Vec3 :=
  ⟨byteDecode d (takeN (32 * d) b), byteDecode d (takeN (32 * d) (dropN (32 * d) b)),
   byteDecode d (takeN (32 * d) (dropN (64 * d) b))⟩
def compressVec (d : Nat) (v : Vec3) : Vec3 := ⟨Poly.compress d v.v0, Poly.compress d v.v1, Poly.compress d v.v2⟩
def decompressVec (d : Nat) (v : Vec3) : Vec3 :=
  ⟨Poly.decompress d v.v0, Poly.decompress d v.v1, Poly.decompress d v.v2⟩

/-- Â[i][j] = SampleNTT(ρ ‖ j ‖ i) (Algorithm 13 steps 3–7). -/
def genMatrix (ρ : List Byte) : Mat3 :=
  ⟨sampleNTT (xofInput ρ 0 0), sampleNTT (xofInput ρ 1 0), sampleNTT (xofInput ρ 2 0),
   sampleNTT (xofInput ρ 0 1), sampleNTT (xofInput ρ 1 1), sampleNTT (xofInput ρ 2 1),
   sampleNTT (xofInput ρ 0 2), sampleNTT (xofInput ρ 1 2), sampleNTT (xofInput ρ 2 2)⟩

/-! ## Hash functions of FIPS 203 §4.1 -/

/-- PRF_2(s, b) = SHAKE256(s ‖ b, 64·2 bytes). -/
def prf2 (s : List Byte) (b : Nat) : List Byte := shake256 (s ++ [⟨b⟩]) 128
def hashH (m : List Byte) : List Byte := sha3_256 m
def hashG (m : List Byte) : List Byte := sha3_512 m
def hashJ (m : List Byte) : List Byte := shake256 m 32

/-! ## K-PKE (FIPS 203 Algorithms 13–15) -/

structure KeyPair where
  ek : List Byte
  dk : List Byte

instance : DecidableEq KeyPair := fun a b =>
  if h : a.ek = b.ek ∧ a.dk = b.dk then
    isTrue (by cases a; cases b; cases h with | intro h1 h2 => cases h1; cases h2; rfl)
  else isFalse (fun e => h (by cases e; exact ⟨rfl, rfl⟩))

/-- Algorithm 13 steps 16–21 given Â and the six PRF outputs. -/
def kpkeKeyGen4 (ρ : List Byte) (A : Mat3) (p0 p1 p2 p3 p4 p5 : List Byte) : KeyPair :=
  let s := nttVec ⟨samplePolyCBD2 p0, samplePolyCBD2 p1, samplePolyCBD2 p2⟩
  let e := nttVec ⟨samplePolyCBD2 p3, samplePolyCBD2 p4, samplePolyCBD2 p5⟩
  ⟨encodeVec12 (addNVec (matVec A s) e) ++ ρ, encodeVec12 s⟩

/-- Algorithm 13 steps 3–15: Â from ρ, s and e from PRF(σ, 0..5). -/
def kpkeKeyGen3 (ρ σ : List Byte) : KeyPair :=
  kpkeKeyGen4 ρ (genMatrix ρ) (prf2 σ 0) (prf2 σ 1) (prf2 σ 2) (prf2 σ 3) (prf2 σ 4) (prf2 σ 5)

def kpkeKeyGen2 (ρσ : List Byte) : KeyPair := kpkeKeyGen3 (takeN 32 ρσ) (dropN 32 ρσ)

/-- K-PKE.KeyGen(d): (ρ, σ) = G(d ‖ k) with k = 3. -/
def kpkeKeyGen (d : List Byte) : KeyPair := kpkeKeyGen2 (hashG (d ++ [⟨3⟩]))

/-- Algorithm 14 steps 9–23 given t̂, Â, the seven PRF outputs and the message. -/
def kpkeEncrypt4 (t : NVec3) (A : Mat3) (p0 p1 p2 p3 p4 p5 p6 : List Byte) (m : List Byte) : List Byte :=
  let y := nttVec ⟨samplePolyCBD2 p0, samplePolyCBD2 p1, samplePolyCBD2 p2⟩
  let e1 : Vec3 := ⟨samplePolyCBD2 p3, samplePolyCBD2 p4, samplePolyCBD2 p5⟩
  let e2 := samplePolyCBD2 p6
  let u := addVec (invNttVec (matTVec A y)) e1
  let mu := Poly.decompress 1 (byteDecode 1 m)
  let v := Poly.add (Poly.add (invNtt (dotNVec t y)) e2) mu
  encodeVec 10 (compressVec 10 u) ++ byteEncode 4 (Poly.compress 4 v)

/-- Algorithm 14 steps 2–8: t̂ from its encoding, Â from ρ, y, e1, e2 from PRF(r, 0..6). -/
def kpkeEncrypt3 (tBytes ρ m r : List Byte) : List Byte :=
  kpkeEncrypt4 (decodeVec12 tBytes) (genMatrix ρ) (prf2 r 0) (prf2 r 1) (prf2 r 2) (prf2 r 3) (prf2 r 4)
    (prf2 r 5) (prf2 r 6) m

/-- K-PKE.Encrypt(ek, m, r). -/
def kpkeEncrypt (ek m r : List Byte) : List Byte := kpkeEncrypt3 (takeN 1152 ek) (dropN 1152 ek) m r

/-- K-PKE.Decrypt(dk, c) (Algorithm 15): c1 = 960 bytes (d_u = 10), c2 = 128 bytes (d_v = 4). -/
def kpkeDecrypt (dk c : List Byte) : List Byte :=
  let u := decompressVec 10 (decodeVec 10 (takeN 960 c))
  let v := Poly.decompress 4 (byteDecode 4 (dropN 960 c))
  let s := decodeVec12 dk
  let w := Poly.sub v (invNtt (dotNVec s (nttVec u)))
  byteEncode 1 (Poly.compress 1 w)

/-! ## ML-KEM internal algorithms (FIPS 203 Algorithms 16–18, derandomised) -/

def keyGen3 (ek dkPke z : List Byte) : KeyPair := ⟨ek, dkPke ++ (ek ++ (hashH ek ++ z))⟩
def keyGen2 (kp : KeyPair) (z : List Byte) : KeyPair := keyGen3 kp.ek kp.dk z
/-- ML-KEM.KeyGen_internal(d, z): dk = dk_PKE ‖ ek ‖ H(ek) ‖ z. -/
def keyGen (d z : List Byte) : KeyPair := keyGen2 (kpkeKeyGen d) z

structure EncapsOut where
  K : List Byte
  c : List Byte

instance : DecidableEq EncapsOut := fun a b =>
  if h : a.K = b.K ∧ a.c = b.c then
    isTrue (by cases a; cases b; cases h with | intro h1 h2 => cases h1; cases h2; rfl)
  else isFalse (fun e => h (by cases e; exact ⟨rfl, rfl⟩))

def encaps2 (Kr ek m : List Byte) : EncapsOut := ⟨takeN 32 Kr, kpkeEncrypt ek m (dropN 32 Kr)⟩
/-- ML-KEM.Encaps_internal(ek, m): (K, r) = G(m ‖ H(ek)), c = K-PKE.Encrypt(ek, m, r). -/
def encaps (ek m : List Byte) : EncapsOut := encaps2 (hashG (m ++ hashH ek)) ek m

/-- Algorithm 18 steps 9–10: implicit rejection. -/
def decaps5 (K' c' Kbar c : List Byte) : List Byte := if c' = c then K' else Kbar
def decaps4 (Kr m' ekPke z c : List Byte) : List Byte :=
  decaps5 (takeN 32 Kr) (kpkeEncrypt ekPke m' (dropN 32 Kr)) (hashJ (z ++ c)) c
def decaps3 (m' ekPke h z c : List Byte) : List Byte := decaps4 (hashG (m' ++ h)) m' ekPke z c
def decaps2 (dkPke ekPke h z c : List Byte) : List Byte := decaps3 (kpkeDecrypt dkPke c) ekPke h z c
/-- ML-KEM.Decaps_internal(dk, c): dk = dk_PKE (1152) ‖ ek (1184) ‖ H(ek) (32) ‖ z (32). -/
def decaps (dk c : List Byte) : List Byte :=
  decaps2 (takeN 1152 dk) (takeN 1184 (dropN 1152 dk)) (takeN 32 (dropN 2336 dk)) (dropN 2368 dk) c

/-! ## Input checks (FIPS 203 §7.2, §7.3) as Bool-valued validators -/

def beqBytes : List Byte → List Byte → Bool
  | a :: as, b :: bs => Nat.beq a.v b.v && beqBytes as bs
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Encapsulation key check: length 384k + 32 and the modulus check
ByteEncode_12(ByteDecode_12(ek[0:384k])) = ek[0:384k]. -/
def ekCheck (ek : List Byte) : Bool :=
  Nat.beq ek.length 1184 && beqBytes (encodeVec12 (decodeVec12 (takeN 1152 ek))) (takeN 1152 ek)

/-- Ciphertext length check: 32(d_u·k + d_v) = 1088 bytes. -/
def ctCheck (c : List Byte) : Bool := Nat.beq c.length 1088

/-- Decapsulation key check: length 768k + 96 and the hash check H(ek) = dk[768k+32 : 768k+64]. -/
def dkCheck (dk : List Byte) : Bool :=
  Nat.beq dk.length 2400 && beqBytes (hashH (takeN 1184 (dropN 1152 dk))) (takeN 32 (dropN 2336 dk))

def decapsCheck (dk c : List Byte) : Bool := ctCheck c && dkCheck dk

/-- Result of a checked operation. -/
inductive Checked (α : Type) where
  | ok : α → Checked α
  | reject : Checked α

instance {α : Type} [DecidableEq α] : DecidableEq (Checked α) := fun a b =>
  match a, b with
  | Checked.ok x, Checked.ok y =>
      if h : x = y then isTrue (by cases h; rfl)
      else isFalse (fun e => h (by cases e; rfl))
  | Checked.ok _, Checked.reject => isFalse (fun e => by cases e)
  | Checked.reject, Checked.ok _ => isFalse (fun e => by cases e)
  | Checked.reject, Checked.reject => isTrue rfl

/-- Encaps with the §7.2 input check. -/
def encapsChecked (ek m : List Byte) : Checked EncapsOut :=
  if ekCheck ek = true then Checked.ok (encaps ek m) else Checked.reject

/-- Decaps with the §7.3 input checks. -/
def decapsChecked (dk c : List Byte) : Checked (List Byte) :=
  if decapsCheck dk c = true then Checked.ok (decaps dk c) else Checked.reject

/-! ## Coefficient-domain multiplication (for the domain-discipline theorem) -/

def nthZ : List Zq → Nat → Zq
  | [], _ => Zq.zero
  | x :: _, 0 => x
  | _ :: xs, i+1 => nthZ xs i

/-- Σ_{i ≤ k} a_i b_{k−i} (schoolbook convolution term; `i` counts down from k). -/
def convTerm (a b : List Zq) (k : Nat) : Nat → Zq
  | 0 => Zq.mul (nthZ a 0) (nthZ b k)
  | i+1 => Zq.add (Zq.mul (nthZ a (i+1)) (nthZ b (k - (i+1)))) (convTerm a b k i)

/-- Coefficient k of a·b in Z_q[X]/(X^256 + 1): Σ_{i+j=k} a_i b_j − Σ_{i+j=k+256} a_i b_j. -/
def negacyclicCoeff (a b : List Zq) (k : Nat) : Zq :=
  Zq.sub (convTerm a b k k) (convTerm (dropZ (k + 1) a) (takeZ (k + 1) (dropZ (255 - k) (b ++ [Zq.zero]))) 255 255)

def negacyclicCoeffs (a b : List Zq) : Nat → List Zq
  | 0 => []
  | k+1 => negacyclicCoeffs a b k ++ [negacyclicCoeff a b k]

/-- Schoolbook negacyclic product in R_q (coefficient domain). -/
def polyMul (f g : Poly) : Poly := ⟨negacyclicCoeffs f.c g.c 256⟩

/-- Relabel coefficients as if they were an NTT image (the mistake the types prevent). -/
def relabelAsNtt (f : Poly) : NttPoly := ⟨f.c⟩

end MLKEM
