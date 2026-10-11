-- SPDX-License-Identifier: GPL-3.0-or-later
import MLKEMTablesX
import MLKEMTablesA
import MLKEMKeccakConsts
/-!
# Keccak-f[1600] and the SHA-3 / SHAKE sponges (NIST FIPS 202) on own inductive types

Prelude only. Bytes and 64-bit lanes are own structures over `Nat`; bitwise XOR/AND are
byte-table lookups (`ByteTables.TX`/`TA`, 8 lookups per lane), complement is `mask64 - x`,
rotation is shift/add. The state is a structure of 25 lanes `aXY` = A[x, y] (FIPS 202 §3.1.2,
lane index x + 5y in the byte string). The 24 rounds are run by an iterator parametrized over an
abstract round function so that its unfolding lemmas never force the kernel to expand a round on a
symbolic state (docs/LEAN_GATE_CONVENTIONS.md rule 5). No pattern arm is a catch-all over several
constructor shapes.
-/

namespace MLKEM

/-- A byte: intended `v < 256` (`Byte.wf`). -/
structure Byte where
  v : Nat

/-- A 64-bit lane: intended `v < 2^64` (`W64.wf`). -/
structure W64 where
  v : Nat

def Byte.wf (b : Byte) : Prop := b.v < 256
def W64.wf (w : W64) : Prop := w.v < 18446744073709551616

instance : DecidableEq Byte := fun a b =>
  if h : a.v = b.v then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (congrArg Byte.v e))

instance : DecidableEq W64 := fun a b =>
  if h : a.v = b.v then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (congrArg W64.v e))

def M64 : Nat := 18446744073709551616
def mask64 : Nat := 18446744073709551615

/-- Row `a` of the byte XOR table: the 256 entries (a, 0..255), 2048 bits of `ByteTables.TX`.
The match on `a` makes the kernel evaluate the index to a literal before the row is extracted, so the
row term is the same closed expression at every use and its (64 KiB) shift is computed once per row
and served from the kernel's whnf cache; each per-lookup shift then acts on a 256-byte number. -/
def rowX : Nat → Nat
  | 0 => ByteTables.TX % 2 ^ 2048
  | n+1 => (ByteTables.TX >>> (2048 * (n + 1))) % 2 ^ 2048
/-- Row `a` of the byte AND table (`ByteTables.TA`). -/
def rowA : Nat → Nat
  | 0 => ByteTables.TA % 2 ^ 2048
  | n+1 => (ByteTables.TA >>> (2048 * (n + 1))) % 2 ^ 2048
/-- Byte XOR via table lookup: entry (a,b) at bit offset 8*(a*256+b) of `ByteTables.TX`. Both indices
are matched so that the lookup term is a closed literal expression (cached per byte pair). -/
def xorB : Nat → Nat → Nat
  | 0, 0 => rowX 0 % 256
  | 0, m+1 => (rowX 0 >>> (8 * (m + 1))) % 256
  | n+1, 0 => rowX (n + 1) % 256
  | n+1, m+1 => (rowX (n + 1) >>> (8 * (m + 1))) % 256
/-- Byte AND via table lookup: entry (a,b) at bit offset 8*(a*256+b) of `ByteTables.TA`. -/
def andB : Nat → Nat → Nat
  | 0, 0 => rowA 0 % 256
  | 0, m+1 => (rowA 0 >>> (8 * (m + 1))) % 256
  | n+1, 0 => rowA (n + 1) % 256
  | n+1, m+1 => (rowA (n + 1) >>> (8 * (m + 1))) % 256

def xor64n (a b : Nat) : Nat :=
  xorB (a % 256) (b % 256)
  + 256 * (xorB ((a >>> 8) % 256) ((b >>> 8) % 256)
  + 256 * (xorB ((a >>> 16) % 256) ((b >>> 16) % 256)
  + 256 * (xorB ((a >>> 24) % 256) ((b >>> 24) % 256)
  + 256 * (xorB ((a >>> 32) % 256) ((b >>> 32) % 256)
  + 256 * (xorB ((a >>> 40) % 256) ((b >>> 40) % 256)
  + 256 * (xorB ((a >>> 48) % 256) ((b >>> 48) % 256)
  + 256 * xorB ((a >>> 56) % 256) ((b >>> 56) % 256)))))))

def and64n (a b : Nat) : Nat :=
  andB (a % 256) (b % 256)
  + 256 * (andB ((a >>> 8) % 256) ((b >>> 8) % 256)
  + 256 * (andB ((a >>> 16) % 256) ((b >>> 16) % 256)
  + 256 * (andB ((a >>> 24) % 256) ((b >>> 24) % 256)
  + 256 * (andB ((a >>> 32) % 256) ((b >>> 32) % 256)
  + 256 * (andB ((a >>> 40) % 256) ((b >>> 40) % 256)
  + 256 * (andB ((a >>> 48) % 256) ((b >>> 48) % 256)
  + 256 * andB ((a >>> 56) % 256) ((b >>> 56) % 256)))))))

namespace W64
def xor (a b : W64) : W64 := ⟨xor64n a.v b.v⟩
def and (a b : W64) : W64 := ⟨and64n a.v b.v⟩
/-- Bitwise complement of a well-formed lane. -/
def not (a : W64) : W64 := ⟨mask64 - a.v⟩
/-- Rotate left by `n` (0 ≤ n < 64): `ROT(x, n)` of FIPS 202; the two parts are bit-disjoint for
well-formed lanes (for n = 0 the right shift by 64 vanishes and the left part is `x`). -/
def rotl (x : W64) (n : Nat) : W64 := ⟨(x.v >>> (64 - n)) + ((x.v <<< n) % M64)⟩
def zero : W64 := ⟨0⟩
end W64

/-- The 5x5 lane state A[x, y] (FIPS 202 §3.1.2); field `aXY` is A[x, y]. -/
structure KState where
  a00 : W64
  a10 : W64
  a20 : W64
  a30 : W64
  a40 : W64
  a01 : W64
  a11 : W64
  a21 : W64
  a31 : W64
  a41 : W64
  a02 : W64
  a12 : W64
  a22 : W64
  a32 : W64
  a42 : W64
  a03 : W64
  a13 : W64
  a23 : W64
  a33 : W64
  a43 : W64
  a04 : W64
  a14 : W64
  a24 : W64
  a34 : W64
  a44 : W64

def emptyState : KState :=
  ⟨W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero, W64.zero⟩

def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i+1 => nthNat xs i

def nthW : List W64 → Nat → W64
  | [], _ => W64.zero
  | x :: _, 0 => x
  | _ :: xs, i+1 => nthW xs i

/-! ## Step mappings (FIPS 202 §3.2) -/

def xor5 (a b c d e : W64) : W64 := W64.xor (W64.xor (W64.xor (W64.xor a b) c) d) e

/-- θ (Algorithm 1): C[x] = ⊕_y A[x,y]; D[x] = C[x-1] ⊕ ROT(C[x+1], 1); A'[x,y] = A[x,y] ⊕ D[x]. -/
def theta (s : KState) : KState :=
  let c0 := xor5 s.a00 s.a01 s.a02 s.a03 s.a04
  let c1 := xor5 s.a10 s.a11 s.a12 s.a13 s.a14
  let c2 := xor5 s.a20 s.a21 s.a22 s.a23 s.a24
  let c3 := xor5 s.a30 s.a31 s.a32 s.a33 s.a34
  let c4 := xor5 s.a40 s.a41 s.a42 s.a43 s.a44
  let d0 := W64.xor c4 (W64.rotl c1 1)
  let d1 := W64.xor c0 (W64.rotl c2 1)
  let d2 := W64.xor c1 (W64.rotl c3 1)
  let d3 := W64.xor c2 (W64.rotl c4 1)
  let d4 := W64.xor c3 (W64.rotl c0 1)
  ⟨W64.xor s.a00 d0, W64.xor s.a10 d1, W64.xor s.a20 d2, W64.xor s.a30 d3, W64.xor s.a40 d4, W64.xor s.a01 d0, W64.xor s.a11 d1, W64.xor s.a21 d2, W64.xor s.a31 d3, W64.xor s.a41 d4, W64.xor s.a02 d0, W64.xor s.a12 d1, W64.xor s.a22 d2, W64.xor s.a32 d3, W64.xor s.a42 d4, W64.xor s.a03 d0, W64.xor s.a13 d1, W64.xor s.a23 d2, W64.xor s.a33 d3, W64.xor s.a43 d4, W64.xor s.a04 d0, W64.xor s.a14 d1, W64.xor s.a24 d2, W64.xor s.a34 d3, W64.xor s.a44 d4⟩

/-- ρ (Algorithm 2): A'[x,y] = ROT(A[x,y], r[x,y]) with the Table 2 offsets (mod 64). -/
def rho (s : KState) : KState :=
  ⟨W64.rotl s.a00 KeccakConsts.r00, W64.rotl s.a10 KeccakConsts.r10, W64.rotl s.a20 KeccakConsts.r20, W64.rotl s.a30 KeccakConsts.r30, W64.rotl s.a40 KeccakConsts.r40, W64.rotl s.a01 KeccakConsts.r01, W64.rotl s.a11 KeccakConsts.r11, W64.rotl s.a21 KeccakConsts.r21, W64.rotl s.a31 KeccakConsts.r31, W64.rotl s.a41 KeccakConsts.r41, W64.rotl s.a02 KeccakConsts.r02, W64.rotl s.a12 KeccakConsts.r12, W64.rotl s.a22 KeccakConsts.r22, W64.rotl s.a32 KeccakConsts.r32, W64.rotl s.a42 KeccakConsts.r42, W64.rotl s.a03 KeccakConsts.r03, W64.rotl s.a13 KeccakConsts.r13, W64.rotl s.a23 KeccakConsts.r23, W64.rotl s.a33 KeccakConsts.r33, W64.rotl s.a43 KeccakConsts.r43, W64.rotl s.a04 KeccakConsts.r04, W64.rotl s.a14 KeccakConsts.r14, W64.rotl s.a24 KeccakConsts.r24, W64.rotl s.a34 KeccakConsts.r34, W64.rotl s.a44 KeccakConsts.r44⟩

/-- π (Algorithm 3): A'[x,y] = A[(x + 3y) mod 5, x]. -/
def pi (s : KState) : KState :=
  ⟨s.a00, s.a11, s.a22, s.a33, s.a44, s.a30, s.a41, s.a02, s.a13, s.a24, s.a10, s.a21, s.a32, s.a43, s.a04, s.a40, s.a01, s.a12, s.a23, s.a34, s.a20, s.a31, s.a42, s.a03, s.a14⟩

/-- χ (Algorithm 4): A'[x,y] = A[x,y] ⊕ (¬A[x+1,y] ∧ A[x+2,y]). -/
def chi (s : KState) : KState :=
  ⟨W64.xor s.a00 (W64.and (W64.not s.a10) s.a20), W64.xor s.a10 (W64.and (W64.not s.a20) s.a30), W64.xor s.a20 (W64.and (W64.not s.a30) s.a40), W64.xor s.a30 (W64.and (W64.not s.a40) s.a00), W64.xor s.a40 (W64.and (W64.not s.a00) s.a10), W64.xor s.a01 (W64.and (W64.not s.a11) s.a21), W64.xor s.a11 (W64.and (W64.not s.a21) s.a31), W64.xor s.a21 (W64.and (W64.not s.a31) s.a41), W64.xor s.a31 (W64.and (W64.not s.a41) s.a01), W64.xor s.a41 (W64.and (W64.not s.a01) s.a11), W64.xor s.a02 (W64.and (W64.not s.a12) s.a22), W64.xor s.a12 (W64.and (W64.not s.a22) s.a32), W64.xor s.a22 (W64.and (W64.not s.a32) s.a42), W64.xor s.a32 (W64.and (W64.not s.a42) s.a02), W64.xor s.a42 (W64.and (W64.not s.a02) s.a12), W64.xor s.a03 (W64.and (W64.not s.a13) s.a23), W64.xor s.a13 (W64.and (W64.not s.a23) s.a33), W64.xor s.a23 (W64.and (W64.not s.a33) s.a43), W64.xor s.a33 (W64.and (W64.not s.a43) s.a03), W64.xor s.a43 (W64.and (W64.not s.a03) s.a13), W64.xor s.a04 (W64.and (W64.not s.a14) s.a24), W64.xor s.a14 (W64.and (W64.not s.a24) s.a34), W64.xor s.a24 (W64.and (W64.not s.a34) s.a44), W64.xor s.a34 (W64.and (W64.not s.a44) s.a04), W64.xor s.a44 (W64.and (W64.not s.a04) s.a14)⟩

/-- ι (Algorithm 6): A'[0,0] = A[0,0] ⊕ RC[ir]. -/
def iota (ir : Nat) (s : KState) : KState :=
  ⟨W64.xor s.a00 ⟨nthNat KeccakConsts.RC ir⟩, s.a10, s.a20, s.a30, s.a40, s.a01, s.a11, s.a21, s.a31, s.a41, s.a02, s.a12, s.a22, s.a32, s.a42, s.a03, s.a13, s.a23, s.a33, s.a43, s.a04, s.a14, s.a24, s.a34, s.a44⟩

/-- Rnd(A, ir) = ι(χ(π(ρ(θ(A)))), ir) (FIPS 202 §3.3). -/
def round (ir : Nat) (s : KState) : KState := iota ir (chi (pi (rho (theta s))))

/-- `iterRounds f i n s` applies `f i`, `f (i+1)`, ..., `f (i+n-1)` in turn. The step is a parameter
so that the one-step unfolding lemmas are checked with an opaque round (rule 5). -/
def iterRounds (f : Nat → KState → KState) : Nat → Nat → KState → KState
  | _, 0, s => s
  | i, n+1, s => iterRounds f (i+1) n (f i s)

/-- Keccak-f[1600] = Keccak-p[1600, 24]: rounds ir = 0..23 (Algorithm 7 with l = 6, nr = 24). -/
def keccakF (s : KState) : KState := iterRounds round 0 24 s

/-! ## Byte strings and the sponge (FIPS 202 §3.1, §4, §6) -/

def zeros : Nat → List Byte
  | 0 => []
  | n+1 => ⟨0⟩ :: zeros n

def takeN : Nat → List Byte → List Byte
  | 0, _ => []
  | _+1, [] => []
  | n+1, x :: xs => x :: takeN n xs

def dropN : Nat → List Byte → List Byte
  | 0, l => l
  | _+1, [] => []
  | n+1, _ :: xs => dropN n xs

/-- Bytes from a list of naturals (well-formed iff each < 256). -/
def bytesOf : List Nat → List Byte
  | [] => []
  | n :: ns => ⟨n⟩ :: bytesOf ns

/-- A lane from at most eight little-endian bytes (FIPS 202 §3.1.2: bit 8i+j of the lane is bit j
of byte i; missing bytes are zero). -/
def laneOfBytes : List Byte → W64
  | [] => W64.zero
  | b :: bs => ⟨b.v + 256 * (laneOfBytes bs).v⟩

/-- Eight little-endian bytes of a lane. -/
def laneBytes (w : W64) : List Byte :=
  [⟨w.v % 256⟩, ⟨(w.v >>> 8) % 256⟩, ⟨(w.v >>> 16) % 256⟩, ⟨(w.v >>> 24) % 256⟩,
   ⟨(w.v >>> 32) % 256⟩, ⟨(w.v >>> 40) % 256⟩, ⟨(w.v >>> 48) % 256⟩, ⟨(w.v >>> 56) % 256⟩]

/-- Split a byte string into lanes of eight bytes; `fuel` bounds the recursion. -/
def lanesOfBytes : Nat → List Byte → List W64
  | 0, _ => []
  | _+1, [] => []
  | n+1, b :: bs => laneOfBytes (takeN 8 (b :: bs)) :: lanesOfBytes n (dropN 8 (b :: bs))

def bytesOfLanes : List W64 → List Byte
  | [] => []
  | w :: ws => laneBytes w ++ bytesOfLanes ws

/-- Lanes in string order (x + 5y). -/
def lanesToList (s : KState) : List W64 :=
  [s.a00, s.a10, s.a20, s.a30, s.a40, s.a01, s.a11, s.a21, s.a31, s.a41, s.a02, s.a12, s.a22, s.a32, s.a42, s.a03, s.a13, s.a23, s.a33, s.a43, s.a04, s.a14, s.a24, s.a34, s.a44]

def listToState (l : List W64) : KState :=
  ⟨nthW l 0, nthW l 1, nthW l 2, nthW l 3, nthW l 4, nthW l 5, nthW l 6, nthW l 7, nthW l 8, nthW l 9, nthW l 10, nthW l 11, nthW l 12, nthW l 13, nthW l 14, nthW l 15, nthW l 16, nthW l 17, nthW l 18, nthW l 19, nthW l 20, nthW l 21, nthW l 22, nthW l 23, nthW l 24⟩

/-- XOR a (shorter) list of block lanes into the leading state lanes. -/
def xorLanes : List W64 → List W64 → List W64
  | s :: ss, b :: bs => W64.xor s b :: xorLanes ss bs
  | s :: ss, [] => s :: ss
  | [], _ :: _ => []
  | [], [] => []

/-- Absorb one block of `rate` bytes (the padded block is XORed into the first rate/8 lanes). -/
def absorbBlock (s : KState) (blk : List Byte) : KState :=
  listToState (xorLanes (lanesToList s) (lanesOfBytes 25 blk))

/-- Split a byte string into `rate`-byte blocks; `fuel` bounds the recursion. -/
def blocksAux (rate : Nat) : Nat → List Byte → List (List Byte)
  | 0, _ => []
  | _+1, [] => []
  | n+1, b :: bs => takeN rate (b :: bs) :: blocksAux rate n (dropN rate (b :: bs))

def blocksOf (rate : Nat) (l : List Byte) : List (List Byte) := blocksAux rate (l.length / rate + 1) l

/-- Absorb the blocks in turn, permuting with `f` after each. The step is a parameter so that the
one-step unfolding lemma `foldAbsorb_cons` is checked by the kernel with an opaque permutation. -/
def foldAbsorb (f : KState → KState) : List (List Byte) → KState → KState
  | [], s => s
  | b :: bs, s => foldAbsorb f bs (f (absorbBlock s b))

def absorb (f : KState → KState) (rate : Nat) (padded : List Byte) : KState :=
  foldAbsorb f (blocksOf rate padded) emptyState

/-- The first `rate` bytes of the state string. -/
def stateBytes (rate : Nat) (s : KState) : List Byte := takeN rate (bytesOfLanes (lanesToList s))

/-- `n` output blocks: the state bytes of `s`, `f s`, `f (f s)`, ... (the last permutation is never
forced: `squeezeBlocks f rate 0 _ = []` by the match on the fuel). -/
def squeezeBlocks (f : KState → KState) (rate : Nat) : Nat → KState → List (List Byte)
  | 0, _ => []
  | n+1, s => stateBytes rate s :: squeezeBlocks f rate n (f s)

def concatBytes : List (List Byte) → List Byte
  | [] => []
  | b :: bs => b ++ concatBytes bs

def squeeze (f : KState → KState) (rate : Nat) (s : KState) (outLen : Nat) : List Byte :=
  takeN outLen (concatBytes (squeezeBlocks f rate ((outLen + rate - 1) / rate) s))

/-- pad10*1 with the domain-separation bits prepended (FIPS 202 §5.1, §6.1-6.2): the suffix bits
and the first padding 1 form the byte `dom` (0x06 for SHA3, 0x1F for SHAKE), the final 1 is 0x80;
when a single padding byte is left they merge into `dom + 0x80`. -/
def pad (rate dom : Nat) (m : List Byte) : List Byte :=
  let r := rate - m.length % rate
  if r = 1 then m ++ [⟨dom + 128⟩] else m ++ (⟨dom⟩ :: zeros (r - 2)) ++ [⟨128⟩]

/-- SPONGE[Keccak-f[1600], pad10*1, 8·rate](m ‖ suffix, 8·outLen). -/
def sponge (rate dom : Nat) (m : List Byte) (outLen : Nat) : List Byte :=
  squeeze keccakF rate (absorb keccakF rate (pad rate dom m)) outLen

/-- SHA3-256 (rate 1088 bits = 136 bytes, suffix 01). -/
def sha3_256 (m : List Byte) : List Byte := sponge 136 0x06 m 32
/-- SHA3-512 (rate 576 bits = 72 bytes, suffix 01). -/
def sha3_512 (m : List Byte) : List Byte := sponge 72 0x06 m 64
/-- SHAKE128 (rate 1344 bits = 168 bytes, suffix 1111). -/
def shake128 (m : List Byte) (outLen : Nat) : List Byte := sponge 168 0x1F m outLen
/-- SHAKE256 (rate 1088 bits = 136 bytes, suffix 1111). -/
def shake256 (m : List Byte) (outLen : Nat) : List Byte := sponge 136 0x1F m outLen

end MLKEM
