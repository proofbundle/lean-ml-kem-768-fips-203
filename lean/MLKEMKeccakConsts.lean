-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Generated from the hashed NIST.FIPS.202.pdf
-- (see ground-truths/MLKEMKeccakConsts.provenance.json); do not edit.
namespace MLKEM.KeccakConsts
/-- Round constants RC[0..23] (FIPS 202 Algorithm 6 step 3, bits from the LFSR rc(t) of Algorithm 5). -/
def RC : List Nat := [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a, 0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
/-- Rotation offsets of rho for lane (x, y) (FIPS 202 Table 2), reduced modulo the lane size 64. -/
def r00 : Nat := 0
def r10 : Nat := 1
def r20 : Nat := 62
def r30 : Nat := 28
def r40 : Nat := 27
def r01 : Nat := 36
def r11 : Nat := 44
def r21 : Nat := 6
def r31 : Nat := 55
def r41 : Nat := 20
def r02 : Nat := 3
def r12 : Nat := 10
def r22 : Nat := 43
def r32 : Nat := 25
def r42 : Nat := 39
def r03 : Nat := 41
def r13 : Nat := 45
def r23 : Nat := 15
def r33 : Nat := 21
def r43 : Nat := 8
def r04 : Nat := 18
def r14 : Nat := 2
def r24 : Nat := 61
def r34 : Nat := 56
def r44 : Nat := 14
end MLKEM.KeccakConsts
