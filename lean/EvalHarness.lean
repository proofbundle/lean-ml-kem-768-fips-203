-- Evaluation harness for the ACVP run in records/2026-12-15_acvp/. Not part of the library.
-- Reads lines "OP hex [hex]" from stdin and prints the specification's output as hex.
-- It decides nothing: comparison against the NIST ACVP expected values is done outside it.
import MLKEM
open MLKEM

def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

partial def hexToBytes : List Char → List Byte
  | a :: b :: rest => ⟨hexVal a * 16 + hexVal b⟩ :: hexToBytes rest
  | _ => []

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

def bytesToHex (bs : List Byte) : String :=
  String.join (bs.map fun b => String.mk [hexDigit (b.v / 16), hexDigit (b.v % 16)])

def hb (s : String) : List Byte := hexToBytes s.toList

def runLine (line : String) : String :=
  match line.trim.splitOn " " with
  | ["K", d, z] => let kp := keyGen (hb d) (hb z); bytesToHex kp.ek ++ " " ++ bytesToHex kp.dk
  | ["E", ek, m] => let o := encaps (hb ek) (hb m); bytesToHex o.K ++ " " ++ bytesToHex o.c
  | ["D", dk, c] => bytesToHex (decaps (hb dk) (hb c))
  | ["EC", ek] => toString (ekCheck (hb ek))
  | ["DC", dk] => toString (dkCheck (hb dk))
  | ["CC", c] => toString (ctCheck (hb c))
  | _ => "BADLINE"

partial def loop (h : IO.FS.Stream) (o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  if line.trim.isEmpty then loop h o else
  o.putStrLn (runLine line)
  o.flush
  loop h o

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
