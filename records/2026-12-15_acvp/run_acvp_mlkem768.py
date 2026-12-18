"""Run the bundle's ML-KEM-768 specification (via the compiled harness) on every
ML-KEM-768 test case in the NIST ACVP internalProjection files and compare byte-for-byte."""
import json, subprocess, sys, time

V = 'ground-truths/acvp/'
EXE = '.lake/build/bin/evalharness'
kg = json.load(open(V + 'ML-KEM-keyGen-FIPS203.internalProjection.json'))
ed = json.load(open(V + 'ML-KEM-encapDecap-FIPS203.internalProjection.json'))

cases = []  # (label, input line, checker)
for g in kg['testGroups']:
    if g['parameterSet'] != 'ML-KEM-768':
        continue
    for t in g['tests']:
        exp = (t['ek'].lower() + ' ' + t['dk'].lower())
        cases.append((f"keyGen tc{t['tcId']}", f"K {t['d']} {t['z']}", exp))
for g in ed['testGroups']:
    if g['parameterSet'] != 'ML-KEM-768':
        continue
    fn = g['function']
    for t in g['tests']:
        if fn == 'encapsulation':
            cases.append((f"encaps tc{t['tcId']}", f"E {t['ek']} {t['m']}", t['k'].lower() + ' ' + t['c'].lower()))
        elif fn == 'decapsulation':
            cases.append((f"decaps tc{t['tcId']} ({t['reason']})", f"D {t['dk']} {t['c']}", t['k'].lower()))
        elif fn == 'encapsulationKeyCheck':
            cases.append((f"ekCheck tc{t['tcId']} ({t['reason']})", f"EC {t['ek']}", 'true' if t['testPassed'] else 'false'))
        elif fn == 'decapsulationKeyCheck':
            cases.append((f"dkCheck tc{t['tcId']} ({t['reason']})", f"DC {t['dk']}", 'true' if t['testPassed'] else 'false'))

only = sys.argv[1] if len(sys.argv) > 1 else None
if only:
    cases = [c for c in cases if c[0].startswith(only)]

p = subprocess.Popen([EXE], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
npass = nfail = 0
for label, line, exp in cases:
    t0 = time.time()
    p.stdin.write(line + '\n'); p.stdin.flush()
    got = p.stdout.readline().strip()
    ok = got == exp
    npass += ok; nfail += (not ok)
    print(f"{'PASS' if ok else 'FAIL'}  {label}  {time.time()-t0:.2f}s", flush=True)
    if not ok:
        print(f"   expected {exp[:96]}...\n   got      {got[:96]}...", flush=True)
p.stdin.close(); p.wait()
print(f"TOTAL {len(cases)}  PASS {npass}  FAIL {nfail}")
