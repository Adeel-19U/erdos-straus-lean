"""Initial segments S_k = {3, 5, ..., p_k}: BFF rules, template, and hill-climbed rules at the limit; exact certify."""
import sys, time
from families import *
from shearer_slab import Zpoly, ev
PR = [3,5,7,11,13,17,19,23,29,31]
for k in range(3, int(sys.argv[1]) + 1):
    primes = PR[:k]; t = time.time()
    out = []
    for name, R in (('id', []), ('BFF', bff_rules(k)), ('template', template(primes))):
        out.append('%s %.5f' % (name, score(primes, R)))
    R, zf = search(primes, [bff_rules(k), template(primes), []], seed=k)
    z, ok, P = certify(primes, R)
    print(k, primes[-1], ' | '.join(out), '| best %.6f' % zf, 'EXACT-OK' if ok else 'not excluded',
          'Z(1)=%s' % z if ok else '', '| rules:', desc(primes, R), '(%.0fs)' % (time.time()-t), flush=True)
