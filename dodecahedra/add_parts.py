# Adds up the outputs of tile_transitive_second -mode=test for lists that were tested in parts.
# usage: python add_parts.py FILE...    one file for each list, holding the outputs of all its parts one after the other
import re, sys
KEYS = [('gluings', r'  gluings (\d+) '), ('symbols with hom', r' symbols with hom (\d+) '), ('homomorphisms', r' symbols with hom \d+ homs (\d+) '),
        ('degree one, homomorphisms', r' degree one (\d+) homs'), ('degree one, symbols', r' degree one \d+ homs (\d+) symbols'), ('LEFT', r' LEFT (\d+) symbols')]
tot = [0]*len(KEYS); good = True
for f in sys.argv[1:]:
    at = 0; read = 0; s = [0]*len(KEYS); name = f.replace('\\', '/').split('/')[-1]; L = open(f).read().splitlines()
    for i, l in enumerate(L):
        m = re.match(r'S\d+ records (\d+)\.\.\d+ tested (\d+) of (\d+) read', l)
        if not m: continue
        a, n, read = map(int, m.groups())
        if a != at: good = False; print(name, 'GAP: the part starts at record', a, 'and not at', at)
        at = a + n; s = [x + int(re.search(k, L[i+1]).group(1)) for x, (_, k) in zip(s, KEYS)]
        stopped = any(x.startswith('STOPPED') for x in L[max(0, i-1):i])
    if at != read or stopped: good = False; print(name, 'NOT COMPLETE: tested up to record', at)
    print(name, 'records', at, ', '.join('%s %d' % (k, x) for (k, _), x in zip(KEYS, s))); tot = [x + y for x, y in zip(tot, s)]
print('TOTAL', ', '.join('%s %d' % (k, x) for (k, _), x in zip(KEYS, tot))); print('all lists complete:', good)
