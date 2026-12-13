# The 2,720 listed classes, read from the statement of salez_892371480 in Solution.lean (main),
# and compared with salez7Listed0..2 in ErdosStraus/Salez7/Base.lean.  usage: extract_listed.py Solution.lean Base.lean > listed.txt
import re, sys
s = open(sys.argv[1]).read(); i = s.index('theorem salez_892371480'); st = s[i:s.index(':=', i)]
part = st[st.index('∉'):]; nums = [int(x) for x in re.findall(r'\d+', part[part.index('['):part.index(']')])]
b = open(sys.argv[2]).read(); B = []
for nm in ['salez7Listed0', 'salez7Listed1', 'salez7Listed2']:
    k = b.index('def ' + nm); B += [int(x) for x in re.findall(r'\d+', b[b.index('[', k):b.index(']', k)])]
assert len(nums) == len(set(nums)) == 2720 and set(B) == set(nums), "listed classes differ"
print('\n'.join(map(str, sorted(nums))))
