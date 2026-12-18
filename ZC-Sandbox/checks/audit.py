"""Review the endpoint axiom reports and the six pairs of replay diagnostics."""
from pathlib import Path
import re, sys
if not __debug__:
    raise SystemExit('Enable Python assertions')
logs = Path(sys.argv[1])
review = (logs/'review.log').read_text()
names = Path('checks/endpoints.txt').read_text().split()
assert len(set(names)) == len(names) == 80
assert 'error:' not in review and 'sorryAx' not in review
for n in names:
    match = re.search(r"^'"+re.escape(n)+r"' depends on axioms: \[([^\]]*)\]$",review,re.M)
    assert match and set(match[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}, n
print('80 endpoint axiom reports within the permitted set')
semantic = (logs/'semantic.log').read_text()
assert 'error:' not in semantic and 'sorryAx' not in semantic
for n in ['axiom_inventory','membership_only','same_horizon','common_images','every_coding','bad_successor','finite_denial','exact_conclusion','all_rounds','every_internal_tree','models_and_domains','unconditional_successor','no_obstruction','fixed_uniform']:
    assert "'ZF.CheckZC."+n+"'" in semantic
print('Fourteen project-specific semantic checks reported')
assert (logs/'invalid.log').read_text().count('Rejected by type mismatch') == 10
print('Ten invalid inferences rejected by type mismatch')
positive = {'leanchecker':('kernel','accepts the solution'),'leanchecker-paranoid':('paranoid','accepts the solution'),
  'lean4lean':('lean4lean','checked '),'nanoda_bin':('nanoda','with no errors'),
  'con-leche':('con-leche','declarations (--verified)'),'con-ron':('con-ron','declarations (--verified)')}
digests=set()
for n,(stem,signal) in positive.items():
    pos = (logs/(stem+'.log')).read_text()
    assert signal in pos, n
    if n=='lean4lean':
        for t in names: assert ('adding thmDecl '+t) in pos.splitlines(), t
    neg = (logs/'negative'/(n+'-negative.txt')).read_text()
    digests.add(re.search(r'input_sha256 (\w+)',neg)[1])
    assert signal not in neg
    if n == 'nanoda_bin':
        assert neg.startswith(n+' exit=101 ') and 'assertion failed: self.def_eq(u, v)' in neg, n
    else:
        assert neg.startswith(n+' exit=1 ') and 'type mismatch' in neg.lower() and 'ZCNF.zc_con_nf' in neg,n
    print(n, 'accepted export and rejected damaged proof')
assert len(digests)==1
print('Identical damaged input SHA256',digests.pop())
