"""Check names, safety flags and selected proof dependencies in the real export.
For dependency paths follow constants in the recorded theorem and definition
values. This supplements the kernel checks and is not a type checker.
"""
import json,sys,hashlib
from pathlib import Path
if not __debug__: raise SystemExit('Enable assertions')
p=Path(sys.argv[1])
expected=set("""ZF.Code.Finite.Numbered.zc_numbered_iff EncodingAudit.zc_numbered
EncodingAudit.zc_all_numbered EncodingAudit.checked_iff_forced EncodingAudit.named_checked
EncodingAudit.relative Direct.DB.FiniteWitness.stratified_iff Direct.DB.NamedAudit.named_comprehension
ZCNF.zc_con_nf ZCNF.zc_all_codings""".split())
names={0:''}
expr={}
types={}
values={}
theorems=set()
axioms=set()
count=0
with p.open('rb') as stream:
    for line in stream:
        assert b'"isUnsafe":true' not in line
        d=json.loads(line)
        if 'in' in d:
            a=d.get('str',d.get('num'))
            pre=names[a['pre']]
            label=a['str'] if 'str' in a else str(a['i'])
            names[d['in']]=pre+'.'+label if pre else label
        elif 'ie' in d:
            idx=d['ie']
            if 'const' in d: e=names[d['const']['name']]
            elif 'app' in d: e=(d['app']['fn'],d['app']['arg'])
            elif 'proj' in d: e=(d['proj']['struct'],)
            elif 'letE' in d: e=tuple(d['letE'][i] for i in ['value','body','type'])
            elif 'lam' in d or 'forallE' in d:
                q=d.get('lam',d.get('forallE'))
                e=(q['body'],q['type'])
            else:
                assert set(d)&{'sort','bvar','natVal','strVal'}
                e=()
            expr[idx]=e
        elif 'axiom' in d: axioms.add(names[d['axiom']['name']])
        elif 'def' in d or 'thm' in d or 'opaque' in d:
            q=d.get('def',d.get('thm',d.get('opaque')))
            n=names[q['name']]
            if 'thm' in d: theorems.add(n)
            if 'def' in d:
                assert q['safety']=='safe',n
                count+=1
            values[n]=q['value']
            types[n]=q['type']
assert axioms=={'Classical.choice','propext','Quot.sound'},axioms
assert expected<=theorems,expected-theorems
print('Export SHA256',hashlib.sha256(p.read_bytes()).hexdigest())
print('Export axioms',', '.join(sorted(axioms)))
print(len(expected),'named theorem entries present,',count,'safe definitions, no unsafe flags')
def dependencies(n):
    found=set()
    seen=set()
    stack=[values[n]]
    while stack:
        u=stack.pop()
        if u in seen: continue
        seen.add(u)
        v=expr[u]
        if isinstance(v,str):
            if v not in found and v in values: stack.append(values[v])
            found.add(v)
        else: stack.extend(v)
    return found
def eqtype(n,tree):
    def match(k,t):
        v=expr[k]
        if type(t)==str: return v==t
        return type(v)==tuple and len(v)==len(t) and all(match(x,y) for x,y in zip(v,t))
    assert match(types[n],tree),n
    print('Verified type',n,tree)
zc=('ZF.Proves','ZF.PureZC')
base='ZF.Code.NFConsistency'
nu='ZF.Code.Finite.Numbered.'
rk='ZF.Code.Finite.Ranked.'
cmp=nu+'zc_numbered_iff'
target=nu+'NoNumberedProof'
eqtype('ZCNF.zc_con_nf',(zc,base))
eqtype(cmp,(zc,(('ZF.SetAx.bic',base),target)))
eqtype('EncodingAudit.zc_numbered',(zc,target))
eqtype('EncodingAudit.zc_all_numbered',(zc,'EncodingAudit.AllNumbered'))
for n,cs in {
    cmp:[nu+'enumerate',rk+'sound_any',rk+'proof_closed','ZF.complete'],
    'EncodingAudit.zc_numbered':[cmp,'ZCNF.zc_con_nf'],
    'EncodingAudit.zc_all_numbered':['ZCNF.zc_all_codings',nu+'each_coding'],
    'ZCNF.zc_con_nf':['ZCNF.zc_internal_model','ZCNF.zc_internal_basis','ZCNF.zc_internal_games','ZCNF.zc_record_comparison','ZF.Code.zc_finish','ZF.Code.zc_soundness'],
    'EncodingAudit.named_checked':['Direct.DB.NamedAudit.translate','Direct.DB.FiniteWitness.derives_iff'],
    'EncodingAudit.checked_iff_forced':['ZF.Code.derivation_iff_forced','Direct.DB.FiniteWitness.derives_iff']
    }.items():
    ds=dependencies(n)
    assert set(cs)<=ds,(n,set(cs)-ds)
    assert not (ds&{'ZCNF.graphDB','ZCNF.zc_each_bound','ZCNF.zc_omega_models','ZF.Code.Finite.nonstandard_gap','ZF.Code.Finite.omega_correct','sorryAx'})
    if n==cmp:
        assert not [t for t in ds if t.startswith('ZCNF.') or t in [rk+'zc_ranked_iff','ZF.Code.Finite.reach_closed','ZF.Code.Finite.zc_trace_iff','ZF.Code.Finite.trace_iff']]
        print('No use of ZCNF endpoints or the pre-existing trace equivalence in the new comparison.')
    print('Confirmed dependencies of',n,', '.join(cs))
