"""Check names, safety flags and selected proof dependencies in the real export.
For dependency paths follow constants in the recorded theorem and definition
values. This supplements the kernel checks and is not a type checker.
"""
import json,sys,hashlib
from pathlib import Path
if not __debug__: raise SystemExit('Enable assertions')
p=Path(sys.argv[1])
expected=set(Path('checks/endpoints.txt').read_text().split())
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
for thm,path in {
'ZCNF.zc_con_nf':['ZCNF.zc_internal_model','ZCNF.zc_internal_basis','ZCNF.zc_internal_games','ZCNF.zc_record_comparison','ZF.Record.bothDirections','ZF.Code.zc_finish','ZF.Code.zc_soundness','ZF.Bridge.zc_basis_model','ZF.Bridge.zc_games_basis'],
'ZCNF.zc_all_codings':['ZCNF.zc_internal_basis','ZF.Bridge.zc_basis_all','ZF.Bridge.omitEverywhere','ZF.Bridge.modelsEverywhere'],
'ZCNF.zc_internal_basis':['ZF.Relabel.uniform','ZF.Skolem.shrinkFinite','ZF.Prod.passage','ZF.Skolem.basis'],
'ZCNF.zc_record_comparison':['ZF.Record.Probe.injection','ZF.Record.upper_injection','ZF.Record.options','ZF.Alphabet.pack','ZF.Record.Chart.orbit'],
'ZCNF.zc_internal_games':['ZF.Factor.recordProfiles','ZF.Factor.actions','ZF.Hom.Tail.local_shift','ZF.Hom.cantor','ZF.Compare.allGames','ZF.Compare.comparisons'],
'ZCNF.zc_internal_model':['ZF.Code.Norm.basisToAlgebra','ZF.Code.Lift.levels','ZF.Code.Norm.normalize','ZF.Code.Norm.Available.sectionExists','ZF.Code.Norm.Available.project','ZF.Code.realize_relation'],
'ZCNF.zc_fixed_fragment':['ZCNF.graphDB','ZF.Code.Finite.fixed_fragment','ZF.Code.zc_coding','ZF.Code.Finite.zc_all_elementary'],
'ZCNF.zc_each_bound':['ZCNF.graphDB','ZF.Code.Finite.each_bound'],
'ZCNF.graphDB':['ZFF.Small.NF.boundedModel','Direct.DB.no_refutation_of_graph'],
'ZFF.Small.NF.boundedModel':['ZFF.Small.bounded_family','ZFF.Small.cappedBoundedFactor','ZFF.Small.from_tables'],
'ZCNF.zc_omega_models':['ZCNF.graphDB','ZF.Code.Finite.omega_correct','ZF.Code.Finite.coverTrees'],
'ZCNF.zc_successor_iff':['ZCNF.graphDB','ZF.Code.Finite.zc_step_iff','ZF.Code.Finite.safe_all'],
'ZF.Code.zc_links_to_consistency':['ZF.Code.zc_links_to_relation','ZF.Code.zc_relation_consistency'],
'ZF.Arena.pure_horizon':['ZF.Arena.horizon','ZF.Ray.graph','ZF.Arena.arenaWindow']
}.items():
    ds=dependencies(thm)
    assert set(path)<=ds,(thm,set(path)-ds)
    print('Confirmed proof dependencies of',thm,', '.join(path))

ds=dependencies("ZCNF.zc_con_nf")
blocked={"ZCNF.graphDB","ZCNF.zc_each_bound","ZCNF.zc_omega_models","ZCNF.zc_successor_iff","ZF.Code.Finite.nonstandard_gap","ZF.Code.Finite.omega_correct","ZF.Code.Finite.fixed_fragment"}
assert not (ds&blocked),ds&blocked
assert not [n for n in ds if n.startswith("ZFF.") or n == "sorryAx"]
print("Uniform consistency proof uses neither the external ZFF proof nor the earlier cutoff and standardness lemmas.")

# Verify the two theorem types by reading the raw expression graph. Reject
# even a propositionally equivalent substitute in place of the named goal.
def signature(n, target):
    typ=expr[types[n]]
    if not (isinstance(typ,tuple) and len(typ)==2):
        raise ValueError('Missing application at '+n)
    left,goal=typ
    app=expr[left]
    if not (isinstance(app,tuple) and len(app)==2):
        raise ValueError('Incorrect head at '+n)
    got=(expr[app[0]],expr[app[1]],expr[goal])
    assert got==('ZF.Proves','ZF.PureZC',target),(n,got)
    print('Exact exported type of',n,'is',*got)
signature('ZCNF.zc_con_nf','ZF.Code.NFConsistency')
signature('ZCNF.zc_all_codings','ZF.Bridge.AllCodings')
signature('ZCNF.zc_internal_model','ZF.Code.BoundedModel')
signature('ZCNF.zc_internal_games','ZF.Compare.Games')
try:
    signature('ZCNF.zc_con_nf','ZF.Code.Finite.NoRefutation')
except AssertionError:
    print('Control passed. Rejected the distinct NoRefutation formula in place of NFConsistency.')
else:
    raise AssertionError('Changed goal unexpectedly matched')
