"""Structural cross-check for the pinned Horn clauses. No evaluation of Lean code."""
from pathlib import Path
import re
src=Path(__file__).resolve().parent.parent/'ZC-Sandbox'
rules=(src/'ZF/Rules.lean').read_text()
step=(src/'NF/LeastStep.lean').read_text()
labels={
'syntax': 'zero successor bottom equality membership implication exists empty_context extend_context head tail empty_inclusion extend_inclusion',
'env': 'zero_map push_type lift instantiate comprehension_map raise',
'map': 'constant_zero push_zero push_successor lift_zero lift_successor inst_zero inst_successor delta_selected delta_other raising',
'rename': 'bottom equality membership implication under_binder empty_context extend_context strat_bottom strat_equality strat_membership strat_implication strat_binder',
'proof': 'assumption weakening substitution cut explosion reductio implication_intro implication_elim exists_intro exists_elim reflexivity equality_replace extensionality comprehension'}
def need(b,detail):
    if not b: raise ValueError(detail)
def blocks(src,name):
    r=src.split('def '+name+' : Prop :=',1)[1].split('\ndef ',1)[0]
    return [' '.join(c.strip().split()) for c in r.strip().split('∧')]
def audit(rules,step,verbose=False):
    ground=[]; tests=[]; n=0
    for name,ls in labels.items():
        xs=blocks(rules,name+'Rules')
        ys=blocks(step,name+'Step')
        need(len(xs)==len(ys)==len(ls.split()),'group count '+name)
        for tag,r,s in zip(ls.split(),xs,ys):
            n+=1
            need(s.replace('e.','d.')==r and s.count('e.')==1,'step mismatch '+tag)
            if r.startswith('(∀ '):
                v,body=r[3:-1].split(', ',1)
                vs=set(v.split())
            else:
                vs=set(); body=r
            *prem,end=body.split(' → ')
            need(end.startswith('d.'),'missing conclusion '+tag)
            pos=[p for p in prem if p.startswith('d.')]
            side=[p for p in prem if not p.startswith('d.')]
            need(vs<=set(re.findall(r'\b[a-z]\b',' '.join(pos))) - {'s','d'},'unbound '+tag)
            if not pos: ground.append(n)
            if side: tests.append((n,side))
            if verbose: print(f'{n:02d}  {name:6} {tag:19} {len(pos)} premise(s)   {r}')
    need(ground==[1,3,8,14,19],ground)
    need(tests==[(28,['j ≠ i'])],tests)
    need(n==55,n)
    if verbose:
        print('All 55 clauses match. Every variable occurs in a positive premise.')
        print('Ground clauses',ground,'side test',tests)
audit(rules,step,True)
for r,s in [(rules.replace('d.pr g (extF s)','d.pr g (o s)'),step),
            (rules.replace('∀ i, d.num i → d.num','∀ i z, d.num i → d.num'),
             step.replace('∀ i, d.num i → e.num','∀ i z, d.num i → e.num')),
            (rules.replace('j ≠ i → ',''),step.replace('j ≠ i → ',''))]:
    try: audit(r,s)
    except ValueError as e: print('Rejected test alteration',e)
    else: raise SystemExit('Missed alteration')
