"""Summarize certified direction results and the surviving sextic classes."""
from ast import literal_eval
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
from statistics import median, quantiles
import sys
import batch
import run
import search
import sieve

ROOT=run.ROOT
EXCLUDED='excluded by '


def twist_bounds():
    with (ROOT.parent/'extend/line-fields.csv').open() as source:
        return {int(r['d']): {int(item.split(':',1)[0]):literal_eval(item.split(':',1)[1])
                for item in r['certificates'].replace(' | ',' ').replace(', ',',').split()}
                for r in csv.DictReader(source) if r['kind']=='square'}


def output_direction(r, twist):
    d=int(r['d'])
    fld=run.rows(r,'field')
    a,b=batch.bounds(r)
    U=batch.upper_bound(r)
    L=int(batch.point_rank(r))
    root=int(fld[0][4]) if fld else None
    poly=fld[0][2] if fld else ''
    point=search.points(r,batch.POINT_PHASES)
    witness=search.points(r,['sat']) or point
    orders=run.rows(r,'one_small')+run.rows(r,'one')
    maxrows=run.rows(r,'maximal')
    pairs=run.rows(r,'pair')
    core=[]
    status='bound not certified'
    argument=''
    if U is not None:
        assert L<=U,(r,L,U)
        status='rank interval unresolved'
        if U==0:
            status=EXCLUDED+'rank zero'
            argument='certified Fermat rank zero eliminates every scalene line in the direction'
        elif L>=2:
            status='rank two or more'
        elif U==L==1:
            status='rank one but sieve inconclusive'
            core=sieve.short_core(sieve.relative(orders),sieve.valuation_possible)
            if not core:
                core=sieve.combined_core(orders,maxrows)
            if core:
                status=EXCLUDED+'one-line sieve'
                argument='empty relative-index constraints for a single scalene line'
            elif r['a_E']=='1':
                core=sieve.mod_core(pairs,True)
                if core:
                    status=EXCLUDED+'two-line sieve'
                    argument='no pair of same-field scalene lines at a common zero mark on the forced axis'
        elif not L and root==-1 and U in (1,2):
            status='rank one expected but no point found'
    twist_data={}
    if r['kind']=='square':
        twist_data={int(r[k]):twist[d][int(r[k])] for k in ('m','companion')}
        if any(hi==0 for _,hi in twist_data.values()) and not status.startswith(EXCLUDED):
            status=EXCLUDED+'square twist'
            argument='one rational CM eigenspace has rank zero, using shapes §5 and extend/line-fields.csv'
    certainty='PROVEN' if status.startswith(EXCLUDED) or L>=2 else 'OPEN'
    parity='agrees' if U==L and root==(-1)**L else 'disagrees' if U==L else ''
    return {**r,'field_polynomial':poly,'field_discriminant':fld[0][3] if fld else '',
            'torsion_order':fld[0][5] if fld else '', 'rank_lower':L,'rank_upper_3':a,
            'rank_upper_2':b,'rank_upper':U,'root_number':root,'root_number_exact_rank_check':parity,
            'certainty':certainty,'status':status,'decisive_primes':' '.join(map(str,core)),
            'argument':argument,'exact_point':point[0] if point else '',
            'sieve_witness':witness[0] if witness and (orders or maxrows or pairs) else '',
            'square_twist_bounds':json.dumps(twist_data) if twist_data else '',
            'single_line_order_rows':json.dumps(sieve.relative(orders)) if orders and not core else '',
            'single_line_residue_rows':json.dumps(sieve.modular(maxrows)) if maxrows and not core else '',
            'shared_mark_residue_rows':json.dumps(sieve.modular(pairs)) if pairs and not core else ''}


def output_class(ds):
    first=ds[0]
    status=first['status']
    forced=first['a_E']=='1'
    take=['field_polynomial','rank_lower','rank_upper_3','rank_upper_2','rank_upper','root_number','decisive_primes',
          'single_line_order_rows','single_line_residue_rows','shared_mark_residue_rows']
    if forced:
        values={key:first[key] for key in take}
        arg=first['argument']
    else:
        status=(EXCLUDED+'all directions' if all(r['status'].startswith(EXCLUDED) for r in ds)
                else 'non-forced directions remain')
        arg=('every projective direction rejects a single scalene line, and every distinct grid has at least five scalene lines'
             if status.startswith(EXCLUDED) else 'each direction tested on its own; no common zero-mark hypothesis')
        values={key:json.dumps({r['direction']:r[key] for r in ds if r[key]!=''}) for key in take}
    return {**{k:first[k] for k in ['d','a_E','a_F','rational_rank']},'directions':len(ds),**values,
            'certainty':'PROVEN' if status.startswith(EXCLUDED) or status=='rank two or more' else 'OPEN',
            'status':status,'argument':arg}


def write(path, records):
    with path.open('w',newline='') as f:
        out=csv.DictWriter(f,records[0],lineterminator='\n')
        out.writeheader()
        out.writerows(records)


def cost_records(directions):
    for r in directions:
        for path in sorted((ROOT/'jobs').iterdir()):
            result=run.record(r,path.name)
            if result:
                cpu = (result.get('cpu') or 0) + sum(x['cpu'] or 0 for x in result.get('previous',[]))
                wall = (result.get('wall') or 0) + sum(x['wall'] or 0 for x in result.get('previous',[]))
                yield dict(d=r['d'],direction=r['direction'],forced=r['a_E']=='1',phase=path.name,
                           cpu_seconds=round(cpu,6),wall_seconds=round(wall,6),completed=result['ok'],
                           past_attempts=len(result.get('previous',[])))


def main():
    low,high=map(int,sys.argv[1:]) if len(sys.argv)>1 else (200,1000)
    selected=[r for r in run.data() if low<abs(int(r['d']))<=high]
    twists=twist_bounds()
    directions=[output_direction(r,twists) for r in selected]
    groups=defaultdict(list)
    for r in directions:
        groups[r['d']].append(r)
    classes=[output_class(subset) for subset in groups.values()]
    write(ROOT/'direction-results.csv',directions)
    write(ROOT/'classes.csv',classes)
    write(ROOT/'remaining.csv',[{k:r[k] for k in ('d','a_E','a_F','rational_rank','status')}
                                for r in classes if not r['status'].startswith(EXCLUDED)])
    cost=list(cost_records(selected))
    write(ROOT/'timings.csv',cost)
    phases = {
        'field_and_root_number': {'field'}, 'three_descent': {'three'}, 'two_descent': {'two'},
        'point_search_and_independence': set(batch.POINT_PHASES)|{'covers','ind','ind_extra'},
        'one_line_sieve': {'sat','one_small','one','maximal'}, 'two_line_sieve': {'pair'},
    }
    class_times = defaultdict(Counter)
    by_phase = {stage:phase for phase,stages in phases.items() for stage in stages}
    for r in cost:
        class_times[r['d']][by_phase[r['phase']]] += r['cpu_seconds']
    write(ROOT/'class-timings.csv',[
        {'d':d, **{phase:round(class_times[d][phase],6) for phase in phases},
         'cpu_total':round(sum(class_times[d].values()),6)} for d in groups])
    stats=[]
    for population in ('forced','non-forced','all'):
        for phase in sorted({r['phase'] for r in cost}):
            vals=[r['cpu_seconds'] for r in cost if r['phase']==phase and
                  (population=='all' or r['forced']==(population=='forced'))]
            if vals:
                stats.append(dict(population=population,phase=phase,attempted=len(vals),cpu_total=round(sum(vals),3),
                                  cpu_mean=round(sum(vals)/len(vals),3),cpu_median=round(median(vals),3),
                                  cpu_p90=round(quantiles(vals,n=10,method='inclusive')[-1] if len(vals)>1 else vals[0],3),
                                  cpu_max=round(max(vals),3)))
    write(ROOT/'cost-summary.csv',stats)
    for label, rs in [('forced',[r for r in classes if r['a_E']=='1']),
                      ('non-forced',[r for r in classes if r['a_E']!='1']),('directions',directions)]:
        print(label,len(rs),Counter(r['status'] for r in rs))
    print('Exact rank sign disagreements',[(r['d'],r['direction']) for r in directions if r['root_number_exact_rank_check']=='disagrees'])


if __name__=='__main__':
    main()
