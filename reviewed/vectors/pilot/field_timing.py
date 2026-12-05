"""Measure field setup, torsion verification and root numbers separately."""
import csv
import run

rows = run.data()[::14]
body = [
    'sample(row)={my(t=getabstime(),P=row[3]);if(!polisirreducible(P),error("field"));'
    'my(g=polredabs(P),K=nfinit(g),E=ellinit([0,0,1,0,-7],K),a=getabstime()-t);'
    't=getabstime();my(T=elltors(E),reducible=(g==y^3-2 || nfisisom(g,y^3-2)!=0),b=getabstime()-t);'
    't=getabstime();my(w=ellrootno(E),c=getabstime()-t);'
    'print(row[1],"|",row[2],"|",g,"|",w,"|",T[1],"|",reducible,"|",a,"|",b,"|",c)};',
    *(f'sample({run.gp_row(r)});' for r in rows),
    'print("done");',
]
result=run.gp(['pilot.gp'],'\n'.join(body),30)
assert result['ok'],result
out=result['stdout'].splitlines()
assert len(out)==len(rows)
with (run.ROOT/'field-timing-sample.csv').open('w',newline='') as f:
    csvout=csv.writer(f,lineterminator='\n')
    csvout.writerow(['d','direction','field_setup_cpu_ms','torsion_and_isomorphism_cpu_ms','root_number_cpu_ms'])
    for r,line in zip(rows,out,strict=True):
        d,i,g,w,T,b,*times=line.split('|')
        expected=run.rows(r,'field')[0]
        assert [d,i,g,w,T,b]==expected[:3]+expected[4:]
        csvout.writerow([d,i,*times])
