"""Compare the referee's independently computed sieve rows with the authors' inert.txt / other.txt."""
from pathlib import Path
from ast import literal_eval
Z=Path(__file__).resolve().parent.parent/'zerorow'
H=Path(__file__).resolve().parent
theirs={}
for r in (Z/'inert.txt').read_text().splitlines():
    a=r.split('|'); theirs[int(a[0]),int(a[1]),int(a[2])]=(3,int(a[5]),int(a[6]),literal_eval(a[7]))
for r in (Z/'other.txt').read_text().splitlines():
    a=r.split('|'); theirs[int(a[0]),int(a[1]),int(a[2])]=(int(a[3]),int(a[5]),int(a[6]),literal_eval(a[7]))
mine={}
for r in (H/'mysieve_rows.txt').read_text().splitlines():
    a=r.split('|'); k=(int(a[0]),int(a[1]),int(a[2]))
    mine[k]=literal_eval(a[3]) if a[3].startswith('[') else a[3]
bad=flexdiff=0
for k,t in sorted(theirs.items()):
    m=mine.get(k)
    if m is None or isinstance(m,str): print('no result',k,m,'theirs',t); bad+=1; continue
    f,fl,g,hs,nl=m
    if f!=t[0] or g!=t[2] or sorted(hs)!=sorted(t[3]): print('DIFF',k,'mine',m,'theirs',t); bad+=1
    if fl!=t[1]: flexdiff+=1; print('flex flag differs',k,'mine',fl,'theirs',t[1],'orders mine',hs,'theirs',t[3])
print('rows compared',len(theirs),'| mismatches in (type, g, set of h):',bad,'| flex-flag differences:',flexdiff)
