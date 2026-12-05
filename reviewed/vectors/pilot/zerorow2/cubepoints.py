"""Convert balanced homogeneous coordinates back into the fixed integral basis."""
from pathlib import Path
from ast import literal_eval
import sys
cases={-182:(3,[-8299,-2814,-903],[4625,-1092,525]),-157:(4,[68347,3378,-19221],[523,96,51]),-109:(8,[19,0,-3],[163,-54,21])}
src=Path('../zerorow/exploration/balanced.txt').read_text().splitlines()
trans={int(line.split('|')[0]):literal_eval(line.split('|')[2]) for line in src}
for name in sys.argv[1:]:
    for row in Path(name).read_text().splitlines():
        d,*z=map(int,row.split())
        i,a,b=cases[d]
        vals=[[sum(z[3*j+k]*M[k][v] for k in range(3)) for v in range(3)] for j,M in enumerate(trans[d])]
        print(f'covertrace(data[{i}],{[a,b,*vals]});')
print('quit')
