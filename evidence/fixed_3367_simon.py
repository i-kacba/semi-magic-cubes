"""Bound the time spent on a certified number-field 2-descent attempt."""
from pathlib import Path
import subprocess
import tempfile
from urllib.request import urlretrieve

REVISION = '981d7d71a2738778c9e3fb4fdf67a0fd3ce0c19c'
RAW = f'https://raw.githubusercontent.com/sagemath/sage/{REVISION}/src/sage/ext_data/pari/simon'


def run(h, radicand, scaling, first, second):
    body = f'''
default(nbthreads,1);
default_ell(2);
F=bnfinit(y^3-{radicand},1);
if(!bnfcertify(F),error("uncertified cubic field"));
print("certified cubic field ",F.pol);
tau=Mod({scaling}*y,F.pol);
a=4*(35929-{h})/{h};
E=[0,9,0,-6*a,a^2];
P(u,t)=[a*tau*u/(u+tau)^2,a*(2*t+{h}-u^3)/(u+tau)^3];
points=[P({first[0]},{first[1]}),P({second[0]},{second[1]})];
if(!vecmin([ellisoncurve(ellinit(E,F),q)|q<-points]),error("point verification failed"));
R=bnfellrank(F,E,points);
print("CERTIFIED 2-DESCENT ",R);
quit
'''
    print('h, cubic carrier:', h, radicand, flush=True)
    try:
        result = subprocess.run(['gp', '-q', '-f', '-s', '256M'], text=True, input=read_packages+body,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=25,
                                cwd=scratch)
        print(result.stdout, end='', flush=True)
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b'').decode(), end='', flush=True)
        print('Timed out at 25 s.', flush=True)


with tempfile.TemporaryDirectory(prefix='fixed3367-simon-', dir='src') as scratch:
    for name in ('ellQ', 'ell', 'qfsolve', 'resultant3'):
        path = Path(scratch) / f'{name}.gp'
        urlretrieve(f'{RAW}/{name}.gp', path)
        if name == 'ell':
            lines = path.read_text().splitlines(keepends=True)
            for i, line in enumerate(lines):
                if ' = bnfinit(' in line:
                    variable = line.split(' = bnfinit(')[0].strip()
                    lines[i] += f'  if(!bnfcertify({variable}),error("uncertified field in Simon descent"));\n'
            path.write_text(''.join(lines))
    read_packages = ''.join(f'read("{name}.gp");\n' for name in ('ellQ', 'ell', 'qfsolve', 'resultant3'))
    for h, d, scaling, first, second in (
        (721, 721, 1, ('6/11',8), ('120/17',3375)),
        (35208, 163, 6, ('-297/2',-35937), ('-544/15',-39304)),
    ):
        run(h, d, scaling, first, second)
