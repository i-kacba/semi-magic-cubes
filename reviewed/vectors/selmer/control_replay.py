"""Replay the eight-cube controls and the independent inert order computation."""
import subprocess
import tempfile
from jobs import ROOT, GP
def gp(files,config):
    run=subprocess.run([GP,'-fq',config,*files],cwd=ROOT,stdin=subprocess.DEVNULL,capture_output=True,text=True,timeout=170,check=True)
    assert all('Warning:' in line for line in run.stderr.splitlines()),run.stderr
    return run.stdout
with tempfile.NamedTemporaryFile(mode='w',suffix='.gp',dir=ROOT) as config:
    config.write('default(nbthreads,1);\n');config.flush()
    ctrl=[
        ['inputs.gp','local.gp','three-local.gp','controls.gp'],
        ['inputs.gp','inert.gp','other.gp','log.gp','maximal.gp','line-controls.gp'],
        ['inputs.gp','inert.gp','other.gp','log.gp','pair.gp','paired-controls.gp']]
    out=''.join(gp(s,config.name) for s in ctrl)
    assert out==(ROOT/'controls.txt').read_text()
    assert gp(['inert-check.gp'],config.name)==(ROOT/'inert-check.txt').read_text()
print(out,end='')
print('Independent projective-line counts verified')
