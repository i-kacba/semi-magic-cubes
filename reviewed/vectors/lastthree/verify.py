"""One-command replay. GP warnings about its configured upper stack limit are harmless."""
from pathlib import Path
import subprocess
import sys
w=Path(__file__).resolve().parent
gp=sys.argv[1]
def compare(command,certificate):
    r=subprocess.run(command,cwd=w,stdin=subprocess.DEVNULL,capture_output=True,text=True,check=True)
    diagnostics=[s for s in r.stderr.splitlines() if 'Warning: new maximum stack size' not in s]
    if diagnostics or r.stdout!=(w/certificate).read_text():
        raise RuntimeError((certificate,diagnostics,r.stdout[:600]))
    print('OK',certificate)
pts='../zerorow2-review/points.gp'
for args,file in [
    (['saturation.gp'],'saturation.txt'),(['kummer.gp'],'kummer.txt'),(['mixed.gp'],'mixed.txt'),
    ([pts,'../zerorow2-review/mypair.gp','rankone.gp'],'rankone.txt'),
    ([pts,'../zerorow2/inert.gp','../zerorow2/log.gp','seven.gp'],'seven.txt'),
    ([pts,'seven-check.gp'],'seven-check.txt'),([pts,'flex.gp'],'flex.txt'),
    (['../lines/inputs.gp','controls.gp'],'control-fields.txt')]:
    compare([gp,'-fq',*args],file)
for script,file in [('controls.py','controls.txt'),('certify.py','certificate.txt'),('heights.py','heights.txt')]:
    compare([sys.executable,'-B',script],file)
