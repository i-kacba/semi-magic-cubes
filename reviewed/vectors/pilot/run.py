"""Run bounded local GP jobs and persist every completed attempt."""
import argparse
import csv
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import os
import tempfile
import time

ROOT = Path(__file__).resolve().parent
GP = os.environ.get('GP', 'gp')
SHORT = 'zerorow/'
LONG = 'zerorow2/'
BASE = ['descent.gp']
SIEVE = ['inert.gp', 'log.gp', 'other.gp']


def data():
    with (ROOT / 'directions.csv').open() as source:
        return list(csv.DictReader(source))


def gp_row(r):
    return f'[{r["d"]},{r["direction"]},{r["trace_polynomial"]}]'


def result_file(r, phase):
    return ROOT / 'jobs' / phase / f'{r["d"]}.{r["direction"]}.json'


def record(r, phase):
    path = result_file(r, phase)
    return json.loads(path.read_text()) if path.exists() else {}


def rows(r, phase):
    result = record(r, phase)
    return [s.split('|') for s in result['stdout'].splitlines()] if result.get('ok') else []


def execute(command, timeout, *, cwd=ROOT, stdin=None):
    """Return wall and CPU time per process even for a timed-out attempt."""
    with tempfile.TemporaryFile(dir=ROOT) as output, tempfile.TemporaryFile(dir=ROOT) as errors:
        start = time.monotonic()
        p = subprocess.Popen(command, cwd=cwd, stdin=stdin or subprocess.DEVNULL, stdout=output, stderr=errors)
        status = usage = None
        while time.monotonic() - start < timeout:
            child, status, usage = os.wait4(p.pid, os.WNOHANG)
            if child:
                break
            time.sleep(0.01)
        else:
            try:
                p.kill()
            except ProcessLookupError:
                pass
            # Popen.kill can reap a process which has already exited.
            if p.returncode is None:
                _, status, usage = os.wait4(p.pid, 0)
        wall = time.monotonic() - start
        if status is not None:
            p.returncode = os.waitstatus_to_exitcode(status)
        output.seek(0)
        errors.seek(0)
        return dict(stdout=output.read().decode(), stderr=errors.read().decode(),
                    wall=wall, cpu=None if usage is None else usage.ru_utime+usage.ru_stime,
                    returncode=p.returncode)


def gp(files, body, timeout):
    with tempfile.NamedTemporaryFile(mode='w', suffix='.gp', dir=ROOT) as f:
        f.write('default(nbthreads,1);\n'+body+'\nquit\n')
        f.flush()
        result = execute([GP, '-fq', *files, f.name], timeout)
    output = result['stdout'].splitlines()
    result['ok'] = result['returncode'] == 0 and bool(output) and output[-1] == 'done' and all(
        'Warning:' in line for line in result['stderr'].splitlines())
    if output and output[-1] == 'done':
        result['stdout'] = '\n'.join(output[:-1])
    return result


def descent(r, phase, timeout, retry=False):
    table = {
        'field': ([], 'fieldrow(row);'),
        'three': (BASE, 'run(row);'),
        'two': ([*BASE, 'two.gp'], 'tworun(row);'),
        'covers': (BASE, 'run(row,1);'),
    }
    scripts, call = table[phase]
    return gp([*(SHORT+s for s in scripts), 'pilot.gp'],
              f'row={gp_row(r)};setrand({67124 if retry else 67123});\n'
              + ('default(parisizemax,"480M");\n' if retry else '')
              + f'{call}\nprint("done");', timeout)


def work(r, phase, timeout, retry=False):
    path = result_file(r, phase)
    if path.exists() and (not retry or record(r, phase)['ok']):
        return
    if phase == 'two' and (not rows(r, 'field') or rows(r, 'field')[0][-1] == '1'):
        return  # The degree-nine descent requires an irreducible x^3-2 over N.
    result = descent(r, phase, timeout, retry)
    if path.exists():
        previous = record(r, phase)
        result['previous'] = [*previous.pop('previous', []), previous]
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(result)+'\n')
    tmp.replace(path)
    if not result['ok']:
        print(phase, r['d'], r['direction'], 'uncertified', result['returncode'], flush=True)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('phase', choices=['field', 'three', 'two', 'covers'])
    p.add_argument('--lo', type=int, default=200)
    p.add_argument('--hi', type=int, default=1000)
    p.add_argument('--workers', type=int, choices=[1, 2, 3], default=2)
    p.add_argument('--seconds', type=int, default=35)
    p.add_argument('--forced', action='store_true')
    p.add_argument('--retry', action='store_true')
    a = p.parse_args()
    batch = [r for r in data() if a.lo < abs(int(r['d'])) <= a.hi and (not a.forced or r['a_E'] == '1')]
    with ThreadPoolExecutor(max_workers=a.workers) as pool:
        list(pool.map(lambda r: work(r, a.phase, a.seconds, a.retry), batch))
    print(f'{a.phase}: {len(batch)} directions in {a.lo} < |d| <= {a.hi}', flush=True)


if __name__ == '__main__':
    main()
