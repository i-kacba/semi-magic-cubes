"""Parse PARI output, preserving integral entries and arbitrary-precision reals."""
import csv
import json
import re
from decimal import Decimal
from pathlib import Path


def parse(line):
    line = re.sub(r'error\("(?:[^"\\]|\\.)*"\)', 'null', line).replace('~', '')
    line = re.sub(r'Mat\((\[[^\[\]]*\])\)', r'[\1]', line)
    line = re.sub(r'\[([^\[\]]*;[^\[\]]*)\]', lambda m: '[[' + m[1].replace(';', '],[') + ']]', line)
    line = re.sub(r'\s+E([+-]?\d+)', r'E\1', line)
    line = re.sub(r'(\d)\.(?=E|,|\])', r'\1.0', line)
    return json.loads(line, parse_float=Decimal)


def read(path):
    with open(path) as f:
        return [parse(line) for line in f if line.strip()]


def csvout(path, names, data):
    with open(path, 'w') as f:
        w = csv.writer(f)
        w.writerow(names.split())
        w.writerows(data)
