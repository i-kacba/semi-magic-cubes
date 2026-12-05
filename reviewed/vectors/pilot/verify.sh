#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
GP=${GP:-gp}
export PYTHONDONTWRITEBYTECODE=1
nice -n 19 python3 -B zerorow/verify.py "$GP" > replay-zerorow.csv
nice -n 19 python3 -B zerorow2/verify.py "$GP"
