#!/bin/sh
set -eu
cd "$(dirname "$0")"
exec nice -n 19 python3 -B control_replay.py
