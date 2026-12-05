#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
GP=${GP:-gp}
mode=$1
shift
job=$(mktemp --tmpdir=. --suffix=.gp)
trap 'rm -f -- "$job"' EXIT
case "$mode" in
  ranks)
    cat ranks.gp > "$job"
    printf 'for(d=%d,%d,if(d && sixthfree(d),rankrow(d)));\n' "$1" "$2" >> "$job"
    ;;
  *) cat "$mode" > "$job" ;;
esac
printf 'quit\n' >> "$job"
nice -n 19 "$GP" -fq "$job" < /dev/null
