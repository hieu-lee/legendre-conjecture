#!/bin/sh
set -eu

cd "$(dirname "$0")/.."
project=$(pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
revision=03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b
blob=14467e08a1848a43c374b43001f172eab2a71d3c
source="$scratch/LongGapsBetweenPrimes.lean"

curl -fsSL "https://raw.githubusercontent.com/openai/LongGapsBetweenPrimes/$revision/LongGapsBetweenPrimes.lean" \
  -o "$source"
if [ "$(git hash-object "$source")" != "$blob" ]; then
  echo "Unexpected OpenAI long-gap source blob" >&2
  exit 1
fi

patch -s -d "$scratch" -p1 < "$project/scripts/upstreams/openai-long-gaps-lean36.patch"
lake exe cache get Mathlib
lake build +Mathlib
lake env lean "$source" > "$scratch/lean.log" || {
  cat "$scratch/lean.log" >&2
  exit 1
}

expected="'LongGapsBetweenPrimes.long_prime_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]"
grep -Fx "$expected" "$scratch/lean.log" || {
  cat "$scratch/lean.log" >&2
  exit 1
}
