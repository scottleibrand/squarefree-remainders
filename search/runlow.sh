#!/bin/bash
set -eu
bin=$1
out=$2
case "$3" in
14) args="14 40000 450 65 16385 218243035014578025";;
7) args="7 22000 350 55 2049 118108586701384928";;
*) exit 2;;
esac
for branch in "${@:4}"; do
  case "$branch" in
    A0|A1) "$bin" A $args "${branch:1}" 2 > "$out/A$3-${branch:1}.log";;
    *) "$bin" "$branch" $args 0 1 > "$out/$branch$3.log";;
  esac
done
