#!/usr/bin/env bash
# Three disjoint teams. At most two absent primes leaves one intact.
set -eo pipefail
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
sed 's/need=L-11/need=L-13/' size_band.cpp >"$dir/one.cpp"
sed 's/required=L-35/required=L-37/' size_cross.cpp >"$dir/two.cpp"
grep -q 'need=L-13-' "$dir/one.cpp"
grep -q 'required=L-37-' "$dir/two.cpp"
for alg in one two; do
    g++ -O3 -std=c++17 -Wall -Wextra -Werror "$dir/$alg.cpp" -o "$dir/$alg"
    "$dir/$alg" <joint_high.txt | diff -u joint_high_results.txt -
done
