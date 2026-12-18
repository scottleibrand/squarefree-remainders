#!/bin/bash
set -eu
cd "$(dirname "$0")"
mkdir -p ../build
g++ -O3 -std=c++20 -march=native match.cpp -lgmpxx -lgmp -o ../build/match
for a in '12 1' '14 2' '16 1' '17 1' '19 1' '21 2 1' '23 4 1 2' '24 4 1 2' '25 1 2 3';do
    ../build/match $a
done
python3 focus.py
