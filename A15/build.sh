#!/bin/bash
set -eu
cd "$(dirname "$0")"
mkdir -p build logs
for f in pair anchors;do g++ -O3 -march=native -std=c++20 ../search/$f.cpp -o build/$f;done
g++ -O3 -march=native -std=c++20 -I../search census.cpp -o build/census
