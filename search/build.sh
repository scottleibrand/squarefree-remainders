#!/bin/bash
set -eu
cd "$(dirname "$0")"
mkdir -p build
for f in anchors pair high7;do
    g++ -O3 -std=c++20 -march=native "$f.cpp" -o "build/$f"
done
g++ -std=c++20 -O3 census.cpp -o build/census
