#!/bin/bash
set -eu
cd "$(dirname "$0")"
mkdir -p build
g++ -O3 -std=c++17 bench/kerr.cpp -o build/kerr
g++ -O3 -std=c++20 -march=native bands.cpp -o build/bands
g++ -O3 -std=c++20 bands.cpp -o build/portable
g++ -O2 -std=c++20 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie bands.cpp -o build/sanitized
ASAN_OPTIONS=detect_leaks=0 python3 bench/boundaries.py
g++ -std=c++20 -O3 -march=native replay_masks.cpp -o build/masks
build/masks
echo "Filter masks passed"
