#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [[ "${1:-}" == --lean ]]; then
  if [[ -z "${LEAN_PATH:-}" ]]; then
    LEAN_PATH=$(lake env printenv LEAN_PATH)
  fi
  export LEAN_PATH="$tmp:$LEAN_PATH"
  unzip -q OrdersLean.zip -d "$tmp"
  cd "$tmp"
  while read -r m;do
    echo "$m"
    lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  done < modules
  for m in OrderGroups ReverseSchedule JointSupply HolePairs HoleAverage HoleTheorem HoleLimit Order73 ProjectedRows Forced1387 GapOrbit GapPrices CoordinateHall HallPrices;do diff -u "$root/$m.txt" "$m.log";done
  echo 'Lean replay passed'
  exit
fi
if [[ $# == 0 ]]; then
  python3 independent.py
  exit
fi
cp "$1" "$tmp/cun.txt"
cp *.py *.csv wheel_prices.txt hall_prices.txt order_groups.txt "$tmp/"
mkdir "$tmp/cassidy"
cp cassidy/capacities.py "$tmp/cassidy/"
"${CXX:-c++}" -O3 -std=c++17 quotient.cpp -o "$tmp/quotient"
cd "$tmp"
(cd cassidy && python3 capacities.py) | diff -u "$root/cassidy/independent.txt" -
for m in apr_check more_cycles reverse_schedule family_limits order_groups;do
  echo "$m"
  python3 "$m.py" cun.txt | diff -u "$root/$m.txt" -
done
python3 check_cycles.py cun.txt --prove |diff -u "$root/check_cycles.txt" -
cmp reverse_input.txt "$root/reverse_input.txt"
./quotient <reverse_input.txt |diff -u "$root/quotient.txt" -
"${CXX:-c++}" -std=c++17 -O3 "$root/hole_layers.cpp" -o layers
python3 hole_layers.py cun.txt | ./layers |diff -u "$root/hole_layers.txt" -
python3 hole_check.py cun.txt |diff -u "$root/hole_check.txt" -
python3 hole_layers.py cun.txt --tight | ./layers |diff -u "$root/tight_layers.txt" -
python3 hole_check.py cun.txt --tight |diff -u "$root/tight_check.txt" -
python3 independent.py cun.txt |diff -u "$root/exact.txt" -
python3 supply_audit.py cun.txt | diff -u "$root/supply_audit.txt" -
python3 forced73.py cun.txt | diff -u "$root/forced73.txt" -
python3 supply_menu.py cun.txt extended | ./layers extended 2>new | diff -u "$root/supply_layers.txt" -
cmp "$root/supply_new.txt" new
python3 supply_check.py cun.txt . | diff -u "$root/supply_check.txt" -
python3 grouped.py cun.txt . groups.cert | diff -u "$root/grouped.txt" -
cmp "$root/groups.cert" groups.cert
"${CXX:-c++}" -std=c++17 -O3 "$root/verify_groups.cpp" -o verifier
python3 supply_menu.py cun.txt labels | ./verifier groups.cert | diff -u "$root/verify_groups.txt" -
"${CXX:-c++}" -std=c++17 -O3 "$root/verify_partners.cpp" -o priced
python3 priced_menu.py cun.txt weighted | ./priced --weighted | diff -u "$root/priced_counts.txt" -
python3 check_prices.py cun.txt | diff -u "$root/priced_counts.txt" -
python3 hall_prices.py cun.txt | diff -u "$root/hall_result.txt" -
python3 hall_prices.py cun.txt --partial | diff -u "$root/hall_partial.txt" -
python3 hall_prices.py cun.txt --range | diff -u "$root/hall_range.txt" -
python3 crosscheck.py cun.txt | diff -u "$root/crosscheck.txt" -
echo 'Full numerical replay passed'
