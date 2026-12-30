set -eu
export LEAN_PATH=".:$PWD:${LEAN_PATH:-}"
for m in Base Events Small Center Upper Lower Bridge Pivot Gap Chains Tight Audit;do
 echo "Checking $m"
 lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
