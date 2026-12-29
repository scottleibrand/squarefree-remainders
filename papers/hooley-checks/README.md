# Additional checks of the Hooley statement

The [paper and the 109-module proof](../hooley/) have an independent source manifest. These supplementary checks leave that archive unchanged.

[RootMeanSquare.lean](RootMeanSquare.lean) derives the root mean square equivalent in the introduction. For real x the denominator of the average is exactly floor(x). The statement uses the same c that works for every fixed width. OpenAI Codex wrote and checked the proof under Scott Leibrand’s research direction.

After setting up the pinned Mathlib project as in [the guide](../hooley/), run these commands in a fresh checkout from the repository root.

```sh
cd papers/hooley
lake env python3 replay.py --build-dir checked
lake env sh -c 'LEAN_PATH="$PWD/checked:$LEAN_PATH" lean -DwarningAsError=true ../hooley-checks/RootMeanSquare.lean' > checked/rms.txt
diff -u ../hooley-checks/axioms.txt checked/rms.txt
```
