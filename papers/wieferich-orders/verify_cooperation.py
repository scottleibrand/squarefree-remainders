"""Recheck fixed targets with Möbius inversion, ambient residue classes and
the vectorized recurrence. Does not use make_layers.py or the C++ solver."""
from math import gcd
from collections import Counter
from itertools import accumulate
from sympy import divisors, n_order, primerange, factorint
from cooperation import step
from cooperation_example import bit_count
from check_cycles import read_parts
import numpy as np
import sys
S=10**12
L=10000
def up(a,b): return (a+b-1)//b

def bases():
    # Translation fixes the phase of the row of period 6.
    results={}
    for y in range(20):
        for z in range(21):
            holes=set(range(420))-set(range(0,420,6))-set(range(y,420,20))-set(range(z,420,21))
            counts={m:m*max(Counter(x%m for x in holes).values()) for m in divisors(420)}
            results[tuple(counts.values())]=counts
    return list(results.values())
