"""A perfect arrangement of abstract period slots. This does not supply Wieferich primes."""
from collections import Counter
import csv
from sympy import mobius,divisors
from pathlib import Path

def bit_count(d):
    top=bottom=1
    for i in divisors(d):
        sign=mobius(d//i)
        if sign==1:top*=2**i-1
        if sign==-1:bottom*=2**i-1
    value,rem=divmod(top,bottom)
    assert not rem
    return value.bit_length()-1
