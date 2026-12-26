"""Independent APRCL path for intermediate sizes, avoiding build-dependent Miller tests.
Uses the 64-bit Linux python-flint 0.9.0 wheel."""
from check_cycles import read_parts
import ctypes as c
import flint
from pathlib import Path
import sys
if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert c.sizeof(c.c_long)==8
    from flint_library import library
    lib=c.CDLL(str(library()))
    ptr=c.POINTER(c.c_long)
    for name,args,ret in [('fmpz_init',[ptr],None),('fmpz_set_str',[ptr,c.c_char_p,c.c_int],c.c_int),
                          ('aprcl_is_prime',[ptr],c.c_int),('fmpz_clear',[ptr],None)]:
        func=getattr(lib,name)
        func.argtypes=args
        func.restype=ret
    ps={p for d,row in read_parts(sys.argv[1],1650,True) for p in row if 64<p.bit_length()<=256}
    a=c.c_long()
    lib.fmpz_init(c.byref(a))
    try:
        for p in sorted(ps):
            assert lib.fmpz_set_str(c.byref(a),str(p).encode(),10)==0
            assert lib.aprcl_is_prime(c.byref(a))==1,p
    finally:
        lib.fmpz_clear(c.byref(a))
    print('FLINT',flint.__FLINT_VERSION__,'APRCL checked',len(ps),'primes of 65 to 256 bits')
