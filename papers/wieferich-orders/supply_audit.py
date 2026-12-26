"""Check complete additional Cunningham rows with FLINT's APRCL test."""
from check_cycles import read_parts
from pathlib import Path
from multiprocessing import Pool
import ctypes as c
import sys,flint

def init():
    global lib
    assert c.sizeof(c.c_long)==8
    from flint_library import library
    lib=c.CDLL(str(library()))
    ptr=c.POINTER(c.c_long)
    for name,args,ret in [('fmpz_init',[ptr],None),('fmpz_set_str',[ptr,c.c_char_p,c.c_int],c.c_int),
                          ('aprcl_is_prime',[ptr],c.c_int),('fmpz_clear',[ptr],None)]:
        func=getattr(lib,name)
        func.argtypes=args
        func.restype=ret

def test(p):
    if p.bit_length()<=64:return bool(flint.fmpz(p).is_prime())
    a=c.c_long()
    lib.fmpz_init(c.byref(a))
    try:
        assert lib.fmpz_set_str(c.byref(a),str(p).encode(),10)==0
        return lib.aprcl_is_prime(c.byref(a))==1
    finally:
        lib.fmpz_clear(c.byref(a))

def main(path):
    if not __debug__:raise RuntimeError
    rows={d:ps for d,ps in read_parts(path,6000,True) if d>1650}
    assert len(rows)==875
    assert all(len(ps)==len(set(ps)) for ps in rows.values())
    print('FLINT',flint.__FLINT_VERSION__,'APRCL above 64 bits',flush=True)
    done=set()
    with Pool(3,initializer=init) as pool:
        for name,ds in [('73',[d for d in rows if d%73==0]),('all',list(rows))]:
            ps=sorted({p for d in ds for p in rows[d]}-done,reverse=True)
            print(name,'rows',len(ds),'new factors',len(ps),'max bits',ps[0].bit_length(),flush=True)
            for p,ok in zip(ps,pool.imap(test,ps)):
                assert ok,p
            done.update(ps)
            print(name,'passed',len(ps),'new factors,',sum(p.bit_length()>64 for p in ps),'APRCL',flush=True)
            if name=='73':print('orders',*ds,flush=True)
if __name__=='__main__':main(sys.argv[1])
