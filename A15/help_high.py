"""Let idle low workers assist H in reverse order. Run alongside run.py A,B,C,H."""
from run import parts,path,run
from concurrent.futures import ThreadPoolExecutor
from time import sleep
from threading import Lock
lock=Lock()
def pending(c):
    return [j for j in range(parts[c]) if not path(c,j).exists()]
def assist(c):
    while pending(c):sleep(25)
    while True:
        with lock:
            missing=pending('H')
            # Keep the ascending worker several jobs away from active helpers.
            if not missing:return
            free=[j for j in missing if j>=missing[0]+4 and not path('H',j).with_suffix('.partial').exists()]
            if not free:return
            j=max(free)
            # Reserve a slot in memory before releasing the lock.
            if j in assigned:
                free=[k for k in free if k not in assigned]
                if not free:return
                j=max(free)
            assigned.add(j)
        print('assist',c,j,flush=True)
        run('H',j)
assigned=set()
with ThreadPoolExecutor(max_workers=3) as pool:
    list(pool.map(assist,'ABC'))
