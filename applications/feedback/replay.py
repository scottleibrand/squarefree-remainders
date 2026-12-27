"""Rebuild from the adjacent source files. Python 3.10+, NumPy, g++ 20, ~1.1 GiB.
Use the bundled inputs. Pass a new output
directory. The full tables are scratch data, not inputs to the lower proof.
"""

import lzma
import subprocess
import sys
from functools import cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path

import numpy as np

M = 11025
ORDER = (11, *range(11))


def original(name):
    return Path(__file__).with_name(name).read_bytes()


def edit(source, old, new):
    assert source.count(old) == 1
    return source.replace(old, new)


def compile_cpp(d, name, source):
    cpp = d / (name + ".cpp")
    cpp.write_text(source)
    subprocess.run(
        ["g++", "-std=c++20", "-O3", str(cpp), "-o", str(d / name)], check=True
    )
    return str(d / name)


def intersections(d):
    source = original("policy.cpp").decode()
    # Allow every legal continuation, including rank 33.
    for old, new in [
        ("allowed=~3U", "allowed=0x7fffffffU"),
        ("k<32 &&", "k<33 &&"),
        ("mask|=1U<<k", "mask|=1U<<(k-2)"),
        ("for(u32 m=allowed&~mask;", "for(u32 m=0;"),
    ]:
        source = edit(source, old, new)
    end = '   auto f=fopen(argv[1],"wb");assert(f);'
    assert source.count(end) == 1
    source = (
        source.split(end)[0]
        + end
        + """
   static_assert(sizeof(u32)==4 && std::endian::native==std::endian::little);
   assert(fwrite(triple.data(),sizeof(u32),triple.size(),f)==triple.size());
   assert(fclose(f)==0);
}
"""
    )
    path = d / "masks"
    subprocess.run([compile_cpp(d, "build", source), str(path)], check=True)
    assert sha256(path.read_bytes()).hexdigest() == (
        "80d0d3b52b2f7f2a3590812c917c1232107af5e5805219d5c5b73e4826b3d4c1"
    )
    return np.fromfile(path, "<u4").reshape(M, 144)


def choose(v):
    assert np.all(v)
    # Bit zero is rank 3.
    return (2 + np.frexp(v & -v)[1]).astype("u1")


def shared(m, d):
    matrix = m.reshape(M, 12, 12).transpose(1, 2, 0).copy()

    def rectangle(a, b):
        v = matrix[a[0], b[0]].copy()
        for i in a:
            for j in b:
                v &= matrix[i, j]
        return v

    @cache
    def ok(a, b):
        return bool(np.all(rectangle(a, b)))

    def partitions(k, blocks=(), depth=0):
        if depth == len(ORDER):
            yield blocks
            return
        for i in range(min(len(blocks) + 1, k)):
            block = (blocks[i] if i < len(blocks) else ()) + (ORDER[depth],)
            new = blocks[:i] + (block,) + blocks[i + 1 :]
            if all(ok(block, b) and ok(b, block) for b in new):
                yield from partitions(k, new, depth + 1)

    assert next(partitions(4), None) is None
    valid = list(partitions(5))
    assert len(valid) == 2969
    parts = ((0,), (1,), (2, 3), (4, 5, 6, 7), (11, 8, 9, 10))
    assert (parts[-1], *parts[:-1]) in valid
    group = [next(i for i, b in enumerate(parts) if j in b) for j in range(12)]
    table = np.stack([choose(rectangle(a, b)) for a in parts for b in parts], axis=1)
    assert table.size == 275625 and table.max() == 22
    table.tofile(d / "receiver5.bin")
    return table[:, [5 * i + j for i in group for j in group]]


def joint(m, d):
    def menus(width):
        pending = np.arange(M)
        answer = np.zeros((M, width), dtype="u1")
        for j in range(width + 2, 34):
            for p in combinations(range(3, j), width - 1):
                ranks = (*p, j)
                mask = sum(1 << (i - 3) for i in ranks)
                works = ((m[pending] & mask) != 0).all(1)
                answer[pending[works]] = ranks
                pending = pending[~works]
                if not len(pending):
                    return answer, pending
        return answer, pending

    _, fail = menus(2)
    assert len(fail) == 102 and fail[0] == 494
    menu, remain = menus(3)
    assert not len(remain) and menu.max() == 17
    menu.tofile(d / "receiver3.bin")
    mask = np.sum(1 << (menu.astype("u4") - 3), axis=1, dtype="u4")
    ranks = choose(m & mask[:, None])
    # For each full label pair send the index of the chosen menu entry.
    index = (menu[:, None, :] == ranks[:, :, None]).argmax(2).astype("u1")
    assert np.array_equal(np.take_along_axis(menu, index, axis=1), ranks)
    index.tofile(d / "sender3.bin")
    return ranks


def main(d):
    d.mkdir()
    m = intersections(d)
    original_policy = lzma.decompress(original("policy.xz"))
    assert len(original_policy) == 146 * M
    for tag, make in [("shared", shared), ("joint", joint)]:
        policy = make(m, d)
        assert np.all(m & (np.uint32(1) << (policy.astype("u4") - 3)))
        path = d / (tag + ".bin")
        path.write_bytes(policy.tobytes() + original_policy[144 * M :])
        source = original("verify_policy.cpp").decode()
        if tag == "shared":
            source = edit(source, "k<=17", "k<=33")
        print(tag, flush=True)
        subprocess.run([compile_cpp(d, "verify_" + tag, source), str(path)], check=True)


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("python3 replay.py NEW_OUTPUT_DIRECTORY (enable assertions)")
    main(Path(sys.argv[1]).resolve())
