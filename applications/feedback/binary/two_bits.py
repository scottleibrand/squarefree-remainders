"""Rebuild two binary feedback policies, expand and independently check both.

Run from the binary directory with the parent feedback sources present. Requires Python 3.10+,
NumPy, C++20, little-endian, ~1.1 GiB RAM. The output directory must be new.
"""
import argparse
import importlib.util
import lzma
import subprocess
from hashlib import sha256
from pathlib import Path

DIGEST = "80d0d3b52b2f7f2a3590812c917c1232107af5e5805219d5c5b73e4826b3d4c1"


def expand(packed, masks):
    assert len(packed) == 7*11025
    table = bytearray()
    for c in range(11025):
        code = int.from_bytes(packed[7*c:7*c+7], "little")
        a, b, d = (code >> i & 2047 for i in (0, 11, 22))
        for i in range(12):
            x = a >> i & 1
            for j in range(12):
                y = (b,d)[x] >> j & 1
                k = 3 + (code >> (33+5*(2*x+y)) & 31)
                assert 3 <= k <= 33 and int(masks[c, 12*i+j]) >> (k-3) & 1
                table.append(k)
    return bytes(table)


def main(d, saved):
    d.mkdir()
    script = Path(__file__).resolve().parent.parent / "replay.py"
    spec = importlib.util.spec_from_file_location("feedback_replay", script)
    f = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(f)
    if saved is not None:
        data = saved.read_bytes()
        assert sha256(data).hexdigest() == DIGEST
        (d/"masks").write_bytes(data)
        masks = f.np.frombuffer(data,"<u4").reshape(11025,144)
    else:
        masks = f.intersections(d)
    solver = f.compile_cpp(d, "two_bits", Path(__file__).with_suffix(".cpp").read_text())
    files = [d/"few_returns.bin", d/"short_ranks.bin"]
    subprocess.run([solver,d/"masks",*files], check=True)
    check = f.compile_cpp(d, "check", f.edit(f.original("verify_policy.cpp").decode(),
                                            "k<=17", "k<=33"))
    original = lzma.decompress(f.original("policy.xz"))
    for file in files:
        packed = file.read_bytes()
        expanded = expand(packed, masks)
        print(file.name, len(packed), sha256(packed).hexdigest(), max(expanded), flush=True)
        table = d/("expanded_"+file.name)
        table.write_bytes(expanded+original[144*11025:])
        subprocess.run([check,table], check=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("new_output",type=Path)
    parser.add_argument("--reuse-masks",type=Path,help="Applied's pinned mask file after hash check")
    args = parser.parse_args()
    main(args.new_output.resolve(),args.reuse_masks)
