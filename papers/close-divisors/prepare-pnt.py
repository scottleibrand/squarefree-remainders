"""Usage: python3 prepare-pnt.py PNT_CHECKOUT EMPTY_OUTPUT.
Remove LeanArchitect documentation only. No mathematical declaration is omitted.
"""
from pathlib import Path
import re
import subprocess
import sys
src, out = map(Path, sys.argv[1:])
pin = "127b50e33f6033e2147921167a117af96d9ba4ea"
def read(path):
    return subprocess.check_output(["git", "-C", src, "show", pin+":"+str(path)]).decode()
out.mkdir(exist_ok=True)
(out / "LICENSE").write_text(read("LICENSE"))
for m in Path(__file__).with_name("pnt-modules.txt").read_text().splitlines():
    path = Path(m.replace('.', '/')+'.lean')
    raw = read(path)
    s = re.sub(r'^import Architect\n','',raw,flags=re.M)
    s = re.sub(r'^blueprint_comment /--.*?-/', '',s,flags=re.S|re.M)
    s = re.sub(r'^@\[blueprint\s+"[^"\n]*"\]', '',s,flags=re.M)
    s = re.sub(r'^@\[blueprint.*?\)\][ \t]*$', '',s,flags=re.S|re.M)
    decl = r'^(?:private |noncomputable |protected |public )*(?:def|abbrev|lemma|theorem|structure|instance|class|inductive) [^\s(]+'
    assert re.findall(decl,s,re.M) == re.findall(decl,raw,re.M), m
    assert not re.search(r'\b(sorry|axiom|admit|native_decide|sorryAx)\b|^(@\[blueprint|blueprint_comment)',s,flags=re.M),m
    (out/path).parent.mkdir(exist_ok=True,parents=True)
    (out/path).write_text('/- PNT+ at '+pin+'. Apache-2.0, see LICENSE.\nModified to omit LeanArchitect documentation. -/\n'+s)
