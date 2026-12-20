"""Portable replay. Python 3.10+, C++17. No optional packages or network."""
from pathlib import Path
import hashlib, lzma, os, shutil, subprocess, sys, tempfile
sys.dont_write_bytecode=True
import bounds
HERE=Path(__file__).resolve().parent

def run(cmd,**kw):
    return subprocess.run(list(map(str,cmd)),check=True,cwd=HERE,**kw)
def compile_cpp(name,d):
    exe=d/(name+(".exe" if os.name=="nt" else ""))
    run([os.environ.get("CXX","g++"),"-O3","-std=c++17",HERE/(name+".cpp"),"-o",exe])
    return exe
def digest(f):
    h=hashlib.sha256()
    with open(f,"rb") as stream:
        for part in iter(lambda: stream.read(1048576),b""): h.update(part)
    return h.hexdigest()
def verify(d):
    low="--upper-only" not in sys.argv
    upper="--lower-only" not in sys.argv
    if not (low or upper): raise ValueError("empty selection")
    if low:
        tab=d/"chords.txt"
        bounds.exact(tab)
        raw=d/"proof.bin"
        with lzma.open(HERE/"499.proof.xz","rb") as a,raw.open("wb") as b:
            shutil.copyfileobj(a,b)
        check=compile_cpp("check",d)
        run([check,tab,raw])
        if "--rebuild" in sys.argv or "--tests" in sys.argv:
            producer=compile_cpp("produce",d)
            if "--rebuild" in sys.argv:
                new=d/"regenerated.bin"
                run([producer,tab,new])
                if digest(new)!=digest(raw): raise RuntimeError("certificate changed")
                print("Identical regenerated proof",digest(raw),flush=True)
            if "--tests" in sys.argv:
                import audit
                audit.tests(d,raw,producer,check)
    if upper:
        run([compile_cpp("fans",d),HERE/"anchors.txt"])
    if "--lean" in sys.argv:
        run(["lean","+leanprover/lean4:v4.38.0-rc1","-j1","-DautoImplicit=false","Cut.lean"])
if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="plane499-") as scratch:
        verify(Path(scratch))

