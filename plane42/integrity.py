"""Verify all distributed files listed in SHA256SUMS. Later build outputs are ignored."""
import hashlib,re
from pathlib import Path
root=Path(__file__).resolve().parent
seen=set()
for line in (root/'SHA256SUMS').read_text('utf8').splitlines():
 h,name=line.split('  ',1)
 f=(root/name).resolve(strict=True)
 if not f.is_relative_to(root) or f in seen or not re.fullmatch('[a-f0-9]{64}',h):raise ValueError(name)
 with f.open('rb') as s:
  if hashlib.file_digest(s,'sha256').hexdigest()!=h:raise ValueError(name)
 seen.add(f)
if not seen:raise ValueError('no files')
print('PASS manifest',len(seen))
