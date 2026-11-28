"""Regenerate the source of the exact smaller Graph 189 solution."""
import argparse
import gzip
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = 'bdd2d89d3c5be8d748dddbcdb389b3ce01108446'
ORIGINAL = '7b27497272156743cbbb34b724c4d30ce5a1dcc6'
SHARED = 'aa6e0f0a57415e1fcfb26a3fa150d3233db5bf01'
EXPECTED = '273191bda0141ed9174cd3e3ce89d2b82cb0e84f2eda7bf3ef3dcb36e6711e65'
VERIFY = Path('research/graph189/full/direct/continuation/verify')


def git_blob(repo, ref):
    return subprocess.check_output(['git', '-C', str(repo), 'cat-file', 'blob', ref])


def split_modules(source):
    blocks = re.split(r'(?=^-- Source module )', source, flags=re.M)
    return blocks[0], {block.splitlines()[0]: block for block in blocks[1:]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repo', type=Path, help='research/parallel-lean-results checkout with the documented Git objects')
    parser.add_argument('formal_conjectures', type=Path, help='Formal Conjectures checkout at 9097e2f90e66')
    parser.add_argument('--output', type=Path, help='write the verified UTF-8 source to this file')
    args = parser.parse_args()
    repo = args.repo.resolve()
    verify = repo/VERIFY
    reduction = verify/'size-reduction'
    parent = verify.parent/'parent'
    registered = args.formal_conjectures/'FormalConjectures/WrittenOnTheWallII/GraphConjecture189.lean'
    with TemporaryDirectory() as temporary:
        work = Path(temporary)
        overlay = work/'overlay'
        overlay.mkdir()
        for name in ('FiveOriginal', 'FiveFourExterior', 'FiveLeafNeighbors', 'FiveTwoDeletion', 'FiveTwoOrdinary', 'FiveLeafPorts'):
            name = f'Graph189{name}.lean'
            (overlay/name).write_bytes(git_blob(repo, f'{BASE}:{VERIFY/name}'))
        subprocess.run(['patch','-s','-p1','-i',str(HERE/'degree-five.patch')], cwd=overlay,check=True)
        shutil.copyfile(HERE/'Graph189CompactParent.lean',overlay/'Graph189Unconditional.lean')
        shutil.copyfile(reduction/'Graph189MixedUniformOrder.lean',overlay/'Graph189MixedUniformOrder.lean')
        subprocess.run([sys.executable,str(parent/'make-focused.py'),str(parent/'Graph189ParentAssembly.lean'),
                        str(registered),str(overlay/'Graph189ParentFocused.lean'),'--modular-cut'],check=True)
        manifest = work/'parent.tsv'
        manifest.write_bytes(gzip.decompress((HERE/'parent-kernel-declarations.tsv.gz').read_bytes()))
        raw = work/'parent.lean'
        subprocess.run([sys.executable,str(verify/'pack-moderate.py'),str(overlay),str(raw),
                        '--original','--dependencies',str(manifest)],check=True)
        if raw.with_suffix('.unmapped.tsv').stat().st_size:
            raise RuntimeError('the declaration manifest no longer matches the research source')
        base_prefix, base_modules = split_modules(git_blob(repo, ORIGINAL).decode())
        shared_prefix, shared_modules = split_modules(git_blob(repo, SHARED).decode())
        new_prefix, new_modules = split_modules(raw.read_text())
        if base_prefix != new_prefix or set(base_modules) != set(shared_modules):
            raise RuntimeError('unexpected proof source modules')
        output = (shared_prefix + ''.join(shared_modules[name] if text == base_modules.get(name) else text
                                          for name,text in new_modules.items())).encode()
        digest = sha256(output).hexdigest()
        if digest != EXPECTED:
            raise RuntimeError(f'unexpected regenerated source: {digest}')
        if args.output:
            args.output.write_bytes(output)
        print(len(output),'bytes, sha256',digest)


if __name__ == '__main__':
    main()
