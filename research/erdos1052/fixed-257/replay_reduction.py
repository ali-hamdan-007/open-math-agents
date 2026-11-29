"""Lint and verify the proposed reduction with a pinned Lean checkout.

Use --exact-import after the full accepted parent module has been built.
By default, replay against the parent H2 definition extracted verbatim.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--project', type=Path, default=here.parent/'fc1052')
parser.add_argument('--upstream', type=Path, default=here.parent/'oma-e1052-pr')
parser.add_argument('--lean', type=Path, default=here.parent/'lean1052-runtime/bin/lean')
parser.add_argument('--compiled', type=Path, help='additional root for compiled OMAReductions')
parser.add_argument('--exact-import', action='store_true')
args = parser.parse_args()
project, upstream, lean = (p.resolve() for p in (args.project, args.upstream, args.lean))
source, = (here/'reductions').glob('*.lean')
rid = source.stem
pid = rid.rsplit('.', 2)[0]
parent = upstream/'reductions'/(pid+'.lean')
if hashlib.sha256(parent.read_bytes()).hexdigest() != '6e10892e443e64b45fd6b2f4ea37304195091b16dfe9018a1500fd2c7883b4f3':
    sys.exit('Unexpected parent file; reconcile its definition before replaying.')
expected = 'OMA.R_'+pid.replace('.', '_')
namespace = 'OMA.R_'+rid.replace('.', '_')
mod = source.read_text().splitlines()[0].split()[1]
assert expected.replace('OMA.', 'OMAReductions.', 1) == mod
with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    staged = work/'reductions'
    staged.mkdir()
    (staged/source.name).symlink_to(source)
    for f in (upstream/'reductions').glob('Erdos1052*.lean'):
        dest = staged/f.name
        if not dest.exists():
            dest.symlink_to(f)
    lint = subprocess.run(
        [sys.executable, '-I', str(upstream/'tools/lint.py'), 'reductions/'+source.name,
         str(upstream/'data/catalog.json')], cwd=work, capture_output=True, text=True)
    lint_data = json.loads(lint.stdout)
    print('Project lint', lint_data['ok'], lint_data['errors'], flush=True)
    lint.check_returncode()
    code = source.read_text()
    if not args.exact_import:
        decl = re.search(r'(?ms)^def H2 : Prop :=.*?\n\n', parent.read_text()).group().strip()
        code = code.replace('import '+mod,'import OMAReductions.R_Erdos1052_erdos_1052_R1',1)
        anchor = 'namespace '+namespace+'\n'
        code = code.replace(anchor,'namespace '+expected+'\n'+decl+'\nend '+expected+'\n\n'+anchor,1)
    hyps = ['_root_.'+namespace+'.H'+str(i) for i in range(1,4)]
    guard = 'example : '+' → '.join(hyps+['_root_.'+expected+'.H2'])+' := _root_.'+namespace+'.main'
    dest = work/'ReductionReplay.lean'
    dest.write_text(code+'\n'+guard+'\n'+(upstream/'tools/oma_audit.lean').read_text()+
                    '\n#oma_axioms '+namespace+'.main skipping\n')
    paths = [project/'.lake/build/lib/lean', *sorted((project/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    if args.compiled:
        paths.insert(0,args.compiled.resolve())
    env = {**os.environ, 'LEAN_PATH':os.pathsep.join(map(str,paths))}
    subprocess.run([lean,'--version'],check=True)
    print('Full parent import' if args.exact_import else 'Verbatim parent H2 declaration', flush=True)
    proc=subprocess.run([lean,'--root='+str(work),'-j2',dest], env=env, cwd=work,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(proc.stdout,end='')
    proc.check_returncode()
    theorem = re.escape(namespace+'.main')
    if re.search(r"'"+theorem+r"' does not depend on any axioms", proc.stdout):
        sys.exit(0)
    match = re.search(r"'"+theorem+r"' depends on axioms: \[(.*?)\]", proc.stdout,re.S)
    if not match:
        sys.exit('Missing axiom report.')
    axioms = {item.strip() for item in match.group(1).split(',') if item.strip()}
    bad = axioms - {'propext','Classical.choice','Quot.sound'}
    if bad:
        sys.exit('Unexpected axioms: '+', '.join(sorted(bad)))
