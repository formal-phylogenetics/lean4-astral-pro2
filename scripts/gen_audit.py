#!/usr/bin/env python3
"""Generate scripts/Audit.lean from its template, with one `import all` line per module.

The modules are those of this repository (`AstralPro2/` and the Solution in `palomar/`) and of the
libraries it requires (Phylogenetics, PhyloSpeciesTree, PhyloAstral, AstralPro, Wastral, and
through them Astral, AstralII, AstralIII, Allman2011 and Complexity), whose proofs the audit must see
too: the module system hides them from a plain `import`. Each library is where `lake-manifest.json`
puts it: `.lake/packages/<name>`, or its `dir` for a path dependency.

Lean cannot import two declarations of one name. Wastral and AstralIII both restate lean4-astral's
NP-hardness of MQSST as `External.Mirarab2014.mqsst_npHard`, so the audit leaves out the modules of
Wastral that hold and use it (`SKIP`). No module of this repository imports them, and lean4-wastral's
own audit covers them.

Adapted from scripts/gen_audit.py of lean4-astral (commit c111153, Apache-2.0).

Run from the repository root: python3 scripts/gen_audit.py [--check]
"""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parent.parent
TEMPLATE = (ROOT / 'scripts' / 'Audit.lean.in').read_text()
OWN = 'AstralPro2'
SOLUTIONS = ['AstralPro2.Solution']
REQUIRED = {'Phylogenetics': 'Phylogenetics', 'PhyloSpeciesTree': 'PhyloSpeciesTree',
            'PhyloAstral': 'PhyloAstral', 'AstralPro': 'AstralPro', 'Wastral': 'Wastral',
            'AstralIII': 'AstralIII', 'AstralII': 'AstralII', 'Astral': 'Astral',
            'Allman2011': 'Allman2011', 'Complexity': 'Complexity'}   # Lake package -> module root
SKIP = {'Wastral.External.Mirarab2014.NPHard', 'Wastral.Algorithm.Hardness'}


def package_dir(name):
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    for p in manifest['packages']:
        if p['name'] == name and p['type'] == 'path':
            return (ROOT / p['dir']).resolve()
    return ROOT / '.lake' / 'packages' / name


def modules(base, root):
    mods = [str(p.relative_to(base))[:-5].replace('/', '.') for p in sorted((base / root).rglob('*.lean'))]
    return ([root] if (base / f'{root}.lean').is_file() else []) + mods


def main():
    mods = modules(ROOT, OWN) + SOLUTIONS
    for package, root in REQUIRED.items():
        mods += [m for m in modules(package_dir(package), root) if m not in SKIP]
    text = TEMPLATE.replace('-- IMPORTS --', '\n'.join(f'import all {m}' for m in mods))
    path = ROOT / 'scripts' / 'Audit.lean'
    if '--check' in sys.argv[1:]:
        if not path.exists() or path.read_text() != text:
            sys.exit('scripts/Audit.lean differs from what scripts/gen_audit.py generates')
        print(len(mods), 'modules: scripts/Audit.lean is up to date')
    else:
        path.write_text(text)
        print(len(mods), 'modules')


if __name__ == '__main__':
    main()
