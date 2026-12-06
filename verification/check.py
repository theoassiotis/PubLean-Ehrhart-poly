"""Check the Ehrhart-polynomial source snapshot and verification interfaces."""

from pathlib import Path
import argparse
import hashlib
import json
import re
import tomllib
from lean_lex import spans, token_hash, self_test

if not __debug__:
    raise SystemExit('Run Python without optimization so all source checks execute.')
ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
EXPECTED_NAMES = {'EhrhartPoly.Comparator.theorem1_1',
                  'EhrhartPoly.Comparator.theorem1_2',
                  'EhrhartPoly.Comparator.theorem1_3'}


def load(path):
    return json.loads((ROOT/path).read_text(encoding='utf-8'))


def validate():
    self_test()
    expected = {}
    for line in (ROOT/'verification/files.sha256').read_text(encoding='utf-8').splitlines():
        digest, name = line.split('  ', 1)
        assert re.fullmatch('[0-9a-f]{64}', digest), name
        path = ROOT/name
        assert path.resolve().is_relative_to(ROOT), name
        assert path.is_file() and not path.is_symlink(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        expected[name] = digest
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*')
              if p.is_file() and not any(part in {'.lake','.git','__pycache__'} for part in p.relative_to(ROOT).parts)}
    assert actual == set(expected)|{'verification/files.sha256'}, sorted(actual ^ (set(expected)|{'verification/files.sha256'}))
    assert not (ROOT/'.github').exists(), 'Unexpected automation directory'
    for rel, info in load('verification/lean-sources.json').items():
        text = (ROOT/rel).read_text(encoding='utf-8')
        assert token_hash(text) == info['executable_token_sha256'], rel
    holes = []
    for path in ROOT.rglob('*.lean'):
        if any(part in {'.lake','.git'} for part in path.relative_to(ROOT).parts):
            continue
        for kind, text in spans(path.read_text(encoding='utf-8')):
            if kind == 'identifier' and text in {'sorry','admit','axiom'}:
                holes.append((path.relative_to(ROOT).as_posix(), text))
    assert len(holes) == 3 and all(path == 'comparators/Challenge.lean' and word == 'sorry' for path,word in holes), holes
    for manifest in ['lake-manifest.json','vendor/moments/lake-manifest.json']:
        lock = load(manifest)
        for package in lock['packages']:
            if package['type'] == 'git':
                assert re.fullmatch('[0-9a-f]{40}', package['rev']), package
                assert package['url'].startswith('https://github.com/'), package
                assert package['url'].split('/')[3] in {'leanprover','leanprover-community'}, package
            else:
                assert manifest == 'lake-manifest.json', package
                assert package['type'] == 'path' and package['name'] == 'moments', package
                assert package['dir'] == 'vendor/moments', package
                assert (ROOT/package['dir']).is_dir(), package
    root_config = tomllib.loads((ROOT/'lakefile.toml').read_text(encoding='utf-8'))
    companion = next(p for p in root_config['require'] if p['name'] == 'moments')
    assert companion.get('path') == 'vendor/moments' and 'git' not in companion
    root_pins = {p['name']:p['rev'] for p in load('lake-manifest.json')['packages'] if p['type']=='git'}
    companion_pins = {p['name']:p['rev'] for p in load('vendor/moments/lake-manifest.json')['packages']}
    assert root_pins == companion_pins, 'Inconsistent external dependency pins'
    ledger = load('verification/statements.json')
    assert {s['declaration'] for s in ledger['statements']} == EXPECTED_NAMES
    for name in ['comparator.json','lean4lean.json']:
        config = load('comparators/'+name)
        assert set(config['theorem_names']) == EXPECTED_NAMES
        assert set(config['permitted_axioms']) == ALLOWED_AXIOMS
        assert not config.get('definition_names', [])
        assert config['challenge_module'] == 'Challenge'
        assert config['solution_module'] == 'Solution'
        for command in config.get('external_kernels', {}).values():
            assert all(not Path(part).is_absolute() and not re.match(r'^[A-Za-z]:',part) for part in command)
    challenge = (ROOT/'comparators/Challenge.lean').read_text(encoding='utf-8')
    for statement in ledger['statements']:
        name = statement['declaration'].split('.')[-1]
        start = re.search(r'(?m)^theorem '+re.escape(name)+r'\b', challenge).start()
        finish = challenge.index(':= by', start)
        assert token_hash(challenge[start:finish].rstrip()) == statement['signature_token_sha256'], name
    print(f'Source snapshot: {len(expected)} files checked.')
    print(f'Lean source contracts: {len(load("verification/lean-sources.json"))}.')
    print('Local companion dependency and exact public pins checked.')
    print('Three challenge statements and isolated placeholders checked.')


def axiom_log(path):
    text = Path(path).read_text(encoding='utf-8')
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S)
    needed = EXPECTED_NAMES|{'EhrhartPoly.mainResults'}
    found = set()
    for name, raw in reports:
        axioms = {word.strip() for word in raw.split(',') if word.strip()}
        assert axioms <= ALLOWED_AXIOMS, (name, axioms)
        found.add(name)
    assert needed <= found, ('Missing axiom reports', sorted(needed-found))
    print('All four required transitive axiom reports use only permitted axioms.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--axiom-log')
    options = parser.parse_args()
    validate()
    if options.axiom_log:
        axiom_log(options.axiom_log)
