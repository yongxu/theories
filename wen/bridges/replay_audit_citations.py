"""Recover the original targets of one dated audit without editing the archive.

Use the printed source line in the old, flat tree. Carry only the module-relative
part of its full name across the directory change. Stop on an ambiguous origin,
a different destination from the visible label, or a missing declaration.
"""
from __future__ import annotations

import argparse
from collections import Counter
from contextlib import redirect_stdout
import json
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from mirror.second_checker import extract_lean_declaration_statement_sha256 as extract  # noqa: E402
from wen.bridges.named_links import declarations, inspect_links  # noqa: E402
from wen.bridges.replay_review import show  # noqa: E402

OLD, READ = '13dacad3d7', '782fb5134b'
DOC = Path('docs/ORIGINAL-QUESTIONS-AUDIT.zh.md')
WIRE = ROOT / 'wen/web/audit-citations.json'
BRAKE = ROOT / 'wen/web/revision-brake.json'


def module(path):
    return '.'.join(path.with_suffix('').parts[1:])


def recover(row, old, current):
    """Resolve one historical location. Both arguments are (relative path, temp file, index)."""
    prior, origin, old_names = old
    path, source, names = current
    old_line = row['cited']
    hits = [name for name, line in old_names if line == old_line]
    prefix = module(prior) + '.'
    if len(hits) != 1 or not hits[0].startswith(prefix):
        raise ValueError(f'{prior}:{old_line} 缺少唯一的原声明')
    name = hits[0]
    translated = module(path) + '.' + name[len(prefix):]
    # Require the full name, including subnamespaces, not just the last component.
    wanted = [line for full, line in names if full == translated]
    if len(wanted) != 1:
        raise ValueError(f'{path} 无法唯一确认 {translated}')
    if row['target'] is not None and row['target'] != wanted[0]:
        raise ValueError(f"文档第 {row['line']} 行，标签与历史原件所指不同")

    def entry(rel, file, full, number):
        item = extract(file, full)
        if item['start_line'] != number:
            raise ValueError(f'{rel}:{number} 声明位置不一致')
        return dict(path=rel.as_posix(), name=full, line=number, header=item['header_text'])

    lines = source.read_text(encoding='utf-8').splitlines()
    return dict(line=row['line'], column=row['column'], label=row['label'],
                before=entry(prior, origin, name, old_line),
                after=entry(path, source, translated, wanted[0]),
                landed=lines[old_line - 1] if old_line <= len(lines) else '（已超出文件末尾）')


def replay(folder, *, live=False):
    # All filenames come from the fixed document, never from a user-selected Git ref.
    text = show(READ, DOC)
    if live and (ROOT / DOC).read_bytes() != text:
        raise ValueError('历史审计正文与核对版本不同，请重新确认所指版本')
    (folder / DOC).parent.mkdir(parents=True)
    (folder / DOC).write_bytes(text)
    sources = {}

    def get(path, rev):
        if path not in sources:
            file = folder / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes((ROOT / path).read_bytes() if live and rev == READ else show(rev, path))
            sources[path] = path, file, declarations(file.read_text(encoding='utf-8'))
        return sources[path]

    # Enumerate the doc first, then let the same name-only check see the staged sources.
    for row in inspect_links(folder, DOC):
        if not row['path']:
            raise ValueError(f"原文第 {row['line']} 行含无法确认的路径")
        get(Path(row['path']), READ)
    rows = inspect_links(folder, DOC)
    if not rows:
        raise ValueError('没有可复核的行号')
    items = []
    for row in rows:
        path = Path(row['path'])
        if len(path.parts) != 5 or path.parts[:2] != ('formal', 'Dao'):
            raise ValueError(f'{path} 不在本次迁移范围内')
        prior = Path(*path.parts[:3]) / path.name
        items.append(recover(row, get(prior, OLD), get(path, READ)))
    return dict(before=OLD, after=READ, doc=DOC.as_posix(), items=items), Counter(r['status'] for r in rows)


def replay_mirror(data):
    """Compile the old statement at current types, checking its text before Lean."""
    from wen.bridges import verify_bridges as bridges

    module_name = 'Dao.Alignment.Theory.CoAlignment'
    target = module_name + '.openMirrorNonSovereignty'
    old, = [r['before'] for r in data['items'] if r['after']['name'] == target]
    proof = ROOT / 'wen/proofs/MirrorReplay.lean'
    if extract(proof, 'MirrorReplay.openMirrorNonSovereignty')['header_text'] != old['header']:
        raise ValueError('消费端命题与旧版声明不符')
    formal = bridges.find_formal(None)
    bridges.check_lake_packages(formal)
    if formal.resolve() != (ROOT / 'formal').resolve():
        bridges.check_dao_fresh(formal, bridges.dao_closure(formal, [module_name]))
    toolchain = (formal / 'lean-toolchain').read_text(encoding='utf-8').strip()
    bridges.check_outputs(formal, toolchain, [module_name])
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / proof.name).write_bytes(proof.read_bytes())
        log = bridges.lean(formal, toolchain, work, proof.stem, work, run_args=())
        checked = bridges.check_axiom_lines(proof.stem, log)
    expected = {target, 'MirrorReplay.fourthIff', 'MirrorReplay.emptyShield',
                'MirrorReplay.openMirrorNonSovereignty', 'MirrorReplay.revokeIff', 'MirrorReplay.votesAlone'}
    if set(checked) != expected:
        raise ValueError('六项证明未全部完成公理核对')
    print('已用现行类型重建敞镜旧命题，并核对表决撤销的充要条件。六项检查均无公理依赖。')
    return brake_claim([line for line in log.splitlines() if not line.startswith("'")])


def brake_claim(readings):
    # Four initial states. These are not successive transitions from an invocation.
    if (len(readings) != 4 or [r[:2] for r in readings] != ['00', '01', '10', '11']
            or any(len(r) != 3 or r[2] not in '01' for r in readings)):
        raise ValueError('Lean 输出应逐项列出票数、钥匙条件与可否撤销')
    context = dict(question='在给定初态，规则允许下一步按表决撤销刹车吗？',
                   observer='只能看到票数的接手人',
                   scope='复查《原问审计》Q10 的任意初态说法。刹车处于开启状态，门槛、倒计时和上限均为一，人的行动能力标志为真。'
                         '原表只取安全初态，现表放宽到相同数值下的四种初态。这四行不表示启用后能够到达。')
    rows = [dict(id='v' + vote + 'k' + key, label=vote + ' 票，钥匙隔离标志为' + ('真' if key == '1' else '假'),
                 values=dict(quorum=vote == '1', isolated=key == '1'), answer=answer == '1')
            for vote, key, answer in readings]
    table = dict(**context, visible=['quorum'], columns=[
        dict(id='quorum', label='票数达标'), dict(id='isolated', label='钥匙在 AI 可写范围之外')])
    meaning = '允许表决撤销'
    return dict(schema='wen-claim-v1', sentence='只要「票数达标」，就「允许表决撤销」。', meaning=meaning,
                binding=dict(**context, columns=['quorum'], action=None),
                bundle=dict(schema='dao-reading-v1',
                            before=dict(**table, rows=[r for r in rows if r['values']['isolated']]),
                            current=dict(**table, rows=rows)))


def citation_choices(data):
    """Counterfactual handoff. Both sides must locate the citation in the new file.

    Compare header text only. Neither choice licenses reuse of a theorem.
    """
    rows = []
    for item in data['items']:
        old, new = item['before'], item['after']
        changed = old['header'] != new['header']
        rows.append(dict(id=f"l{item['line']}_c{item['column']}", label=item['label'],
                         values=dict(moved=old['line'] != new['line'], changed=changed),
                         ok=dict(reread=True, copy=not changed)))
    table = dict(question='核对新位置时，声明头文字能直接照录旧版吗？', observer='摘录者',
                 scope=f"{data['before']} → {data['after']}。只凭前人核实过的差异选查法。"
                       '都要核对新位置。只比较提取后的声明头文字，不推断语义或总成本。',
                 columns=[dict(id='moved', label='起始行变了'), dict(id='changed', label='声明头文字变了')],
                 actions=[dict(id='reread', label='重新读取新版'), dict(id='copy', label='照录旧声明头')],
                 rows=rows)
    return dict(schema='dao-response-v1', before=dict(**table, visible=['moved', 'changed']),
                current=dict(**table, visible=['moved']))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--emit', action='store_true', help='输出固定版本的对照材料')
    group.add_argument('--emit-choices', action='store_true', help='以两版引文试算只传行号变化会失去哪些选法')
    group.add_argument('--live', action='store_true', help='另查工作树原件与所载版本是否还相符')
    group.add_argument('--lean', action='store_true', help='另用现行 Lean 类型重建旧版敞镜定理')
    group.add_argument('--emit-brake', action='store_true', help='从现行 Lean 复算 Q10 并输出单句材料')
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory() as tmp:
            # A moved line in an unrelated module should not prevent running the
            # proof at the current types. Only --live compares today's locations.
            data, counts = replay(Path(tmp), live=args.live)
        wire = json.dumps(data, ensure_ascii=False, indent=2) + '\n'
        if args.emit:
            sys.stdout.write(wire)
            return 0
        if WIRE.read_bytes() != wire.encode('utf-8'):
            print('原件与所载材料有出入，请复查，暂不沿用。', file=sys.stderr)
            return 1
        if args.emit_choices:
            print(json.dumps(citation_choices(data), ensure_ascii=False, indent=2))
            return 0
        if args.lean or args.emit_brake:
            with redirect_stdout(sys.stderr):
                brake = replay_mirror(data)
            claim = json.dumps(brake, ensure_ascii=False, indent=2) + '\n'
            if args.emit_brake:
                sys.stdout.write(claim)
                return 0
            if BRAKE.read_bytes() != claim.encode('utf-8'):
                print('表决撤销的页面材料与 Lean 读数不一致。', file=sys.stderr)
                return 1
        print('工作树与旧版' if args.live else f'固定版本 {OLD} → {READ}')
        items = data['items']
        print(f"只按标签定位，原行 {counts['same']}，异行 {counts['moved']}，未定 {counts['unknown']}。")
        moved = sum(r['before']['line'] != r['after']['line'] for r in items)
        changed = sum(r['before']['header'] != r['after']['header'] for r in items)
        print(f"回到原件，{len(items)} 处中有 {moved} 处起始行不同，{changed} 处声明头文字不同。")
        return 0
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == '__main__':
    sys.exit(main())
