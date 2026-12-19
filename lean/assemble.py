"""Unroll the two short blocks in Lean. Each generated step appeals to the same lemmas."""
from finite_data import Q, R, Q2, R2


def generate(left, right, suffix, title):
    q, r = left[0], right[0]
    L, d = len(q) - 1, q[1]
    assert len(r) == L and r[1] == d
    q_name, r_name = 'MarkedQ' + suffix, 'MarkedR' + suffix
    lines = []

    def put(*args):
        lines.append(' '.join(args))

    put(f"""import Chain
import {q_name}
import {r_name}

/-! Build one {L}-step block from the two explicitly checked prefixes. -/
namespace Differential.Chain
open Splice
variable (s : Slice)
namespace Steps{L}
""")

    def ty(i):
        if not i:
            return "s.X"
        return f'V (Fin {q[i]}) (Fin {r[i-1]}) s.X s.Y'

    def sl(i):
        return f'(s{i} s)' if i else 's'

    for i in range(1, L+1):
        kind = 'start' if i == 1 else 'lower' if i % 2 else 'upper'
        qmat = f'{q_name}.M{i}'
        rmat = f' {r_name}.M{i-1}' if i > 1 else ''
        put(f'private def m{i} : {ty(i)} → {ty(i-1)} → ℚ :=')
        put(f'  {kind} s.M {qmat}{rmat} 0 0')
        for x, p in [('binary','Binary'), ('rows','Rows')]:
            args = '0 0 s.binary' if x == 'binary' else '0 0 s.cols' if i == 1 else 's.M 0 0'
            qh = f'{q_name}.{x}{i}'
            rh = f' {r_name}.{x}{i-1}' if i > 1 else ''
            put(f'private theorem {x}{i} : {p} (m{i} s) :=')
            put(f'  {kind}_{x} {args} {qh}{rh}')
        if i == 1:
            formula = f'start_step s.M 0 0 {q_name}.bottom'
        elif i == 2:
            formula = f'first_step s.M 0 0 0 {q_name}.step2 {r_name}.bottom {q_name}.mark2'
        else:
            step = 'even' if i % 2 else 'odd'
            mark = f'{r_name}.mark{i-1}' if i % 2 else f'{q_name}.mark{i}'
            formula = f'{step}_step s.M 0 0 0 {q_name}.step{i} {r_name}.step{i-1} {mark}'
        prev = f'(m{i-1} s)' if i > 1 else 's.M'
        put(f'private theorem step{i} : Step {d} {prev} (m{i} s) :=\n  {formula}')
        data = f'(r:={d}) (by norm_num) {sl(i-1)} (m{i} s) (binary{i} s) (step{i} s)'
        put(f'private def s{i} : Slice :=\n  attach {data}')
        put(f'private theorem link{i} : Next {d} {sl(i-1)} (s{i} s) :=\n  next_attach {data} (rows{i} s)\n')
    put('private def path : ℕ → Slice')
    for i in range(L+1):
        put(f'  | {i} => {sl(i)}')
    put('  | _ => s\n')
    put(f'end Steps{L}\nopen Steps{L}\n')
    put(f'def {title} : Block {d} {L} s where\n  path := path s\n  zero := rfl\n  step := by\n    intro i hi')
    put('    have h : ' + ' ∨ '.join(f'i = {i}' for i in range(L)) + ' := by omega')
    put('    rcases h with ' + ' | '.join('rfl' for _ in range(L)))
    for i in range(L):
        put(f'    · exact link{i+1} s')
    for k in range(L-d-1, L+1):
        put(f'\ntheorem {title}_size{k} : size (({title} s).path {k}) =\n    {q[k]} * size s + {r[k-1]} * Fintype.card s.Y := by')
        put(f'  change Fintype.card ({ty(k)}) = _')
        put('  simp only [size, V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]')
    put(f'\ntheorem {title}_prev : Fintype.card (({title} s).path {L}).Y = size (({title} s).path {L-1}) := rfl\n')
    put('end Differential.Chain')
    with open(f'Block{suffix}.lean','w') as f:
        print('\n'.join(lines), file=f)


if __name__ == '__main__':
    generate(Q, R, '', 'twelve')
    generate(Q2, R2, '2', 'seven')
