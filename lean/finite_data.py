"""Recreate exact binary matrix input in the Lean proof from the small certificate."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'rank'))
import verify_splice as v
import verify_third as v2

def pack(level, n):
    return sum(1 << (i*n+j) for i,b in enumerate(level) for j in b)

def mk(v,ranks):
    v.check(ranks,True)
    d=list(map(len,ranks))
    lines=[]
    for k in range(1,len(d)):
        n,m=d[k-1:k+1]
        a=pack(ranks[k],n)
        t=pack(v.transpose(ranks[k],n),m)
        assert a.bit_count()==t.bit_count()==sum(map(len,ranks[k]))
        lines.append((n,m,a,t))
    return d,lines

Q=mk(v,v.build(v.Q_BIG,v.Q_PAIRS))
R=mk(v,v.build(v.R_BIG,v.R_PAIRS))
Q2=mk(v2,v2.build(5))
R2=mk(v2,v2.build(4))
def write(name,instance):
    d,lines=instance
    r=d[1]
    with open(f'Marked{name}.lean','w') as stream:
        def put(*args):
            print(*args,file=stream)
        put('import Masks\n')
        put('/-! Binary incidence data for the marked prefix '+name+'.')
        put('Row and column bit strings use the least significant bit first.')
        put('All tests use kernel reduction. No native decision procedure is used. -/\n')
        put('namespace Differential.Marked'+name)
        put('open Masks\nset_option maxRecDepth 20000\nset_option maxHeartbeats 50000000\n')
        for k,(n,m,a,t) in enumerate(lines,1):
            put(f'/- Rank {k}, with {m} vertices above {n}. -/')
            put(f'private def a{k} : ℕ := 0x{a:X}\nprivate def t{k} : ℕ := 0x{t:X}')
            put(f'def M{k} : Fin {m} → Fin {n} → ℚ := mat a{k}')
            put(f'theorem binary{k} (i : Fin {m}) (j : Fin {n}) : M{k} i j = 0 ∨ M{k} i j = 1 := mat_binary a{k} i j')
            put(f'private theorem tr{k} : transTest {n} {m} a{k} t{k} = true := by decide +kernel')
            put(f'theorem rows{k} : ∀ i : Fin {m}, ∃ j : Fin {n}, M{k} i j = 1 :=\n  mat_rows (n:={n}) (m:={m}) (a:=a{k}) (by decide +kernel)')
            if k==1:
                put(f'theorem bottom (i j : Fin 1) : (∑ w, M1 w i * M1 w j) = if i = j then ({r}:ℚ) else 0 := by')
                put(f'  have h (w : Fin {r}) (x : Fin 1) : M1 w x = 1 := by')
                put(f'    obtain ⟨y, hy⟩ := rows1 w')
                put(f'    rw [Subsingleton.elim x y]; exact hy')
                put(f'  simp [h, Subsingleton.elim i j]')
            else:
                l=d[k-2]
                put(f'private theorem test{k} : stepTest {r} {l} {n} {m} a{k-1} t{k} = true := by decide +kernel')
                put(f'theorem step{k} (i j : Fin {n}) : (∑ w, M{k} w i * M{k} w j) =')
                put(f'    (∑ v, M{k-1} i v * M{k-1} j v) + if i=j then ({r}:ℚ) else 0 :=')
                put(f'  mat_step tr{k} test{k} i j')
            if k%2==0:
                put(f'theorem mark{k} (i : Fin {n}) : M{k} 0 i = M{k-1} i 0 := by')
                put(f'  unfold M{k} M{k-1}')
                put(f'  rw [mat_trans tr{k-1}]')
                put(f'  exact congrArg (fun x => value x i) (show row {n} a{k} 0 = row {n} t{k-1} 0 by decide +kernel)')
            put('')
        put('end Differential.Marked'+name)

if __name__=='__main__':
    write('Q',Q)
    write('R',R)
    write('Q2',Q2)
    write('R2',R2)
