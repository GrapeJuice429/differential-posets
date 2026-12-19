"""A nonalternating marked binary pairing at r=12. Use --smith for the optional FLINT verification."""
import sys
from itertools import combinations
from verify import bottom, factor, complete, differential, invariants

def build():
    L,E,stars=bottom(12)
    def edge(i,j):return E[tuple(sorted((i,j)))]
    # High points 0..5, low points 6..11.
    active={edge(i,j) for i in range(6) for j in range(6,12)}
    active.update(edge(i,j) for i,j in combinations(range(6),2) if i//2!=j//2)
    active.update(edge(6+i,6+(i+1)%6) for i in range(6))
    assert len(active)==54
    # Low 6,7,8 compress all edges to highs except their matched pair.
    held={edge(i,j) for i in range(6) for j in range(6,9) if j-6!=i//2}
    B=[]
    for i,S in enumerate(stars):
        A=sorted(x for x in S if x in active)
        O=sorted(x for x in S if x not in active)
        assert (len(A),len(O))==((10,3) if i<6 else (8,5))
        if i<6:
            X=sorted(edge(i,j) for j in range(6) if j//2!=i//2)
            Y=sorted(x for x in A if x not in X and x not in held)
            a,b=sorted(x for x in A if x in held)
            groups=[X,Y]
            left,right=X+[a],Y+[b]
            classes=[[(x,right[(j+k)%5]) for j,x in enumerate(left)] for k in range(3)]
        elif i<9:
            X=sorted(x for x in A if x in held)
            Y=sorted(x for x in A if x not in held)
            groups=[X]
            classes=[[(x,Y[(j+k)%4]) for j,x in enumerate(X)] for k in range(4)]
            classes.append([tuple(X),tuple(Y[:2]),tuple(Y[2:])])
        else:
            groups=[]
            classes=[[(A[a],A[b]) for a,b in factor(8,k)] for k in range(5)]
        local=set(combinations(A,2))
        for g in groups:
            assert len(g)==4
            local.difference_update(combinations(g,2))
            local.add(tuple(g))
        assert len(classes)==len(O)
        for x,blocks in zip(O,classes):
            for row in blocks:
                local.remove(tuple(sorted(row)))
                B.append(tuple(row)+(x,))
        B.extend(sorted(local))
        B.append(tuple(O))
    complete(12,L,B,active)
    differential(12,L,B)
    assert all(sum(x in active for x in b)%2==0 for b in B)
    assert invariants(len(L),B)==((2,),(2,2))
    return 12,L,B
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    r,L,B=build()
    assert (r, len(L), len(B)) == (12, 90, 600)
    print('Sizes', (1,r,len(L),len(B)), 'weight 54', 'T and G', invariants(len(L),B))
    if '--smith' in sys.argv:
        from flint import fmpz_mat
        C=fmpz_mat(len(B),len(L))
        for i,row in enumerate(B):
            for j in row:C[i,j]=1
        for A,ans,z in [(C,[2],0),(C*C.transpose(),[2,2],len(B)-len(L))]:
            D=A.snf()
            diag=[int(D[i,i])for i in range(min(A.nrows(),A.ncols()))]
            assert [x for x in diag if x>1]==ans and diag.count(0)==z
            print('Direct Smith',A.nrows(),A.ncols(),ans,z)
