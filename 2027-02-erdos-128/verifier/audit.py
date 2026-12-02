"""Check exact polynomial identities and all five-position colored flag coefficients."""
import ast
from itertools import combinations, product
from pathlib import Path
from fractions import Fraction as Q


def must(ok, label):
    if not ok:
        raise ArithmeticError(label)


def identities(filename="identities.txt"):
    def degree(expr):
        if isinstance(expr, ast.Constant) and type(expr.value) is int:
            return {}
        if isinstance(expr, ast.Name) and len(expr.id)==1 and expr.id.islower():
            return {expr.id: 1}
        if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name) and expr.func.id=='S' and len(expr.args)==1:
            return {v:2*n for v,n in degree(expr.args[0]).items()}
        if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.USub):
            return degree(expr.operand)
        if isinstance(expr, ast.BinOp) and isinstance(expr.op,(ast.Add,ast.Sub,ast.Mult)):
            a,b = degree(expr.left),degree(expr.right)
            op = (lambda i,j:i+j) if isinstance(expr.op,ast.Mult) else max
            return {v:op(a.get(v,0),b.get(v,0)) for v in a.keys()|b.keys()}
        raise ValueError('invalid polynomial')

    for line in Path(__file__).with_name(filename).read_text().splitlines():
        if not line or line.startswith('#'):
            continue
        name,left,right = (s.strip() for s in line.split('|'))
        expr = ast.parse(f'({left})-({right})',mode='eval')
        degrees = degree(expr.body)
        keys = sorted(degrees)
        code = compile(expr, '<identity>', 'eval')
        scope = {'__builtins__': {}, 'S': lambda x:x*x}
        # Unisolvence in each variable makes this a polynomial proof.
        for values in product(*(range(degrees[v]+1) for v in keys)):
            must(eval(code, scope, dict(zip(keys,values)))==0, name)
        print('identity',name)


def flags():
    pairs=list(combinations(range(5),2))
    total=0
    for mask in range(1<<len(pairs)):
        edges={e for bit,e in enumerate(pairs) if mask >> bit & 1}
        def adj(i,j):
            return int(tuple(sorted((i,j))) in edges)
        if not adj(2,3) or any(adj(i,j)*adj(j,k)*adj(k,i) for i,j,k in combinations(range(5),3)):
            continue
        v,t,w=2,3,4
        m=[adj(i,v)+adj(i,w) for i in (0,1)]
        h=[adj(i,v)*adj(i,w) for i in (0,1)]
        direct=sum(adj(i,v)*adj(j,w)*(adj(i,w)!=adj(j,v)) for i,j in [(0,1),(1,0)])
        # 8 times the symmetrized coefficient, with independent X extensions.
        expanded=m[0]*m[1]-(4*h[0]-m[0])*(4*h[1]-m[1])
        must(expanded==4*direct,'mixed square coefficient')
        for i in (0,1):
            if adj(v,w):
                must(h[i]==0,'edge codegree')
            if adj(t,w):
                must(h[i]>=m[i]+adj(i,t)-1,'path codegree')
        must(adj(v,w)+adj(t,w)<=1,'disjoint wedge masks')
        # The same five positions can instead be colored X,Y,Y,Y,Y
        # or X,X,Y,Y,X. A monochromatic edge is saved exactly once.
        for root,left,right in [(0,3,4),(2,1,4)]:
            touches=adj(root,left)+adj(root,right)
            if adj(left,right):
                must(touches==int(adj(root,left)!=adj(root,right)), 'internal cut coefficient')
        print('flag5',mask,direct,expanded)
        total+=1
    print('flag5-count',total)


def barrier():
    x,y,q,j,b=Q(2,5),Q(3,5),Q(7,1000),Q(71,2000),Q(13,125)
    a=(Q(1,2)-x)/y
    z=b/(x*y)
    p=2*j/y**2
    T=Q(23,1000)
    cost_x=q+a*b
    cost_y=(1-2*a)*j
    L=max(0,5*z/2-1)
    switch_left=2*(q+j)*z*z
    switch_right=x*y*(z*z/2-p*(z*z/2+2*L*L))
    must(q+j<=Q(2,47) and q+j+b<Q(3197,20000),'barrier budgets')
    must(p>=a and min(cost_x,cost_y,q+x*(Q(1,2)-x)/2)>T,'barrier profiles')
    must(switch_left<=switch_right,'barrier switch')
    print('relaxation-at-23/1000',cost_x,cost_y,switch_left,switch_right)
