"""Exact projective first-jet test on the seven integer sections (Python + SymPy).
Run next to sections_integer.txt, or pass a modular coefficient file with --mod.
"""
from argparse import ArgumentParser
from itertools import combinations, permutations
from math import gcd, prod
from pathlib import Path
import sympy as sy

parser=ArgumentParser()
parser.add_argument("coefficients", type=Path, nargs="?",
                    default=Path(__file__).with_name("sections_integer.txt"))
parser.add_argument("--mod", type=int, default=0)
args=parser.parse_args()
prime=args.mod
t=sy.Symbol("t")
def poly(coefficients):
    kwargs={"modulus":prime} if prime else {"domain":"ZZ"}
    return sy.Poly.from_list(list(reversed(coefficients)), t, **kwargs)

sections=[]
for line in args.coefficients.read_text().splitlines():
    if line.strip()=="section":
        sections.append([])
    elif line.strip():
        sections[-1].append(tuple(map(int,line.split())))
assert len(sections)==7
xp=[0,1,1,2,2,3,3]
yp=xp[::-1]

def val_and_der(x,d,j):
    """Value and derivative of x^d [x(4x^2-1)]^j."""
    q=x*(4*x*x-1)
    dq=12*x*x-1
    f=x**d*q**j
    df=(d*x**(d-1)*q**j if d else 0)+(j*x**d*q**(j-1)*dq if j else 0)
    return f,df

def fibre(x,y):
    matrix=[]
    for section in sections:
        coeff=[[0]*7 for _ in range(3)]
        for j,l,m,k in section:
            a,da=val_and_der(x,l,xp[j])
            b,db=val_and_der(y,m,yp[j])
            factor=k*4**(4-xp[j]-yp[j])
            for row,ending in zip(coeff,(a*b,da*b,a*db)):
                row[j]+=factor*ending
        value,du,dv=map(poly,coeff)
        matrix.append([value,du,dv,value.diff()])
    common=poly([])
    signed_perms=[(perm,(-1)**sum(perm[i]>perm[j] for i,j in combinations(range(4),2)))
                  for perm in permutations(range(4))]
    minors=0
    for index in combinations(range(7),4):
        det=sum((sgn*prod(matrix[index[k]][perm[k]] for k in range(4))
                 for perm,sgn in signed_perms),poly([]))
        common=common.gcd(det)
        minors+=1
        if common.degree()==0:
            break
    inf_rows=[[int(row[j].nth(6)) for j in range(3)]+[int(row[0].nth(5))] for row in matrix]
    for idx in combinations(range(7),4):
        determinant=int(sy.Matrix([inf_rows[j] for j in idx]).det())
        if (determinant%prime if prime else determinant):
            return common.primitive()[1],minors,idx,determinant
    raise AssertionError("Rank drop at infinity")

g,num,rows,det=fibre(1,2)
assert g.degree()==0
print(f"Field {'F'+str(prime) if prime else 'Q'}; affine primitive gcd = {g.as_expr()} "
      f"after {num} lexicographic maximal minors.")
print(f"Infinity witness (rows, one-based) = {tuple(i+1 for i in rows)}; "
      f"det mod 1009 = {det%1009}.")
