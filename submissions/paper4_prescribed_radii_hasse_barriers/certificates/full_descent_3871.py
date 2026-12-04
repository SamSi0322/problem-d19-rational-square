"""The full d=1 curve at radius 3871/3960 is everywhere locally soluble."""
from full_descent_223 import verify_full_local

A,B = 3871,3960
FORMS = ((1,0,1),((A+B)**2,0,(A-B)**2),
         (A*A+B*B,-4*A*B,A*A+B*B),
         (A*A+2*B*B+2*A*B,-4*A*B,A*A+2*B*B-2*A*B))
BAD = (2,3,5,7,11,29,41,79,89,113,191,193,569,751,2593,3253,318860393,2611894913)

if __name__ == '__main__':
    assert [FORMS[j][2] for j in (0,1,3)] == [1,89**2,3961**2]
    verify_full_local(A,B,FORMS,BAD)
