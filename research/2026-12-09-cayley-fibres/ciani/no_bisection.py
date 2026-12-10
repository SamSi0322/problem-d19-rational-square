"""Symbolic twist and reciprocal checks for the genus-zero bisection theorem."""
from fractions import Fraction as F
import sympy as S
b,x,t,X,Z,v,z,W,u = S.symbols("b x t X Z v z W u")
clear=lambda q: S.cancel(q)
H=x*(x+1)*(x-t)*(t+1)*(t-b)
r=H.subs({x:-1-X,t:-1-(1+b)*Z},simultaneous=True)
assert clear(r+(b+1)**2*X*(X+1)*Z*(Z+1)*(X-(1+b)*Z))==0
assert clear((1/v+1)*(1/v-b)*v*v + b*(v+1)*(v-1/b))==0
A=z-2; B=z+2; t0=B/A; x0=W/A
assert clear(x0*(x0+1)*(x0-t0)
             -(z*W/A**2)**2*(W+A)/z*A*(W-B)/(z*W))==0
lam=-(1+b)
assert clear(-(1+1/b) + lam/(1+lam))==0
cm=[F(1),F(8),F(1,8),F(-4),F(-1,4),F(-64),F(-1,64)]
comp=[-a/(1+a) for a in cm]
assert set(cm).isdisjoint(comp)
print("Twist equations and the nonbranch L projection identities verified.")
print("Reciprocal CM parameters:",", ".join(map(str,comp)))
