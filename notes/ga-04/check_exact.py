#!/usr/bin/env python3
"""Independent rational-arithmetic cross-check of the GA-04 budgets."""
from fractions import Fraction as F
import json
GAMMA=F(28329113480286,10**16)
K=256
W=2**36
S=F(10,171)
H=F(1,16)
C=2**22

def polys(k):
    d=8639
    def rec(b, sign):
        a,c=1,b
        for _ in range(1,k):
            a,c=c,2*b*c+sign*d*d*a
        return c
    return d**k,rec(8641,-1),[rec(8640*r+1,1) for r in [1,2,4]]

def evaluate(k,n,e):
    N=2**n
    delta=F(1,N*N*2**e)
    den,P,(L1,L2,L4)=polys(k)
    eps=K*delta
    g=GAMMA-275*eps
    t=F(1,360)
    low=4680*eps**2
    f_low=F(L1,den)*k*low/12
    trans=F(L2,P)*(F(2,N)+2*N*delta)+128*F(L4,P)*delta+F(2*den,P)
    remainder=6*N*70*eps+128*N*N*delta
    close=F(4001,2000)*F(1,4)+F(1,400)
    upper=34*S+32*C*delta
    tests={
        'P13 small defect':eps<=F(1,10**8),
        'P13 split at 1/360':g-t>=F(1,20000) and t*(g-t)>13*eps**2,
        'rotation low band':70**2>=4680,
        'weighted rotation projection':360*10000**2<=W,
        'quadratic box cost':N>=100 and F(253,2)+F(140,N)<=128,
        'box remainder':remainder<F(1,400),
        'Chebyshev denominator':P>=den,
        'Chebyshev low band':f_low<=1,
        'filtered translation':trans<F(1,60),
        'weighted rotation displacement':2**18*70*eps<F(1,2000),
        'tuple displacement':F(3,60**2)+F(6,2000**2)<F(29,1000)**2,
        'eigenvector pairing contradiction':F(29,1000)/S<1-close,
        'weighted stable transport':6*36*W+3<C*C,
        'adjoint inflation':2*240<=512,
        'corner upper bound':upper<F(199,100),
        'corner lower bound':2-117*delta/512>F(199,100),
    }
    return tests,dict(k=k,n=n,e=e,eta_exponent=2*n+e+9,denominator_floor=P//den,
        translation_bound=float(trans),box_remainder=float(remainder),pairing_upper=float(F(29,1000)/S),pairing_lower=float(1-close),corner_HS_upper=float(upper))

if __name__=='__main__':
    tests,out=evaluate(255,538,16)
    assert all(tests.values()),tests
    assert not evaluate(254,538,16)[0]['filtered translation']
    assert not evaluate(255,537,16)[0]['filtered translation']
    assert not evaluate(255,538,15)[0]['box remainder']
    print(json.dumps({'status':'PASS','tests':tests,'result':out},indent=2))
