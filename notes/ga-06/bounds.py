"""Rational verification of the GA-06 finite-band and corner constants."""
from fractions import Fraction as F
import argparse,json
from pathlib import Path

G=F(43,250); C=100000; ETA=F(1,12_000_000_000)
R=F(39,100); H=R*R; S=F(31,250)
K=F(18,5); OFF=(1+2*K)/2; CORR=F(21,5)
CORNER=144; ADJ=2*CORNER; MARK=71

def verify(receipt, eta=ETA):
    loss=F(receipt['old']['loss']);area=F(receipt['area_numerator'],receipt['denominator'])
    d=ADJ*eta
    upper=S+2*(2*S+30*d)/R
    tests={
      'transport certificate':receipt['status']=='PASS_TRANSPORT',
      'exact gap floor':F(1,5)-loss>=G,
      'exact rewrite bound':area<=C,
      'valid band endpoints':0<S*S<H<G,
      'low endpoint separation':S*S*(G-S*S)>C*d,
      'high endpoint separation':H*(G-H)>C*d,
      'rounding sign':2*K*K>=25,
      'polar correction':OFF+OFF*OFF*eta<=CORR and OFF*eta<1,
      'corner inflation':1+34*CORR<=CORNER,
      'marked word inflation':K+16*CORR<=MARK,
      'tuple bound':6*36+3<=15**2,
      'negative corner contradiction':upper*upper<2-MARK*eta,
    }
    return tests,dict(eta=str(eta),eta_decimal=float(eta),adjoint_delta=str(d),
      spectral_gap=str(G),rewrite_ceiling=C,low_band_ceiling=str(S*S),high_band_floor=str(H),
      mark_multiplier=str(K),corner_relator_inflation=CORNER,adjoint_inflation=ADJ,
      low_endpoint_margin=str(S*S*(G-S*S)-C*d),high_endpoint_margin=str(H*(G-H)-C*d),
      negative_corner_distance_sq_upper=str(upper*upper),negative_corner_distance_sq_lower=str(2-MARK*eta),
      distance_sq_upper_decimal=float(upper*upper),distance_sq_lower_decimal=float(2-MARK*eta))

def main():
    p=argparse.ArgumentParser();p.add_argument('transport',type=Path);p.add_argument('--receipt',type=Path,required=True);a=p.parse_args()
    tr=json.loads(a.transport.read_text());tests,b=verify(tr);assert all(tests.values()),tests
    # Threshold boundary and rewrite-budget mutations must fail.
    larger,_=verify(tr,F(1,10_000_000_000));assert not larger['low endpoint separation']
    bad=dict(tr,area_numerator=(C+1)*tr['denominator']);assert not verify(bad)[0]['exact rewrite bound']
    out={'status':'PASS_GA06_BOUNDS','tests':tests,'negative_controls':['larger eta','excess rewrite budget'],'bounds':b,'transport_factor_sha256':tr['factor_sha256']}
    a.receipt.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':main()
