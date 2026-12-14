"""Find a candidate with floating point DRS, certify with integer arithmetic."""
import argparse, hashlib, json, re, time
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from normal_forms import build, inv, red, AREAS, RELS

D=10**6
DEN=5*D**2
GAP=F(17,100)
C=300000
BASE_DELTA=F(1,2**28)
ETA=BASE_DELTA/512
S=F(7,80)
H=F(4,25)


def bind(root):
    """Source hashes and prior mathematical replay are verified by run.sh."""
    g3=json.loads((root/'notes/ga-03/manifest.json').read_text())
    g4=json.loads((root/'notes/ga-04/manifest.json').read_text())
    assert tuple(r['area'] for r in g3['rotation']['traces'])==AREAS
    actions=g4['results']['covariance']['actions']
    assert len(actions)==72 and max(x['cost'] for x in actions)==102
    assert len({(x['shear'],x['sign'],x['translation']) for x in actions})==72
    # Bind the independently replayed relator ordering to the literal P13 file.
    src=(root/'GroupApproximation/Sofic/LiteralP13Presentation.lean').read_text()
    p=[]
    for m in re.finditer(r'^\s*\|\s*(\d+)\s*=>\s*(\[[^\]]*\])',src,re.M):
        z=re.findall(r'\((\d+),\s*(true|false)\)',m[2])
        if z:p.append((int(m[1]),tuple(int(i)+(0 if sign=='true' else 9) for i,sign in z)))
    assert p==list(enumerate(RELS))
    return {'P13_relators':13,'signed_shear_actions':72,'max_shear_cost':102}


def cert_stats(data,factor):
    words,cls,reps,meta,delta,square,stats=data
    # int64 multiplication is exact only with an explicit overflow guard.
    assert factor.ndim==2 and factor.shape[1]==len(words) and 0<factor.shape[0]<=len(words)
    assert factor.dtype==np.int64
    nrows,n=factor.shape; m=max(abs(int(x)) for x in factor.flat)
    assert nrows*m*m<2**63 and n*m<2**63
    assert np.all(factor.sum(axis=1)==0), 'factor augmentation'
    G=factor.T@factor
    raw={}
    def add(w,v):
        w=red(w); raw[w]=raw.get(w,0)+int(v)
    for i,a in enumerate(words):
        for j,b in enumerate(words): add(inv(a)+b,-5*int(G[i,j]))
    add((),324*DEN-18*D**2)
    for s in range(18):add((s,),-36*DEN+D**2)
    for s in range(18):
        for t in range(18):add((s,t),DEN)
    assert len(raw)==len(meta) and sum(raw.values())==0
    residual=[0]*len(reps); area=0
    for w,v in raw.items():
        j,c=meta[w];residual[j]+=v;area+=abs(v)*c
    assert sum(residual)==0
    costs=[0]*9
    for r,w in zip(residual,reps):
        if r>0:
            for x in w: costs[x%9]+=r*len(w)
    loss=F(max(costs),2*DEN); error=F(area,DEN)
    return {'factor_rows':nrows,'factor_columns':n,'factor_denominator':D,
        'max_factor_numerator':m,'residual_augmentation':sum(residual),
        'residual_l1_numerator':sum(map(abs,residual)), 'denominator':DEN,
        'absorption_numerators':costs,'absorption_denominator':2*DEN,
        'loss':str(loss),'loss_decimal':float(loss),'area_numerator':area,
        'area_denominator':DEN,'error_constant_decimal':float(error),
        'gap_floor':str(GAP),'error_ceiling':C,
        'pass':F(1,5)-loss>=GAP and error<=C}


def numeric_search(data,iters=1000):
    words,cls,reps,meta,delta,square,stats=data; n=len(words); nc=len(reps)
    counts=np.bincount(cls,minlength=nc); assert min(counts)>0
    target=np.zeros(nc)
    for i,v in square:target[i]+=v
    for i,v in delta:target[i]-=v/5
    B=np.zeros((nc,9))
    for i,w in enumerate(reps):
        for x in w:B[i,x%9]+=len(w)/2
    def aff(X):
        a=X.ravel(); return (a+((target-np.bincount(cls,weights=a,minlength=nc))/counts)[cls]).reshape(n,n)
    def psd(X):
        X=(X+X.T)*.5;r=X.mean(axis=0);X=X-r[None,:]-r[:,None]+r.mean()
        v,u=np.linalg.eigh(X);return (u*np.maximum(v,0))@u.T
    def round_factor(Y):
        ev,u=np.linalg.eigh(Y); keep=ev>1e-10
        f=(u[:,keep]*np.sqrt(ev[keep])).T
        out=np.rint(f*D).astype(np.int64);out[:,0]=-out[:,1:].sum(axis=1)
        return out
    Z=np.zeros((n,n));best=float('inf'); bestY=None; best_it=-1
    for i in range(iters):
        A=aff(Z);Y=psd(2*A-Z);Z+=1.6*(Y-A)
        if i%10!=0 and i!=iters-1:continue
        r=target-np.bincount(cls,weights=Y.ravel(),minlength=nc)
        loss=float(np.max(np.maximum(r,0)@B))
        if loss<best:best=loss;bestY=Y.copy();best_it=i
        if loss<.029:
            f=round_factor(Y);s=cert_stats(data,f)
            if s['pass']:return f,{'iteration':i,'floating_loss':loss,'method':'Douglas-Rachford PSD/affine projection'}
    f=round_factor(bestY)
    assert cert_stats(data,f)['pass'], f'no exact certificate found: best {best}'
    return f,{'iteration':best_it,'floating_loss':best,'method':'Douglas-Rachford PSD/affine projection'}


def read_factor(path,data):
    obj=json.loads(path.read_text())
    assert obj['schema']=='GA05-rational-square-factor-v1' and obj['denominator']==D
    assert obj['support']==[list(w) for w in data[0]],'support mutation'
    a=obj['rows'];assert type(a) is list and all(type(r) is list and all(type(x) is int for x in r) for r in a)
    assert all(abs(x)<2**40 for r in a for x in r)
    return np.array(a,dtype=np.int64)


def verify(data,factor):
    s=cert_stats(data,factor);assert s['pass'],s
    tests={
      'rotation_forest_replayed':data[-1]['forest_edges']==133456,
      'support_roster':data[-1]['support']==241,
      'product_partition':data[-1]['product_classes']==21591 and data[-1]['raw_words']==51457,
      'exact_PSD_by_factor':True,
      'augmentation_zero':s['residual_augmentation']==0,
      'positive_residual_absorption':F(1,5)-F(s['loss'])>=GAP,
      'operator_rewrite_budget':F(s['area_numerator'],DEN)<=C,
      'low_endpoint_gap':S*S*(GAP-S*S)>C*BASE_DELTA,
      'high_endpoint_gap':H*(GAP-H)>C*BASE_DELTA,
      'stable_and_lamp_tuple':6*36+3<15**2,
      'corner_upper':2*S+4*(2*S+30*BASE_DELTA)/F(2,5)<F(39,20),
      'corner_lower':2-117*ETA>F(39,20),
      'corner_polar':36*ETA<=1,
      'corner_relator':1+7*34<=240,
      'adjoint_inflation':2*240<=512,
    }
    assert all(tests.values()),tests
    bad=factor.copy();bad[0,1]+=100*D;bad[0,0]-=100*D
    assert not cert_stats(data,bad)['pass'],'balanced Gram-factor mutation accepted'
    bad=factor.copy();bad[0,0]+=1
    try:cert_stats(data,bad)
    except AssertionError as e:assert str(e)=='factor augmentation'
    else:raise AssertionError('augmentation mutation accepted')
    return {'status':'PASS_EXACT_AFFINE_SOS','partition':data[-1],'certificate':s,
      'bounds':{'gap':'17/100','error_constant':C,'base_delta_exponent':28,'full_eta_exponent':37,
       'low_band_ceiling':str(S*S),'high_band_floor':str(H),'marked_bound':'5 eta'},
      'tests':tests,'negative_controls':['balanced factor mutation rejected','augmentation mutation rejected']}


def main():
    p=argparse.ArgumentParser();p.add_argument('mode',choices=['discover','verify']);p.add_argument('--root',type=Path);p.add_argument('--factor',type=Path,default=Path('factor.json'));p.add_argument('--receipt',type=Path,default=Path('receipt.json'));p.add_argument('--iters',type=int,default=1000);a=p.parse_args()
    bindings=bind(a.root) if a.root else None
    data=build();print('partition',data[-1],flush=True)
    if a.mode=='discover':
        factor,discovery=numeric_search(data,a.iters)
        obj={'schema':'GA05-rational-square-factor-v1','denominator':D,'support':[list(w) for w in data[0]],'rows':factor.tolist()}
        a.factor.write_text(json.dumps(obj,separators=(',',':'))+'\n')
        print('discovery',discovery,flush=True)
    else:discovery=None
    factor=read_factor(a.factor,data)
    receipt=verify(data,factor);receipt['factor_sha256']=hashlib.sha256(a.factor.read_bytes()).hexdigest();receipt['source_binding']=bindings;receipt['discovery']=discovery
    a.receipt.write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))

if __name__=='__main__':main()
