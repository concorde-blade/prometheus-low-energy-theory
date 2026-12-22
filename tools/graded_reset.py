"""A finite adversarial example for S49 and the insertion identities. Not an entropy theorem."""
import os, json, numpy as np
from pathlib import Path
from functools import reduce
from itertools import product, permutations
out=Path(__file__).resolve().parents[1]/'work'/'results'; out.mkdir(parents=True,exist_ok=True)
kron=lambda seq:reduce(np.kron,seq)
p=np.array([0,1,1,0]); Z=np.diag((-1.)**p); I=np.eye(4); N=3
# local energies are deliberately not affine in occupations. Different good dimensions.
h=np.array([[0.,0.,1.3,1.3],[0.,1.1,0.,0.],[0.,1.4,0.,2.3]])
g=[list(np.where(t==0)[0]) for t in h];d=[len(a) for a in g];P=[np.diag((t==0).astype(float)) for t in h]
def jw(k,a,u):
    odd=p[a]!=p[u];M=np.outer(I[a],I[u]);return kron([Z if j<k and odd else (M if j==k else I) for j in range(N)])
def dag(a):return a.T.conj()
def err(x):return float(np.max(np.abs(x)))
def project(k,M):return kron([M if j==k else I for j in range(N)])
def entropy(x):
    e=np.linalg.eigvalsh(x);assert min(e)>-1.e-12;z=e[e>1.e-12];return -sum(z*np.log(z))
H0=sum(project(i,np.diag(t)) for i,t in enumerate(h));par=kron([Z]*N);good=kron(P)
# One fixed outcome with two specified excited sites; untouched site 2 stays in its kernel.
exc={0:2,1:1};occ=kron([np.diag(I[exc[i]]) if i in exc else P[i] for i in range(N)])
rng=np.random.default_rng(1455);a=rng.normal(size=occ.shape)+1j*rng.normal(size=occ.shape);rho=occ@a@dag(a)@occ;rho+=par@rho@par;rho/=np.trace(rho)
unrestricted=[];strings=[];signs=0;phases=[];maxerr=[]
for s in product(*(g[j] for j in exc)):
    r=[jw(j,a,u) for (j,u),a in zip(exc.items(),s)];A,B=r;C=A@B;unrestricted.append(C);strings.append(C@occ);sign=min((1,-1),key=lambda sign:err(C-sign*B@A));signs+=int(sign==-1)
    phases.append(sign);maxerr.append(err(C-sign*B@A));maxerr.append(err(C@rho@dag(C)-(B@A)@rho@dag(B@A)))
for i,A in enumerate(strings):
    for j,B in enumerate(strings): maxerr.append(err(dag(A)@B-(i==j)*occ))
D=len(strings);outstate=sum(C@rho@dag(C) for C in strings)/D
maxerr.extend([err(sum(C@dag(C) for C in strings)-good),err(sum(dag(C)@C for C in strings)-D*occ)])
delta=entropy(outstate)-entropy(rho);cost=np.trace(H0@(rho-outstate)).real
spec=lambda x:np.sort(np.linalg.eigvalsh(x)[np.linalg.eigvalsh(x)>1.e-11]);maxerr.append(err(spec(outstate)-np.repeat(spec(rho),D)/D));maxerr.append(abs(delta-np.log(D)));maxerr.append(abs(cost-sum(h[i,u] for i,u in exc.items())))
wrong=err(sum(A@dag(A) for A in unrestricted)-good)
assert wrong>.5 and signs>0 and max(maxerr)<1.e-11
log=dict(wrong_without_good_projector=wrong,seed=1455,dimension=4**N,local_good_dimensions=d,initial_nonzero_spectrum=spec(rho).tolist(),output_nonzero_spectrum=spec(outstate).tolist(),choices=D,order_signs=phases,entropy_change=float(delta),log_d=float(np.log(D)),H0_saved=float(cost),largest_error=float(max(maxerr)))
# One-site operation on a mixed input. The coherent sum is not a Kraus mixture.
chi=np.diag([.7,.3,0,0]);rho2=np.kron(np.diag(I[2]),chi);T=[np.kron(np.outer(I[a],I[2]),I)/np.sqrt(2) for a in [0,1]]
mixture=sum(A@rho2@dag(A) for A in T);coherent=sum(T)@rho2@dag(sum(T));log['kraus_mixture']=dict(incoherent=spec(mixture).tolist(),coherent=spec(coherent).tolist(),diff=float(entropy(mixture)-entropy(rho2)))
assert abs(log['kraus_mixture']['diff']-np.log(2))<1.e-12
# Trace multiplicity for the fixed outcome.
log['trace_multiplicity']=dict(tr_Pi=int(np.trace(occ)),sum_s=int(round(sum(np.trace(dag(C)@C) for C in strings))))
assert log['trace_multiplicity']['sum_s']==D*log['trace_multiplicity']['tr_Pi']
(out/'graded_reset.json').write_text(json.dumps(log,indent=2)+'\n');print(json.dumps(log,indent=2))
