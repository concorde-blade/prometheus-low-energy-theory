"""Independent finite diagnostics, not a test of the uniform infinite iteration."""
from pathlib import Path
import os, csv, json, math, sys
root=Path(__file__).resolve().parents[1]
this=root/'work'/'results';this.mkdir(parents=True,exist_ok=True)
for key,s in [('TMPDIR','tmp'),('MPLCONFIGDIR','cache/mpl'),('XDG_CACHE_HOME','cache')]:
    p=root/'work'/s;p.mkdir(exist_ok=True,parents=True);os.environ[key]=str(p)
os.environ['VECLIB_MAXIMUM_THREADS']='1';os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
import scipy, scipy.linalg as la
import matplotlib
matplotlib.use('Agg');import matplotlib.pyplot as plt
from functools import reduce
kron=lambda *z:reduce(np.kron,z)
norm=lambda x:float(la.norm(x,2));dag=lambda a:a.conj().T
X=np.array([[0.,1.],[1.,0.]]);Z=np.diag([1.,-1.]);Q=np.diag([0.,1.]);I=np.eye(2)
rng=np.random.default_rng(73143)
log={'seed':73143,'python':sys.version.split()[0],'numpy':np.__version__,'scipy':scipy.__version__,'matplotlib':matplotlib.__version__}
def save(name,rows):
    with (this/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
def chain(N,l):
    D=4**N;H=np.zeros((D,D));sites=np.arange(D).reshape((4,)*N)
    for i in range(N):
        H+=kron(np.eye(4**i),I,Q+l*X,np.eye(4**(N-1-i)))
        H+=l/2*(np.eye(D)-np.eye(D)[sites.swapaxes(i,(i+1)%N).ravel()])
    ef,uf=la.eigh(Q+l*X);r=math.sqrt(1+4*l*l);v=kron([1.,0.],uf[:,0]);Omega=kron(*([v]*N));W=kron(*([np.kron(I,uf[:,0,None])]*N)); K=H-ef[0]*N*np.eye(D);B=dag(W)@K@W
    assert norm(K@W-W@B)<1e-11 and la.norm(K@Omega)<1e-11
    E,U=la.eigh(K);F,V=la.eigh(B);x=kron(X,Z,np.eye(4**(N-1)))@Omega;y=kron(X,np.eye(2**(N-1)))@dag(W)@Omega
    grid=l*(1-np.cos(2*np.pi*np.arange(N)/N));deltas=[]
    for evals,wt,g,w in [(E,abs(dag(U)@x)**2,np.r_[grid,grid+r],np.repeat([1/r**2,1-1/r**2],N)/N),(F,abs(dag(V)@y)**2,grid,np.ones(N)/N)]:
        for e in np.unique(np.round(g,10)):
            deltas.append(abs(wt[abs(evals-e)<1e-8].sum()-w[abs(g-e)<1e-8].sum()))
    assert max(deltas)<1e-10
    return dict(N=N,coupling=l,levels=len(E),intertwining_residual=norm(K@W-W@B),max_bin_error=float(max(deltas)),measured_high_weight=float((abs(dag(U)@x)**2)[E>r/2].sum()),predicted=1-1/r**2)
log['rings']=[chain(n,l) for n in [3,4] for l in [.02,.08]]
# Test the exact order of the noncommuting factors on genuinely rectangular maps.
def rand(m,n):return rng.normal(size=(m,n))+1j*rng.normal(size=(m,n))
def unitary(n):return la.qr(rand(n,n))[0]
res=[];wrong=[];du=[]
for trial in range(64):
    W=unitary(11)[:,:6];s=np.diag([1,1,.87,.3,0,0]);R=W@s
    def d(x,y):return x@R-R@y,dag(R)@x-y@dag(R),.5*(s@s@y+y@s@s)-dag(R)@x@R
    x,u=unitary(11),unitary(11);y,v=unitary(6),unitary(6)
    _,m,D=d(x,y);p,_,C=d(u,v);_,_,T=d(x@u,y@v)
    res.append(norm(T-(D@v+y@C-m@p)));wrong.append(norm(T-(D@v+y@C+m@p)))
    du.append(norm(D-(.5*(s@(s@y-y@s)-(s@y-y@s)@s)+s@(y-dag(W)@x@W)@s)))
assert max(res+du)<1e-12 and min(wrong)>.1
log['rectangular']={'trials':len(res),'max_product_error':max(res),'max_double_error':max(du),'wrong_sign_min':min(wrong)}
# Repeated pulses from direct matrix exponentiation; controls both small and order-one probability regimes.
rows=[];tails=[]
for l in [.08,.04,.02,.01,.005,.002]:
    E,V=la.eigh(Q+l*X);r=(1+4*l*l)**.5;cycle=la.expm(-1j*(Q+l*X-E[0]*I)*np.pi/r)@Z
    for n in sorted({1,2,4,8,int(round(np.pi/(2*np.arctan(2*l))))}):
        z=abs(V[:,1]@np.linalg.matrix_power(cycle,n)@V[:,0])**2;p=np.sin(n*np.arctan(2*l))**2
        assert abs(z-p)<1e-11;rows.append(dict(l=l,n=n,direct=z,formula=p,ratio=z/(n*l)**2))
    G=np.array([[0,0,l],[0,0,0],[l,0,1.]])
    EG,V0=la.eigh(G,driver="evd");w=abs(V0[0,0])**2;delta=EG[1]-EG[0];gap=4*l**4/(1+r)**2;t=np.pi/gap
    # Evaluate phase difference, not two phases at times of order l**(-4).
    err=abs(1-w*np.exp(1j*(l*l-delta)*t));assert abs(err-(1+w))<1e-10
    tails.append(dict(l=l,full_error=1-w,second_order_error=err,t_star=t,nonpreserving_high=abs(V[:,1]@X@V[:,0])**2))
save('pulse.csv',rows);save('limits.csv',tails)
# Ancilla: energy measurements before/after a controlled kick on the flag. Compare a coherent record to explicit branches.
a=unitary(2);j=kron(I,a); kick=kron(np.diag([1,0]),a)+kron(Q,X); l=.08;E,V=la.eigh(Q+l*X);v=V[:,0];p=[np.outer(V[:,b],V[:,b]) for b in range(2)];z0=np.array([1.,0.]);psi=kron(v,z0,z0,z0)
first=sum(kron(p[b],I,[I,X][b],I) for b in [0,1]);last=sum(kron(p[b],I,I,[I,X][b]) for b in [0,1]);kick4=kron(kick,I,I)
records=np.sum(abs((last@kick4@first@kick4@psi).reshape(4,4))**2,axis=0)
explicit=np.array([la.norm(kron(p[d],I)@kick@kron(p[c],I)@kick@kron(v,z0))**2 for c in [0,1] for d in [0,1]])
assert np.max(abs(records-explicit))<1e-13
log['coherent_records']={'probabilities':records.tolist(),'branch_error':float(np.max(abs(records-explicit))),'TV_vs_reduced':float(1-records[0])}
(this/'checks.json').write_text(json.dumps(log,indent=2)+'\n');print(json.dumps(log,indent=2))
# Analytic figure, not a fit. Combine equal k and -k lines before plotting.
plt.rcParams.update({'font.family':'serif','font.size':7.4,'axes.linewidth':.65,'mathtext.fontset':'stix','pdf.fonttype':42})
fig,(a,b)=plt.subplots(1,2,figsize=(3.39,1.65),gridspec_kw={'width_ratios':[1.10,1.]});fig.subplots_adjust(left=.133,right=.989,bottom=.24,top=.945,wspace=.50)
l=.08;N=12;r=(1+4*l*l)**.5;en,c=np.unique(np.round(l*(1-np.cos(np.arange(N)*2*np.pi/N)),12),return_counts=True);x=np.r_[en,en+r];y=np.r_[c/N/r**2,c/N*(1-1/r**2)]
a.set_yscale('log');a.vlines(x,1.e-3,y,color='k',lw=.58);a.plot(x,y,'o',color='k',ms=2.35,mew=.2);a.set_xlim(-.08,1.28);a.set_ylim(.001,.46);a.set_xticks([0,.5,1]);a.set_ylabel('Line weight',labelpad=1.3);a.set_xlabel('Energy',labelpad=1.6);a.text(.44,.86,'(a)',transform=a.transAxes);a.tick_params(which='minor',length=0)
u=np.linspace(0,20,600);f=lambda n:np.sin(n*np.arctan(2*l))**2;b.plot(u,f(u),'-k',lw=.85);ns=np.arange(21);b.plot(ns,f(ns),'ok',ms=2.25);b.axhline(0,color='0.3',lw=.8,ls='--');b.set_ylim(-.06,1.08);b.set_xlim(-.8,20.8);b.set_xticks([0,10,20]);b.set_yticks([0,.5,1]);b.set_ylabel('Excitation probability',labelpad=1);b.set_xlabel('Pulses $n$',labelpad=1.6);b.text(.06,.85,'(b)',transform=b.transAxes)
for ax in [a,b]:ax.tick_params(direction='out',pad=1.5,width=.6,length=2.6)
fig.savefig(this/'chain.pdf',metadata={'CreationDate':None,'ModDate':None});plt.close(fig)
save('figure_lines.csv',[dict(energy=u,weight=w) for u,w in zip(x,y)]);save('figure_cycles.csv',[dict(n=n,p=f(n)) for n in ns])
