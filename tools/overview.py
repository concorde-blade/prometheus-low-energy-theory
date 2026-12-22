"""Three exact examples. Only writes to work/results; no fitting or remote data."""
from pathlib import Path
import os
root = Path(__file__).resolve().parents[1]
out = root/'work/results'; out.mkdir(parents=True,exist_ok=True)
os.environ['MPLCONFIGDIR'] = str(root/'work/cache/mpl')
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({'font.family':'DejaVu Sans', 'font.size':9.6, 'axes.linewidth':.7,
    'axes.spines.top':False, 'axes.spines.right':False,'mathtext.fontset':'dejavusans',
    'text.color':'#181818','xtick.color':'#323232','ytick.color':'#323232','axes.labelcolor':'#202020',
    'axes.titleweight':'bold','axes.titlesize':10.6,'pdf.fonttype':42})
fig, axes = plt.subplots(1,3,figsize=(11.4,3.25))
fig.subplots_adjust(left=.067,right=.982,top=.819,bottom=.23,wspace=.39)
l=.08; r=np.sqrt(1+4*l*l); N=12; w=(1+1/r)/2
ax,b,c=axes
for a in axes:
    a.tick_params(direction='out',length=3,width=.65,pad=4)
    a.set_axisbelow(True);a.grid(axis='y',ls=':',lw=.6,color='.76')
energies,cnt = np.unique(np.round(l*(1-np.cos(2*np.pi*np.arange(N)/N)),12),return_counts=True)
ax.set_title('A   Local spectral measure',loc='left',pad=14)
for offset,weight in [(0,1/r**2),(r,1-1/r**2)]:
    z=energies+offset; y=weight*cnt/N
    ax.vlines(z,.001,y,color='k',linewidth=1);ax.scatter(z,y,facecolors='white' if offset else 'k',edgecolors='k',s=12,lw=.9,zorder=3)
ax.set_yscale('log');ax.set_ylim(.001,.38);ax.set_xlim(-.065,1.25);ax.set_xlabel('Energy  /  $g$');ax.set_ylabel('Weight per line');ax.set_xticks([0,.4,.8,1.2]);ax.minorticks_off()
ax.text(.24,.093,'97.50%',ha='left',va='center');ax.text(.925,.012,'2.50%',ha='center')
b.set_title('B   Transition probability',loc='left',pad=14)
n=np.arange(21);y=np.sin(n*np.arctan(2*l))**2
b.plot(n,y,'o-',ms=4,lw=1.1,color='k'); b.axhline(0,ls='--',color='.45',lw=1.2)
b.set(ylim=(-.045,1.1),xlim=(-.5,20.5),xticks=[0,5,10,15,20],yticks=[0,.5,1],xlabel='Number of cycles',ylabel='Excitation probability')
b.annotate('99.98%',(10,y[10]),xytext=(10,.65),ha='center',arrowprops=dict(arrowstyle='-',color='k',lw=.7))
c.set_title('C   Autocorrelation error',loc='left',pad=14)
s=np.linspace(0,2,401); z=np.sqrt((1-w)**2+4*w*np.sin(np.pi*s/2)**2)
c.plot(s,z,'k-',lw=1.6,label='Second-order truncation'); c.axhline(1-w,linestyle='--',lw=1.5,color='.4',label='Full compression')
c.set(xlim=(0,2),ylim=(-.08,2.2),xticks=[0,.5,1,1.5,2],yticks=[0,1,2],xlabel='Reduced time  $t/t_*$' ,ylabel='Correlation error')
c.text(1,1.23,'Second order',ha='center');c.text(1,.22,'Full compression',ha='center',color='.25')
fig.savefig(out/'overview.pdf',metadata={'CreationDate':None,'ModDate':None})
fig.savefig(out/'overview.png',dpi=180);plt.close(fig)
