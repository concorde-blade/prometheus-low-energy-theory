"""Exact examples and finite-size energy scales, from SM S6. No fit or remote data."""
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
fig.savefig(out/'overview.png',dpi=180)

# The same axes, exported separately for narrow screens.
fig.canvas.draw()
for axis, name in zip(axes, ('spectrum', 'pulses', 'phase')):
    box = axis.get_tightbbox(fig.canvas.get_renderer()).transformed(fig.dpi_scale_trans.inverted())
    fig.savefig(out / (name + '.png'), dpi=240, bbox_inches=box.padded(.12))
plt.close(fig)

# Even exchange rings, SM S6, Eq. (S43). The spin-wave eigenvalue is
# an upper bound on the many-body gap, not an assumption about its value.
# N*l/2 is a product-state expectation, not necessarily an eigenvalue.
sites = 2 ** np.arange(2, 9)
omega = 2 * l * np.sin(np.pi / sites) ** 2
alternating = sites * l / 2
fig, ax = plt.subplots(figsize=(6.25, 3.35))
fig.subplots_adjust(left=.137, right=.964, top=.946, bottom=.195)
ax.set_xscale('log', base=2)
ax.set_yscale('log')
ax.set_xlim(3.65, 280)
ax.set_ylim(1.e-5, 22.)
ax.set_xticks(sites, [str(n) for n in sites])
ax.set_yticks([1.e-5, 1.e-3, 1.e-1, 1., 10.])
ax.minorticks_off()
ax.tick_params(labelsize=12, length=3.5, width=.8)
ax.set_axisbelow(True)
ax.grid(axis='y', ls=':', lw=.65, color='.79')
ax.set_xlabel(r'Ring size $N$', fontsize=12)
ax.set_ylabel(r'Energy / $g$', fontsize=12)
ax.plot(sites, alternating, 's-', ms=5.4, mfc='white', mew=1.2, lw=1.4, color='.26')
ax.axhline(r, ls=(0, (5, 3)), lw=1.45, color='.12')
ax.plot(sites, omega, 'o-', ms=5.0, lw=1.5, color='black')
ax.text(43, 4.8, r'$N\ell/2$', va='center', ha='center', fontsize=13)
ax.text(5.0, 2.8, r'$r=\sqrt{1+4\ell^2}$', va='center', fontsize=12)
ax.text(17, .0012, r'$\omega_1$', va='center', ha='center', fontsize=14)
fig.savefig(out/'ring-scales.pdf', metadata={'CreationDate':None, 'ModDate':None})
fig.savefig(out/'ring-scales.png', dpi=240)
plt.close(fig)
