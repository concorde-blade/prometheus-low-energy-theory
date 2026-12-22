"""Generate the four overview figures, without writing into figures/ or data/.

Figs. 1–3 are analytic schematics, not sampled spectra. Fig. 4 uses the
exchange-ring dispersion (S43) and the pulse probability (S45) in SM S6.
Run with the repository requirements. Outputs are under work/results/.
"""
from pathlib import Path
import csv
import io
import os

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'work/results'
OUT.mkdir(parents=True, exist_ok=True)
os.environ['MPLCONFIGDIR'] = str(ROOT / 'work/cache/mpl')

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch
import numpy as np

plt.rcParams.update({
    'font.family': 'DejaVu Sans', 'font.size': 12, 'mathtext.fontset': 'stix',
    'axes.spines.top': False, 'axes.spines.right': False, 'axes.linewidth': .85,
    'axes.labelcolor': '.09', 'text.color': '.07', 'xtick.color': '.15',
    'ytick.color': '.15', 'pdf.fonttype': 42, 'lines.solid_capstyle': 'butt',
})
DPI = 240


def export(fig, name, vector=True):
    """One identical drawing for print and both monochrome screen themes."""
    if vector:
        fig.savefig(OUT / f'{name}.pdf', metadata={'CreationDate': None, 'ModDate': None})
    mem = io.BytesIO()
    fig.savefig(mem, format='png', dpi=DPI, facecolor='white')
    mem.seek(0)
    gray = plt.imread(mem, format='png')[:, :, 0]
    for suffix, plane in (('', gray), ('-dark', .98 - .90 * gray)):
        plt.imsave(OUT / f'{name}{suffix}.png', plane, cmap='gray', vmin=0, vmax=1, dpi=DPI)
    plt.close(fig)


def diagram(width, height):
    fig = plt.figure(figsize=(width, height))
    ax = fig.add_axes([0, 0, 1, 1], xlim=(0, 1), ylim=(0, 1))
    ax.set_axis_off()
    return fig, ax


def label(ax, x, y, value, size=12, weight='normal', color='.08', **kwargs):
    return ax.text(x, y, value, ha='center', va='center', fontsize=size,
                   weight=weight, color=color, **kwargs)


def arrow(ax, x, y, u, v, color='.15'):
    ax.add_patch(FancyArrowPatch((x, y), (u, v), arrowstyle='-|>', mutation_scale=10,
                                 linewidth=1, color=color, shrinkA=0, shrinkB=0))


def window():
    # Coordinates are diagram positions only. No uniform gap at either end.
    fig, ax = diagram(5.35, 1.82)
    left, cut, right = .115, .638, .956
    ax.fill_between([left, cut], .195, .78, color='.943', linewidth=0)
    label(ax, (left + cut)/2, .893, 'Exact correspondence', 12.4, 'bold')
    label(ax, .81, .893, 'Beyond cutoff', 11.4, color='.31')
    levels = (left, .141, .196, .28, .317, .342, .44, .532, .575, .613)
    for x in levels:
        ax.plot([x, x], [.32, .661], color='.60', lw=.65, ls=(0, (2.5, 2.4)))
    for y, name, rest in ((.661, r'$K$', (.638, .66, .703, .746, .79, .81, .908, .931)),
                           (.32, r'$K_P$', (.68, .748, .837, .882))):
        label(ax, .052, y, name, 16)
        arrow(ax, .099, y, right, y, '.35')
        ax.plot(levels, [y]*len(levels), 'o', color='.05', ms=4.4, zorder=4)
        ax.plot(rest, [y]*len(rest), 'o', mfc='white', mec='.39', ms=4.3, mew=.95, zorder=4)
    ax.plot([cut, cut], [.17, .81], color='.08', lw=1, ls=(0, (4, 2.5)))
    label(ax, left, .087, r'$0$', 13.5)
    label(ax, cut, .087, r'$a=g-A|\lambda|$', 13.5)
    label(ax, .938, .087, r'$E$', 14)
    export(fig, 'spectral-window')


def construction():
    # The indicated intervals bound the transfer support *before* each
    # left inversion. A full inverse need not preserve the transfer band.
    fig, ax = diagram(5.35, 3.0)
    center, wide, narrow = .57, .29, .101
    for x in (center - wide, center, center + wide):
        ax.plot([x, x], [.65, .96], lw=.8, color='.53', ls=(0, (2.8, 2.5)))
    for y, width, text in ((.91, narrow, r'$b=A|\lambda|$'), (.745, wide, r'$b=\eta$')):
        label(ax, .108, y, text, 14.8)
        lo, hi = center - width, center + width
        ax.plot([lo, hi], [y, y], lw=2, color='.08')
        ax.plot([lo, hi], [y, y], 'o', ms=6, mfc='white', mec='.08', mew=1.1)
    label(ax, center - wide, .589, r'$-\nu_\alpha-\eta$', 13.5)
    label(ax, center, .589, r'$-\nu_\alpha$', 13.5)
    label(ax, center + wide, .589, r'$-\nu_\alpha+\eta<0$', 13.5)
    # Reading left to right: filter, correct from the left, filter, correct.
    for x, name in zip((.063, .404, .68, .929), ('C', 'Y', 'L', 'Z')):
        label(ax, x, .34, f'${name}$', 19)
    for lo, hi, op in ((.11, .36, r'$S^{A|\lambda|}\mathcal{F}_{A|\lambda|}$'),
                        (.45, .636, r'$\mathcal{F}_\eta$'), (.72, .884, r'$S^\eta$')):
        arrow(ax, lo, .34, hi, .34)
        label(ax, (lo+hi)/2, .428, op, 14)
    label(ax, .214, .115, r'$r_i=\sum_{\alpha:i} C_\alpha^\dagger Z_\alpha$', 14.5)
    arrow(ax, .411, .115, .575, .115)
    label(ax, .493, .183, 'transport', 10.2, color='.23')
    label(ax, .624, .115, r'$\mathcal{W}$', 17)
    arrow(ax, .675, .115, .745, .115)
    label(ax, .867, .115, r'$\mathcal{U}=\mathcal{W}V$', 15.7)
    export(fig, 'filter-transport')


def dependencies():
    # The optimal-quotient and full-trace arguments are separate branches.
    fig, ax = diagram(5.9, 3.63)
    label(ax, .50, .93, 'Filtered constraints and weighted transport', 12.4, 'bold')
    xs = (.162, .5, .838)
    ax.plot([xs[0], xs[-1]], [.854, .854], color='.23', lw=.95)
    for x, premise, result in zip(xs, ('Detector bound\nand quotient', 'Exact zero on\nthe window', 'Finite stopping\nand Gibbs bounds'),
                                     ('I   Energy', 'II   Inclusion', 'IV   Free energy')):
        arrow(ax, x, .854, x, .788)
        label(ax, x, .701, premise, 11.3, color='.22', linespacing=1.26)
        arrow(ax, x, .614, x, .541)
        label(ax, x, .487, result, 12.4, 'bold')
    arrow(ax, .5, .435, .5, .349)
    label(ax, .5, .298, 'III   Projectors', 12.4, 'bold')
    arrow(ax, .5, .24, .5, .145)
    label(ax, .5, .09, 'V   Response', 12.4, 'bold')
    label(ax, .14, .114, 'Locality and\nfixed gauge', 11.1, color='.22')
    arrow(ax, .266, .091, .34, .091)
    label(ax, .855, .114, 'Probe class and\nspectral margin', 11.1, color='.22')
    arrow(ax, .714, .091, .655, .091)
    export(fig, 'proof-dependencies')


def mobile_schematics():
    """Narrow versions of Figs. 2–3. Keep formula labels legible at 320 px."""
    fig, ax = diagram(3.78, 3.92)
    x = .51
    for center in (.168, x, .852):
        ax.plot([center, center], [.687, .967], color='.51', lw=.7, ls=(0, (2, 2)))
    for y, width, descr in ((.874, .127, r'$b=A|\lambda|$'), (.696, .342, r'$b=\eta$')):
        label(ax, .175, y+.071, descr, 13.5, bbox=dict(fc='white', ec='none', pad=1.2))
        span = [x-width, x+width]
        ax.plot(span, [y, y], lw=1.8, color='.09')
        ax.plot(span, [y, y], 'o', ms=5.5, mfc='white', mec='.08', mew=1)
    for pos, desc in ((.168, r'$-\nu_\alpha-\eta$'), (x, r'$-\nu_\alpha$'), (.852, r'$-\nu_\alpha+\eta$')):
        label(ax, pos, .615, desc, 13.8)
    for pos, k in zip((.056, .413, .677, .93), 'CYLZ'):
        label(ax, pos, .425, f'${k}$', 16.5)
    for lo, hi, op in ((.106, .362, r'$S^{A|\lambda|}\mathcal{F}_{A|\lambda|}$'),
                        (.467, .62, r'$\mathcal{F}_\eta$'), (.739, .877, r'$S^\eta$')):
        arrow(ax, lo, .425, hi, .425)
        label(ax, (lo+hi)/2, .504, op, 12.6)
    label(ax, .5, .268, r'$r_i=\sum_{\alpha:i} C_\alpha^\dagger Z_\alpha$', 14.4)
    label(ax, .2, .082, 'Transport', 11.4)
    arrow(ax, .37, .082, .488, .082)
    label(ax, .73, .082, r'$\mathcal{U}=\mathcal{W}V$', 16)
    export(fig, 'filter-transport-mobile', vector=False)

    fig, ax = diagram(3.92, 4.38)
    label(ax, .5, .949, 'Filtered constraints and transport', 11.5, 'bold')
    ax.plot([.039, .039], [.478, .89], color='.23', lw=.95)
    for y, mechanism, result in ((.816, 'Detector and\nquotient', 'I   Energy'),
                                 (.647, 'Finite stopping\nand Gibbs bounds', 'IV   Free energy'),
                                 (.478, 'Exact zero on\nthe window', 'II   Inclusion'),
                                 (.103, 'Locality, gauge,\nprobe class and\nspectral margin', 'V   Response')):
        if y > .4:
            ax.plot([.039, .084], [y, y], color='.23', lw=.95)
        label(ax, .292, y, mechanism, 10.65, color='.18', linespacing=1.23)
        arrow(ax, .493, y, .562, y)
        label(ax, .77, y, result, 11.8, 'bold')
    arrow(ax, .77, .435, .77, .33)
    label(ax, .77, .29, 'III   Projectors', 11.8, 'bold')
    arrow(ax, .77, .248, .77, .147)
    export(fig, 'proof-dependencies-mobile', vector=False)


def models():
    ell = .08
    r = np.sqrt(1 + 4*ell**2)
    sites = 2**np.arange(2, 9)
    wave = 2*ell*np.sin(np.pi/sites)**2
    product = sites*ell/2
    with (OUT/'ring-scales.csv').open('w', newline='') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow(['N', 'ell', 'spin_wave', 'flag_cost', 'alternating_expectation'])
        w.writerows(zip(sites, [ell]*len(sites), wave, [r]*len(sites), product))
    cycles = np.genfromtxt(ROOT/'data/figure_cycles.csv', delimiter=',', names=True)
    n, p = cycles['n'], cycles['p']
    np.testing.assert_array_equal(n, np.arange(21))
    np.testing.assert_allclose(p, np.sin(n*np.arctan(2*ell))**2, atol=1e-14, rtol=1e-13)
    np.testing.assert_allclose(wave, ell*(1-np.cos(2*np.pi/sites)), rtol=1e-12)
    for stacked in (False, True):
        if stacked:
            fig, (a, b) = plt.subplots(2, 1, figsize=(3.95, 6.1))
            fig.subplots_adjust(left=.194, right=.951, top=.928, bottom=.095, hspace=.61)
        else:
            fig, (a, b) = plt.subplots(1, 2, figsize=(8.24, 3.26))
            fig.subplots_adjust(left=.092, right=.974, top=.84, bottom=.194, wspace=.373)
        for ax, title in ((a, 'a   Exchange ring'), (b, 'b   Coherent pulses')):
            ax.tick_params(labelsize=10.8, length=3.5, pad=4)
            ax.set_axisbelow(True)
            ax.grid(axis='y', ls=':', color='.78', lw=.75)
            ax.set_title(title, loc='left', fontweight='bold', fontsize=13, pad=12)
        a.set_xscale('log', base=2)
        a.set_yscale('log')
        a.set(xlim=(3.5, 310), ylim=(1.e-5, 23))
        a.set_xticks(sites, [str(t) for t in sites])
        a.set_yticks([1.e-5, 1.e-3, 1.e-1, 1., 10.])
        a.minorticks_off()
        a.set_xlabel(r'Ring size $N$')
        a.set_ylabel(r'Energy / $g$')
        a.plot(sites, product, 's-', mfc='white', ms=5.5, mew=1, color='.30', lw=1.25)
        a.axhline(r, ls=(0, (5, 3)), lw=1.25, color='.13')
        a.plot(sites, wave, 'o-', color='.03', lw=1.4, ms=4.8)
        label(a, 9, 3.6, r'$r=\sqrt{1+4\ell^2}$', 12.5)
        a.annotate(r'$N\ell/2$', xy=(62, 2.7), xytext=(33, 6.7), ha='center', fontsize=12.5,
                   arrowprops=dict(arrowstyle='-', color='.25', lw=.75))
        label(a, 14, .00032, r'$\omega_1$', 14)
        b.set(xlim=(-.4, 20.42), ylim=(-.04, 1.1), xticks=[0, 5, 10, 15, 20], yticks=[0,.25,.5,.75,1])
        b.set_xlabel(r'Pulse cycles $n$')
        b.set_ylabel(r'Excitation probability $p_n$')
        b.plot(n, p, 'o-', color='.03', lw=1.25, ms=4.5)
        b.plot(10, p[10], 'o', ms=7, mfc='white', mec='.06', mew=1.35)
        b.annotate(r'$p_{10}=%.5f$' % p[10], xy=(10,p[10]-.045), xytext=(10,.505),
                   arrowprops=dict(arrowstyle='-', color='.20', lw=.85), ha='center', fontsize=13)
        export(fig, 'ring-pulses-mobile' if stacked else 'ring-pulses', vector=not stacked)


if __name__ == '__main__':
    window()
    construction()
    dependencies()
    mobile_schematics()
    models()
