"""Recompute the one-sided probe and rotation-gauge counterexamples of SM S6."""
import csv
from pathlib import Path
import numpy as np

out = Path(__file__).resolve().parents[1] / 'work/results'
out.mkdir(exist_ok=True, parents=True)
rows = []
for l in (0.08,0.04,0.02,0.01,0.005,0.002):
    p = np.diag([1.,0.])
    o = np.array([[0.,1.],[0.,0.]])
    assert np.linalg.norm(o @ p - p @ o @ p) == 0
    assert np.linalg.norm(o @ p - p @ o) == 1
    h = np.array([[0.,l],[l,1.]])
    _, vec = np.linalg.eigh(h)
    one = vec[:,0] @ o @ vec[:,0]
    exact_one = -l / np.sqrt(1 + 4*l*l)
    p3 = np.diag([1.,1.,0.])
    o3 = np.zeros((3,3)); o3[0,1] = 1
    u = np.diag([1.,np.exp(1j*l),1.])
    h3 = np.diag([0.,l,1.])
    assert np.allclose(u@h3@u.conj().T, h3)
    assert np.allclose(o3@p3, p3@o3)
    e = np.diag((h3.diagonal() <= .5).astype(float))
    diff = e @ (o3 - u.conj().T @ p3 @ o3 @ p3 @ u) @ e
    phase = np.linalg.norm(diff,2)
    exact_phase = 2*np.sin(l/2)
    assert abs(one-exact_one) < 1e-13 and abs(phase-exact_phase) < 1e-13
    rows.append([l,one,exact_one,abs(one)/l,phase,exact_phase,phase/l])
with (out/'boundaries.csv').open('w',newline='') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow(['l','one_sided','one_exact','abs_one_over_l','gauge_error','gauge_exact','gauge_over_l'])
    w.writerows(rows)
print('SM S6: two counterexamples, six strengths each.')
