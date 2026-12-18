# -*- coding: utf-8 -*-
"""
Created on Thursday Dec 17, 2026

How well can one copy of a quantum weight be used n times? (theorems and proofs: Weight_Tying_Theorem.md)
    layer        : QuantumPara V, P @ A -> B, its normalized Choi state J_V lives on P' @ A' @ B
    n-sharing    : a causal device that receives one weight state, then n inputs one after the other, and gives n outputs
    sharing error: e_n(V) = min over devices of the average over the uses j of (1/2) ||J_j - J_V||_1
    classical-weight layer: measure the weight once, then use the outcome, V(p @ rho) = sum_y Tr(M_y p) V_y(rho)
    distance     : Delta(V) = min over classical-weight layers C of (1/2) ||J_C - J_V||_1
    Theorem      : Delta(V) - (d_A d_B - 1/2) sqrt(c / n) <= e_n(V) <= Delta(V), c = min(d_P - 1, 2 ln d_P)
                   (c = d_P - 1 is machine-checked in lean/QcatSharing.lean)
    - sharing_error      : e_n(V), semidefinite program (small systems, needs cvxpy)
    - classical_distance : lower and upper bounds of Delta(V), semidefinite programs (needs cvxpy)
    - cloning_layer_error: closed form for the layer that outputs its weight, (1 - 1/d)(1 - 1/n)
    - rounding           : the classical-weight layer that the proof builds from a given device
"""
import numpy as np
from Qcat.Qobject import Quantum
from Qcat.Qchannel import Channel, identity, discard
from Qcat.Qpara import QuantumPara
from Qcat.Qmonad import covariance_mask, dephasing_visibility

def choi_state(layer):
    """(id @ V)(Phi_PP' @ Phi_AA') on P' @ A' @ B"""
    size = layer.channel.source.dim
    vectors = layer.channel.kraus.transpose(0, 2, 1).reshape(len(layer.channel.kraus), -1)/np.sqrt(size)
    return vectors.T @ vectors.conj()

def partial_swap_layer(theta, d=2):
    """the weight p interacts with the data by exp(-i theta SWAP) and is thrown away
    (theta = 0: the weight is ignored, theta = pi/2: the output is the weight)"""
    swap = np.eye(d*d).reshape([d]*4).transpose(0, 1, 3, 2).reshape(d*d, d*d)
    u = np.cos(theta)*np.eye(d*d) - 1j*np.sin(theta)*swap
    q = Quantum(d)
    return QuantumPara(q, Channel(u, q @ q, q @ q) >> (discard(q) @ identity(q)), q)

def covariant_layer(d_in, d_out, seed=0, rank=2):
    """random layer with a qubit weight that is dephasing-covariant in the data for every weight state"""
    from Qcat.Qchannel import random_channel
    p, a, b = Quantum(2), Quantum(d_in), Quantum(d_out)
    kraus = random_channel(p @ a, b, seed, rank).kraus
    flat = kraus.transpose(0, 2, 1).reshape(len(kraus), -1)
    lam = dephasing_visibility(d_in, d_out)
    multiplier = np.kron(np.ones((2, 2)), lam*covariance_mask(d_in, d_out) + (1 - lam)*np.eye(d_in*d_out))
    w, v = np.linalg.eigh((flat.T @ flat.conj())*multiplier)
    keep = w > 1e-13
    kraus = (v[:, keep]*np.sqrt(w[keep])).T.reshape(-1, 2*d_in, d_out).transpose(0, 2, 1)
    return QuantumPara(p, Channel(kraus, p @ a, b), a)

def separation_layer():
    """a layer with Delta = 0 < Delta_M = (sqrt(2) - 1)/4: perfectly shareable, but not by equivariant parts
        measure the qubit weight along one of the 4 equatorial directions m_y = (|0> + i^y |1>)/sqrt(2), M_y = |m_y><m_y|/2,
        then apply the isometry T_y: |0> -> (i^y |0> + i^-y |1>)/sqrt(2), |1> -> |2>
    every T_y breaks the dephasing symmetry, the average over y does not, for every weight state
    returns (layer, weight directions, isometries)"""
    p, a, b = Quantum(2), Quantum(2), Quantum(3)
    kets = [np.array([1, 1j**y])/np.sqrt(2) for y in range(4)]
    parts = [np.array([[1j**y/np.sqrt(2), 0], [1j**(-y)/np.sqrt(2), 0], [0, 1]]) for y in range(4)]
    kraus = [np.kron(m.conj()[None]/np.sqrt(2), t) for m, t in zip(kets, parts)]
    return QuantumPara(p, Channel(kraus, p @ a, b), a), np.array([np.outer(m, m.conj()) for m in kets]), parts

SEPARATION = (np.sqrt(2) - 1)/4

def equivariant_approximation():
    """the closest classical-weight layer with equivariant parts: same measurement, Choi matrix of part y = matrix of
    T_y without its forbidden entries and with the coherences divided by sqrt(2)"""
    p, a, b = Quantum(2), Quantum(2), Quantum(3)
    _, _, isometries = separation_layer()
    kraus = []
    for y, t in enumerate(isometries):
        v = t.T.reshape(-1)
        choi = np.outer(v, v.conj())*(covariance_mask(2, 3)/np.sqrt(2) + (1 - 1/np.sqrt(2))*np.eye(6))
        w, u = np.linalg.eigh(choi)
        m = np.array([1, 1j**y]).conj()/2
        kraus += [np.kron(m[None], np.sqrt(x)*u[:, k].reshape(2, 3).T) for k, x in enumerate(w) if x > 1e-14]
    return QuantumPara(p, Channel(kraus, p @ a, b), a)

def equivariance_penalty(layer):
    """(d - 2)/(d - 1) (1/2) ||J_V - J_(V dephasing)||_1, upper bound of Delta_M(V) - Delta(V) for a covariant layer"""
    a, b, p = layer.source.dim, layer.target.dim, layer.param.dim
    state = choi_state(layer)
    diagonal = state*np.kron(np.ones((p, p)), np.kron(np.eye(a), np.ones((b, b))))
    return (1 - dephasing_visibility(a, b))*np.abs(np.linalg.eigvalsh(state - diagonal)).sum()/2

def cloning_layer_error(d, n):
    """e_n for the layer V(p @ rho) = p, reached by the universal cloner"""
    return (1 - 1/d)*(1 - 1/n)

def sharing_penalty(d_weight, d_in, d_out, n):
    """the term (d_A d_B - 1/2) sqrt(c / n) of the theorem, c = min(d_P - 1, 2 ln d_P)"""
    return (d_in*d_out - 0.5)*np.sqrt(min(d_weight - 1, 2*np.log(d_weight))/n)

def max_uses(delta, d_weight, d_in, d_out, error=0.0):
    """no device can share a layer at distance delta more than this number of times with the given error"""
    if error >= delta:
        return np.inf
    return min(d_weight - 1, 2*np.log(d_weight))*((d_in*d_out - 0.5)/(delta - error))**2

def cloner(d, n):
    """universal 1 -> n cloner: rho -> c S (rho @ 1) S, S = projector on the symmetric subspace"""
    from itertools import permutations
    index = np.arange(d**n).reshape([d]*n)
    s = np.mean([np.eye(d**n)[index.transpose(p).ravel()] for p in permutations(range(n))], axis=0)
    rest = d**(n - 1)
    kraus = s.reshape(d**n, d, rest).transpose(2, 0, 1)
    scale = np.trace(sum(k.T @ k for k in kraus))/d
    return Channel(kraus/np.sqrt(scale), Quantum(d), Quantum(d)**n)

# ---------------------------------------------------------------- semidefinite programs
def _solve(problem, solver, **options):
    """solve and refuse a result that the solver does not call optimal (values are exact up to the solver accuracy)"""
    problem.solve(solver=solver, **options)
    if problem.status not in ('optimal', 'optimal_inaccurate'):
        raise RuntimeError(f"the semidefinite program was not solved: {problem.status}")

def _partial(x, dims, keep):
    """partial trace that keeps the given subsystems (cvxpy expression)"""
    import cvxpy as cp
    dims = list(dims)
    for k in reversed(range(len(dims))):
        if k not in keep:
            x = cp.partial_trace(x, dims, axis=k)
            dims.pop(k)
    return x

def sharing_error(layer, n, solver='SCS', eps=1e-6, symmetric=False):
    """e_n(V) as a semidefinite program over the Choi states of the causal devices
    symmetric=True: only devices that are dephasing-covariant at every use, jointly with the other uses
    size d_P (d_A d_B)^n: qubit layers with n = 2 take about a second, n = 3 did not finish in 9 minutes with SCS"""
    import cvxpy as cp
    p, a, b = layer.param.dim, layer.source.dim, layer.target.dim
    target, dims = choi_state(layer), [p] + [a, b]*n
    w = cp.Variable((int(np.prod(dims)),)*2, hermitian=True)
    constraints, x, left = [w >> 0], w, dims
    if symmetric:
        digits = np.array(np.unravel_index(np.arange(int(np.prod(dims))), dims))
        for j in range(n):
            same_in, same_out = (digits[i][:, None] == digits[i][None, :] for i in (1 + 2*j, 2 + 2*j))
            constraints.append(cp.multiply((same_in != same_out).astype(float), w) == 0)
    for k in range(n):                                               # causality: output k does not see later inputs
        x = cp.partial_trace(x, left, axis=len(left) - 1)
        smaller = cp.partial_trace(x, left[:-1], axis=len(left) - 2)
        constraints.append(x == cp.kron(smaller, np.eye(a)/a))
        x, left = smaller, left[:-2]
    constraints.append(x == np.eye(p)/p)
    plus = [cp.Variable((p*a*b,)*2, hermitian=True) for _ in range(n)]
    for j in range(n):
        constraints += [plus[j] >> 0, plus[j] >> _partial(w, dims, {0, 1 + 2*j, 2 + 2*j}) - target]
    problem = cp.Problem(cp.Minimize(sum(cp.real(cp.trace(x)) for x in plus)/n), constraints)
    _solve(problem, solver, **({'eps': eps, 'max_iters': 50000} if solver == 'SCS' else {}))
    return float(problem.value)

def qubit_directions():
    """12 pure qubit states, the vertices of an icosahedron on the Bloch sphere"""
    g = (1 + np.sqrt(5))/2
    v = np.array([np.roll([0, s, t*g], k) for k in range(3) for s in (1, -1) for t in (1, -1)])/np.sqrt(1 + g*g)
    pauli = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
    return (np.eye(2) + np.einsum('ni,iab->nab', v, pauli))/2

def classical_distance(layer, directions=None, covariant=False, solver='CLARABEL'):
    """(lower, upper) bounds of Delta(V); covariant=True: only classical-weight layers whose parts V_y are all
    dephasing-covariant (the distance Delta_M(V) of Equivariant_Sharing.md)
        lower: classical-weight layers replaced by the larger set with positive partial transpose on P'
        upper: the weight is measured along the given directions only (default: 12 directions of a qubit)"""
    import cvxpy as cp
    p, ab, a, b = layer.param.dim, layer.source.dim*layer.target.dim, layer.source.dim, layer.target.dim
    target = choi_state(layer)
    plus = cp.Variable((p*ab,)*2, hermitian=True)
    s = cp.Variable((p*ab,)*2, hermitian=True)
    common = [plus >> 0, plus >> s - target]
    if covariant:
        forbidden = 1 - covariance_mask(a, b)
        common.append(cp.multiply(np.kron(np.ones((p, p)), forbidden), s) == 0)
    objective = cp.Minimize(cp.real(cp.trace(plus)))
    ppt = [s >> 0, cp.partial_transpose(s, [p, ab], axis=0) >> 0, cp.partial_trace(s, [p*a, b], axis=1) == np.eye(p*a)/(p*a)]
    lower = cp.Problem(objective, common + ppt)
    _solve(lower, solver)
    directions = qubit_directions() if directions is None else directions
    weights = cp.Variable(len(directions), nonneg=True)
    parts = [cp.Variable((ab, ab), hermitian=True) for _ in directions]
    inner = [x >> 0 for x in parts] + [cp.partial_trace(x, [a, b], axis=1) == q*np.eye(a)/a for x, q in zip(parts, weights)]
    if covariant:
        inner += [cp.multiply(forbidden, x) == 0 for x in parts]
    inner += [sum(q*phi for q, phi in zip(weights, directions)) == np.eye(p)/p,
              s == sum(cp.kron(phi, x) for phi, x in zip(directions, parts))]
    upper = cp.Problem(objective, common + inner)
    _solve(upper, solver)
    return float(lower.value), float(upper.value)

# ---------------------------------------------------------------- the construction of the proof
def two_design(d):
    """projectors of a complete set of mutually unbiased bases for d = 2 or 4 (a 2-design), weight 1/(d + 1) each"""
    x, y, z = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])
    i = np.eye(2)
    classes = {2: [[x], [y], [z]],
               4: [[(z, i), (i, z)], [(x, i), (i, x)], [(y, i), (i, y)], [(x, y), (y, z)], [(y, x), (z, y)]]}[d]
    out = []
    for group in classes:
        ops = [g if d == 2 else np.kron(*g) for g in group]
        for signs in np.ndindex(*[2]*len(ops)):
            proj = np.eye(d, dtype=complex)
            for s, op in zip(signs, ops):
                proj = proj @ (np.eye(d) + (-1)**s*op)/2
            out.append(proj)
    return np.array(out)

def rounding(state, d_weight, d_in, d_out, n):
    """proof of the theorem, step by step: the Choi state of a device on P' @ (A' @ B)^n -> for every use j
    (marginal J_j, classical-weight layer sigma_j, mutual information I(P' : Y_j | Y_1 ... Y_{j-1}) in nats)"""
    size = d_in*d_out
    effects = two_design(size)/(size + 1)
    branches, out = [np.asarray(state)], []
    for j in range(n):
        rest = size**(n - 1 - j)
        marginal, sigma, info, following = 0, 0, 0.0, []
        for w in branches:                                             # one branch per past outcome, not normalized
            x = np.einsum('aibi->ab', w.reshape(d_weight*size, rest, d_weight*size, rest))
            t = x.reshape(d_weight, size, d_weight, size)
            weight, data, q = np.einsum('aibi->ab', t), np.einsum('aiaj->ij', t), np.trace(x).real
            if q < 1e-14:
                continue
            marginal, sigma = marginal + x, sigma + np.kron(weight, data)/q
            after = np.einsum('yji,aibj->yab', effects, t)
            info += q*_entropy(weight/q) - sum(np.trace(r).real*_entropy(r/np.trace(r).real) for r in after if np.trace(r).real > 1e-14)
            if j < n - 1:
                big = w.reshape(d_weight, size, rest, d_weight, size, rest)
                following += [np.einsum('ji,aixbjy->axby', e, big, optimize=True).reshape(d_weight*rest, -1) for e in effects]
        branches = following
        out.append((marginal, sigma, float(info)))
    return out

def _entropy(rho):
    w = np.linalg.eigvalsh(rho)
    w = w[w > 1e-15]
    return float(-(w*np.log(w)).sum())

# ---------------------------------------------------------------- separation that tends to 1 (Equivariant_Sharing.md, Theorem 7)
def unbiased_vectors(p):
    """u[c, k](x) = w^(k x + c x^2)/sqrt(p), w = exp(2 pi i/p), p an odd prime: p mutually unbiased bases c = 0, ..., p-1"""
    x = np.arange(p)
    c, k = np.meshgrid(x, x, indexing='ij')
    return np.exp(2j*np.pi*((k[..., None]*x + c[..., None]*x*x) % p)/p)/np.sqrt(p)

def unbiased_layer(p):
    """weight and data of dimension p, output of dimension p^2: measure the weight in a random unbiased basis c, result k,
    then |i> -> w^(k i) |i> @ sum_s w^(c s) |s>/sqrt(p); returns (layer, isometries T[c, k])"""
    u, x = unbiased_vectors(p), np.arange(p)
    w = np.exp(2j*np.pi/p)
    parts = np.zeros((p, p, p*p, p), dtype=complex)
    for c in range(p):
        for k in range(p):
            for i in range(p):
                parts[c, k, i*p + x, i] = w**((k*i + c*x) % p)/np.sqrt(p)
    kraus = [np.kron(u[c, k].conj()[None]/np.sqrt(p), parts[c, k]) for c in range(p) for k in range(p)]
    q = Quantum(p)
    return QuantumPara(q, Channel(kraus, q @ q, Quantum(p*p)), q), parts

def unbiased_overlap(p):
    """beta_p = (1/p) max ||sum_c |u[c, k_c]><u[c, k_c]| || over one vector per basis (exhaustive search, p = 3, 5, 7)
    Delta_M of unbiased_layer(p) is 1 - beta_p; the first two vectors are fixed by symmetry"""
    from itertools import product
    u, best = unbiased_vectors(p), 0.0
    choices = np.array(list(product(range(p), repeat=p - 2)))
    for part in np.array_split(choices, max(1, len(choices)//4096)):
        vectors = np.stack([np.broadcast_to(u[0, 0], (len(part), p)), np.broadcast_to(u[1, 0], (len(part), p))]
                           + [u[c, part[:, c - 2]] for c in range(2, p)], axis=1)
        gram = vectors.conj() @ vectors.transpose(0, 2, 1)
        best = max(best, np.linalg.eigvalsh(gram)[:, -1].max())
    return float(best)/p

def unbiased_overlap_bound(p):
    """beta_p <= 1/p + (p - 1)/p^(3/2)"""
    return 1/p + (p - 1)/p**1.5
