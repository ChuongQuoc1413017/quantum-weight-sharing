# -*- coding: utf-8 -*-
"""
Created on Thursday Dec 17, 2026

Morphisms of the category CPTP: quantum channels between quantum-classical systems, stored as Kraus operators
    - f >> g (first f, then g), f @ g (side by side), f.direct_sum(g), copair(f, g): A + B -> C
    - transfer()   : real matrix of the channel in Hermitian bases (two channels are equal iff these are equal)
    - difference() : f - g as a vector, with the transfer matrices (small systems) or on fixed random states
    - structural channels: identity, unitary, discard, prepare, copy (classical systems only), dephasing,
      controlled (a classical register selects the channel), permute_wires
"""
import numpy as np
from Qcat.Qobject import System, Quantum, Classical, UNIT

class NoBroadcastingError(TypeError):
    """raised when a quantum system would have to be copied"""

class Channel(object):
    """completely positive trace-preserving map rho -> sum_k K_k rho K_k^+"""

    def __init__(self, kraus, source, target, check=False):
        kraus = np.asarray(kraus, dtype=complex)
        self.kraus = kraus[None] if kraus.ndim == 2 else kraus
        self.source, self.target = source, target
        if self.kraus.shape[1:] != (target.dim, source.dim):
            raise ValueError(f"Kraus operators of shape {self.kraus.shape[1:]}, expected {(target.dim, source.dim)}")
        if check and self.cptp_error() > 1e-9:
            raise ValueError("the Kraus operators do not define a channel between these systems")

    def __call__(self, rho):
        """Schrodinger picture: the output state"""
        return np.einsum('kab,bc,kdc->ad', self.kraus, rho, self.kraus.conj(), optimize=True)

    def heisenberg(self, observable):
        """Heisenberg picture: the observable pulled back to the input, sum_k K_k^+ O K_k"""
        return np.einsum('kba,bc,kcd->ad', self.kraus.conj(), observable, self.kraus, optimize=True)

    def cptp_error(self, seed=0):
        """trace preservation on the blocks of the source, block-diagonal output (positivity is automatic)"""
        trace = self.heisenberg(np.eye(self.target.dim))*self.source.mask - np.eye(self.source.dim)
        out = self(self.source.random_state(seed))*(1 - self.target.mask)
        return max(np.abs(trace).max(), np.abs(out).max())

    def __rshift__(self, other):
        """first self, then other"""
        if self.target != other.source:
            raise TypeError(f"cannot compose: {self.target} is not {other.source}")
        kraus = np.einsum('kab,lbc->klac', other.kraus, self.kraus, optimize=True)
        return Channel(kraus.reshape(-1, *kraus.shape[2:]), self.source, other.target).compress()

    def __matmul__(self, other):
        """self and other side by side"""
        kraus = np.einsum('kab,lcd->klacbd', self.kraus, other.kraus)
        source, target = self.source @ other.source, self.target @ other.target
        return Channel(kraus.reshape(-1, target.dim, source.dim), source, target)

    def direct_sum(self, other):
        """self on the first summand, other on the second one"""
        left = self >> inject(self.target, other.target, 0)
        right = other >> inject(self.target, other.target, 1)
        return copair(left, right)

    def compress(self, tol=1e-14):
        """fewer Kraus operators (eigenvectors of the Choi matrix) when there are more than dim_in dim_out"""
        size = self.source.dim*self.target.dim
        if len(self.kraus) <= size:
            return self
        vectors = self.kraus.reshape(len(self.kraus), -1)
        w, v = np.linalg.eigh(vectors.T @ vectors.conj())
        keep = w > tol
        kraus = (v[:, keep]*np.sqrt(w[keep])).T.reshape(-1, self.target.dim, self.source.dim)
        return Channel(kraus, self.source, self.target)

    def transfer(self):
        """real matrix R_ab = Tr(B_a f(B_b)) in the Hermitian bases of the systems"""
        n, m = self.target.dim, self.source.dim
        flat = self.kraus.reshape(len(self.kraus), -1)
        choi = (flat.T @ flat.conj()).reshape(n, m, n, m)
        super_op = choi.transpose(0, 2, 1, 3).reshape(n*n, m*m)
        out = self.target.basis().reshape(-1, n*n).conj() @ super_op @ self.source.basis().reshape(-1, m*m).T
        return out.real

    def __repr__(self):
        return f"Channel({self.source} -> {self.target}, {len(self.kraus)} Kraus)"

def difference(f, g, max_size=2**10, probes=3):
    """f - g as a real vector, zero iff the channels are equal
    above max_size = dim_in dim_out the channels are compared on fixed random states: a nonzero linear map vanishes
    on a random state with probability zero"""
    if f.source != g.source or f.target != g.target:
        raise TypeError("the channels do not have the same type")
    if f.source.dim*f.target.dim <= max_size:
        return (f.transfer() - g.transfer()).ravel()
    out = []
    for seed in range(probes):
        rho = f.source.random_state(seed)*f.source.dim
        delta = (f(rho) - g(rho)).ravel()
        out += [delta.real, delta.imag]
    return np.concatenate(out)

def distance(f, g):
    """largest entry of f - g"""
    return np.abs(difference(f, g)).max()

# ---------------------------------------------------------------- structural channels
def identity(system):
    return Channel(np.eye(system.dim), system, system)

def unitary(u):
    return Channel(u, Quantum(len(u)), Quantum(len(u)))

def discard(system):
    """the only channel to the trivial system: the trace"""
    return Channel(np.eye(system.dim)[:, None, :], system, UNIT)

def prepare(rho, system=None):
    """UNIT -> system, the state rho"""
    w, v = np.linalg.eigh(rho)
    keep = w > 1e-14
    return Channel((v[:, keep]*np.sqrt(w[keep])).T[:, :, None], UNIT, Quantum(len(rho)) if system is None else system)

def dephasing(system):
    """forget the coherences (measure in the computational basis)"""
    eye = np.eye(system.dim)
    return Channel(np.einsum('ka,kb->kab', eye, eye), system, system)

def copy(system):
    """system -> system @ system, only defined for a classical system (no-broadcasting theorem)"""
    if not system.is_classical:
        raise NoBroadcastingError(f"{system} is not classical: it has no copy channel (no-broadcasting theorem)")
    n = system.dim
    kraus = np.zeros((n, n*n, n))
    kraus[np.arange(n), np.arange(n)*(n + 1), np.arange(n)] = 1
    return Channel(kraus, system, system @ system)

def inject(a, b, side):
    """A -> A + B (side 0) or B -> A + B (side 1)"""
    eye = np.eye(a.dim + b.dim)
    return Channel(eye[:, :a.dim] if side == 0 else eye[:, a.dim:], b if side else a, a + b)

def copair(f, g):
    """[f, g]: A + B -> C, f on the first summand and g on the second one"""
    if f.target != g.target:
        raise TypeError("copair needs channels with the same target")
    left = np.concatenate([f.kraus, np.zeros((len(f.kraus), f.target.dim, g.source.dim))], axis=2)
    right = np.concatenate([np.zeros((len(g.kraus), f.target.dim, f.source.dim)), g.kraus], axis=2)
    return Channel(np.concatenate([left, right]), f.source + g.source, f.target)

def controlled(channels):
    """Classical(n) @ A -> B, (i, rho) -> channels[i](rho)"""
    n, eye = len(channels), np.eye(len(channels))
    kraus = [np.kron(eye[i][None], k) for i, f in enumerate(channels) for k in f.kraus]
    return Channel(kraus, Classical(n) @ channels[0].source, channels[0].target)

def permute_wires(systems, order):
    """systems[0] @ systems[1] @ ... -> systems[order[0]] @ systems[order[1]] @ ..."""
    dims = [s.dim for s in systems]
    index = np.arange(int(np.prod(dims))).reshape(dims).transpose(order).ravel()
    source = target = UNIT
    for s in systems:
        source = source @ s
    for k in order:
        target = target @ systems[k]
    return Channel(np.eye(len(index))[index], source, target)

def random_channel(source, target, rng=None, rank=None):
    """random channel with the given number of Kraus operators (from a random isometry)"""
    rng = np.random.default_rng(rng)
    rank = source.dim*target.dim if rank is None else rank
    g = rng.normal(size=(rank*target.dim, source.dim)) + 1j*rng.normal(size=(rank*target.dim, source.dim))
    channel = Channel(np.linalg.qr(g)[0].reshape(rank, target.dim, source.dim), source, target)
    if target.mask.all():
        return channel
    blocks = [np.diag([float(l == k) for l in target.labels]) for k in range(len(target.blocks))]
    return channel >> Channel(blocks, target, target)

# ---------------------------------------------------------------- no-broadcasting
def broadcast_fidelity(system):
    """best average fidelity of the two marginals of a channel A -> A @ A on the pure states of the worst block
    (1 iff the system is classical)
        F = max_J Tr(J Omega), Omega = int psi^T @ (psi @ 1 + 1 @ psi)/2 dpsi, J = Choi matrix of the channel
        F <= d lambda_max(Omega), reached by the universal cloner: (d + 3)/(2 (d + 1)), 5/6 for a qubit"""
    out = 1.0
    for d in system.blocks:
        eye = np.eye(d)
        omega_vec = np.einsum('ab,cd->acbd', eye, eye).reshape(d*d, d*d)               # unnormalized |phi+><phi+| below
        phi = eye.reshape(-1, 1)
        pair = (omega_vec + phi @ phi.T)/(d*(d + 1))                                   # int psi^T @ psi
        first = np.kron(pair, eye).reshape([d]*6)                                      # input, copy 1, copy 2
        omega = (first + first.transpose(0, 2, 1, 3, 5, 4)).reshape(d**3, d**3)/2
        out = min(out, d*np.linalg.eigvalsh(omega)[-1])
    return float(out)
