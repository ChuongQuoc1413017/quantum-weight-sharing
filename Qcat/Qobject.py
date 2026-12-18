# -*- coding: utf-8 -*-
"""
Created on Thursday Dec 17, 2026

Objects of the category CPTP: finite-dimensional quantum-classical systems
    A system is a block-diagonal matrix algebra A = M_{d_1} + ... + M_{d_k} (+ = direct sum)
    - Quantum(d)   : one block of size d (a qudit)          - Classical(n) : n blocks of size 1 (an n-sided die)
    - A @ B        : both systems (tensor product)          - A + B        : one or the other (coproduct)
    A state is a density matrix on C^dim whose entries between different blocks are zero.
    The block of every basis vector is stored in 'labels', so A @ (B + C) and (A @ B) + (A @ C) only differ by the
    order of the basis vectors.
"""
import numpy as np

class System(object):
    """a quantum-classical system, labels[i] = block of the basis vector i"""

    def __init__(self, labels):
        order = {}
        self.labels = tuple(order.setdefault(l, len(order)) for l in labels)
        self._basis = None

    @property
    def dim(self):
        """dimension of the Hilbert space that carries the blocks"""
        return len(self.labels)

    @property
    def blocks(self):
        """sizes of the blocks"""
        return [self.labels.count(k) for k in range(len(set(self.labels)))]

    @property
    def real_dim(self):
        """dimension of the real space of Hermitian elements, sum_i d_i^2"""
        return sum(d*d for d in self.blocks)

    @property
    def is_classical(self):
        """True when the algebra is commutative (all the blocks have size 1)"""
        return all(d == 1 for d in self.blocks)

    @property
    def mask(self):
        """matrix of 0/1: the entries that a state may use"""
        labels = np.array(self.labels)
        return (labels[:, None] == labels[None, :]).astype(float)

    def basis(self):
        """orthonormal basis of the Hermitian elements, array (real_dim, dim, dim)"""
        if self._basis is None:
            elements = []
            for i in range(self.dim):
                for j in range(i, self.dim):
                    if self.labels[i] != self.labels[j]:
                        continue
                    for phase in ([1] if i == j else [1, 1j]):
                        b = np.zeros((self.dim, self.dim), dtype=complex)
                        b[i, j] += phase
                        b[j, i] += np.conj(phase)
                        elements.append(b/np.linalg.norm(b))
            self._basis = np.array(elements)
        return self._basis

    def random_state(self, rng=None):
        """random full-rank density matrix of the system"""
        rng = np.random.default_rng(rng)
        g = rng.normal(size=(self.dim, self.dim)) + 1j*rng.normal(size=(self.dim, self.dim))
        rho = (g @ g.conj().T)*self.mask
        return rho/np.trace(rho).real

    def basis_state(self, index):
        """the density matrix |index><index|"""
        rho = np.zeros((self.dim, self.dim), dtype=complex)
        rho[index, index] = 1
        return rho

    def __matmul__(self, other):
        return System([(a, b) for a in self.labels for b in other.labels])

    def __add__(self, other):
        return System([(0, a) for a in self.labels] + [(1, b) for b in other.labels])

    def __pow__(self, n):
        """n copies of the system, A ** 0 is the trivial system"""
        out = UNIT
        for _ in range(n):
            out = out @ self
        return out

    def __eq__(self, other):
        return isinstance(other, System) and self.labels == other.labels

    def __hash__(self):
        return hash(self.labels)

    def __repr__(self):
        return 'System(' + ' + '.join('M' + str(d) if d > 1 else 'C' for d in self.blocks) + ')'

def Quantum(d):
    """a quantum system of dimension d"""
    return System([0]*d)

def Qubits(n):
    """n qubits"""
    return Quantum(2**n)

def Classical(n):
    """a classical system with n values"""
    return System(range(n))

UNIT = Quantum(1)
