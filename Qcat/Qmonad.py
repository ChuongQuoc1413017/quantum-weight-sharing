# -*- coding: utf-8 -*-
"""
Created on Thursday Dec 17, 2026

Monad algebras in CPTP: symmetries of quantum neural networks, and more than symmetries
    For a finite monoid M the functor T(A) = Classical(|M|) @ A is a monad (unit: insert e, multiplication: M x M -> M)
    - algebra of T      : a system A with channels a_m, a_e = id and a_{mn} = a_m a_n
                          M a group  : a_g is invertible, so on M_d it is rho -> U_g rho U_g^+ with U a projective
                                       representation (Wigner), the setting of geometric quantum machine learning
                          M a monoid : irreversible 'symmetries', e.g. {1, e} with e = dephasing
    - homomorphism      : a channel f: A -> B with f a_m = b_m f, the equivariant layers
    - intertwiner_dimension : number of free real parameters of the equivariant channels A -> B (linear algebra)
    - character_dimension   : the same number for a group, (1/|G|) sum_g Tr(a_g) (Tr(b_g) - 1),
                              = (1/|G|) sum_g |chi_A(g)|^2 (|chi_B(g)|^2 - 1) for unitary actions

References: B. Gavranovic et al., arXiv:2402.15332 (algebras and homomorphisms);
            Q. T. Nguyen et al., PRX Quantum 5, 020328 (2024) (equivariant quantum neural networks);
            I. Marvian, R. W. Spekkens, PRA 94, 052324 (2016) (dephasing-covariant operations)
"""
from itertools import permutations
import numpy as np
from Qcat.Qobject import Classical
from Qcat.Qchannel import Channel, controlled, identity, difference, distance, unitary, random_channel

class Monoid(object):
    """finite monoid, elements 0..m-1, element 0 is the unit, table[a][b] = a b"""

    def __init__(self, table, name='M'):
        self.table, self.name = np.asarray(table), name
        m = len(self.table)
        if not (np.array_equal(self.table[0], np.arange(m)) and np.array_equal(self.table[:, 0], np.arange(m))):
            raise ValueError("element 0 must be the unit")
        if not np.array_equal(self.table[self.table], self.table[:, self.table]):
            raise ValueError("the product is not associative")

    def __len__(self):
        return len(self.table)

    @property
    def is_group(self):
        return all(0 in row for row in self.table)

    def inverse(self, a):
        return int(np.where(self.table[a] == 0)[0][0])

def cyclic_group(n):
    k = np.arange(n)
    return Monoid((k[:, None] + k[None, :]) % n, f'Z{n}')

def symmetric_group(n):
    """returns (the group, the list of its permutations), (a b)(i) = a(b(i))"""
    perms = list(permutations(range(n)))
    index = {p: k for k, p in enumerate(perms)}
    return Monoid([[index[tuple(a[i] for i in b)] for b in perms] for a in perms], f'S{n}'), perms

def klein_group():
    k = np.arange(4)
    return Monoid(k[:, None] ^ k[None, :], 'Z2xZ2')

def idempotent_monoid():
    """{1, e} with e e = e, the smallest monoid that is not a group"""
    return Monoid([[0, 1], [1, 1]], '{1,e}')

def permutation_unitary(perm):
    """unitary of the qubit permutation: qubit i moves to position perm[i]"""
    n = len(perm)
    index = np.arange(2**n)
    bits = (index[:, None] >> np.arange(n - 1, -1, -1)) & 1
    new = np.zeros_like(bits)
    new[:, list(perm)] = bits
    out = np.zeros((2**n, 2**n))
    out[new @ (1 << np.arange(n - 1, -1, -1)), index] = 1
    return out

class Algebra(object):
    """algebra of the monad Classical(|M|) @ - : one channel per element of the monoid"""

    def __init__(self, monoid, channels):
        if len(channels) != len(monoid):
            raise ValueError("one channel per element of the monoid")
        self.monoid, self.channels, self.carrier = monoid, list(channels), channels[0].source

    @property
    def structure(self):
        """the structure map a: T(A) -> A as one channel"""
        return controlled(self.channels)

    def law_error(self):
        """unit law a eta = id and multiplication law a mu = a T(a), checked as equations between channels"""
        m, table = len(self.monoid), self.monoid.table
        reg, a = Classical(m), self.structure
        eta = Channel(np.eye(m)[:, :1], Classical(1), reg) @ identity(self.carrier)
        product = np.zeros((m*m, m, m*m))
        for x in range(m):
            for y in range(m):
                product[x*m + y, table[x, y], x*m + y] = 1
        mu = Channel(product, reg @ reg, reg) @ identity(self.carrier)
        return max(distance(eta >> a, identity(self.carrier)), distance(mu >> a, (identity(reg) @ a) >> a))

def unitary_action(monoid, unitaries):
    """algebra rho -> U_g rho U_g^+ (U may be a projective representation)"""
    return Algebra(monoid, [unitary(np.asarray(u)) for u in unitaries])

def trivial_action(monoid, system):
    """every element acts as the identity: homomorphisms to it are the invariant maps"""
    return Algebra(monoid, [identity(system)]*len(monoid))

# ---------------------------------------------------------------- homomorphisms
def homomorphism_difference(f, a, b):
    """f a_m - b_m f for all the elements m as one vector"""
    return np.concatenate([difference(x >> f, f >> y) for x, y in zip(a.channels, b.channels)])

def is_homomorphism(f, a, b, tol=1e-9):
    return bool(np.abs(homomorphism_difference(f, a, b)).max() < tol)

def twirl(f, a, b):
    """the equivariant part of a channel, (1/|G|) sum_g b_g^-1 f a_g (groups only)"""
    if not a.monoid.is_group:
        raise ValueError("twirling needs inverses: the monoid is not a group")
    m = len(a.monoid)
    parts = [a.channels[g] >> f >> b.channels[a.monoid.inverse(g)] for g in range(m)]
    return Channel(np.concatenate([p.kraus for p in parts])/np.sqrt(m), f.source, f.target).compress()

def random_homomorphism(a, b, rng=None):
    return twirl(random_channel(a.carrier, b.carrier, rng), a, b)

def intertwiner_dimension(a, b, tol=1e-9):
    """number of real parameters of the equivariant channels A -> B: dimension of {R : R a_m = b_m R, Tr R = 0}
    (for group actions by unitaries this is the dimension of the set of channels: the set has an interior point)"""
    ra, rb = a.carrier.real_dim, b.carrier.real_dim
    trace = np.einsum('kii->k', b.carrier.basis()).real
    rows = [np.kron(trace[None], np.eye(ra))]
    for x, y in zip(a.channels[1:], b.channels[1:]):
        rows.append(np.kron(np.eye(rb), x.transfer().T) - np.kron(y.transfer(), np.eye(ra)))
    gram = sum(r.T @ r for r in rows)
    return int((np.linalg.eigvalsh(gram) < tol).sum())

def character_dimension(a, b):
    """closed form of intertwiner_dimension for a group"""
    if not a.monoid.is_group:
        raise ValueError("the character formula needs a group")
    ta = np.array([np.trace(x.transfer()) for x in a.channels])
    tb = np.array([np.trace(y.transfer()) for y in b.channels])
    return float(np.mean(ta*(tb - 1)))

# ---------------------------------------------------------------- averaging without a group (Equivariant_Sharing.md)
def covariance_mask(d_in, d_out):
    """entries (i a, j b) of the Choi matrix that a dephasing-covariant channel may use: i = j and a = b, or i != j and a != b"""
    off_in, off_out = np.ones((d_in, d_in)) - np.eye(d_in), np.ones((d_out, d_out)) - np.eye(d_out)
    return np.kron(np.eye(d_in), np.eye(d_out)) + np.kron(off_in, off_out)

def dephasing_visibility(d_in, d_out):
    """largest weight lambda with which a linear average can keep every dephasing-covariant channel,
    f -> lambda f + (1 - lambda) f dephasing: 1 for qubits (there the average is a Z2 twirl), 1/(d - 1) otherwise"""
    return 1.0 if max(d_in, d_out) <= 2 else 1/(max(d_in, d_out) - 1)

def dephasing_twirl(f, visibility=None):
    """optimal average of a channel onto the dephasing-covariant channels, for systems A -> B without blocks
    (the monoid {1, e} has no inverses, so the group formula of twirl is not available)"""
    a, b = f.source.dim, f.target.dim
    lam = dephasing_visibility(a, b) if visibility is None else visibility
    flat = f.kraus.transpose(0, 2, 1).reshape(len(f.kraus), -1)
    multiplier = lam*covariance_mask(a, b) + (1 - lam)*np.eye(a*b)
    w, v = np.linalg.eigh((flat.T @ flat.conj())*multiplier)
    if w[0] < -1e-9:
        raise ValueError(f"visibility {lam} is too large: the average is not a channel")
    keep = w > 1e-14
    kraus = (v[:, keep]*np.sqrt(w[keep])).T.reshape(-1, a, b).transpose(0, 2, 1)
    return Channel(kraus, f.source, f.target)
