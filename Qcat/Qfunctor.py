# -*- coding: utf-8 -*-
"""
Created on Thursday Dec 17, 2026

(Co)algebras of endofunctors of CPTP: recurrent, recursive and stateful quantum neural networks
    - list functor  F(S) = 1 + A @ S : an algebra [r0, r1] is an initial memory and a recurrent cell A @ S -> S,
                      its fold f_0 = r0, f_{n+1} = r1 (id_A @ f_n) is the quantum recurrent network
                      (Cons(head, tail): the last letter is read first)
    - tree functor  F(S) = A + S @ S : an algebra [leaf, node] is a recursive cell, its fold is a tree tensor network
    - Mealy machine S @ I -> O @ S   : a quantum channel with memory, its unfold is a causal channel I^n -> O^n
                      (written uncurried: CPTP has no object of functions I -> O @ S)
    - hankel_matrix : H[u, v] = Tr(O f(u v)) of a recurrent network with classical letters
                      rank H <= d^2 for a quantum memory of dimension d, rank H <= k for a classical memory of size k

References: B. Gavranovic et al., arXiv:2402.15332; D. Kretschmann, R. F. Werner, PRA 72, 062323 (2005);
            D. Bondarenko et al., arXiv:2301.08167 (QRNN); A. Monras et al., arXiv:1002.2337 (hidden quantum Markov models)
"""
from itertools import product
import numpy as np
from Qcat.Qobject import UNIT
from Qcat.Qchannel import Channel, identity, copair, distance, discard

# ---------------------------------------------------------------- lists
def fold_list(start, step, n):
    """channel A^n -> S of the algebra [start, step], start: 1 -> S, step: A @ S -> S"""
    letter = _letter(step, start.target)
    out = start
    for _ in range(n):
        out = (identity(letter) @ out) >> step
    return out

def _letter(step, memory):
    """the system A of a step A @ S -> S"""
    return type(memory)(step.source.labels[::memory.dim])

def list_object(letter, n):
    """lists of length <= n: 1 + A + A^2 + ... + A^n"""
    out = UNIT
    for k in range(1, n + 1):
        out = out + letter**k
    return out

def list_constructor(letter, n):
    """[Nil, Cons]: 1 + A @ List_{n-1} -> List_n, an isomorphism"""
    source, target = UNIT + letter @ list_object(letter, n - 1), list_object(letter, n)
    offset = np.concatenate([[0], np.cumsum([letter.dim**k for k in range(n + 1)])])
    matrix = np.zeros((target.dim, source.dim))
    matrix[0, 0] = 1
    for a in range(letter.dim):
        for k in range(n):
            for r in range(letter.dim**k):
                matrix[offset[k + 1] + a*letter.dim**k + r, 1 + a*(offset[n]) + offset[k] + r] = 1
    return Channel(matrix, source, target)

def list_algebra_error(family, start, step):
    """the square  f [Nil, Cons] = [start, step] (1 + id_A @ f)  for a family f_0, ..., f_n of channels A^k -> S"""
    letter, n = _letter(step, start.target), len(family) - 1
    def together(channels):
        out = channels[0]
        for f in channels[1:]:
            out = copair(out, f)
        return out
    left = list_constructor(letter, n) >> together(family)
    right = identity(UNIT).direct_sum(identity(letter) @ together(family[:-1])) >> copair(start, step)
    return distance(left, right)

# ---------------------------------------------------------------- trees
def fold_tree(leaf, node, depth):
    """channel A^(2^depth) -> S of the algebra [leaf, node] on a complete binary tree, node: S @ S -> S"""
    out = leaf
    for _ in range(depth):
        out = (out @ out) >> node
    return out

# ---------------------------------------------------------------- Mealy machines
def unfold_mealy(cell, memory, letter, n):
    """channel S @ I^n -> O^n @ S, the cell S @ I -> O @ S used n times"""
    output = type(memory)([cell.target.labels[k*memory.dim] for k in range(cell.target.dim//memory.dim)])
    out = identity(memory)
    for k in range(n):
        out = (out @ identity(letter)) >> (identity(output**k) @ cell)
    return out

def causality_error(channel, memory, letter, output, n):
    """the first k outputs of a channel S @ I^n -> O^n @ S must not depend on the inputs k+1, ..., n"""
    errors = []
    for k in range(n):
        seen = channel >> (identity(output**k) @ discard(output**(n - k) @ memory))
        future, d = letter**(n - k), letter.dim**(n - k)
        noise = np.eye(d*d).reshape(d*d, d, d)/np.sqrt(d)                      # replace the future inputs by white noise
        blind = Channel(noise, future, future)
        errors.append(distance((identity(memory @ letter**k) @ blind) >> seen, seen))
    return max(errors)

def mealy_morphism_error(h, cell_a, cell_b, letter, output):
    """coalgebra homomorphism h: S -> S' between two machines, (id_O @ h) cell_a = cell_b (h @ id_I)
    (machines related by h have the same input-output behaviour)"""
    return distance(cell_a >> (identity(output) @ h), (h @ identity(letter)) >> cell_b)

# ---------------------------------------------------------------- memory of a recurrent network
def hankel_matrix(start, steps, observable, length):
    """H[u, v] = Tr(O f(u v)) for all the words u, v with at most 'length' letters
    steps: one channel S -> S per letter; the words are read from the right, as in fold_list"""
    moves = [s.transfer() for s in steps]
    basis = start.target.basis()
    state = np.einsum('kab,ba->k', basis, start(np.eye(1))).real
    effect = np.einsum('kab,ba->k', basis, observable).real
    words = [w for n in range(length + 1) for w in product(range(len(steps)), repeat=n)]
    columns, rows = [], []
    for w in words:
        x, e = state, effect
        for a in reversed(w):
            x = moves[a] @ x
        for a in w:
            e = e @ moves[a]
        columns.append(x)
        rows.append(e)
    return np.array(rows) @ np.array(columns).T

def hankel_rank(h, tol=1e-9):
    s = np.linalg.svd(h, compute_uv=False)
    return int((s > tol*s[0]).sum())
