# -*- coding: utf-8 -*-
"""
Created on Thursday Dec 17, 2026

Quantum neural network architectures as (co)algebras: one class, three ingredients
    raw circuit  : the circuit of the literature, written gate by gate, every gate with its own parameter
    law          : the (co)algebra equation of the architecture, a vector that vanishes iff the equation holds
    tying matrix : the 2-morphism M, raw = M theta
The claim 'weight tying = algebra law' is a numerical test:
    check()       : law(M theta) = 0 for random theta, and law(raw) != 0 for random untied parameters
    derived_tying(): solve the law instead of assuming M, null space of its Jacobian vs range of M

References: I. Cong et al., Nat. Phys. 15, 1273 (2019) (QCNN); J. Bausch, NeurIPS 33 (2020) (QRNN);
            E. Grant et al., npj Quantum Inf. 4, 65 (2018) (tree circuits); G. Verdon et al., arXiv:1909.12264 (QGNN);
            K. Beer et al., Nat. Commun. 11, 808 (2020) (dissipative QNN); J. J. Meyer et al., PRX Quantum 4, 010328 (2023)
"""
from itertools import combinations
import numpy as np
from Qcat.Qobject import Qubits, Classical, UNIT
from Qcat.Qchannel import Channel, identity, unitary, discard, prepare, dephasing, difference, copair
from Qcat.Qpara import Para, circuit, constant
from Qcat.Qmonad import (cyclic_group, symmetric_group, idempotent_monoid, permutation_unitary, unitary_action,
                         Algebra, homomorphism_difference)
from Qcat.Qfunctor import fold_list, fold_tree, list_object, unfold_mealy

CELL = ['XI', 'IX', 'ZI', 'IZ', 'ZX', 'XZ', 'YY']                  # generators of the two-qubit blocks
ZERO = np.diag([1.0, 0.0])

class Architecture(object):
    """raw circuit + (co)algebra law + tying matrix"""

    def __init__(self, name, structure, para, law):
        self.name, self.structure, self.para, self.law = name, structure, para, law

    def check(self, seed=0):
        """dictionary with the law error of the tied and of the untied circuit"""
        rng = np.random.default_rng(seed)
        raw = self.para.matrix @ rng.uniform(-np.pi, np.pi, self.para.num_params)
        free = rng.uniform(-np.pi, np.pi, self.para.raw_num)
        return {'name': self.name, 'structure': self.structure, 'raw': self.para.raw_num, 'tied': self.para.num_params,
                'cptp_error': self.para.build(raw).cptp_error(),
                'tied_error': np.abs(self.law(raw)).max(), 'untied_error': np.abs(self.law(free)).max()}

    def derived_tying(self, seed=0, step=1e-5, tol=1e-6):
        """solve the law instead of assuming M, at a random tied point of parameter space:
            law_params, tied_params   : dimension of the tangent space of {raw : law(raw) = 0}, rank of M
            law_channel, tied_channel : the same two spaces after removing the directions that do not change the channel
        equal channel numbers: the law forces exactly this tying; law > tied: the tying is a stronger choice
        (recurrent, tree and Mealy laws compare with the fold of the circuit's OWN first cell, so the cell stays in the gate
        family; for a tree whose cell may be any channel see tree_freedom)"""
        rng = np.random.default_rng(seed)
        raw = self.para.matrix @ rng.uniform(-np.pi, np.pi, self.para.num_params)
        eye, build = np.eye(self.para.raw_num)*step, self.para.build
        d_law = np.array([(self.law(raw + e) - self.law(raw - e))/(2*step) for e in eye]).T
        d_channel = np.array([difference(build(raw + e), build(raw - e))/(2*step) for e in eye]).T
        rank = lambda x: int((np.linalg.svd(x, compute_uv=False) > tol).sum())
        _, s, v = np.linalg.svd(np.linalg.qr(np.vstack([d_law, 0*eye]), mode='r'))      # small square factor, same v
        null = v[int((s > tol).sum()):].T
        return {'law_params': null.shape[1], 'tied_params': rank(self.para.matrix),
                'law_channel': rank(d_channel @ null), 'tied_channel': rank(d_channel @ self.para.matrix)}

def _place(string, wires, n):
    """Pauli string on the given wires of n qubits"""
    out = ['I']*n
    for ch, w in zip(string, wires):
        out[w] = ch
    return ''.join(out)

# ---------------------------------------------------------------- no structure
def feedforward(n=2, layers=2):
    """variational circuit: a morphism of Para(CPTP), no equation to satisfy"""
    strings = [_place(p, [q], n) for p in 'XZ' for q in range(n)] + [_place('ZZ', [q, q + 1], n) for q in range(n - 1)]
    return Architecture('Feed-forward QNN', 'morphism of Para', circuit(strings*layers), lambda raw: np.zeros(1))

def dissipative(width=2):
    """one layer of a dissipative QNN: old qubits + new qubits |0>, a circuit, forget the old qubits"""
    n = 2*width
    strings = [_place(p, [i, width + j], n) for i in range(width) for j in range(width) for p in CELL]
    para = (constant(identity(Qubits(width)) @ prepare(np.diag([1.0] + [0.0]*(2**width - 1)))) >> circuit(strings)
            >> constant(discard(Qubits(width)) @ identity(Qubits(width))))
    return Architecture('Dissipative QNN', 'morphism of Para', para, lambda raw: np.zeros(1))

# ---------------------------------------------------------------- homomorphisms of monad algebras
def translation_action(n, step=1):
    """Z_{n/step} acting on n qubits by cyclic shifts of 'step' sites"""
    m = n//step
    return unitary_action(cyclic_group(m), [permutation_unitary([(i + k*step) % n for i in range(n)]) for k in range(m)])

def permutation_action(n):
    group, perms = symmetric_group(n)
    return unitary_action(group, [permutation_unitary(p) for p in perms])

def equivariant(n=4, layers=1, symmetry='translation'):
    """layers exp(-i a sum X) exp(-i b sum Z) exp(-i c sum ZZ) on a ring (translation) or on all the pairs (permutation)"""
    pairs = [(i, (i + 1) % n) for i in range(n)] if symmetry == 'translation' else list(combinations(range(n), 2))
    strings = [_place(p, [q], n) for p in 'XZ' for q in range(n)] + [_place('ZZ', w, n) for w in pairs]
    local = [0]*n + [1]*n + [2]*len(pairs)
    para = circuit(strings*layers).tie([3*l + g for l in range(layers) for g in local])
    action = translation_action(n) if symmetry == 'translation' else permutation_action(n)
    law = lambda raw: homomorphism_difference(para.build(raw), action, action)
    return Architecture(f'{symmetry.capitalize()}-equivariant QNN', f'{action.monoid.name} x - algebra map', para, law)

def qcnn_layer(n=4):
    """brickwork convolution on a ring of n qubits, then pooling of the pairs (2i, 2i+1) to one qubit"""
    even, odd = [(i, i + 1) for i in range(0, n, 2)], [(i, (i + 1) % n) for i in range(1, n, 2)]
    strings = [_place(p, w, n) for brick in (even, odd, even) for w in brick for p in CELL]
    groups = [(0 if k < 2 else len(CELL)) + g for k in range(3) for _ in even for g in range(len(CELL))]
    pool = Channel([np.eye(1)], UNIT, UNIT)
    for _ in even:
        pool = pool @ discard(Qubits(1)) @ identity(Qubits(1))
    para = (circuit(strings) >> constant(pool)).tie(groups)
    a, b = translation_action(n, 2), translation_action(n//2, 1)
    return Architecture('QCNN layer', f'{a.monoid.name} x - algebra map', para,
                        lambda raw: homomorphism_difference(para.build(raw), a, b))

def graph_network(n=3, layers=1):
    """QGNN / QAOA-type network: a classical register holds the graph, ZZ on its edges, X and Z on its nodes
    law: relabelling the nodes of the graph and of the qubits together commutes with the network"""
    pairs = list(combinations(range(n), 2))
    graphs = [[w for k, w in enumerate(pairs) if g >> k & 1] for g in range(2**len(pairs))]
    strings = ([_place('ZZ', w, n) for w in pairs] + [_place(p, [q], n) for p in 'XZ' for q in range(n)])*layers
    local = [0]*len(pairs) + [1]*n + [2]*n
    system, size = Classical(len(graphs)) @ Qubits(n), 2**n
    parts = [circuit(strings) for _ in graphs]
    masks = [np.array(([w in edges for w in pairs] + [True]*(2*n))*layers, dtype=float) for edges in graphs]
    def build(raw):
        u = np.zeros((system.dim, system.dim), dtype=complex)
        for g, (part, mask) in enumerate(zip(parts, masks)):
            u[g*size:(g + 1)*size, g*size:(g + 1)*size] = part.build(raw*mask).kraus[0]
        return Channel(u, system, system)
    para = Para(build, len(strings), system, system).tie([3*l + g for l in range(layers) for g in local])
    group, perms = symmetric_group(n)
    channels = []
    for p in perms:
        move = np.zeros((len(graphs), len(graphs)))
        for g, edges in enumerate(graphs):
            image = [tuple(sorted((p[a], p[b]))) for a, b in edges]
            move[sum(1 << pairs.index(w) for w in image), g] = 1
        channels.append(Channel(np.kron(move, permutation_unitary(p)), system, system))
    action = Algebra(group, channels)
    return Architecture('Quantum graph network', f'{group.name} x - algebra map', para,
                        lambda raw: homomorphism_difference(para.build(raw), action, action))

def dephasing_covariant(n=2):
    """a 'symmetry' that is not a group: the monoid {1, e} acts by dephasing, homomorphisms never turn populations into
    coherences (or back). Raw circuit: phases, stochastic bit flips (ancilla), X rotations; the law removes the last ones"""
    m, cx = n + 1, np.zeros((2**(n + 1), 2**(n + 1)))
    for x in range(2**m):
        cx[x ^ (1 << (n - 1)) if x >> n & 1 else x, x] = 1                        # ancilla controls a flip of qubit 0
    phases = [_place('Z', [q + 1], m) for q in range(n)] + [_place('ZZ', [1, 2], m)]
    para = (constant(prepare(ZERO) @ identity(Qubits(n))) >> circuit([_place('Y', [0], m)]) >> constant(unitary(cx))
            >> circuit(phases + [_place('X', [q + 1], m) for q in range(n)])
            >> constant(discard(Qubits(1)) @ identity(Qubits(n))))
    para = para.reparam(np.eye(para.raw_num)[:, :1 + len(phases)])                # the X angles are zero
    system = Qubits(n)
    action = Algebra(idempotent_monoid(), [identity(system), dephasing(system)])
    return Architecture('Dephasing-covariant QNN', '{1,e} x - algebra map', para,
                        lambda raw: homomorphism_difference(para.build(raw), action, action))

# ---------------------------------------------------------------- algebras and coalgebras of endofunctors
def recurrent_circuit(n, cell=CELL):
    """QRNN circuit on n letters (qubits 0..n-1) and one memory qubit |0>, the last letter is read first"""
    strings = [_place(p, [k, n], n + 1) for k in reversed(range(n)) for p in cell]
    if n == 0:
        return constant(prepare(ZERO))
    return (constant(identity(Qubits(n)) @ prepare(ZERO)) >> circuit(strings)
            >> constant(discard(Qubits(n)) @ identity(Qubits(1))))

def recurrent(n=3):
    """quantum recurrent network: for every length k <= n the circuit must be the fold of one cell"""
    c, flat = len(CELL), [recurrent_circuit(k) for k in range(n + 1)]
    step = circuit(CELL) >> constant(discard(Qubits(1)) @ identity(Qubits(1)))
    def law(raw):
        return np.concatenate([difference(flat[k].build(raw[:k*c]), fold_list(prepare(ZERO), step.build(raw[:c]), k))
                               for k in range(1, n + 1)])
    return Architecture('Quantum recurrent network', '1 + A @ - algebra fold', flat[n].tie(list(range(c))*n), law)

def recurrent_lists(n=3):
    """the same network on the whole list object 1 + A + ... + A^n: one channel for all the lengths <= n
    (training at one fixed length does not identify the cell, see examples/02)"""
    c, flat = len(CELL), [recurrent_circuit(k) for k in range(n + 1)]
    def build(raw):
        out = flat[0].build(raw[:0])
        for k in range(1, n + 1):
            out = copair(out, flat[k].build(raw[:k*c]))
        return out
    return Para(build, n*c, list_object(Qubits(1), n), Qubits(1)).tie(list(range(c))*n)

def recursive(depth=2):
    """tree circuit on 2^depth qubits: leaf rotations, then two-qubit blocks that keep the second qubit"""
    n, c = 2**depth, len(CELL)
    strings = [_place(p, [q], n) for q in range(n) for p in 'XZ']
    groups, wires = [0, 1]*n, list(range(n))
    while len(wires) > 1:
        for a, b in zip(wires[::2], wires[1::2]):
            strings += [_place(p, [a, b], n) for p in CELL]
            groups += list(range(2, 2 + c))
        wires = wires[1::2]
    para = (circuit(strings) >> constant(discard(Qubits(n - 1)) @ identity(Qubits(1)))).tie(groups)
    leaf, node = circuit(['X', 'Z']), circuit(CELL) >> constant(discard(Qubits(1)) @ identity(Qubits(1)))
    law = lambda raw: difference(para.build(raw), fold_tree(leaf.build(raw[:2]), node.build(raw[-c:]), depth))
    return Architecture('Quantum recursive (tree) network', 'A + (- @ -) algebra fold', para, law)

def tree_freedom(seed=0, step=1e-5, tol=1e-6):
    """(law, tied) channel freedom of the tree circuit on 4 qubits when the cell [leaf, node] may be ANY pair of channels,
    not only blocks of the circuit. Result (10, 9): one untied direction is still an exact fold (the two levels use different
    blocks that belong to one common cell), so the fold law alone does not force the tying of trees
    18 December 2026, found by an independent review"""
    arch, q = recursive(2), Qubits(1)
    bb, pair = q.basis(), Qubits(2).basis()
    to_product = np.array([[np.trace(np.kron(x, y) @ z).real for z in pair] for x in bb for y in bb])
    node = circuit(CELL) >> constant(discard(q) @ identity(q))
    theta = np.random.default_rng(seed).uniform(-np.pi, np.pi, arch.para.num_params)
    raw, n, l = arch.para.matrix @ theta, node(theta[2:]).transfer() @ to_product.T, circuit(['X', 'Z'])(theta[:2]).transfer()
    fold = lambda l, n: n @ np.kron(n @ np.kron(l, l), n @ np.kron(l, l))
    def flat(raw):
        pulled = np.array([arch.para.build(raw).heisenberg(b) for b in bb]).reshape([4] + [2]*8)
        return np.einsum('zabcdefgh,iea,jfb,kgc,lhd->zijkl', pulled, bb, bb, bb, bb, optimize=True).real.ravel()
    traceless = np.linalg.svd(np.einsum('kaa->k', bb).real[None])[2][1:]             # cells stay trace preserving
    d_cell = [(fold(l + step*e, n) - fold(l - step*e, n)).ravel()/(2*step) for o in traceless for e in [np.outer(o, x) for x in np.eye(4)]]
    d_cell += [(fold(l, n + step*e) - fold(l, n - step*e)).ravel()/(2*step) for o in traceless for e in [np.outer(o, x) for x in np.eye(16)]]
    d_flat = np.array([(flat(raw + e) - flat(raw - e))/(2*step) for e in np.eye(arch.para.raw_num)*step]).T
    _, s, v = np.linalg.svd(np.hstack([d_flat, -np.array(d_cell).T]))
    null = v[int((s > tol).sum()):].T[:arch.para.raw_num]
    rank = lambda x: int((np.linalg.svd(x, compute_uv=False) > tol).sum())
    return rank(d_flat @ null), rank(d_flat @ arch.para.matrix)

def mealy(n=3):
    """recurrent network with outputs (quantum channel with memory, reservoir): staircase circuit S @ I^n -> O^n @ S"""
    c = len(CELL)
    para = circuit([_place(p, [k, k + 1], n + 1) for k in range(n) for p in CELL]).tie(list(range(c))*n)
    cell = circuit(CELL)
    law = lambda raw: difference(para.build(raw), unfold_mealy(cell.build(raw[:c]), Qubits(1), Qubits(1), n))
    return Architecture('Full QRNN / quantum reservoir', 'I -> O @ - coalgebra unfold', para, law)

def all_architectures():
    """the architectures of the unification table"""
    return [feedforward(), dissipative(), equivariant(4), equivariant(3, symmetry='permutation'), qcnn_layer(4),
            graph_network(3), dephasing_covariant(2), recurrent(3), recursive(2), mealy(3)]

def print_table(architectures=None, seed=0):
    """unification table: law error of the tied and untied circuits, freedom left by the law vs by the tying"""
    print(f"{'architecture':<33}{'structure':<30}{'raw':>4}{'tied':>6}{'error tied':>12}{'error untied':>14}"
          f"{'law/tied freedom':>18}")
    rows = []
    for arch in architectures or all_architectures():
        row = {**arch.check(seed), **arch.derived_tying(seed)}
        rows.append(row)
        freedom = f"{row['law_channel']}/{row['tied_channel']}"
        print(f"{row['name']:<33}{row['structure']:<30}{row['raw']:>4}{row['tied']:>6}{row['tied_error']:>12.1e}"
              f"{row['untied_error']:>14.1e}{freedom:>18}")
    return rows
