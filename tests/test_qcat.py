# -*- coding: utf-8 -*-
"""
Created on Thursday Dec 17, 2026

Qcat: channels, parametric morphisms, algebras, folds, architectures (against closed forms and independent circuits)
    run from the project folder:  python -m pytest tests
"""
import numpy as np
import pytest
from Qcat import *

Q = Quantum(2)

# ---------------------------------------------------------------- objects and channels
def test_systems():
    assert (Q @ Q) == Qubits(2) and (Q + Classical(2)).blocks == [2, 1, 1]
    assert (Classical(2) @ Q).blocks == [2, 2] and (Classical(2) @ Q).real_dim == 8
    assert Classical(3).is_classical and not (Classical(3) + Q).is_classical
    assert Q**0 == UNIT

@pytest.mark.parametrize('source, target', [(Q, Quantum(3)), (Classical(2) @ Q, Q), (Q, Classical(3) + Q)])
def test_random_channels_are_cptp(source, target):
    f = random_channel(source, target, rng=1)
    assert f.cptp_error() < 1e-12
    rho = f(source.random_state(2))
    assert np.trace(rho).real == pytest.approx(1) and np.linalg.eigvalsh(rho).min() > -1e-12

def test_category_laws():
    f, g, h = random_channel(Q, Quantum(3), 1), random_channel(Quantum(3), Q, 2), random_channel(Q, Q, 3)
    assert distance((f >> g) >> h, f >> (g >> h)) < 1e-12
    assert distance(identity(Q) >> f, f) < 1e-12
    assert distance((f >> g) @ (h >> f), (f @ h) >> (g @ f)) < 1e-12                     # interchange law
    assert distance(f >> discard(Quantum(3)), discard(Q)) < 1e-12                        # the unit is terminal
    assert distance(inject(Q, Q, 1) >> copair(h, f >> g), f >> g) < 1e-12

def test_random_probes_agree_with_transfer_matrices():
    f, g = random_channel(Q, Q, 1), random_channel(Q, Q, 2)
    assert np.abs(difference(f, f, max_size=0)).max() < 1e-12 and np.abs(difference(f, g, max_size=0)).max() > 1e-2

def test_heisenberg_picture():
    f, rho, o = random_channel(Q, Q, 1), Q.random_state(2), Q.random_state(3)
    assert np.trace(o @ f(rho)) == pytest.approx(np.trace(f.heisenberg(o) @ rho))

# ---------------------------------------------------------------- copying
def test_copy_is_a_comonoid_only_for_classical_systems():
    c = Classical(3)
    delta = copy(c)
    assert distance(delta >> (discard(c) @ identity(c)), identity(c)) < 1e-12
    assert distance(delta >> (delta @ identity(c)), delta >> (identity(c) @ delta)) < 1e-12
    for system in (Q, Classical(1) + Q):
        with pytest.raises(NoBroadcastingError):
            copy(system)

@pytest.mark.parametrize('d', [2, 3, 4])
def test_broadcast_fidelity(d):
    assert broadcast_fidelity(Quantum(d)) == pytest.approx((d + 3)/(2*(d + 1)))
    assert broadcast_fidelity(Classical(d)) == pytest.approx(1)

def test_quantum_weights_cannot_be_tied():
    table = np.array([[0, 1], [1, 0]])
    for param in (Classical(2), Q):                                                       # the weight controls an X gate
        cx = Channel(np.kron(np.diag([1, 0]), np.eye(2)) + np.kron(np.diag([0, 1]), table), param @ Q, param @ Q)
        layer = QuantumPara(param, cx >> (discard(param) @ identity(Q)), Q)
        two = layer >> layer
        if param.is_classical:
            assert distance(two.tie()(param.basis_state(1)), identity(Q)) < 1e-12         # X X = 1
        else:
            with pytest.raises(NoBroadcastingError):
                two.tie()

# ---------------------------------------------------------------- parametric channels
def test_para_composition_and_tying():
    f, g = circuit(['X', 'Z']), rotation('Y')
    h = f >> g
    assert h.num_params == 3 and distance(h([0.1, 0.2, 0.3]), f([0.1, 0.2]) >> g([0.3])) < 1e-12
    tied = h.tie([0, 1, 0])
    assert distance(tied([0.5, 0.7]), h([0.5, 0.7, 0.5])) < 1e-12

@pytest.mark.parametrize('para', [equivariant(3).para, recurrent(2).para, dephasing_covariant(2).para])
def test_gradient_is_the_pullback(para):
    theta, rng = np.linspace(0.2, 1.1, para.num_params), np.random.default_rng(0)
    states, o = [para.source.random_state(rng) for _ in range(2)], para.target.random_state(rng)
    _, grad = para.gradient(theta, states, o)
    for k in range(para.num_params):
        e = np.zeros(para.num_params)
        e[k] = 1e-5
        numeric = (para.expectation(theta + e, states, o) - para.expectation(theta - e, states, o))/2e-5
        assert np.allclose(grad[:, k], numeric, atol=1e-8)

# ---------------------------------------------------------------- algebras of monads
def test_algebra_laws():
    assert translation_action(3).law_error() < 1e-12
    assert permutation_action(3).law_error() < 1e-12
    broken = unitary_action(cyclic_group(2), [np.eye(2), np.diag([1, 1j])])                # S S = Z is not the identity
    assert broken.law_error() > 0.1

def test_projective_representation_is_an_algebra():
    pauli = unitary_action(klein_group(), [PAULI[c] for c in 'IXZY'])
    assert pauli.law_error() < 1e-12
    assert intertwiner_dimension(pauli, pauli) == 3                                        # the Pauli channels

def test_intertwiner_dimensions():
    swap = unitary_action(cyclic_group(2), [np.eye(4), permutation_unitary((1, 0))])
    trivial = trivial_action(swap.monoid, Qubits(2))
    for a, b in [(swap, swap), (swap, trivial), (trivial, swap), (trivial, trivial)]:
        assert intertwiner_dimension(a, b) == pytest.approx(character_dimension(a, b))
    assert intertwiner_dimension(swap, swap) == 126 and intertwiner_dimension(trivial, trivial) == 240
    dephase = Algebra(idempotent_monoid(), [identity(Q), dephasing(Q)])
    assert dephase.law_error() < 1e-12 and intertwiner_dimension(dephase, dephase) == 6      # 2 (populations) + 4

def test_twirl_gives_homomorphisms():
    a = permutation_action(2)
    f = random_homomorphism(a, a, rng=1)
    assert f.cptp_error() < 1e-12 and is_homomorphism(f, a, a)
    assert distance(twirl(f, a, a), f) < 1e-12
    assert not is_homomorphism(random_channel(Qubits(2), Qubits(2), 1), a, a)

# ---------------------------------------------------------------- folds and unfolds
def test_list_fold_is_an_algebra_map():
    start, step = prepare(Q.random_state(1)), random_channel(Q @ Q, Q, 2)
    family = [fold_list(start, step, k) for k in range(4)]
    assert list_algebra_error(family, start, step) < 1e-12
    family[2] = random_channel(Q @ Q, Q, 5)
    assert list_algebra_error(family, start, step) > 1e-2

def test_mealy_unfold_is_causal_and_gauge_invariant():
    cell, v = random_channel(Q @ Q, Q @ Q, 1), circuit(['X', 'Z'])([0.4, 1.3])
    back = Channel(v.kraus[0].conj().T, Q, Q)
    other = (back @ identity(Q)) >> cell >> (identity(Q) @ v)
    assert mealy_morphism_error(v, cell, other, Q, Q) < 1e-12
    f, g = unfold_mealy(cell, Q, Q, 2), unfold_mealy(other, Q, Q, 2)
    assert distance(f, (v @ identity(Qubits(2))) >> g >> (identity(Qubits(2)) @ back)) < 1e-12
    assert causality_error(f, Q, Q, Q, 2) < 1e-12
    assert causality_error(random_channel(Qubits(3), Qubits(3), 2, rank=2), Q, Q, Q, 2) > 1e-2

@pytest.mark.parametrize('d', [2, 3])
def test_hankel_rank(d):
    rng = np.random.default_rng(d)
    for system, rank in [(Quantum(d), d*d), (Classical(d), d)]:
        steps = [random_channel(system, system, rng, 2) for _ in range(2)]
        h = hankel_matrix(prepare(system.random_state(rng), system), steps, system.random_state(rng), 4)
        assert hankel_rank(h) == rank

# ---------------------------------------------------------------- architectures
@pytest.mark.parametrize('arch', all_architectures(), ids=lambda a: a.name)
def test_tied_circuits_satisfy_their_law(arch):
    row = arch.check(seed=3)
    assert row['cptp_error'] < 1e-10 and row['tied_error'] < 1e-10
    if arch.structure != 'morphism of Para':
        assert row['untied_error'] > 1e-2

@pytest.mark.parametrize('arch, law, tied', [(equivariant(3), 3, 3), (qcnn_layer(4), 21, 14), (recurrent(2), 7, 7),
                                             (recursive(2), 9, 9), (dephasing_covariant(2), 4, 4)], ids=lambda a: getattr(a, 'name', a))
def test_tying_derived_from_the_law(arch, law, tied):
    out = arch.derived_tying(seed=1)
    assert (out['law_channel'], out['tied_channel']) == (law, tied)

def test_list_network_restricts_to_each_length():
    para, theta = recurrent_lists(2), np.linspace(0.1, 0.9, 7)
    part = inject(list_object(Q, 1), Qubits(2), 1) >> para(theta)
    assert distance(part, recurrent(2).para(theta)) < 1e-12

def test_training_reduces_the_loss():
    para = recurrent(1).para
    states, labels = [Q.basis_state(0), Q.basis_state(1)], np.array([1, -1])
    model = Model(para, np.diag([1.0, -1.0]), seed=1).fit(states, labels, epochs=60)
    assert model.history[-1] < 0.1*model.history[0] and model.accuracy(states, labels) == 1

# ---------------------------------------------------------------- sharing one quantum weight (Weight_Tying_Theorem.md)
def device_state(theta, n):
    """Choi state on P' @ (A' @ B)^n of the device: clone the weight, then use one clone per input"""
    layer, q = partial_swap_layer(theta), Quantum(2)
    uses = layer.channel
    for _ in range(n - 1):
        uses = uses @ layer.channel
    order = [k//2 if k % 2 == 0 else n + k//2 for k in range(2*n)]                         # p1 a1 p2 a2 ... from p1..pn a1..an
    full = (cloner(2, n) @ identity(q**n)) >> permute_wires([q]*(2*n), order) >> uses
    rho = choi_state(QuantumPara(q, full, q**n))                                          # P', A'1..A'n, B1..Bn
    axes = [0] + [x for k in range(n) for x in (1 + k, 1 + n + k)]
    t = rho.reshape([2]*(4*n + 2)).transpose(axes + [2*n + 1 + x for x in axes])
    return t.reshape(2*4**n, -1)

def trace_distance(a, b):
    return np.abs(np.linalg.eigvalsh(a - b)).sum()/2

@pytest.mark.parametrize('d, n', [(2, 2), (2, 4), (3, 2)])
def test_cloner_reaches_the_closed_form(d, n):
    c, q = cloner(d, n), Quantum(d)
    assert c.cptp_error() < 1e-12
    phi = np.eye(d).ravel()/np.sqrt(d)
    for j in range(n):
        one = c >> (discard(q**j) @ identity(q) @ discard(q**(n - 1 - j)))
        assert trace_distance(choi_state(QuantumPara(q, one, UNIT)), np.outer(phi, phi)) == pytest.approx(cloning_layer_error(d, n))

@pytest.mark.parametrize('d, n', [(2, 3), (3, 3), (2, 5)])
def test_monogamy_lemma(d, n):
    phi, total = np.eye(d).ravel()/np.sqrt(d), 0                                           # largest eigenvalue (n + d - 1)/d
    for j in range(n):
        t = np.kron(np.outer(phi, phi), np.eye(d**(n - 1))).reshape([d]*(2*n + 2))
        axes = [0] + list(range(2, 2 + j)) + [1] + list(range(2 + j, n + 1))
        total = total + t.transpose(axes + [n + 1 + x for x in axes]).reshape(d**(n + 1), -1)
    assert np.linalg.eigvalsh(total)[-1] == pytest.approx((n + d - 1)/d)

@pytest.mark.parametrize('d', [2, 4])
def test_two_design(d):
    t = two_design(d)
    swap = np.eye(d*d).reshape([d]*4).transpose(0, 1, 3, 2).reshape(d*d, -1)
    assert np.allclose(sum(np.kron(x, x) for x in t)/len(t), (np.eye(d*d) + swap)/(d*(d + 1)))

@pytest.mark.parametrize('theta', [0.5, np.pi/2])
def test_every_step_of_the_rounding_proof(theta):
    steps = rounding(device_state(theta, 3), 2, 2, 2, 3)
    assert sum(info for _, _, info in steps) <= np.log(2) + 1e-9                            # chain rule
    for marginal, sigma, info in steps:
        assert info > -1e-9 and trace_distance(marginal, sigma) <= 3.5*np.sqrt(2*max(info, 0)) + 1e-9     # Pinsker + 2-design
        reduced = np.einsum('aibi->ab', sigma.reshape(4, 2, 4, 2))
        assert np.allclose(reduced, np.eye(4)/4)                                           # sigma is the Choi state of a layer
        pt = sigma.reshape(2, 4, 2, 4).transpose(2, 1, 0, 3).reshape(8, 8)
        assert np.linalg.eigvalsh(pt)[0] > -1e-12                                          # and it is separable: PPT

def test_semidefinite_programs():
    pytest.importorskip('cvxpy')
    swap = partial_swap_layer(np.pi/2)
    assert sharing_error(swap, 2) == pytest.approx(cloning_layer_error(2, 2), abs=1e-4)
    lower, upper = classical_distance(swap)
    assert lower == pytest.approx(0.5, abs=1e-5) and upper == pytest.approx(0.5, abs=1e-5)
    middle = partial_swap_layer(0.8)
    assert 0 < sharing_error(middle, 2) < classical_distance(middle)[1]

# ---------------------------------------------------------------- equivariance without groups (Equivariant_Sharing.md)
def dephasing_action(d):
    return Algebra(idempotent_monoid(), [identity(Quantum(d)), dephasing(Quantum(d))])

def test_qubit_dephasing_is_a_group_symmetry():
    z2 = unitary_action(cyclic_group(2), [np.eye(2), np.diag([1, -1])])
    assert intertwiner_dimension(dephasing_action(2), dephasing_action(2)) == intertwiner_dimension(z2, z2) == 6
    f = random_homomorphism(z2, z2, rng=1)
    assert is_homomorphism(f, dephasing_action(2), dephasing_action(2))
    g = random_channel(Q, Q, 2)
    assert distance(dephasing_twirl(g), twirl(g, z2, z2)) < 1e-12

@pytest.mark.parametrize('a, b', [(2, 3), (3, 2), (3, 3), (4, 4)])
def test_optimal_average_without_a_group(a, b):
    lam, mask = dephasing_visibility(a, b), covariance_mask(a, b)
    low = lambda x: np.linalg.eigvalsh(x*mask + (1 - x)*np.eye(a*b))[0]
    assert abs(low(lam)) < 1e-12 and low(lam + 0.01) < -1e-3                               # the threshold is sharp
    g = dephasing_twirl(random_channel(Quantum(a), Quantum(b), 3))
    assert g.cptp_error() < 1e-12 and is_homomorphism(g, dephasing_action(a), dephasing_action(b))
    again, blurred = dephasing_twirl(g), dephasing(Quantum(a)) >> g
    mix = lam*g.transfer() + (1 - lam)*blurred.transfer()
    assert np.allclose(again.transfer(), mix)                                              # covariant channels are only damped

def test_covariant_networks_with_incoherent_readout_are_classical():
    net = dephasing_twirl(random_channel(Quantum(3), Quantum(3), 1)) >> dephasing_twirl(random_channel(Quantum(3), Quantum(3), 2))
    rho, o = Quantum(3).random_state(1), np.diag([0.3, -1, 0.7])
    assert np.trace(o @ net(rho)) == pytest.approx(np.trace(o @ net(np.diag(np.diag(rho)))))

def test_equivariance_has_a_price_without_a_group():
    pytest.importorskip('cvxpy')
    layer = covariant_layer(3, 3, seed=1)
    free, covariant = classical_distance(layer), classical_distance(layer, covariant=True)
    assert free[1] + 5e-3 < covariant[0]                                                   # gap far above the solver accuracy
    assert covariant[0] <= free[1] + equivariance_penalty(layer)
    qubit = covariant_layer(2, 2, seed=0)                                                   # a group: no gap
    assert np.allclose(classical_distance(qubit), classical_distance(qubit, covariant=True), atol=1e-5)

# ---------------------------------------------------------------- exact separation (Equivariant_Sharing.md, Theorem 6)
def test_separation_layer_is_covariant_and_shareable():
    layer, kets, parts = separation_layer()
    a, b = dephasing_action(2), dephasing_action(3)
    assert layer.channel.cptp_error() < 1e-12
    for seed in range(4):
        p = Q.random_state(seed)
        assert is_homomorphism(layer(p), a, b)                                             # equivariant for every weight
        out = sum(np.trace(m @ p).real/2*(t @ np.array([[0, 1], [0, 0]]) @ t.conj().T) for m, t in zip(kets, parts))
        expected = np.zeros((3, 3), dtype=complex)
        expected[0, 2], expected[1, 2] = p[1, 0]/np.sqrt(2), p[0, 1]/np.sqrt(2)
        assert np.allclose(out, expected)                                                  # formula of the theorem
    for t in parts:
        assert np.abs(homomorphism_difference(Channel(t, Q, Quantum(3)), a, b)).max() > 0.5

def test_separation_value():
    target, best = choi_state(separation_layer()[0]), equivariant_approximation()
    assert best.channel.cptp_error() < 1e-12
    assert trace_distance(target, choi_state(best)) == pytest.approx(SEPARATION)           # upper bound
    witness, index = np.zeros((12, 12)), lambda p, i, a: 6*p + 3*i + a
    for x, y in [(index(1, 0, 0), index(0, 1, 2)), (index(0, 0, 1), index(1, 1, 2))]:
        witness[x, y] = witness[y, x] = 1
    assert np.linalg.norm(witness, 2) == pytest.approx(1)
    assert np.trace(witness @ target).real == pytest.approx(1/np.sqrt(2))
    rng, best_value = np.random.default_rng(0), 0                                          # lower bound: <W> <= 1/2 on equivariant parts
    for _ in range(300):
        n = dephasing_twirl(random_channel(Q, Quantum(3), rng, rank=1 + rng.integers(1, 3)))
        ket = rng.normal(size=2) + 1j*rng.normal(size=2)
        phi = np.outer(ket, ket.conj())/np.linalg.norm(ket)**2
        best_value = max(best_value, np.trace(witness @ np.kron(phi, choi_state(QuantumPara(Q, discard(Q) @ n, Q)).reshape(2, 6, 2, 6).trace(axis1=0, axis2=2))).real)
    assert best_value <= 0.5 + 1e-9

# ---------------------------------------------------------------- separation that tends to 1 (Equivariant_Sharing.md, Theorem 7)
def test_unbiased_layer_is_covariant_and_shareable():
    layer, parts = unbiased_layer(3)
    mask = covariance_mask(3, 9)
    assert layer.channel.cptp_error() < 1e-12
    for seed in range(3):
        f = layer(Quantum(3).random_state(seed))
        v = f.kraus.transpose(0, 2, 1).reshape(len(f.kraus), -1)
        assert np.abs((v.T @ v.conj())*(1 - mask)).max() < 1e-12
    t = parts[1, 2].T.ravel()
    assert np.abs(np.outer(t, t.conj())*(1 - mask)).max() > 0.3
    w = np.linalg.eigvalsh(choi_state(layer))
    assert np.allclose(w[-9:], 1/9) and np.allclose(w[:-9], 0)                             # J = projector/p^2

@pytest.mark.parametrize('p, delta', [(3, 0.2876), (5, 0.4657)])
def test_unbiased_overlap(p, delta):
    assert 1 - unbiased_overlap(p) == pytest.approx(delta, abs=1e-4)
    assert unbiased_overlap(p) <= unbiased_overlap_bound(p)

def test_explicit_symmetric_competitor_reaches_the_bound():
    from itertools import product
    p, w = 3, np.exp(2j*np.pi/3)
    layer, parts = unbiased_layer(p)
    u, beta, best = unbiased_vectors(p), unbiased_overlap(p), None
    for k in product(range(p), repeat=p):                                                  # best vector of every basis
        m = sum(np.outer(u[c, k[c]].conj(), u[c, k[c]]) for c in range(p))
        e, v = np.linalg.eigh(m)
        if best is None or e[-1] > best[0] + 1e-12:
            best = (e[-1], k, v[:, -1])
    _, k, psi = best
    n = sum(np.outer(t, t.conj()) for t in [parts[c, k[c]].T.ravel() for c in range(p)])/p**2
    assert np.abs(n*(1 - covariance_mask(p, p*p))).max() < 1e-12                           # the equivariant part
    sigma = np.kron(np.outer(psi, psi.conj()), n)
    x, a, b, s = np.unravel_index(np.arange(p**4), (p,)*4)                                 # P', A', B = (b, s)
    flat = lambda *z: np.ravel_multi_index([q % p for q in z], (p,)*4)
    generators = [(flat(x, a + 1, b + 1, s), 0*x), (flat(x, a, b, s + 1), 0*x), (flat(x + 1, a, b, s + 2*b + 1), 0*x),
                  (flat(x, a, b, s), a - x), (flat(x, a, b, s), s - x*x)]
    for move, phase in generators:                                                         # average over every cyclic group in turn
        g = np.zeros((p**4, p**4), dtype=complex)
        g[move, np.arange(p**4)] = w**(phase % p)
        sigma = sum(np.linalg.matrix_power(g, j) @ sigma @ np.linalg.matrix_power(g, j).conj().T for j in range(p))/p
    assert np.allclose(np.einsum('aibi->ab', sigma.reshape(p, p**3, p, p**3)), np.eye(p)/p)   # a valid measurement
    assert trace_distance(sigma, choi_state(layer)) == pytest.approx(1 - beta)

# ---------------------------------------------------------------- gaps found by the independent review, 18 December 2026
def test_tree_law_with_a_free_cell_leaves_one_more_direction():
    assert tree_freedom(seed=1) == (10, 9)

def test_accuracy_counts_errors():
    para = constant(identity(Q))
    model = Model(para, np.diag([1.0, -1.0]))
    states = [Q.basis_state(0), Q.basis_state(0), Q.basis_state(1), Q.basis_state(1)]
    assert model.accuracy(states, np.array([1, -1, -1, 1])) == 0.5

def test_compress_keeps_the_channel():
    f = random_channel(Quantum(3), Q, 1, rank=5)
    many = Channel(np.concatenate([f.kraus, 0.5*f.kraus, f.kraus])/1.5, f.source, f.target)
    assert len(many.compress().kraus) <= 6 and distance(many.compress(), f) < 1e-12

def test_sharing_penalty_values():
    assert sharing_penalty(2, 2, 2, 49) == pytest.approx(0.5)                              # qubit: (4 - 1/2) sqrt(1/49)
    assert sharing_penalty(8, 2, 2, 1) == pytest.approx(3.5*np.sqrt(2*np.log(8)))
    assert max_uses(0.5, 2, 2, 2) == pytest.approx(49)

def test_causality_matters_in_the_sharing_program():
    pytest.importorskip('cvxpy')
    assert sharing_error(partial_swap_layer(0.8), 2) == pytest.approx(0.1580, abs=3e-4)    # 0.1227 without causality

def test_covariant_program_reproduces_the_exact_separation():
    pytest.importorskip('cvxpy')
    layer, directions, _ = separation_layer()
    assert classical_distance(layer, directions.conj(), covariant=True)[1] == pytest.approx(SEPARATION, abs=1e-5)
    assert abs(classical_distance(layer, directions.conj())[1]) < 1e-5

def test_covariant_layers_with_one_shared_weight_can_see_coherence():
    """counterexample of the review: each layer is covariant for every weight, the network with a shared weight is not"""
    z = np.exp(2j*np.pi/8)
    kets = [np.array([1, z**y])/np.sqrt(2) for y in range(8)]
    h = np.array([[1, 1], [1, -1]])/np.sqrt(2)
    first = [unitary(np.diag([1, z**(2*y)])) for y in range(8)]
    second = [unitary(h @ np.diag([1, z**(-2*y)])) >> dephasing(Q) for y in range(8)]
    weight = lambda p: [np.vdot(k, p @ k).real/4 for k in kets]
    mix = lambda w, parts: Channel(np.concatenate([np.sqrt(max(x, 0))*f.kraus for x, f in zip(w, parts)]), Q, Q)
    for seed in range(3):
        w = weight(Q.random_state(seed))
        assert is_homomorphism(mix(w, first), dephasing_action(2), dephasing_action(2))
        assert is_homomorphism(mix(w, second), dephasing_action(2), dephasing_action(2))
    w, plus, obs = weight(Q.basis_state(0)), np.full((2, 2), 0.5), np.diag([1, -1])
    shared, separate = mix(w, [f >> g for f, g in zip(first, second)]), mix(w, first) >> mix(w, second)
    assert np.trace(obs @ shared(plus)).real == pytest.approx(1) and abs(np.trace(obs @ shared(np.eye(2)/2))) < 1e-12
    assert abs(np.trace(obs @ separate(plus))) < 1e-12

def test_symmetric_devices_already_fail_at_two_uses():
    pytest.importorskip('cvxpy')
    layer = separation_layer()[0]
    assert abs(sharing_error(layer, 1, symmetric=True)) < 1e-4
    assert abs(sharing_error(layer, 2, eps=1e-5)) < 1e-3
    assert 0.042 < sharing_error(layer, 2, eps=1e-5, symmetric=True) < 0.046 < SEPARATION
