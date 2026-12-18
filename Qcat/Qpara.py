# -*- coding: utf-8 -*-
"""
Created on Thursday Dec 17, 2026

Parametric morphisms: the quantum version of the 2-category Para of categorical deep learning
    Para        : classical parameters, a family of channels f(theta): A -> B (every variational circuit is one)
                  stored as raw circuit + tying matrix, f(theta) = build(matrix @ theta)
                  f >> g, f @ g    : parameters side by side (1-morphisms)
                  f.reparam(M)     : new parameters phi with theta = M phi (2-morphisms), weight tying is a 0/1 matrix M
    QuantumPara : quantum parameters, a program state p in P and one channel P @ A -> B
                  tying two uses of p needs a copy channel P -> P @ P, so it only exists for classical P

Gradient of a tied circuit = pullback through the 2-morphism: grad_theta = M^T grad_raw, grad_raw by parameter shift
References: B. Gavranovic et al., arXiv:2402.15332 (Para, weight tying); M. Schuld et al., PRA 99, 032331 (2019) (shift rule)
"""
import numpy as np
from Qcat.Qobject import Qubits, UNIT
from Qcat.Qchannel import (Channel, NoBroadcastingError, identity, unitary, discard, prepare, copy, permute_wires,
                           broadcast_fidelity)

PAULI = {'I': np.eye(2), 'X': np.array([[0, 1], [1, 0]]), 'Y': np.array([[0, -1j], [1j, 0]]), 'Z': np.diag([1, -1])}

def pauli_matrix(string):
    """matrix of a Pauli string (qubit 0 first)"""
    out = np.eye(1, dtype=complex)
    for ch in string:
        out = np.kron(out, PAULI[ch])
    return out

class Para(object):
    """family of channels f(theta): source -> target with theta in R^num_params"""

    def __init__(self, build, raw_num, source, target, matrix=None):
        """build: raw parameters (raw_num numbers) -> Channel; every raw parameter is the angle of one Pauli rotation"""
        self.build, self.raw_num, self.source, self.target = build, raw_num, source, target
        self.matrix = np.eye(raw_num) if matrix is None else np.asarray(matrix, dtype=float)

    @property
    def num_params(self):
        return self.matrix.shape[1]

    def __call__(self, theta=()):
        return self.build(self.matrix @ np.asarray(theta, dtype=float).reshape(self.num_params))

    def reparam(self, matrix):
        """2-morphism: the same circuit with theta = matrix @ phi"""
        return Para(self.build, self.raw_num, self.source, self.target, self.matrix @ np.asarray(matrix, dtype=float))

    def tie(self, groups):
        """weight tying: parameters with the same group number become one parameter"""
        groups = np.unique(np.asarray(groups), return_inverse=True)[1]
        return self.reparam(np.eye(groups.max() + 1)[groups])

    def untied(self):
        """the raw circuit, every gate has its own parameter"""
        return Para(self.build, self.raw_num, self.source, self.target)

    def _pair(self, other, join, source, target):
        a, b = self.matrix, other.matrix
        matrix = np.block([[a, np.zeros((len(a), b.shape[1]))], [np.zeros((len(b), a.shape[1])), b]])
        k = self.raw_num
        return Para(lambda raw: join(self.build(raw[:k]), other.build(raw[k:])), k + other.raw_num, source, target, matrix)

    def __rshift__(self, other):
        """first self, then other; parameters (theta_self, theta_other)"""
        if self.target != other.source:
            raise TypeError(f"cannot compose: {self.target} is not {other.source}")
        return self._pair(other, lambda f, g: f >> g, self.source, other.target)

    def __matmul__(self, other):
        return self._pair(other, lambda f, g: f @ g, self.source @ other.source, self.target @ other.target)

    def expectation(self, theta, states, observable):
        """Tr(O f(theta)(rho)) for a list of input states"""
        pulled = self(theta).heisenberg(observable)
        return np.einsum('ab,nba->n', pulled, np.asarray(states)).real

    def gradient(self, theta, states, observable):
        """(expectations, their gradients): parameter shift on the raw circuit, then the pullback matrix^T"""
        raw, states = self.matrix @ np.asarray(theta, dtype=float), np.asarray(states)
        free, grad = self.untied(), np.zeros((len(states), self.raw_num))
        for k in range(self.raw_num):
            shift = np.zeros(self.raw_num)
            shift[k] = np.pi/2
            grad[:, k] = (free.expectation(raw + shift, states, observable) - free.expectation(raw - shift, states, observable))/2
        return free.expectation(raw, states, observable), grad @ self.matrix

def constant(channel):
    """a channel without parameters"""
    return Para(lambda raw: channel, 0, channel.source, channel.target)

def rotation(pauli_string):
    """exp(-i theta P / 2), one parameter"""
    p, n = pauli_matrix(pauli_string), len(pauli_string)
    eye = np.eye(2**n)
    return Para(lambda raw: unitary(np.cos(raw[0]/2)*eye - 1j*np.sin(raw[0]/2)*p), 1, Qubits(n), Qubits(n))

def circuit(pauli_strings):
    """product of Pauli rotations, one parameter per rotation (first string acts first)"""
    paulis, n = [pauli_matrix(p) for p in pauli_strings], len(pauli_strings[0])
    def build(raw):
        u = np.eye(2**n, dtype=complex)
        for angle, p in zip(raw, paulis):
            u = np.cos(angle/2)*u - 1j*np.sin(angle/2)*(p @ u)
        return unitary(u)
    return Para(build, len(paulis), Qubits(n), Qubits(n))

class QuantumPara(object):
    """channel P @ A -> B whose parameter is a state of the system P (a quantum program)"""

    def __init__(self, param, channel, source):
        if channel.source != param @ source:
            raise TypeError(f"the channel must start from {param @ source}")
        self.param, self.channel, self.source, self.target = param, channel, source, channel.target

    def __call__(self, program):
        """the channel A -> B for a program state"""
        return (prepare(program, self.param) @ identity(self.source)) >> self.channel

    def __rshift__(self, other):
        """first self, then other; parameter system Q @ P"""
        return QuantumPara(other.param @ self.param, (identity(other.param) @ self.channel) >> other.channel, self.source)

    def reparam(self, channel):
        """2-morphism: a channel P' -> P on the programs"""
        return QuantumPara(channel.source, (channel @ identity(self.source)) >> self.channel, self.source)

    def tie(self):
        """use one program for both halves of a parameter system P @ P (weight tying)"""
        d = int(round(np.sqrt(self.param.dim)))
        half = type(self.param)(self.param.labels[:d])
        if half @ half != self.param:
            raise TypeError("the parameter system is not of the form P @ P")
        if not half.is_classical:
            raise NoBroadcastingError(f"quantum weights {half} cannot be tied: the best copy has fidelity "
                                      f"{broadcast_fidelity(half):.4f} < 1")
        return self.reparam(copy(half))
