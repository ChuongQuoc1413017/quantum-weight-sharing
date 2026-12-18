# -*- coding: utf-8 -*-
"""
Created on Thursday Dec 17, 2026

Training of parametric channels: prediction Tr(O f(theta)(rho)), mean squared error, Adam, exact parameter-shift gradients
"""
import numpy as np

class Model(object):
    """a parametric channel read by an observable"""

    def __init__(self, para, observable, seed=0, scale=0.3):
        self.para, self.observable = para, observable
        self.theta = np.random.default_rng(seed).normal(0, scale, para.num_params)
        self.history = []

    def predict(self, states):
        return self.para.expectation(self.theta, states, self.observable)

    def accuracy(self, states, labels):
        """labels +1 / -1"""
        return float(np.mean(np.where(self.predict(states) >= 0, 1, -1) == labels))

    def fit(self, states, labels, epochs=100, rate=0.1, betas=(0.9, 0.999)):
        """Adam on the mean squared error"""
        m = v = np.zeros_like(self.theta)
        for t in range(1, epochs + 1):
            out, grad = self.para.gradient(self.theta, states, self.observable)
            self.history.append(float(np.mean((out - labels)**2)))
            g = 2*np.mean((out - labels)[:, None]*grad, axis=0)
            m, v = betas[0]*m + (1 - betas[0])*g, betas[1]*v + (1 - betas[1])*g*g
            self.theta = self.theta - rate*(m/(1 - betas[0]**t))/(np.sqrt(v/(1 - betas[1]**t)) + 1e-8)
        return self
