# -*- coding: utf-8 -*-
"""
Qcat: quantum categorical deep learning using NumPy

Created on Thursday Dec 17, 2026
    - Qcat.Qobject  : quantum-classical systems (objects)
    - Qcat.Qchannel : quantum channels (morphisms), no-broadcasting
    - Qcat.Qpara    : parametric channels, weight tying (2-morphisms), quantum weights
    - Qcat.Qmonad   : monad algebras and equivariant channels, for groups and monoids
    - Qcat.Qfunctor : folds and unfolds (recurrent, recursive, Mealy networks), Hankel rank
    - Qcat.Qarch    : quantum neural network architectures and the test of their laws
    - Qcat.Qsharing : how often one quantum weight can be used (sharing error, classical-weight layers)
    - Qcat.Qtrain   : training with parameter-shift gradients
"""
__version__ = '0.1.0'
from Qcat.Qobject import *
from Qcat.Qchannel import *
from Qcat.Qpara import *
from Qcat.Qmonad import *
from Qcat.Qfunctor import *
from Qcat.Qarch import *
from Qcat.Qsharing import *
from Qcat.Qtrain import *
