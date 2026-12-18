# -*- coding: utf-8 -*-
"""
Created on Thursday Dec 17, 2026

Workflow images of the example notebooks, drawn like a journal figure
    run from the examples/ folder:  python make_workflow_images.py
    - grey panels (a), (b) with sub-parts (i), (ii); white cards inside; serif text and formulas
    - one colour per weight: gates with the same colour share the same weight
    - blue = data and computer, red = quantum weight state, green = result, purple = law; thin arrows with short labels
Coordinates: x from 0 to 200 in every image, y upwards, the same unit on both axes
"""
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch, Circle

plt.rcParams.update({'font.family': 'serif', 'font.serif': ['Times New Roman', 'STIXGeneral', 'DejaVu Serif'],
                     'mathtext.fontset': 'stix'})
CARD, INK, SLATE = 'white', '#111111', '#4A5261'
PANEL_A, PANEL_B = '#EFEDF8', '#E8F4F0'                     # lavender and mint
BLUE, BLUE_EDGE, BLUE_PANEL = '#DAE6F3', '#3A6EA5', '#E9F0F9'
# (fill, edge) pairs of the weights and of the special parts
ORANGE, TEAL, PURPLE, GREEN, RED, GOLD, SKY, PINK = (('#FFE0CC', '#D9601F'), ('#CDEFEA', '#12897B'), ('#E6DCFA', '#7248C4'),
    ('#D8F0D3', '#3B8C33'), ('#FFD9DC', '#CC3347'), ('#FFEDBF', '#BF8A00'), ('#D3E9FC', '#1F78C1'), ('#FBDAEE', '#BF3D8B'))
WEIGHTS = [ORANGE, TEAL, PURPLE, GREEN, RED, GOLD, SKY, PINK]
TITLE, TEXT, SMALL = 17, 13.5, 11.5

# ---------------------------------------------------------------- pieces
def canvas(height):
    fig, ax = plt.subplots(figsize=(14, 14*height/200), dpi=150)
    ax.set_xlim(0, 200); ax.set_ylim(0, height); ax.axis('off')
    fig.subplots_adjust(0, 0, 1, 1)
    return fig, ax

def save(fig, filename):
    fig.savefig(filename, facecolor='white', bbox_inches='tight', pad_inches=0.08)
    plt.close(fig)

def box(ax, x, y, w, h, fc=CARD, ec='none', r=1.5, lw=1.5, ls='-', z=1):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle=f'round,pad=0,rounding_size={r}', fc=fc, ec=ec, lw=lw, ls=ls, zorder=z))

def text(ax, x, y, s, size=TEXT, ha='center', color=INK, z=6, **kw):
    ax.text(x, y, s, ha=ha, va='center', fontsize=size, color=color, zorder=z, **kw)

def panel(ax, x, y, w, h, title, fc=PANEL_A):
    box(ax, x, y, w, h, fc, r=2)
    text(ax, x + 2.5, y + h - 4, title, TITLE, ha='left')

def arrow(ax, start, end, label=None, offset=(0, 2.4), ha='center', size=TEXT):
    ax.add_patch(FancyArrowPatch(start, end, arrowstyle='-|>', mutation_scale=15, lw=1.5, color=SLATE, shrinkA=0, shrinkB=0, zorder=5))
    if label:
        text(ax, (start[0] + end[0])/2 + offset[0], (start[1] + end[1])/2 + offset[1], label, size, ha=ha)

def wire(ax, x0, x1, y):
    ax.plot([x0, x1], [y, y], color=SLATE, lw=1.4, zorder=2, solid_capstyle='butt')

def gate(ax, x, y, label, w=5, h=4, size=TEXT, color=ORANGE):
    """gate centred at (x, y)"""
    box(ax, x - w/2, y - h/2, w, h, *color, r=0.7, z=4)
    text(ax, x, y, label, size)

def link(ax, x, y0, y1, color=TEAL):
    ax.plot([x, x], [y0, y1], color=color[1], lw=2.8, zorder=3)
    for y in (y0, y1):
        ax.add_patch(Circle((x, y), 0.62, fc=color[1], ec='none', zorder=4))

def bracket(ax, x0, x1, y, label, size=TEXT):
    ax.plot([x0, x0, x1, x1], [y + 0.9, y, y, y + 0.9], color=SLATE, lw=1.2, zorder=3)
    text(ax, (x0 + x1)/2, y - 2.9, label, size)

def meter(ax, x, y, w=5, h=3.8):
    box(ax, x - w/2, y - h/2, w, h, CARD, SLATE, r=0.7, lw=1.3, z=4)
    t = np.linspace(0.15*np.pi, 0.85*np.pi, 30)
    ax.plot(x + 1.5*np.cos(t), y - 1 + 1.5*np.sin(t), color=SLATE, lw=1.2, zorder=5)
    ax.plot([x, x + 1.0], [y - 1, y + 1.0], color=SLATE, lw=1.2, zorder=5)

def computer(ax, x, y):
    """small computer icon"""
    box(ax, x, y, 5.4, 3.8, CARD, BLUE_EDGE, r=0.6, lw=1.5, z=4)
    for k, w in enumerate((2.4, 3.4)):
        ax.plot([x + 1, x + 1 + w], [y + 2.5 - 1.1*k]*2, color=BLUE_EDGE, lw=1, alpha=0.6, zorder=5)
    ax.plot([x + 2.7, x + 2.7], [y, y - 0.9], color=BLUE_EDGE, lw=1.5, zorder=4)
    ax.plot([x + 1.4, x + 4], [y - 0.9]*2, color=BLUE_EDGE, lw=1.5, zorder=4)

def axes(ax, x, y, w, h, xlabel, ylabel):
    """small plot frame, returns the map from [0, 1]^2 to the canvas"""
    ax.plot([x, x, x + w], [y + h, y, y], color=SLATE, lw=1.4, zorder=3)
    text(ax, x + w/2, y - 5.6, xlabel, SMALL)
    text(ax, x - 5.8, y + h/2, ylabel, SMALL, rotation=90)
    return lambda u, v: (x + w*np.asarray(u), y + h*np.asarray(v))

def ring_circuit(ax, x, ys, weights, scale=1.0):
    """one layer on a ring of 4 qubits: a gate per qubit, then a link per edge; weights = the 8 weight numbers"""
    names = [rf'$\theta_{k}$' for k in range(1, 9)] if max(weights) > 1 else [r'$\alpha$', r'$\beta$']
    wire_end = x + 29*scale
    for y, k in zip(ys, weights):
        wire(ax, x - 4, wire_end, y)
        gate(ax, x, y, names[k], size=SMALL + 1, color=WEIGHTS[k])
    for k, (a, b) in enumerate([(0, 1), (1, 2), (2, 3), (0, 3)]):
        xx = x + (7 + 6*k)*scale
        w = weights[4 + k]
        link(ax, xx, ys[a], ys[b], WEIGHTS[w])
        text(ax, xx + 0.9, (ys[a] + ys[b])/2 if k < 3 else (ys[1] + ys[2])/2, names[w], SMALL, ha='left')

# ---------------------------------------------------------------- the images
def framework():
    fig, ax = canvas(112)
    panel(ax, 0, 48, 200, 64, r'(a) Weight sharing derived from an algebra law')
    box(ax, 4, 52, 124, 50)
    ys = [90, 82, 74, 66]
    text(ax, 25.5, 97.5, 'raw circuit, one weight per gate')
    ring_circuit(ax, 11, ys, range(8))
    bracket(ax, 8, 40, 61.5, r'$f_{\mathrm{raw}}:\ A\to B$')
    text(ax, 104, 97.5, 'architecture, shared weights')
    ring_circuit(ax, 89, ys, [0]*4 + [1]*4)
    bracket(ax, 86, 118, 61.5, r'$f_{M\theta}:\ A\to B$')
    arrow(ax, (47, 78), (79, 78), r'$\mathrm{raw}=M\theta$')
    text(ax, 63, 75.2, '(2-morphism)', SMALL)
    arrow(ax, (130, 82), (143, 82), 'test')
    arrow(ax, (143, 70), (130, 70), r'solve for $M$', offset=(0, -2.6))
    box(ax, 145, 52, 51, 50, '#E0D5F5')
    computer(ax, 148, 95)
    text(ax, 156.5, 96.6, 'Algebra law', TEXT + 1, ha='left')
    box(ax, 148, 75, 45, 15.5)
    text(ax, 170.5, 86.2, 'symmetry $a_m$, for all $m$', SMALL + 1)
    text(ax, 170.5, 79.8, r'$f\circ a_m=b_m\circ f$', TEXT + 1)
    arrow(ax, (170.5, 74.3), (170.5, 69.7))
    box(ax, 148, 55, 45, 14, *GREEN, r=1.5)
    text(ax, 170.5, 65.2, 'law error', SMALL + 1)
    text(ax, 170.5, 59.4, r'tied $\sim10^{-16}$,   untied $\sim1$', TEXT)
    panel(ax, 0, 0, 200, 46, '(b) One law per architecture', PANEL_B)
    text(ax, 4, 34.5, '(i) symmetry: equivariant QNN', TEXT + 1, ha='left')
    c = np.array([30, 17])
    pts = [c + 8.5*np.array([np.cos(t), np.sin(t)]) for t in np.pi/4 + np.pi/2*np.arange(4)]
    for k in range(4):
        ax.plot(*zip(pts[k], pts[(k + 1) % 4]), color=TEAL[1], lw=2.8, zorder=2)
        gate(ax, *pts[k], r'$\alpha$', w=4.6, h=4.2)
        text(ax, *(c + 10.4*np.array([np.cos(np.pi/2*k), np.sin(np.pi/2*k)])*0.86), r'$\beta$', SMALL + 1)
    text(ax, 30, 3, r'$\mathbb{C}^{G}\otimes-$', TEXT)
    text(ax, 69, 34.5, '(ii) lists: recurrent network', TEXT + 1, ha='left')
    wire(ax, 70, 124, 14)
    text(ax, 68.3, 14, r'$|0\rangle$', TEXT, ha='right')
    for k, letter in enumerate([r'$a_3$', r'$a_2$', r'$a_1$']):
        x = 79 + 16*k
        ax.plot([x, x], [16, 23], color=SLATE, lw=1.4, zorder=2)
        gate(ax, x, 14, r'$c_\theta$', w=8, h=8, color=PURPLE)
        text(ax, x, 25.3, letter)
    text(ax, 126, 14, r'$S$', TEXT, ha='left')
    text(ax, 98, 3, r'$1\oplus A\otimes-$', TEXT)
    text(ax, 138, 34.5, '(iii) trees: recursive network', TEXT + 1, ha='left')
    leaves, nodes = [146, 157, 170, 181], [151.5, 175.5]
    for x in leaves:
        node = nodes[0] if x < 160 else nodes[1]
        ax.plot([x, node], [26, 18.5], color=SLATE, lw=1.4, zorder=2)
        ax.add_patch(Circle((x, 27), 1.1, fc=GOLD[0], ec=GOLD[1], lw=1.4, zorder=4))
    for x in nodes:
        ax.plot([x, 163.5], [18.5, 9.5], color=SLATE, lw=1.4, zorder=2)
        gate(ax, x, 18.5, r'$v_\theta$', w=7, h=5, color=PINK)
    gate(ax, 163.5, 9.5, r'$v_\theta$', w=7, h=5, color=PINK)
    text(ax, 163.5, 3, r'$A\oplus(-\otimes-)$', TEXT)
    save(fig, 'framework_workflow.png')

def learning():
    fig, ax = canvas(114)
    panel(ax, 0, 48, 200, 66, '(a) Same raw circuit, three ways to share its weights')
    box(ax, 4, 52, 126, 52)
    box(ax, 8, 62, 25, 32, BLUE, BLUE_EDGE)
    text(ax, 20.5, 89, 'ring patterns')
    text(ax, 20.5, 81.5, r'$1100\ \mapsto\ +1$', TEXT)
    text(ax, 20.5, 75.5, r'$1010\ \mapsto\ -1$', TEXT)
    text(ax, 20.5, 67.5, '8 training states', SMALL)
    arrow(ax, (34.5, 78), (42, 78))
    ys = [93, 85, 77, 69]
    cases = [(49, 'law', [0]*4 + [1]*4, '9 weights'), (76, 'random', [0, 1, 0, 0, 1, 1, 0, 1], '9 weights'),
             (103, 'none', range(8), '36 weights')]
    for x, name, weights, size in cases:
        ring_circuit(ax, x, ys, weights, scale=0.7)
        text(ax, x + 8, 99.5, name, TEXT + 1)
        bracket(ax, x - 3, x + 19, 64, size)
    text(ax, 88, 55.5, 'one of the three layers is drawn', SMALL)
    arrow(ax, (132, 84), (145, 84))
    arrow(ax, (145, 70), (132, 70), r'update $\theta$', offset=(0, -2.6))
    box(ax, 147, 52, 49, 52, BLUE_PANEL)
    computer(ax, 150, 97)
    text(ax, 158.5, 98.6, 'Training', TEXT + 1, ha='left')
    box(ax, 150, 77, 43, 15, *GOLD)
    text(ax, 171.5, 88.3, 'prediction and loss', SMALL + 1)
    text(ax, 171.5, 82, r'$L=\langle(\mathrm{Tr}\,[O f_\theta(\rho)]-y)^2\rangle$', TEXT)
    arrow(ax, (171.5, 76.3), (171.5, 71.7))
    box(ax, 150, 55.5, 43, 15.5, *PURPLE)
    text(ax, 171.5, 66.8, 'parameter shift + pullback', SMALL + 1)
    text(ax, 171.5, 60.5, r'$\nabla_\theta L=M^{T}\,\nabla_{\mathrm{raw}}L$', TEXT)
    arrow(ax, (100, 51.3), (100, 41), r'trained weights $\theta^*$', offset=(2, 1.2), ha='left')
    panel(ax, 0, 0, 200, 46, '(b) Tests on new data', PANEL_B)
    text(ax, 4, 34.5, '(i) 200 new ring states, mean of 30 runs', TEXT + 1, ha='left')
    at = axes(ax, 18, 8.5, 56, 21, '', 'test accuracy')
    for k, (name, v, color) in enumerate([('law', 0.946, GREEN), ('random', 0.741, RED), ('none', 0.892, GOLD)]):
        x0, y0 = at(0.1 + 0.31*k, 0)
        ax.add_patch(plt.Rectangle((x0, y0), 11, 21*v, fc=color[0], ec=color[1], lw=1.5, zorder=2))
        text(ax, x0 + 5.5, y0 + 21*v + 1.8, f'{v:.2f}', SMALL)
        text(ax, x0 + 5.5, y0 - 2.5, name, SMALL + 1)
    text(ax, 104, 34.5, '(ii) longer words, same recurrent cell', TEXT + 1, ha='left')
    wire(ax, 112, 188, 17)
    for k, x in enumerate([118, 129, 140, 160, 171, 182]):
        ax.plot([x, x], [19, 25], color=SLATE, lw=1.4, zorder=2)
        gate(ax, x, 17, r'$c_\theta$', w=7, h=7, color=PURPLE)
    text(ax, 150, 17.1, r'$\cdots$', TITLE, bbox={'fc': PANEL_B, 'ec': 'none', 'pad': 3})
    ax.plot([114, 114, 144, 144], [11, 10, 10, 11], color=SLATE, lw=1.2)
    text(ax, 129, 6.6, r'train: $\leq 3$ letters', TEXT)
    ax.plot([156, 156, 186, 186], [11, 10, 10, 11], color=SLATE, lw=1.2)
    text(ax, 171, 6.6, 'test: up to 33 letters', TEXT)
    save(fig, 'learning_workflow.png')

def sharing():
    fig, ax = canvas(116)
    panel(ax, 0, 50, 200, 66, r'(a) One copy of a quantum weight, used $n$ times')
    box(ax, 4, 54, 124, 52)
    box(ax, 8, 73, 17, 16, *RED)
    text(ax, 16.5, 84, 'weight')
    text(ax, 16.5, 78, r'$p\in P$', TEXT)
    wire(ax, 25, 118, 81)
    for x, k in [(42, '1'), (66, '2'), (105, 'n')]:
        ax.plot([x - 3.5]*2, [86, 96], color=BLUE_EDGE, lw=1.4, zorder=2)
        ax.plot([x + 3.5]*2, [86, 96], color=GREEN[1], lw=1.4, zorder=2)
        gate(ax, x, 81, rf'$W_{k}$', w=14, h=13, size=TEXT + 1, color=PURPLE)
        text(ax, x - 3.5, 98.6, rf'$A_{k}$')
        text(ax, x + 3.5, 98.6, rf'$B_{k}$')
    text(ax, 85.5, 81, r'$\cdots$', TITLE, bbox={'fc': CARD, 'ec': 'none', 'pad': 3})
    bracket(ax, 34, 113, 69.5, r'any causal device with quantum memory')
    text(ax, 73.5, 60, r'every use should act as the layer  $V:\ P\otimes A\to B$', TEXT)
    arrow(ax, (130, 81), (143, 81))
    box(ax, 145, 54, 51, 52, BLUE_PANEL)
    computer(ax, 148, 99)
    text(ax, 156.5, 100.6, 'Theorem', TEXT + 1, ha='left')
    box(ax, 148, 78, 45, 16, *GOLD)
    text(ax, 170.5, 90.2, r'best average error $e_n(V)$', SMALL + 1)
    text(ax, 170.5, 83.4, r'$\Delta-\frac{c}{\sqrt{n}}\ \leq\ e_n\ \leq\ \Delta$', TEXT + 2.5)
    arrow(ax, (170.5, 77.3), (170.5, 72.7))
    box(ax, 148, 57, 45, 15, *TEAL)
    text(ax, 170.5, 68, r'$\Delta(V)$ = distance to layers', SMALL + 1)
    text(ax, 170.5, 62, 'with a classical weight', SMALL + 1)
    panel(ax, 0, 0, 200, 48, '(b) What happens when the number of uses grows', PANEL_B)
    text(ax, 4, 36.5, r'(i) error for $V(p\otimes\rho)=p$, one qubit', TEXT + 1, ha='left')
    n = np.arange(1, 13)
    at = axes(ax, 18, 9.5, 62, 21, r'number of uses $n$', 'error')
    ax.plot(*at([0, 1], [0.5/0.6]*2), color=TEAL[1], lw=2, ls=(0, (4, 3)), zorder=3)
    text(ax, 81.5, at(0, 0.5/0.6)[1], r'$\Delta=\frac{1}{2}$', TEXT, ha='left')
    for k in n:
        x0, y0 = at((k - 0.8)/12.2, 0)
        ax.add_patch(plt.Rectangle((x0, y0), 3.6, 21*0.5*(1 - 1/k)/0.6, fc=ORANGE[0], ec=ORANGE[1], lw=1.2, zorder=2))
        if k in (1, 2, 4, 8, 12):
            text(ax, x0 + 1.8, y0 - 1.9, str(k), SMALL)
    text(ax, 104, 36.5, r'(ii) limit $n\to\infty$: measure once, copy the outcome', TEXT + 1, ha='left')
    gate(ax, 111, 18, r'$p$', w=7, h=7, color=RED)
    wire(ax, 114.5, 124, 18)
    meter(ax, 126.5, 18, w=7, h=5.4)
    arrow(ax, (130.5, 18), (141, 18), r'$y$')
    box(ax, 142, 12, 13, 12, BLUE, BLUE_EDGE, r=1)
    text(ax, 148.5, 18, 'copy')
    for y in (28, 18, 8):
        ax.plot([155, 162, 166], [18, y, y], color=BLUE_EDGE, lw=1.4, zorder=2)
        gate(ax, 171, y, r'$V_y$', w=9, h=6.5, color=TEAL)
        ax.plot([175.5, 182], [y, y], color=GREEN[1], lw=1.4, zorder=2)
    for y, k in zip((28, 18, 8), ('1', '2', 'n')):
        text(ax, 183.5, y, rf'$B_{k}$', TEXT, ha='left')
    text(ax, 171, 13.1, r'$\vdots$', TEXT)
    save(fig, 'sharing_workflow.png')

def combined():
    fig, ax = canvas(116)
    panel(ax, 0, 50, 200, 66, r'(a) One layer, two irreversible symmetries $\{1,e\}$')
    box(ax, 4, 54, 124, 52)
    text(ax, 34, 100, 'on the weight', TEXT + 1)
    text(ax, 94, 100, 'on the data', TEXT + 1)
    box(ax, 8, 80, 14, 12, *RED)
    text(ax, 15, 86, r'$p$', TEXT + 1)
    wire(ax, 22, 54, 86)
    gate(ax, 36, 86, r'$e$', w=8, h=8, color=GOLD)
    text(ax, 36, 93.6, r'dephasing $e$ may act here', SMALL)
    box(ax, 8, 63, 14, 12, BLUE, BLUE_EDGE)
    text(ax, 15, 69, r'$\rho$', TEXT + 1)
    wire(ax, 22, 54, 69)
    wire(ax, 76, 120, 69)
    gate(ax, 36, 69, r'$e$', w=8, h=8, color=TEAL)
    box(ax, 54, 62, 22, 31, *PURPLE)
    text(ax, 65, 77.5, r'$V$', TITLE + 3)
    gate(ax, 91, 69, r'$e$', w=8, h=8, color=TEAL)
    text(ax, 99, 90, r'weight:  $V\circ(e\otimes 1)=V$', TEXT)
    text(ax, 99, 83, r'data:  $V\circ(1\otimes e)=e\circ V$', TEXT)
    text(ax, 115, 72, r'$B$', TEXT)
    text(ax, 65, 57.6, r'weight law = usable any number of times;  data law = equivariant', SMALL + 1)
    arrow(ax, (130, 80), (143, 80))
    box(ax, 145, 54, 51, 52, BLUE_PANEL)
    computer(ax, 148, 99)
    text(ax, 156.5, 100.6, 'Price of both laws', TEXT + 1, ha='left')
    box(ax, 148, 78, 45, 16, *GREEN)
    text(ax, 170.5, 90, 'symmetry from a group', SMALL + 1)
    text(ax, 170.5, 83.4, r'$\Delta_M=\Delta$', TEXT + 2)
    box(ax, 148, 57, 45, 17, *ORANGE)
    text(ax, 170.5, 70, 'no group', SMALL + 1)
    text(ax, 170.5, 62.6, r'$\Delta\leq\Delta_M\leq\Delta+\frac{d-2}{d-1}\,\kappa$', TEXT + 1)
    panel(ax, 0, 0, 200, 48, '(b) What changes without inverses', PANEL_B)
    text(ax, 4, 36.5, r'(i) best average keeps a fraction $\lambda$ of a layer', TEXT + 1, ha='left')
    at = axes(ax, 18, 9.5, 62, 20, r'dimension $d$', r'$\lambda$')
    for k, d in enumerate(range(2, 9)):
        x0, y0 = at(0.04 + k*0.138, 0)
        v, color = 1/(d - 1), (GREEN if d == 2 else ORANGE)
        ax.add_patch(plt.Rectangle((x0, y0), 6, 19*v, fc=color[0], ec=color[1], lw=1.4, zorder=2))
        text(ax, x0 + 3, y0 - 1.9, str(d), SMALL)
        text(ax, x0 + 3, y0 + 19*v + 1.7, f'{v:.2f}', SMALL)
    text(ax, 104, 36.5, r'(ii) error of symmetric sharing, while $\Delta=0$', TEXT + 1, ha='left')
    at = axes(ax, 118, 9.5, 74, 20, r'dimension $p$ of the weight (prime)', r'$\Delta_M$')
    lower = lambda p: 1 - 1/p - (p - 1)/p**1.5
    values = [(2, (np.sqrt(2) - 1)/4, GREEN), (3, 0.2876, TEAL), (5, 0.4657, SKY), (7, 0.5413, PURPLE),
              (31, lower(31), PINK), (101, lower(101), RED), (1009, lower(1009), ORANGE)]
    for k, (d, v, color) in enumerate(values):
        x0, y0 = at(0.03 + k*0.14, 0)
        ax.add_patch(plt.Rectangle((x0, y0), 7, 20*v, fc=color[0], ec=color[1], lw=1.4, zorder=3))
        text(ax, x0 + 3.5, y0 - 1.9, str(d), SMALL)
        text(ax, x0 + 3.5, y0 + 20*v + 1.7, (r'$\geq$' if d > 7 else '') + f'{v:.2f}', SMALL)
    save(fig, 'combined_workflow.png')

if __name__ == '__main__':
    framework()
    learning()
    sharing()
    combined()
