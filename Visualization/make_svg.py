#!/usr/bin/env python3
"""Writes tammes-32-points.svg: the best configuration of 32 points, rotating.

    python3 make_svg.py

The picture is an animated SVG without scripts. The coordinates are those of the table `X₀` of `Showcase32.lean`,
which agree with the exact ones up to 10^-11. Around every point the picture shows the cap whose radius is half
the least angular distance. The interiors of the caps are disjoint, and two caps touch exactly when their centres
are one of the pairs in the list `contacts` of `Showcase32.lean`; an arc of a great circle joins these pairs.
The rotation is stored in steps of 6 degrees, between which the browser interpolates. The program uses the
standard library of Python only.
"""
import itertools
import math
import os

# ---- the configuration ----------------------------------------------------------------------------
# the coordinates of the points, in units of 10^-12
TABLE = [
    (-670120750733, 465591754424, 578067900553),
    (-577184082507, 585456269869, -569297366032),
    (8027721285, 378202156986, -925688221888),
    (933473249276, 102451702118, -343702402696),
    (273953342252, 959350172560, 67799798510),
    (-431907282339, 901448356893, -29102565494),
    (476357264305, -878793662300, -28380553992),
    (93408802735, -834926001755, -542377513513),
    (-154689143821, 322415423741, 933873419323),
    (802529076937, 594690201023, 47860688241),
    (-492790004620, -590446756307, -639164015972),
    (-495956383031, -700673154939, 512917533409),
    (657951528351, -528289979536, -536665150595),
    (-1546679367, 863347541623, -504607402003),
    (128996326726, -849664010116, 511303254053),
    (439626650118, 81577842427, 894468257755),
    (-516514254219, 13799439923, -856167390553),
    (893259236908, 93673999664, 439673876259),
    (632732970083, -465638982089, 618732031601),
    (-587735775818, -132356379005, 798153147435),
    (-891433087240, 452465667000, -24937344694),
    (580427274650, 595888981020, -554995946960),
    (-773114340118, -631178497045, -62513374351),
    (-955616042395, -113763467395, 271764333574),
    (910776506935, -410742489716, 42151649522),
    (-142166959250, 829691120492, 539815894795),
    (-8027721285, -378202156986, 925688221888),
    (537173732559, 23295565147, -843149866686),
    (471979255263, 649604112600, 596028589494),
    (-924625347775, -88107175929, -370547016991),
    (14669364627, -337448537602, -941229671341),
    (-231914448494, -972719056791, -5772792652),
]
COS = 0.79361661487126                 # the largest inner product of two points
DEGREES = "37.4752139748"                       # the least angular distance, the digits that the theorem determines
N = 32
# the pairs at the least distance
CONTACTS = [
    (0, 8), (0, 19), (0, 20), (0, 25), (1, 5), (1, 13), (1, 16), (1, 20), (2, 13), (2, 16), (2, 27), (3, 9),
    (3, 21), (3, 24), (3, 27), (4, 9), (4, 13), (4, 25), (5, 13), (5, 20), (5, 25), (6, 7), (6, 14), (6,
    24), (7, 10), (7, 12), (7, 30), (7, 31), (8, 15), (8, 19), (8, 25), (9, 17), (9, 21), (9, 28), (10, 16),
    (10, 22), (10, 30), (11, 14), (11, 19), (11, 22), (11, 31), (12, 24), (12, 27), (13, 21), (14, 18), (14,
    26), (14, 31), (15, 17), (15, 18), (15, 26), (15, 28), (16, 29), (16, 30), (17, 18), (17, 24), (18, 24),
    (19, 23), (19, 26), (20, 23), (20, 29), (21, 27), (22, 23), (22, 29), (22, 31), (25, 28), (27, 30)
]
FREE = []                               # the points without a contact, which can be moved

X = [tuple(x / 1e12 for x in row) for row in TABLE]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def unit(a):
    n = math.sqrt(dot(a, a))
    return (a[0] / n, a[1] / n, a[2] / n)


# the pairs of the list have the inner product COS, all other pairs have a smaller one
assert all(abs(dot(p, p) - 1) < 1e-11 for p in X)
for i, j in itertools.combinations(range(N), 2):
    assert abs(dot(X[i], X[j]) - COS) < 1e-10 if (i, j) in CONTACTS else dot(X[i], X[j]) < COS - 1e-6
DEGREE = [sum(i in e for e in CONTACTS) for i in range(N)]
assert FREE == [i for i in range(N) if DEGREE[i] == 0]

# ---- the picture ----------------------------------------------------------------------------------
W, HEIGHT = 840, 440
CX, CY, RAD = 228, 212, 168              # the centre and the radius of the sphere in the picture
ELEV = math.radians(19)                 # the elevation of the direction from which one sees the sphere
START = math.radians(84)               # the rotation of the first picture
AXIS = (0.0, 0.0, 1.0)
STEPS = 60                               # stored positions of a full turn: every 6 degrees
DUR = "48s"                              # the time of a full turn
BALL = 5.6                               # the radius of a point in the picture

PAGE, INK, INK2, MUTED = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69"
BLUE, GREEN, VIOLET, ORANGE = "#2a78d6", "#149a6b", "#7a5bc9", "#d6842d"
TINT, RIM, ARC = "#8794a8", "#5b6b84", "#33415c"
COLOR = {3: GREEN, 4: BLUE, 5: VIOLET, 0: ORANGE}
GRAD = {GREEN: "g", BLUE: "b", VIOLET: "v", ORANGE: "o"}

AXIS = unit(AXIS)                        # this direction is vertical in the picture
E1 = unit(cross(AXIS, (0.0, 0.0, 1.0) if abs(AXIS[2]) < 0.9 else (1.0, 0.0, 0.0)))
E2 = cross(AXIS, E1)


def place(p, j):
    """The point `p` in picture number `j`: right, up, and towards the viewer."""
    t = START + 2 * math.pi * j / STEPS
    x, y, z = dot(p, E1), dot(p, E2), dot(p, AXIS)
    x, y = math.cos(t) * x - math.sin(t) * y, math.sin(t) * x + math.cos(t) * y
    return y, math.cos(ELEV) * z - math.sin(ELEV) * x, math.cos(ELEV) * x + math.sin(ELEV) * z


def num(x, digits=1):
    s = f"{x:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def smooth(x, lo, hi):
    t = min(1.0, max(0.0, (x - lo) / (hi - lo)))
    return t * t * (3 - 2 * t)


def element(tag, static, animated, inner=""):
    """An element whose attributes `animated` run through the given values."""
    attrs, anims = "", inner
    for attr, values in animated:
        attrs += f' {attr}="{values[0]}"'
        if any(v != values[0] for v in values):
            anims += f'<animate attributeName="{attr}" dur="{DUR}" repeatCount="indefinite" values="{";".join(values)}"/>'
    return f"<{tag}{static}{attrs}>{anims}</{tag}>" if anims else f"<{tag}{static}{attrs}/>"


def cap(p, static, strong, faint):
    """The cap around `p` with half the least distance as radius: an ellipse in the picture."""
    rho = math.acos(COS) / 2
    pos = [place(p, j) for j in range(STEPS + 1)]
    cx, cy = [num(CX + RAD * math.cos(rho) * q[0]) for q in pos], [num(CY - RAD * math.cos(rho) * q[1]) for q in pos]
    ry = [num(max(0.4, RAD * math.sin(rho) * abs(q[2]))) for q in pos]
    turn, last = [], 0.0                 # the direction of the short axis, without jumps
    for q in pos:
        a = math.degrees(math.atan2(-q[1], q[0])) + 90
        a += 180 * round((last - a) / 180)
        last = a
        turn.append(a)
    rot = [f"{num(a)} {x} {y}" for a, x, y in zip(turn, cx, cy)]
    op = [num(faint + (strong - faint) * smooth(q[2], -0.12, 0.12), 2) for q in pos]
    inner = (f'<animateTransform attributeName="transform" type="rotate" dur="{DUR}" repeatCount="indefinite" '
             f'values="{";".join(rot)}"/>')
    return element("ellipse", f'{static} rx="{num(RAD * math.sin(rho))}" transform="rotate({rot[0]})"',
                   [("cx", cx), ("cy", cy), ("ry", ry), ("opacity", op)], inner)


def arc(p, q, static=""):
    """The arc of a great circle from `p` to `q`, in two halves, each drawn as a parabola."""
    m, out = unit(tuple(a + b for a, b in zip(p, q))), []
    for end in (p, q):
        mid = unit(tuple(a + b for a, b in zip(end, m)))
        ds, ops = [], []
        for j in range(STEPS + 1):
            (a, b, _), (c, d, h), (e, f, _) = place(end, j), place(mid, j), place(m, j)
            u, v = 2 * c - (a + e) / 2, 2 * d - (b + f) / 2
            ds.append("M{} {}Q{} {} {} {}".format(*(num(CX + RAD * t if k % 2 == 0 else CY - RAD * t)
                                                   for k, t in enumerate((a, b, u, v, e, f)))))
            ops.append(num(0.15 + 0.77 * smooth(h, -0.08, 0.08), 2))
        out.append(element("path", static, [("d", ds), ("stroke-opacity", ops)]))
    return "".join(out)


def ball(p, color, near, static=""):
    """A point: its pale copy on the far side of the sphere, or its copy on the near side."""
    pos = [place(p, j) for j in range(STEPS + 1)]
    op = [smooth(q[2], -0.05, 0.05) for q in pos]
    op = [num(v, 2) for v in op] if near else ["1" if v < 0.98 else "0" for v in op]
    if all(v == "0" for v in op):
        return ""
    return element("circle", f' r="{BALL}" fill="url(#{GRAD[color]}{"" if near else "f"})"{static}',
                   [("cx", [num(CX + RAD * q[0]) for q in pos]), ("cy", [num(CY - RAD * q[1]) for q in pos]), ("opacity", op)])


def mix(color, other, t):
    a, b = ([int(c[i:i + 2], 16) for i in (1, 3, 5)] for c in (color, other))
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


def gradient(name, color, haze=0.0):
    stops = [(0, mix(color, "#ffffff", 0.62)), (.45, color), (1, mix(color, "#000000", 0.38))]
    return (f'<radialGradient id="{name}" cx=".34" cy=".3" r=".8">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{mix(c, "#e7e8ea", haze)}"/>' for o, c in stops)
            + "</radialGradient>")


TX = 506                                 # the left edge of the text


def legend(y, color, text):
    return (f'<circle cx="{TX + 6}" cy="{y - 5}" r="5.5" fill="url(#{GRAD[color]})"/>'
            f'<text x="{TX + 23}" y="{y}">{text}</text>')


def words(k, one, many):
    names = ("no", "One", "Two", "Three", "Four", "Five", "Six", "Seven", "Eight", "Nine", "Ten",
             "Eleven", "Twelve", "Thirteen", "Fourteen", "Fifteen", "Sixteen", "Seventeen", "Eighteen")
    return f"{names[k]} {one if k == 1 else many}"


def svg():
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    used = sorted({COLOR[d] for d in DEGREE}, key=list(COLOR.values()).index)
    rows = [(COLOR[d], words(DEGREE.count(d), "point", "points") + f" with {('', '', '', 'three', 'four', 'five')[d]} contacts")
            for d in (5, 4, 3) if d in DEGREE]
    if FREE:
        rows.append((ORANGE, words(len(FREE), "free point", "free points") + " without contact"))
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" '
        f'font-family="{font}" role="img" aria-labelledby="t d">',
        '<title id="t">The best configuration of 32 points on the sphere: 32 caps of the same size, 66 pairs in contact</title>',
        '<desc id="d">32 points on the unit sphere, rotating. A cap of the same radius surrounds every point, and the caps have disjoint interiors. 66 pairs of caps touch; arcs join the centres of these caps. The least angular distance of two points is 37.4752139748 degrees.</desc>',
        "<defs>", *(gradient(GRAD[c], c) + gradient(GRAD[c] + "f", c, 0.52) for c in used),
        f'<radialGradient id="glass"><stop offset="0" stop-color="{TINT}" stop-opacity=".02"/>'
        f'<stop offset=".7" stop-color="{TINT}" stop-opacity=".05"/>'
        f'<stop offset=".92" stop-color="{RIM}" stop-opacity=".12"/>'
        f'<stop offset="1" stop-color="{RIM}" stop-opacity=".30"/></radialGradient>',
        '<radialGradient id="shadow"><stop offset="0" stop-color="#141a2a" stop-opacity=".19"/>'
        '<stop offset=".6" stop-color="#141a2a" stop-opacity=".06"/>'
        '<stop offset="1" stop-color="#141a2a" stop-opacity="0"/></radialGradient>',
        "</defs>",
        f'<rect x=".5" y=".5" width="{W - 1}" height="{HEIGHT - 1}" rx="14" fill="{PAGE}" stroke="{INK}" '
        'stroke-opacity=".1"/>',
        f'<ellipse cx="{CX}" cy="{CY + RAD + 22}" rx="{round(RAD * 0.8)}" ry="13" fill="url(#shadow)"/>',
        f'<circle cx="{CX}" cy="{CY}" r="{RAD}" fill="url(#glass)" stroke="{RIM}" stroke-opacity=".28"/>',
        "<g>", *(ball(X[i], COLOR[DEGREE[i]], False) for i in range(N)), "</g>",
        '<g fill-opacity=".17" stroke-opacity=".45" stroke-width="1">',
        *(cap(X[i], f' fill="{COLOR[DEGREE[i]]}" stroke="{COLOR[DEGREE[i]]}"', 1, 0.22) for i in range(N)), "</g>",
        f'<g fill="none" stroke="{ARC}" stroke-width="1.7" stroke-linecap="round">',
        *(arc(X[i], X[j]) for i, j in CONTACTS), "</g>",
        "<g>", *(ball(X[i], COLOR[DEGREE[i]], True) for i in range(N)), "</g>",
        # the text
        f'<text x="{TX}" y="90" font-size="13" fill="{MUTED}">Tammes problem for {N} points</text>',
        f'<text font-size="23" font-weight="600" fill="{INK}" letter-spacing="-.35">'
        f'<tspan x="{TX}" y="122">{N} equal caps,</tspan><tspan x="{TX}" y="150">{len(CONTACTS)} pairs in contact</tspan></text>',
        f'<g font-size="14" fill="{INK2}">',
        *(legend(192 + 26 * k, c, t) for k, (c, t) in enumerate(rows)),
        "</g>",
        f'<line x1="{TX}" y1="296" x2="{W - 44}" y2="296" stroke="{INK}" stroke-opacity=".1"/>',
        f'<text x="{TX}" y="325" font-size="12" fill="{MUTED}">Least angular distance, the largest possible</text>',
        f'<text x="{TX}" y="359" font-size="27" font-weight="600" fill="{INK}" letter-spacing="-.5">{DEGREES}…°</text>',
        "</svg>",
    ]
    return "\n".join(p for p in parts if p) + "\n"


if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "tammes-32-points.svg")
    text = svg()
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(path, len(text.encode()), "bytes")
