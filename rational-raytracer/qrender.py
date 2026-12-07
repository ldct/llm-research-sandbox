"""
Exact rational ray caster (Appel 1968 + planar mirrors).

Every decision -- which triangle a ray hits first, whether a point is in
shadow, which 8-bit value a pixel gets -- is made with exact integer /
rational arithmetic. No floating point is used for any decision. (Floats
appear only as a starting guess for an integer floor, which is then
checked exactly and corrected.)

Scene coordinates, eye, light and pixel directions are integers (a rational
scene can always be scaled to integers; the image is invariant under
uniform scaling). Points produced during tracing are rational: P/den with
integer vector P and integer den > 0.
"""
import math
from fractions import Fraction as Fr


def sub(a, b): return (a[0]-b[0], a[1]-b[1], a[2]-b[2])
def add(a, b): return (a[0]+b[0], a[1]+b[1], a[2]+b[2])
def scale(a, k): return (a[0]*k, a[1]*k, a[2]*k)
def dot(a, b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def neg(a): return (-a[0], -a[1], -a[2])


def reduce_vec(v, den=None):
    g = math.gcd(v[0], v[1], v[2]) if den is None else math.gcd(v[0], v[1], v[2], den)
    if g <= 1:
        return (v, den)
    v = (v[0]//g, v[1]//g, v[2]//g)
    return (v, None if den is None else den//g)


# ---------------------------------------------------------------- materials
class Diffuse:
    def __init__(self, albedo): self.albedo = albedo          # (Fr,Fr,Fr) or fn(P,den)->triple
    def color(self, P, den):
        return self.albedo(P, den) if callable(self.albedo) else self.albedo

class Mirror:
    def __init__(self, tint): self.tint = tint

class Emit:
    def __init__(self, rgb): self.rgb = rgb


class Tri:
    __slots__ = ("a", "e1", "e2", "n", "mat", "idx", "shadow")
    def __init__(self, a, b, c, mat, idx, shadow=True):
        self.a = a; self.e1 = sub(b, a); self.e2 = sub(c, a)
        self.n = cross(self.e1, self.e2); self.mat = mat; self.idx = idx; self.shadow = shadow


class Obj:
    """A group of triangles with an (exact, integer) bounding sphere for culling."""
    def __init__(self, tris):
        self.tris = tris
        pts = []
        for t in tris:
            pts += [t.a, add(t.a, t.e1), add(t.a, t.e2)]
        lo = [min(p[i] for p in pts) for i in range(3)]
        hi = [max(p[i] for p in pts) for i in range(3)]
        self.c = tuple((lo[i]+hi[i])//2 for i in range(3))
        self.R2 = max(dot(sub(p, self.c), sub(p, self.c)) for p in pts)


class Scene:
    def __init__(self):
        self.objs = []; self.n = 0
        self.light = None; self.ka = Fr(1, 5); self.kd = Fr(4, 5)
        self.background = (Fr(0), Fr(0), Fr(0))
        self.maxbits = 0

    def add(self, triangles, mat, shadow=True):
        tris = []
        for (a, b, c) in triangles:
            tris.append(Tri(a, b, c, mat, self.n, shadow)); self.n += 1
        self.objs.append(Obj(tris))


# ------------------------------------------------------------ intersection
def _cull(obj, P, den, D):
    # line {P/den + t D} misses the bounding sphere  <=>  dist^2 > R^2 (exact)
    w = (obj.c[0]*den-P[0], obj.c[1]*den-P[1], obj.c[2]*den-P[2])
    cr = cross(w, D)
    return dot(cr, cr) > obj.R2*den*den*dot(D, D)


def first_hit(scene, P, den, D):
    """Nearest triangle hit by ray P/den + t D, t > 0. Ties -> lower index.
    Returns (t_num, det, tri) with t = t_num/(det*den), det > 0, or None."""
    best = None
    for obj in scene.objs:
        if _cull(obj, P, den, D):
            continue
        for tri in obj.tris:
            e1, e2, a = tri.e1, tri.e2, tri.a
            pv = cross(D, e2)
            det = dot(e1, pv)
            if det == 0:
                continue
            s = (P[0]-a[0]*den, P[1]-a[1]*den, P[2]-a[2]*den)
            u = dot(s, pv)
            qv = cross(s, e1)
            v = dot(D, qv)
            t = dot(e2, qv)
            if det < 0:
                det, u, v, t = -det, -u, -v, -t
            lim = det*den
            if u < 0 or v < 0 or u+v > lim or t <= 0:
                continue
            if best is None:
                best = (t, det, tri)
            else:
                bt, bd, btri = best
                lhs, rhs = t*bd, bt*det
                if lhs < rhs or (lhs == rhs and tri.idx < btri.idx):
                    best = (t, det, tri)
    return best


def blocked(scene, P, den, L):
    """Is there s in (0,1) with p + s(L-p) on some shadow-casting triangle? (p = P/den)"""
    D = (L[0]*den-P[0], L[1]*den-P[1], L[2]*den-P[2])
    for obj in scene.objs:
        if _cull(obj, P, den, D):
            continue
        for tri in obj.tris:
            if not tri.shadow:
                continue
            e1, e2, a = tri.e1, tri.e2, tri.a
            pv = cross(D, e2)
            det = dot(e1, pv)
            if det == 0:
                continue
            s = (P[0]-a[0]*den, P[1]-a[1]*den, P[2]-a[2]*den)
            u = dot(s, pv)
            qv = cross(s, e1)
            v = dot(D, qv)
            t = dot(e2, qv)
            if det < 0:
                det, u, v, t = -det, -u, -v, -t
            if u < 0 or v < 0 or u+v > det*den or t <= 0 or t >= det:
                continue
            return True
    return False


# ----------------------------------------------------------------- shading
# A channel value is kept symbolically as A + sqrt(Q) (A, Q rational, Q >= 0),
# measured in 0..255 units, and floored exactly at the very end.
def trace(scene, P, den, D, depth):
    h = first_hit(scene, P, den, D)
    if h is None:
        bg = scene.background(D) if callable(scene.background) else scene.background
        return [(255*c, Fr(0)) for c in bg], None
    tn, det, tri = h
    # hit point p = (P*det + tn*D) / (det*den)
    Pp = (P[0]*det+tn*D[0], P[1]*det+tn*D[1], P[2]*det+tn*D[2])
    Pp, denp = reduce_vec(Pp, det*den)
    scene.maxbits = max(scene.maxbits, denp.bit_length(), *(abs(x).bit_length() for x in Pp))
    n = tri.n
    if dot(n, D) > 0:
        n = neg(n)
    m = tri.mat
    if isinstance(m, Emit):
        return [(255*c, Fr(0)) for c in m.rgb], ("emit", tri)
    if isinstance(m, Mirror):
        if depth == 0:
            return [(Fr(0), Fr(0))]*3, ("mirror", tri)
        nn, dn = dot(n, n), dot(D, n)
        R = (D[0]*nn-2*dn*n[0], D[1]*nn-2*dn*n[1], D[2]*nn-2*dn*n[2])   # exact reflection
        R, _ = reduce_vec(R)
        sub_rgb, _ = trace(scene, Pp, denp, R, depth-1)
        return [(t*A, t*t*Q) for t, (A, Q) in zip(m.tint, sub_rgb)], ("mirror", tri)
    # diffuse: ambient + Lambert with hard shadow
    alb = m.color(Pp, denp)
    L = scene.light
    w = (L[0]*denp-Pp[0], L[1]*denp-Pp[1], L[2]*denp-Pp[2])           # (L - p) * den
    a = dot(n, w)
    if a > 0 and not blocked(scene, Pp, denp, L):
        b = dot(n, n)*dot(w, w)                                          # cos = a / sqrt(b)
        scene.maxbits = max(scene.maxbits, b.bit_length())
        out = [(255*c*scene.ka, Fr((255*c*scene.kd*a)**2) / b) for c in alb]
        return out, ("lit", tri, Fr(a*a, b))
    return [(255*c*scene.ka, Fr(0)) for c in alb], ("shadow" if a > 0 else "away", tri)


def floor_A_sqrtQ(A, Q):
    """Exact floor(A + sqrt(Q)) for rationals A, Q >= 0."""
    def le(k):                     # k <= A + sqrt(Q)
        x = k - A
        return x <= 0 or x*x <= Q
    k = math.floor(float(A) + math.sqrt(float(Q)))
    while not le(k): k -= 1
    while le(k+1): k += 1
    return k


def to8(ch):
    return max(0, min(255, floor_A_sqrtQ(*ch)))


# -------------------------------------------------------------- geometry
def hull(points):
    """Exact incremental 3D convex hull of integer points -> outward triangles."""
    pts = list(dict.fromkeys(points))
    def orient(a, b, c, d): return dot(cross(sub(b, a), sub(c, a)), sub(d, a))
    i0, i1 = 0, 1
    i2 = next(i for i in range(2, len(pts)) if cross(sub(pts[i1], pts[i0]), sub(pts[i], pts[i0])) != (0, 0, 0))
    i3 = next(i for i in range(2, len(pts)) if orient(pts[i0], pts[i1], pts[i2], pts[i]) != 0)
    base = [i0, i1, i2, i3]
    faces = set()
    for f in [(i0, i1, i2), (i0, i1, i3), (i0, i2, i3), (i1, i2, i3)]:
        other = next(i for i in base if i not in f)
        a, b, c = f
        faces.add((a, b, c) if orient(pts[a], pts[b], pts[c], pts[other]) < 0 else (a, c, b))
    for i, p in enumerate(pts):
        if i in base:
            continue
        vis = [f for f in faces if orient(pts[f[0]], pts[f[1]], pts[f[2]], p) > 0]
        if not vis:
            continue
        edges = set()
        for (a, b, c) in vis:
            edges |= {(a, b), (b, c), (c, a)}
        for f in vis:
            faces.discard(f)
        for (a, b) in edges:
            if (b, a) not in edges:
                faces.add((a, b, i))
    return [(pts[a], pts[b], pts[c]) for (a, b, c) in faces]


def quad(a, b, c, d):
    return [(a, b, c), (a, c, d)]


def sphere_points(d, k, center):
    """All integer points on the sphere x^2+y^2+z^2 = d^2, scaled by k and translated."""
    out = []
    for x in range(-d, d+1):
        for y in range(-d, d+1):
            r = d*d-x*x-y*y
            if r < 0: continue
            z = math.isqrt(r)
            if z*z != r: continue
            for zz in ({z, -z}):
                out.append((center[0]+k*x, center[1]+k*y, center[2]+k*zz))
    return out


# ---------------------------------------------------------------- camera
def render(scene, eye, F, Rt, Up, W, H, depth=4, rows=None, info=False):
    """Pixel (i,j) ray: eye + t*(F + (2i+1-W)Rt + (H-2j-1)Up). All integers."""
    img = []
    for j in (rows if rows is not None else range(H)):
        row = []
        for i in range(W):
            D = add(F, add(scale(Rt, 2*i+1-W), scale(Up, H-2*j-1)))
            D, _ = reduce_vec(D)
            rgb, tag = trace(scene, eye, 1, D, depth)
            px = tuple(to8(ch) for ch in rgb)
            row.append((px, tag) if info else px)
        img.append(row)
    return img
