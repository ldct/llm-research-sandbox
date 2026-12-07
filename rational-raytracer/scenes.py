import sys, time, multiprocessing as mp
from fractions import Fraction as Fr
from PIL import Image, ImageDraw
from qrender import *

def box_pts(x0, y0, z0, x1, y1, z1):
    return [(x, y, z) for x in (x0, x1) for y in (y0, y1) for z in (z0, z1)]

# ------------------------------------------------------------------ Appel
def appel_scene():
    S = Scene()
    white = Diffuse((Fr(1),)*3)
    S.background = (Fr(1),)*3
    S.light = (-4000, 7000, -1000)
    S.ka, S.kd = Fr(1, 6), Fr(5, 6)
    S.add(quad((-3200, 0, -500), (-3200, 0, 7000), (3200, 0, 7000), (3200, 0, -500)), white)
    S.add(hull(box_pts(-2300, 0, 2200, -1000, 1300, 3500)), white)                 # cube
    c, h = (300, 0, 3900), 2300                                                     # tall box rotated by (3,4,5)
    base = [(c[0]+3*a-4*b, c[2]+4*a+3*b) for a in (-110, 110) for b in (-110, 110)]
    S.add(hull([(x, y, z) for (x, z) in base for y in (0, h)]), white)
    S.add(hull(box_pts(1300, 0, 1600, 2500, 0, 2800) + [(1900, 1500, 2200)]), white)  # pyramid
    S.add(hull([(-700, 0, 700), (300, 0, 700), (-700, 0, 1500), (300, 0, 1500),
                (-700, 700, 1500), (300, 700, 1500)]), white)                        # wedge
    return S, None

# ---------------------------------------------------------------- Cornell
def cornell_scene():
    S = Scene()
    k = lambda *v: tuple(int(round(x*10)) for x in v)          # data in 0.1 mm -> integers
    white = Diffuse((Fr(3, 4), Fr(3, 4), Fr(7, 10)))
    red   = Diffuse((Fr(16, 25), Fr(1, 16), Fr(1, 20)))
    green = Diffuse((Fr(3, 20), Fr(9, 20), Fr(1, 11)))
    S.light = (2780, 5400, 2795)
    S.ka, S.kd = Fr(1, 4), Fr(3, 4)
    S.add([(k(343, 548.7, 227), k(343, 548.7, 332), k(213, 548.7, 332)),
           (k(343, 548.7, 227), k(213, 548.7, 332), k(213, 548.7, 227))], Emit((Fr(1),)*3), shadow=False)
    S.add(quad(k(552.8, 0, 0), k(0, 0, 0), k(0, 0, 559.2), k(549.6, 0, 559.2)), white)           # floor
    S.add(quad(k(556, 548.8, 0), k(556, 548.8, 559.2), k(0, 548.8, 559.2), k(0, 548.8, 0)), white)  # ceiling
    S.add(quad(k(549.6, 0, 559.2), k(0, 0, 559.2), k(0, 548.8, 559.2), k(556, 548.8, 559.2)), white)  # back
    S.add(quad(k(0, 0, 559.2), k(0, 0, 0), k(0, 548.8, 0), k(0, 548.8, 559.2)), green)           # right
    S.add(quad(k(552.8, 0, 0), k(549.6, 0, 559.2), k(556, 548.8, 559.2), k(556, 548.8, 0)), red)  # left
    short = [(130, 65), (82, 225), (240, 272), (290, 114)]
    tall = [(423, 247), (265, 296), (314, 456), (472, 406)]
    S.add(hull([k(x, y, z) for (x, z) in short for y in (0, 165)]), white)
    S.add(hull([k(x, y, z) for (x, z) in tall for y in (0, 330)]), white)
    return S, None

# ------------------------------------------------------- Whitted homage
def whitted_scene():
    S = Scene()
    def sky(D):
        # band k = number of rational thresholds c with sin(elevation) >= c, decided exactly:
        # D.y >= c*|D|  <=>  D.y >= 0 and D.y^2 >= c^2 |D|^2
        k = sum(1 for c in (Fr(0), Fr(1, 20), Fr(1, 10), Fr(3, 20), Fr(1, 5), Fr(3, 10), Fr(2, 5), Fr(1, 2))
                if D[1] >= 0 and D[1]**2 >= c*c*dot(D, D))
        return (Fr(14-k, 20), Fr(17-k, 20), Fr(1))
    S.background = sky
    S.light = (3000, 11000, -1000)
    S.ka, S.kd = Fr(1, 5), Fr(4, 5)
    red, yellow = (Fr(9, 10), Fr(1, 10), Fr(1, 10)), (Fr(19, 20), Fr(17, 20), Fr(1, 10))
    def checker(P, den):
        ix, iz = P[0] // (den*1000), P[2] // (den*1000)      # exact floor
        return red if (ix+iz) % 2 else yellow
    S.add(quad((-40000, 0, -5000), (-40000, 0, 80000), (40000, 0, 80000), (40000, 0, -5000)), Diffuse(checker))
    S.add(hull(sphere_points(15, 90, (-1100, 1350, 3900))), Mirror((Fr(9, 10),)*3))
    S.add(hull(sphere_points(13, 90, (1800, 1170, 2600))), Diffuse((Fr(4, 5), Fr(4, 5), Fr(9, 10))))
    return S, None

SCENES = {"appel": appel_scene, "cornell": cornell_scene, "whitted": whitted_scene}

def cams(name, W, H):
    if name == "appel":
        return (0, 3000, -4500), (0, -5*2*W, 12*2*W), (13, 0, 0), (0, 12, 5)
    if name == "cornell":
        return (2780, 2730, -8000), (0, 0, 14*W), (-5, 0, 0), (0, 5, 0)
    if name == "whitted":
        f = 20*W // 9
        return (0, 2000, -5000), (0, -9*f, 40*f), (41, 0, 0), (0, 40, 9)

_G = {}
def _work(args):
    name, W, H, rows, info = args
    if name not in _G:
        _G[name] = SCENES[name]()[0]
    S = _G[name]
    eye, F, Rt, Up = cams(name, W, H)
    img = render(S, eye, F, Rt, Up, W, H, rows=rows, info=info)
    if info:   # keep only what's picklable
        img = [[(px, tag[0] if tag else "bg") for (px, tag) in row] for row in img]
    return rows, img, S.maxbits

def run(name, W, H, info=False):
    t0 = time.time()
    chunks = [list(range(j, min(j+4, H))) for j in range(0, H, 4)]
    with mp.get_context("fork").Pool(4) as pool:
        res = pool.map(_work, [(name, W, H, c, info) for c in chunks])
    out = [None]*H; bits = 0
    for rows, img, mb in res:
        bits = max(bits, mb)
        for j, row in zip(rows, img):
            out[j] = row
    S = SCENES[name]()[0]
    print(f"{name}: {W}x{H}, {S.n} triangles, {time.time()-t0:.1f}s, largest integer ~{bits} bits", flush=True)
    return out

def save(img, path):
    H, W = len(img), len(img[0])
    im = Image.new("RGB", (W, H))
    im.putdata([px for row in img for px in row])
    im.save(path)

if __name__ == "__main__":
    which = sys.argv[1:] or ["appel", "cornell", "whitted"]
    if "appel" in which:
        save(run("appel", 640, 480), "appel_gray.png")
        marks = run("appel", 80, 60, info=True)
        cell = 10
        im = Image.new("RGB", (80*cell, 60*cell), "white"); d = ImageDraw.Draw(im)
        for j, row in enumerate(marks):
            for i, (px, tag) in enumerate(row):
                if tag == "bg":
                    continue
                g = px[0]
                level = (255-g)*5 // 256                       # 0..4, exact integer bucketing
                if tag in ("shadow", "away"):
                    level = 5
                r = level                                       # arm length in px
                if r == 0:
                    d.point((i*cell+cell//2, j*cell+cell//2), fill="black"); continue
                cx, cy = i*cell+cell//2, j*cell+cell//2
                d.line((cx-r, cy, cx+r, cy), fill="black", width=1)
                d.line((cx, cy-r, cx, cy+r), fill="black", width=1)
        im.save("appel_marks.png")
    if "cornell" in which:
        save(run("cornell", 512, 512), "cornell.png")
    if "whitted" in which:
        save(run("whitted", 640, 480), "whitted_polygonal.png")
