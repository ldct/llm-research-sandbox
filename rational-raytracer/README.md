# rational-raytracer

An exact-arithmetic ray caster in the style of Arthur Appel's 1968 paper
*Some techniques for shading machine renderings of solids* (AFIPS SJCC 1968),
written as a test bed for formalizing the "ray tracing spec" (for example in Lean)
and proving that a given scene renders a given image.

Every decision is made with integers and fractions, never floating point:
which triangle a ray hits first (ties go to the lower triangle index), whether a
point is in shadow, and the exact 8-bit value of each pixel. Lambert shading has a
square root, but `floor(A + sqrt(Q))` can be computed exactly. A float is used only
as a first guess for that floor, which is then checked and corrected exactly.

## What the rational fragment covers

- Triangle meshes with rational vertices (every finite float is rational, so any mesh file qualifies)
- Pinhole camera with rational pixel directions
- One point light with hard shadows. With exact arithmetic and `0 < s < 1` on the shadow segment, a flat face can never shadow itself, so no "shadow acne" offset is needed.
- Ambient + Lambert shading with one light, floored exactly to 8 bits
- Perfect (optionally tinted) planar mirrors, using the reflection `r = d(n.n) - 2(d.n)n`
- Patterns defined by floors or inequalities (checkerboard, banded sky)

These need more than the rationals: true spheres (a square root in the hit distance),
refraction (Snell's law), several point lights (sums of square roots), and
soft shadows or global illumination (integrals).

## Files

- `qrender.py`: the renderer (intersection, shadow test, shading, exact convex hull, camera)
- `scenes.py`: three scenes. Run `python3 scenes.py [appel] [cornell] [whitted]`; it uses 4 processes.
- `appel_gray.png`, `appel_marks.png`: blocks on a ground plane. The marks version draws a plus sign
  at each sample, larger where darker, in the manner of Appel's plotter output; it is not a copy of his figures.
- `whitted_polygonal.png`: Whitted's 1980 scene, polygon version. Each ball is the convex hull of all
  integer points on a sphere, so every vertex lies exactly on the sphere. The glass sphere is replaced
  by a matte one, because refraction is not rational.
- `cornell.png`: Cornell box geometry, direct light only, with a point light in place of the area light.
  The coordinates are recalled from Cornell's published measurements and could not be re-checked
  (the data page now redirects), so they may be slightly off.

## Timings

On 4 cores the full-size images take 4–18 s each. The hit points and shading values stay within
about 140-bit integers.
