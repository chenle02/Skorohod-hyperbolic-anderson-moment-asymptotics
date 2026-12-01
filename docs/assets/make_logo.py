"""Series mark: the Skorohod integral delta, whose tail runs into a growing wave."""
import math, sys
out = sys.argv[1]
STYLE = """<style>
  .d{fill:none;stroke:#1d4a52;stroke-linecap:round;stroke-linejoin:round}
  .w{fill:none;stroke:#c4502f;stroke-linecap:round;stroke-linejoin:round}
  .b{stroke:#c4502f;stroke-opacity:.45;stroke-linecap:round}
  @media (prefers-color-scheme: dark){.d{stroke:#9fd6ce}.w{stroke:#ef8f72}.b{stroke:#ef8f72}}
</style>"""
# delta: hooked top stroke, then a round bowl; the bowl's lower right is where the wave leaves
DELTA = ("M150,46 C126,28 84,36 90,64 C95,88 140,96 150,132 "
         "C160,172 134,206 102,206 C70,206 52,180 56,154 C60,126 86,112 112,116")
def wave(x0, x1, y0, a0, g, k, n=260):
    pts = []
    for i in range(n + 1):
        x = x0 + (x1 - x0) * i / n
        u = x - x0
        pts.append((x, y0 - a0 * math.exp(g * u) * math.sin(k * u)))
    return "M" + " L".join(f"{x:.1f},{y:.1f}" for x, y in pts)
def mark(detail):
    w = 22 if detail else 30
    body = [f'<path class="d" stroke-width="{w}" d="{DELTA}"/>']
    if detail:
        body.insert(0, '<path class="b" stroke-width="5" d="M24,214 H140"/>')
        body.append(f'<path class="w" stroke-width="9" d="{wave(138, 238, 214, 1.6, 0.034, 0.21)}"/>')
    else:
        body.append(f'<path class="w" stroke-width="18" d="{wave(150, 236, 222, 3.0, 0.024, 0.18)}"/>')
    title = "Skorohod integral delta becoming a growing wave"
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 256 256" role="img" aria-labelledby="t">'
            f'<title id="t">{title}</title>{STYLE}' + "".join(body) + "</svg>\n")
open(f"{out}/logo.svg", "w").write(mark(True))
open(f"{out}/favicon.svg", "w").write(mark(False))
