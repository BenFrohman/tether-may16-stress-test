"""Numerical and textual checks of the claims made in the paper and audit."""
import json, math, pathlib, subprocess, sys, unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent


def u1(x, z):
    return (math.sin(z), math.cos(z), 0.0)


def u2(x, z):
    return (0.0, math.sin(2 * x), math.cos(2 * x))


def mean(f, n=32):
    h = 2 * math.pi / n
    return sum(f(i * h, k * h) for i in range(n) for k in range(n)) / n ** 2


def dot(a, b):
    return sum(p * q for p, q in zip(a, b))


class Beltrami(unittest.TestCase):
    def u(self, x, z):
        return tuple(a + b for a, b in zip(u1(x, z), u2(x, z)))

    def psi(self, x, z):
        return tuple(a + b / 2 for a, b in zip(u1(x, z), u2(x, z)))

    def projected(self, x, z):
        c = mean(lambda p, q: dot(self.psi(p, q), self.u(p, q)), 16) / mean(
            lambda p, q: dot(self.u(p, q), self.u(p, q)), 16)
        return tuple(a - c * b for a, b in zip(self.psi(x, z), self.u(x, z)))

    def test_modes_orthogonal(self):
        self.assertAlmostEqual(mean(lambda x, z: dot(u1(x, z), u2(x, z))), 0.0)

    def test_projection_formula(self):
        got = self.projected(0.7, 1.9)
        want = [(a - b) / 4 for a, b in zip(u1(0.7, 1.9), u2(0.7, 1.9))]
        for g, w in zip(got, want):
            self.assertAlmostEqual(g, w)

    def test_self_pairing_is_negative(self):
        def integrand(x, z):
            w = [a + 2 * b for a, b in zip(u1(x, z), u2(x, z))]
            d = [a - b for a, b in zip(u1(x, z), u2(x, z))]
            return dot(w, w) * dot(d, d) / 16
        self.assertLess(-mean(integrand), -0.1)


class Constants(unittest.TestCase):
    def test_printed_kappa(self):
        self.assertAlmostEqual(2.598 / 2 - 4 * 2.598, -9.093)

    def test_scaling_degrees(self):
        self.assertEqual((2 * 8, 2 * 4 - 3, 4 + 6 - 3, 8 + 2 - 3), (16, 5, 7, 7))
        self.assertAlmostEqual(-9 / 16 - 1 / 8, -11 / 16)


class Repository(unittest.TestCase):
    def test_verify_cli(self):
        subprocess.run([sys.executable, str(ROOT / "scripts" / "verify.py")], check=True,
                       capture_output=True)

    def test_no_banner(self):
        for name in ("README.md", "paper/main.tex", "CITATION.cff"):
            self.assertNotIn("not a proof", (ROOT / name).read_text().lower(), name)


if __name__ == "__main__":
    unittest.main()
