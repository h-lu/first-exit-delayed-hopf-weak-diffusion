"""Proof by rational enclosures on the whole diffusion arc.

Only integer and Fraction arithmetic enters the tests. Decimal output rounds
outwards. Run from the directory containing paper.tex, e.g.
    python3 checks/arc_bounds.py > evidence/arc_bounds.csv
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import factorial, isqrt

A = Q(2, 3)
B = Q(1, 3)
HALF = Q(1, 2)
SCALE = 10**15


def upper(x, scale=SCALE):
    return Q(-(-x.numerator * scale // x.denominator), scale)


def floor_grid(x):
    return Q(x.numerator * SCALE // x.denominator, SCALE)


@dataclass(frozen=True)
class Pair:
    """Bound on a positive series at 1 and on the derivative at 1."""

    value: Q
    derivative: Q = Q(0)

    def __add__(self, q):
        if isinstance(q, Pair):
            return Pair(self.value + q.value, self.derivative + q.derivative)
        return Pair(self.value + q, self.derivative)

    __radd__ = __add__

    def __mul__(self, q):
        if isinstance(q, Pair):
            return Pair(self.value*q.value,
                        self.derivative*q.value + self.value*q.derivative)
        return Pair(self.value*q, self.derivative*q)

    __rmul__ = __mul__


def exponential(z):
    return Pair(1/(1-z), z/(1-z))


def verify_kernels():
    # Entropy bounds on simplices of dimensions one and two.
    for x, n in [(Q("0.694"), 2), (Q("1.1"), 3)]:
        assert sum(x**j / factorial(j) for j in range(9)) > n
    ell = Q("0.01474")
    assert (96*ell)**2 > 2
    lam = Q("0.0163")
    mu = Q("0.0103")
    assert ell * Q("1.1") < lam and ell * Q(".694") < mu
    b = Q(".00695")
    assert 144*b > 1
    t = Q(1, 24)
    R, Z = Q(".030"), Q(".039")
    f1, g1 = Pair(b, b), Pair(t, t)
    f2, g2 = Pair(R/2, R), Pair(Z/2, Z)
    f, g = f1+f2, g1+g2
    e = exponential(lam)
    lin = (3*f1 + g1)*B + (3*f2 + g2)*Q(1, 5)
    nonlinear = ((3*f*f + 2*f*g + 2*g*g)*Q(1, 15)
                 + (f*f*f + g*f*f + 2*g*g*f + 4*B*g*g*g)*Q(1, 105))
    fund = (lin.derivative - (3*b+t)*B + (e.derivative-lam)
            + ((e + (-1))*lin + e*nonlinear).derivative)
    high = (1 + (3*f1 + 9*g1)*B + (3*f2 + 12*g2)*Q(1, 5)
            + (3*f*f + 24*g*f + 12*g*g)*Q(1, 15)
            + (f*f*f + 12*g*f*f + 12*g*g*f + 4*g*g*g)*Q(1, 105))
    tail = (e * high * Pair(Q(1, 21), Q(8, 147))).derivative - t
    assert fund < Q(".0297") < R
    assert tail < Q(".0378") < Z
    ef = f1 + f2*Q(3, 4)
    eg = g1 + g2*Q(3, 4)
    q0 = A * exponential(mu) * (1+ef+(f*f+g*g)*Q(1, 8))
    qh = A * exponential(mu) * (1+ef+2*eg+(f*f+4*f*g+2*g*g)*Q(1, 8))
    assert q0.value - A < Q(".020") and q0.derivative < Q(".028")
    assert qh.value - A < Q(".097") and qh.derivative < Q(".127")
    # Logarithmic kernel after differentiating the exponential in the
    # normalized convolution. Integral of (-log v) v^(-1/3) is 9/4.
    log_error = ell * ((A+Q(".020"))*Q(7, 4)*Q(9, 4)
                       + (A+Q(".097"))*Q(3, 4)*Q(9, 16)
                       + (A+Q(".020"))/4)
    assert log_error < Q(".049")
    return fund, tail, q0.value-A, qh.value-A, q0.derivative, qh.derivative


@dataclass(frozen=True)
class Complex:
    """A pair of rationals. The modulus is enclosed using integer square root."""

    re: Q
    im: Q = Q(0)

    def __add__(self, z):
        return Complex(self.re+z.re, self.im+z.im)

    def __mul__(self, z):
        if isinstance(z, Complex):
            return Complex(self.re*z.re-self.im*z.im, self.re*z.im+self.im*z.re)
        return Complex(self.re*z, self.im*z)

    __rmul__ = __mul__

    def inv(self):
        d = self.re**2 + self.im**2
        return Complex(self.re/d, -self.im/d)

    def __abs__(self):
        m = self.re**2 + self.im**2
        return Q(isqrt(m.numerator*SCALE**2 // m.denominator)+1, SCALE)

    def rounded(self):
        return Complex(floor_grid(self.re), floor_grid(self.im))


def advance(value, error, step, derivative, radius):
    # Floor the two coordinates, adding two grid units to the radius.
    return ((value + derivative*step).rounded(),
            upper(error + radius*abs(step) + Q(2, SCALE)))


def enclose(index, boxes=16, steps=96):
    """Enclose Y(1) on one closed p interval; the mesh is in 1-(1-xi)^(1/3)."""
    p = Q(2*index+1, 2*boxes)
    inv_w = Complex((p*p-1)/(1+p*p), 2*p/(1+p*p))
    dw = Q(1, boxes)
    F, X, Z, T = Complex(Q(1)), Complex(Q(0)), Complex(Q(0)), Complex(Q(0))
    Y = Complex(-A)
    df = dx = dz = dt = dy = Q(0)
    # Bounds for integrals of the moduli of y, x, z, t and both high tails.
    a = b = c = d = u = v = Q(0)
    maxima = [Q(0)]*7
    for i in range(steps):
        left, right = Q(steps-i, steps), Q(steps-i-1, steps)
        lo, hi = 1-left**3, 1-right**3
        step = hi-lo
        mid = (hi+lo)/2
        delta = step/2
        sy = Q(3, steps)
        sf = Q(3, 2)*(left**2-right**2)

        # Assumed bounds within this cell. The tests below improve each one.
        ry = dy + sy/2
        y_max = abs(Y) + ry
        aa, bb, cc, dd = a+sf*y_max, b+step/2, c+step/2, d+step/2
        uu, vv = u+step/16, v+step/16
        rf, rx, rz, rt = df+sf*y_max, dx+step/2, dz+step/2, dt+step/2

        # Perturbation of the constant kernels in the even Volterra equation.
        zero, off = Q(".020")*hi, Q(".097")*hi
        e0, e2 = zero+Q(".011")*hi*A, off+Q(".011")*hi*A
        eu = e2*aa+(e0+e2)*(bb+uu)
        ev = e2*cc+(e0+e2)*(dd+vv)
        ex = off+eu+ev/2
        et = off/2+ev+eu/2
        ez = (zero+e0*aa+e2*(bb+uu)/2)/2 + e0*cc+e2*(dd+vv)/2

        # Disk centers and radii for x=2U_2, z=V_0, t=2V_2.
        x = (A*F+A*X+B*Z+B*T)*(1/(3+mid))
        z = (B*F+A*Z+B*T+(B/2)*X)*(Complex(mid)+(-1)*inv_w).inv()
        t = (B*F+B*X+A*Z+A*T)*(Complex(mid)+3*inv_w).inv()
        err_x = (A*rf+A*rx+B*rz+B*rt+B*uu+B*vv/2+ex+delta*abs(x))/(3+lo)
        err_z = B*rf+A*rz+B*rt+B*rx/2+ez+(dw+delta)*abs(z)
        err_t = (B*rf+B*rx+A*rz+A*rt+B*uu/2+B*vv+et
                 +(3*dw+delta)*abs(t))/(3-hi)
        uh = (B*bb+4*B*uu+B*dd/2+2*B*vv+ex)/(15+lo)
        vh = (B*dd+4*B*vv+B*bb/2+2*B*uu+et)/(15-hi)
        x_max, z_max, t_max = abs(x)+err_x, abs(z)+err_z, abs(t)+err_t

        # The weighted differential equation for Y has source -psi'.
        g = B*x + B*z + (B/2)*t
        err_g = (Q(".028")*(1+aa+cc/2) + Q(".127")*(bb+uu+(dd+vv)/2)/2
                 + Q(".049") + B*err_x + B*err_z + B*err_t/2)
        found = [y_max, x_max, z_max, t_max, uh, vh, abs(g)+err_g]
        limits = [Q(7, 4), HALF, HALF, HALF, Q(1, 16), Q(1, 16), HALF]
        assert all(x < y for x, y in zip(found, limits))
        maxima = list(map(max, maxima, found))
        a, b = upper(a+sf*y_max), upper(b+step*x_max)
        c, d = upper(c+step*z_max), upper(d+step*t_max)
        u, v = upper(u+step*uh), upper(v+step*vh)
        F, df = advance(F, df, sf, Y, ry)
        Y, dy = advance(Y, dy, -sy, g, err_g)
        X, dx = advance(X, dx, step, x, err_x)
        Z, dz = advance(Z, dz, step, z, err_z)
        T, dt = advance(T, dt, step, t, err_t)

    assert Y.re+dy < -Q(".08")
    return maxima, Y, dy


def decimal(x, digits=7):
    scale = 10**digits
    units = int(upper(x, scale)*scale)
    sign = "-" if units < 0 else ""
    return f"{sign}{abs(units)//scale}.{abs(units)%scale:0{digits}d}"


if __name__ == "__main__":
    verify_kernels()
    print("p_left,p_right,Y_bound,x_bound,z_bound,t_bound,U_tail,V_tail,"
          "psi_prime_bound,center_re,center_im,radius,real_upper")
    for index in range(16):
        maxima, center, radius = enclose(index)
        print(",".join(map(decimal, [Q(index, 16), Q(index+1, 16), *maxima,
                                   center.re, center.im, radius, center.re+radius])))
