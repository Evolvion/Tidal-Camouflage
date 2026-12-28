"""Check the mass-normalized Love contrast for a uniform fluid mantle.

Use M=1, R=4, r_b=R/2 in the Schwarzschild interior solution. Neumann
and Dirichlet at r_b are test conditions on X. Only the mantle and vacuum
exterior are modeled. No difference of nearly equal Love numbers is taken.
"""
from math import atanh, exp, fsum, log, sqrt, tanh


R = 4.0
H_R = sqrt(1 - 2 / R)
H_B = sqrt(1 - 2 / R * 0.5**2)
# For uniform density the isotropic radius s is proportional to r/(1+h).
S_R = R * (1 + H_R)**2 / 4
DEPTH = log(2 * (1 + H_B) / (1 + H_R))
S_B = S_R * exp(-DEPTH)
X_R = R - 1
ROOT = sqrt(X_R**2 - 1)


def exterior(ell):
    """Return Qhat * s_R**(ell+1/2) and the slope of Qhat/w at R.

    The decaying mode with unit leading coefficient at infinity is
    Qhat = (1-x^-2) x^(-ell-1) sum_n c_n x^(-2n), x=r/M-1.
    Apply (x^2-1) d^2/dx^2 to the ordinary Legendre Q series to get the
    positive term recurrence below. The first moment gives the derivative.
    """
    terms = [1.0]
    n = 0
    # Beyond n >= ell/4 the ratio of successive terms is <= 1/3 at x=3.
    while 4*n < ell or terms[-1] > 1e-20 * max(terms):
        j = ell + 2*n + 3
        terms.append(terms[-1] * j*(j+1) / (2*(n+1)*(ell+j)*X_R**2))
        n += 1
    total = fsum(terms)
    mean = fsum(i*t for i, t in enumerate(terms)) / total
    scaled = (1 - X_R**-2) * total * (S_R/X_R)**(ell + 0.5) / sqrt(X_R)
    slope = 4*X_R/ROOT - ROOT * (ell + 3 + 2*mean) / X_R
    return scaled, slope


def transfer(nu, y_q, steps):
    """Propagate the exterior row against both mantle columns by RK4.

    With state (X,X'/nu), remove exp(integral (nu+K/2) dx) from the
    outward transfer T, giving det(T_scaled) = exp(-2 nu b). The row
    (-y_q/nu,1) T_scaled evolves in inward depth z by the transpose
    system. Both components stay positive and of order one.
    """
    def half_k(z):
        h = tanh(atanh(H_R) + z)
        v = (1 - h*h) / (3*H_R - h)
        return 1.5 * (v - h)

    def rhs(a, b, k):
        d = nu * (b - a)
        return d - k*a, -d + k*b

    a, b = -y_q/nu, 1.0
    dz = DEPTH / steps
    k = half_k(0)
    for i in range(steps):
        mid, end = half_k((i + 0.5)*dz), half_k((i + 1)*dz)
        u, v = rhs(a, b, k)
        p, q = rhs(a + dz*u/2, b + dz*v/2, mid)
        r, s = rhs(a + dz*p/2, b + dz*q/2, mid)
        t, w = rhs(a + dz*r, b + dz*s, end)
        a += dz * (u + 2*p + 2*r + t) / 6
        b += dz * (v + 2*q + 2*s + w) / 6
        k = end
    return a, b


def matching(ell, steps):
    """Return the two scaled matching denominators and exterior factor."""
    nu = sqrt((ell-1)*(ell+2))
    q, y_q = exterior(ell)
    a, b = transfer(nu, y_q, steps)
    # The normalized exterior Wronskian gives
    # (Phat/Qhat)(y_P-y_Q) = (2 ell + 1)/(sqrt(x^2-1) Qhat^2).
    # The difference of the two matching fractions contributes
    # det(T_scaled)/(nu*a*b) for the free and clamped pair.
    return a, b, (2*ell + 1)/(2*nu*ROOT*q*q)


def scaled_width(ell):
    """Return W_ell / (s_R/M)^(2 ell+1) using only the exterior.

    The Wronskian eliminates the growing mode. The stellar density,
    inner radius and matching matrix do not enter the calculation.
    """
    q, y_q = exterior(ell)
    assert q > 0 and y_q < 0
    return (2*ell + 1)/(2*ROOT*q*q*(-y_q))


def contrast(ell, steps):
    """Return (K_N - K_D)/s_b**(2 ell + 1), combining exponentials first."""
    nu = sqrt((ell-1)*(ell+2))
    a, b, factor = matching(ell, steps)
    return factor * exp((2*ell + 1 - 2*nu)*DEPTH) / (a*b)


if __name__ == "__main__":
    print(f"Uniform mantle R=4M, r_b=2M, b={DEPTH:.9f}, s_b/M={S_B:.9f}")
    print(" ell   (K_N-K_D)/(s_b/M)^(2ell+1)   upper bound   mesh change")
    previous = float("inf")
    for ell in (2, 3, 4, 10, 20, 40, 80, 160, 320, 640):
        steps = max(160, 8*ell)
        coarse = contrast(ell, steps)
        fine = contrast(ell, 2*steps)
        nu = sqrt((ell-1)*(ell+2))
        upper = scaled_width(ell)*exp((2*ell+1-2*nu)*DEPTH)
        assert 0 < fine <= upper
        change = abs(fine - coarse)
        print(f"{ell:4d}          {fine:14.10f}          {upper:11.8f}   {change:.2e}")
        assert change < 1e-8
        assert abs(fine - 1) < previous
        previous = abs(fine - 1)
    assert previous < 0.01
    print("Expected limit 1. Step changes measure mesh sensitivity only.")
