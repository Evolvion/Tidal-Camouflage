"""Check the transfer pole and the reciprocal interface in Sections 3 and 4.

The constant-coefficient problem tests the ODE alone. The stellar examples
are in stellar.py and density.py. All three scripts use the standard library.
"""

from decimal import Decimal as D, localcontext
from fractions import Fraction as F


def mantle(order):
    """Solve X'' = nu^2 X - 2X' over depth 1 with target slope nu."""
    with localcontext() as ctx:
        # Resolving the determinant and the difference of the two slopes
        # consumes about 70 digits at the largest order in this test.
        ctx.prec = 180
        nu = D(order)
        h = (nu**2 + 1).sqrt()
        e = D(1).exp()
        s = (h.exp() - (-h).exp()) / 2
        c = (h.exp() + (-h).exp()) / 2
        # Transfer of (X, X'/nu), as in Eq. (7).
        a, b = (c + s/h)/e, nu*s/h/e
        lower, d = b, (c - s/h)/e
        det = a*d - b*lower
        assert abs(det*e*e - 1) < D('1e-95')
        clamped, pole = nu*d/b, -nu*a/b
        matched = nu*(lower - a)/(b - d)
        decaying = -nu*(lower + a)/(b + d)
        gap = nu - clamped
        assert matched < pole < decaying
        assert abs((pole - matched)*b**2*gap/(nu**2*det) - 1) < D('1e-85')
        assert D('1') < -nu - pole < D('1.1')

        def surface(k):
            return nu*(nu*lower + d*k)/(nu*a + b*k)

        for inner in (D(0), nu, -2*nu, nu**2, -nu**2):
            assert abs((nu - surface(inner))/gap - 1) < 30*nu*(-2*nu).exp()

        # Both limiting scales in Section 6 can hide the mantle exactly.
        upper, lower_response = nu**2 + matched, 1 - 1/matched
        assert upper > 0 and lower_response > 1
        for inner in (upper - nu**2, -1/(lower_response - 1)):
            assert abs(surface(inner) - nu) < D('1e-90')
        print(f'nu={order:2}  pole={pole:.9f}  pole - matched={pole-matched:.6E}'
              f'  target - clamped={gap:.8f}')


def interface(order):
    """Test the leading sign after cancellation of two quadratic terms."""
    nu = F(order)

    def effective(a, b, d):
        # The two core traces have response nu*[[2,1],[1,2]] + [[a,b],[b,d]].
        block = -nu**2 + 2*nu + a - (nu+b)**2/(2*nu+d)
        return -nu**2 - nu**4/block

    assert effective(0, 0, 0) == 3*nu**2/(2*nu-3)
    for perturbation in [(1, -2, 3), (-1, 2, -3), (0, 1, 1)]:
        k = effective(*perturbation)
        assert abs(k - F(3, 2)*nu) < 15
        assert 0 < nu/(nu+k) < 1

    # An allowed negative cubic can include a negative subleading linear term.
    k = -(1+nu**2)**2/nu
    assert k == -nu**3 - 2*nu - 1/nu
    assert -1/nu < nu/(nu+k) < 0

    # For S = [[nu,1],[1,nu]] the reflection matrix has diagonal
    # (nu^2+1)/(nu^2-1) and off-diagonal -2 nu/(nu^2-1).
    # Closing the second channel with Y gives k = -1/Y.
    q, w = (nu**2+1)/(nu**2-1), -2*nu/(nu**2-1)
    assert q*q - w*w == 1
    for response in (nu, nu**2/10, F(10)):
        r = (nu-response)/(nu+response)
        reflected = q + w*w*r/(1-q*r)
        assert nu*(1-reflected)/(1+reflected) == -1/response


if __name__ == '__main__':
    for order in (10, 20, 40, 80):
        mantle(order)
    for order in (32, 100, 1000, 10**6):
        interface(order)
    print('Transfer, endpoint cancellation, and rational interface checks passed.')
