"""Reproduce the buried density change in Section 5 with M=1 and R=4.

Use u=r/R, f=density/e0, e0=3M/(4 pi R^3), and p=pressure/e0. Each
profile returns f and m/M. The two stars have the same fluid outside
u=1/2. Their densities are nonincreasing, with uniform balls inside 1/4.
In the taper test only the first star changes. No stability claim is made.

Integrate TOV inward on each smooth interval, then propagate the regular
tidal data outward. An inward adjoint across the common mantle gives the
difference without subtracting nearly equal Love numbers. All numerical
results are floating-point estimates, not rigorous error enclosures.
"""

from dataclasses import dataclass
from math import exp, expm1, fsum, inf, isclose, log, log1p, sqrt, tanh

from stellar import R, ROOT, S_R, X_R, exterior, scaled_width

INNER, JOIN = 0.25, 0.5


def mantle(u):
    return 8/9, (1 + 8*u**3)/9


def jump(u):
    return 16/9, 16*u**3/9


def dense(u):
    return 12/9, (1 + 24*u**3)/18


def linear(u):
    """First star with a linear contrast that vanishes at the common edge."""
    f, m = dense(u)
    # Subtract the excess mass between u and JOIN, keeping m(JOIN) fixed.
    excess = JOIN*(JOIN**3 - u**3) - 0.75*(JOIN**4 - u**4)
    return f + (16/9)*(JOIN-u), m - (16/9)*excess


def coefficients(profile, u, p):
    """Equations (4) and (5). Return f, h, v and K/2."""
    f, m = profile(u)
    h = sqrt(1 - 2*m/(R*u))
    v = (m/(R*u) + 3*u*u*p/R) / h
    return f, h, v, 1.5*(h + v) - 3*u*u*(f + 3*p)/(R*v)


@dataclass
class Shell:
    du: float
    # Inward grid at half steps. Each entry is (|d log s/du|, K/2).
    grid: list
    pressure: float
    depth: float


def inward(profile, start, end, p, steps):
    """RK4 for pressure, Simpson quadrature for the isotropic depth."""
    def dp(u, value):
        f, h, v, _ = coefficients(profile, u, value)
        return (f + value)*v/(u*h)

    du = (start-end)/steps
    half = du/2
    grid = []
    for i in range(2*steps+1):
        u = start - i*half
        _, h, _, b = coefficients(profile, u, p)
        grid.append((1/(u*h), b))
        if i == 2*steps:
            break
        k1 = dp(u, p)
        k2 = dp(u-half/2, p+half*k1/2)
        k3 = dp(u-half/2, p+half*k2/2)
        k4 = dp(u-half, p+half*k3)
        p += half*(k1 + 2*k2 + 2*k3 + k4)/6
    depth = du/6 * fsum(grid[i][0]+4*grid[i+1][0]+grid[i+2][0]
                        for i in range(0, 2*steps, 2))
    return Shell(du, grid, p, depth)


# The edge is inside a nonuniform star. Only the vacuum functions and
# the surface radius are shared with the uniform-mantle test in stellar.py.
outer = inward(mantle, 1, JOIN, 0.0, 1024)
S_B = S_R*exp(-outer.depth)
_, H_B, V_B, _ = coefficients(mantle, JOIN, outer.pressure)
WEIGHT = 3*JOIN**2 / (R*V_B)
G = WEIGHT * (4/9)
G_LINEAR = WEIGHT * (16/9)*JOIN*H_B


def central_ball(profile, pressure):
    """Match the uniform central ball to the pressure at INNER.

    The constant (f+3p)/[(f+p)h] fixes the finite central pressure.
    """
    f = profile(INNER)[1]/INNER**3
    h = sqrt(1 - 2*f*INNER**2/R)
    c = (f + 3*pressure)/((f + pressure)*h)
    assert 1 < c < 3 and f >= profile(INNER)[0]
    return f, c, f*(c-1)/(3-c)


def reflect(nu, grid, step, value):
    """Propagate (nu-y)/(nu+y) outward, reversing the stored inward grid."""
    def rhs(i, r):
        weight, half_k = grid[i]
        return -weight*(2*nu*r + half_k*(1 - r*r))

    for i in range(len(grid)-1, 0, -2):
        k1 = rhs(i, value)
        k2 = rhs(i-1, value+step*k1/2)
        k3 = rhs(i-1, value+step*k2/2)
        k4 = rhs(i-2, value+step*k3)
        value += step*(k1 + 2*k2 + 2*k3 + k4)/6
    return value


def inner_data(ell, nu, profile, shell, steps):
    """Bracket regular inner data between the clamped and free endpoints.

    For small degrees extend the bracket to u=INNER exp(-8) in the
    central ball. There h and p are explicit and K/2=3(v-h)/2.
    At ell >= 20 starting at INNER already resolves the displayed digits.
    """
    f, c, _ = central_ball(profile, shell.pressure)
    lo, hi = -1.0, 1.0
    if ell < 20:
        dt = 1/steps
        ball = []
        for i in range(16*steps + 1):
            u = INNER*exp(-i*dt/2)
            h = sqrt(1 - 2*f*u*u/R)
            p = f*(c*h-1)/(3-c*h)
            v = u*u*(f + 3*p)/(R*h)
            ball.append((1/h, 1.5*(v-h)))
        lo, hi = (reflect(nu, ball, dt, r) for r in (lo, hi))
    return tuple(reflect(nu, shell.grid, shell.du, r) for r in (lo, hi))


def matching(nu, y_q, shell):
    """Positive matching row of Section 3, with the common growth removed."""
    def rhs(i, a, b):
        weight, half_k = shell.grid[i]
        d = nu*(b-a)
        return weight*(d-half_k*a), weight*(-d+half_k*b)

    a, b = -y_q/nu, 1.0
    du = shell.du
    for i in range(0, len(shell.grid)-1, 2):
        u, v = rhs(i, a, b)
        p, q = rhs(i+1, a+du*u/2, b+du*v/2)
        r, s = rhs(i+1, a+du*p/2, b+du*q/2)
        t, w = rhs(i+2, a+du*r, b+du*s)
        a += du*(u + 2*p + 2*r + t)/6
        b += du*(v + 2*q + 2*s + w)/6
    return a, b


def horizon_slope(ell):
    """X is proportional to (x^2-1)^2 C_{ell-2}^{5/2}(x) in vacuum.

    Recur on C_{k-1}/C_k at the surface to avoid large powers.
    """
    ratio = 0.0
    for k in range(1, ell-1):
        ratio = k/((2*k+3)*X_R - (k+3)*ratio)
    return (ell+2)*(X_R-ratio)/ROOT


@dataclass
class Observation:
    log_signal: float
    log_upper: float
    log_relative: float
    slope_log: float
    efficiency: float


def observations(ell, steps):
    """Return both contrasts in the same mantle. All logs are natural."""
    nu = sqrt((ell-1)*(ell+2))
    common = inward(mantle, 1, JOIN, 0.0, steps)
    q, y_q = exterior(ell)
    y_h = horizon_slope(ell)
    a, b = matching(nu, y_q, common)
    factor = (2*ell+1)/(2*nu*ROOT*q*q)
    log_surface = (2*ell+1)*log(S_R)
    log_scale = log_surface - 2*nu*common.depth
    log_width = log(scaled_width(ell))

    def inner(profile):
        region = inward(profile, JOIN, INNER, common.pressure, steps)
        return inner_data(ell, nu, profile, region, steps)

    def difference(r1, r2):
        # Eq. (8), using c=(1+r)/2 and U(c)=a c+b(1-c) up to scale.
        d1 = (a*(1+r1) + b*(1-r1))/2
        d2 = (a*(1+r2) + b*(1-r2))/2
        return log(factor*(r1-r2)/(2*d1*d2))

    low2, high2 = inner(dense)

    def observe(profile):
        low1, high1 = inner(profile)
        delta = difference(low1, high2)
        upper = difference(high1, low2)
        # Compute K_1/W separately. Both slopes are O(ell) at the surface.
        r = reflect(nu, common.grid, common.du, low1)
        y = nu*(1-r)/(1+r)
        ratio = (-y_q)*(y_h-y)/((y_h-y_q)*(y-y_q))
        assert 0 < ratio < 1 and abs(upper-delta) < 1e-8
        log_relative = delta - 2*nu*common.depth - log_width - log(ratio)
        slope_log = (log1p(-high2) - log1p(high2)) - (log1p(-low1) - log1p(low1))
        efficiency = exp(delta-log_width)/tanh(abs(slope_log)/4)
        return Observation(log_scale+delta, log_scale+upper, log_relative,
                           slope_log, efficiency)

    return {f: observe(f) for f in (jump, linear)}


def lower_radius(ell, log_abs_data, log_error=-inf):
    """Equation (1) with M=1 and the exterior of the R=4M example.

    Log inputs keep the calculation finite beyond float range. The default
    log error means zero absolute error. Use expm1 near the noise floor.
    """
    if log_abs_data <= log_error:
        return 0.0
    log_signal = log_abs_data + log(-expm1(log_error - log_abs_data))
    log_width = (2*ell+1)*log(S_R) + log(scaled_width(ell))
    rate = 2*sqrt((ell-1)*(ell+2))
    return S_R*exp((log_signal-log_width)/rate)


def check():
    """Check mass matching, finite radii, noise, and the two resolution laws."""
    assert mantle(1)[1] == 1
    for f, center in ((jump, 16/9), (dense, 44/9), (linear, 33/9)):
        assert isclose(f(JOIN)[1], mantle(JOIN)[1], abs_tol=1e-15)
        assert center >= f(INNER)[0] >= f(JOIN)[0] >= mantle(JOIN)[0]
        shell = inward(f, JOIN, INNER, outer.pressure, 1024)
        rho, _, pc = central_ball(f, shell.pressure)
        assert isclose(rho, center, abs_tol=1e-15)
        print(f"{f.__name__}: central density {rho:.9f}, central pressure {pc:.9f}")
    print(f"Edge s_*/M = {S_B:.9f}")
    print("ell  |D|/K1     L/M          L(1)/M       jump coeff.  log offset   D/tanh bound")
    errors = {jump: inf, linear: inf}
    last = 0.0
    worst_mesh = 0.0
    for ell in (2, 3, 4, 10, 20, 40, 80, 160, 320, 640):
        tau = 2*sqrt((ell-1)*(ell+2))
        steps = max(512, 16*ell)
        fine, coarse = observations(ell, steps), observations(ell, steps//2)
        for profile in (jump, linear):
            obs = fine[profile]
            signal = obs.log_signal
            mesh = abs(signal-coarse[profile].log_signal)
            worst_mesh = max(worst_mesh, mesh)
            assert mesh < 1e-6 and abs(obs.log_relative-coarse[profile].log_relative) < 1e-6
            bound = lower_radius(ell, signal)
            assert 0 < bound <= lower_radius(ell, obs.log_upper) < S_B
            assert lower_radius(ell, signal, signal) == lower_radius(ell, signal, signal+1) == 0
            assert 0 < obs.efficiency <= 1
            # A=1 is a hypothesis on the inner slopes. Check it *only* for
            # the sampled models. It is not inferred from the measured data.
            assert abs(obs.slope_log)*tau/2 <= 1
            prior = bound*(2*tau)**(1/tau)
            assert bound < prior <= S_B
            if profile == jump:
                amp = 2*tau*exp(signal-(2*ell+1)*log(S_B))
                offset = tau*log(S_B/bound)-log(tau)
                print(f"{ell:3}  10^{obs.log_relative/log(10):7.3f}  {bound:.9f}  {prior:.9f}  "
                      f"{amp:.9f}  {offset:.9f}  {obs.efficiency:.7f}")
                if ell in (2, 20):
                    relative = exp(obs.log_relative)
                    target = {2: 0.01391117108, 20: 2.6228342e-16}[ell]
                    assert isclose(relative, target, rel_tol=1e-7)
                    print(f"     Relative difference {relative:.9g}")
                assert last < bound
                last = bound
                if ell == 640:
                    assert abs(amp-G) < 0.005 and S_B-bound < 0.01
                    assert abs(tau*log(S_B/prior) + log(G)) < 0.002
            if ell < 20:
                continue
            beta, coefficient = (0, G) if profile == jump else (1, G_LINEAR)
            offset = tau*log(S_B/bound) - (1+beta)*log(tau)
            # A low reading and its error bar each use 1/tau of the signal.
            noisy = lower_radius(ell, signal + log1p(-1/tau), signal - log(tau))
            assert abs(tau*log(bound/noisy) + log1p(-2/tau)) < 1e-10
            error = max(abs(offset + log(coefficient/2)),
                        abs(offset + log(coefficient/2) - log1p(-2/tau)))
            assert error < errors[profile]
            errors[profile] = error
    assert max(errors.values()) < 0.002
    print(f"Jump and taper limits for log offsets: {-log(G/2):.9f}, {-log(G_LINEAR/2):.9f}")
    print(f"Maximum mesh change in log signal: {worst_mesh:.2e}")


if __name__ == "__main__":
    check()
