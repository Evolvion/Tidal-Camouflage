// All amplitudes in main-data.js are natural logarithms. Work in logs until
// the last exponentiation so even the ell=640 contrast remains visible.
(() => {
  'use strict';
  const byId = id => document.getElementById(id);
  const model = window.tidalModels;
  if (!model) {
    byId('data-error').hidden = false;
    return;
  }
  const { surface, edge, measurements, core } = model;
  const degree = byId('degree'), noise = byId('noise'), trial = byId('trial');
  const star = byId('star'), plot = byId('profile'), boundary = byId('boundary');
  const center = star.width / 2, radius = 0.44 * star.width;
  const amber = '#ffc783', mint = '#c6f4e3', ink = '#112d38';
  let profile = 0, coreDegree = '2';

  function mark(group, value) {
    for (const button of document.querySelectorAll('[data-' + group + ']')) {
      button.setAttribute('aria-pressed', String(button.dataset[group] === String(value)));
    }
  }

  function buttons(group, apply) {
    for (const button of document.querySelectorAll('[data-' + group + ']')) {
      button.addEventListener('click', () => apply(button.dataset[group]));
    }
  }

  const rate = ell => 2 * Math.sqrt((ell - 1) * (ell + 2));

  // Equation (1), with the model difference at the center of the error bar.
  function lower(row, shape, error) {
    if (error === 1) return 0;
    const tau = rate(row[0]);
    return surface * Math.exp((row[2 + shape] - row[1] + Math.log1p(-error)) / tau);
  }

  function scientific(logValue) {
    const exponent = Math.floor(logValue / Math.LN10);
    const mantissa = Math.exp(logValue - exponent * Math.LN10);
    return mantissa.toFixed(2) + ' × 10<sup>' + String(exponent).replace('-', '−') + '</sup>';
  }

  // A schematic at the same isotropic scale as the radius test. Cache the
  // grain and contour lines so dragging only redraws the measurement marks.
  const disks = [];
  function disk(shape) {
    if (disks[shape]) return disks[shape];
    const layer = document.createElement('canvas');
    layer.width = layer.height = star.width;
    const ctx = layer.getContext('2d');
    ctx.translate(center, center);
    const gradient = ctx.createRadialGradient(0, 0, 0, 0, 0, radius);
    const r = edge / surface;
    const colors = [[0, '#fff8d5'], [.10, '#ffe4a5'], [.23, '#ffb46d'],
      [r - .001, '#e57339'], [r, '#93c8b3'], [.71, '#5eaaab'],
      [.95, '#26788b'], [1, '#1b6377']];
    if (shape === 1) colors[3][1] = colors[4][1];
    for (const [at, color] of colors) gradient.addColorStop(at, color);
    ctx.fillStyle = gradient;
    ctx.beginPath();
    ctx.arc(0, 0, radius, 0, Math.PI * 2);
    ctx.fill();
    const grain = ctx.getImageData(0, 0, layer.width, layer.height);
    let seed = 49;
    for (let i = 0; i < grain.data.length; i += 4) {
      if (!grain.data[i + 3]) continue;
      seed = Math.imul(1664525, seed) + 1013904223 >>> 0;
      const change = 25 * (seed / 4294967296 - .5);
      for (let j = 0; j < 3; j++) grain.data[i + j] += change;
    }
    ctx.putImageData(grain, 0, 0);
    for (let i = 1; i <= 12; i++) {
      ctx.beginPath();
      ctx.arc(0, 0, i * radius / 12, 0, Math.PI * 2);
      ctx.strokeStyle = i === 12 ? '#cce7e7' : 'rgba(7,51,60,.27)';
      ctx.lineWidth = i === 12 ? 2.5 : 1.4;
      ctx.stroke();
    }
    disks[shape] = layer;
    return layer;
  }

  function drawStar(bound) {
    const ctx = star.getContext('2d');
    ctx.clearRect(0, 0, star.width, star.height);
    ctx.drawImage(disk(profile), 0, 0);
    ctx.save();
    ctx.translate(center, center);
    const scale = radius / surface;
    function ring(r, color, width, dash = []) {
      ctx.setLineDash(dash);
      ctx.strokeStyle = color;
      ctx.lineWidth = width;
      ctx.beginPath();
      ctx.arc(0, 0, r * scale, 0, Math.PI * 2);
      ctx.stroke();
    }
    if (bound > 0) {
      ring(bound, ink, 10);
      ring(bound, amber, 4);
    }
    ring(edge, ink, 8, [15, 9]);
    ring(edge, mint, 4, [15, 9]);
    ctx.setLineDash([8, 8]);
    ctx.strokeStyle = ink;
    ctx.lineWidth = 3;
    ctx.beginPath();
    ctx.moveTo(0, 0);
    ctx.lineTo(radius, 0);
    ctx.stroke();
    ctx.setLineDash([]);
    ctx.fillStyle = ink;
    ctx.beginPath();
    ctx.arc(0, 0, 6, 0, Math.PI * 2);
    ctx.fill();
    ctx.fillStyle = amber;
    ctx.beginPath();
    ctx.arc(bound * scale, 0, 12, 0, Math.PI * 2);
    ctx.fill();
    ctx.stroke();
    ctx.rotate(-Math.PI / 3);
    ctx.translate(trial.valueAsNumber * scale, 0);
    ctx.rotate(Math.PI / 3 + Math.PI / 4);
    ctx.fillStyle = 'white';
    ctx.fillRect(-11, -11, 22, 22);
    ctx.strokeRect(-11, -11, 22, 22);
    ctx.restore();
    star.setAttribute('aria-label', 'Isotropic radii in mass units. Lower bound ' +
      bound.toFixed(6) + ', true edge ' + edge.toFixed(6) + ', test radius ' + trial.value + '.');
  }

  const x = ell => 66 + 240 * Math.log2(ell / 20) / 5;
  function drawCurve(error) {
    const values = measurements.map(row => lower(row, profile, error));
    const base = error === 1 ? 0 : values[0] < 1 ? .9 : 1;
    const y = value => 225 - (value - base) * 172 / (1.32 - base);
    const index = degree.valueAsNumber, ell = measurements[index][0];
    const cx = x(ell), cy = y(values[index]);
    const line = measurements.map(([l], i) => x(l) + ',' + y(values[i])).join(' ');
    const labels = [base, (base + edge) / 2, edge].map((v, i) => {
      const color = i === 2 ? mint : '#4d6c74';
      const label = i === 2 ? v.toFixed(3) : v.toFixed(2);
      return '<path d="M66 ' + y(v) + 'H306" stroke="' + color + '" stroke-dasharray="4 4"/>' +
        '<text x="55" y="' + (y(v) + 5) + '" text-anchor="end">' + label + '</text>';
    }).join('');
    const ticks = [20, 40, 80, 160, 320, 640].map(l =>
      '<text x="' + x(l) + '" y="248" text-anchor="middle" class="' +
      (l === 40 || l === 320 ? 'minor' : '') + '">' + l + '</text>').join('');
    byId('plot').innerHTML = `
      <text class="cap" x="66" y="32">L<tspan baseline-shift="sub" font-size="75%">ℓ</tspan> / M</text>
      ${labels}${ticks}
      <polygon points="66,225 ${line} 306,225" fill="url(#wash)"/>
      <polyline points="${line}" stroke="${amber}" stroke-width="3" fill="none" stroke-linejoin="round"/>
      <path d="M${cx} ${cy}V225" stroke="#d7e5e4" stroke-dasharray="3 4"/>
      <circle cx="${cx}" cy="${cy}" r="5.6" fill="${ink}" stroke="white" stroke-width="2.4"/>
      <text x="186" y="277" text-anchor="middle">Tidal degree ℓ</text>`;
    byId('curve-desc').textContent = 'Lower radius in mass units at degree ' + ell +
      ' is ' + values[index].toFixed(6) + '. The dashed line marks the true edge.';
  }

  function render() {
    const row = measurements[degree.valueAsNumber];
    const error = noise.valueAsNumber / 100;
    const bound = lower(row, profile, error);
    byId('degree-out').value = row[0];
    degree.setAttribute('aria-valuetext', 'Degree ' + row[0]);
    byId('noise-out').value = noise.value + '%';
    noise.setAttribute('aria-valuetext', noise.value + ' percent');
    byId('fraction').innerHTML = scientific(row[4 + profile]);
    byId('edge').textContent = edge.toFixed(6);
    byId('lower').textContent = bound.toFixed(6);
    byId('gap').textContent = ((1 - bound / edge) * 100).toFixed(2) + '%';
    byId('trial-out').value = trial.valueAsNumber.toFixed(2);
    const verdict = byId('verdict');
    const excluded = trial.valueAsNumber < bound;
    verdict.parentElement.dataset.state = excluded ? 'excluded' : 'open';
    verdict.innerHTML = bound === 0
      ? '<strong>No positive bound.</strong> The error bar includes zero.'
      : excluded
      ? '<strong>Ruled out.</strong> The stars must differ outside the proposed inner edge.'
      : '<strong>Inconclusive.</strong> This measurement alone cannot rule out the proposed layer.';
    mark('profile', profile);
    mark('degree', row[0]);
    drawStar(bound);
    drawCurve(error);
  }

  // At infinity both gaps vanish. Use the ratio of the leading asymptotic
  // coefficients from Eq. (16) instead of dividing two zeros.
  function compare(value) {
    mark('compare', value);
    const limit = value === 'limit';
    const row = measurements.find(([ell]) => ell === Number(value));
    const gaps = [0, 1].map(shape => limit ? 0 : 100 * (1 - lower(row, shape, 0) / edge));
    ['jump', 'taper'].forEach((name, i) => {
      byId(name + '-gap').textContent = limit ? '→ 0%' : gaps[i].toFixed(2) + '%';
      byId(name + '-bar').style.width = (gaps[i] * 5) + '%'; // A common 0–20% scale
    });
    byId('gap-ratio').textContent = limit ? '→ 2' : (gaps[1] / gaps[0]).toFixed(3);
    byId('resolution-note').textContent = limit
      ? 'Both gaps vanish. The taper has twice the leading error because its contrast starts one power of depth later.'
      : 'At degree ' + value + ', the two measurements give lower radii of ' +
        lower(row, 0, 0).toFixed(6) + ' M and ' + lower(row, 1, 0).toFixed(6) + ' M, respectively.';

    // Section 3 with A₀=1. The model supplies the extra slope hypothesis.
    // Keep this separate from the unconditional test in the simulator.
    const tau = limit ? Infinity : rate(row[0]);
    const prior = limit ? edge : lower(row, 0, 0) * (2 * tau) ** (1 / tau);
    const gap = 100 * (1 - prior / edge);
    byId('prior-gap').textContent = limit ? '→ 0%' : gap.toFixed(2) + '%';
    byId('prior-bar').style.width = gap * 5 + '%';
    byId('prior-note').textContent = limit
      ? 'With the extra assumption the jump gap shrinks faster. Both lower radii approach ' +
        edge.toFixed(6) + ' M.'
      : 'The extra assumption raises the jump bound from ' + lower(row, 0, 0).toFixed(6) +
        ' M to ' + prior.toFixed(6) + ' M.';
  }

  function showCore(value) {
    coreDegree = value;
    mark('core', value);
    const c = boundary.valueAsNumber;
    let effect = c;
    if (value !== 'limit') {
      // Equation (8). Divide the contrast with the clamped end by its
      // value at c=1, using U(c) = c U(1) + (1-c) U(0).
      const [, ratio, free] = core.find(([ell]) => ell === Number(value));
      effect = free * c * ratio / (1 - c + c * ratio);
    }
    byId('boundary-out').value = c.toFixed(2);
    byId('effect').textContent = effect.toFixed(5);
    const max = value === '2' ? 5 : 1.5;
    const u = v => 12 + 370 * v / max;
    const gauge = byId('gauge');
    gauge.innerHTML = `
      <rect x="12" y="24" width="370" height="9" rx="4" fill="#e1ebe8"/>
      <rect x="12" y="24" width="${u(1)-12}" height="9" rx="4" fill="#a5d6cd"/>
      <path d="M${u(c)} 8V43" stroke="#ac451f" stroke-width="2.5"/>
      <circle cx="${u(effect)}" cy="28.5" r="7" stroke="white" stroke-width="2" fill="#006e74"/>
      <text x="12" y="63" text-anchor="middle">0</text>
      <text x="${u(1)}" y="63" text-anchor="middle">1</text>
      <text x="382" y="63" text-anchor="middle">${max}</text>`;
    gauge.setAttribute('aria-label', 'Scaled change ' + effect.toFixed(5) + ', limiting value ' + c.toFixed(2));
    byId('core-note').textContent = value === 'limit'
      ? 'At high degree, the scaled change approaches the selected value of c. The unscaled change stays small relative to the mantle’s response.'
      : 'The dot shows the result at degree ' + value + '. The marked line is its high-degree limit, ' +
        c.toFixed(2) + (effect > 1 ? '. Here the finite result exceeds one.' : '.');
  }

  // The graph and disk are optional shortcuts for the labeled sliders.
  function pick(element, apply) {
    function point(event) {
      const box = element.getBoundingClientRect();
      apply((event.clientX - box.left) / box.width, (event.clientY - box.top) / box.height);
      render();
    }
    element.addEventListener('pointerdown', event => {
      if (!event.isPrimary || event.button !== 0) return;
      element.setPointerCapture(event.pointerId);
      point(event);
    });
    element.addEventListener('pointermove', event => {
      if (element.hasPointerCapture(event.pointerId)) point(event);
    });
  }

  pick(star, (px, py) => {
    trial.value = (surface * Math.hypot(px - .5, py - .5) * star.width / radius).toFixed(2);
  });
  pick(plot, px => {
    const dist = i => Math.abs(x(measurements[i][0]) - px * 330);
    degree.value = measurements.reduce((best, _, i) => dist(i) < dist(best) ? i : best, 0);
  });
  buttons('degree', value => {
    degree.value = measurements.findIndex(([ell]) => ell === Number(value));
    render();
  });
  buttons('profile', value => { profile = Number(value); render(); });
  buttons('compare', compare);
  buttons('core', showCore);
  boundary.addEventListener('input', () => showCore(coreDegree));
  for (const control of [degree, noise, trial]) control.addEventListener('input', render);
  byId('reset').addEventListener('click', () => {
    profile = 0;
    for (const control of [degree, noise, trial]) control.value = control.defaultValue;
    render();
  });
  render();
  compare('20');
  showCore(coreDegree);
})();

/* Evolvion guide interface */
;(() => {
  if (typeof document === 'undefined' || !document.currentScript || document.getElementById('evg-assets')) return
  const css = document.createElement('link'), js = document.createElement('script')
  css.id = 'evg-assets'
  css.rel = 'stylesheet'
  css.href = 'guide/evolvion.css?v=4952b47223b1'
  js.src = 'guide/evolvion.js?v=4952b47223b1'
  document.head.append(css, js)
})()
/* End Evolvion guide interface */
