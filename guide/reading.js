// Progressive enhancement of a complete, static article. No remote dependencies.
;(() => {
  const get = (id) => document.getElementById(id)
  const data = JSON.parse(get('rg-guide-data').textContent)
  const article = get('rg-text')
  const title = get('paper-title').textContent.trim()
  const panel = get('rg-panel')
  const sheet = get('rg-sheet')
  const notebook = get('rg-notebook')
  const mail = get('rg-mail')
  const note = get('rg-note')
  const small = matchMedia('(max-width: 940px)')
  const key = 'evolvion.notes.v1.' + data.id
  const byId = new Map()
  const headings = new Map(data.headings.map((h) => [h.id, h]))
  const equations = new Map()
  const passages = []
  const notes = new Map()
  let selected,
    section,
    chapter,
    seq = 0,
    canSave = true
  const make = (name, text) => {
    const n = document.createElement(name)
    n.textContent = text
    return n
  }
  const link = (name, href) => {
    const a = make('a', name)
    a.href = href
    return a
  }
  // Heading and equation ids come from the article. Give unlabelled prose
  // a section-local index so a note can point at exactly one paragraph.
  for (const node of article.querySelectorAll('[data-page]')) {
    if (headings.has(node.id)) {
      section = headings.get(node.id)
      if (section.level === 2) chapter = section
      seq = 0
    }
    if (!node.id) node.id = 'passage-' + section.id + '-' + ++seq
    const num = node.querySelector(':scope > .eq-number, :scope > .num')?.textContent.trim()
    const label = num ? 'Equation ' + num : section.number ? '§ ' + section.number : section.title
    const p = { node, id: node.id, page: node.dataset.page, section, chapter, label, index: passages.length }
    byId.set(node.id, p)
    passages.push(p)
    if (num) equations.set(num.replace(/[()\s]/g, ''), p)
    // Only headings enter the tab order. Previous and Next reach any passage.
    if (headings.has(node.id)) {
      const b = make('button', '')
      b.type = 'button'
      b.className = 'rg-comment'
      b.setAttribute('aria-label', 'Reading guide for ' + section.title)
      b.append(get('rg-open').querySelector('svg').cloneNode(true))
      node.append(b)
    }
  }
  const readingLink = (p) => data.canonical + '#' + encodeURIComponent(p.id)
  const caption = (p) => p.label + ' · p. ' + p.page
  function saveStatus() {
    get('rg-save').textContent = canSave
      ? notes.has(selected.id)
        ? 'Saved in this browser'
        : 'Visible only in this browser'
      : 'Storage unavailable. Export notes before leaving.'
    get('rg-count').textContent = notes.size
    for (const b of document.querySelectorAll('.rg-export')) b.disabled = !notes.size
  }
  try {
    const saved = JSON.parse(localStorage.getItem(key) || '{}')
    for (const [id, value] of Object.entries(saved)) {
      if (byId.has(id) && typeof value === 'string' && value.trim()) {
        notes.set(id, value)
        byId.get(id).node.classList.add('rg-noted')
      }
    }
  } catch {
    canSave = false
  }
  note.addEventListener('input', () => {
    if (note.value.trim()) notes.set(selected.id, note.value)
    else notes.delete(selected.id)
    selected.node.classList.toggle('rg-noted', notes.has(selected.id))
    try {
      if (canSave) {
        if (notes.size) localStorage.setItem(key, JSON.stringify(Object.fromEntries(notes)))
        else localStorage.removeItem(key)
      }
    } catch {
      canSave = false
    }
    saveStatus()
  })
  let timer
  function announce(message) {
    clearTimeout(timer)
    const toast = get('rg-toast')
    toast.hidden = false
    toast.textContent = message
    timer = setTimeout(() => {
      toast.hidden = true
    }, 3800)
  }
  function show(p, highlight = true) {
    if (!p) return
    selected?.node.classList.remove('rg-active')
    selected = p
    if (highlight) p.node.classList.add('rg-active')
    const info = data.notes[p.section.id] || data.notes[p.chapter.id]
    const where = get('rg-where')
    where.textContent = caption(p)
    where.href = '#' + p.id
    where.title = p.section.title
    get('rg-prev').disabled = p.index === 0
    get('rg-next').disabled = p.index === passages.length - 1
    get('rg-question').textContent = info.title
    get('rg-note-text').textContent = info.note
    const links = get('rg-related')
    links.replaceChildren()
    if (info.proof) links.append(link(info.proofLabel + ' →', info.proof))
    else links.append(link('Explore the example →', data.primary + '#eg-example'))
    const pdf = link('PDF page ' + p.page + ' ↗', data.pdf + '#page=' + p.page)
    pdf.target = '_blank'
    pdf.rel = 'noopener'
    links.append(pdf)
    note.value = notes.get(p.id) || ''
    saveStatus()
    panel.scrollTop = 0
    sheet.scrollTop = 0
  }
  function openPanel() {
    if (small.matches) {
      if (!sheet.open) {
        sheet.append(panel)
        sheet.showModal()
      }
    } else get('rg-where').focus({ preventScroll: true })
  }
  sheet.addEventListener('close', () => get('rg-side').append(panel))
  small.addEventListener('change', () => {
    if (sheet.open && !small.matches) sheet.close()
  })
  get('rg-hide').onclick = () => sheet.close()
  get('rg-open').onclick = openPanel
  get('rg-where').onclick = () => {
    if (sheet.open) sheet.close()
  }
  function go(p, open = false) {
    show(p)
    if (location.hash !== '#' + p.id) location.hash = p.id
    else p.node.scrollIntoView({ block: 'start' })
    if (open) openPanel()
  }
  // Changing location.hash moves the browser's focus to the page behind
  // a modal. Step through passages without losing the navigation buttons.
  function step(direction, button) {
    const p = passages[selected.index + direction]
    if (!p) return
    show(p)
    try {
      history.pushState(history.state, '', '#' + encodeURIComponent(p.id))
    } catch {
      location.hash = p.id
    }
    p.node.scrollIntoView({ block: 'start' })
    const focus = button.disabled ? get(direction === 1 ? 'rg-prev' : 'rg-next') : button
    focus.focus({ preventScroll: true })
  }
  get('rg-prev').onclick = (e) => step(-1, e.currentTarget)
  get('rg-next').onclick = (e) => step(1, e.currentTarget)
  article.addEventListener('click', (e) => {
    if (e.target.closest('a,summary, input, textarea, select')) return
    const via = e.target.closest('button.rg-comment')
    if (!via && !window.getSelection().isCollapsed) return
    const node = e.target.closest('[data-page]')
    if (!node) return
    show(byId.get(node.id))
    if (via || small.matches) openPanel()
  })
  function follow() {
    let el
    try {
      el = get(decodeURIComponent(location.hash.slice(1)))
    } catch {
      return
    }
    if (!el || !article.contains(el)) return
    // At a page break inside a multi-page theorem the marker may precede
    // a displayed equation. Prefer its own page over the enclosing claim.
    const target =
      el.matches('.rg-page') && el.nextElementSibling?.dataset.page === el.id.slice(1)
        ? el.nextElementSibling
        : el.closest('[data-page]') || el.nextElementSibling
    show(byId.get(target?.id))
  }
  addEventListener('hashchange', follow)
  const jump = get('rg-jump')
  jump.onchange = () => go(byId.get(jump.value))
  const eq = get('rg-eq')
  const numbers = [...equations.keys()]
  eq.placeholder = numbers[0] || ''
  eq.title = 'Enter an equation number such as ' + numbers[0]
  eq.oninput = () => eq.removeAttribute('aria-invalid')
  get('rg-find').onsubmit = (e) => {
    e.preventDefault()
    const n = eq.value
      .trim()
      .replace(/^\(([^()]*)\)$/, '$1')
      .trim()
    const dest = equations.get(n)
    if (!dest) {
      eq.setAttribute('aria-invalid', 'true')
      announce('Equation not found. Try ' + numbers[0] + ' to ' + numbers.at(-1) + '.')
      eq.focus()
      return
    }
    eq.removeAttribute('aria-invalid')
    go(dest)
  }
  const links = [...document.querySelectorAll('.rg-contents a')]
  const marks = data.headings.map((h) => byId.get(h.id))
  const progress = get('rg-progress')
  let pending = false,
    current
  function updateScroll() {
    pending = false
    let l = 0,
      r = marks.length
    const edge = document.querySelector('.rg-tools').offsetHeight + 68
    while (l < r) {
      const m = (l + r) >> 1
      if (marks[m].node.getBoundingClientRect().top <= edge) l = m + 1
      else r = m
    }
    const p = marks[Math.max(l - 1, 0)]
    const distance = document.documentElement.scrollHeight - innerHeight
    progress.style.transform = 'scaleX(' + Math.min(1, Math.max(0, scrollY / Math.max(1, distance))) + ')'
    if (current === p) return
    current = p
    jump.value = p.id
    for (const a of links) {
      if (a.hash === '#' + p.chapter.id) {
        a.setAttribute('aria-current', 'location')
        const rail = a.parentElement
        if (
          rail.clientHeight &&
          (a.offsetTop < rail.scrollTop || a.offsetTop + a.offsetHeight > rail.scrollTop + rail.clientHeight)
        )
          rail.scrollTop = Math.max(0, a.offsetTop - rail.clientHeight / 3)
      } else a.removeAttribute('aria-current')
    }
    if (!sheet.open && !note.matches(':focus') && !mail.open && !notebook.open) {
      const bounds = selected.node.getBoundingClientRect()
      if (bounds.bottom < edge - 65 || bounds.top > innerHeight) show(p, false)
    }
  }
  function measure() {
    if (!pending) {
      pending = true
      requestAnimationFrame(updateScroll)
    }
  }
  // Let the browser settle the initial fragment after fonts and equations
  // reflow. An earlier scroll event can replace a bookmarked passage with
  // the section heading that briefly occupied the same screen position.
  function trackPosition() {
    document.fonts.ready.then(() =>
      requestAnimationFrame(() => {
        addEventListener('scroll', measure, { passive: true })
        addEventListener('resize', measure)
        measure()
      }),
    )
  }
  function annotated() {
    return passages.filter((p) => notes.has(p.id))
  }
  get('rg-all').onclick = () => {
    const entries = get('rg-entries')
    entries.replaceChildren()
    if (!notes.size) entries.append(make('p', 'Select a passage and write in the private note box to start.'))
    for (const p of annotated()) {
      const a = link(caption(p), '#' + p.id)
      a.onclick = (e) => {
        e.preventDefault()
        notebook.close()
        go(p, true)
      }
      entries.append(a, make('p', notes.get(p.id)))
    }
    notebook.showModal()
  }
  for (const btn of document.querySelectorAll('.rg-dismiss'))
    btn.onclick = () => btn.closest('dialog').close()
  for (const btn of document.querySelectorAll('.rg-export'))
    btn.onclick = () => {
      const lines = ['# ' + title, '']
      for (const p of annotated())
        lines.push('## [' + caption(p) + '](' + readingLink(p) + ')', '', notes.get(p.id), '')
      const url = URL.createObjectURL(new Blob([lines.join('\n')], { type: 'text/markdown;charset=utf-8' }))
      const a = link('Download', url)
      a.download = data.id + '-notes.md'
      document.body.append(a)
      a.click()
      a.remove()
      setTimeout(() => URL.revokeObjectURL(url), 20000)
    }
  async function copy(value, success) {
    try {
      await navigator.clipboard.writeText(value)
      success()
    } catch {
      const dialog = make('dialog', '')
      dialog.id = 'rg-manual'
      dialog.setAttribute('aria-label', 'Copy manually')
      const box = make('textarea', '')
      box.setAttribute('aria-label', 'Text to copy')
      box.readOnly = true
      box.value = value
      box.rows = 6
      const close = make('button', 'Close')
      close.onclick = () => dialog.close()
      dialog.onclose = () => dialog.remove()
      dialog.append(make('p', 'Select and copy this text.'), box, close)
      document.body.append(dialog)
      dialog.showModal()
      box.select()
    }
  }
  get('rg-copy').onclick = () =>
    copy(readingLink(selected), () => {
      const b = get('rg-copy')
      b.textContent = 'Link copied'
      setTimeout(() => (b.textContent = 'Copy link'), 2200)
    })
  // A note is private by default. Only an explicit insert includes it
  // in the message draft. The reader never submits correspondence.
  const message = get('rg-message')
  const insert = get('rg-insert')
  const send = get('rg-send')
  const status = get('rg-mail-status')
  const drafts = new Map()
  const subject = () => title + ' · ' + caption(selected)
  const draft = () =>
    message.value.trim() + '\n\n' + get('rg-context').textContent + '\n' + readingLink(selected)
  function edit() {
    drafts.set(selected.id, message.value)
    const href =
      'mailto:' +
      get('rg-email').textContent +
      '?subject=' +
      encodeURIComponent(subject()) +
      '&body=' +
      encodeURIComponent(draft())
    const long = href.length > 1900
    const ready = !!message.value.trim() && !long
    send.setAttribute('aria-disabled', String(!ready))
    if (ready) send.href = href
    else send.removeAttribute('href')
    get('rg-copy-draft').disabled = !message.value.trim()
    status.textContent = long ? 'For a long comment, copy the email and paste it into your email app.' : ''
  }
  message.oninput = edit
  get('rg-compose').onclick = () => {
    get('rg-context').textContent = title + ' · ' + caption(selected)
    message.value = drafts.get(selected.id) || ''
    insert.disabled = !notes.has(selected.id)
    edit()
    mail.showModal()
    message.focus()
  }
  insert.onclick = () => {
    message.setRangeText(notes.get(selected.id), message.selectionStart, message.selectionEnd, 'end')
    message.focus()
    edit()
  }
  get('rg-copy-draft').onclick = () =>
    copy(
      'To: ' + get('rg-email').textContent + '\nSubject: ' + subject() + '\n\n' + draft(),
      () => (status.textContent = 'Email copied.'),
    )
  for (const el of document.querySelectorAll('.rg-tools, .rg-step, #rg-private, #rg-open')) el.hidden = false
  show(passages[0], false)
  follow()
  if (document.readyState === 'complete') trackPosition()
  else addEventListener('load', trackPosition, { once: true })
})()
