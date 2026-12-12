import { readFileSync } from 'node:fs'
import { parseSync } from '@slidev/parser'
import MarkdownExit from 'markdown-exit'

export function loadBiologistsNotes() {
  const source = new URL('../biologists.md', import.meta.url)
  const { slides } = parseSync(readFileSync(source, 'utf8'), source.pathname)
  const markdown = MarkdownExit({ html: true })
  return slides.map(({ note }, index) => {
    if (!note?.trim()) throw new Error(`Biologists slide ${index + 1} has no source speaker note`)
    return markdown.render(note.replace(/\[click(?::\d+)?\]/gi, ''))
  })
}
