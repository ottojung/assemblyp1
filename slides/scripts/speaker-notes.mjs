import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { parseSync } from '@slidev/parser'
import MarkdownExit from 'markdown-exit'

export function loadBiologistsNotes(source = fileURLToPath(new URL('../biologists.md', import.meta.url))) {
  const { slides } = parseSync(readFileSync(source, 'utf8'), source)
  const markdown = MarkdownExit({ html: true })
  return slides.map(({ note }, index) => {
    if (!note?.trim()) throw new Error(`Biologists slide ${index + 1} has no source speaker note`)
    return markdown.render(note.replace(/\[click(?::\d+)?\]/gi, ''))
  })
}
