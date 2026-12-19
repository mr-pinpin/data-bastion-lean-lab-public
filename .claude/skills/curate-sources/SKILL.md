---
name: curate-sources
description: Add or revise a source or literature note in the lab's versioned wiki. Use when citing related work, checking whether an idea is new, or doing a curation pass over the bibliography.
---

# Curate sources

## Rules

- **Primary sources only**: the paper, the specification, the project's own
  documentation. A blog post about a paper is a pointer, not a source.
- **Read what you cite.** Each note says which sections you read. If you
  read only the abstract, the note says "abstract only".
- **One note per source**: what it establishes, under which assumptions,
  what it does not cover, and what it means for a statement here. Keep
  their numbers as their observations. They are not results of this lab.
- **Novelty is a hypothesis.** Before a manuscript calls anything new, a
  note must record the closest prior work found and what differs. "We found
  nothing" names the searches that were run.
- **Borrow method, not text.** Other projects' layouts and review habits may
  inspire ours. Copy no code, no proof and no claim.
- Record recurring updates in `wiki/fuentes.md`. Update
  `manuscript/source/refs.bib` only for a newly reviewed edition, with
  stable keys and links to the primary sources.

## A curation pass

Done by an agent with judgment, when asked. For each note: does the link
still resolve, does a newer version exist, does any statement in the
inventory now rely on it, is anything marked "abstract only" still unread.
Record the date and what changed. Say in your report which of this was
checked by a script and which by reading. Unless `README.md` names a
scheduled job, nothing here runs by itself, and you must not write that it
does.
