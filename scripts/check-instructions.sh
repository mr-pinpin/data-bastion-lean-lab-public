#!/bin/sh
# Read-only checks for required files and selected text patterns.
# Review actual workflow behavior separately. Run from the repository root.
#   sh scripts/check-instructions.sh
set -eu
fail=0
say() { printf '%s\n' "$*"; }
bad() { say "FAIL $*"; fail=1; }

for f in AGENTS.md CLAUDE.md docs/kernel-and-translation.md config/translation.json \
         .claude/agents/proof-author.md .claude/agents/proof-reviewer.md; do
  [ -s "$f" ] || bad "missing $f"
done

# Each skill: a SKILL.md whose name matches its directory, with a description.
n=0
for d in .claude/skills/*/; do
  name=$(basename "$d")
  f="$d/SKILL.md"
  if [ ! -s "$f" ]; then bad "skill $name has no SKILL.md"; continue; fi
  [ "$(sed -n 1p "$f")" = "---" ] || bad "skill $name: no front matter"
  grep -qx "name: $name" "$f" || bad "skill $name: name does not match its directory"
  grep -q '^description: .\{40,\}' "$f" || bad "skill $name: description missing or too short"
  grep -q "\`$name\`" AGENTS.md || bad "skill $name is not listed in AGENTS.md"
  n=$((n + 1))
done
[ "$n" -ge 1 ] || bad "no skills found"

# Check the reviewer profile text. This does not enforce file permissions.
tools=$(sed -n 's/^tools: //p' .claude/agents/proof-reviewer.md)
case "$tools" in *Edit*) bad "Edit appears in the reviewer tool list";; esac
grep -q 'only thing you create' .claude/agents/proof-reviewer.md ||
  bad "reviewer instruction phrase missing"
[ -n "$tools" ] || bad "the reviewer profile lists no tools"

# Flag an explicit empty service list when translation is enabled.
compact=$(tr -d ' \n\t' < config/translation.json)
case "$compact" in
  *'"enabled":false'*) state=off ;;
  *'"enabled":true'*) state=on
     case "$compact" in *'"approved_services":[]'*) bad "translation is on with no approved service";; esac ;;
  *) state=unknown; bad "config/translation.json has no enabled switch" ;;
esac

# Check workflow text for a fixed set of keywords.
w=0
if [ -d .github/workflows ]; then
  for f in .github/workflows/*; do
    [ -f "$f" ] || continue
    w=$((w + 1))
    if grep -n -i -E 'api[_-]?key|anthropic|openai|claude|gpt-|gemini|llm' "$f" >/dev/null; then
      bad "workflow $f matches a blocked keyword"
    fi
  done
fi

[ "$fail" = 0 ] || exit 1
say "PASS instructions: $n skills, 2 role profiles, translation $state, $w workflow file(s) passed keyword checks"
