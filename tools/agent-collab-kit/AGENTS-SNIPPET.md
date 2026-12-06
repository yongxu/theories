## Multi-Agent Engineering Rules (Drop-in Snippet)

Copy this section into any project's `AGENTS.md` or `CLAUDE.md`:

```markdown
## Multi-Agent Collaboration Rules
1. **Work in an isolated worktree, never commit feature work directly on `main`.**
   Create one via APFS CoW (`worktree.py new <path> --branch <name>`) and load `.env.worktree` if running local servers/tests so ports and DB schemas never collide.
2. **Never edit shared hotspots unnecessarily; shard or auto-regenerate them.**
   Keep task claims/specs/routes sharded (one file per item) rather than appending to one global file. Lockfiles and generated artifacts refresh once during integration.
3. **Run fast Inner checks while iterating (`gate.py run --tier inner`), enqueue clean branches (`train.py enqueue`), and let the merge train run Seal checks (`train.py land --from-queue`).**
4. **Lossless Git hygiene only:**
   NEVER run `git prune`, `git gc --prune`, or `git clean`. Before resetting, discarding, or removing a worktree, save a salvage ref (`refs/salvage/...`).
5. **Respect machine headroom:**
   If disk is tight or swap is elevated, run heavy builds/tests through `gate.py hold -- ...` (one slot at a time) instead of launching parallel heavy jobs.
6. **Commit only your own scoped paths, clean up child dev servers when finished, and never push without explicit human authorization.**
```
