# DyLean theorem library (`DyLeanLemmas/`)

Lemmas about [DyLean](https://github.com/BobDyLean/dylean) (`DY.*`) and Comparse (`Comparse.*`)
definitions, packaged as a standalone theorem-only library (`lean_lib DyLeanLemmas` in
`lakefile.lean`, rooted at `DyLeanLemmas.lean`) depending only on `dylean`.

## Background

Most of DyLean's operational API (such as `sendMessage`, `logEvent`, `appendEntry`,
`Trace.MessageSentAt`, the `attackerKnowledge` rules, and `Comparse.serialize`) is `public` without
`@[expose]`. Under Lean's module system, `import DY.Actions.Network` exposes `sendMessage` without
its definition, so `unfold`, `simp [sendMessage]`, `rfl`, and `sendMessage.eq_1` fail. Refinement
proofs reason directly about the operational semantics and need these unfoldings
(BobDyLean/dylean#10).

Following upstream's suggestion
([dylean#10 comment](https://github.com/BobDyLean/dylean/issues/10#issuecomment-6895566569)), this
library isolates `import all` to dedicated theorem modules:

- Only modules listed in `scripts/import_all_dylean_lemmas.txt` may `import all` `DY.*` or
  `Comparse.*` (`scripts/check_import_all.py`).
- Files import only `DY.*`, `Comparse.*`, or `DyLeanLemmas.*` and contain only `theorem`
  declarations, plus `unseal DY.Bytes in` before theorems in `DY/Bytes/`
  (`scripts/check_dylean_lemmas_syntax.py`).
- Downstream proofs use plain `import DyLeanLemmas.<module>`. Headline specification closures and
  `Symbolic/Theorems/` `public import` headers may not import `DyLeanLemmas` (`HEADLINE_FORBIDDEN`
  and `THEOREM_PUBLIC_FORBIDDEN` in `Symbolic/scripts/check_symbolic_deps.py`).

## Layout and naming

`DyLeanLemmas/<path>.lean` states lemmas for the corresponding `<path>` module (for example,
`DY/Trace/Basic.lean` covers `DY.Trace.Basic`) and `import all`s only that module.

Declarations live in DyLean's namespaces with the names and statements from BobDyLean/dylean#13
(such as `DY.Trace.length_eq_2`, `DY.Network.sendMessage_eq_1`, and
`DY.Concat.concat.attackerKnowledge_pred`). If `dylean` or a future `dylean-batteries` package
adopts a lemma, bumping the pin triggers a duplicate-declaration error so the local copy and its
`DyLeanLemmas` import can be removed without changing downstream proofs.

Two statements differ from dylean#13 because our pinned `dylean` indexes functor unions by `Fin n`
rather than an arbitrary ordered type: `DY.Bytes.PartialFunction.combine_eq` and
`DY.SubAttackerKnowledge.combine'_pred`.

## Changing the library

Changes under `DyLeanLemmas/` and new rows in `scripts/import_all_dylean_lemmas.txt` require
soundness review to keep `import all` scope minimal. Only add lemmas that cannot be proved from
DyLean's public API.
