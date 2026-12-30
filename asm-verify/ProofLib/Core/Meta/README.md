# `ProofLib/Core/Meta`: Standard-Library Lemma Reference

Standard `Init` lemmas directly available in every Lean 4 proof module with no extra imports or `open`:

| Category | Exact Lemma Names | Signature / Notes |
|---|---|---|
| Conditional (`ite` / `dite`) | `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right` | `(hc : c) → (ite c t e) = t`, `(hnc : ¬c) → (ite c t e) = e`, and dependent `dite` equivalents (use instead of deprecated `if_pos`/`if_neg`) |
| `Bool` equalities | `Bool.eq_false_of_ne_true`, `Bool.eq_true_of_ne_false`, `Bool.ne_false_of_eq_true` | `b ≠ true → b = false`, `b ≠ false → b = true`, `b = true → b ≠ false` |
| `List.Nodup` injectivity | `List.nodup_iff_eq_of_getElem_eq`, `List.Nodup.eq_of_getElem_eq`, `List.Nodup.getElem_inj`, `List.Nodup.getElem?_inj` | Index injectivity `xs[i] = xs[j] ↔ i = j` and `xs[i]? = xs[j]? ↔ i = j` for duplicate-free lists |
