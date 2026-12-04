# Bug Injection: AGPL Rust Patches and Replayer Harness

This directory holds only the third-party / libsignal-linked artifacts of the bug-injection
framework ([`BugInjection/README.md`](../../../BugInjection/README.md)):

| Path | What | License |
|---|---|---|
| [`patches/historical/`](patches/historical/) | Reversed upstream `libsignal` fix commits (`v0.105.4.diff` ports, plus optional `upstream-<sha>.diff` snapshots where compact) for the two Cheval et al. (2026) bugs and the two CV2F★ (Blanchet et al., CCS '26) UKS bugs (`98794de745091d678d2d1e72988eda3903e73e90`, `81afdfe2fa581edf74b1f7bc4e477d938071b613`) | `libsignal`: `AGPL-3.0-only`, [`../LICENSE`](../LICENSE) |
| [`patches/synthetic/`](patches/synthetic/) | 17 forward Rust diffs against `libsignal v0.105.4` (and `libsignal-session` for `Bug16`–`Bug17`) | `libsignal`: `AGPL-3.0-only`, [`../LICENSE`](../LICENSE) |
| [`patches/natural/`](patches/natural/) | 46 spec-blind natural mutant diffs (40 ported to `v0.105.4`, 6 post-`v0.105.4` Tahini reference diffs) | `libsignal`: `AGPL-3.0-only`, [`../LICENSE`](../LICENSE) |
| [`harness/`](harness/) | Generic Rust witness replayer crate depending on `../../libsignal-session/vendor/libsignal` | Google, `Apache-2.0` |

All Google-authored manifests (`bugs.toml`), witness JSON inputs, Lean witnesses/non-vacuity/disproof
modules, and plain-language documentation live under top-level [`BugInjection/`](../../../BugInjection/README.md).
Nothing in this directory is part of any verified binary image or of `lake build`.
