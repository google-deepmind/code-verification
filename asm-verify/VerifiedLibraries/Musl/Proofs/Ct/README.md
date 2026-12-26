# `VerifiedLibraries/Musl/Proofs/Ct`: Constant-Time Musl/Zig Memory Operations (Experimental)

> [!WARNING]
> **Experimental:** Constant-time specifications ([`Specs/Dsl/Ct.lean`](../../../../Specs/Dsl/Ct.lean)) and constant-time runtime proofs (`VerifiedLibraries/Musl/Proofs/Ct/`) are **experimental** and under active review; interfaces and leakage contracts may change without notice.

Position-independent strict-`FEAT_DIT` (`ReachesEffAt` / `ctTraceOwn` / `ctCodeCtx`) constant-time contracts, deterministic trace deltas, PC-bound/alignment lemmas, and zero-relocation `CodeAtomLoaded` transport bridges for musl/Zig AArch64 `memset`, `memcpy`, and `memmove`, re-exported by [`Top.lean`](Top.lean).
