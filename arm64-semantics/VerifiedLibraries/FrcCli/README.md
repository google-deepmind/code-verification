# `VerifiedLibraries.FrcCli`: Turnkey Bidirectional C Codec CLI Driver

`VerifiedLibraries.FrcCli` verifies a reusable static C CLI driver ([`Implementation/frc_cli.h`](Implementation/frc_cli.h), `libfrc_cli_runtime.a`) that implements the `Specs.Codec.CodecSpec` command-line protocol (`argv[1]` = `"decode"` or `"encode"`):

- Exit codes: `FRC_OK = 0`, `FRC_REJECT = 1` (codec rejection or OOM), `FRC_STDIN_TOO_LONG = 2` (`stdin.length > frc_max_in`), `FRC_USAGE = 64` (bad `argv`).
- Each codec binary supplies only three C symbols — `frc_codec`, `frc_max_in`, and `frc_max_out` — proves `FrcCCodecIface` once, and discharges whole-ELF `S.DecodeStmt`, `S.EncodeStmt`, or `S.CodecStmt` in one theorem call.
- **Codec leaf proofs**: `public import VerifiedLibraries.FrcCli.Proofs.Iface`
- **Whole-ELF linking**: `public import VerifiedLibraries.FrcCli`
- **Build**: `timeout 600 lake -d VerifiedLibraries build --no-ansi VerifiedLibraries.FrcCli`

---

## 1. Module Map

| Module | Role | Key Exports |
|---|---|---|
| [`Proofs/Iface.lean`](Proofs/Iface.lean) | Per-codec verification obligation (lightweight; imports `Mallocng.Proofs.Iface` only) | `FrcCodecSuccessPost`, `frcCodecSpec`, `frcCodecSpec_frameX{16,30}`, `FrcCCodecIface` |
| [`Proofs/CodecBridge.lean`](Proofs/CodecBridge.lean) | Whole-ELF placement, world init, and `Specs.Codec.CodecSpec` theorems | `FrcCWholeElfPlacement`, `FrcCDriverLoadedCtx`, `FrcCDriverWritableInit`, `FrcWorldInitOk`, `frcWorldInit_of_carve`, `Frc{Decode,Encode}{Accept,Reject}`, `frc_c_{decode,encode,codec}_stmt` |
| [`../FrcCli.lean`](../FrcCli.lean) | Umbrella re-exporting all 58 driver/runtime `CodeAtom`s (`#check_fn_specs`) | All `FrcCli` driver, runtime, and bridge modules |
| `Proofs/{Pure,Streq,ReadAll,WriteAll,Main}.lean` | Driver proofs (`frc_streq`, `frc_read_all`, `frc_write_all`, `main`) | `Pure.MAX_FRC_IN`, `Pure.readAllPhysReserve`, `Pure.readAllSlotsReserve` |
| `Proofs/{RuntimeDeps,ReadWrite,InitLibc}.lean` | Hybrid `musl` CRT / stdio / `mallocng`-dependency transports | `FrcAllocDepsPlacement`, `FrcStdioPlacement`, `FrcInitLibcPlacement` |

---

## 2. Codec Contract (`Proofs/Iface.lean`)

The C entry point has signature:

```c
int frc_codec(int mode, const unsigned char *in, size_t in_len, size_t max_out,
              unsigned char **out, size_t *out_len);
```

- **`FrcCodecSuccessPost m maxOut outSlot outLenSlot acceptPred`**: On return `0` (`FRC_OK`), either `*out = NULL ∧ *out_len = 0 ∧ acceptPred []`, or `*out` points to a non-null `m.Block outPtr outCap` holding `outBytes` (`outBytes.length ≤ maxOut`, `acceptPred outBytes`) plus trailing uninitialized capacity (`outCap - outBytes.length`).
- **`frcCodecSpec m mode inPtr inBytes inCap maxOut codecPhys codecSlots sCodec acceptPred rejectAllowed`**: Full AAPCS64 `AbiSpec` threading `m.HeapCore` + `ErrnoOwn`, preserving `inPtr` (`inBytes`), and returning either `0#32` with `FrcCodecSuccessPost` or `1#32` under `rejectAllowed` (with `*out`/`*out_len` safely freed/cleared).
- **`FrcCCodecIface onExit pl maxIn maxOut`**: Record bundling:
  - `Ctx` (`[SepPersistent Ctx]`) and `.rodata` proof `maxOut_loaded` for `frc_max_out`,
  - Resource budgets: `codecStackNeed ≤ 1048576`, `codecPhysNeed`, `codecSlotsNeed`,
  - Relational predicates: `decodeAccept`, `decodeReject`, `encodeAccept`, `encodeReject`,
  - `decode_ok` (`mode = 0#32`) and `encode_ok` (`mode = 1#32`) parameterized over any `m : MallocngIface onExit pl` satisfying `HasBlockVaLimit m` and `m.reallocStackNeed ≤ 4960`.

---

## 3. Whole-ELF Bridge (`Proofs/CodecBridge.lean`) & Linking Snippet

| Export | Purpose |
|---|---|
| `FrcCWholeElfPlacement pl` | Aggregates `MuslStartupPlacement`, `FrcInitLibcPlacement`, `FrcRuntimeDepsPlacement`, `FrcReadWritePlacement`, `MallocngPlacement`, `FrcMainPlacement`, and `_start` bounds (default `:= by exact {}`). |
| `FrcCDriverLoadedCtx pl`, `FrcCDriverWritableInit pl` | Persistent driver/runtime code context and writable `.data`/`.bss` atoms, discharged automatically via `extract_loaded_ctx` / `extract_writable_init`. |
| `FrcWorldInitOk elfBytes LoadedCtx WritableInit`, `frcWorldInit_of_carve` | Bridges `elab_static_carve`'s `<stem>_carve_static` lemma into `fullStateWorld s0` extraction. |
| `FrcDecodeAccept`, `FrcDecodeReject`, `FrcEncodeAccept`, `FrcEncodeReject` | Canonical `Specs.Codec.CodecSpec` acceptance/rejection shorthands matching `FrcCCodecIface` predicates (so default `hdec_acc`/`hdec_rej`/`henc_acc`/`henc_rej` arguments close by `exact h`). |
| `frc_c_decode_stmt`, `frc_c_encode_stmt`, `frc_c_codec_stmt` | Discharge `S.DecodeStmt elfBytes`, `S.EncodeStmt elfBytes`, and `S.CodecStmt elfBytes` (`S : Specs.Codec.CodecSpec α`); placement, `extract_loaded_ctx`, `extract_writable_init`, `Pure.MAX_FRC_IN`, and physical/slot budget defaults discharge automatically. |

### Default-Discharged Arguments & Linking Snippet

In `frc_c_codec_stmt` (and single-direction `frc_c_decode_stmt` / `frc_c_encode_stmt`), `hloaded_max_in`, `hpl`, `hentry_sym`, `hphdr_bnd`, `hloaded_driver`, `hloaded_phdr`, `hwritable`, `hmax_in`, `hphys_budget`, and `hslots_budget` all carry `by decide` / `by extract_loaded_ctx` / `by extract_writable_init` defaults:

```lean
open Arm64.Process Carbon.ObjLink VerifiedLibraries.FrcCli

-- After `elab_static_carve widget from widgetElfBytes using widgetStaticConfig`:
theorem widget_codec_ok : widgetSpec.CodecStmt widgetElfBytes :=
  frc_c_codec_stmt
    widgetSpec widgetElfBytes widgetPl widgetPhdrBytes
    widgetLoadedCtx widgetWritableInit
    (fun onExit => widgetCodecIface onExit widgetPl)
    widgetSpec_covers
    widget_parse_ok
    (frcWorldInit_of_carve (fun hp hl => widget_carve_static hp hl))
    widgetPhdrBytes_length
    widgetPhdrBytes_no_pt_tls
    (fun _ => by dsimp only [widgetCodecIface]; extract_loaded_ctx)
```
