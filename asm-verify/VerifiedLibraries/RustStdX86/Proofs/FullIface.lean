/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.BuiltinsDiv
public import VerifiedLibraries.RustStdX86.Proofs.FmtWrite
public import VerifiedLibraries.RustStdX86.Proofs.StdinDefaultRead
public import VerifiedLibraries.RustStdX86.Proofs.StdinReadToEnd
public import VerifiedLibraries.RustStdX86.Proofs.LangStart
import VerifiedLibraries.RustStdX86.Proofs.BuiltinsDivMod

/-!
# Aggregated `RustStdX86FullIface` Runtime Bundle (`RustStdX86.Proofs.FullIface`)

Aggregates the verified placement-generic `FnSpecAt` runtime contracts for Rust `1.98.1`
`x86_64-unknown-linux-musl` `std`:
- Core allocator, stdio, error, and panic leaves (`Spec.RustStdX86Iface`),
- 128-bit division/modulo compiler-builtins (`__udivti3`, `__umodti3`, `__udivmodti4`),
- Formatting engine (`core::fmt::write` literal & general template paths),
- Full `std::io::Stdin` read-to-end chain (`default_read_to_end`, `Stdin::lock`,
  `BufReader<StdinRaw>::read_to_end`, `<Stdin as Read>::read_to_end`), and
- Process startup / cleanup (`std::rt::lang_start_internal`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped X86.SepNotation

/-- Placement obligations for the extended `RustStdX86` 128-bit division, `core::fmt::write`,
    and `stdin` runtime atoms beyond `RustStdX86LeafPlacement`. -/
public structure RustStdX86ExtPlacement (pl : LinkPlacement) : Prop where
  udivti3_addr : pl.symAddr udivti3Sym = pl.atomAddr udivti3Atom.id
  umodti3_addr : pl.symAddr umodti3Sym = pl.atomAddr umodti3Atom.id
  udivmodti4_addr : pl.symAddr udivmodti4Sym = pl.atomAddr udivmodti4Atom.id
  core_fmt_write_addr : pl.symAddr coreFmtWriteSym = pl.atomAddr coreFmtWriteAtom.id
  read_def : pl.isUndefWeakTarget (.sym "read" false) = false
  panic_count_def :
    pl.isUndefWeakTarget
      (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false) = false

/-- Aggregated runtime contract bundle for Rust `1.98.1` `x86_64-unknown-linux-musl` `std`,
    combining `RustStdX86Iface` with the verified 128-bit division/modulo compiler-builtins,
    `core::fmt::write`, the `Stdin::read_to_end` chain, and `std::rt::lang_start_internal`. -/
public structure RustStdX86FullIface (pl : LinkPlacement) (ctx : X86.SepProp)
    (alloc : RustAllocModel) (cfg : X86.RunCfg) (allocStackNeed : Nat) : Prop where
  core : RustStdX86Iface pl ctx alloc cfg allocStackNeed
  udivti3 : ∀ (tls : Option (BitVec 64)) (aLo aHi bLo bHi : BitVec 64),
    FnSpecAt cfg (pl.symAddr udivti3Sym) ctx (udivti3FnSpec aLo aHi bLo bHi tls)
  umodti3 : ∀ (tls : Option (BitVec 64)) (aLo aHi bLo bHi : BitVec 64),
    FnSpecAt cfg (pl.symAddr umodti3Sym) ctx (umodti3FnSpec aLo aHi bLo bHi tls)
  udivmodti4 : ∀ (tls : Option (BitVec 64)) (aLo aHi bLo bHi remPtr : BitVec 64),
    FnSpecAt cfg (pl.symAddr udivmodti4Sym) ctx (udivmodti4FnSpec aLo aHi bLo bHi remPtr tls)
  core_fmt_write_lit :
    ∀ (tls : Option (BitVec 64)) (outputData outputVtable writeStrFn strPtr strLen : BitVec 64)
      (qVt : Dfrac) (P : X86.SepProp) (Q : List Val → X86.SepProp) (writeStrStackNeed : Nat),
      FnSpecAt cfg writeStrFn ctx
        { cc := sysv6Cc
          stackNeed := writeStrStackNeed
          tls := tls
          spec :=
            { cc := ccSysv6
              pre := fun args =>
                match args with
                | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: _ =>
                  ⌜a0 = outputData ∧ a1 = strPtr ∧ a2 = strLen⌝ ∗ P
                | _ => ⌜False⌝
              post := fun _ rets => Q rets } } →
      FnSpecAt cfg (pl.symAddr coreFmtWriteSym) ctx
        (coreFmtWriteLitFnSpec outputData outputVtable writeStrFn strPtr strLen qVt P Q
          writeStrStackNeed tls)
  core_fmt_write_template :
    ∀ (tls : Option (BitVec 64))
      (outputData outputVtable writeStrFn templatePtr argsPtr : BitVec 64)
      (qVt qTmpl qArgs : Dfrac) (pieces : List FmtPiece)
      (Inv : List FmtPiece → X86.SepProp) (calleeStackNeed : Nat),
      (∀ (piecePtr : BitVec 64) (bs : List (BitVec 8)) (rem : List FmtPiece),
        (∀ (hpos : 1 ≤ bs.length) (hlt : bs.length < 128),
          FnSpecAt cfg writeStrFn ctx
            (dynWriteStrOkFnSpec outputData piecePtr (BitVec.ofNat 64 bs.length)
              (X86.ptsTo piecePtr qTmpl bs ∗ Inv (.lit bs hpos hlt :: rem))
              (X86.ptsTo piecePtr qTmpl bs ∗ Inv rem) calleeStackNeed tls)) ∧
        (∀ (hlt : bs.length < 65536),
          FnSpecAt cfg writeStrFn ctx
            (dynWriteStrOkFnSpec outputData piecePtr (BitVec.ofNat 64 bs.length)
              (X86.ptsTo piecePtr qTmpl bs ∗ Inv (.lit16 bs hlt :: rem))
              (X86.ptsTo piecePtr qTmpl bs ∗ Inv rem) calleeStackNeed tls))) →
      (∀ (valPtr fmtFn fmtPtr : BitVec 64) (rem : List FmtPiece),
        FnSpecAt cfg fmtFn ctx
          (fmtArgOkFnSpec valPtr fmtPtr outputData outputVtable
            (Inv (.placeholder valPtr fmtFn :: rem)) (Inv rem) calleeStackNeed tls)) →
      FnSpecAt cfg (pl.symAddr coreFmtWriteSym) ctx
        (coreFmtWriteTemplateFnSpec outputData outputVtable writeStrFn templatePtr argsPtr
          qVt qTmpl qArgs pieces Inv calleeStackNeed tls)
  stdin_lock :
    ∀ (handlePtr stdinHandle : BitVec 64) (poisonByte : BitVec 8)
      (qPanic qPoison : Dfrac) (Rest : X86.SepProp),
      FnSpecAt cfg (pl.atomAddr stdinLockAtom.id) ctx
        (stdinLockOkFnSpec handlePtr stdinHandle
          (X86.ptsToU32 stdinHandle .full 0#32 ∗
           X86.ptsTo (stdinHandle + 4#64) qPoison [poisonByte] ∗
           X86.ptsToU64
             (pl.codeTargetBase (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false))
             qPanic 0#64 ∗ Rest)
          (X86.ptsToU32 stdinHandle .full 1#32 ∗
           X86.ptsTo (stdinHandle + 4#64) qPoison [poisonByte] ∗
           X86.ptsToU64
             (pl.codeTargetBase (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false))
             qPanic 0#64 ∗ Rest)
          32)
  default_read_to_end :
    ∀ (vecPtr initPtr : BitVec 64) (initCap calleeStack : Nat)
      (bsInit readBytes : List (BitVec 8))
      (stream : DefaultReadStream cfg pl ctx vecPtr calleeStack),
      bsInit.length ≤ initCap → initCap < 2 ^ 64 →
      2 * (bsInit.length + readBytes.length) + 32 < 2 ^ 64 →
      FnSpecAt cfg (pl.atomAddr defaultReadAtom.id) ctx
        (defaultReadToEndOkFnSpec vecPtr initCap initPtr bsInit readBytes
          (stream.inv initCap initPtr bsInit readBytes)
          (fun c p => stream.inv c p (bsInit ++ readBytes) [])
          (144 + calleeStack))
  buf_reader_stdin_read_to_end :
    ∀ (bufReaderPtr vecPtr rawBufPtr pos initPtr : BitVec 64)
      (qBuf : Dfrac) (initCap calleeStack : Nat)
      (bsInit readBytes : List (BitVec 8))
      (Pinner : X86.SepProp) (Qinner : Nat → BitVec 64 → X86.SepProp),
      FnSpecAt cfg (pl.atomAddr defaultReadAtom.id) ctx
        (defaultReadToEndOkFnSpec vecPtr initCap initPtr bsInit readBytes Pinner Qinner calleeStack) →
      FnSpecAt cfg (pl.atomAddr bufReaderAtom.id) ctx
        (bufReaderStdinReadToEndOkFnSpec bufReaderPtr vecPtr initCap initPtr bsInit readBytes
          (X86.ptsToU64 bufReaderPtr qBuf rawBufPtr ∗
           X86.ptsToU64 (bufReaderPtr + 0x10#64) .full pos ∗
           X86.ptsToU64 (bufReaderPtr + 0x18#64) .full pos ∗ Pinner)
          (fun c p =>
           X86.ptsToU64 bufReaderPtr qBuf rawBufPtr ∗
           X86.ptsToU64 (bufReaderPtr + 0x10#64) .full 0#64 ∗
           X86.ptsToU64 (bufReaderPtr + 0x18#64) .full 0#64 ∗ Qinner c p)
          (112 + calleeStack))
  stdin_read_to_end_ok :
    ∀ (handlePtr vecPtr stdinHandle : BitVec 64) (poisonByte : BitVec 8)
      (qPanic qPoison : Dfrac) (calleeStack : Nat) (stdinBs : List (BitVec 8))
      (Pinner : X86.SepProp) (Qinner : Nat → BitVec 64 → X86.SepProp),
      FnSpecAt cfg (pl.atomAddr bufReaderAtom.id) ctx
        (bufReaderStdinReadToEndOkFnSpec (stdinHandle + 8#64) vecPtr 0 1#64 [] stdinBs
          Pinner Qinner calleeStack) →
      FnSpecAt cfg (pl.atomAddr stdinReadToEndAtom.id) ctx
        (stdinReadToEndOkFnSpec handlePtr vecPtr stdinHandle stdinBs
          (X86.ptsToU32 stdinHandle .full 0#32 ∗
           X86.ptsTo (stdinHandle + 4#64) qPoison [poisonByte] ∗
           X86.ptsToU64
             (pl.codeTargetBase (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false))
             qPanic 0#64 ∗ Pinner)
          (fun c p =>
           X86.ptsToU32 stdinHandle .full 0#32 ∗
           X86.ptsTo (stdinHandle + 4#64) qPoison [poisonByte] ∗
           X86.ptsToU64
             (pl.codeTargetBase (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false))
             qPanic 0#64 ∗ Qinner c p)
          (48 + calleeStack))
  lang_start_internal :
    ∀ (tls : Option (BitVec 64)) (tlsInv : X86.SepProp)
      (mainData mainVtable mainFnPtr : BitVec 64) (qVtable : Dfrac)
      (argc argv : BitVec 64) (exitCode32 : BitVec 32)
      (tlsIdSlotAddr tid0 counter0 mainTid0 pageSize0 pageSize : BitVec 64)
      (needAlt0 : BitVec 8) (mainAlt0 oldSegv oldBus argc0 argv0 : BitVec 64)
      (cleanup0 cleanupFin : BitVec 32) (errnoAddr : BitVec 64)
      (P0 P1 P2 P3 P4 : X86.SepProp) (P4Post P5Pre P5 P6 P7 P8 Q : BitVec 64 → X86.SepProp)
      (calleeStackNeed : Nat),
      LangStartDeps cfg pl ctx tls tlsInv mainData mainVtable mainFnPtr qVtable
        argc argv exitCode32 tlsIdSlotAddr tid0 counter0 pageSize needAlt0 mainAlt0
        oldSegv oldBus cleanup0 cleanupFin errnoAddr P0 P1 P2 P3 P4 P4Post P5Pre P5 P6 P7 P8 Q calleeStackNeed →
      let tidFin := if tid0 = 0#64 then counter0 + 1#64 else tid0
      let counterFin := if tid0 = 0#64 then counter0 + 1#64 else counter0
      let needAlt1 := if oldSegv = 0#64 then (if needAlt0 = 0#8 then 1#8 else needAlt0) else needAlt0
      let needAltFin := if oldBus = 0#64 then (if needAlt1 = 0#8 then 1#8 else needAlt1) else needAlt1
      FnSpecAt cfg (pl.symAddr langStartInternalSym) ctx
        (langStartInternalFnSpecTls mainData mainVtable argc argv 0#64 (exitCode32.signExtend 64)
          (tlsInv ∗ X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
           lsGlobalsPre pl tlsIdSlotAddr tid0 counter0 mainTid0 pageSize0 needAlt0 mainAlt0 argc0 argv0 cleanup0 ∗ P0)
          (tlsInv ∗ X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
           (∃ₛ mainAltFin : BitVec 64,
             lsGlobalsPost pl tlsIdSlotAddr tidFin counterFin pageSize needAltFin mainAltFin argc argv cleanupFin errnoAddr ∗
             Q mainAltFin))
          (calleeStackNeed + 240) tls)

/-- Construct the full `RustStdX86FullIface` bundle from `core : RustStdX86Iface`,
    extended placement obligations, loaded code atoms, and frozen GOT slots. -/
public theorem mkRustStdX86FullIface {cfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {alloc : RustAllocModel} {allocStackNeed : Nat}
    (core : RustStdX86Iface pl ctx alloc cfg allocStackNeed)
    (hNoExt : ∀ pc, cfg.prog.externAt? pc = none)
    (hExtPl : RustStdX86ExtPlacement pl)
    (hUdivti3Atom : ctx ⊢ CodeAtomLoaded udivti3Atom pl)
    (hUmodti3Atom : ctx ⊢ CodeAtomLoaded umodti3Atom pl)
    (hUdivmodti4Atom : ctx ⊢ CodeAtomLoaded udivmodti4Atom pl)
    (hFmtWriteAtom : ctx ⊢ CodeAtomLoaded coreFmtWriteAtom pl)
    (hDefaultReadAtom : ctx ⊢ CodeAtomLoaded defaultReadAtom pl)
    (hStdinLockAtom : ctx ⊢ CodeAtomLoaded stdinLockAtom pl)
    (hBufReaderAtom : ctx ⊢ CodeAtomLoaded bufReaderAtom pl)
    (hStdinReadToEndAtom : ctx ⊢ CodeAtomLoaded stdinReadToEndAtom pl)
    (hGotRead : ctx ⊢ GotSlotFrozen pl (.sym "read" false))
    (hGotPanicCount : ctx ⊢ GotSlotFrozen pl
      (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false)) :
    RustStdX86FullIface pl ctx alloc cfg allocStackNeed where
  core := core
  udivti3 := fun _tls aLo aHi bLo bHi =>
    udivti3_fnSpecAt aLo aHi bLo bHi hExtPl.udivti3_addr hUdivti3Atom hNoExt
  umodti3 := fun _tls aLo aHi bLo bHi =>
    umodti3_fnSpecAt aLo aHi bLo bHi hExtPl.umodti3_addr hUmodti3Atom hNoExt
  udivmodti4 := fun _tls aLo aHi bLo bHi remPtr =>
    udivmodti4_fnSpecAt aLo aHi bLo bHi remPtr hExtPl.udivmodti4_addr hUdivmodti4Atom hNoExt
  core_fmt_write_lit := fun _tls outputData outputVtable writeStrFn strPtr strLen qVt P Q sn hW =>
    coreFmtWrite_lit_fnSpecAt outputData outputVtable writeStrFn strPtr strLen qVt P Q sn
      hExtPl.core_fmt_write_addr hFmtWriteAtom hNoExt hW
  core_fmt_write_template := fun _tls outputData outputVtable writeStrFn templatePtr argsPtr
      qVt qTmpl qArgs pieces Inv sn hW hF =>
    coreFmtWrite_template_fnSpecAt outputData outputVtable writeStrFn templatePtr argsPtr
      qVt qTmpl qArgs pieces Inv sn hExtPl.core_fmt_write_addr hFmtWriteAtom hNoExt hW hF
  stdin_lock := fun handlePtr stdinHandle poisonByte qPanic qPoison Rest =>
    stdinLock_fnSpecAt (handlePtr := handlePtr) (stdinHandle := stdinHandle)
      (poisonByte := poisonByte) (qPanic := qPanic) (qPoison := qPoison) (Rest := Rest)
      hStdinLockAtom hNoExt hExtPl.panic_count_def hGotPanicCount
  default_read_to_end := fun vecPtr initPtr initCap _calleeStack bsInit readBytes stream h1 h2 h3 =>
    defaultReadToEnd_fnSpecAt (vecPtr := vecPtr) (initPtr := initPtr) (initCap := initCap)
      (bsInit := bsInit) (readBytes := readBytes) stream hDefaultReadAtom
      (fun _ _ => hNoExt _) hExtPl.read_def hGotRead h1 h2 h3
  buf_reader_stdin_read_to_end := fun bufReaderPtr vecPtr rawBufPtr pos initPtr qBuf initCap
      calleeStack bsInit readBytes Pinner Qinner hDef =>
    bufReaderStdinReadToEnd_fnSpecAt (bufReaderPtr := bufReaderPtr) (vecPtr := vecPtr)
      (rawBufPtr := rawBufPtr) (pos := pos) (initPtr := initPtr) (qBuf := qBuf)
      (initCap := initCap) (calleeStack := calleeStack) (bsInit := bsInit) (readBytes := readBytes)
      (Pinner := Pinner) (Qinner := Qinner) hBufReaderAtom (fun _ _ => hNoExt _) hDef
  stdin_read_to_end_ok := fun handlePtr vecPtr stdinHandle poisonByte qPanic qPoison calleeStack
      stdinBs Pinner Qinner hBuf =>
    stdinReadToEnd_ok_fnSpecAt (handlePtr := handlePtr) (vecPtr := vecPtr)
      (stdinHandle := stdinHandle) (poisonByte := poisonByte) (qPanic := qPanic) (qPoison := qPoison)
      (calleeStack := calleeStack) (stdinBs := stdinBs) (Pinner := Pinner) (Qinner := Qinner)
      hStdinReadToEndAtom hNoExt hExtPl.panic_count_def hGotPanicCount hBuf
  lang_start_internal := fun _tls _tlsInv _mainData _mainVtable _mainFnPtr _qVtable _argc _argv
      _exitCode32 _tlsIdSlotAddr _tid0 _counter0 _mainTid0 _pageSize0 _pageSize _needAlt0
      _mainAlt0 _oldSegv _oldBus _argc0 _argv0 _cleanup0 _cleanupFin _errnoAddr
      _P0 _P1 _P2 _P3 _P4 _P4Post _P5Pre _P5 _P6 _P7 _P8 _Q _calleeStackNeed deps =>
    lang_start_internal_fnSpecAt deps

end VerifiedLibraries.RustStdX86
