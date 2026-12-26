/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Spec.TopX86

import ProofLib.X86.Process.ElfInit
import ProofLib.X86.Process.StaticCarve
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.ABI.RodataRelocCore
import CaseStudies.Hashbrown.Generated.HashbrownBinX86Placement
import CaseStudies.Hashbrown.Proofs.X86.LinkCrt
import VerifiedLibraries.MuslRustX86.Proofs.CrtStart
import VerifiedLibraries.MuslRustX86.Proofs.InitFiniArray
import VerifiedLibraries.MuslRustX86.Proofs.SysconfStdio
import VerifiedLibraries.MuslRustX86.Proofs.RustIoGlue
import VerifiedLibraries.MuslRustX86.Proofs.TlsTp

/-!
# Whole-Binary x86-64 Static ELF Linking (`CaseStudies.Hashbrown.Proofs.X86.ExecveLink`)

Closes the frozen trusted whole-binary x86-64 contract `HashbrownCliX86UniversalStmt`
(`CaseStudies/Hashbrown/Spec/TopX86.lean`) for `hashbrown_cli_x86_64.elf` (`568,000` B) via
`elab_x86_static_carve`, `VerifiedLibraries.MuslRustX86.crt_elfRunsTo_of_carve_static_with_tls_vm`,
`libc_start_init_do_init_fnSpecAt`, `libc_exit_fini_do_fini_fnSpecAt`,
`stdio_exit_stderr_unbuffered_bytes_fnSpecAt`, and `CaseStudies.Hashbrown.X86.hashbrownCli_c_main_fnSpecAt`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000

namespace CaseStudies.Hashbrown.Proofs.X86

open AtomSep (Dfrac Qp VaGranularity)
open AsmCore AsmCore.Process _root_.X86 _root_.X86.Process _root_.X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open CaseStudies.Hashbrown CaseStudies.Hashbrown.X86
open VerifiedLibraries.MuslRustX86 (crt1_text_s0AtomId libc_start_initAtomId libc_exit_finiAtomId
  stdio_exitAtomId do_initAtomId do_finiAtomId ofl_headAtomId
  libc_start_initAtom crti_init_s3Atom crtn_init_s3Atom do_initAtom
  libc_exit_finiAtom crti_fini_s4Atom crtn_fini_s4Atom do_finiAtom
  initialized_1729Atom finalized_1738Atom initAtom finiAtom
  ofl_headAtom stderr_usedAtom stdio_exit_stderr_usedAtom stderr_stderr_usedAtom stderr_FILEAtom
  handler_setAtom unmask_doneAtom eintr_valid_flagAtom
  crtWithTlsCodeBundle stdioExitCodeBundle MuslRustX86CrtGlobalsInit
  MuslRustX86CrtPlacementCore MuslRustX86PtTlsPlacement MuslRustX86MiscPlacement
  staticTpWithTls hasPtTls_of_check voidTransformFnSpec
  libc_start_init_do_init_fnSpecAt libc_exit_fini_do_fini_fnSpecAt
  stdio_exit_stderr_unbuffered_bytes_fnSpecAt stdioExitStderrUnbufferedBytesFnSpec
  UnbufferedFileBytes muslSigactionGlobals_init
  libcPostInitCtx_need_locks tbss_u64_zero_extract
  bssDataAtomInit_ptsTo ptsTo_zero_split ptsTo_zero_eq_u64 ptsTo_zero_eq_u32 ptsTo_zero_eq_u8
  LibcPostInitCtx AuxvMem ErrnoOwn HasPtTls)
open scoped _root_.X86.SepNotation

/-! ## 1. Static ELF Carving & Atom Transport Helpers -/

elab_x86_static_carve hashbrownCliX86 from hashbrownCliX86Bytes using hashbrownBinX86StaticConfig

private theorem roData_noRelocs_eq {atom : ObjDataAtom} {pl : LinkPlacement} {bs : List (BitVec 8)}
    (hNoRel : atom.relocs = []) (hLen : atom.bytes.length = atom.size) (hEq : atom.bytes = bs) :
    RODataAtomLoaded atom pl ⊢ X86.ptsTo (pl.atomAddr atom.id) .discarded bs := by
  rw [← hEq]
  exact roDataAtomLoaded_noRelocs hNoRel hLen

private def relocSiteEquiv (pl : LinkPlacement) (r1 r2 : RelocSite) : Bool :=
  r1.offset == r2.offset &&
  r1.kind == r2.kind &&
  r1.addend == r2.addend &&
  pl.codeTargetBase r1.target == pl.codeTargetBase r2.target &&
  pl.gotSlot r1.target == pl.gotSlot r2.target &&
  isTlsGetAddrCallReloc r1 == isTlsGetAddrCallReloc r2

private def relocListEquiv (pl : LinkPlacement) : List RelocSite → List RelocSite → Bool
  | [], [] => true
  | r1 :: rs1, r2 :: rs2 => relocSiteEquiv pl r1 r2 && relocListEquiv pl rs1 rs2
  | _, _ => false

private theorem codeAtomRealizesBytes_congr_aux (pl : LinkPlacement) (base : BitVec 64) :
    ∀ n (rs1 rs2 : List RelocSite),
      rs1.length ≤ n →
      relocListEquiv pl rs1 rs2 = true →
      ∀ pos aRest sRest,
        codeAtomRealizesBytes pl base pos aRest sRest rs1 =
          codeAtomRealizesBytes pl base pos aRest sRest rs2
  | 0, [], [], _, _, _, _, _ => rfl
  | 0, [], _ :: _, _, hEq, _, _, _ => by simp [relocListEquiv] at hEq
  | 0, _ :: _, _, hLen, _, _, _, _ => by simp at hLen
  | n + 1, [], [], _, _, _, _, _ => rfl
  | n + 1, [], _ :: _, _, hEq, _, _, _ => by simp [relocListEquiv] at hEq
  | n + 1, _ :: _, [], _, hEq, _, _, _ => by simp [relocListEquiv] at hEq
  | n + 1, r1 :: rs1, r2 :: rs2, hLen, hEq, pos, aRest, sRest => by
    simp only [relocListEquiv, relocSiteEquiv, Bool.and_eq_true, beq_iff_eq] at hEq
    rcases hEq with ⟨⟨⟨⟨⟨⟨hOff, hKind⟩, hAdd⟩, hTgt⟩, hGot⟩, _⟩, hTail⟩
    have hLen1 : rs1.length ≤ n := by simp at hLen; omega
    have ih1 := codeAtomRealizesBytes_congr_aux pl base n rs1 rs2 hLen1 hTail
    unfold codeAtomRealizesBytes
    simp only [hOff, hKind, hAdd, hTgt, hGot]
    split
    · split
      · split <;> first | simp [ih1] | rfl
      · split
        · split <;> first | simp [ih1] | rfl
        · split
          · split <;> first | simp [ih1] | rfl
          · rfl
    · split
      · cases rs1 with
        | nil =>
          cases rs2 with
          | nil => rfl
          | cons _ _ => simp [relocListEquiv] at hTail
        | cons r1' rs1' =>
          cases rs2 with
          | nil => simp [relocListEquiv] at hTail
          | cons r2' rs2' =>
            simp only [relocListEquiv, relocSiteEquiv, Bool.and_eq_true, beq_iff_eq] at hTail
            rcases hTail with ⟨⟨⟨⟨⟨⟨hOff', hKind'⟩, _⟩, _⟩, _⟩, hTls'⟩, hTail'⟩
            have ih2 := codeAtomRealizesBytes_congr_aux pl base n rs1' rs2'
              (by simp at hLen1; omega) hTail'
            simp only [hOff', hKind', hTls', checkTlsGdWindow16, hAdd]
            split
            · split
              · split <;> first | simp [ih2] | rfl
              · rfl
            · rfl
      · split
        · cases rs1 with
          | nil =>
            cases rs2 with
            | nil => rfl
            | cons _ _ => simp [relocListEquiv] at hTail
          | cons r1' rs1' =>
            cases rs2 with
            | nil => simp [relocListEquiv] at hTail
            | cons r2' rs2' =>
              simp only [relocListEquiv, relocSiteEquiv, Bool.and_eq_true, beq_iff_eq] at hTail
              rcases hTail with ⟨⟨⟨⟨⟨⟨hOff', hKind'⟩, _⟩, _⟩, _⟩, hTls'⟩, hTail'⟩
              have ih2 := codeAtomRealizesBytes_congr_aux pl base n rs1' rs2'
                (by simp at hLen1; omega) hTail'
              simp only [hOff', hKind', hTls', checkTlsLdWindow13]
              split
              · split
                · split
                  · simp [ih2]
                  · split <;> first | simp [ih2] | rfl
                · rfl
              · rfl
        · split
          · split
            · split <;> first | simp [ih1] | rfl
            · rfl
          · rfl

private theorem codeAtomRealizesBytes_congr (pl : LinkPlacement) (base : BitVec 64)
    {rs1 rs2 : List RelocSite} (hEq : relocListEquiv pl rs1 rs2 = true) :
    ∀ pos aRest sRest,
      codeAtomRealizesBytes pl base pos aRest sRest rs1 =
        codeAtomRealizesBytes pl base pos aRest sRest rs2 :=
  codeAtomRealizesBytes_congr_aux pl base rs1.length rs1 rs2 (Nat.le_refl _) hEq

private theorem hashbrown_unixStderrWriteAll_loaded :
    hashbrownCliX86LoadedCtx ⊢ CodeAtomLoaded unixStderrWriteAllAtom hashbrownBinX86Pl := by
  let rsAtom :=
    VerifiedLibraries.RustStdX86.rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom
  have hRs := hashbrownCliX86LoadedCtx_extract (CodeAtomLoaded rsAtom hashbrownBinX86Pl)
  refine X86.Entails.trans hRs ?_
  dsimp only [CodeAtomLoaded, AtomSep.ObjLink.CodeAtomLoadedG, X86.ObjLink.instIpmLogicX86]
  have hAddr : hashbrownBinX86Pl.atomAddr rsAtom.id =
      hashbrownBinX86Pl.atomAddr unixStderrWriteAllAtom.id := by decide
  have hBytes : rsAtom.bytes = unixStderrWriteAllAtom.bytes := by decide
  have hAlign : rsAtom.align = unixStderrWriteAllAtom.align := by decide
  have hRelocs : relocListEquiv hashbrownBinX86Pl
      (sortRelocsByOffset rsAtom.relocs) (sortRelocsByOffset unixStderrWriteAllAtom.relocs) = true := by
    decide
  refine X86.sepExists_mono fun slice => ?_
  rw [hAddr]
  refine X86.pure_sepConj_elim_left fun hreal => ?_
  have hreal' : codeAtomRealizesSlice unixStderrWriteAllAtom hashbrownBinX86Pl slice = true := by
    unfold codeAtomRealizesSlice at hreal ⊢
    dsimp only at hreal ⊢
    rw [← hAddr, ← hBytes, ← hAlign,
      ← codeAtomRealizesBytes_congr hashbrownBinX86Pl (hashbrownBinX86Pl.atomAddr rsAtom.id) hRelocs]
    exact hreal
  exact X86.pure_sepConj_intro_left hreal' X86.Entails.rfl

/-! ## 2. Persistent `HashbrownCrtEnv` & Static Placement Discharges -/

private theorem hashbrown_cliCmdStringsCtx {ctx : X86.SepProp}
    (hL : ctx ⊢ hashbrownCliX86LoadedCtx) :
    CliCmdStringsCtx hashbrownBinX86Pl ctx where
  insertDef := by decide
  insertPts := X86.Entails.trans hL (X86.Entails.trans (hashbrownCliX86LoadedCtx_extract _)
    (roData_noRelocs_eq (by decide) (by decide) (by decide)))
  removeDef := by decide
  removePts := X86.Entails.trans hL (X86.Entails.trans (hashbrownCliX86LoadedCtx_extract _)
    (roData_noRelocs_eq (by decide) (by decide) (by decide)))
  getDef := by decide
  getPts := X86.Entails.trans hL (X86.Entails.trans (hashbrownCliX86LoadedCtx_extract _)
    (roData_noRelocs_eq (by decide) (by decide) (by decide)))
  containsDef := by decide
  containsPts := X86.Entails.trans hL (X86.Entails.trans (hashbrownCliX86LoadedCtx_extract _)
    (roData_noRelocs_eq (by decide) (by decide) (by decide)))
  withCapDef := by decide
  withCapPts := X86.Entails.trans hL (X86.Entails.trans (hashbrownCliX86LoadedCtx_extract _)
    (roData_noRelocs_eq (by decide) (by decide) (by decide)))
  lenDef := by decide
  lenPts := X86.Entails.trans hL (X86.Entails.trans (hashbrownCliX86LoadedCtx_extract _)
    (roData_noRelocs_eq (by decide) (by decide) (by decide)))
  isEmptyDef := by decide
  isEmptyPts := X86.Entails.trans hL (X86.Entails.trans (hashbrownCliX86LoadedCtx_extract _)
    (roData_noRelocs_eq (by decide) (by decide) (by decide)))
  clearDef := by decide
  clearPts := X86.Entails.trans hL (X86.Entails.trans (hashbrownCliX86LoadedCtx_extract _)
    (roData_noRelocs_eq (by decide) (by decide) (by decide)))

private theorem hashbrown_allocEnv {ctx : X86.SepProp}
    (hL : ctx ⊢ hashbrownCliX86LoadedCtx) :
    HbRustAllocEnv hashbrownBinX86Pl ctx where
  hNoShimAddr := by decide
  hAllocShimAddr := by decide
  hDeallocShimAddr := by decide
  hReallocShimAddr := by decide
  hRdlAllocAddr := by decide
  hRdlDeallocAddr := by decide
  hRdlReallocAddr := by decide
  hDefRdlAlloc := by decide
  hDefRdlDealloc := by decide
  hDefRdlRealloc := by decide
  hDefMalloc := by decide
  hDefFree := by decide
  hDefRealloc := by decide
  hCodeNoShim := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeAllocShim := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeDeallocShim := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeReallocShim := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeRdlAlloc := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeRdlDealloc := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeRdlRealloc := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hGotMalloc := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hGotFree := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hGotRealloc := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)

private theorem hashbrown_stdoutBaseEnv (onExit : ProcessOutcome → Prop) (oom : X86.State → Prop)
    (onFault : String → Prop) {ctx : X86.SepProp} (hL : ctx ⊢ hashbrownCliX86LoadedCtx) :
    VerifiedLibraries.RustStdX86.StdoutPrintBaseEnv
      (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault) hashbrownBinX86Pl ctx where
  hNoExt := fun _ => rfl
  hCodePrint := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeCap := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeRefWriteFmt := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeFmtWrite := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeWriteStr := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeWriteAll := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeWriteAllCold := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeFlushBuf := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeUnixWriteAll := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeMemrchr := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hVtable := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hRefWriteFmtAddr := by decide
  hFmtWriteAddr := by decide
  hWriteAllAddr := by decide
  hColdAddr := by decide
  hMemrchrAddr := by decide
  hWriteFmtDef := by decide
  hWriteFmtGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hDefId := by decide
  hFmtDef := by decide
  hFmtGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hWriteAllDef := by decide
  hWriteAllGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hDropDef := by decide
  hDropGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hMemrchrDef := by decide
  hMemrchrGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hMemcpyDef := by decide
  hMemcpyGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hPanicBorrowDef := by decide
  hPanicBorrowGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hColdDef := by decide
  hColdGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hWriteDef := by decide
  hWriteGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hErrnoDef := by decide
  hErrnoGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hOsFnDef := by decide
  hOsFnGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hGetOsDef := by decide
  hGetOsGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hSetOsDef := by decide
  hSetOsGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hMemmoveDef := by decide
  hMemmoveGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hIdxDef := by decide
  hIdxGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hUnwDef := by decide
  hPanDef := by decide
  hPanGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)

private theorem hashbrown_stdoutColdEnv {ctx : X86.SepProp}
    (hL : ctx ⊢ hashbrownCliX86LoadedCtx) :
    VerifiedLibraries.RustStdX86.StdoutColdInitEnv hashbrownBinX86Pl ctx where
  hStdoutNe := by decide
  hOnceCallAddr := by decide
  hCodeInit := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeOnceCall := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeClosure := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hVtable := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hOnceCallDef := by decide
  hOnceCallGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hSysDef := by decide
  hErrLocDef := by decide
  hSysGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hErrLocGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hShimDef := by decide
  hShimGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hAllocDef := by decide
  hAllocGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hUnwrapDef := by decide
  hUnwrapGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hErrDef := by decide
  hErrGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)

private theorem hashbrown_stdoutU64Env {ctx : X86.SepProp}
    (hL : ctx ⊢ hashbrownCliX86LoadedCtx) :
    VerifiedLibraries.RustStdX86.StdoutU64FmtEnv hashbrownBinX86Pl ctx .discarded where
  hCodeDisp := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeInner := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodePad := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodePref := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hLut := X86.Entails.trans hL (X86.Entails.trans (hashbrownCliX86LoadedCtx_extract _)
    (roDataAtomLoaded_noRelocs (by decide) (by decide)))
  hPanicGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hPadAddr := by decide
  hPadDef := by decide
  hPadGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)

private theorem hashbrown_makeHandlerGotCtx {ctx : X86.SepProp}
    (hL : ctx ⊢ hashbrownCliX86LoadedCtx) :
    VerifiedLibraries.RustStdX86.MakeHandlerGotCtx hashbrownBinX86Pl ctx where
  hCode := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hDefSigalt := by decide
  hGotSigalt := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hDefAuxval := by decide
  hGotAuxval := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hDefMmap := by decide
  hGotMmap := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hDefMprot := by decide
  hGotMprot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hDefUnused := by
    intro s hs
    simp only [VerifiedLibraries.RustStdX86.mhUnusedGotSyms, List.mem_cons, List.not_mem_nil,
      or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  hGotUnused := by
    intro s hs
    simp only [VerifiedLibraries.RustStdX86.mhUnusedGotSyms, List.mem_cons, List.not_mem_nil,
      or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)

private theorem hashbrown_ioEnv (onExit : ProcessOutcome → Prop) (oom : X86.State → Prop)
    (onFault : String → Prop) {ctx : X86.SepProp} (hL : ctx ⊢ hashbrownCliX86LoadedCtx) :
    HashbrownIoEnv onExit oom onFault hashbrownBinX86Pl ctx where
  allocEnv := hashbrown_allocEnv hL
  stdoutBase := hashbrown_stdoutBaseEnv onExit oom onFault hL
  stdoutCold := hashbrown_stdoutColdEnv hL
  stdoutU64 := hashbrown_stdoutU64Env hL
  hIoPl := by constructor <;> decide
  hMemPl := by constructor <;> decide
  hIoCode := X86.Entails.trans hL (by
    unfold VerifiedLibraries.MuslRustX86.ioCodeBundle; exact hashbrownCliX86LoadedCtx_extract _)
  hMemCode := X86.Entails.trans hL (by
    unfold VerifiedLibraries.MuslRustX86.memCodeBundle; exact hashbrownCliX86LoadedCtx_extract _)
  hCodeMemset := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hStdinAddr := by decide
  hStdinReadToEndAddr := by decide
  hStdinNe := by decide
  hCodeStdin := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeStdinInit := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeStdinClosure := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hVtableStdin := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeStdinReadToEnd := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeBufReader := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeDefaultRead := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeProbe := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeDoReserve := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeFinishGrow := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hPanicDef := by decide
  hPanicGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hReadDef := by decide
  hReadGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hReallocDef := by decide
  hReallocGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeDropGlue := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hDeallocGotDef := by decide
  hDeallocGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hSymNoAllocShim := by decide
  hCodeNoAllocShim := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hSymPrint := by decide
  hSymDispUsize := by decide
  hSymNew := by decide
  hSymLen := by decide
  hSymIsEmpty := by decide
  hSymClear := by decide
  hSymDrop := by decide
  hSymWithCap := by decide
  hSymContains := by decide
  hSymGet := by decide
  hSymRemove := by decide
  hSymInsert := by decide
  hSymRR := by decide
  hSymStderrW := by decide
  hSymStderrRefW := by decide
  hCodeNew := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeLen := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeIsEmpty := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeClear := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeDrop := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeWithCap := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeContains := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeGet := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeRemove := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeInsert := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeRR := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeParseCmd := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeStripPrefix := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeBytesEq := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeSplitOnce := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeParseU64 := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodePrintU64 := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodePrintBool := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeStderrW := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeStderrRefW := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeUnixStderrW := X86.Entails.trans hL hashbrown_unixStderrWriteAll_loaded
  hCodeRustMain := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeBacktrace := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeLangStartClosure := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hTmplDef := by decide
  hTmplRo := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hEmptyCtrlDef := by decide
  hEmptyCtrlRo := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCtrlNe := by decide
  hCtrlAl := by decide
  hCtrlBd := by decide
  hCstDef := by decide
  hCstRo := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCstAlign := by decide
  hSwitchTable := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hPrintU64Str := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hTrueStrRo := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hFalseStrRo := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hNoneStrRo := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hInvalidCmdStrRo := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hTooLongStrRo := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hInvCmdVa := by decide
  hTooLongVa := by decide
  hCmdStrings := hashbrown_cliCmdStringsCtx hL
  hRRDef := by decide
  hCapOvfDef := by decide
  hAllocErrDef := by decide
  hDeallocDef := by decide
  hMemsetDef := by decide
  hMemsetGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hTrueDef := by decide
  hFalseDef := by decide
  hPrintDef := by decide
  hDispDef := by decide
  hStderrRefDef := by decide
  hStderrRefGot := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hStdinDef := by decide
  hReadToEndDef := by decide
  hErrDropDef := by decide
  hNewDef := by decide
  hRemoveDef := by decide
  hStderrWDef := by decide
  hContainsDef := by decide
  hGetDef := by decide
  hIsEmptyDef := by decide
  hInsertDef := by decide
  hDropDef := by decide
  hWithCapDef := by decide
  hLenDef := by decide
  hClearDef := by decide
  hStderrInstDef := by decide

private theorem hashbrown_crtEnv (onExit : ProcessOutcome → Prop) (oom : X86.State → Prop)
    (onFault : String → Prop) {ctx : X86.SepProp} (hL : ctx ⊢ hashbrownCliX86LoadedCtx) :
    HashbrownCrtEnv onExit oom onFault hashbrownBinX86Pl ctx where
  ioEnv := hashbrown_ioEnv onExit oom onFault hL
  hAllocPl := by constructor <;> decide
  hAllocLh := by constructor <;> decide
  hVmPl := by constructor <;> decide
  hMmapSym := by decide
  hMremapSym := by decide
  hMemcpySym := by decide
  hErrnoSym := by decide
  hUnlockSym := by decide
  hAllocDepsCode := X86.Entails.trans hL (by
    unfold mallocngDepsCodeBundle VerifiedLibraries.MuslRustX86.vmCodeBundle
    exact hashbrownCliX86LoadedCtx_extract _)
  hAllocCoreAtoms := X86.Entails.trans hL (by
    unfold VerifiedLibraries.MallocngX86.MallocngX86CoreLoadedAtoms
    exact hashbrownCliX86LoadedCtx_extract _)
  hAllocRodataAtoms := X86.Entails.trans hL (by
    unfold VerifiedLibraries.MallocngX86.MallocngX86RodataLoadedAtoms
    exact hashbrownCliX86LoadedCtx_extract _)
  hPollPl := by constructor <;> first | (constructor <;> decide) | decide
  hSigPl := by constructor <;> decide
  hSignalSym := by decide
  hSigactionSym := by decide
  hSysconfSym := by decide
  hGetauxvalSym := by decide
  hLibcDef := by decide
  hErrnoSym3 := by decide
  hErrnoDef3 := by decide
  hSigaltSym := by decide
  hRetSym := by decide
  hRetDef := by decide
  hPollCode := X86.Entails.trans hL (by
    unfold VerifiedLibraries.MuslRustX86.pollSyscallCodeBundle
    exact hashbrownCliX86LoadedCtx_extract _)
  hSysvSigCode := X86.Entails.trans hL (by
    unfold VerifiedLibraries.MuslRustX86.sysvSignalCodeBundle
    exact hashbrownCliX86LoadedCtx_extract _)
  hSigCode := X86.Entails.trans hL (by
    unfold VerifiedLibraries.MuslRustX86.sigactionCodeBundle
      VerifiedLibraries.MuslRustX86.libcSigactionCodeBundle
    exact hashbrownCliX86LoadedCtx_extract _)
  hSysconfCode := X86.Entails.trans hL (by
    unfold VerifiedLibraries.MuslRustX86.sysconfCodeBundle
    exact hashbrownCliX86LoadedCtx_extract _)
  hGetauxvalCode := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hErrnoCode := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hSigaltCode := X86.Entails.trans hL (by
    unfold VerifiedLibraries.MuslRustX86.sigaltstackCodeBundle
    exact hashbrownCliX86LoadedCtx_extract _)
  hVmCode := X86.Entails.trans hL (by
    unfold VerifiedLibraries.MuslRustX86.vmCodeBundle
    exact hashbrownCliX86LoadedCtx_extract _)
  hMainAddr := by decide
  hCodeMain := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hVtableRo := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hMainDef := by decide
  hRustMainSym := by decide
  hLangStartIntDef := by decide
  hLangStartIntAddr := by decide
  hOnceCallAddr := by decide
  hCodeLs := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hRoPoll := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hRoJtbl := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeOnceCall := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hJtblOnceCall := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hVtableRt := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeRt := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeDrop := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeInit := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hCodeInitClo := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hVtableInit := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hGotPoll := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hGotErrno := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hGotSignal := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hGotSysconf := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hGotSigaction := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hGotOnceCall := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hGotSyscall := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hGotUnwrap := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hGotGetauxval := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hGotSigaltstack := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hGotMunmap := X86.Entails.trans hL (hashbrownCliX86LoadedCtx_extract _)
  hDefPoll := by decide
  hDefErrno := by decide
  hDefSignal := by decide
  hDefSysconf := by decide
  hDefSigaction := by decide
  hDefOnceCall := by decide
  hDefSyscall := by decide
  hDefUnwrap := by decide
  hDefId := by decide
  hDefGetauxval := by decide
  hDefSigaltstack := by decide
  hDefMunmap := by decide
  hMhGot := hashbrown_makeHandlerGotCtx hL

/-! ## 3. Writable & RELRO Data Unpacking Helpers -/

private abbrev hbStderrFileBs : List (BitVec 8) :=
  AtomSep.ObjLink.realizeRODataBytesFor x86RelocArch stderr_FILEAtom hashbrownBinX86Pl

private theorem hbStderrFileBs_unbuffered : UnbufferedFileBytes hbStderrFileBs :=
  ⟨by decide, by decide, by decide, by decide⟩

private theorem roData_realizes_u64 {atom : ObjDataAtom} {pl : LinkPlacement} {addr val : BitVec 64}
    (hAddr : pl.atomAddr atom.id = addr)
    (hok : AtomSep.ObjLink.checkRODataRelocsFor x86RelocArch atom = true)
    (hEq : AtomSep.ObjLink.realizeRODataBytesFor x86RelocArch atom pl = AsmCore.leBytes64 val) :
    RODataAtomLoaded atom pl ⊢ X86.ptsToU64 addr .discarded val := by
  have hReal := AtomSep.ObjLink.roDataAtomLoadedG_realizes_bytes (Prop_ := X86.SepProp)
    x86RelocArch atom pl hok
  dsimp only [AtomSep.IPM.IpmLogic.Entails, AtomSep.IPM.IpmLogic.ptsTo,
    X86.ObjLink.instIpmLogicX86] at hReal
  rw [hAddr, hEq] at hReal
  exact hReal

private theorem rwData_realizes_u64 {atom : ObjDataAtom} {pl : LinkPlacement} {addr val : BitVec 64}
    (hAddr : pl.atomAddr atom.id = addr)
    (hok : AtomSep.ObjLink.checkRODataRelocsFor x86RelocArch atom = true)
    (hEq : AtomSep.ObjLink.realizeRODataBytesFor x86RelocArch atom pl = AsmCore.leBytes64 val) :
    RWDataAtomInit atom pl ⊢ X86.ptsToU64 addr .full val := by
  have hReal := AtomSep.ObjLink.rwDataAtomInitG_realizes_bytes (Prop_ := X86.SepProp)
    x86RelocArch atom pl hok
  dsimp only [AtomSep.IPM.IpmLogic.Entails, AtomSep.IPM.IpmLogic.ptsTo,
    X86.ObjLink.instIpmLogicX86] at hReal
  rw [hAddr, hEq] at hReal
  exact hReal

private theorem rwData_realizes_u32 {atom : ObjDataAtom} {pl : LinkPlacement} {addr : BitVec 64}
    {val : BitVec 32} (hAddr : pl.atomAddr atom.id = addr)
    (hok : AtomSep.ObjLink.checkRODataRelocsFor x86RelocArch atom = true)
    (hEq : AtomSep.ObjLink.realizeRODataBytesFor x86RelocArch atom pl = AsmCore.leBytes32 val) :
    RWDataAtomInit atom pl ⊢ X86.ptsToU32 addr .full val := by
  have hReal := AtomSep.ObjLink.rwDataAtomInitG_realizes_bytes (Prop_ := X86.SepProp)
    x86RelocArch atom pl hok
  dsimp only [AtomSep.IPM.IpmLogic.Entails, AtomSep.IPM.IpmLogic.ptsTo,
    X86.ObjLink.instIpmLogicX86] at hReal
  rw [hAddr, hEq] at hReal
  exact hReal

private theorem bss_u64 {atom : ObjDataAtom} {pl : LinkPlacement} {addr : BitVec 64}
    (hSize : atom.size = 8) (hAddr : pl.atomAddr atom.id = addr) :
    BssDataAtomInit atom pl ⊢ X86.ptsToU64 addr .full 0#64 := by
  have h := bssDataAtomInit_ptsTo (atom := atom) (pl := pl)
  rw [hSize, hAddr, ptsTo_zero_eq_u64] at h
  exact h

private theorem bss_u8 {atom : ObjDataAtom} {pl : LinkPlacement} {addr : BitVec 64}
    (hSize : atom.size = 1) (hAddr : pl.atomAddr atom.id = addr) :
    BssDataAtomInit atom pl ⊢ X86.ptsTo addr .full [0#8] := by
  have h := bssDataAtomInit_ptsTo (atom := atom) (pl := pl)
  rw [hSize, hAddr, ptsTo_zero_eq_u8] at h
  exact h

private theorem bss_threadInfoLock (pl : LinkPlacement) :
    BssDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow11thread_info4LOCKAtom pl ⊢
      X86.ptsToU32 (pl.atomAddr VerifiedLibraries.RustStdX86.threadInfoLockAtomId) .full 0#32 ∗
      X86.ptsTo (pl.atomAddr VerifiedLibraries.RustStdX86.threadInfoLockAtomId + 4#64) .full [0#8] := by
  have h := bssDataAtomInit_ptsTo
    (atom := VerifiedLibraries.RustStdX86.rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow11thread_info4LOCKAtom)
    (pl := pl)
  have hSz : VerifiedLibraries.RustStdX86.rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow11thread_info4LOCKAtom.size = 8 := by decide
  rw [hSz, ptsTo_zero_split _ (k := 4) (by omega) (by omega), ptsTo_zero_eq_u32] at h
  refine X86.Entails.trans h (X86.sepConj_mono_right _ ?_)
  rw [ptsTo_zero_split _ (k := 1) (by omega) (by omega), ptsTo_zero_eq_u8]
  exact X86.sepConj_elim_left _ _

private theorem bss_stderrLockUnlocked :
    BssDataAtomInit stderrInstanceDataAtom hashbrownBinX86Pl ⊢
      StderrLockUnlocked (hashbrownBinX86Pl.symAddr stderrInstanceSym) := by
  have h := bssDataAtomInit_ptsTo (atom := stderrInstanceDataAtom) (pl := hashbrownBinX86Pl)
  have hSz : stderrInstanceDataAtom.size = 24 := by decide
  have hAddr : hashbrownBinX86Pl.atomAddr stderrInstanceDataAtom.id =
      hashbrownBinX86Pl.symAddr stderrInstanceSym := by decide
  rw [hSz, hAddr] at h
  refine X86.Entails.trans h ?_
  unfold StderrLockUnlocked
  rw [ptsTo_zero_split _ (k := 8) (by omega) (by omega), ptsTo_zero_eq_u64]
  refine X86.sepConj_mono_right _ ?_
  rw [ptsTo_zero_split _ (k := 4) (by omega) (by omega), ptsTo_zero_eq_u32]
  refine X86.sepConj_mono_right _ ?_
  have hAdd12 : (hashbrownBinX86Pl.symAddr stderrInstanceSym + 8#64) + 4#64 =
      hashbrownBinX86Pl.symAddr stderrInstanceSym + 12#64 := by bv_omega
  rw [hAdd12, ptsTo_zero_split _ (k := 4) (by omega) (by omega), ptsTo_zero_eq_u32]
  refine X86.sepConj_mono_right _ ?_
  have hAdd16 : (hashbrownBinX86Pl.symAddr stderrInstanceSym + 12#64) + 4#64 =
      hashbrownBinX86Pl.symAddr stderrInstanceSym + 16#64 := by bv_omega
  rw [hAdd16, ptsTo_zero_eq_u64]
  exact X86.Entails.rfl

private theorem errnoOwn_dup_self (tp : BitVec 64) :
    ErrnoOwn tp ⊢ VerifiedLibraries.MuslRustX86.TlsSelfPtr tp ∗ ErrnoOwn tp := by
  unfold ErrnoOwn
  exact X86.Entails.trans
    (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup (VerifiedLibraries.MuslRustX86.TlsSelfPtr tp))))
    (by sep_perm)

/-! ## 4. Main & Exit Writable Globals Bundle -/

private abbrev hbStartInitCtx : X86.SepProp :=
  CodeAtomLoaded libc_start_initAtom hashbrownBinX86Pl ∗
  CodeAtomLoaded crti_init_s3Atom hashbrownBinX86Pl ∗
  CodeAtomLoaded crtn_init_s3Atom hashbrownBinX86Pl ∗
  GotSlotFrozen hashbrownBinX86Pl (.sym "__init_array_start" true) ∗
  GotSlotFrozen hashbrownBinX86Pl (.sym "__init_array_end" true) ∗
  (CodeAtomLoaded do_initAtom hashbrownBinX86Pl ∗
   GotSlotFrozen hashbrownBinX86Pl (.sym "__register_frame_info" true))

private abbrev hbExitFiniCtx : X86.SepProp :=
  CodeAtomLoaded libc_exit_finiAtom hashbrownBinX86Pl ∗
  CodeAtomLoaded crti_fini_s4Atom hashbrownBinX86Pl ∗
  CodeAtomLoaded crtn_fini_s4Atom hashbrownBinX86Pl ∗
  GotSlotFrozen hashbrownBinX86Pl (.sym "__fini_array_end" true) ∗
  GotSlotFrozen hashbrownBinX86Pl (.sym "__fini_array_start" true) ∗
  (CodeAtomLoaded do_finiAtom hashbrownBinX86Pl ∗
   GotSlotFrozen hashbrownBinX86Pl (.sym "__cxa_finalize" true) ∗
   GotSlotFrozen hashbrownBinX86Pl (.sym "__deregister_frame_info" true))

private abbrev hbStartInitPre : X86.SepProp :=
  X86.ptsToU64 (hashbrownBinX86Pl.symAddr "__init_array_start") .discarded
    (hashbrownBinX86Pl.atomAddr do_initAtomId) ∗
  BssDataAtomInit initialized_1729Atom hashbrownBinX86Pl

private abbrev hbStartInitPost : X86.SepProp :=
  X86.ptsToU64 (hashbrownBinX86Pl.symAddr "__init_array_start") .discarded
    (hashbrownBinX86Pl.atomAddr do_initAtomId) ∗
  X86.ptsTo (hashbrownBinX86Pl.atomAddr VerifiedLibraries.MuslRustX86.initialized_1729AtomId) .full [1#8]

private abbrev hbFiniPre : X86.SepProp :=
  X86.ptsToU64 (hashbrownBinX86Pl.symAddr "__fini_array_start") .discarded
    (hashbrownBinX86Pl.atomAddr do_finiAtomId) ∗
  BssDataAtomInit finalized_1738Atom hashbrownBinX86Pl

private abbrev hbStdioStaticWritable : X86.SepProp :=
  X86.ptsToU64 (hashbrownBinX86Pl.atomAddr ofl_headAtomId) .full 0#64 ∗
  X86.ptsToU64 (hashbrownBinX86Pl.symAddr "__stdin_used") .full 0#64 ∗
  X86.ptsToU64 (hashbrownBinX86Pl.symAddr "__stdout_used") .full 0#64 ∗
  X86.ptsToU64 (hashbrownBinX86Pl.symAddr "__stderr_used") .full
    (hashbrownBinX86Pl.atomAddr stderr_FILEAtom.id) ∗
  X86.ptsTo (hashbrownBinX86Pl.atomAddr stderr_FILEAtom.id) .full hbStderrFileBs

private abbrev hbStdioPre : X86.SepProp :=
  X86.ptsTo (hashbrownBinX86Pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
  hbStdioStaticWritable

/-- All writable globals owned by `main`, `__libc_exit_fini`, and `__stdio_exit` (excluding the
    `.tbss` `threadCurrentIdSym` slot installed by `__init_tls` and `__libc + 3` from
    `LibcPostInitCtx`). -/
private abbrev hbMainBodyWritable : X86.SepProp :=
  X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsCounterAtomId) .full 0#64 ∗
  X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsMainTidAtomId) .full 0#64 ∗
  X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsPageSizeAtomId) .full 0#64 ∗
  X86.ptsTo (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsNeedAltstackAtomId) .full [0#8] ∗
  X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsMainAltstackAtomId) .full 0#64 ∗
  X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsArgcAtomId) .full 0#64 ∗
  X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsArgvAtomId) .full 0#64 ∗
  X86.ptsToU32 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsCleanupAtomId) .full 3#32 ∗
  X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsExitingTidAtomId) .full 0#64 ∗
  X86.ptsToU64 (hashbrownBinX86Pl.symAddr VerifiedLibraries.RustStdX86.globalPanicCountSym) .full 0#64 ∗
  X86.ptsToU32 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.threadInfoLockAtomId) .full 0#32 ∗
  X86.ptsTo (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.threadInfoLockAtomId + 4#64) .full [0#8] ∗
  X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.threadInfoSpinAtomId) .full 0#64 ∗
  X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.threadInfoRootAtomId) .full 0#64 ∗
  X86.ptsTo (VerifiedLibraries.RustStdX86.outputCaptureUsedAddr hashbrownBinX86Pl) .full [0#8] ∗
  RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtom hashbrownBinX86Pl ∗
  RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtom hashbrownBinX86Pl ∗
  StderrLockUnlocked (hashbrownBinX86Pl.symAddr stderrInstanceSym) ∗
  X86.ptsTo (hashbrownBinX86Pl.atomAddr VerifiedLibraries.MallocngX86.malloc_contextAtomId) .full
    (List.replicate VerifiedLibraries.Mallocng.Pure.MALLOC_CONTEXT_BYTES 0#8) ∗
  X86.ptsTo (hashbrownBinX86Pl.atomAddr VerifiedLibraries.MallocngX86.malloc_lockAtomId) .full
    (List.replicate 4 0#8) ∗
  VerifiedLibraries.MuslRustX86.MuslSigactionGlobals hashbrownBinX86Pl ∗
  hbFiniPre ∗
  hbStdioStaticWritable

private theorem hashbrown_carve_split :
    (hashbrownCliX86LoadedCtx ∗ hashbrownCliX86WritableInit) ⊢ |==> (
      crtWithTlsCodeBundle hashbrownBinX86Pl ∗
      hbStartInitCtx ∗ hbExitFiniCtx ∗
      stdioExitCodeBundle hashbrownBinX86Pl ∗
      hashbrownCliX86LoadedCtx ∗
      X86.ptsTo hashbrownCliX86PhdrVaddr .discarded hashbrownCliX86PhdrBytes ∗
      X86.ptsTo 0x2689b0#64 .discarded hashbrownBinX86PtTlsInitBytes ∗
      MuslRustX86CrtGlobalsInit hashbrownBinX86Pl ∗
      hbStartInitPre ∗
      hbMainBodyWritable ∗
      X86.emp) := by
  have hLoadedAll : hashbrownCliX86LoadedCtx ⊢
      crtWithTlsCodeBundle hashbrownBinX86Pl ∗
      hbStartInitCtx ∗ hbExitFiniCtx ∗
      stdioExitCodeBundle hashbrownBinX86Pl ∗
      hashbrownCliX86LoadedCtx ∗
      X86.ptsTo hashbrownCliX86PhdrVaddr .discarded hashbrownCliX86PhdrBytes ∗
      X86.ptsTo 0x2689b0#64 .discarded hashbrownBinX86PtTlsInitBytes ∗
      RODataAtomLoaded initAtom hashbrownBinX86Pl ∗
      RODataAtomLoaded finiAtom hashbrownBinX86Pl := by
    unfold crtWithTlsCodeBundle
      VerifiedLibraries.MuslRustX86.crtCoreCodeBundle
      VerifiedLibraries.MuslRustX86.stage2CoreCodeBundle
      VerifiedLibraries.MuslRustX86.exitCoreCodeBundle
      VerifiedLibraries.MuslRustX86.initLibcWithTlsCodeBundle
      VerifiedLibraries.MuslRustX86.initLibcCoreCodeBundle
      VerifiedLibraries.MuslRustX86.initTlsWithTlsCodeBundle
      VerifiedLibraries.MuslRustX86.initTlsCodeBundle
      stdioExitCodeBundle
    exact hashbrownCliX86LoadedCtx_extract _
  have hInitArr : RODataAtomLoaded initAtom hashbrownBinX86Pl ⊢
      X86.ptsToU64 (hashbrownBinX86Pl.symAddr "__init_array_start") .discarded
        (hashbrownBinX86Pl.atomAddr do_initAtomId) :=
    roData_realizes_u64 (by decide) (by decide) (by decide)
  have hFiniArr : RODataAtomLoaded finiAtom hashbrownBinX86Pl ⊢
      X86.ptsToU64 (hashbrownBinX86Pl.symAddr "__fini_array_start") .discarded
        (hashbrownBinX86Pl.atomAddr do_finiAtomId) :=
    roData_realizes_u64 (by decide) (by decide) (by decide)
  have hWritableRaw : hashbrownCliX86WritableInit ⊢
      MuslRustX86CrtGlobalsInit hashbrownBinX86Pl ∗
      BssDataAtomInit initialized_1729Atom hashbrownBinX86Pl ∗
      BssDataAtomInit finalized_1738Atom hashbrownBinX86Pl ∗
      BssDataAtomInit ofl_headAtom hashbrownBinX86Pl ∗
      BssDataAtomInit stdio_exit_stderr_usedAtom hashbrownBinX86Pl ∗
      BssDataAtomInit stderr_usedAtom hashbrownBinX86Pl ∗
      RWDataAtomInit stderr_stderr_usedAtom hashbrownBinX86Pl ∗
      RWDataAtomInit stderr_FILEAtom hashbrownBinX86Pl ∗
      BssDataAtomInit VerifiedLibraries.RustStdX86.rNvNvMNtNtCsiaXzZB6mOEP_3std6thread2idNtB4_8ThreadId3new7COUNTERAtom hashbrownBinX86Pl ∗
      BssDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtCsiaXzZB6mOEP_3std6thread11main_thread4MAIN_0Atom hashbrownBinX86Pl ∗
      BssDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp9PAGE_SIZE_0Atom hashbrownBinX86Pl ∗
      BssDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp13NEED_ALTSTACK_0Atom hashbrownBinX86Pl ∗
      BssDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp13MAIN_ALTSTACK_0Atom hashbrownBinX86Pl ∗
      BssDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtNtNtCsiaXzZB6mOEP_3std3sys4args4unix3imp4ARGC_0Atom hashbrownBinX86Pl ∗
      BssDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtNtNtCsiaXzZB6mOEP_3std3sys4args4unix3imp4ARGV_0Atom hashbrownBinX86Pl ∗
      RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNvNtCsiaXzZB6mOEP_3std2rt7cleanup7CLEANUPAtom hashbrownBinX86Pl ∗
      BssDataAtomInit VerifiedLibraries.RustStdX86.rNvNvNtNtCsiaXzZB6mOEP_3std3sys4exit18unique_thread_exit17EXITING_THREAD_IDAtom hashbrownBinX86Pl ∗
      BssDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom hashbrownBinX86Pl ∗
      BssDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow11thread_info4LOCKAtom hashbrownBinX86Pl ∗
      BssDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow11thread_info9SPIN_LOCKAtom hashbrownBinX86Pl ∗
      BssDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow11thread_info11THREAD_INFO_0Atom hashbrownBinX86Pl ∗
      BssDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtCsiaXzZB6mOEP_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom hashbrownBinX86Pl ∗
      RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtom hashbrownBinX86Pl ∗
      RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtom hashbrownBinX86Pl ∗
      BssDataAtomInit stderrInstanceDataAtom hashbrownBinX86Pl ∗
      BssDataAtomInit VerifiedLibraries.MallocngX86.malloc_contextAtom hashbrownBinX86Pl ∗
      BssDataAtomInit VerifiedLibraries.MallocngX86.malloc_lockAtom hashbrownBinX86Pl ∗
      (BssDataAtomInit handler_setAtom hashbrownBinX86Pl ∗
       BssDataAtomInit unmask_doneAtom hashbrownBinX86Pl ∗
       BssDataAtomInit eintr_valid_flagAtom hashbrownBinX86Pl) := by
    unfold MuslRustX86CrtGlobalsInit
    exact hashbrownCliX86WritableInit_extract _
  have hStderrFile : RWDataAtomInit stderr_FILEAtom hashbrownBinX86Pl ⊢
      X86.ptsTo (hashbrownBinX86Pl.atomAddr stderr_FILEAtom.id) .full hbStderrFileBs := by
    have hReal := AtomSep.ObjLink.rwDataAtomInitG_realizes_bytes (Prop_ := X86.SepProp)
      x86RelocArch stderr_FILEAtom hashbrownBinX86Pl (by decide)
    exact hReal
  have hMallocCtx : BssDataAtomInit VerifiedLibraries.MallocngX86.malloc_contextAtom hashbrownBinX86Pl ⊢
      X86.ptsTo (hashbrownBinX86Pl.atomAddr VerifiedLibraries.MallocngX86.malloc_contextAtomId) .full
        (List.replicate VerifiedLibraries.Mallocng.Pure.MALLOC_CONTEXT_BYTES 0#8) := by
    have h := bssDataAtomInit_ptsTo (atom := VerifiedLibraries.MallocngX86.malloc_contextAtom)
      (pl := hashbrownBinX86Pl)
    exact h
  have hMallocLock : BssDataAtomInit VerifiedLibraries.MallocngX86.malloc_lockAtom hashbrownBinX86Pl ⊢
      X86.ptsTo (hashbrownBinX86Pl.atomAddr VerifiedLibraries.MallocngX86.malloc_lockAtomId) .full
        (List.replicate 4 0#8) := by
    have h := bssDataAtomInit_ptsTo (atom := VerifiedLibraries.MallocngX86.malloc_lockAtom)
      (pl := hashbrownBinX86Pl)
    exact h
  have hLoadedStep :
      (crtWithTlsCodeBundle hashbrownBinX86Pl ∗
       hbStartInitCtx ∗ hbExitFiniCtx ∗
       stdioExitCodeBundle hashbrownBinX86Pl ∗
       hashbrownCliX86LoadedCtx ∗
       X86.ptsTo hashbrownCliX86PhdrVaddr .discarded hashbrownCliX86PhdrBytes ∗
       X86.ptsTo 0x2689b0#64 .discarded hashbrownBinX86PtTlsInitBytes ∗
       RODataAtomLoaded initAtom hashbrownBinX86Pl ∗
       RODataAtomLoaded finiAtom hashbrownBinX86Pl) ⊢
      (crtWithTlsCodeBundle hashbrownBinX86Pl ∗
       hbStartInitCtx ∗ hbExitFiniCtx ∗
       stdioExitCodeBundle hashbrownBinX86Pl ∗
       hashbrownCliX86LoadedCtx ∗
       X86.ptsTo hashbrownCliX86PhdrVaddr .discarded hashbrownCliX86PhdrBytes ∗
       X86.ptsTo 0x2689b0#64 .discarded hashbrownBinX86PtTlsInitBytes ∗
       X86.ptsToU64 (hashbrownBinX86Pl.symAddr "__init_array_start") .discarded
         (hashbrownBinX86Pl.atomAddr do_initAtomId) ∗
       X86.ptsToU64 (hashbrownBinX86Pl.symAddr "__fini_array_start") .discarded
         (hashbrownBinX86Pl.atomAddr do_finiAtomId)) := by
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono hInitArr hFiniArr)))))))
  have hWritableStep : hashbrownCliX86WritableInit ⊢
      MuslRustX86CrtGlobalsInit hashbrownBinX86Pl ∗
      BssDataAtomInit initialized_1729Atom hashbrownBinX86Pl ∗
      BssDataAtomInit finalized_1738Atom hashbrownBinX86Pl ∗
      X86.ptsToU64 (hashbrownBinX86Pl.atomAddr ofl_headAtomId) .full 0#64 ∗
      X86.ptsToU64 (hashbrownBinX86Pl.symAddr "__stdin_used") .full 0#64 ∗
      X86.ptsToU64 (hashbrownBinX86Pl.symAddr "__stdout_used") .full 0#64 ∗
      X86.ptsToU64 (hashbrownBinX86Pl.symAddr "__stderr_used") .full
        (hashbrownBinX86Pl.atomAddr stderr_FILEAtom.id) ∗
      X86.ptsTo (hashbrownBinX86Pl.atomAddr stderr_FILEAtom.id) .full hbStderrFileBs ∗
      X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsCounterAtomId) .full 0#64 ∗
      X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsMainTidAtomId) .full 0#64 ∗
      X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsPageSizeAtomId) .full 0#64 ∗
      X86.ptsTo (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsNeedAltstackAtomId) .full [0#8] ∗
      X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsMainAltstackAtomId) .full 0#64 ∗
      X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsArgcAtomId) .full 0#64 ∗
      X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsArgvAtomId) .full 0#64 ∗
      X86.ptsToU32 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsCleanupAtomId) .full 3#32 ∗
      X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.lsExitingTidAtomId) .full 0#64 ∗
      X86.ptsToU64 (hashbrownBinX86Pl.symAddr VerifiedLibraries.RustStdX86.globalPanicCountSym) .full 0#64 ∗
      (X86.ptsToU32 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.threadInfoLockAtomId) .full 0#32 ∗
       X86.ptsTo (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.threadInfoLockAtomId + 4#64) .full [0#8]) ∗
      X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.threadInfoSpinAtomId) .full 0#64 ∗
      X86.ptsToU64 (hashbrownBinX86Pl.atomAddr VerifiedLibraries.RustStdX86.threadInfoRootAtomId) .full 0#64 ∗
      X86.ptsTo (VerifiedLibraries.RustStdX86.outputCaptureUsedAddr hashbrownBinX86Pl) .full [0#8] ∗
      RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtom hashbrownBinX86Pl ∗
      RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtom hashbrownBinX86Pl ∗
      StderrLockUnlocked (hashbrownBinX86Pl.symAddr stderrInstanceSym) ∗
      X86.ptsTo (hashbrownBinX86Pl.atomAddr VerifiedLibraries.MallocngX86.malloc_contextAtomId) .full
        (List.replicate VerifiedLibraries.Mallocng.Pure.MALLOC_CONTEXT_BYTES 0#8) ∗
      X86.ptsTo (hashbrownBinX86Pl.atomAddr VerifiedLibraries.MallocngX86.malloc_lockAtomId) .full
        (List.replicate 4 0#8) ∗
      VerifiedLibraries.MuslRustX86.MuslSigactionGlobals hashbrownBinX86Pl := by
    refine X86.Entails.trans hWritableRaw ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.sepConj_mono (bss_u64 (by decide) (by decide)) ?_
    refine X86.sepConj_mono (bss_u64 (by decide) (by decide)) ?_
    refine X86.sepConj_mono (bss_u64 (by decide) (by decide)) ?_
    refine X86.sepConj_mono (rwData_realizes_u64 (by decide) (by decide) (by decide)) ?_
    refine X86.sepConj_mono hStderrFile ?_
    refine X86.sepConj_mono (bss_u64 (by decide) (by decide)) ?_
    refine X86.sepConj_mono (bss_u64 (by decide) (by decide)) ?_
    refine X86.sepConj_mono (bss_u64 (by decide) (by decide)) ?_
    refine X86.sepConj_mono (bss_u8 (by decide) (by decide)) ?_
    refine X86.sepConj_mono (bss_u64 (by decide) (by decide)) ?_
    refine X86.sepConj_mono (bss_u64 (by decide) (by decide)) ?_
    refine X86.sepConj_mono (bss_u64 (by decide) (by decide)) ?_
    refine X86.sepConj_mono (rwData_realizes_u32 (by decide) (by decide) (by decide)) ?_
    refine X86.sepConj_mono (bss_u64 (by decide) (by decide)) ?_
    refine X86.sepConj_mono (bss_u64 (by decide) (by decide)) ?_
    refine X86.sepConj_mono (bss_threadInfoLock hashbrownBinX86Pl) ?_
    refine X86.sepConj_mono (bss_u64 (by decide) (by decide)) ?_
    refine X86.sepConj_mono (bss_u64 (by decide) (by decide)) ?_
    refine X86.sepConj_mono (bss_u8 (by decide) (by decide)) ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.sepConj_mono bss_stderrLockUnlocked ?_
    refine X86.sepConj_mono hMallocCtx ?_
    refine X86.sepConj_mono hMallocLock ?_
    exact muslSigactionGlobals_init hashbrownBinX86Pl
  refine X86.Entails.trans (X86.sepConj_mono (X86.Entails.trans hLoadedAll hLoadedStep) hWritableStep) ?_
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  dsimp only [hbStartInitPre, hbMainBodyWritable, hbFiniPre, hbStdioStaticWritable]
  rw [X86.sepConj_emp]
  sep_perm

/-! ## 5. Closed Whole-Binary Theorem (`hashbrown_cli_x86_universal_proof`) -/

public theorem hashbrown_cli_x86_universal_proof : HashbrownCliX86UniversalStmt := by
  obtain ⟨img, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := hashbrownCliX86_parse_ok
  have hentry' : img.entry = hashbrownBinX86Pl.atomAddr crt1_text_s0AtomId := by
    rw [hentry]; decide
  have hBrkMin : VerifiedLibraries.Mallocng.Pure.PURE_MMAP_MIN_ADDR ≤ img.brkStart.toNat := by
    unfold imageWellFormed ElfImage.WellFormedFor entryInExecRegionFor x86ElfCfg at hwf
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨⟨⟨⟨⟨_, _⟩, _⟩, ⟨_, ⟨r, hr_mem, hr_props⟩⟩⟩, _⟩, hall⟩
    have hr_brk := hall r hr_mem
    have hEntryGe : VerifiedLibraries.Mallocng.Pure.PURE_MMAP_MIN_ADDR ≤ img.entry.toNat := by
      rw [hentry']; decide
    omega
  have hBrkLim : img.brkStart.toNat + 2 ^ 40 ≤ X86_USER_VA_LIMIT.toNat := by
    have hMin : STACK_BASE_MIN = 2 ^ 38 := rfl
    have hLim : X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := by decide
    omega
  have hplCrt : MuslRustX86CrtPlacementCore hashbrownBinX86Pl := by
    constructor <;> first | (constructor <;> decide) | decide
  have hplTls : MuslRustX86PtTlsPlacement hashbrownBinX86Pl := by
    constructor <;> first | (constructor <;> decide) | decide
  have hplMisc : MuslRustX86MiscPlacement hashbrownBinX86Pl := by
    constructor <;> decide
  have hPtTls : HasPtTls hashbrownCliX86PhdrBytes 9 hashbrownCliX86PhdrVaddr 5 0x2689b0#64
      hashbrownBinX86PtTlsInitBytes.length 0x50 :=
    hasPtTls_of_check (by decide)
  let tp : BitVec 64 := staticTpWithTls hashbrownBinX86Pl 0x50
  have hTidAddr : (tp - BitVec.ofNat 64 0x50) + BitVec.ofNat 64 0x48 =
      tp + hashbrownBinX86Pl.symAddr VerifiedLibraries.RustStdX86.threadCurrentIdSym := by
    dsimp only [tp]; decide
  let mainSpec : ProcessInputs → BitVec 64 → FnSpec := fun inputs sp =>
    let lines := splitLines inputs.stdin
    let tooLong := lines.any (·.length > MaxLineLen)
    let exitCode32 : BitVec 32 := if tooLong then 1#32 else 0#32
    let outExp := if tooLong then [] else (evalLines lines).1
    let errExp := if tooLong then bytesOfString "error: line too long\n" else (evalLines lines).2
    let auxvPtr := execveAuxvPtr sp inputs
    let auxvPairs := execveAuxvEntries inputs hashbrownCliX86PhdrVaddr 56 9
      (hashbrownBinX86Pl.atomAddr crt1_text_s0AtomId)
    let randPtr := execveRandomAddr inputs
    { cc := VerifiedLibraries.MuslRustX86.sysv6Cc
      stackNeed := 16 + (16416 + 240)
      lm := .erased
      tls := none
      spec :=
        { cc := ccSysv6
          pre := fun args =>
            match args with
            | .int .w64 a0 :: .int .w64 a1 :: _ =>
              ⌜a0 = (BitVec.ofNat 32 inputs.argv.length).zeroExtend 64 ∧ a1 = sp + 8#64⌝ ∗
              X86.fsBaseOwn tp ∗
              LibcPostInitCtx (hashbrownBinX86Pl.symAddr "__libc") auxvPtr 0#8 ∗
              AuxvMem auxvPtr auxvPairs ∗
              X86.ptsTo randPtr .discarded inputs.init.auxv.randomBytes ∗
              VerifiedLibraries.MuslRustX86.TlsSelfPtr tp ∗
              X86.ptsTo (hashbrownBinX86Pl.symAddr "__libc" + 1#64) .discarded [0#8] ∗
              HashbrownMainWritable hashbrownBinX86Pl tp ∗
              ErrnoOwn tp ∗
              X86.brkOwn img.brkStart img.brkStart ∗
              X86.physMemOwn inputs.init.physMemAvail ∗
              X86.vaSlotsAt .gib64 (X86.x86VaInitSupply .gib64) ∗
              X86.sigStateOwn (fun _ => {}) {} 0#64 0#64 ∗
              X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
              hbFiniPre ∗ hbStdioPre ∗ X86.fsOwn .full (initFsState inputs).entries
            | _ => ⌜False⌝
          post := fun _ rets =>
            ⌜rets = [.int .w64 (exitCode32.signExtend 64)]⌝ ∗
            hbFiniPre ∗ hbStdioPre ∗
            X86.stdoutOwn outExp ∗ X86.stderrOwn errExp ∗
            X86.fsOwn .full (initFsState inputs).entries } }
  let finiSpec : ProcessInputs → FnSpec := fun _ =>
    voidTransformFnSpec hbFiniPre
      (X86.ptsToU64 (hashbrownBinX86Pl.symAddr "__fini_array_start") .discarded
         (hashbrownBinX86Pl.atomAddr do_finiAtomId) ∗
       X86.ptsTo (hashbrownBinX86Pl.atomAddr VerifiedLibraries.MuslRustX86.finalized_1738AtomId) .full [1#8])
      32
  let stdioSpec : ProcessInputs → FnSpec := fun _ =>
    stdioExitStderrUnbufferedBytesFnSpec
      (hashbrownBinX86Pl.symAddr "__libc")
      (hashbrownBinX86Pl.atomAddr ofl_headAtomId)
      (hashbrownBinX86Pl.symAddr "__stdin_used")
      (hashbrownBinX86Pl.symAddr "__stdout_used")
      (hashbrownBinX86Pl.symAddr "__stderr_used")
      (hashbrownBinX86Pl.atomAddr stderr_FILEAtom.id)
      .full .full .full .full .full hbStderrFileBs
  refine X86.Process.ElfRunsTo.toBaseline ?_
  refine VerifiedLibraries.MuslRustX86.crt_elfRunsTo_of_carve_static_with_tls_vm .gib64
    (img := img) (pl := hashbrownBinX86Pl)
    (LoadedCtx := hashbrownCliX86LoadedCtx)
    (WritableInit := hashbrownCliX86WritableInit)
    (MainWritableInit := hbMainBodyWritable)
    (startInitCtx := hbStartInitCtx)
    (startInitPre := hbStartInitPre)
    (startInitPost := hbStartInitPost)
    (finiCtx := hbExitFiniCtx)
    (finiPre := hbFiniPre)
    (stdioCtx := stdioExitCodeBundle hashbrownBinX86Pl)
    (stdioPre := hbStdioPre)
    (mainCtx := hashbrownCliX86LoadedCtx)
    (startInitStackNeed := 40)
    (extraFrame := fun _ => X86.emp)
    (finiSpec := finiSpec)
    (stdioSpec := stdioSpec)
    (mainSpec := mainSpec)
    (phdrVaddr := hashbrownCliX86PhdrVaddr)
    (tdataVaddr := 0x2689b0#64)
    (ePhnum := 9) (tlsIdx := 5) (memsz := 0x50)
    (phdrBytes := hashbrownCliX86PhdrBytes)
    (tdataBytes := hashbrownBinX86PtTlsInitBytes)
    hparse hentry' hphdr hphent hphnum hbrk hplCrt hplTls
    (fun _ h => h.1)
    hPtTls (by decide)
    (fun _ _ hp hl => hashbrownCliX86_carve_static hp hl)
    (fun _ _ => hashbrown_carve_split)
    (fun inputs s0 hpre hs0 => by
      have hProps := loadState_state_props hpre.1 hbrk hs0
      have hBds := ElfInitCore.execve_nat_bounds_for
        (cfg := x86ElfCfg) (assump := x86Assumptions) (by decide) hpre.1
      have hSpEq : s0.regs.get .rsp = execveInitialSp inputs := hProps.2.2.2.1
      have hSpNat : (s0.regs.get .rsp).toNat = execveInitialSpNat inputs := by
        rw [hSpEq]; exact hBds.2.2.2.2.2.2.1
      dsimp only [mainSpec, finiSpec, stdioSpec, voidTransformFnSpec,
        stdioExitStderrUnbufferedBytesFnSpec]
      have hNeed : Nat.max (48 + Nat.max (Nat.max 40 (16 + (16416 + 240))) (16 + Nat.max 32 64))
          (480 + 32) + 8 = 16728 := by decide
      have hSpace : execveStackBaseNat inputs + 0x5fe000 ≤ execveInitialSpNat inputs := hBds.2.2.2.1
      omega)
    (fun inputs _ =>
      libc_start_init_do_init_fnSpecAt .discarded rfl hplCrt (by decide) (by decide) (by decide))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun inputs _ => by
      rw [show hashbrownBinX86Pl.symAddr "__libc_exit_fini" =
        hashbrownBinX86Pl.atomAddr libc_exit_finiAtomId by decide]
      exact libc_exit_fini_do_fini_fnSpecAt .discarded rfl hplCrt.toMuslRustX86ExitPlacementCore
        (by decide) (by decide) (by decide) (by decide))
    (fun _ _ => X86.Entails.rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun inputs _ => by
      rw [show hashbrownBinX86Pl.symAddr "__stdio_exit" =
        hashbrownBinX86Pl.atomAddr stdio_exitAtomId by decide]
      exact stdio_exit_stderr_unbuffered_bytes_fnSpecAt
        (hashbrownBinX86Pl.atomAddr stderr_FILEAtom.id) .full .full .full .full .full
        hbStderrFileBs rfl hplMisc (by decide) hbStderrFileBs_unbuffered)
    (fun _ _ => by dsimp only [hbStdioPre, hbStdioStaticWritable, stdioSpec, stdioExitStderrUnbufferedBytesFnSpec]; sep_perm)
    (fun _ _ => rfl)
    (fun inputs sp hpre => by
      -- Close `FnSpecAt` for `mainSpec inputs sp` using `hashbrownCli_c_main_fnSpecAt`
      let auxvPtr := execveAuxvPtr sp inputs
      let auxvPairs := execveAuxvEntries inputs hashbrownCliX86PhdrVaddr 56 9
        (hashbrownBinX86Pl.atomAddr crt1_text_s0AtomId)
      let randPtr := execveRandomAddr inputs
      let dynCtx := HashbrownMainDynCtx hashbrownBinX86Pl tp auxvPtr randPtr auxvPairs
        inputs.init.auxv.randomBytes 0#8
      let fullCtx := hashbrownCliX86LoadedCtx ∗ dynCtx
      haveI : X86.SepPersistent fullCtx :=
        @X86.sepPersistent_sepConj _ _ inferInstance
          (sepPersistent_hashbrownMainDynCtx _ _ _ _ _ _ _)
      have hEnv : HashbrownCrtEnv (HashbrownCliPost inputs.stdin) (fun _ => False) (fun _ => False)
          hashbrownBinX86Pl fullCtx :=
        hashbrown_crtEnv _ _ _ (X86.sepConj_elim_left _ _)
      have hDyn : fullCtx ⊢ dynCtx := X86.sepConj_elim_right _ _
      have hAuxvValid : AuxvValidFor x86Assumptions inputs.init.auxv := hpre.1.2.1.1
      have hRandLen : inputs.init.auxv.randomBytes.length = 16 := hAuxvValid.1
      have hRandUnique := VerifiedLibraries.MuslRustX86.execveAuxvEntries_atRandom_unique inputs
        hashbrownCliX86PhdrVaddr 56 9 (hashbrownBinX86Pl.atomAddr crt1_text_s0AtomId) hAuxvValid
      have hMinLe := VerifiedLibraries.MuslRustX86.execveAuxvEntries_minSigStkSz_le inputs
        hashbrownCliX86PhdrVaddr 56 9 (hashbrownBinX86Pl.atomAddr crt1_text_s0AtomId) hAuxvValid
      have hMainOk := hashbrownCli_c_main_fnSpecAt (ctx := fullCtx) hEnv
        tp img.brkStart auxvPtr randPtr
        ((BitVec.ofNat 32 inputs.argv.length).zeroExtend 64) (sp + 8#64)
        auxvPairs inputs.init.auxv.randomBytes 0#8 inputs.stdin inputs.init.physMemAvail
        hDyn hpre.2.1 hpre.2.2 hBrkMin hBrkLim hRandLen hRandUnique hMinLe
      intro rb retAddr cap hAl hDf hCap
      have hRun := X86.reaches_frame
        (hbFiniPre ∗ hbStdioPre ∗ X86.fsOwn .full (initFsState inputs).entries)
        (hMainOk rb retAddr cap hAl hDf hCap)
      dsimp only [mainSpec, cMainFnSpec, tlsRes, readCallConvArgs, VerifiedLibraries.MuslRustX86.sysv6Cc,
        mkX86Cc, x86LocEnv, List.map] at hRun ⊢
      refine X86.Reaches.bupd_left
        (Q := (fullCtx ∗ X86.fsBaseOwnAt .discarded tp ∗ x86V4Arch.ditInv .erased ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (⌜rb.readReg64 .rdi = (BitVec.ofNat 32 inputs.argv.length).zeroExtend 64 ∧
            rb.readReg64 .rsi = sp + 8#64⌝ ∗
           HashbrownMainWritable hashbrownBinX86Pl tp ∗ ErrnoOwn tp ∗
           X86.brkOwn img.brkStart img.brkStart ∗ X86.physMemOwn inputs.init.physMemAvail ∗
           X86.vaSlotsAt .gib64 (X86.x86VaInitSupply .gib64) ∗
           X86.sigStateOwn (fun _ => {}) {} 0#64 0#64 ∗
           X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [])) ∗
          (hbFiniPre ∗ hbStdioPre ∗ X86.fsOwn .full (initFsState inputs).entries))
        (by
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ X86.fsBaseOwn tp ∗ _) ?_
          refine X86.Entails.trans
            (X86.sepConj_mono_left _ (X86.fsBaseOwn_persist tp))
            (X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_))
          refine X86.Entails.trans
            (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup (X86.fsBaseOwnAt .discarded tp)))) ?_
          dsimp only [fullCtx, dynCtx, HashbrownMainDynCtx, auxvPtr, auxvPairs, randPtr,
            VerifiedLibraries.MuslRustX86.TlsSelfPtr, CaseStudies.Hashbrown.X86.TlsSelfPtr]
          sep_perm) ?_
      refine X86.Reaches.mono_post (fun pc' => ?_) hRun
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ⌜pc' = retAddr⌝ ∗
          ((∃ₛ rb' : X86Regs,
              ⌜SysvPreserved VerifiedLibraries.MuslRustX86.sysv6Cc rb rb'⌝ ∗
              X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
              X86.stackBytes (rb.readReg64 .rsp) cap ∗
              (⌜readCallConvRets VerifiedLibraries.MuslRustX86.sysv6Cc rb' =
                 [.int .w64 ((if (splitLines inputs.stdin).any (·.length > MaxLineLen) then 1#32 else 0#32).signExtend 64)]⌝ ∗
               X86.stdoutOwn (if (splitLines inputs.stdin).any (·.length > MaxLineLen) then [] else (evalLines (splitLines inputs.stdin)).1) ∗
               X86.stderrOwn (if (splitLines inputs.stdin).any (·.length > MaxLineLen) then bytesOfString "error: line too long\n" else (evalLines (splitLines inputs.stdin)).2))) ∗
           (hbFiniPre ∗ hbStdioPre ∗ X86.fsOwn .full (initFsState inputs).entries))) ?_
      refine X86.sepConj_mono_right _ ?_
      rw [X86.sepExists_sepConj_left]
      refine X86.sepExists_mono fun rb' => ?_
      sep_perm)
    (fun inputs sp hpre => by
      dsimp only [mainSpec, tlsRes, readCallConvArgs, VerifiedLibraries.MuslRustX86.sysv6Cc,
        mkX86Cc, x86LocEnv, List.map]
      have hAuxvValid : AuxvValidFor x86Assumptions inputs.init.auxv := hpre.1.2.1.1
      have hStack := X86.Entails.trans
        (X86.Entails.of_eq (X86.pers_dup (ExecveStackLayout sp inputs hashbrownCliX86PhdrVaddr 56 9
          (hashbrownBinX86Pl.atomAddr crt1_text_s0AtomId))))
        (X86.sepConj_mono
          (VerifiedLibraries.MuslRustX86.execveStackLayout_muslAuxvMem sp inputs hashbrownCliX86PhdrVaddr 56 9
            (hashbrownBinX86Pl.atomAddr crt1_text_s0AtomId) hAuxvValid)
          ExecveStackLayout.random_ptsTo)
      have hTbss : X86.ptsTo (tp - BitVec.ofNat 64 0x50) .full
          (hashbrownBinX86PtTlsInitBytes ++ List.replicate (0x50 - hashbrownBinX86PtTlsInitBytes.length) 0#8) ⊢
          X86.ptsToU64 (tp + hashbrownBinX86Pl.symAddr VerifiedLibraries.RustStdX86.threadCurrentIdSym) .full 0#64 := by
        rw [← hTidAddr]
        exact tbss_u64_zero_extract tp hashbrownBinX86PtTlsInitBytes 0x50 0x48
          (by decide) (by decide) (by decide)
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ExecveStackLayout sp inputs hashbrownCliX86PhdrVaddr 56 9 (hashbrownBinX86Pl.atomAddr crt1_text_s0AtomId) ∗
            LibcPostInitCtx (hashbrownBinX86Pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 ∗
            ErrnoOwn tp ∗
            X86.ptsTo (tp - BitVec.ofNat 64 0x50) .full
              (hashbrownBinX86PtTlsInitBytes ++ List.replicate (0x50 - hashbrownBinX86PtTlsInitBytes.length) 0#8) ∗
            _) ?_
      refine X86.Entails.trans (X86.sepConj_mono hStack
        (X86.sepConj_mono (libcPostInitCtx_need_locks _ _ _)
        (X86.sepConj_mono (errnoOwn_dup_self tp)
        (X86.sepConj_mono hTbss X86.Entails.rfl)))) ?_
      refine X86.Entails.trans (by
        dsimp only [tp, HashbrownMainWritable, VerifiedLibraries.RustStdX86.lsGlobalsPre,
          hbMainBodyWritable, hbStdioPre]
        sep_perm :
        _ ⊢ (X86.fsBaseOwn tp ∗
             LibcPostInitCtx (hashbrownBinX86Pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 ∗
             AuxvMem (execveAuxvPtr sp inputs)
               (execveAuxvEntries inputs hashbrownCliX86PhdrVaddr 56 9 (hashbrownBinX86Pl.atomAddr crt1_text_s0AtomId)) ∗
             X86.ptsTo (execveRandomAddr inputs) .discarded inputs.init.auxv.randomBytes ∗
             VerifiedLibraries.MuslRustX86.TlsSelfPtr tp ∗
             X86.ptsTo (hashbrownBinX86Pl.symAddr "__libc" + 1#64) .discarded [0#8] ∗
             HashbrownMainWritable hashbrownBinX86Pl tp ∗
             ErrnoOwn tp ∗
             X86.brkOwn img.brkStart img.brkStart ∗
             X86.physMemOwn inputs.init.physMemAvail ∗
             X86.vaSlotsAt .gib64 (X86.x86VaInitSupply .gib64) ∗
             X86.sigStateOwn (fun _ => {}) {} 0#64 0#64 ∗
             X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
             hbFiniPre ∗ hbStdioPre ∗ X86.fsOwn .full (initFsState inputs).entries) ∗
            (hbStartInitPost ∗ X86.gsBaseOwn 0#64 ∗ X86.fdCredit (AsmCore.FsState.maxOpenFds - 3) ∗
             ExecveStackLayout sp inputs hashbrownCliX86PhdrVaddr 56 9 (hashbrownBinX86Pl.atomAddr crt1_text_s0AtomId) ∗
             LibcPostInitCtx (hashbrownBinX86Pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8)) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      rw [show x86V4Arch.ditInv .erased = X86.emp from rfl, X86.emp_sepConj, X86.emp_sepConj]
      refine X86.sepForall_intro fun rbMain => X86.sepImp_intro ?_
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) ?_
      refine X86.pure_sepConj_elim_left fun ⟨hrdi, hrsi, _⟩ => ?_
      exact X86.pure_sepConj_intro_left ⟨hrdi, hrsi⟩ X86.Entails.rfl)
    (fun inputs sp rbMain retCode _ _ _ _ => by
      dsimp only [mainSpec]
      refine X86.pure_sepConj_elim_left fun hret => ?_
      have hCode : retCode =
          (if (splitLines inputs.stdin).any (·.length > MaxLineLen) then 1#32 else 0#32).signExtend 64 := by
        have := congrArg List.head? hret
        simp only [List.head?_cons, Option.some.injEq, Val.int.injEq, heq_eq_eq] at this
        exact this.2
      let tooLong := (splitLines inputs.stdin).any (·.length > MaxLineLen)
      let outExp := if tooLong then [] else (evalLines (splitLines inputs.stdin)).1
      let errExp := if tooLong then bytesOfString "error: line too long\n"
        else (evalLines (splitLines inputs.stdin)).2
      refine X86.Entails.trans ?_
        (X86.sepExists_intro _ outExp)
      refine X86.Entails.trans ?_
        (X86.sepExists_intro _ errExp)
      refine X86.Entails.trans ?_
        (X86.sepExists_intro _ Dfrac.full)
      refine X86.Entails.trans ?_
        (X86.sepExists_intro _ (initFsState inputs).entries)
      refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl
      intro fs _
      dsimp only [HashbrownCliPost, outExp, errExp, tooLong] at hCode ⊢
      rw [hCode]
      split <;> exact ⟨by decide, rfl, rfl, rfl⟩)

end CaseStudies.Hashbrown.Proofs.X86
