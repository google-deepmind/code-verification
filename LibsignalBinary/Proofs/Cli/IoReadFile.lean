/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.IoReadHelpers
import LibsignalBinary.Proofs.Runtime.FileIo
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5IoReadFileDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-! # `libsignal_cli_io::read_file` Proofs (`LibsignalBinary.Proofs.Cli.IoReadFile`) — [LibsignalBinary](../../../README.md) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.IoReadFile
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded MachineRegs
  ptsTo ptsToU32 ptsToU64 ptsToUninit tpidrOwn fdOwn fsTreeOwn emp OPEN_AUX_MASK
  ValidRelFilePath cStringOfBytes fsResolveTargetIno? fsTreePathHasMode
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (errno_locationAtom ErrnoOwn errnoLocationSpec errno_location_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap stdioOpenTok muslOpenRdonlySpec muslCloseSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.FileIo (musl_open_rdonly_in_runtime_ctx musl_close_in_runtime_ctx)
open LibsignalBinary.Proofs.Cli.IoBase (ioReadFileAtom ioFinishGrowAtom readFileSym
  IoPlacement IoLoadedCtx ErrnoValOwn errnoValOwn_entails_errnoOwn
  muslOpenEnoentValSpec musl_open_enoent_val_ok muslReadFileSpec musl_read_file_sym_ok)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
  remGrowPhys remGrowSteps remGrowPhys_init remGrowSteps_init_slots RustVecU8Buf
  chunk_read_to_uninit4096 rustVecU8Buf_zero_prepend out24_to_uninit
  readFileMissingSpec readFileExistingSpec bv_sub_of_le64 bv_add_nat64 bv_shl1_nat64
  fd_slt_zero_false)
open LibsignalBinary.Proofs.Cli.IoReadHelpers (drop_length_append ptsToUninit_4096_split
  cap_eq_zero_of_bv bv_init_cur bv_min_cap bv_min_next rem_nil_of_chunk_zero newCap_dbl_or_max
  finishGrowVecSpec io_finish_grow_vec_atom_ok memcpyAppendVecSpec memcpy_append_vec_sym_ok
  deallocVecBufSpec io_dealloc_vec_buf_ok)
open ProofLib.V4 (SymId Val V4Fn wpBlockTerm)
open ProofLib.Core.V5 (MidProg MidFn)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64AtomHints FrameChunksAbLayout arm64V4Arch aapcs64CallConv
  checkArm64Atom fnUsesTlsBase isLiveAtomOffset
  AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  Arm64AbiLowerSoundTermNoTpidrWith
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (Arm64ProgLinked Arm64ExtSound arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_sret_first fnSpecAt_of_abiCallOk_gpr
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1)
open GeneratedLean.VDec.CliV5IoReadFileDecomp (cliIoReadFile_cc cliIoReadFile_ccTable
  cliIoReadFile_hints cliIoReadFile_l1)

abbrev rdDesc (ino : InodeId) (cloexec : Bool) (off : Nat) : FdEntry :=
  { ino := ino, accMode := .rdonly, append := false,
    cloexec := cloexec, offset := off }

/-! ## 1. Dead-Error-Block Certificate for `read_file` -/

private def rfKillHints (h : Arm64AtomHints) (deadIds : List Nat) : Arm64AtomHints :=
  { h with
    callees := h.callees.filter fun c => c.sym != 7
    blocks := h.blocks.mapIdx fun i b =>
      if i ∈ deadIds then { b with insnsLen := 0, dead := true } else b }

private def rfKillFn (fn : V4Fn) (deadIds : List Nat) : V4Fn :=
  { fn with blocks := fn.blocks.mapIdx fun i b =>
      if i ∈ deadIds then { b with ops := [], term := .unreachable } else b }

private def rfHints : Arm64AtomHints := rfKillHints cliIoReadFile_hints [35, 36]
private def rfL1 : V4Fn := rfKillFn cliIoReadFile_l1 [35, 36]
private def rfL2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased rfL1 ProofLib.V4.L2.L2Hints.default

private theorem rf_atom_ok :
    checkArm64Atom ioReadFileAtom cliIoReadFile_ccTable rfHints rfL1 = true := by
  decide +kernel

private theorem rf_noTls : fnUsesTlsBase rfL1 = false := by
  decide +kernel

private theorem rf_veneers_loaded {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : IoPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded ioReadFileAtom rfHints pl := by
  refine Entails.trans (AtomSep.affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr _ hLive => ?_)
  have hrel : r.offset = 132 ∨ r.offset = 140 ∨ r.offset = 156 ∨ r.offset = 228 ∨
      r.offset = 240 ∨ r.offset = 360 ∨ r.offset = 432 ∨ r.offset = 496 ∨ r.offset = 504 ∨
      r.offset = 560 ∨ r.offset = 568 :=
    (by decide : ∀ r ∈ ioReadFileAtom.relocs,
      r.offset = 132 ∨ r.offset = 140 ∨ r.offset = 156 ∨ r.offset = 228 ∨
      r.offset = 240 ∨ r.offset = 360 ∨ r.offset = 432 ∨ r.offset = 496 ∨ r.offset = 504 ∨
      r.offset = 560 ∨ r.offset = 568) r hr
  rcases hrel with h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact hpl.ven_read_file_open
  · rw [h]; exact hpl.ven_read_file_errno1
  · rw [h]; exact hpl.ven_read_file_errno2
  · rw [h]; exact hpl.ven_read_file_read
  · rw [h]; exact hpl.ven_read_file_errno3
  · rw [h]; exact hpl.ven_read_file_memcpy
  · rw [h]; exact hpl.ven_read_file_fg
  · rw [h]; exact hpl.ven_read_file_dealloc
  · rw [h]; exact hpl.ven_read_file_close
  · rw [h] at hLive; simp [isLiveAtomOffset, rfHints, rfKillHints, cliIoReadFile_hints] at hLive
  · rw [h] at hLive; simp [isLiveAtomOffset, rfHints, rfKillHints, cliIoReadFile_hints] at hLive

/-! ## 2. Local V5 Helpers & Layout Arithmetic -/

private abbrev regsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | _ => default

private abbrev gprPre (spec : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  spec.pre (regsOfGpr xs)

private abbrev gprPost (spec : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  spec.post (regsOfGpr xs) (regsOfGpr rs)

private def rfSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "open"
  | 1 => pl.symAddr "__errno_location"
  | 2 => pl.symAddr "read"
  | 3 => pl.symAddr "memcpy"
  | 4 => pl.atomAddr ioFinishGrowAtom.id
  | 5 => pl.symAddr rustDeallocSym
  | 6 => pl.symAddr "close"
  | _ => pl.atomAddr ioReadFileAtom.id

private theorem rf_resolveTarget_sym_zero (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem rf_resolveTarget_atom_zero (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  bv_omega

private theorem rf_callees_eq : rfHints.callees =
    [{ sym := 0, target := .sym "open" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
     { sym := 1, target := .sym "__errno_location" false, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv },
     { sym := 2, target := .sym "read" false, addend := 0, ccId := 3, stackNeed := 0, flavor := .sysv },
     { sym := 3, target := .sym "memcpy" false, addend := 0, ccId := 3, stackNeed := 0, flavor := .sysv },
     { sym := 4, target := .atom ioFinishGrowAtom.id 0, addend := 0, ccId := 4, stackNeed := 0, flavor := .sysv },
     { sym := 5, target := .sym rustDeallocSym false, addend := 0, ccId := 5, stackNeed := 0, flavor := .sysv },
     { sym := 6, target := .sym "close" false, addend := 0, ccId := 6, stackNeed := 0, flavor := .sysv }] := rfl

private theorem rf_ab0_props {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayout rfHints.frameSize rfHints.chunks ab)
    (hBnd : (ab 0).toNat + 8224 ≤ 2 ^ 64) :
    (ab 0).toNat % 16 = 0 ∧
    (ab 0 + 8192#64) ≠ 0#64 ∧
    (ab 0 + 8192#64).toNat % 8 = 0 ∧
    (ab 0 + 8192#64).toNat + 24 ≤ 2 ^ 64 ∧
    (ab 0 + 4096#64).toNat + 4096 ≤ 2 ^ 64 := by
  rcases hLay with ⟨sp0, hsp16, rfl⟩
  have hab0 : ProofLib.Arm64.V4.frameChunksAb sp0 rfHints.frameSize rfHints.chunks 0 =
      sp0 - 8320#64 := by
    have h1 : ProofLib.Arm64.V4.frameChunksAb sp0 rfHints.frameSize rfHints.chunks 0 =
        sp0 + BitVec.ofInt 64 (-8320) := rfl
    rw [h1]; bv_omega
  rw [hab0] at hBnd ⊢
  have hmod16 : (sp0 - 8320#64).toNat % 16 = 0 := by bv_omega
  have hadd4096 : (sp0 - 8320#64 + 4096#64).toNat = (sp0 - 8320#64).toNat + 4096 := by
    rw [BitVec.toNat_add, show (4096#64 : BitVec 64).toNat = 4096 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hadd8192 : (sp0 - 8320#64 + 8192#64).toNat = (sp0 - 8320#64).toNat + 8192 := by
    rw [BitVec.toNat_add, show (8192#64 : BitVec 64).toNat = 8192 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨hmod16, ?_, by omega, by omega, by omega⟩
  intro hz
  have : (sp0 - 8320#64 + 8192#64).toNat = 0 := by rw [hz]; rfl
  omega

private theorem rf_alloca_split (a : BitVec 64) :
    ptsToUninit a 8224 =
      (ptsToUninit a 4096 ∗ ptsToUninit (a + 4096#64) 4096 ∗
        ptsToUninit (a + 8192#64) 24 ∗ ptsToUninit (a + 8216#64) 8) := by
  have h1 : ptsToUninit a 8224 = (ptsToUninit a 4096 ∗ ptsToUninit (a + 4096#64) 4128) := by
    conv => lhs; rw [show (8224 : Nat) = 4096 + 4128 from rfl]
    exact AtomSep.ptsToUninit_add (by decide)
  have h2 : ptsToUninit (a + 4096#64) 4128 =
      (ptsToUninit (a + 4096#64) 4096 ∗ ptsToUninit (a + 8192#64) 32) := by
    conv => lhs; rw [show (4128 : Nat) = 4096 + 32 from rfl]
    have ha : (a + 4096#64) + BitVec.ofNat 64 4096 = a + 8192#64 := by bv_omega
    simpa [ha] using AtomSep.ptsToUninit_add (addr := a + 4096#64) (m := 4096) (n := 32) (by decide)
  have h3 : ptsToUninit (a + 8192#64) 32 =
      (ptsToUninit (a + 8192#64) 24 ∗ ptsToUninit (a + 8216#64) 8) := by
    conv => lhs; rw [show (32 : Nat) = 24 + 8 from rfl]
    have ha : (a + 8192#64) + BitVec.ofNat 64 24 = a + 8216#64 := by bv_omega
    simpa [ha] using AtomSep.ptsToUninit_add (addr := a + 8192#64) (m := 24) (n := 8) (by decide)
  rw [h1, h2, h3]

private theorem rf_buf4096_split32 (a : BitVec 64) :
    ptsToUninit a 4096 =
      (ptsToUninit a 32 ∗ ptsToUninit (a + 32#64) 8 ∗ ptsToUninit (a + 40#64) 4056) := by
  have h1 : ptsToUninit a 4096 = (ptsToUninit a 32 ∗ ptsToUninit (a + 32#64) 4064) := by
    conv => lhs; rw [show (4096 : Nat) = 32 + 4064 from rfl]
    exact AtomSep.ptsToUninit_add (by decide)
  have h2 : ptsToUninit (a + 32#64) 4064 =
      (ptsToUninit (a + 32#64) 8 ∗ ptsToUninit (a + 40#64) 4056) := by
    conv => lhs; rw [show (4064 : Nat) = 8 + 4056 from rfl]
    have ha : (a + 32#64) + BitVec.ofNat 64 8 = a + 40#64 := by bv_omega
    simpa [ha] using AtomSep.ptsToUninit_add (addr := a + 32#64) (m := 8) (n := 4056) (by decide)
  rw [h1, h2]

private theorem rf_restore32 (a : BitVec 64) :
    (ptsToUninit a 32 ∗ ptsToU64 (a + 32#64) .full 0#64 ∗ ptsToUninit (a + 40#64) 4056) ⊢
      |==> ptsToUninit a 4096 := by
  rw [rf_buf4096_split32 a]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (AtomSep.ptsTo_uninit_of_full (a + 32#64) (leBytes64 0#64)))) ?_
  refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_r _ _)) ?_
  refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
  change _ ⊢ ptsToUninit a 32 ∗ ptsToUninit (a + 32#64) 8 ∗ ptsToUninit (a + 40#64) 4056
  sep_perm

private theorem rf_cpath_to_uninit4096 (a : BitVec 64) (pathBytes : List (BitVec 8))
    (hlen : pathBytes.length < 4096) :
    (ptsTo a .full (pathBytes ++ [0#8]) ∗
      ptsToUninit (a + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length)) ⊢
      |==> ptsToUninit a 4096 := by
  have hsplit : ptsToUninit a 4096 =
      (ptsToUninit a (pathBytes ++ [0#8]).length ∗
        ptsToUninit (a + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length)) := by
    have hl : (pathBytes ++ [0#8]).length = pathBytes.length + 1 := by simp
    have h4096 : (4096 : Nat) = (pathBytes.length + 1) + (4095 - pathBytes.length) := by omega
    have ha : a + BitVec.ofNat 64 (pathBytes.length + 1) = a + BitVec.ofNat 64 pathBytes.length + 1#64 := by
      bv_omega
    rw [hl, h4096, AtomSep.ptsToUninit_add (by omega), ha]
  rw [hsplit]
  refine Entails.trans (sepConj_mono_left _ (AtomSep.ptsTo_uninit_of_full a (pathBytes ++ [0#8]))) ?_
  exact AtomSep.bupd_frame_r _ _

private theorem rf_sret_split3 (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 24 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8) := by
  have h1 : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16) := by
    conv => lhs; rw [show (24 : Nat) = 8 + 16 from rfl]
    exact AtomSep.ptsToUninit_add (by decide)
  have h2 : ptsToUninit (sretPtr + 8#64) 16 =
      (ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8) := by
    conv => lhs; rw [show (16 : Nat) = 8 + 8 from rfl]
    have ha : (sretPtr + 8#64) + BitVec.ofNat 64 8 = sretPtr + 16#64 := by bv_omega
    simpa [ha] using AtomSep.ptsToUninit_add (addr := sretPtr + 8#64) (m := 8) (n := 8) (by decide)
  rw [h1, h2]

private theorem rf_bit31_zero_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 31) :
    x &&& 2147483648#64 = 0#64 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases hi31 : i = 31
  · subst hi31
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow hx, Bool.false_and]
  · have hm : (2147483648#64 : BitVec 64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 31) i = false
      rw [Nat.testBit_two_pow]; simp [Ne.symm hi31]
    rw [hm, Bool.and_false]

private theorem rf_bit63_zero_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x &&& 9223372036854775808#64 = 0#64 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases hi63 : i = 63
  · subst hi63
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow hx, Bool.false_and]
  · have hm : (9223372036854775808#64 : BitVec 64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 63) i = false
      rw [Nat.testBit_two_pow]; simp [Ne.symm hi63]
    rw [hm, Bool.and_false]

private theorem rf_bupd_blk {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {blkId : ProofLib.V4.BlockId} {args : List Val} {Pre Q : SepProp}
    (hPost : ∀ vs, (|==> post vs) ⊢ post vs)
    (hAbs : ProofLib.Core.V5.blockAbsorbsBupd rfL2 8 blkId true = true)
    (hUpd : Pre ⊢ |==> Q)
    (hCont : Q ⊢ wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
      .erased ext {} rfL2 ab post tailPost (fun o _ => onExit o) blkId args) :
    Pre ⊢ wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
      .erased ext {} rfL2 ab post tailPost (fun o _ => onExit o) blkId args :=
  Entails.trans hUpd (Entails.trans (AtomSep.bupd_mono hCont)
    (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch) (P := P) (fuel := 8)
      (fun _ vs => hPost vs) hAbs))

private theorem rf_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [hPers : SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {maxCallee : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded ioReadFileAtom pl)
    (hpl : IoPlacement pl)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hSymAddr : ext.symAddr = rfSymAddr pl)
    (hCcTable : ext.callConvs = cliIoReadFile_ccTable)
    (hStackLe : ∀ d ∈ rfHints.callees, stackOf d.sym ≤ maxCallee)
    (hStack7 : stackOf 7 = 8320 + maxCallee) :
    Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 7
        { fn := rfL2, cc := 0, abPred := FrameChunksAbLayout rfHints.frameSize rfHints.chunks })
      ext stackOf .sysv := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded ioReadFileAtom rfHints pl := rf_veneers_loaded hpl
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := cliIoReadFile_cc)
    (show ext.callConvs.lookup 0 = some cliIoReadFile_cc by rw [hCcTable]; decide) ?_
  intro envCtx hSym _ hConv hCalls
  have hAddr7 : ext.symAddr 7 = pl.atomAddr ioReadFileAtom.id := by
    rw [hSymAddr]; rfl
  rw [hAddr7, hStack7]
  have hLowerL1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
      onExit ioReadFileAtom pl ctx cliIoReadFile_ccTable cliIoReadFile_cc
      rfHints rfL1 envCtx maxCallee (fun d => stackOf d.sym)
      (hcc := by decide) (hPres := fun _ h => h) (hNoTls := rf_noTls)
      (hCode := hcode) (hVen := hVen) (hChk := rf_atom_ok)
      (hStackLe := hStackLe)
      (hCalls := by
        intro desc calleeCc sig spec hmem hLook hSig hCall
        rw [rf_callees_eq] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (first | rw [rf_resolveTarget_sym_zero] | rw [rf_resolveTarget_atom_zero]
           refine ⟨rfl, ?_⟩
           simpa [hSym, hSymAddr, rfSymAddr] using
             hCalls _ _ calleeCc sig spec (by rw [hCcTable]; exact hLook) hSig hCall))
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := rfL2) (fnLo := rfL1)
    (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers rfL1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLowerL1

/-! ## 3. Shared V5 Prologue & Path-Copy Loop (Blocks 0–7) -/

private theorem rf_scan_loop {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {rest : SepProp}
    (hPost : ∀ vs, (|==> post vs) ⊢ post vs)
    (sretPtr pathPtr : BitVec 64) (dqPath : Dfrac) (totalLen : Nat)
    (hTot : totalLen < 4096) :
    ∀ (rem pre : List (BitVec 8)),
      rem ≠ [] → 0#8 ∉ rem → pre.length + rem.length = totalLen →
      ((ptsTo (ab 0) .full (pre ++ rem) ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 totalLen) (4096 - totalLen) ∗
          ptsToUninit (ab 0 + 4096#64) 4096 ∗
          ptsTo pathPtr dqPath (pre ++ rem) ∗ rest) ⊢
        wpBlockTerm
          (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
          .erased ext {} rfL2 ab post tailPost (fun o _ => onExit o) 6
          [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 totalLen), .int .w64 (ab 0 + 8224#64)]) →
      (ptsTo (pathPtr + BitVec.ofNat 64 pre.length) dqPath rem ∗
        |==> (ptsTo (ab 0) .full pre ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 pre.length) (4096 - pre.length) ∗
          ptsToUninit (ab 0 + 4096#64) 4096 ∗
          ptsTo pathPtr dqPath pre ∗ rest)) ⊢
      wpBlockTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
        .erased ext {} rfL2 ab post tailPost (fun o _ => onExit o) 4
        [.int .w64 sretPtr,
         .int .w64 (pathPtr + BitVec.ofNat 64 pre.length),
         .int .w64 (BitVec.ofNat 64 totalLen),
         .int .w64 (ab 0 + 8224#64),
         .int .w64 (ab 0 + 4096#64),
         .int .w64 (ab 0 + BitVec.ofNat 64 pre.length),
         .int .w64 (BitVec.ofNat 64 rem.length)] := by
  intro rem
  induction rem with
  | nil => intro _ hne; exact absurd rfl hne
  | cons b tail ih =>
    intro pre _ hnnul hlen hk
    have hb_ne : b ≠ 0#8 := fun h => hnnul (List.mem_cons.mpr (.inl h.symm))
    have hnnul_tail : 0#8 ∉ tail := fun h => hnnul (List.mem_cons_of_mem b h)
    have hlen_cons : pre.length + (tail.length + 1) = totalLen := by simpa using hlen
    have hsplit_src : ptsTo (pathPtr + BitVec.ofNat 64 pre.length) dqPath (b :: tail) =
        (ptsTo (pathPtr + BitVec.ofNat 64 pre.length) dqPath [b] ∗
         ptsTo (pathPtr + BitVec.ofNat 64 pre.length + 1#64) dqPath tail) := by
      have h := AtomSep.ptsTo_append (addr := pathPtr + BitVec.ofNat 64 pre.length) (dq := dqPath)
        (bs1 := [b]) (bs2 := tail) (by simp; omega)
      simpa using h
    have hmerge_src : (ptsTo pathPtr dqPath pre ∗ ptsTo (pathPtr + BitVec.ofNat 64 pre.length) dqPath [b]) =
        ptsTo pathPtr dqPath (pre ++ [b]) :=
      (AtomSep.ptsTo_append (addr := pathPtr) (dq := dqPath) (bs1 := pre) (bs2 := [b])
        (by simp; omega)).symm
    have hmerge_dst : (ptsTo (ab 0) .full pre ∗ ptsTo (ab 0 + BitVec.ofNat 64 pre.length) .full [b]) =
        ptsTo (ab 0) .full (pre ++ [b]) :=
      (AtomSep.ptsTo_append (addr := ab 0) (dq := .full) (bs1 := pre) (bs2 := [b])
        (by simp; omega)).symm
    have hsrc_next : pathPtr + BitVec.ofNat 64 pre.length + 1#64 =
        pathPtr + BitVec.ofNat 64 (pre ++ [b]).length := by
      simp only [List.length_append, List.length_singleton]; bv_omega
    have hdst_next : ab 0 + BitVec.ofNat 64 pre.length + 1#64 =
        ab 0 + BitVec.ofNat 64 (pre ++ [b]).length := by
      simp only [List.length_append, List.length_singleton]; bv_omega
    have hscr_split : ptsToUninit (ab 0 + 4096#64) 4096 =
        (ptsToUninit (ab 0 + 4096#64) 1 ∗ ptsToUninit (ab 0 + 4096#64 + 1#64) 4095) := by
      conv => lhs; rw [show (4096 : Nat) = 1 + 4095 from rfl]
      exact AtomSep.ptsToUninit_add (by decide)
    rw [hsplit_src]
    prog_enter; prog_steps 2
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (pathPtr + BitVec.ofNat 64 pre.length) dqPath [b] ∗
        ptsTo (pathPtr + BitVec.ofNat 64 pre.length + 1#64) dqPath tail) ∗
      |==> (ptsTo (ab 0) .full pre ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 pre.length) (4096 - pre.length) ∗
        ptsToUninit (ab 0 + 4096#64) 4096 ∗
        ptsTo pathPtr dqPath pre ∗ rest)) ?_
    refine Entails.trans (AtomSep.bupd_frame_l _ _) ?_
    refine Entails.trans (AtomSep.bupd_mono ?_)
      (ProofLib.Arm64.V5.instElimBupdArm64WpOpsStore P ext {} ab (fun o _ => onExit o) ..).elim_bupd
    rw [hscr_split]
    prog_steps_block
    have hb_ne32 : (BitVec.zeroExtend 32 b == 0#32) = false := by
      rw [Bool.eq_false_iff]; intro h
      have h' := beq_iff_eq.mp h
      have hz := congrArg BitVec.toNat h'
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))] at hz
      exact hb_ne (BitVec.eq_of_toNat_eq hz)
    prog_branch_false by simpa [BitVec.zeroExtend_eq_setWidth] using hb_ne32
    -- Block 5: store `b` into `ab 0 + pre.length`, decrement `rem.length`
    have hdst_split : ptsToUninit (ab 0 + BitVec.ofNat 64 pre.length) (4096 - pre.length) =
        (ptsToUninit (ab 0 + BitVec.ofNat 64 pre.length) 1 ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 pre.length + 1#64) (4095 - pre.length)) := by
      conv => lhs; rw [show 4096 - pre.length = 1 + (4095 - pre.length) from by omega]
      exact AtomSep.ptsToUninit_add (by omega)
    rw [hdst_split]
    prog_enter; prog_steps_block
    have hscr_restore :
        (ptsTo (ab 0 + 4096#64) .full [b] ∗ ptsToUninit (ab 0 + 4096#64 + 1#64) 4095) ⊢
          |==> ptsToUninit (ab 0 + 4096#64) 4096 := by
      rw [hscr_split]
      refine Entails.trans (sepConj_mono_left _ (AtomSep.ptsTo_uninit_of_full (ab 0 + 4096#64) [b])) ?_
      exact AtomSep.bupd_frame_r _ _
    cases tail with
    | nil =>
      simp only [List.length_nil, Nat.zero_add] at hlen_cons
      prog_branch_false by simp
      refine rf_bupd_blk hPost (by decide) ?_ (by simpa [hlen_cons] using hk)
      have hdst1 : ab 0 + BitVec.ofNat 64 pre.length + 1#64 = ab 0 + BitVec.ofNat 64 (pre.length + 1) := by
        bv_omega
      have henc : Val.encodeLE .w8 (.int .w8 b) = [b] := rfl
      refine Entails.trans (by
        rw [henc, ← hmerge_src, ← hmerge_dst, hdst1]
        simp only [AtomSep.ptsTo_nil, show 4095 - pre.length = 4096 - (pre.length + 1) by omega]
        sep_cancel : _ ⊢
        (ptsTo (ab 0 + 4096#64) .full [b] ∗ ptsToUninit (ab 0 + 4096#64 + 1#64) 4095) ∗
        (ptsTo (ab 0) .full (pre ++ [b]) ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (pre.length + 1)) (4096 - (pre.length + 1)) ∗
          ptsTo pathPtr dqPath (pre ++ [b]) ∗ rest)) ?_
      refine Entails.trans (sepConj_mono_left _ hscr_restore) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      simp only [hlen_cons]; sep_perm
    | cons b2 tail2 =>
      simp only [List.length_cons] at hlen_cons
      have hsub1 : BitVec.ofNat 64 (b :: b2 :: tail2).length - 1#64 =
          BitVec.ofNat 64 (b2 :: tail2).length := by
        simp only [List.length_cons]
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          bv_sub_of_le64 (by omega) (by omega), Nat.add_sub_cancel]
      prog_branch_true by
        simp only [List.length_cons, bne_iff_ne, ne_eq]
        intro hz
        have htn := congrArg BitVec.toNat hz
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tail2.length + 1 + 1 < 2 ^ 64)] at htn
        change tail2.length + 1 + 1 = 1 at htn; omega
      rw [hsrc_next, hdst_next, hsub1]
      have hih := ih (pre ++ [b]) (List.cons_ne_nil b2 tail2) hnnul_tail
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        (by simpa [List.append_assoc] using hk)
      refine Entails.trans ?_ hih
      have henc : Val.encodeLE .w8 (.int .w8 b) = [b] := rfl
      refine Entails.trans (by
        rw [henc, ← hmerge_src, ← hmerge_dst]
        simp only [List.length_append, List.length_singleton,
          show 4095 - pre.length = 4096 - (pre.length + 1) by omega]
        sep_perm : _ ⊢
        ptsTo (pathPtr + BitVec.ofNat 64 (pre ++ [b]).length) dqPath (b2 :: tail2) ∗
        ((ptsTo (ab 0 + 4096#64) .full [b] ∗ ptsToUninit (ab 0 + 4096#64 + 1#64) 4095) ∗
          (ptsTo (ab 0) .full (pre ++ [b]) ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 (pre ++ [b]).length) (4096 - (pre ++ [b]).length) ∗
            ptsTo pathPtr dqPath (pre ++ [b]) ∗ rest))) ?_
      refine sepConj_mono_right _ ?_
      refine Entails.trans (sepConj_mono_left _ hscr_restore) ?_
      exact Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))

private theorem rf_prologue_to_open {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {rest : SepProp}
    (hPost : ∀ vs, (|==> post vs) ⊢ post vs)
    (sretPtr pathPtr : BitVec 64) (dqPath : Dfrac) (pathBytes : List (BitVec 8))
    (hlen : pathBytes.length < 4096) (hnnul : 0#8 ∉ pathBytes) (hne : pathBytes ≠ [])
    (hk : (ptsTo (ab 0) .full (pathBytes ++ [0#8]) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length) ∗
        ptsToUninit (ab 0 + 4096#64) 4096 ∗
        ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗
        ptsTo pathPtr dqPath pathBytes ∗ rest) ⊢
      wpBlockTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
        .erased ext {} rfL2 ab post tailPost (fun o _ => onExit o) 7
        [.int .w64 (ab 0 + 8224#64), .int .w64 sretPtr]) :
    (ptsToUninit (ab 0) 8224 ∗ ptsTo pathPtr dqPath pathBytes ∗ rest) ⊢
      ProofLib.V4.wpFnTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
        .erased ext {} rfL2 ab post tailPost (fun o _ => onExit o)
        [.int .w64 sretPtr, .int .w64 pathPtr, .int .w64 (BitVec.ofNat 64 pathBytes.length)] := by
  have hpos : 1 ≤ pathBytes.length := by
    cases pathBytes with | nil => exact absurd rfl hne | cons _ _ => simp
  have hlen64 : pathBytes.length < 2 ^ 64 := by omega
  have h4096_add32 : (ab 0 + 4096#64) + 32#64 = ab 0 + 4128#64 := by bv_omega
  rw [rf_alloca_split (ab 0), rf_buf4096_split32 (ab 0), rf_buf4096_split32 (ab 0 + 4096#64)]
  rw [h4096_add32]
  prog_enter; prog_steps_block
  prog_branch_true by
    rw [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]
    change pathBytes.length ≤ 4095; omega
  -- B2: `pathBytes.length == 0` is false
  prog_enter; prog_steps_block
  have hne0_bv : (BitVec.ofNat 64 pathBytes.length == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro hz
    have := cap_eq_zero_of_bv hlen64 (beq_iff_eq.mp hz); omega
  prog_branch_false by exact hne0_bv
  -- B3 → B4
  prog_enter; prog_steps_block
  have hresA := rf_restore32 (ab 0)
  have hresB := rf_restore32 (ab 0 + 4096#64)
  rw [h4096_add32] at hresB
  have hboth :
      ((ptsToUninit (ab 0) 32 ∗ ptsToU64 (ab 0 + 32#64) .full 0#64 ∗ ptsToUninit (ab 0 + 40#64) 4056) ∗
       (ptsToUninit (ab 0 + 4096#64) 32 ∗ ptsToU64 (ab 0 + 4128#64) .full 0#64 ∗
         ptsToUninit (ab 0 + 4096#64 + 40#64) 4056)) ⊢
        |==> (ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 4096#64) 4096) :=
    Entails.trans (sepConj_mono hresA hresB) (AtomSep.bupd_sepConj _ _)
  have hscan := rf_scan_loop (P := P) (ext := ext) (ab := ab) (post := post) (tailPost := tailPost)
    (rest := ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗ rest)
    hPost sretPtr pathPtr dqPath pathBytes.length hlen pathBytes [] hne hnnul (by simp) (by
      -- B6: write trailing `0#8` and branch to B7
      simp only [List.nil_append]
      have hnul_split : ptsToUninit (ab 0 + BitVec.ofNat 64 pathBytes.length) (4096 - pathBytes.length) =
          (ptsToUninit (ab 0 + BitVec.ofNat 64 pathBytes.length) 1 ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length)) := by
        conv => lhs; rw [show 4096 - pathBytes.length = 1 + (4095 - pathBytes.length) from by omega]
        exact AtomSep.ptsToUninit_add (by omega)
      rw [hnul_split]
      prog_enter; prog_steps_block
      have hmerge_nul :
          (ptsTo (ab 0) .full pathBytes ∗ ptsTo (ab 0 + BitVec.ofNat 64 pathBytes.length) .full [0#8]) =
            ptsTo (ab 0) .full (pathBytes ++ [0#8]) :=
        (AtomSep.ptsTo_append (addr := ab 0) (dq := .full) (bs1 := pathBytes) (bs2 := [0#8])
          (by simp; omega)).symm
      refine Entails.trans ?_ hk
      rw [← hmerge_nul]; sep_perm)
  simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero, AtomSep.ptsTo_nil] at hscan
  refine Entails.trans ?_ hscan
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo pathPtr dqPath pathBytes ∗
      (((ptsToUninit (ab 0) 32 ∗ ptsToU64 (ab 0 + 32#64) .full 0#64 ∗ ptsToUninit (ab 0 + 40#64) 4056) ∗
        (ptsToUninit (ab 0 + 4096#64) 32 ∗ ptsToU64 (ab 0 + 4128#64) .full 0#64 ∗
          ptsToUninit (ab 0 + 4096#64 + 40#64) 4056)) ∗
        (ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗ rest))) ?_
  refine sepConj_mono_right _ ?_
  refine Entails.trans (sepConj_mono_left _ hboth) ?_
  exact Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))

/-! ## 4. Geometric Capacity-Doubling Loop (`B20`) -/

private theorem rf_dbl_loop {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {Pre : SepProp}
    {sretPtr fdBv ptr x29 : BitVec 64} {cap accLen chunkLen needed : Nat}
    (hcap_lt : cap < needed) (hneed_le : needed ≤ FILE_CAP)
    (hcont : ∀ finalCur : Nat,
      needed ≤ finalCur → 4096 ≤ finalCur → finalCur < 2 * FILE_CAP → 2 * cap ≤ finalCur →
      Pre ⊢ wpBlockTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
        .erased ext {} rfL2 ab post tailPost (fun o _ => onExit o) 21
        ([BitVec.ofNat 64 chunkLen, x29, sretPtr, BitVec.ofNat 64 finalCur, fdBv, ptr,
          BitVec.ofNat 64 cap, 4096#64, BitVec.ofNat 64 FILE_CAP,
          BitVec.ofNat 64 accLen, BitVec.ofNat 64 needed].map (Val.int .w64))) :
    ∀ cur : Nat, 4096 ≤ cur → cur < 2 * FILE_CAP → (cap = 0 ∨ cur = cap ∨ 2 * cap ≤ cur) →
      Pre ⊢ wpBlockTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
        .erased ext {} rfL2 ab post tailPost (fun o _ => onExit o) 20
        ([BitVec.ofNat 64 cur, BitVec.ofNat 64 chunkLen, x29, sretPtr, fdBv, ptr,
          BitVec.ofNat 64 cap, 4096#64, BitVec.ofNat 64 FILE_CAP,
          BitVec.ofNat 64 accLen, BitVec.ofNat 64 needed].map (Val.int .w64)) := by
  have hfc : FILE_CAP = 2097152 := rfl
  intro cur0 h4096 hhi hge
  refine (Nat.strongRecOn (motive := fun fuel =>
    ∀ cur, needed - cur = fuel → 4096 ≤ cur → cur < 2 * FILE_CAP → (cap = 0 ∨ cur = cap ∨ 2 * cap ≤ cur) →
      Pre ⊢ wpBlockTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
        .erased ext {} rfL2 ab post tailPost (fun o _ => onExit o) 20
        ([BitVec.ofNat 64 cur, BitVec.ofNat 64 chunkLen, x29, sretPtr, fdBv, ptr,
          BitVec.ofNat 64 cap, 4096#64, BitVec.ofNat 64 FILE_CAP,
          BitVec.ofNat 64 accLen, BitVec.ofNat 64 needed].map (Val.int .w64)))
    (needed - cur0) ?_) cur0 rfl h4096 hhi hge
  intro fuel ih cur hfuel hcur4096 hcur_hi hcur_ge
  have hcur64 : cur < 2 ^ 64 := by omega
  have hneed64 : needed < 2 ^ 64 := by omega
  have hcur2_64 : 2 * cur < 2 ^ 64 := by omega
  prog_enter; prog_steps_block
  by_cases hlt : cur < needed
  · have hlt_bv : (BitVec.ofNat 64 cur).ult (BitVec.ofNat 64 needed) = true := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur64, Nat.mod_eq_of_lt hneed64]; exact hlt
    prog_branch_true by simp [hlt_bv]
    rw [bv_shl1_nat64 hcur2_64]
    exact ih (needed - 2 * cur) (by omega) (2 * cur) rfl (by omega) (by omega)
      (by rcases hcur_ge with rfl | rfl | h <;> first | exact .inl rfl | exact .inr (.inr (by omega)))
  · have hge_bv : (BitVec.ofNat 64 cur).ult (BitVec.ofNat 64 needed) = false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur64, Nat.mod_eq_of_lt hneed64]; omega
    prog_branch_false by simp [hge_bv]
    have h2cap : 2 * cap ≤ cur := by rcases hcur_ge with rfl | rfl | h <;> omega
    exact hcont cur (by omega) hcur4096 hcur_hi h2cap

/-! ## 5. Missing-File (`ENOENT`) `read_file` Contracts -/

theorem read_file_missing_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (tree : FsTree) (pathBytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ioReadFileAtom.id) ctx
      (readFileMissingSpec sretPtr pathPtr dqFs dqPath tree pathBytes) := by
  have hcode : ctx ⊢ CodeAtomLoaded ioReadFileAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have herr_code : ctx ⊢ CodeAtomLoaded errno_locationAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  let stackOf : SymId → Nat
    | 0 => 112
    | 7 => 8432
    | _ => 0
  let ext : Arm64EnvCtx :=
    { symAddr := rfSymAddr pl
      callConvs := cliIoReadFile_ccTable
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ ∃ p : BitVec 64,
          spec = mkV4GprSpec 1 2 1
            (gprPre (muslOpenEnoentValSpec p dqFs .full tree pathBytes))
            (gprPost (muslOpenEnoentValSpec p dqFs .full tree pathBytes))) ∨
        (sym = 1 ∧ cc = 2 ∧ ∃ tp : BitVec 64,
          spec = mkV4GprSpec 2 0 1 (gprPre (errnoLocationSpec tp)) (gprPost (errnoLocationSpec tp)))
      callsInd := fun _ _ _ => False }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro sym ccId cc sig spec hCall hLook hSig
    rcases hCall with ⟨rfl, rfl, p, rfl⟩ | ⟨rfl, rfl, tp, rfl⟩
    · have hlu : cliIoReadFile_ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false) := by decide
      change cliIoReadFile_ccTable.lookup 1 = some cc at hLook; rw [hlu] at hLook
      injection hLook with hcc; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 2 1 112 .sysv := (Option.some.inj (by rw [← hSig]; rfl)).symm
      subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (musl_open_enoent_val_ok p dqFs .full tree pathBytes hpl.runtime hrt)
    · have hlu : cliIoReadFile_ccTable.lookup 2 = some (aapcs64CallConv 0 1 0 0 false) := by decide
      change cliIoReadFile_ccTable.lookup 2 = some cc at hLook; rw [hlu] at hLook
      injection hLook with hcc; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 0 1 0 .sysv := (Option.some.inj (by rw [← hSig]; rfl)).symm
      subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx herr_code (errno_location_sym_ok tp hpl.sym_errno_loc2))
  let P : MidProg := MidProg.add MidProg.empty 7
    { fn := rfL2, cc := 0, abPred := FrameChunksAbLayout rfHints.frameSize rfHints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    rf_prog_linked (maxCallee := 112) hcode hpl hExt rfl rfl (by
      intro d hd; rw [rf_callees_eq] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [stackOf]; omega)) rfl
  let targetSpec := readFileMissingSpec sretPtr pathPtr dqFs dqPath tree pathBytes
  let preFn (x8 : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
    match xs with
    | [x0, x1] => targetSpec.pre { (default : MachineRegs) with x8, x0, x1 }
    | _ => ⌜False⌝
  let postFn (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp := targetSpec.post default default
  have hAddr7 : ext.symAddr 7 = pl.atomAddr ioReadFileAtom.id := rfl
  rw [← hAddr7]
  refine abiCallOk_of_wpProgCall_sret_first (P := P) (ext := ext) (tp := 0#64) (sym := 7)
    (ccId := 0) (cc := cliIoReadFile_cc) (nArgs := 2) (abiSpec := targetSpec)
    hLinked (show ext.callConvs.lookup 0 = some cliIoReadFile_cc from by
      change cliIoReadFile_ccTable.lookup 0 = some cliIoReadFile_cc; decide)
    (Nat.le_refl _) preFn postFn
    (fun rb => by
      dsimp only [preFn, targetSpec, readFileMissingSpec, ProofLib.Arm64.V5.aapcs64GprVals]
      exact Entails.rfl)
    (fun _ _ => by
      dsimp only [postFn, targetSpec, readFileMissingSpec]
      exact Entails.rfl) ?_
  intro x8 xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hLen
  refine Entails.trans (by sep_cancel : (ctx ∗ preFn x8 [x0, x1]) ⊢ preFn x8 [x0, x1]) ?_
  dsimp only [preFn, postFn, targetSpec, readFileMissingSpec]
  refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hsret_nz, hsret_al, hsret_bnd,
    hlen, hnnul, hpbnd, hvalid, hnone, hanc⟩ => ?_
  subst x8; subst x0; subst x1
  have hne_path : pathBytes ≠ [] := by rintro rfl; exact Bool.noConfusion hvalid.1
  prog_inline; intro ab _
  have hAllocEq : rfL2.allocas = [{ size := 8224, align := 16 }] := rfl
  rw [hAllocEq]
  dsimp only [ProofLib.Core.V5.midAllocaRes, ProofLib.Core.V5.midAllocaResAux]
  change ((_ ∗ _) ∗ (⌜(ab 0).toNat + 8224 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 8224 ∗ emp))) ⊢ _
  rw [AtomSep.sepConj_emp]
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜(ab 0).toNat + 8224 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 8224 ∗ ptsTo pathPtr dqPath pathBytes ∗
        (ptsToUninit sretPtr 24 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ ErrnoOwn))) ?_
  refine pure_sepConj_elim_left fun hab8224 => ?_
  refine rf_prologue_to_open (P := P) (ext := ext) (ab := ab)
    (rest := ptsToUninit sretPtr 24 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ ErrnoOwn)
    (fun _ => Entails.of_eq (AtomSep.bupd_trans _))
    sretPtr pathPtr dqPath pathBytes hlen hnnul hne_path ?_
  -- Block 7: call `open(ab 0, O_CLOEXEC_W32)`
  prog_enter; prog_steps_block
  refine wpProgOps_call_ext_gpr1
    (xs := [ab 0, 524288#64])
    (F := ptsToUninit (ab 0 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length) ∗
      ptsToUninit (ab 0 + 4096#64) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗
      ptsToUninit (ab 0 + 8216#64) 8 ∗ ptsTo pathPtr dqPath pathBytes ∗ ptsToUninit sretPtr 24)
    rfl (Or.inl ⟨rfl, rfl, ab 0, rfl⟩) rfl rfl ?_ ?_
  · dsimp only [gprPre, muslOpenEnoentValSpec, regsOfGpr]
    have hφ : ab 0 = ab 0 ∧ (524288#64 : BitVec 64).truncate 32 = O_CLOEXEC_W32 ∧
        0#8 ∉ pathBytes ∧ pathBytes.length < PATH_MAX ∧ ValidRelFilePath (cStringOfBytes pathBytes) ∧
        tree.entries (normalizePath (cStringOfBytes pathBytes)) = none ∧
        fsResolveTargetIno? (resolveAtPath (FsState.ofTree tree) AT_FDCWD_W32
          (cStringOfBytes pathBytes) (followLast := true)) = some none :=
      ⟨rfl, by decide, hnnul, by dsimp [PATH_MAX]; exact hlen, hvalid, hnone, hanc⟩
    exact Entails.trans (pure_sepConj_intro_left hφ Entails.rfl) (by sep_perm)
  · intro rOpen
    dsimp only [gprPost, muslOpenEnoentValSpec, regsOfGpr, ErrnoValOwn]
    refine Entails.trans (by sep_cancel : _ ⊢
        ⌜rOpen = -1#64⌝ ∗
        (∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 2#32) ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo (ab 0) .full (pathBytes ++ [0#8]) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length) ∗
        ptsToUninit (ab 0 + 4096#64) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗
        ptsToUninit (ab 0 + 8216#64) 8 ∗ ptsTo pathPtr dqPath pathBytes ∗ ptsToUninit sretPtr 24) ?_
    refine pure_sepConj_elim_left fun hrOpen => ?_; subst hrOpen
    simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun tp => ?_
    prog_steps_block
    prog_branch_false by decide
    -- Block 8: call `__errno_location()`, load `2#32`, check `!= 4#32` (`EINTR`)
    prog_enter
    refine wpProgOps_call_ext_gpr1
      (xs := [])
      (F := ptsToU32 (tp - 0xa4#64) .full 2#32 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
        ptsTo (ab 0) .full (pathBytes ++ [0#8]) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length) ∗
        ptsToUninit (ab 0 + 4096#64) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗
        ptsToUninit (ab 0 + 8216#64) 8 ∗ ptsTo pathPtr dqPath pathBytes ∗ ptsToUninit sretPtr 24)
      rfl (Or.inr ⟨rfl, rfl, tp, rfl⟩) rfl rfl (by dsimp only [gprPre, errnoLocationSpec, regsOfGpr]; sep_perm) ?_
    intro ep1
    dsimp only [gprPost, errnoLocationSpec, regsOfGpr]
    refine Entails.trans (by sep_perm : _ ⊢
        ⌜ep1 = tp - 0xa4#64⌝ ∗
        (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 2#32 ∗ openatCap ∗
          fsTreeOwn dqFs tree ∗ ptsTo (ab 0) .full (pathBytes ++ [0#8]) ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length) ∗
          ptsToUninit (ab 0 + 4096#64) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗
          ptsToUninit (ab 0 + 8216#64) 8 ∗ ptsTo pathPtr dqPath pathBytes ∗ ptsToUninit sretPtr 24)) ?_
    refine pure_sepConj_elim_left fun hep1 => ?_; subst hep1
    prog_steps_block
    -- Block 9: call `__errno_location()`, load `2#32`, check `== 2#32` (`ENOENT`)
    prog_enter
    refine wpProgOps_call_ext_gpr1
      (xs := [])
      (F := ptsToU32 (tp - 0xa4#64) .full 2#32 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
        ptsTo (ab 0) .full (pathBytes ++ [0#8]) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length) ∗
        ptsToUninit (ab 0 + 4096#64) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗
        ptsToUninit (ab 0 + 8216#64) 8 ∗ ptsTo pathPtr dqPath pathBytes ∗ ptsToUninit sretPtr 24)
      rfl (Or.inr ⟨rfl, rfl, tp, rfl⟩) rfl rfl (by dsimp only [gprPre, errnoLocationSpec, regsOfGpr]; sep_perm) ?_
    intro ep2
    dsimp only [gprPost, errnoLocationSpec, regsOfGpr]
    refine Entails.trans (by sep_perm : _ ⊢
        ⌜ep2 = tp - 0xa4#64⌝ ∗
        (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 2#32 ∗ openatCap ∗
          fsTreeOwn dqFs tree ∗ ptsTo (ab 0) .full (pathBytes ++ [0#8]) ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length) ∗
          ptsToUninit (ab 0 + 4096#64) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗
          ptsToUninit (ab 0 + 8216#64) 8 ∗ ptsTo pathPtr dqPath pathBytes ∗ ptsToUninit sretPtr 24)) ?_
    refine pure_sepConj_elim_left fun hep2 => ?_; subst hep2
    prog_steps_block
    -- Block 10: store `[0#64, 1#64, 0#64]` to `sretPtr` → Block 34 `ret`
    rw [rf_sret_split3 sretPtr]
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    have herr_fold : (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 2#32) ⊢ ErrnoOwn :=
      Entails.trans (sepExists_intro (fun t => tpidrOwn .discarded t ∗ ptsToU32 (t - 0xa4#64) .full 2#32) tp)
        (errnoValOwn_entails_errnoOwn 2#32)
    have hrecl :
        (ptsTo (ab 0) .full (pathBytes ++ [0#8]) ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length) ∗
          ptsToUninit (ab 0 + 4096#64) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗
          ptsToUninit (ab 0 + 8216#64) 8) ⊢ |==> ptsToUninit (ab 0) 8224 := by
      rw [rf_alloca_split (ab 0)]
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ab 0) .full (pathBytes ++ [0#8]) ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length)) ∗
          (ptsToUninit (ab 0 + 4096#64) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗
            ptsToUninit (ab 0 + 8216#64) 8)) ?_
      refine Entails.trans (sepConj_mono_left _ (rf_cpath_to_uninit4096 (ab 0) pathBytes hlen)) ?_
      exact Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    have hs128 : ptsTo sretPtr .full (leBytes128 18446744073709551616#128) =
        ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full 1#64 := by
      rw [show leBytes128 18446744073709551616#128 = leBytes64 0#64 ++ leBytes64 1#64 from by decide,
        AtomSep.ptsTo_append (by decide)]
      rfl
    have hs16 : ptsTo (sretPtr + 16#64) .full (leBytes64 0#64) = ptsToU64 (sretPtr + 16#64) .full 0#64 := rfl
    rw [hs128, hs16]
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0) .full (pathBytes ++ [0#8]) ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length) ∗
          ptsToUninit (ab 0 + 4096#64) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗
          ptsToUninit (ab 0 + 8216#64) 8) ∗
        ((tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 2#32) ∗
          (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full 1#64 ∗
            ptsToU64 (sretPtr + 16#64) .full 0#64 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
            ptsTo pathPtr dqPath pathBytes))) ?_
    refine Entails.trans (sepConj_mono hrecl (sepConj_mono_left _ herr_fold)) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    rw [AtomSep.sepConj_emp]
    exact Entails.trans (pure_sepConj_intro_left hab8224 Entails.rfl) (by sep_perm)

theorem read_file_missing_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (tree : FsTree) (pathBytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr readFileSym) ctx
      (readFileMissingSpec sretPtr pathPtr dqFs dqPath tree pathBytes) := by
  rw [hpl.sym_read_file]
  exact read_file_missing_atom_ok sretPtr pathPtr dqFs dqPath tree pathBytes hpl hctx

/-! ## 6. Existing-File `read_file` Contracts -/

theorem read_file_existing_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (tree : FsTree) (pathBytes content : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr ioReadFileAtom.id) ctx
      (readFileExistingSpec m sretPtr pathPtr dqFs dqPath tree pathBytes content
        physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded ioReadFileAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  let maxCallee : Nat := 112 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
  let stackOf : SymId → Nat
    | 0 => 112
    | 2 => 32
    | 4 => 32 + max m.mallocStackNeed (max 64 m.reallocStackNeed)
    | 5 => m.freeStackNeed
    | 6 => 48
    | 7 => 8320 + maxCallee
    | _ => 0
  let ext : Arm64EnvCtx :=
    { symAddr := rfSymAddr pl
      callConvs := cliIoReadFile_ccTable
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ ∃ p : BitVec 64,
          spec = mkV4GprSpec 1 2 1
            (gprPre (muslOpenRdonlySpec p dqFs .full tree pathBytes content))
            (gprPost (muslOpenRdonlySpec p dqFs .full tree pathBytes content))) ∨
        (sym = 2 ∧ cc = 3 ∧ ∃ (fd : BitVec 64) (desc : FdEntry),
          spec = mkV4GprSpec 3 3 1
            (gprPre (muslReadFileSpec fd dqFs desc tree content))
            (gprPost (muslReadFileSpec fd dqFs desc tree content))) ∨
        (sym = 3 ∧ cc = 3 ∧ ∃ (newCap : Nat) (newPtr chunkPtr : BitVec 64)
            (acc chunk : List (BitVec 8)),
          spec = mkV4GprSpec 3 3 1
            (gprPre (memcpyAppendVecSpec m.Block newCap newPtr chunkPtr acc chunk))
            (gprPost (memcpyAppendVecSpec m.Block newCap newPtr chunkPtr acc chunk))) ∨
        (sym = 4 ∧ cc = 4 ∧ ∃ (outPtr oldPtr : BitVec 64) (acc : List (BitVec 8))
            (cap newCap physCur slotsCur : Nat),
          spec = mkV4GprSpec 4 4 1
            (gprPre (finishGrowVecSpec m outPtr oldPtr acc FILE_CAP cap newCap
              physAvail slotsAvail physCur slotsCur))
            (gprPost (finishGrowVecSpec m outPtr oldPtr acc FILE_CAP cap newCap
              physAvail slotsAvail physCur slotsCur))) ∨
        (sym = 5 ∧ cc = 5 ∧ ∃ (ptr : BitVec 64) (acc : List (BitVec 8))
            (cap physCur slotsCur : Nat),
          spec = mkV4GprSpec 5 3 0
            (gprPre (deallocVecBufSpec m ptr acc cap physCur slotsCur))
            (gprPost (deallocVecBufSpec m ptr acc cap physCur slotsCur))) ∨
        (sym = 6 ∧ cc = 6 ∧ ∃ (fd : BitVec 64) (desc : FdEntry),
          spec = mkV4GprSpec 6 1 1 (gprPre (muslCloseSpec fd desc)) (gprPost (muslCloseSpec fd desc)))
      callsInd := fun _ _ _ => False }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro sym ccId cc sig spec hCall hLook hSig
    rcases hCall with ⟨rfl, rfl, p, rfl⟩ |
      ⟨rfl, rfl, fd, desc, rfl⟩ |
      ⟨rfl, rfl, newCap, newPtr, chunkPtr, acc, chunk, rfl⟩ |
      ⟨rfl, rfl, outPtr, oldPtr, acc, cap, newCap, physCur, slotsCur, rfl⟩ |
      ⟨rfl, rfl, ptr, acc, cap, physCur, slotsCur, rfl⟩ |
      ⟨rfl, rfl, fd, desc, rfl⟩
    · have hlu : cliIoReadFile_ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false) := by decide
      change cliIoReadFile_ccTable.lookup 1 = some cc at hLook; rw [hlu] at hLook
      injection hLook with hcc; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 2 1 112 .sysv := (Option.some.inj (by rw [← hSig]; rfl)).symm
      subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (musl_open_rdonly_in_runtime_ctx p dqFs .full tree pathBytes content hpl.runtime hrt)
    · have hlu : cliIoReadFile_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) := by decide
      change cliIoReadFile_ccTable.lookup 3 = some cc at hLook; rw [hlu] at hLook
      injection hLook with hcc; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 1 32 .sysv := (Option.some.inj (by rw [← hSig]; rfl)).symm
      subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (musl_read_file_sym_ok fd dqFs desc tree content hpl hctx)
    · have hlu : cliIoReadFile_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) := by decide
      change cliIoReadFile_ccTable.lookup 3 = some cc at hLook; rw [hlu] at hLook
      injection hLook with hcc; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv := (Option.some.inj (by rw [← hSig]; rfl)).symm
      subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (memcpy_append_vec_sym_ok m.Block newCap newPtr chunkPtr acc chunk hpl hctx)
    · have hlu : cliIoReadFile_ccTable.lookup 4 = some (aapcs64CallConv 4 1 0 0 false) := by decide
      change cliIoReadFile_ccTable.lookup 4 = some cc at hLook; rw [hlu] at hLook
      injection hLook with hcc; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 4 1 (32 + max m.mallocStackNeed (max 64 m.reallocStackNeed)) .sysv :=
        (Option.some.inj (by rw [← hSig]; rfl)).symm
      subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (io_finish_grow_vec_atom_ok m outPtr oldPtr acc FILE_CAP cap newCap
          physAvail slotsAvail physCur slotsCur hpl hctx hm)
    · have hlu : cliIoReadFile_ccTable.lookup 5 = some (aapcs64CallConv 3 0 0 0 false) := by decide
      change cliIoReadFile_ccTable.lookup 5 = some cc at hLook; rw [hlu] at hLook
      injection hLook with hcc; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 0 m.freeStackNeed .sysv :=
        (Option.some.inj (by rw [← hSig]; rfl)).symm
      subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (io_dealloc_vec_buf_ok m ptr acc cap physCur slotsCur hpl hctx hm)
    · have hlu : cliIoReadFile_ccTable.lookup 6 = some (aapcs64CallConv 1 1 0 0 false) := by decide
      change cliIoReadFile_ccTable.lookup 6 = some cc at hLook; rw [hlu] at hLook
      injection hLook with hcc; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 1 1 48 .sysv := (Option.some.inj (by rw [← hSig]; rfl)).symm
      subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (musl_close_in_runtime_ctx fd desc hpl.runtime hrt)
  let P : MidProg := MidProg.add MidProg.empty 7
    { fn := rfL2, cc := 0, abPred := FrameChunksAbLayout rfHints.frameSize rfHints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    rf_prog_linked hcode hpl hExt rfl rfl (by
      intro d hd; rw [rf_callees_eq] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [stackOf, maxCallee]; omega)) rfl
  let targetSpec := readFileExistingSpec m sretPtr pathPtr dqFs dqPath tree pathBytes content
    physAvail slotsAvail
  let preFn (x8 : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
    match xs with
    | [x0, x1] => targetSpec.pre { (default : MachineRegs) with x8, x0, x1 }
    | _ => ⌜False⌝
  let postFn (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp := targetSpec.post default default
  have hAddr7 : ext.symAddr 7 = pl.atomAddr ioReadFileAtom.id := rfl
  rw [← hAddr7]
  refine abiCallOk_of_wpProgCall_sret_first (P := P) (ext := ext) (tp := 0#64) (sym := 7)
    (ccId := 0) (cc := cliIoReadFile_cc) (nArgs := 2) (abiSpec := targetSpec)
    hLinked (show ext.callConvs.lookup 0 = some cliIoReadFile_cc from by
      change cliIoReadFile_ccTable.lookup 0 = some cliIoReadFile_cc; decide)
    (by simp only [stackOf, maxCallee, targetSpec, readFileExistingSpec]; omega)
    preFn postFn
    (fun rb => by
      dsimp only [preFn, targetSpec, readFileExistingSpec, ProofLib.Arm64.V5.aapcs64GprVals]
      exact Entails.rfl)
    (fun _ _ => by
      dsimp only [postFn, targetSpec, readFileExistingSpec]
      exact Entails.rfl) ?_
  intro x8 xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hLen
  refine Entails.trans (by sep_cancel : (ctx ∗ preFn x8 [x0, x1]) ⊢ preFn x8 [x0, x1]) ?_
  dsimp only [preFn, postFn, targetSpec, readFileExistingSpec]
  refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hsret_nz, hsret_al, hsret_bnd, hlen, hnnul,
    hpbnd, hvalid, hentries, hres, hmode, hphys_in, hslots_in⟩ => ?_
  subst x8; subst x0; subst x1
  have hne_path : pathBytes ≠ [] := by rintro rfl; exact Bool.noConfusion hvalid.1
  have hfc_val : FILE_CAP = 2097152 := rfl
  prog_inline; intro ab hLay
  -- Extract `(ab 0).toNat + 8224 ≤ 2 ^ 64` from `midAllocaRes`
  have hAllocEq : rfL2.allocas = [{ size := 8224, align := 16 }] := rfl
  rw [hAllocEq]
  dsimp only [ProofLib.Core.V5.midAllocaRes, ProofLib.Core.V5.midAllocaResAux]
  change ((_ ∗ _) ∗ (⌜(ab 0).toNat + 8224 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 8224 ∗ emp))) ⊢ _
  rw [AtomSep.sepConj_emp]
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜(ab 0).toNat + 8224 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 8224 ∗ ptsTo pathPtr dqPath pathBytes ∗
        (ptsToUninit sretPtr 24 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail))) ?_
  refine pure_sepConj_elim_left fun hab8224 => ?_
  have ⟨_, hout_nz, hout_al, hout_bnd, hchunk_bnd⟩ := rf_ab0_props hLay hab8224
  have halloc_pack :
      (ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 4096#64) 4096 ∗
        ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8) ⊢
        (⌜(ab 0).toNat + 8224 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 8224 ∗ emp)) := by
    rw [AtomSep.sepConj_emp, ← rf_alloca_split (ab 0)]
    exact pure_sepConj_intro_left hab8224 Entails.rfl
  let postB : List Val → SepProp := fun rets =>
    |==> ((⌜(ab 0).toNat + 8224 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 8224 ∗ emp)) ∗
      ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ => targetSpec.post default default)
  refine rf_prologue_to_open (P := P) (ext := ext) (ab := ab)
    (rest := ptsToUninit sretPtr 24 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail)
    (fun _ => Entails.of_eq (AtomSep.bupd_trans _))
    sretPtr pathPtr dqPath pathBytes hlen hnnul hne_path ?_
  -- Block 7: call `open(ab 0, O_CLOEXEC_W32)`
  prog_enter; prog_steps_block
  refine wpProgOps_call_ext_gpr1
    (xs := [ab 0, 524288#64])
    (F := ptsToUninit (ab 0 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length) ∗
      ptsToUninit (ab 0 + 4096#64) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗
      ptsToUninit (ab 0 + 8216#64) 8 ∗ ptsTo pathPtr dqPath pathBytes ∗
      ptsToUninit sretPtr 24 ∗ m.Heap physAvail slotsAvail)
    rfl (Or.inl ⟨rfl, rfl, ab 0, rfl⟩) rfl rfl ?_ ?_
  · dsimp only [gprPre, muslOpenRdonlySpec, regsOfGpr]
    have hφ : ab 0 = ab 0 ∧ (524288#64 : BitVec 64).truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32 ∧
        0#8 ∉ pathBytes ∧ pathBytes.length < PATH_MAX ∧ ValidRelFilePath (cStringOfBytes pathBytes) ∧
        tree.entries (normalizePath (cStringOfBytes pathBytes)) = some (.file content) ∧
        fsResolveTargetIno? (resolveAtPath (FsState.ofTree tree) AT_FDCWD_W32
          (cStringOfBytes pathBytes)
          (followLast := !(((524288#64 : BitVec 64).truncate 32 &&& O_NOFOLLOW_W32) != 0#32))) =
          some (tree.lookupName (normalizePath (cStringOfBytes pathBytes))) ∧
        fsTreePathHasMode tree (normalizePath (cStringOfBytes pathBytes)) S_IRUSR = true := by
      refine ⟨rfl, by decide, hnnul, by dsimp [PATH_MAX]; exact hlen, hvalid, hentries, ?_, hmode⟩
      rw [show (!(((524288#64 : BitVec 64).truncate 32 &&& O_NOFOLLOW_W32) != 0#32)) = true from by decide]
      exact hres
    exact Entails.trans (pure_sepConj_intro_left hφ Entails.rfl) (by sep_perm)
  · intro rOpen
    dsimp only [gprPost, muslOpenRdonlySpec, regsOfGpr]
    simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun fd => ?_
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hfd_ge, hfd_lt, hrOpen⟩ => ?_; subst hrOpen
    have ⟨hfd_slt, hfd_ze, _⟩ := fd_slt_zero_false hfd_lt
    have hfd_nat : (BitVec.ofNat 64 fd).toNat = fd := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FsState.maxOpenFds] at hfd_lt; omega)]
    have hfd_b31 : BitVec.ofNat 64 fd &&& 2147483648#64 = 0#64 :=
      rf_bit31_zero_of_lt (by rw [hfd_nat]; dsimp [FsState.maxOpenFds] at hfd_lt; omega)
    let ino := (tree.lookupName (normalizePath (cStringOfBytes pathBytes))).getD 0
    have hino : (tree.inodes ino).map (·.content) = some (.file content) := by
      dsimp only [ino]
      unfold FsTree.entries at hentries
      cases hlu : tree.lookupName (normalizePath (cStringOfBytes pathBytes)) with
      | none => simp [hlu] at hentries
      | some i => simpa [hlu] using hentries
    have hclo : (((524288#64 : BitVec 64).truncate 32 &&& O_CLOEXEC_W32) != 0#32) = true := by decide
    have hnb : (((524288#64 : BitVec 64).truncate 32 &&& O_NONBLOCK_W32) != 0#32) = false := by decide
    rw [hclo, hnb]
    prog_steps_block
    prog_branch_true by simp [hfd_b31]
    -- Block 11: setup loop registers and forget cpath buffer before entering Block 12
    prog_enter; prog_steps_block
    rw [hfd_ze]
    -- Shared Block 32 epilogue: `close(fd)` → Block 34 `ret`
    have hB32 : ∀ (off : Nat) (sretRest : SepProp),
        (openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗ sretRest) ⊢
          targetSpec.post default default →
        (ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 4096#64) 4096 ∗
          ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗
          fdOwn (BitVec.ofNat 64 fd) .full (rdDesc ino true off) ∗ stdioOpenTok ∗
          fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗ sretRest) ⊢
        wpBlockTerm
          (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
          .erased ext {} rfL2 ab postB postB
          (fun o _ => onExit o) 32 [.int .w64 (BitVec.ofNat 64 fd)] := by
      intro off sretRest hpostEnt
      prog_enter; prog_steps_block
      rw [hfd_ze]
      refine wpProgOps_call_ext_gpr1
        (xs := [BitVec.ofNat 64 fd])
        (F := ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 4096#64) 4096 ∗
          ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗
          stdioOpenTok ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗ sretRest)
        rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, BitVec.ofNat 64 fd, rdDesc ino true off, rfl⟩)))))
        rfl rfl ?_ ?_
      · dsimp only [gprPre, muslCloseSpec, regsOfGpr]
        have hφ : ((BitVec.ofNat 64 fd).truncate 32).slt 0#32 = false ∧
            ((BitVec.ofNat 64 fd).truncate 32).zeroExtend 64 = BitVec.ofNat 64 fd ∧
            3 ≤ (BitVec.ofNat 64 fd).toNat ∧ (BitVec.ofNat 64 fd).toNat < FsState.maxOpenFds ∧
            ((rdDesc ino true off).kind = .localFile ∨ (rdDesc ino true off).kind = .localDir) :=
          ⟨hfd_slt, hfd_ze, by rw [hfd_nat]; exact hfd_ge, by rw [hfd_nat]; exact hfd_lt, Or.inl rfl⟩
        exact Entails.trans (pure_sepConj_intro_left hφ Entails.rfl) (by sep_perm)
      · intro _
        dsimp only [gprPost, muslCloseSpec, regsOfGpr]
        prog_steps_block
        dsimp only [postB, ProofLib.Arm64.V4.Bridges.matchGprList]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        refine Entails.trans (by unfold openatCap; sep_cancel : _ ⊢
            (ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 4096#64) 4096 ∗
              ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8) ∗
            (openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗ sretRest)) ?_
        exact sepConj_mono halloc_pack hpostEnt
    -- Restore cpath buffer before entering Block 12 loop
    refine rf_bupd_blk (fun _ => Entails.of_eq (AtomSep.bupd_trans _)) (by decide)
      (Q := ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 4096#64) 4096 ∗
        ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗
        ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block 0 1#64 [] ∗
        fdOwn (BitVec.ofNat 64 fd) .full (rdDesc ino true 0) ∗ stdioOpenTok ∗
        fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physAvail slotsAvail)
      (by
        refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (ab 0) .full (pathBytes ++ [0#8]) ∗
              ptsToUninit (ab 0 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length)) ∗
            (ptsToUninit (ab 0 + 4096#64) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗
              ptsToUninit (ab 0 + 8216#64) 8 ∗ ptsToUninit sretPtr 24 ∗
              fdOwn (BitVec.ofNat 64 fd) .full (rdDesc ino true 0) ∗ stdioOpenTok ∗
              fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physAvail slotsAvail)) ?_
        refine Entails.trans (sepConj_mono_left _ (rf_cpath_to_uninit4096 (ab 0) pathBytes hlen)) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
        exact Entails.trans (rustVecU8Buf_zero_prepend m.Block _) (by sep_perm)) ?_
    -- Main bounded file-read loop on Block 12 by `Nat.strongRecOn`
    let chunkPtr := ab 0 + 4096#64
    have hloop : ∀ (fuel : Nat) (acc rem : List (BitVec 8)) (cap physCur slotsCur : Nat) (ptr : BitVec 64),
        FILE_CAP + 1 - acc.length = fuel →
        content = acc ++ rem →
        acc.length ≤ cap → cap ≤ FILE_CAP → (cap = 0 ∨ 4096 ≤ cap) →
        physAvail - IO_CALL_PHYS + remGrowPhys FILE_CAP cap ≤ physCur →
        slotsAvail - IO_CALL_SLOTS + remGrowSteps FILE_CAP cap * IO_STEP_SLOTS ≤ slotsCur →
        (ptsToUninit (ab 0) 4096 ∗ ptsToUninit chunkPtr 4096 ∗
          ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗
          ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block cap ptr acc ∗
          fdOwn (BitVec.ofNat 64 fd) .full (rdDesc ino true acc.length) ∗ stdioOpenTok ∗
          fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physCur slotsCur) ⊢
        wpBlockTerm
          (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
          .erased ext {} rfL2 ab postB postB
          (fun o _ => onExit o) 12
          ([ab 0 + 8224#64, sretPtr, BitVec.ofNat 64 fd, ptr, BitVec.ofNat 64 cap,
            BitVec.ofNat 64 (min (FILE_CAP + 1 - acc.length) 4096), 4096#64,
            BitVec.ofNat 64 FILE_CAP, BitVec.ofNat 64 acc.length].map (Val.int .w64)) := by
      intro fuel0
      refine Nat.strongRecOn (motive := fun fuel =>
        ∀ (acc rem : List (BitVec 8)) (cap physCur slotsCur : Nat) (ptr : BitVec 64),
          FILE_CAP + 1 - acc.length = fuel →
          content = acc ++ rem →
          acc.length ≤ cap → cap ≤ FILE_CAP → (cap = 0 ∨ 4096 ≤ cap) →
          physAvail - IO_CALL_PHYS + remGrowPhys FILE_CAP cap ≤ physCur →
          slotsAvail - IO_CALL_SLOTS + remGrowSteps FILE_CAP cap * IO_STEP_SLOTS ≤ slotsCur →
          (ptsToUninit (ab 0) 4096 ∗ ptsToUninit chunkPtr 4096 ∗
            ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗
            ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block cap ptr acc ∗
            fdOwn (BitVec.ofNat 64 fd) .full (rdDesc ino true acc.length) ∗ stdioOpenTok ∗
            fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physCur slotsCur) ⊢
          wpBlockTerm
            (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
            .erased ext {} rfL2 ab postB postB
            (fun o _ => onExit o) 12
            ([ab 0 + 8224#64, sretPtr, BitVec.ofNat 64 fd, ptr, BitVec.ofNat 64 cap,
              BitVec.ofNat 64 (min (FILE_CAP + 1 - acc.length) 4096), 4096#64,
              BitVec.ofNat 64 FILE_CAP, BitVec.ofNat 64 acc.length].map (Val.int .w64))) fuel0 ?_
      intro fuel ih acc rem cap physCur slotsCur ptr hfuel hcontent hacc_cap hcap_max hcap_ge hphys hslots
      let want := min (FILE_CAP + 1 - acc.length) 4096
      have hwant_pos : 1 ≤ want := by dsimp only [want]; omega
      have hwant_le4096 : want ≤ 4096 := Nat.min_le_right _ _
      have hwant64 : want < 2 ^ 64 := by omega
      have hwant_toNat : (BitVec.ofNat 64 want).toNat = want := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64]
      rw [ptsToUninit_4096_split chunkPtr hwant_le4096]
      prog_enter; prog_steps_block
      rw [hfd_ze]
      -- Call `read(fd, chunkPtr, want)`
      refine wpProgOps_call_ext_gpr1
        (xs := [BitVec.ofNat 64 fd, chunkPtr, BitVec.ofNat 64 want])
        (F := ptsToUninit (ab 0) 4096 ∗
          ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
          ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗
          ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block cap ptr acc ∗
          stdioOpenTok ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physCur slotsCur)
        rfl (Or.inr (Or.inl ⟨rfl, rfl, BitVec.ofNat 64 fd, rdDesc ino true acc.length, rfl⟩))
        rfl rfl ?_ ?_
      · dsimp only [gprPre, muslReadFileSpec, regsOfGpr]
        have hφ : ((BitVec.ofNat 64 fd).truncate 32).slt 0#32 = false ∧
            ((BitVec.ofNat 64 fd).truncate 32).zeroExtend 64 = BitVec.ofNat 64 fd ∧
            3 ≤ (BitVec.ofNat 64 fd).toNat ∧ (BitVec.ofNat 64 fd).toNat < FsState.maxOpenFds ∧
            (rdDesc ino true acc.length).kind = .localFile ∧
            (rdDesc ino true acc.length).accMode.canRead = true ∧
            (tree.inodes (rdDesc ino true acc.length).ino).map (·.content) = some (.file content) ∧
            (rdDesc ino true acc.length).offset + (BitVec.ofNat 64 want).toNat ≤ MAX_LFS_FILESIZE ∧
            (BitVec.ofNat 64 want).toNat ≤ MAX_RW_COUNT ∧
            (BitVec.ofNat 64 want = 0#64 → chunkPtr.toNat ≤ USER_VA_LIMIT) := by
          refine ⟨hfd_slt, hfd_ze, by rw [hfd_nat]; exact hfd_ge, by rw [hfd_nat]; exact hfd_lt,
            rfl, rfl, hino, ?_, ?_, fun hz => by have := cap_eq_zero_of_bv hwant64 hz; omega⟩
          · rw [hwant_toNat]; dsimp [rdDesc, MAX_LFS_FILESIZE]; omega
          · rw [hwant_toNat]; exact Nat.le_trans hwant_le4096 (by decide)
        exact Entails.trans (pure_sepConj_intro_left hφ Entails.rfl) (by sep_perm)
      · intro rRead
        dsimp only [gprPost, muslReadFileSpec, regsOfGpr]
        rw [hwant_toNat]
        have hdrop : content.drop acc.length = rem := by rw [hcontent]; exact drop_length_append acc rem
        simp only [hdrop]
        let chunk := rem.take want
        have hchunk_le_want : chunk.length ≤ want := by
          dsimp only [chunk]; rw [List.length_take]; exact Nat.min_le_left _ _
        have hchunk64 : chunk.length < 2 ^ 64 := by omega
        have hfold_chunk := chunk_read_to_uninit4096 chunkPtr chunk hchunk_le_want hwant_le4096
        refine Entails.trans (by sep_cancel : _ ⊢
            ⌜rRead = BitVec.ofNat 64 chunk.length⌝ ∗
            (ptsTo chunkPtr .full chunk ∗
              ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
              ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
              ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗
              ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block cap ptr acc ∗
              fdOwn (BitVec.ofNat 64 fd) .full (rdDesc ino true (acc.length + chunk.length)) ∗
              stdioOpenTok ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physCur slotsCur)) ?_
        refine pure_sepConj_elim_left fun hrRead => ?_; subst hrRead
        prog_steps_block
        by_cases hch0 : chunk.length = 0
        · -- EOF: B28 → B32 (`close`) → B34 (`ret`)
          have hrem_nil : rem = [] := rem_nil_of_chunk_zero hwant_pos hch0
          have hcont_eq : content = acc := by rw [hcontent, hrem_nil, List.append_nil]
          have hcont_le : content.length ≤ FILE_CAP := by rw [hcont_eq]; omega
          prog_branch_true by simp [hch0]
          rw [rf_sret_split3 sretPtr]
          prog_enter; prog_steps_block
          refine rf_bupd_blk (fun _ => Entails.of_eq (AtomSep.bupd_trans _)) (by decide)
            (Q := ptsToUninit (ab 0) 4096 ∗ ptsToUninit chunkPtr 4096 ∗
              ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗
              fdOwn (BitVec.ofNat 64 fd) .full (rdDesc ino true (acc.length + chunk.length)) ∗ stdioOpenTok ∗
              fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗
              (ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (sretPtr + 8#64) .full ptr ∗
                ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 content.length) ∗
                RustVecU8Buf m.Block cap ptr content ∗ m.Heap physCur slotsCur))
            (by
              rw [← hcont_eq]
              refine Entails.trans (by sep_perm : _ ⊢
                  (ptsTo chunkPtr .full chunk ∗
                    ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                    ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want)) ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ hfold_chunk) ?_
              exact Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))) ?_
          exact hB32 (acc.length + chunk.length) _ (by
            dsimp only [targetSpec, readFileExistingSpec]; simp only [hcont_le, ↓reduceIte]
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
            refine Entails.trans ?_ (sepExists_intro _ cap)
            refine Entails.trans ?_ (sepExists_intro _ ptr)
            refine Entails.trans ?_ (sepExists_intro _ physCur)
            refine Entails.trans ?_ (sepExists_intro _ slotsCur)
            exact pure_sepConj_intro_left ⟨hcap_max, by omega, by omega⟩ (by sep_perm))
        · -- Non-EOF: B13 → B16 → B17
          have hch_pos : 1 ≤ chunk.length := Nat.pos_of_ne_zero hch0
          have hch_ne0 : (BitVec.ofNat 64 chunk.length == 0#64) = false := by
            rw [Bool.eq_false_iff]; intro hz
            exact hch0 (cap_eq_zero_of_bv hchunk64 (beq_iff_eq.mp hz))
          prog_branch_false by exact hch_ne0
          prog_enter; prog_steps_block
          have hb63 : BitVec.ofNat 64 chunk.length &&& 9223372036854775808#64 = 0#64 :=
            rf_bit63_zero_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hchunk64]; omega)
          prog_branch_true by simp [hb63]
          prog_enter; prog_steps_block
          prog_branch_false by
            rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : min (FILE_CAP + 1 - acc.length) 4096 < 2 ^ 64),
              Nat.mod_eq_of_lt hchunk64]
            dsimp only [want] at hchunk_le_want; omega
          prog_enter; prog_steps_block
          rw [bv_sub_of_le64 (by omega : FILE_CAP < 2 ^ 64) (Nat.le_trans hacc_cap hcap_max)]
          by_cases hover : FILE_CAP - acc.length < chunk.length
          · -- Overcap: B29 → B30 → (B32 | B31 `dealloc` → B32) → B34
            have hover_bv : (BitVec.ofNat 64 (FILE_CAP - acc.length)).ult (BitVec.ofNat 64 chunk.length) = true := by
              rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : FILE_CAP - acc.length < 2 ^ 64),
                Nat.mod_eq_of_lt hchunk64]; exact hover
            prog_branch_true by simp [hover_bv]
            have hchunk_le_rem : chunk.length ≤ rem.length := by
              dsimp only [chunk]; rw [List.length_take]; exact Nat.min_le_right _ _
            have hcont_gt : ¬ (content.length ≤ FILE_CAP) := by
              rw [hcontent, List.length_append]; omega
            have hsret8 : ptsToUninit sretPtr 24 =
                (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16) := by
              conv => lhs; rw [show (24 : Nat) = 8 + 16 from rfl]
              exact AtomSep.ptsToUninit_add (by decide)
            rw [hsret8]
            prog_enter; prog_steps_block
            prog_enter; prog_steps_block
            by_cases hc0 : cap = 0
            · subst hc0
              prog_branch_true by decide
              refine rf_bupd_blk (fun _ => Entails.of_eq (AtomSep.bupd_trans _)) (by decide)
                (Q := ptsToUninit (ab 0) 4096 ∗ ptsToUninit chunkPtr 4096 ∗
                  ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗
                  fdOwn (BitVec.ofNat 64 fd) .full (rdDesc ino true (acc.length + chunk.length)) ∗ stdioOpenTok ∗
                  fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗
                  (ptsToU64 sretPtr .full (-1#64) ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
                    m.Heap physCur slotsCur ∗ RustVecU8Buf m.Block 0 ptr acc))
                (by
                  refine Entails.trans (by sep_perm : _ ⊢
                      (ptsTo chunkPtr .full chunk ∗
                        ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                        ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want)) ∗ _) ?_
                  refine Entails.trans (sepConj_mono_left _ hfold_chunk) ?_
                  exact Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))) ?_
              exact hB32 (acc.length + chunk.length) _ (by
                dsimp only [targetSpec, readFileExistingSpec]; simp only [hcont_gt, ↓reduceIte]
                refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
                refine Entails.trans ?_ (sepExists_intro _ physCur)
                refine Entails.trans ?_ (sepExists_intro _ slotsCur)
                exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel))
            · have hcap_ne0 : (BitVec.ofNat 64 cap == 0#64) = false := by
                rw [Bool.eq_false_iff]; intro hz
                exact hc0 (cap_eq_zero_of_bv (by omega) (beq_iff_eq.mp hz))
              prog_branch_false by exact hcap_ne0
              -- Block 31: call `dealloc(ptr, cap, 1)` → Block 32 `close`
              prog_enter; prog_steps_block
              refine wpProgOps_call_ext_gpr0
                (xs := [ptr, BitVec.ofNat 64 cap, 1#64])
                (F := ptsTo chunkPtr .full chunk ∗
                  ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                  ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
                  ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗
                  ptsToU64 sretPtr .full (-1#64) ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
                  fdOwn (BitVec.ofNat 64 fd) .full (rdDesc ino true (acc.length + chunk.length)) ∗
                  stdioOpenTok ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes)
                rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ptr, acc, cap, physCur, slotsCur, rfl⟩)))))
                rfl rfl ?_ ?_
              · dsimp only [gprPre, deallocVecBufSpec, regsOfGpr]
                exact Entails.trans (pure_sepConj_intro_left (φ := ptr = ptr ∧ cap ≠ 0) ⟨rfl, hc0⟩ Entails.rfl)
                  (by sep_perm)
              · dsimp only [gprPost, deallocVecBufSpec, regsOfGpr]
                prog_steps_block
                rw [hfd_ze]
                refine wpProgOps_call_ext_gpr1
                  (xs := [BitVec.ofNat 64 fd])
                  (F := ptsTo chunkPtr .full chunk ∗
                    ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                    ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
                    ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗
                    ptsToU64 sretPtr .full (-1#64) ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
                    stdioOpenTok ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗
                    m.Heap (physCur + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) slotsCur)
                  rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, BitVec.ofNat 64 fd,
                    rdDesc ino true (acc.length + chunk.length), rfl⟩)))))
                  rfl rfl ?_ ?_
                · dsimp only [gprPre, muslCloseSpec, regsOfGpr]
                  have hφ : ((BitVec.ofNat 64 fd).truncate 32).slt 0#32 = false ∧
                      ((BitVec.ofNat 64 fd).truncate 32).zeroExtend 64 = BitVec.ofNat 64 fd ∧
                      3 ≤ (BitVec.ofNat 64 fd).toNat ∧ (BitVec.ofNat 64 fd).toNat < FsState.maxOpenFds ∧
                      ((rdDesc ino true (acc.length + chunk.length)).kind = .localFile ∨
                        (rdDesc ino true (acc.length + chunk.length)).kind = .localDir) :=
                    ⟨hfd_slt, hfd_ze, by rw [hfd_nat]; exact hfd_ge, by rw [hfd_nat]; exact hfd_lt, Or.inl rfl⟩
                  exact Entails.trans (pure_sepConj_intro_left hφ Entails.rfl) (by sep_perm)
                · intro _
                  dsimp only [gprPost, muslCloseSpec, regsOfGpr]
                  prog_steps_block
                  dsimp only [postB, ProofLib.Arm64.V4.Bridges.matchGprList]
                  refine Entails.trans (by unfold openatCap; sep_cancel : _ ⊢
                      (ptsTo chunkPtr .full chunk ∗
                        ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                        ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want)) ∗
                      ((ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8) ∗
                        (openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗
                          ptsToU64 sretPtr .full (-1#64) ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
                          m.Heap (physCur + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) slotsCur))) ?_
                  refine Entails.trans (sepConj_mono_left _ hfold_chunk) ?_
                  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
                  refine Entails.trans (by sep_perm : _ ⊢
                      (ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 4096#64) 4096 ∗
                        ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8) ∗
                      (openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗
                        ptsToU64 sretPtr .full (-1#64) ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
                        m.Heap (physCur + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) slotsCur)) ?_
                  refine sepConj_mono halloc_pack ?_
                  dsimp only [targetSpec, readFileExistingSpec]; simp only [hcont_gt, ↓reduceIte]
                  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
                  refine Entails.trans ?_ (sepExists_intro _ (physCur + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap))
                  refine Entails.trans ?_ (sepExists_intro _ slotsCur)
                  exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm)
          · -- Fits within `FILE_CAP`: B18 → (B22 | B19..B27) → B23 → B12
            have hnot_over : (BitVec.ofNat 64 (FILE_CAP - acc.length)).ult (BitVec.ofNat 64 chunk.length) = false := by
              rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : FILE_CAP - acc.length < 2 ^ 64),
                Nat.mod_eq_of_lt hchunk64]; exact hover
            prog_branch_false by simp [hnot_over]
            let needed := acc.length + chunk.length
            have hneed_le : needed ≤ FILE_CAP := by dsimp only [needed]; omega
            have hneed64 : needed < 2 ^ 64 := by omega
            -- Shared Block 23 join continuation (`memcpy` + loop back to B12)
            have hB23 : ∀ (newCap physNext slotsNext : Nat) (newPtr : BitVec 64),
                needed ≤ newCap → newCap ≤ FILE_CAP → 4096 ≤ newCap →
                physAvail - IO_CALL_PHYS + remGrowPhys FILE_CAP newCap ≤ physNext →
                slotsAvail - IO_CALL_SLOTS + remGrowSteps FILE_CAP newCap * IO_STEP_SLOTS ≤ slotsNext →
                (ptsTo chunkPtr .full chunk ∗
                  ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                  ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
                  ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗
                  ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block newCap newPtr acc ∗
                  fdOwn (BitVec.ofNat 64 fd) .full (rdDesc ino true needed) ∗ stdioOpenTok ∗
                  fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physNext slotsNext) ⊢
                wpBlockTerm
                  (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
                  .erased ext {} rfL2 ab postB postB
                  (fun o _ => onExit o) 23
                  ([ab 0 + 8224#64, sretPtr, BitVec.ofNat 64 fd, newPtr, BitVec.ofNat 64 chunk.length,
                    4096#64, BitVec.ofNat 64 FILE_CAP, BitVec.ofNat 64 acc.length,
                    BitVec.ofNat 64 newCap, BitVec.ofNat 64 needed].map (Val.int .w64)) := by
              intro newCap physNext slotsNext newPtr hneed_nc hnc_max hnc_4096 hphysN hslotsN
              prog_enter; prog_steps_block
              refine wpProgOps_call_ext_gpr1
                (xs := [newPtr + BitVec.ofNat 64 acc.length, chunkPtr, BitVec.ofNat 64 chunk.length])
                (F := ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                  ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
                  ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗
                  ptsToUninit sretPtr 24 ∗ fdOwn (BitVec.ofNat 64 fd) .full (rdDesc ino true needed) ∗
                  stdioOpenTok ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physNext slotsNext)
                rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, newCap, newPtr, chunkPtr, acc, chunk, rfl⟩)))
                rfl rfl ?_ ?_
              · dsimp only [gprPre, memcpyAppendVecSpec, regsOfGpr]
                have hφ : newPtr + BitVec.ofNat 64 acc.length = newPtr + BitVec.ofNat 64 acc.length ∧
                    chunkPtr = chunkPtr ∧ BitVec.ofNat 64 chunk.length = BitVec.ofNat 64 chunk.length ∧
                    newCap ≠ 0 ∧ acc.length + chunk.length ≤ newCap ∧ newCap < 2 ^ 63 ∧
                    chunkPtr.toNat + chunk.length ≤ 2 ^ 64 :=
                  ⟨rfl, rfl, rfl, by omega, hneed_nc, by omega, by dsimp only [chunkPtr]; omega⟩
                exact Entails.trans (pure_sepConj_intro_left hφ Entails.rfl) (by sep_perm)
              · intro _
                dsimp only [gprPost, memcpyAppendVecSpec, regsOfGpr]
                prog_steps_block
                have hfc1_sub : 2097153#64 - BitVec.ofNat 64 needed =
                    BitVec.ofNat 64 (FILE_CAP + 1 - needed) := by
                  change BitVec.ofNat 64 (FILE_CAP + 1) - BitVec.ofNat 64 needed = _
                  exact bv_sub_of_le64 (by omega) (by omega)
                rw [hfc1_sub]
                prog_branch_true by
                  rw [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt hneed64]; change needed ≤ 2097152; omega
                have hlen_app : (acc ++ chunk).length = needed := List.length_append
                have hcont' : content = (acc ++ chunk) ++ rem.drop want := by
                  rw [List.append_assoc, show chunk = rem.take want from rfl,
                    List.take_append_drop, hcontent]
                have hwant_next :
                    (if (BitVec.ofNat 64 (FILE_CAP + 1 - needed)).ult 4096#64 = true
                     then BitVec.ofNat 64 (FILE_CAP + 1 - needed) else 4096#64) =
                      BitVec.ofNat 64 (min (FILE_CAP + 1 - (acc ++ chunk).length) 4096) := by
                  rw [hlen_app]
                  simpa [BitVec.ult_eq_decide] using bv_min_next (capMax := FILE_CAP) (needed := needed) (by omega)
                refine rf_bupd_blk (fun _ => Entails.of_eq (AtomSep.bupd_trans _)) (by decide)
                  (Q := ptsToUninit (ab 0) 4096 ∗ ptsToUninit chunkPtr 4096 ∗
                    ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗
                    ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block newCap newPtr (acc ++ chunk) ∗
                    fdOwn (BitVec.ofNat 64 fd) .full (rdDesc ino true (acc ++ chunk).length) ∗ stdioOpenTok ∗
                    fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physNext slotsNext)
                  (by
                    rw [hlen_app]
                    refine Entails.trans (by sep_perm : _ ⊢
                        (ptsTo chunkPtr .full chunk ∗
                          ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                          ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want)) ∗ _) ?_
                    refine Entails.trans (sepConj_mono_left _ hfold_chunk) ?_
                    exact Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))) ?_
                have hih := ih (FILE_CAP + 1 - (acc ++ chunk).length)
                  (by rw [hlen_app]; dsimp only [needed]; omega)
                  (acc ++ chunk) (rem.drop want) newCap physNext slotsNext newPtr rfl hcont'
                  (by rw [hlen_app]; exact hneed_nc) hnc_max (.inr hnc_4096) hphysN hslotsN
                simpa [hlen_app, hwant_next] using hih
            -- Block 18
            prog_enter; prog_steps_block
            rw [show BitVec.ofNat 64 chunk.length + BitVec.ofNat 64 acc.length =
                BitVec.ofNat 64 needed from by rw [bv_add_nat64 (by omega), Nat.add_comm]]
            by_cases hfits : needed ≤ cap
            · have hcap_4096 : 4096 ≤ cap := by rcases hcap_ge with rfl | h <;> omega
              prog_branch_true by
                rw [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hneed64, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]; exact hfits
              prog_enter; prog_steps_block
              exact hB23 cap physCur slotsCur ptr hfits hcap_max hcap_4096 hphys hslots
            · have hcap_lt : cap < needed := by omega
              prog_branch_false by
                rw [BitVec.ule_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hneed64, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]; omega
              -- Block 19 → Block 20 doubling loop
              prog_enter; prog_steps_block
              let initCur := if cap = 0 then 4096 else cap
              rw [bv_init_cur (by omega : cap < 2 ^ 64)]
              refine rf_dbl_loop hcap_lt hneed_le (fun finalCur hfc_ge hfc_4096 hfc_hi hfc_dbl => ?_)
                initCur (by dsimp only [initCur]; split <;> omega)
                (by dsimp only [initCur]; split <;> omega)
                (by dsimp only [initCur]; by_cases hc0 : cap = 0 <;> simp [hc0])
              -- Block 21: `newCap = min finalCur FILE_CAP`
              let newCap := min finalCur FILE_CAP
              have hnc_need : needed ≤ newCap := Nat.le_min.mpr ⟨hfc_ge, hneed_le⟩
              have hnc_lt : cap < newCap := Nat.lt_of_lt_of_le hcap_lt hnc_need
              have hnc_max : newCap ≤ FILE_CAP := Nat.min_le_right _ _
              have hnc_4096 : 4096 ≤ newCap := Nat.le_min.mpr ⟨hfc_4096, by omega⟩
              have hnc_dbl : 2 * cap ≤ newCap ∨ newCap = FILE_CAP := newCap_dbl_or_max hfc_dbl
              have hnc_min_bv :
                  (if (BitVec.ofNat 64 finalCur).ult 2097152#64 = true
                   then BitVec.ofNat 64 finalCur else BitVec.ofNat 64 FILE_CAP) =
                    BitVec.ofNat 64 newCap := by
                simpa [BitVec.ult_eq_decide, newCap, FILE_CAP] using
                  bv_min_cap (by omega : finalCur < 2 ^ 64) (by omega : FILE_CAP < 2 ^ 64)
              prog_enter; prog_steps_block
              rw [hnc_min_bv,
                bv_sub_of_le64 (a := cap) (b := acc.length) (by omega) hacc_cap,
                bv_sub_of_le64 (a := newCap) (b := acc.length) (by omega) (by omega)]
              prog_branch_true by
                rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : cap - acc.length < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : newCap - acc.length < 2 ^ 64)]; omega
              -- Block 25: check `newCap < acc.length` (false)
              prog_enter; prog_steps_block
              have hnot_lo : (BitVec.ofNat 64 newCap).ult (BitVec.ofNat 64 acc.length) = false := by
                rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : acc.length < 2 ^ 64)]; omega
              prog_branch_false by simp [hnot_lo]
              -- Block 26: call `finish_grow`
              prog_enter; prog_steps_block
              refine wpProgOps_call_ext_gpr1
                (xs := [ab 0 + 8192#64, BitVec.ofNat 64 cap, ptr, BitVec.ofNat 64 newCap])
                (F := ptsTo chunkPtr .full chunk ∗
                  ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                  ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
                  ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗ ptsToUninit sretPtr 24 ∗
                  fdOwn (BitVec.ofNat 64 fd) .full (rdDesc ino true needed) ∗ stdioOpenTok ∗
                  fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes)
                rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 8192#64, ptr, acc, cap, newCap, physCur, slotsCur, rfl⟩))))
                rfl rfl ?_ ?_
              · dsimp only [gprPre, finishGrowVecSpec, regsOfGpr]
                have hφ : ab 0 + 8192#64 = ab 0 + 8192#64 ∧
                    ab 0 + 8192#64 ≠ 0#64 ∧ (ab 0 + 8192#64).toNat % 8 = 0 ∧
                    (ab 0 + 8192#64).toNat + 24 ≤ 2 ^ 64 ∧
                    BitVec.ofNat 64 cap = BitVec.ofNat 64 cap ∧ ptr = ptr ∧
                    BitVec.ofNat 64 newCap = BitVec.ofNat 64 newCap ∧
                    acc.length ≤ cap ∧ cap < newCap ∧ newCap ≤ FILE_CAP ∧ FILE_CAP ≤ FILE_CAP ∧
                    4096 ≤ newCap ∧ (2 * cap ≤ newCap ∨ newCap = FILE_CAP) ∧
                    physAvail - IO_CALL_PHYS + remGrowPhys FILE_CAP cap ≤ physCur ∧
                    slotsAvail - IO_CALL_SLOTS + remGrowSteps FILE_CAP cap * IO_STEP_SLOTS ≤ slotsCur :=
                  ⟨rfl, hout_nz, hout_al, hout_bnd, rfl, rfl, rfl, hacc_cap, hnc_lt, hnc_max, Nat.le_refl _,
                    hnc_4096, hnc_dbl, hphys, hslots⟩
                exact Entails.trans (pure_sepConj_intro_left hφ Entails.rfl) (by sep_perm)
              · intro _
                dsimp only [gprPost, finishGrowVecSpec, regsOfGpr]
                simp only [AtomSep.sepExists_sepConj_left]
                refine sepExists_elim fun newPtr => sepExists_elim fun physNext =>
                  sepExists_elim fun slotsNext => ?_
                refine Entails.trans (by sep_cancel : _ ⊢
                    ⌜physAvail - IO_CALL_PHYS + remGrowPhys FILE_CAP newCap ≤ physNext ∧
                      slotsAvail - IO_CALL_SLOTS + remGrowSteps FILE_CAP newCap * IO_STEP_SLOTS ≤ slotsNext⌝ ∗
                    (ptsToU64 (ab 0 + 8192#64) .full 0#64 ∗
                      ptsToU64 ((ab 0 + 8192#64) + 8#64) .full newPtr ∗
                      ptsToU64 ((ab 0 + 8192#64) + 16#64) .full (BitVec.ofNat 64 newCap) ∗
                      RustVecU8Buf m.Block newCap newPtr acc ∗ m.Heap physNext slotsNext ∗
                      ptsTo chunkPtr .full chunk ∗
                      ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                      ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
                      ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗ ptsToUninit sretPtr 24 ∗
                      fdOwn (BitVec.ofNat 64 fd) .full (rdDesc ino true needed) ∗ stdioOpenTok ∗
                      fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes)) ?_
                refine pure_sepConj_elim_left fun ⟨hphysN, hslotsN⟩ => ?_
                prog_steps_block
                -- Block 27: load `newPtr` and restore `out24` before entering Block 23
                prog_enter; prog_steps_block
                refine rf_bupd_blk (fun _ => Entails.of_eq (AtomSep.bupd_trans _)) (by decide)
                  (Q := ptsTo chunkPtr .full chunk ∗
                    ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                    ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
                    ptsToUninit (ab 0) 4096 ∗ ptsToUninit (ab 0 + 8192#64) 24 ∗ ptsToUninit (ab 0 + 8216#64) 8 ∗
                    ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block newCap newPtr acc ∗
                    fdOwn (BitVec.ofNat 64 fd) .full (rdDesc ino true needed) ∗ stdioOpenTok ∗
                    fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physNext slotsNext)
                  (by
                    refine Entails.trans (by sep_perm : _ ⊢
                        (ptsToU64 (ab 0 + 8192#64) .full 0#64 ∗
                          ptsToU64 ((ab 0 + 8192#64) + 8#64) .full newPtr ∗
                          ptsToU64 ((ab 0 + 8192#64) + 16#64) .full (BitVec.ofNat 64 newCap)) ∗ _) ?_
                    refine Entails.trans (sepConj_mono_left _ (out24_to_uninit (ab 0 + 8192#64) 0#64 newPtr (BitVec.ofNat 64 newCap))) ?_
                    exact Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))) ?_
                exact hB23 newCap physNext slotsNext newPtr hnc_need hnc_max hnc_4096 hphysN hslotsN
    -- Dispatch into `hloop` with initial `acc = []`, `cap = 0`, `ptr = 1#64`
    exact hloop (FILE_CAP + 1) [] content 0 physAvail slotsAvail 1#64 rfl rfl
      (Nat.le_refl _) (Nat.zero_le _) (.inl rfl)
      (remGrowPhys_init FILE_CAP hphys_in) (remGrowSteps_init_slots FILE_CAP hslots_in)

theorem read_file_existing_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (tree : FsTree) (pathBytes content : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr readFileSym) ctx
      (readFileExistingSpec m sretPtr pathPtr dqFs dqPath tree pathBytes content
        physAvail slotsAvail) := by
  rw [hpl.sym_read_file]
  exact read_file_existing_atom_ok m sretPtr pathPtr dqFs dqPath tree pathBytes content
    physAvail slotsAvail hpl hctx hm

end LibsignalBinary.Proofs.Cli.IoReadFile
