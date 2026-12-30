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
public import VerifiedLibraries.RustStdX86.Proofs.LangStartDefs

import ProofLib.X86.Lowering.Placement
import ProofLib.X86.Lowering.CertReloc
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras
import VerifiedLibraries.RustStdX86.Proofs.StepCommon
import VerifiedLibraries.RustStdX86.Proofs.LangStartBase

/-!
# Stage 4 (`0x314..0x3e8`): `SIGSEGV` & `SIGBUS` Handlers for `lang_start_internal`
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

/-! ### Stage 4 (`0x314..0x3e8`): `SIGSEGV` & `SIGBUS` Alternate-Stack Signal Handlers -/

private theorem ls_sigaction_query_to_uninit (addr oldH : BitVec 64) :
    (X86.ptsToU64 addr .full oldH ∗
     X86.ptsToUninit (addr + 8#64) 128 ∗
     X86.ptsToUninit (addr + 136#64) 4 ∗
     X86.ptsToUninit (addr + 140#64) 12) ⊢
      |==> X86.ptsToUninit addr 152 := by
  have h0 : X86.ptsToU64 addr .full oldH ⊢ |==> X86.ptsToUninit addr 8 := by
    unfold X86.ptsToU64
    exact X86.ptsTo_to_uninit addr (AsmCore.leBytes64 oldH)
  have h1 : (X86.ptsToU64 addr .full oldH ∗
      (X86.ptsToUninit (addr + 8#64) 128 ∗
       X86.ptsToUninit (addr + 136#64) 4 ∗
       X86.ptsToUninit (addr + 140#64) 12)) ⊢
      |==> (X86.ptsToUninit addr 8 ∗
         (X86.ptsToUninit (addr + 8#64) 128 ∗
          X86.ptsToUninit (addr + 136#64) 4 ∗
          X86.ptsToUninit (addr + 140#64) 12)) :=
    X86.Entails.trans (X86.sepConj_mono_left _ h0) (X86.bupd_frame_r _ _)
  have hJoin : (X86.ptsToUninit addr 8 ∗
      (X86.ptsToUninit (addr + 8#64) 128 ∗
       X86.ptsToUninit (addr + 136#64) 4 ∗
       X86.ptsToUninit (addr + 140#64) 12)) = X86.ptsToUninit addr 152 := by
    have hA : X86.ptsToUninit (addr + 136#64) 16 =
        X86.ptsToUninit (addr + 136#64) 4 ∗ X86.ptsToUninit (addr + 140#64) 12 := by
      have h := X86.ptsToUninit_add (addr := addr + 136#64) (n := 4) (m := 12) le16_pow64_ls
      rw [bv64_add_ofNat_const addr 136#64 4 140#64] at h; exact h
    have hB : X86.ptsToUninit (addr + 8#64) 144 =
        X86.ptsToUninit (addr + 8#64) 128 ∗ X86.ptsToUninit (addr + 136#64) 16 := by
      have h := X86.ptsToUninit_add (addr := addr + 8#64) (n := 128) (m := 16) (Nat.le_trans (by decide) le152_pow64_ls)
      rw [bv64_add_ofNat_const addr 8#64 128 136#64] at h; exact h
    have hC : X86.ptsToUninit addr 152 =
        X86.ptsToUninit addr 8 ∗ X86.ptsToUninit (addr + 8#64) 144 := by
      have h := X86.ptsToUninit_add (addr := addr) (n := 8) (m := 144) le152_pow64_ls
      rw [show addr + BitVec.ofNat 64 8 = addr + 8#64 by bv_omega] at h; exact h
    rw [hC, hB, hA]
  exact X86.Entails.trans (by sep_perm) (X86.Entails.trans h1 (X86.bupd_mono (X86.Entails.of_eq hJoin)))

/-- Pre-verified code-slice & relocation proofs for one `0x6a`-byte `sigaction` installation block
    (`off0 = 0x314` for `SIGSEGV=0xb` or `off0 = 0x37e` for `SIGBUS=0x7`). -/
private structure LsSigBlockCode (pl : LinkPlacement) (slice : List (BitVec 8))
    (off0 : Nat) (signum : BitVec 64) (signumByte : BitVec 8) : Prop where
  hSignum32 : (signum.truncate 32).zeroExtend 64 = signum
  hDecMovEdi : X86.decode [0xbf#8, signumByte, 0x00#8, 0x00#8, 0x00#8] =
    some (.mov .D32 (.reg .rdi) (.imm signum), 5)
  h00 : X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
    X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 off0)
      [0x48#8, 0x8d#8, 0x95#8, 0x20#8, 0xff#8, 0xff#8, 0xff#8]
  h07 : X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
    X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x07))
      [0xbf#8, signumByte, 0x00#8, 0x00#8, 0x00#8]
  h0c : X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
    X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x0c))
      [0x31#8, 0xf6#8]
  h0eMem : { offset := off0 + 0x10, kind := .gotpcrel, target := .sym "sigaction" false, addend := -4 } ∈
    langStartInternalAtom.relocs
  h0eNotTls : notTlsPaired langStartInternalAtom.relocs
    { offset := off0 + 0x10, kind := .gotpcrel, target := .sym "sigaction" false, addend := -4 }
  h0eClear : ∀ r1 ∈ langStartInternalAtom.relocs, r1.offset < off0 + 0x10 →
    r1.kind ≠ .tlsld ∧
    (r1.kind = .tlsgd → r1.offset + 12 + 3 ≤ off0 + 0x10) ∧
    (r1.kind ≠ .tlsgd → r1.offset + relocWidth r1.kind + 3 ≤ off0 + 0x10)
  h0eOrig : (langStartInternalAtom.bytes.drop (off0 + 0x0e)).take 2 = [0xFF#8, 0x15#8]
  h14 : X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
    X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x14))
      [0x48#8, 0x83#8, 0xbd#8, 0x20#8, 0xff#8, 0xff#8, 0xff#8, 0x00#8]
  h1c : X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
    X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x1c))
      [0x75#8, 0x4c#8]
  h1e : ∃ b0 b1 b2 b3 : BitVec 8,
    (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x1e)) + BitVec.ofNat 64 7 +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.atomAddr lsNeedAltstackAtomId ∧
    (X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x1e))
        [0x0f#8, 0xb6#8, 0x05#8, b0, b1, b2, b3])
  h25 : X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
    X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x25))
      [0x84#8, 0xc0#8]
  h27 : X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
    X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x27))
      [0x75#8, 0x18#8]
  h29 : ∃ b0 b1 b2 b3 : BitVec 8,
    (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x29)) + BitVec.ofNat 64 7 +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.atomAddr lsNeedAltstackAtomId ∧
    (X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x29))
        [0xc6#8, 0x05#8, b0, b1, b2, b3, 0x01#8])
  h30 : X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
    X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x30))
      [0xbf#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]
  h35Mem : { offset := off0 + 0x36, kind := .plt32, target := .atom lsMakeHandlerAtomId 0, addend := -4 } ∈
    langStartInternalAtom.relocs
  h35NotTls : notTlsPaired langStartInternalAtom.relocs
    { offset := off0 + 0x36, kind := .plt32, target := .atom lsMakeHandlerAtomId 0, addend := -4 }
  h35NoPre : sliceHasNoReloc langStartInternalAtom.relocs (off0 + 0x35) 1 = true
  h35Orig : (langStartInternalAtom.bytes.drop (off0 + 0x35)).take 1 = [0xE8#8]
  h35Bound : off0 + 0x35 + 5 ≤ langStartInternalAtom.bytes.length
  h3a : ∃ b0 b1 b2 b3 : BitVec 8,
    (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x3a)) + BitVec.ofNat 64 7 +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.atomAddr lsMainAltstackAtomId ∧
    (X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x3a))
        [0x48#8, 0x89#8, 0x05#8, b0, b1, b2, b3])
  h41 : X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
    X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x41))
      [0xc7#8, 0x45#8, 0xa8#8, 0x04#8, 0x00#8, 0x00#8, 0x08#8]
  h48 : ∃ b0 b1 b2 b3 : BitVec 8,
    (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x48)) + BitVec.ofNat 64 7 +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.atomAddr lsSignalHandlerAtomId ∧
    (X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x48))
        [0x48#8, 0x8d#8, 0x05#8, b0, b1, b2, b3])
  h4f : X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
    X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x4f))
      [0x48#8, 0x89#8, 0x85#8, 0x20#8, 0xff#8, 0xff#8, 0xff#8]
  h56 : X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
    X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x56))
      [0x48#8, 0x8d#8, 0xb5#8, 0x20#8, 0xff#8, 0xff#8, 0xff#8]
  h5d : X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
    X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x5d))
      [0xbf#8, signumByte, 0x00#8, 0x00#8, 0x00#8]
  h62 : X86.codeAt (pl.atomAddr langStartInternalAtom.id) slice ⊢
    X86.codeAt (pl.atomAddr langStartInternalAtom.id + BitVec.ofNat 64 (off0 + 0x62))
      [0x31#8, 0xd2#8]
  h64Mem : { offset := off0 + 0x66, kind := .gotpcrel, target := .sym "sigaction" false, addend := -4 } ∈
    langStartInternalAtom.relocs
  h64NotTls : notTlsPaired langStartInternalAtom.relocs
    { offset := off0 + 0x66, kind := .gotpcrel, target := .sym "sigaction" false, addend := -4 }
  h64Clear : ∀ r1 ∈ langStartInternalAtom.relocs, r1.offset < off0 + 0x66 →
    r1.kind ≠ .tlsld ∧
    (r1.kind = .tlsgd → r1.offset + 12 + 3 ≤ off0 + 0x66) ∧
    (r1.kind ≠ .tlsgd → r1.offset + relocWidth r1.kind + 3 ≤ off0 + 0x66)
  h64Orig : (langStartInternalAtom.bytes.drop (off0 + 0x64)).take 2 = [0xFF#8, 0x15#8]

private theorem ls_sigaction_block {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tls : Option (BitVec 64)} {off0 : Nat} {signum : BitVec 64} {signumByte : BitVec 8}
    {rbIn : X86Regs} {rsp rbp mainVtable argc mainData argv : BitVec 64}
    {needAltIn : BitVec 8} {mainAltIn oldHandler pageSize : BitVec 64}
    {P QQuery : X86.SepProp} {QOut : BitVec 64 → X86.SepProp} {cap' calleeStackNeed : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice langStartInternalAtom pl slice = true)
    (hblk : LsSigBlockCode pl slice off0 signum signumByte)
    (hDefSigaction : pl.isUndefWeakTarget (.sym "sigaction" false) = false)
    (hGotSigaction : ctx ⊢ GotSlotFrozen pl (.sym "sigaction" false))
    (hQuery : FnSpecAt runCfg (pl.symAddr "sigaction") ctx
      (lsSigactionQueryFnSpec signum (rbp - 0xe0#64) oldHandler P QQuery calleeStackNeed tls))
    (hMakeHandler : oldHandler = 0#64 → needAltIn = 0#8 →
      FnSpecAt runCfg (pl.atomAddr lsMakeHandlerAtomId) ctx
        (lsMakeHandlerFnSpec
          (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ QQuery)
          (fun altstackPtr =>
           X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ QOut altstackPtr)
          calleeStackNeed tls))
    (hNoMakeHandler : ¬ (oldHandler = 0#64 ∧ needAltIn = 0#8) → QQuery ⊢ QOut mainAltIn)
    (hInstall : oldHandler = 0#64 →
      ∀ (mainAltOut : BitVec 64),
        FnSpecAt runCfg (pl.symAddr "sigaction") ctx
          (lsSigactionInstallFnSpec signum (rbp - 0xe0#64) (pl.atomAddr lsSignalHandlerAtomId)
            (QOut mainAltOut) (QOut mainAltOut) calleeStackNeed tls))
    (hRsp : rbIn.readReg64 .rsp = rsp) (hRbp : rbIn.readReg64 .rbp = rbp)
    (hRbx : rbIn.readReg64 .rbx = mainVtable) (hR12 : rbIn.readReg64 .r12 = argc)
    (hR14 : rbIn.readReg64 .r14 = mainData) (hR15 : rbIn.readReg64 .r15 = argv)
    (hDf : rbIn.rflags.df = false) (hAlign : X86.rspAligned16 rsp)
    (hRspGe : 8 ≤ rsp.toNat) (hCap : calleeStackNeed + 8 ≤ cap')
    (hBufNe : rbp - 0xe0#64 ≠ 0#64) :
    let base := pl.atomAddr langStartInternalAtom.id
    let needAltOut := if oldHandler = 0#64 then (if needAltIn = 0#8 then 1#8 else needAltIn) else needAltIn
    X86.Reaches runCfg (base + BitVec.ofNat 64 off0)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
       X86.regsOwn rbIn ∗ X86.stackBytes rsp cap' ∗
       X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
       X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltIn] ∗
       X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltIn ∗
       X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P)
      (fun pc' =>
        ⌜pc' = base + BitVec.ofNat 64 (off0 + 0x6a)⌝ ∗
        ∃ₛ rbOut : X86Regs, ∃ₛ mainAltOut : BitVec 64,
          ⌜rbOut.readReg64 .rsp = rsp ∧ rbOut.readReg64 .rbp = rbp ∧
           rbOut.readReg64 .rbx = mainVtable ∧ rbOut.readReg64 .r12 = argc ∧
           rbOut.readReg64 .r14 = mainData ∧ rbOut.readReg64 .r15 = argv ∧
           rbOut.rflags.df = false ∧
           (¬ (oldHandler = 0#64 ∧ needAltIn = 0#8) → mainAltOut = mainAltIn)⌝ ∗
          X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
          X86.regsOwn rbOut ∗ X86.stackBytes rsp cap' ∗
          X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
          X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltOut] ∗
          X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltOut ∗
          X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ QOut mainAltOut) := by
  intro base needAltOut
  -- +0x00 (7B): lea rdx, [rbp - 0xe0]
  have h00 := step_lea_baseDisp (cfg := runCfg) (pc := base + BitVec.ofNat 64 off0)
    (disp := (-0xe0 : BitVec 64)) (bs := [0x48#8, 0x8d#8, 0x95#8, 0x20#8, 0xff#8, 0xff#8, 0xff#8])
    (dst := .rdx) (base := .rbp) (rb := rbIn) (hNoExt _) (by decide) (by decide) (by decide)
  rw [hRbp, (show rbp + (-0xe0 : BitVec 64) = rbp - 0xe0#64 from bv64_add_neg_eq_sub rbp 0xe0#64)] at h00
  refine ls_bind (step_with_code hblk.h00 h00) (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat]
  let rb07 := rbIn.writeReg64 .rdx (rbp - 0xe0#64)
  -- +0x07 (5B): mov edi, signum
  have h07 := step_mov_reg32_imm (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off0 + 0x07))
    (imm := signum) (bs := [0xbf#8, signumByte, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdi) (rb := rb07)
    (hNoExt _) (by simp) (by simp) hblk.hDecMovEdi
  rw [hblk.hSignum32] at h07
  refine ls_bind (step_with_code hblk.h07 h07) (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat, show off0 + 0x07 + 5 = off0 + 0x0c by omega]
  let rb0c := rb07.writeReg64 .rdi signum
  -- +0x0c (2B): xor esi, esi
  have h0c := step_xor_reg32_self (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off0 + 0x0c))
    (bs := [0x31#8, 0xf6#8]) (r := .rsi) (rb := rb0c) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hblk.h0c h0c (by sep_perm) fun rb0e hAg0e => ?_
  dsimp only [List.length]; rw [bv64_add_ofNat, show off0 + 0x0c + 2 = off0 + 0x0e by omega]
  have hReg0e : ∀ r : Reg64, rb0e.readReg64 r = (rb0c.writeReg64 .rsi 0#64).readReg64 r := fun r =>
    (readReg64_of_agree0 hAg0e r).symm
  have hDf0e : rb0e.rflags.df = false := by
    have := rflags_df_of_agree_af hAg0e; rw [← this]; exact hDf
  have hRsp0e : rb0e.readReg64 .rsp = rsp := by
    simp [hReg0e, rb0c, rb07, readReg64_writeReg64_of_ne, hRsp]
  have hRbp0e : rb0e.readReg64 .rbp = rbp := by
    simp [hReg0e, rb0c, rb07, readReg64_writeReg64_of_ne, hRbp]
  have hRdi0e : rb0e.readReg64 .rdi = signum := by
    simp [hReg0e, rb0c, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hRsi0e : rb0e.readReg64 .rsi = 0#64 := by
    simp [hReg0e, readReg64_writeReg64_self]
  have hRdx0e : rb0e.readReg64 .rdx = rbp - 0xe0#64 := by
    simp [hReg0e, rb0c, rb07, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  -- +0x0e (6B): call [GOT(sigaction)] (query)
  have hCallQ := step_got_call_ls (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
    (r := { offset := off0 + 0x10, kind := .gotpcrel, target := .sym "sigaction" false, addend := -4 })
    (off := off0 + 0x0e)
    (fnSpec := lsSigactionQueryFnSpec signum (rbp - 0xe0#64) oldHandler P QQuery calleeStackNeed tls)
    (rb := rb0e) (cap := cap')
    hNoExt hreal hblk.h0eMem rfl hblk.h0eNotTls hblk.h0eClear
    rfl (by dsimp only; omega) rfl hDefSigaction hblk.h0eOrig hGotSigaction rsp_not_mem_sysv6_argLocs
    (by rw [hRsp0e]; exact hAlign) (by rw [hRsp0e]; exact hRspGe) hDf0e hCap
    (by simp [LinkPlacement.codeTargetBase, hDefSigaction, LinkPlacement.targetBase]; exact hQuery)
  refine step_call_bind_frame_ls
    (PFrame := X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
      X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltIn] ∗
      X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltIn ∗
      X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize)
    (by
      dsimp only [lsSigactionQueryFnSpec]; rw [Helpers.readCallConvArgs_sysv6, hRsp0e]
      dsimp only [lsSigactionQueryFnSpec]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
              X86.regsOwn rb0e ∗ X86.stackBytes rsp cap' ∗
              (X86.ptsToUninit (rbp - 0xe0#64) 152 ∗ P)) ∗
             (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
              X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltIn] ∗
              X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltIn ∗
              X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize))) ?_
      refine X86.sepConj_mono_left _ ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
      exact X86.pure_sepConj_intro_left (And.intro hRdi0e (And.intro hRsi0e (And.intro hRdx0e hBufNe))) X86.Entails.rfl)
    hCallQ fun rb14 => ?_
  dsimp only [lsSigactionQueryFnSpec]
  rw [show off0 + 0x0e + 6 = off0 + 0x14 by omega, hRsp0e]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb14.readReg64 .rsp = rsp ∧ SysvPreserved sysv6Cc (rb0e.writeReg64 .rsp (rsp - 8#64)) rb14⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp14, hPres14⟩ => ?_
  have hDf14 : rb14.rflags.df = false := sysv_df_eq hPres14 hDf0e
  have hRbp14 : rb14.readReg64 .rbp = rbp := by
    have := sysv_reg_eq hPres14 .rbp; simpa [hRbp0e] using this
  have hRbx14 : rb14.readReg64 .rbx = mainVtable := by
    have := sysv_reg_eq hPres14 .rbx
    simpa [hReg0e, rb0c, rb07, readReg64_writeReg64_of_ne, hRbx] using this
  have hR12_14 : rb14.readReg64 .r12 = argc := by
    have := sysv_reg_eq hPres14 .r12
    simpa [hReg0e, rb0c, rb07, readReg64_writeReg64_of_ne, hR12] using this
  have hR14_14 : rb14.readReg64 .r14 = mainData := by
    have := sysv_reg_eq hPres14 .r14
    simpa [hReg0e, rb0c, rb07, readReg64_writeReg64_of_ne, hR14] using this
  have hR15_14 : rb14.readReg64 .r15 = argv := by
    have := sysv_reg_eq hPres14 .r15
    simpa [hReg0e, rb0c, rb07, readReg64_writeReg64_of_ne, hR15] using this
  -- +0x14 (8B): cmp QWORD [rbp - 0xe0], 0
  have h14 := step_cmp_mem64_imm (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off0 + 0x14))
    (disp := (-0xe0 : BitVec 64)) (imm := 0#64)
    (bs := [0x48#8, 0x83#8, 0xbd#8, 0x20#8, 0xff#8, 0xff#8, 0xff#8, 0x00#8])
    (base := .rbp) (rb := rb14) (dq := .full) (v := oldHandler)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [hRbp14, (show rbp + (-0xe0 : BitVec 64) = rbp - 0xe0#64 from bv64_add_neg_eq_sub rbp 0xe0#64)] at h14
  refine ls_bind (step_with_code hblk.h14 h14) (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat, show off0 + 0x14 + 8 = off0 + 0x1c by omega]
  let rf1c := (computeSub .Q64 oldHandler 0#64 false rb14.rflags.df).2
  let rb1c := rb14.setRFlags rf1c
  -- +0x1c (2B): jne off0 + 0x6a
  have h1c := step_jcc_rel (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off0 + 0x1c))
    (cc := .ne) (disp := 0x4c#64) (bs := [0x75#8, 0x4c#8]) (rb := rb1c)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code hblk.h1c h1c) (by sep_perm) ?_
  dsimp only [List.length]
  by_cases hOld0 : oldHandler = 0#64
  · -- oldHandler = 0: jne NOT taken -> install handler
    have hNeFalse : evalCond .ne rb1c.rflags = false := by
      simp only [evalCond, rb1c, rf1c, X86Regs.setRFlags, hOld0, computeSub, opSizeMask,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bv64_and_mask64_ls, BitVec.sub_zero]; rfl
    rw [hNeFalse, ite_eq_right (by decide), bv64_add_ofNat, show off0 + 0x1c + 2 = off0 + 0x1e by omega]
    -- Shared tail from +0x41 to +0x6a
    have hTail41 : ∀ (rb41 : X86Regs) (mainAltOut : BitVec 64),
        (¬ (oldHandler = 0#64 ∧ needAltIn = 0#8) → mainAltOut = mainAltIn) →
        rb41.readReg64 .rsp = rsp → rb41.readReg64 .rbp = rbp →
        rb41.readReg64 .rbx = mainVtable → rb41.readReg64 .r12 = argc →
        rb41.readReg64 .r14 = mainData → rb41.readReg64 .r15 = argv →
        rb41.rflags.df = false →
        X86.Reaches runCfg (base + BitVec.ofNat 64 (off0 + 0x41))
          (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
           X86.regsOwn rb41 ∗ X86.stackBytes rsp cap' ∗
           X86.ptsToU64 (rbp - 0xe0#64) .full oldHandler ∗
           X86.ptsToUninit (rbp - 0xe0#64 + 8#64) 128 ∗
           X86.ptsToUninit (rbp - 0xe0#64 + 136#64) 4 ∗
           X86.ptsToUninit (rbp - 0xe0#64 + 140#64) 12 ∗
           X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltOut] ∗
           X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltOut ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ QOut mainAltOut)
          (fun pc' =>
            ⌜pc' = base + BitVec.ofNat 64 (off0 + 0x6a)⌝ ∗
            ∃ₛ rbOut : X86Regs, ∃ₛ mainAltOut' : BitVec 64,
              ⌜rbOut.readReg64 .rsp = rsp ∧ rbOut.readReg64 .rbp = rbp ∧
               rbOut.readReg64 .rbx = mainVtable ∧ rbOut.readReg64 .r12 = argc ∧
               rbOut.readReg64 .r14 = mainData ∧ rbOut.readReg64 .r15 = argv ∧
               rbOut.rflags.df = false ∧
               (¬ (oldHandler = 0#64 ∧ needAltIn = 0#8) → mainAltOut' = mainAltIn)⌝ ∗
              X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
              X86.regsOwn rbOut ∗ X86.stackBytes rsp cap' ∗
              X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
              X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltOut] ∗
              X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltOut' ∗
              X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ QOut mainAltOut') := by
      intro rb41 mainAltOut hMainEq hRsp41 hRbp41 hRbx41 hR12_41 hR14_41 hR15_41 hDf41
      -- +0x41 (7B): mov DWORD [rbp - 0x58], 0x8000004
      have h41 := step_mov_mem32_imm_uninit (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off0 + 0x41))
        (disp := (-0x58 : BitVec 64)) (imm := 0x8000004#64)
        (bs := [0xc7#8, 0x45#8, 0xa8#8, 0x04#8, 0x00#8, 0x00#8, 0x08#8])
        (base := .rbp) (rb := rb41) (hNoExt _) (by decide) (by decide) (by decide)
      rw [hRbp41, show rbp + (-0x58 : BitVec 64) = rbp - 0xe0#64 + 136#64 by bv_omega,
        show (0x8000004#64 : BitVec 64).truncate 32 = 0x8000004#32 from rfl] at h41
      refine ls_bind (step_with_code hblk.h41 h41) (by sep_perm) ?_
      dsimp only [List.length]; rw [bv64_add_ofNat, show off0 + 0x41 + 7 = off0 + 0x48 by omega]
      -- +0x48 (7B): lea rax, [signal_handler]
      obtain ⟨s0, s1, s2, s3, hAddr48, hCode48⟩ := hblk.h48
      have h48 := step_lea_rip (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off0 + 0x48))
        (disp := (X86.Obj.word32OfBytesLE [s0, s1, s2, s3] 0).signExtend 64)
        (bs := [0x48#8, 0x8d#8, 0x05#8, s0, s1, s2, s3]) (dst := .rax) (rb := rb41)
        (hNoExt _) (by simp) (by simp) (decode_lea_rax_rip32 s0 s1 s2 s3)
      have hlen7s : ([0x48#8, 0x8d#8, 0x05#8, s0, s1, s2, s3] : List (BitVec 8)).length = 7 := rfl
      rw [hlen7s, hAddr48] at h48
      refine ls_bind (step_with_code hCode48 h48) (by sep_perm) ?_
      rw [bv64_add_ofNat, show off0 + 0x48 + 7 = off0 + 0x4f by omega]
      let rb4f := rb41.writeReg64 .rax (pl.atomAddr lsSignalHandlerAtomId)
      -- +0x4f (7B): mov QWORD [rbp - 0xe0], rax
      have h4f := step_mov_mem64_reg64_ptsTo (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off0 + 0x4f))
        (disp := (-0xe0 : BitVec 64)) (bs := [0x48#8, 0x89#8, 0x85#8, 0x20#8, 0xff#8, 0xff#8, 0xff#8])
        (base := .rbp) (src := .rax) (rb := rb4f) (vOld := oldHandler)
        (hNoExt _) (by decide) (by decide) (by decide)
      have hRbp4f : rb4f.readReg64 .rbp = rbp := by simp [rb4f, readReg64_writeReg64_of_ne, hRbp41]
      rw [hRbp4f, show rb4f.readReg64 .rax = pl.atomAddr lsSignalHandlerAtomId from readReg64_writeReg64_self _ _ _,
        (show rbp + (-0xe0 : BitVec 64) = rbp - 0xe0#64 from bv64_add_neg_eq_sub rbp 0xe0#64)] at h4f
      refine ls_bind (step_with_code hblk.h4f h4f) (by sep_perm) ?_
      dsimp only [List.length]; rw [bv64_add_ofNat, show off0 + 0x4f + 7 = off0 + 0x56 by omega]
      -- +0x56 (7B): lea rsi, [rbp - 0xe0]
      have h56 := step_lea_baseDisp (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off0 + 0x56))
        (disp := (-0xe0 : BitVec 64)) (bs := [0x48#8, 0x8d#8, 0xb5#8, 0x20#8, 0xff#8, 0xff#8, 0xff#8])
        (dst := .rsi) (base := .rbp) (rb := rb4f) (hNoExt _) (by decide) (by decide) (by decide)
      rw [hRbp4f, (show rbp + (-0xe0 : BitVec 64) = rbp - 0xe0#64 from bv64_add_neg_eq_sub rbp 0xe0#64)] at h56
      refine ls_bind (step_with_code hblk.h56 h56) (by sep_perm) ?_
      dsimp only [List.length]; rw [bv64_add_ofNat, show off0 + 0x56 + 7 = off0 + 0x5d by omega]
      let rb5d := rb4f.writeReg64 .rsi (rbp - 0xe0#64)
      -- +0x5d (5B): mov edi, signum
      have h5d := step_mov_reg32_imm (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off0 + 0x5d))
        (imm := signum) (bs := [0xbf#8, signumByte, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdi) (rb := rb5d)
        (hNoExt _) (by simp) (by simp) hblk.hDecMovEdi
      rw [hblk.hSignum32] at h5d
      refine ls_bind (step_with_code hblk.h5d h5d) (by sep_perm) ?_
      dsimp only [List.length]; rw [bv64_add_ofNat, show off0 + 0x5d + 5 = off0 + 0x62 by omega]
      let rb62 := rb5d.writeReg64 .rdi signum
      -- +0x62 (2B): xor edx, edx
      have h62 := step_xor_reg32_self (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off0 + 0x62))
        (bs := [0x31#8, 0xd2#8]) (r := .rdx) (rb := rb62) (hNoExt _) (by decide) (by decide) (by decide)
      refine step_bind_exists_pure hblk.h62 h62 (by sep_perm) fun rb64 hAg64 => ?_
      dsimp only [List.length]; rw [bv64_add_ofNat, show off0 + 0x62 + 2 = off0 + 0x64 by omega]
      have hReg64 : ∀ r : Reg64, rb64.readReg64 r = (rb62.writeReg64 .rdx 0#64).readReg64 r := fun r =>
        (readReg64_of_agree0 hAg64 r).symm
      have hDf64 : rb64.rflags.df = false := by
        have := rflags_df_of_agree_af hAg64; rw [← this]; exact hDf41
      have hRsp64 : rb64.readReg64 .rsp = rsp := by
        simp [hReg64, rb62, rb5d, rb4f, readReg64_writeReg64_of_ne, hRsp41]
      have hRdi64 : rb64.readReg64 .rdi = signum := by
        simp [hReg64, rb62, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
      have hRsi64 : rb64.readReg64 .rsi = rbp - 0xe0#64 := by
        simp [hReg64, rb62, rb5d, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
      have hRdx64 : rb64.readReg64 .rdx = 0#64 := by simp [hReg64, readReg64_writeReg64_self]
      -- +0x64 (6B): call [GOT(sigaction)] (install)
      have hCallI := step_got_call_ls (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
        (r := { offset := off0 + 0x66, kind := .gotpcrel, target := .sym "sigaction" false, addend := -4 })
        (off := off0 + 0x64)
        (fnSpec := lsSigactionInstallFnSpec signum (rbp - 0xe0#64) (pl.atomAddr lsSignalHandlerAtomId)
          (QOut mainAltOut) (QOut mainAltOut) calleeStackNeed tls)
        (rb := rb64) (cap := cap')
        hNoExt hreal hblk.h64Mem rfl hblk.h64NotTls hblk.h64Clear
        rfl (by dsimp only; omega) rfl hDefSigaction hblk.h64Orig hGotSigaction rsp_not_mem_sysv6_argLocs
        (by rw [hRsp64]; exact hAlign) (by rw [hRsp64]; exact hRspGe) hDf64 hCap
        (by simp [LinkPlacement.codeTargetBase, hDefSigaction, LinkPlacement.targetBase]; exact hInstall hOld0 mainAltOut)
      refine step_call_bind_frame_ls
        (PFrame := X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
          X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltOut] ∗
          X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltOut ∗
          X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize)
        (by
          dsimp only [lsSigactionInstallFnSpec]; rw [Helpers.readCallConvArgs_sysv6, hRsp64]
          dsimp only [lsSigactionInstallFnSpec]
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
                  X86.regsOwn rb64 ∗ X86.stackBytes rsp cap' ∗
                  (X86.ptsToU64 (rbp - 0xe0#64) .full (pl.atomAddr lsSignalHandlerAtomId) ∗
                   X86.ptsToUninit (rbp - 0xe0#64 + 8#64) 128 ∗
                   X86.ptsToU32 (rbp - 0xe0#64 + 136#64) .full 0x8000004#32 ∗
                   X86.ptsToUninit (rbp - 0xe0#64 + 140#64) 12 ∗ QOut mainAltOut)) ∗
                 (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
                  X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltOut] ∗
                  X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltOut ∗
                  X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize))) ?_
          refine X86.sepConj_mono_left _ ?_
          refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
          exact X86.pure_sepConj_intro_left (And.intro hRdi64 (And.intro hRsi64 (And.intro hRdx64 hBufNe))) X86.Entails.rfl)
        hCallI fun rb6a => ?_
      dsimp only [lsSigactionInstallFnSpec]
      rw [show off0 + 0x64 + 6 = off0 + 0x6a by omega, hRsp64]
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (⌜rb6a.readReg64 .rsp = rsp ∧ SysvPreserved sysv6Cc (rb64.writeReg64 .rsp (rsp - 8#64)) rb6a⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun ⟨hRsp6a, hPres6a⟩ => ?_
      refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg (base + BitVec.ofNat 64 (off0 + 0x6a)) _)
      refine X86.Entails.trans ?_
        (X86.sepExists_intro
          (fun rbOut' =>
            ∃ₛ mainAltOut' : BitVec 64,
              ⌜rbOut'.readReg64 .rsp = rsp ∧ rbOut'.readReg64 .rbp = rbp ∧
               rbOut'.readReg64 .rbx = mainVtable ∧ rbOut'.readReg64 .r12 = argc ∧
               rbOut'.readReg64 .r14 = mainData ∧ rbOut'.readReg64 .r15 = argv ∧
               rbOut'.rflags.df = false ∧
               (¬ (oldHandler = 0#64 ∧ needAltIn = 0#8) → mainAltOut' = mainAltIn)⌝ ∗
              X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
              X86.regsOwn rbOut' ∗ X86.stackBytes rsp cap' ∗
              X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
              X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltOut] ∗
              X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltOut' ∗
              X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ QOut mainAltOut')
          rb6a)
      refine X86.Entails.trans ?_
        (X86.sepExists_intro
          (fun mainAltOut' =>
            ⌜rb6a.readReg64 .rsp = rsp ∧ rb6a.readReg64 .rbp = rbp ∧
             rb6a.readReg64 .rbx = mainVtable ∧ rb6a.readReg64 .r12 = argc ∧
             rb6a.readReg64 .r14 = mainData ∧ rb6a.readReg64 .r15 = argv ∧
             rb6a.rflags.df = false ∧
             (¬ (oldHandler = 0#64 ∧ needAltIn = 0#8) → mainAltOut' = mainAltIn)⌝ ∗
            X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
            X86.regsOwn rb6a ∗ X86.stackBytes rsp cap' ∗
            X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
            X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltOut] ∗
            X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltOut' ∗
            X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ QOut mainAltOut')
          mainAltOut)
      refine X86.pure_sepConj_intro_left ?_ (by sep_perm)
      refine ⟨hRsp6a,
        by have := sysv_reg_eq hPres6a .rbp; simpa [hReg64, rb62, rb5d, rb4f, readReg64_writeReg64_of_ne, hRbp41] using this,
        by have := sysv_reg_eq hPres6a .rbx; simpa [hReg64, rb62, rb5d, rb4f, readReg64_writeReg64_of_ne, hRbx41] using this,
        by have := sysv_reg_eq hPres6a .r12; simpa [hReg64, rb62, rb5d, rb4f, readReg64_writeReg64_of_ne, hR12_41] using this,
        by have := sysv_reg_eq hPres6a .r14; simpa [hReg64, rb62, rb5d, rb4f, readReg64_writeReg64_of_ne, hR14_41] using this,
        by have := sysv_reg_eq hPres6a .r15; simpa [hReg64, rb62, rb5d, rb4f, readReg64_writeReg64_of_ne, hR15_41] using this,
        sysv_df_eq hPres6a hDf64, hMainEq⟩
    -- +0x1e (7B): movzx eax, BYTE [NEED_ALTSTACK_0]
    obtain ⟨n0, n1, n2, n3, hAddr1e, hCode1e⟩ := hblk.h1e
    have h1e := step_movzx_reg32_rip_mem8_ls (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off0 + 0x1e))
      (disp := (X86.Obj.word32OfBytesLE [n0, n1, n2, n3] 0).signExtend 64)
      (bs := [0x0f#8, 0xb6#8, 0x05#8, n0, n1, n2, n3]) (dst := .rax) (rb := rb1c)
      (dq := .full) (b := needAltIn) (hNoExt _) (by simp) (by simp) (decode_movzx_eax_rip8 n0 n1 n2 n3)
    have hlen7n : ([0x0f#8, 0xb6#8, 0x05#8, n0, n1, n2, n3] : List (BitVec 8)).length = 7 := rfl
    rw [hlen7n, hAddr1e] at h1e
    refine ls_bind (step_with_code hCode1e h1e) (by sep_perm) ?_
    rw [bv64_add_ofNat, show off0 + 0x1e + 7 = off0 + 0x25 by omega]
    let rb25 := rb1c.writeReg64 .rax (needAltIn.zeroExtend 64)
    -- +0x25 (2B): test al, al
    have h25 := step_test_reg8_reg8 (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off0 + 0x25))
      (bs := [0x84#8, 0xc0#8]) (r1 := .al) (r2 := .al) (rb := rb25)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine step_bind_exists_pure hblk.h25 h25 (by sep_perm) fun rb27 hAg27 => ?_
    dsimp only [List.length]; rw [bv64_add_ofNat, show off0 + 0x25 + 2 = off0 + 0x27 by omega]
    have hReg27 : ∀ r : Reg64, rb27.readReg64 r = rb25.readReg64 r := fun r =>
      (readReg64_of_agree0 hAg27 r).symm
    have hDf27 : rb27.rflags.df = false := by
      have := rflags_df_of_agree_af hAg27; rw [← this]; exact hDf14
    have hAl25 : rb25.readReg8 .al = needAltIn := by
      change ((rb25.readReg64 .rax).truncate 8) = needAltIn
      rw [show rb25.readReg64 .rax = needAltIn.zeroExtend 64 from readReg64_writeReg64_self _ _ _]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change (BitVec.setWidth 8 (BitVec.setWidth 64 needAltIn)).getLsbD i = needAltIn.getLsbD i
      simp [hi]
    have hZf27 : rb27.rflags.zf = decide (needAltIn = 0#8) := by
      have h1 := rflags_zf_of_agree_af hAg27
      rw [← h1]; dsimp only [X86Regs.setRFlags, computeLogicFlags, opSizeMask]
      rw [hAl25, BitVec.and_self, bv64_zext8_and_mask8]
      by_cases h0 : needAltIn = 0#8
      · subst h0; rfl
      · simp only [h0, decide_false, beq_eq_false_iff_ne]
        intro heq; apply h0
        have := congrArg (BitVec.truncate 8) heq; simpa using this
    -- +0x27 (2B): jne off0 + 0x41
    have h27 := step_jcc_rel (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off0 + 0x27))
      (cc := .ne) (disp := 0x18#64) (bs := [0x75#8, 0x18#8]) (rb := rb27)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine ls_bind (step_with_code hblk.h27 h27) (by sep_perm) ?_
    dsimp only [List.length]
    by_cases hNeed0 : needAltIn = 0#8
    · -- needAltIn = 0: jne NOT taken -> set NEED_ALTSTACK_0 = 1, call make_handler(1), store MAIN_ALTSTACK_0
      have hNeF : evalCond .ne rb27.rflags = false := by simp [evalCond, hZf27, hNeed0]
      rw [hNeF, ite_eq_right (by decide), bv64_add_ofNat, show off0 + 0x27 + 2 = off0 + 0x29 by omega]
      -- +0x29 (7B): mov BYTE [NEED_ALTSTACK_0], 1
      obtain ⟨m0, m1, m2, m3, hAddr29, hCode29⟩ := hblk.h29
      have h29 := step_mov_mem8_imm_ptsTo (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off0 + 0x29))
        (addr := pl.atomAddr lsNeedAltstackAtomId) (imm := 1#64)
        (m := ripRelAddr ((X86.Obj.word32OfBytesLE [m0, m1, m2, m3] 0).signExtend 64))
        (bs := [0xc6#8, 0x05#8, m0, m1, m2, m3, 0x01#8]) (rb := rb27) (oldB := needAltIn)
        (hNoExt _) (by simp) (by simp) (decode_mov_rip8_imm1 m0 m1 m2 m3)
        (fun s hrip _ => by
          simp only [X86.evalAddr, X86.evalEffectiveOffset, hrip, ↓reduceIte, List.length]
          exact hAddr29)
      have hlen7m : ([0xc6#8, 0x05#8, m0, m1, m2, m3, 0x01#8] : List (BitVec 8)).length = 7 := rfl
      rw [hlen7m, show (1#64 : BitVec 64).truncate 8 = 1#8 from rfl] at h29
      refine ls_bind (step_with_code hCode29 h29) (by sep_perm) ?_
      rw [bv64_add_ofNat, show off0 + 0x29 + 7 = off0 + 0x30 by omega]
      -- +0x30 (5B): mov edi, 1
      have h30 := step_mov_reg32_imm (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off0 + 0x30))
        (imm := 1#64) (bs := [0xbf#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdi) (rb := rb27)
        (hNoExt _) (by decide) (by decide) (by decide)
      rw [show ((1#64 : BitVec 64).truncate 32).zeroExtend 64 = 1#64 from rfl] at h30
      refine ls_bind (step_with_code hblk.h30 h30) (by sep_perm) ?_
      dsimp only [List.length]; rw [bv64_add_ofNat, show off0 + 0x30 + 5 = off0 + 0x35 by omega]
      let rb35 := rb27.writeReg64 .rdi 1#64
      have hRsp35 : rb35.readReg64 .rsp = rsp := by
        simp [rb35, hReg27, rb25, rb1c, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsp14]
      have hRdi35 : rb35.readReg64 .rdi = 1#64 := readReg64_writeReg64_self _ _ _
      -- +0x35 (5B): call make_handler (.plt32)
      have hCallMH := step_plt_call_ls (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
        (r := { offset := off0 + 0x36, kind := .plt32, target := .atom lsMakeHandlerAtomId 0, addend := -4 })
        (off := off0 + 0x35)
        (fnSpec := lsMakeHandlerFnSpec
          (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ QQuery)
          (fun altstackPtr =>
           X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ QOut altstackPtr)
          calleeStackNeed tls)
        (rb := rb35) (cap := cap')
        hNoExt hreal hblk.h35Mem rfl hblk.h35NotTls rfl rfl hblk.h35NoPre hblk.h35Orig hblk.h35Bound
        rsp_not_mem_sysv6_argLocs (by rw [hRsp35]; exact hAlign) (by rw [hRsp35]; exact hRspGe) hDf27 hCap
        (by simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget,
              BitVec.add_zero]; exact hMakeHandler hOld0 hNeed0)
      refine step_call_bind_frame_ls
        (PFrame := X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
          X86.ptsToU64 (rbp - 0xe0#64) .full oldHandler ∗
          X86.ptsToUninit (rbp - 0xe0#64 + 8#64) 128 ∗
          X86.ptsToUninit (rbp - 0xe0#64 + 136#64) 4 ∗
          X86.ptsToUninit (rbp - 0xe0#64 + 140#64) 12 ∗
          X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltIn)
        (by
          dsimp only [lsMakeHandlerFnSpec]; rw [Helpers.readCallConvArgs_sysv6, hRsp35]
          dsimp only [lsMakeHandlerFnSpec]
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
                  X86.regsOwn rb35 ∗ X86.stackBytes rsp cap' ∗
                  (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
                   X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ QQuery)) ∗
                 (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
                  X86.ptsToU64 (rbp - 0xe0#64) .full oldHandler ∗
                  X86.ptsToUninit (rbp - 0xe0#64 + 8#64) 128 ∗
                  X86.ptsToUninit (rbp - 0xe0#64 + 136#64) 4 ∗
                  X86.ptsToUninit (rbp - 0xe0#64 + 140#64) 12 ∗
                  X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltIn))) ?_
          refine X86.sepConj_mono_left _ ?_
          refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
          exact X86.pure_sepConj_intro_left hRdi35 X86.Entails.rfl)
        hCallMH fun rb3a => ?_
      dsimp only [lsMakeHandlerFnSpec]
      rw [show off0 + 0x35 + 5 = off0 + 0x3a by omega, hRsp35, Helpers.readCallConvRets_sysv6]
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ ((∃ₛ altstackPtr : BitVec 64,
              ⌜[Val.int .w64 (rb3a.readReg64 .rax)] = [Val.int .w64 altstackPtr]⌝ ∗
              (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
               X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ QOut altstackPtr)) ∗ _)) ?_
      rw [X86.sepExists_sepConj_left]
      refine X86.Reaches.exists_left fun altstackPtr => ?_
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (⌜rb3a.readReg64 .rsp = rsp ∧ SysvPreserved sysv6Cc (rb35.writeReg64 .rsp (rsp - 8#64)) rb3a⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun ⟨hRsp3a, hPres3a⟩ => ?_
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (⌜[Val.int .w64 (rb3a.readReg64 .rax)] = [Val.int .w64 altstackPtr]⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun hAltRet => ?_
      have hRax3a : rb3a.readReg64 .rax = altstackPtr := by injection hAltRet with h1; injection h1
      -- +0x3a (7B): mov [MAIN_ALTSTACK_0], rax
      obtain ⟨k0, k1, k2, k3, hAddr3a, hCode3a⟩ := hblk.h3a
      have h3a := step_mov_rip_mem64_reg64_ls (cfg := runCfg) (pc := base + BitVec.ofNat 64 (off0 + 0x3a))
        (disp := (X86.Obj.word32OfBytesLE [k0, k1, k2, k3] 0).signExtend 64)
        (bs := [0x48#8, 0x89#8, 0x05#8, k0, k1, k2, k3]) (src := .rax) (rb := rb3a) (oldVal := mainAltIn)
        (hNoExt _) (by simp) (by simp) (decode_mov_rip64_rax k0 k1 k2 k3)
      have hlen7k : ([0x48#8, 0x89#8, 0x05#8, k0, k1, k2, k3] : List (BitVec 8)).length = 7 := rfl
      rw [hlen7k, hAddr3a, hRax3a] at h3a
      refine ls_bind (step_with_code hCode3a h3a) (by sep_perm) ?_
      rw [bv64_add_ofNat, show off0 + 0x3a + 7 = off0 + 0x41 by omega]
      have hNeedEq : needAltOut = 1#8 := by simp [needAltOut, hOld0, hNeed0]
      rw [← hNeedEq]
      refine X86.Reaches.mono_pre (by sep_perm) (hTail41 rb3a altstackPtr
        (fun h => absurd ⟨hOld0, hNeed0⟩ h) hRsp3a
        (by have := sysv_reg_eq hPres3a .rbp; simpa [rb35, hReg27, rb25, rb1c, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbp14] using this)
        (by have := sysv_reg_eq hPres3a .rbx; simpa [rb35, hReg27, rb25, rb1c, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbx14] using this)
        (by have := sysv_reg_eq hPres3a .r12; simpa [rb35, hReg27, rb25, rb1c, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR12_14] using this)
        (by have := sysv_reg_eq hPres3a .r14; simpa [rb35, hReg27, rb25, rb1c, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR14_14] using this)
        (by have := sysv_reg_eq hPres3a .r15; simpa [rb35, hReg27, rb25, rb1c, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR15_14] using this)
        (sysv_df_eq hPres3a hDf27))
    · -- needAltIn ≠ 0: jne TAKEN -> jump directly to off0 + 0x41
      have hNeT : evalCond .ne rb27.rflags = true := by simp [evalCond, hZf27, hNeed0]
      rw [hNeT, ite_eq_left rfl,
        show base + BitVec.ofNat 64 (off0 + 0x27) + BitVec.ofNat 64 2 + 0x18#64 =
          base + BitVec.ofNat 64 (off0 + 0x41) by bv_omega]
      have hNeedEq : needAltOut = needAltIn := by simp [needAltOut, hOld0, hNeed0]
      have hNeedPts : X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltIn] ⊢
          X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltOut] := by
        rw [hNeedEq]; exact X86.Entails.rfl
      have hQEnt : QQuery ⊢ QOut mainAltIn := hNoMakeHandler (fun ⟨_, h⟩ => hNeed0 h)
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ ((X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltIn] ∗ QQuery) ∗ _)) ?_
      refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.sepConj_mono hNeedPts hQEnt)) ?_
      refine X86.Reaches.mono_pre (by sep_perm)
        (hTail41 rb27 mainAltIn (fun _ => rfl)
          (by simp [hReg27, rb25, rb1c, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsp14])
          (by simp [hReg27, rb25, rb1c, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbp14])
          (by simp [hReg27, rb25, rb1c, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbx14])
          (by simp [hReg27, rb25, rb1c, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR12_14])
          (by simp [hReg27, rb25, rb1c, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR14_14])
          (by simp [hReg27, rb25, rb1c, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR15_14])
          hDf27)
  · -- oldHandler ≠ 0: jne TAKEN -> skip directly to off0 + 0x6a
    have hNeTrue : evalCond .ne rb1c.rflags = true := by
      simp only [evalCond, rb1c, rf1c, X86Regs.setRFlags, computeSub, opSizeMask,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bv64_and_mask64_ls, BitVec.sub_zero,
        Bool.not_eq_true', beq_eq_false_iff_ne]
      exact hOld0
    rw [hNeTrue, ite_eq_left rfl,
      show base + BitVec.ofNat 64 (off0 + 0x1c) + BitVec.ofNat 64 2 + 0x4c#64 =
        base + BitVec.ofNat 64 (off0 + 0x6a) by bv_omega]
    have hNeedEq : needAltOut = needAltIn := by simp [needAltOut, hOld0]
    have hNeedPts : X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltIn] ⊢
        X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltOut] := by
      rw [hNeedEq]; exact X86.Entails.rfl
    have hQEnt : QQuery ⊢ QOut mainAltIn := hNoMakeHandler (fun ⟨h, _⟩ => hOld0 h)
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (rbp - 0xe0#64) .full oldHandler ∗
            X86.ptsToUninit (rbp - 0xe0#64 + 8#64) 128 ∗
            X86.ptsToUninit (rbp - 0xe0#64 + 136#64) 4 ∗
            X86.ptsToUninit (rbp - 0xe0#64 + 140#64) 12) ∗ _)) ?_
    refine ls_bupd_step (ls_sigaction_query_to_uninit (rbp - 0xe0#64) oldHandler) ?_
    refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg (base + BitVec.ofNat 64 (off0 + 0x6a)) _)
    refine X86.Entails.trans ?_
      (X86.sepExists_intro
        (fun rbOut' =>
          ∃ₛ mainAltOut' : BitVec 64,
            ⌜rbOut'.readReg64 .rsp = rsp ∧ rbOut'.readReg64 .rbp = rbp ∧
             rbOut'.readReg64 .rbx = mainVtable ∧ rbOut'.readReg64 .r12 = argc ∧
             rbOut'.readReg64 .r14 = mainData ∧ rbOut'.readReg64 .r15 = argv ∧
             rbOut'.rflags.df = false ∧
             (¬ (oldHandler = 0#64 ∧ needAltIn = 0#8) → mainAltOut' = mainAltIn)⌝ ∗
            X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
            X86.regsOwn rbOut' ∗ X86.stackBytes rsp cap' ∗
            X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
            X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltOut] ∗
            X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltOut' ∗
            X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ QOut mainAltOut')
        rb1c)
    refine X86.Entails.trans ?_
      (X86.sepExists_intro
        (fun mainAltOut' =>
          ⌜rb1c.readReg64 .rsp = rsp ∧ rb1c.readReg64 .rbp = rbp ∧
           rb1c.readReg64 .rbx = mainVtable ∧ rb1c.readReg64 .r12 = argc ∧
           rb1c.readReg64 .r14 = mainData ∧ rb1c.readReg64 .r15 = argv ∧
           rb1c.rflags.df = false ∧
           (¬ (oldHandler = 0#64 ∧ needAltIn = 0#8) → mainAltOut' = mainAltIn)⌝ ∗
          X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
          X86.regsOwn rb1c ∗ X86.stackBytes rsp cap' ∗
          X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
          X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltOut] ∗
          X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltOut' ∗
          X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ QOut mainAltOut')
        mainAltIn)
    refine X86.pure_sepConj_intro_left ⟨hRsp14, hRbp14, hRbx14, hR12_14, hR14_14, hR15_14, hDf14, fun _ => rfl⟩ ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltIn] ∗ QQuery) ∗ _)) ?_
    exact X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono hNeedPts hQEnt)) (by sep_perm)

theorem ls_stage4_sigaction {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tls : Option (BitVec 64)} {rb4 : X86Regs}
    {rsp rbp mainVtable argc mainData argv : BitVec 64}
    {needAlt0 : BitVec 8} {mainAlt0 oldSegv oldBus pageSize : BitVec 64}
    {P3 P4 : X86.SepProp} {P4Post P5Pre P5 : BitVec 64 → X86.SepProp} {cap' calleeStackNeed : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice langStartInternalAtom pl slice = true)
    (hDefSigaction : pl.isUndefWeakTarget (.sym "sigaction" false) = false)
    (hGotSigaction : ctx ⊢ GotSlotFrozen pl (.sym "sigaction" false))
    (hSegvQ : FnSpecAt runCfg (pl.symAddr "sigaction") ctx
      (lsSigactionQueryFnSpec 0xb#64 (rbp - 0xe0#64) oldSegv P3 P4 calleeStackNeed tls))
    (hSegvMH : oldSegv = 0#64 → needAlt0 = 0#8 →
      FnSpecAt runCfg (pl.atomAddr lsMakeHandlerAtomId) ctx
        (lsMakeHandlerFnSpec
          (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P4)
          (fun altstackPtr =>
           X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P4Post altstackPtr)
          calleeStackNeed tls))
    (hNoSegvMH : ¬ (oldSegv = 0#64 ∧ needAlt0 = 0#8) → P4 ⊢ P4Post mainAlt0)
    (hSegvI : oldSegv = 0#64 →
      ∀ (mainAlt1 : BitVec 64),
        FnSpecAt runCfg (pl.symAddr "sigaction") ctx
          (lsSigactionInstallFnSpec 0xb#64 (rbp - 0xe0#64) (pl.atomAddr lsSignalHandlerAtomId)
            (P4Post mainAlt1) (P4Post mainAlt1) calleeStackNeed tls))
    (hBusQ : ∀ (mainAlt1 : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionQueryFnSpec 0x7#64 (rbp - 0xe0#64) oldBus (P4Post mainAlt1) (P5Pre mainAlt1) calleeStackNeed tls))
    (hBusMH : oldBus = 0#64 → oldSegv ≠ 0#64 → needAlt0 = 0#8 →
      FnSpecAt runCfg (pl.atomAddr lsMakeHandlerAtomId) ctx
        (lsMakeHandlerFnSpec
          (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P5Pre mainAlt0)
          (fun altstackPtr =>
           X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P5 altstackPtr)
          calleeStackNeed tls))
    (hNoBusMH : ∀ (mainAlt1 : BitVec 64),
      ¬ (oldBus = 0#64 ∧ oldSegv ≠ 0#64 ∧ needAlt0 = 0#8) → P5Pre mainAlt1 ⊢ P5 mainAlt1)
    (hBusI : oldBus = 0#64 →
      ∀ (mainAltFin : BitVec 64),
        FnSpecAt runCfg (pl.symAddr "sigaction") ctx
          (lsSigactionInstallFnSpec 0x7#64 (rbp - 0xe0#64) (pl.atomAddr lsSignalHandlerAtomId)
            (P5 mainAltFin) (P5 mainAltFin) calleeStackNeed tls))
    (hRsp : rb4.readReg64 .rsp = rsp) (hRbp : rb4.readReg64 .rbp = rbp)
    (hRbx : rb4.readReg64 .rbx = mainVtable) (hR12 : rb4.readReg64 .r12 = argc)
    (hR14 : rb4.readReg64 .r14 = mainData) (hR15 : rb4.readReg64 .r15 = argv)
    (hDf : rb4.rflags.df = false) (hAlign : X86.rspAligned16 rsp)
    (hRspGe : 8 ≤ rsp.toNat) (hCap : calleeStackNeed + 8 ≤ cap')
    (hBufNe : rbp - 0xe0#64 ≠ 0#64) :
    let base := pl.atomAddr langStartInternalAtom.id
    let needAlt1 := if oldSegv = 0#64 then (if needAlt0 = 0#8 then 1#8 else needAlt0) else needAlt0
    let needAltFin := if oldBus = 0#64 then (if needAlt1 = 0#8 then 1#8 else needAlt1) else needAlt1
    X86.Reaches runCfg (base + 0x314#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
       X86.regsOwn rb4 ∗ X86.stackBytes rsp cap' ∗
       X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
       X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAlt0] ∗
       X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAlt0 ∗
       X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P3)
      (fun pc' =>
        ⌜pc' = base + 0x3e8#64⌝ ∗
        ∃ₛ rb5 : X86Regs, ∃ₛ mainAltFin : BitVec 64,
          ⌜rb5.readReg64 .rsp = rsp ∧ rb5.readReg64 .rbp = rbp ∧
           rb5.readReg64 .rbx = mainVtable ∧ rb5.readReg64 .r12 = argc ∧
           rb5.readReg64 .r14 = mainData ∧ rb5.readReg64 .r15 = argv ∧
           rb5.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
          X86.regsOwn rb5 ∗ X86.stackBytes rsp cap' ∗
          X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
          X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltFin] ∗
          X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltFin ∗
          X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P5 mainAltFin) := by
  intro base needAlt1 needAltFin
  have hBlkSegv : LsSigBlockCode pl slice 0x314 0xb#64 0x0b#8 :=
    { hSignum32 := rfl
      hDecMovEdi := by decide
      h00 := ls_noReloc hreal 0x314 7 _ (by decide) (by decide +kernel)
      h07 := ls_noReloc hreal 0x31b 5 _ (by decide) (by decide +kernel)
      h0c := ls_noReloc_before_got_call hreal 0x320 2 [0x31#8, 0xf6#8]
        { offset := 0x324, kind := .gotpcrel, target := .sym "sigaction" false, addend := -4 }
      h0eMem := by decide
      h0eNotTls := notTlsPaired_of_bool (by decide)
      h0eClear := gotClear_of_bool (rs := langStartInternalAtom.relocs)
        (r := { offset := 0x324, kind := .gotpcrel, target := .sym "sigaction" false, addend := -4 }) (by decide)
      h0eOrig := by decide +kernel
      h14 := ls_noReloc hreal 0x328 8 _ (by decide) (by decide +kernel)
      h1c := ls_noReloc hreal 0x330 2 _ (by decide) (by decide +kernel)
      h1e := ls_pc32_step_prep hreal
        { offset := 0x335, kind := .pc32, target := .atom lsNeedAltstackAtomId 0, addend := -4 }
        0x332 7 [0x0f#8, 0xb6#8, 0x05#8] [] (pl.atomAddr lsNeedAltstackAtomId)
      h25 := ls_noReloc hreal 0x339 2 _ (by decide) (by decide +kernel)
      h27 := ls_noReloc hreal 0x33b 2 _ (by decide) (by decide +kernel)
      h29 := ls_pc32_step_prep hreal
        { offset := 0x33f, kind := .pc32, target := .atom lsNeedAltstackAtomId 0, addend := -5 }
        0x33d 7 [0xc6#8, 0x05#8] [0x01#8] (pl.atomAddr lsNeedAltstackAtomId)
        (hnoSuf := Or.inr (by decide))
      h30 := ls_noReloc hreal 0x344 5 _ (by decide) (by decide +kernel)
      h35Mem := by decide
      h35NotTls := notTlsPaired_of_bool (by decide)
      h35NoPre := by decide
      h35Orig := by decide +kernel
      h35Bound := by rw [ls_bytes_len]; omega
      h3a := ls_pc32_step_prep hreal
        { offset := 0x351, kind := .pc32, target := .atom lsMainAltstackAtomId 0, addend := -4 }
        0x34e 7 [0x48#8, 0x89#8, 0x05#8] [] (pl.atomAddr lsMainAltstackAtomId)
      h41 := ls_noReloc hreal 0x355 7 _ (by decide) (by decide +kernel)
      h48 := ls_pc32_step_prep hreal
        { offset := 0x35f, kind := .pc32, target := .atom lsSignalHandlerAtomId 0, addend := -4 }
        0x35c 7 [0x48#8, 0x8d#8, 0x05#8] [] (pl.atomAddr lsSignalHandlerAtomId)
      h4f := ls_noReloc hreal 0x363 7 _ (by decide) (by decide +kernel)
      h56 := ls_noReloc hreal 0x36a 7 _ (by decide) (by decide +kernel)
      h5d := ls_noReloc hreal 0x371 5 _ (by decide) (by decide +kernel)
      h62 := ls_noReloc_before_got_call hreal 0x376 2 [0x31#8, 0xd2#8]
        { offset := 0x37a, kind := .gotpcrel, target := .sym "sigaction" false, addend := -4 }
      h64Mem := by decide
      h64NotTls := notTlsPaired_of_bool (by decide)
      h64Clear := gotClear_of_bool (rs := langStartInternalAtom.relocs)
        (r := { offset := 0x37a, kind := .gotpcrel, target := .sym "sigaction" false, addend := -4 }) (by decide)
      h64Orig := by decide +kernel }
  have hBlkBus : LsSigBlockCode pl slice 0x37e 0x7#64 0x07#8 :=
    { hSignum32 := rfl
      hDecMovEdi := by decide
      h00 := ls_noReloc hreal 0x37e 7 _ (by decide) (by decide +kernel)
      h07 := ls_noReloc hreal 0x385 5 _ (by decide) (by decide +kernel)
      h0c := ls_noReloc_before_got_call hreal 0x38a 2 [0x31#8, 0xf6#8]
        { offset := 0x38e, kind := .gotpcrel, target := .sym "sigaction" false, addend := -4 }
      h0eMem := by decide
      h0eNotTls := notTlsPaired_of_bool (by decide)
      h0eClear := gotClear_of_bool (rs := langStartInternalAtom.relocs)
        (r := { offset := 0x38e, kind := .gotpcrel, target := .sym "sigaction" false, addend := -4 }) (by decide)
      h0eOrig := by decide +kernel
      h14 := ls_noReloc hreal 0x392 8 _ (by decide) (by decide +kernel)
      h1c := ls_noReloc hreal 0x39a 2 _ (by decide) (by decide +kernel)
      h1e := ls_pc32_step_prep hreal
        { offset := 0x39f, kind := .pc32, target := .atom lsNeedAltstackAtomId 0, addend := -4 }
        0x39c 7 [0x0f#8, 0xb6#8, 0x05#8] [] (pl.atomAddr lsNeedAltstackAtomId)
      h25 := ls_noReloc hreal 0x3a3 2 _ (by decide) (by decide +kernel)
      h27 := ls_noReloc hreal 0x3a5 2 _ (by decide) (by decide +kernel)
      h29 := ls_pc32_step_prep hreal
        { offset := 0x3a9, kind := .pc32, target := .atom lsNeedAltstackAtomId 0, addend := -5 }
        0x3a7 7 [0xc6#8, 0x05#8] [0x01#8] (pl.atomAddr lsNeedAltstackAtomId)
        (hnoSuf := Or.inr (by decide))
      h30 := ls_noReloc hreal 0x3ae 5 _ (by decide) (by decide +kernel)
      h35Mem := by decide
      h35NotTls := notTlsPaired_of_bool (by decide)
      h35NoPre := by decide
      h35Orig := by decide +kernel
      h35Bound := by rw [ls_bytes_len]; omega
      h3a := ls_pc32_step_prep hreal
        { offset := 0x3bb, kind := .pc32, target := .atom lsMainAltstackAtomId 0, addend := -4 }
        0x3b8 7 [0x48#8, 0x89#8, 0x05#8] [] (pl.atomAddr lsMainAltstackAtomId)
      h41 := ls_noReloc hreal 0x3bf 7 _ (by decide) (by decide +kernel)
      h48 := ls_pc32_step_prep hreal
        { offset := 0x3c9, kind := .pc32, target := .atom lsSignalHandlerAtomId 0, addend := -4 }
        0x3c6 7 [0x48#8, 0x8d#8, 0x05#8] [] (pl.atomAddr lsSignalHandlerAtomId)
      h4f := ls_noReloc hreal 0x3cd 7 _ (by decide) (by decide +kernel)
      h56 := ls_noReloc hreal 0x3d4 7 _ (by decide) (by decide +kernel)
      h5d := ls_noReloc hreal 0x3db 5 _ (by decide) (by decide +kernel)
      h62 := ls_noReloc_before_got_call hreal 0x3e0 2 [0x31#8, 0xd2#8]
        { offset := 0x3e4, kind := .gotpcrel, target := .sym "sigaction" false, addend := -4 }
      h64Mem := by decide
      h64NotTls := notTlsPaired_of_bool (by decide)
      h64Clear := gotClear_of_bool (rs := langStartInternalAtom.relocs)
        (r := { offset := 0x3e4, kind := .gotpcrel, target := .sym "sigaction" false, addend := -4 }) (by decide)
      h64Orig := by decide +kernel }
  have hStep1 := ls_sigaction_block (mainAltIn := mainAlt0) (QOut := P4Post) hNoExt hreal hBlkSegv hDefSigaction hGotSigaction
    hSegvQ hSegvMH hNoSegvMH hSegvI hRsp hRbp hRbx hR12 hR14 hR15 hDf hAlign hRspGe hCap hBufNe
  refine step_call_bind_frame_ls (PFrame := X86.emp)
    (by sep_perm) hStep1 fun rbMid => ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun mainAlt1 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rbMid.readReg64 .rsp = rsp ∧ rbMid.readReg64 .rbp = rbp ∧
          rbMid.readReg64 .rbx = mainVtable ∧ rbMid.readReg64 .r12 = argc ∧
          rbMid.readReg64 .r14 = mainData ∧ rbMid.readReg64 .r15 = argv ∧
          rbMid.rflags.df = false ∧
          (¬ (oldSegv = 0#64 ∧ needAlt0 = 0#8) → mainAlt1 = mainAlt0)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRspM, hRbpM, hRbxM, hR12M, hR14M, hR15M, hDfM, hMain1Eq⟩ => ?_
  have hBusMH' : oldBus = 0#64 → needAlt1 = 0#8 →
      FnSpecAt runCfg (pl.atomAddr lsMakeHandlerAtomId) ctx
        (lsMakeHandlerFnSpec
          (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P5Pre mainAlt1)
          (fun altstackPtr =>
           X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P5 altstackPtr)
          calleeStackNeed tls) := by
    intro hBus0 hNeed1
    have hSegvNe : oldSegv ≠ 0#64 := by
      intro hSegv0
      simp only [needAlt1, hSegv0, ↓reduceIte] at hNeed1
      split at hNeed1
      · cases hNeed1
      · rename_i hne; exact hne hNeed1
    have hNeed0 : needAlt0 = 0#8 := by simpa [needAlt1, hSegvNe] using hNeed1
    have hMain1 : mainAlt1 = mainAlt0 := hMain1Eq (fun ⟨h, _⟩ => hSegvNe h)
    rw [hMain1]
    exact hBusMH hBus0 hSegvNe hNeed0
  have hNoBusMH' : ¬ (oldBus = 0#64 ∧ needAlt1 = 0#8) → P5Pre mainAlt1 ⊢ P5 mainAlt1 := by
    intro hNot
    apply hNoBusMH mainAlt1
    intro ⟨hBus0, hSegvNe, hNeed0⟩
    apply hNot
    refine ⟨hBus0, ?_⟩
    simp [needAlt1, hSegvNe, hNeed0]
  have hStep2 := ls_sigaction_block (mainAltIn := mainAlt1) (QOut := P5) hNoExt hreal hBlkBus hDefSigaction hGotSigaction
    (hBusQ mainAlt1) hBusMH' hNoBusMH' hBusI hRspM hRbpM hRbxM hR12M hR14M hR15M hDfM hAlign hRspGe hCap hBufNe
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hStep2
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb5 => X86.sepExists_mono fun mainAltFin => ?_)
  exact X86.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ =>
    X86.pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7⟩ X86.Entails.rfl


end VerifiedLibraries.RustStdX86
