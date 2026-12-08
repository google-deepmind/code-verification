/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.StartupCli.Defs
import LibsignalBinary.Proofs.Runtime.StartupCli.StackProj
import LibsignalBinary.Proofs.Runtime.StartupCli.StaticInitTlsTailTid

/-!
# `__init_libc` Basename & Tail (`+0xa0 .. +0x1d4`) Preserving `td->tid` (`StartupCli.InitLibcTailTid`)

Adapts `init_libc_at_0xa0`, `init_libc_basename_loop`, and `init_libc_tail_at_0x104` over
`TransparentExecveStackLayout` and `staticInitTlsTidSpec`, propagating persistent
`ptsToU32 (tp - 0xa8#64) .discarded 1#32` (`td->tid`) for [LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.StartupCli.InitLibcTailTid

open Arm64 ProofLib
open Arm64.Process (ProcessInputs ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails AbiCallOk Reaches MachineRegs
  CalleeSavedPreserved StackBelow ptsTo ptsToU32 ptsToUninit tpidrOwn regsOwn
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right bupd_intro bupd_sepConj
  word64OfBytesLE_leBytes64
  word64OfBytesLE_append_leBytes64_zero word64OfBytesLE_append_leBytes64_eight)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded GotSlotFrozen BssDataAtomInit)
open AtomSep.Process (execveEnvpPtr execveAuxvPtr)
open VerifiedLibraries.MuslRust (
  init_libcAtom init_tlsAtom copy_tlsAtom init_tpAtom set_thread_areaAtom init_sspAtom
  memsetAtom memcpyAtom main_tlsAtom builtin_tlsAtom default_stacksizeAtom hwcapAtom sysinfoAtom
  progname_fullAtom prognameAtom libcAtom
  ErrnoOwn LibcPostInitCtx dummyNoopSpec
  MuslRustInitLibcPlacement initLibcRustGlobalsPost)
open VerifiedLibraries.MuslRust.Pure (auxCnt builtinTlsBytes copyTlsTp8)
open VerifiedLibraries.MuslRust.InitLibcInternal (
  flatMap_leBytes64_length readSlice_flatMap_leBytes64 readSlice16_flatMap_leBytes64
  word64OfBytesLE_flatMap_leBytes64 InitLibcFramePreserved framePreserved_of_mk with_cur_regs
  sp_frame_aux_bound sp_frame_aligned16 pack_initLibcRustGlobalsPost
  freeze_libcPostInitCtx_and_threaded ptsTo_discarded_cons_split
  reaches_dup_pers_exists zext64_beq_zero_ne_true)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  transparentArgvStrBase TransparentExecveStackLayout tlsLibcOut staticInitTlsTidSpec)
open LibsignalBinary.Proofs.Runtime.StartupCli.StackProj (argv0_cstr_ptsTo)
open LibsignalBinary.Proofs.Runtime.StartupCli.StaticInitTlsTailTid (
  tlsLibcOut_length tlsLibcOut_disjoint_slices)

abbrev initLibcCalleeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded init_tlsAtom pl ∗ CodeAtomLoaded copy_tlsAtom pl ∗
  CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
  CodeAtomLoaded init_sspAtom pl ∗ GotSlotFrozen pl (.sym "_DYNAMIC" true) ∗
  GotSlotFrozen pl (.sym "__environ" false) ∗ GotSlotFrozen pl (.sym "__progname_full" false) ∗
  GotSlotFrozen pl (.sym "__progname" false) ∗
  CodeAtomLoaded memsetAtom pl ∗ CodeAtomLoaded memcpyAtom pl

/-! ## 1. Tail (`+0x104 .. +0x1d4`): `__init_tls`, `__init_ssp`, Non-SUID Check, & Epilogue -/

theorem init_libc_tid_tail_at_0x104
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (calleeCtx : SepProp)
    [SepPersistent calleeCtx] (rb0 rb : MachineRegs) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64) (tblFinal : List (BitVec 64))
    (stackSzBs hwcapBs sysinfoBs progFullBs progBs libcBs : List (BitVec 8))
    (hpl : MuslRustInitLibcPlacement pl)
    (htls : AbiCallOk onExit (pl.symAddr "__init_tls") (CodeAtomLoaded init_libcAtom pl ∗ calleeCtx)
      (staticInitTlsTidSpec pl oldTp phdrAddr (BitVec.ofNat 64 phnum) tdataVaddr tlsIdx
        .full (tblFinal.flatMap leBytes64) .discarded phdrBytes .discarded tdataBytes
        stackSzBs libcBs .full sysinfoBs))
    (hssp : AbiCallOk onExit (pl.symAddr "__init_ssp") (CodeAtomLoaded init_libcAtom pl ∗ calleeCtx)
      dummyNoopSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 400 ≤ rb0.sp.toNat)
    (hf : InitLibcFramePreserved rb0 rb)
    (hx4 : rb.x4 = (rb0.sp - 0x190#64) + 0x60#64)
    (hphnum_lt : phnum < 2 ^ 64)
    (hphdr_pos : 0 < phdrAddr.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (htls_lt : tlsIdx < phnum)
    (hphdr6 : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
      word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr)
    (htls_iff : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)
    (htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr)
    (htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64)
    (htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64)
    (htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64)
    (htdata_align : tdataVaddr.toNat % 8 = 0)
    (htdata_bound : tdataVaddr.toNat + 48 ≤ 2 ^ 64)
    (htdata_len : tdataBytes.length = 48)
    (htbl_len : tblFinal.length = auxCnt)
    (htbl3 : tblFinal[3]'(by rw [htbl_len]; decide) = phdrAddr)
    (htbl4 : tblFinal[4]'(by rw [htbl_len]; decide) = 56#64)
    (htbl5 : tblFinal[5]'(by rw [htbl_len]; decide) = BitVec.ofNat 64 phnum)
    (htbl_uid : tblFinal[11]'(by rw [htbl_len]; decide) = tblFinal[12]'(by rw [htbl_len]; decide))
    (htbl_gid : tblFinal[13]'(by rw [htbl_len]; decide) = tblFinal[14]'(by rw [htbl_len]; decide))
    (htbl_sec : tblFinal[23]'(by rw [htbl_len]; decide) = 0#64)
    (hstack_len : stackSzBs.length = default_stacksizeAtom.size)
    (hhw_len : hwcapBs.length = hwcapAtom.size)
    (hsys_len : sysinfoBs.length = sysinfoAtom.size)
    (hpf_len : progFullBs.length = progname_fullAtom.size)
    (hp_len : progBs.length = prognameAtom.size)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc2 : AtomSep.Pure.readSlice libcBs 2 2 = [0#8, 0#8])
    (hlibc8 : AtomSep.Pure.readSlice libcBs 8 8 = leBytes64 (execveAuxvPtr sp0 inputs))
    (hlibc30 : AtomSep.Pure.readSlice libcBs 0x30 8 = leBytes64 4096#64) :
    let sp' := rb0.sp - 0x190#64
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0x104#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ calleeCtx) ∗ regsOwn rb ∗ StackBelow sp' 96 ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21) ∗
        ptsToUninit (sp' + 0x28#64) 56 ∗
        ptsTo (sp' + 0x60#64) .full (tblFinal.flatMap leBytes64) ∗
        TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo tdataVaddr .discarded tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
        ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
        ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
        ptsTo (pl.symAddr "__progname") .full progBs ∗
        ptsTo (pl.symAddr "__libc") .full libcBs ∗
        BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗
        tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 496 ∗
        ⌜(copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)).toNat % 8 = 0⌝ ∗
        tpidrOwn .discarded (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)) ∗
        ptsToU32 (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id) - 0xa8#64) .discarded 1#32 ∗
        ErrnoOwn ∗
        ptsTo (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id) + 0x10#64) .full
          (tdataBytes ++ List.replicate 32 0#8) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
        TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo tdataVaddr .discarded tdataBytes ∗
        initLibcRustGlobalsPost pl sp0 inputs) := by
  intro sp'; unfold InitLibcFramePreserved at hf
  have hsp_al : sp'.toNat % 16 = 0 := sp_frame_aligned16 hsp0 hsp_bound
  have hsp_eq : rb.sp = sp' := hf.sp_eq
  have haux_len : (tblFinal.flatMap leBytes64).length = 304 := by
    rw [flatMap_leBytes64_length, htbl_len]; rfl
  have haux_bnd : (sp' + 0x60#64).toNat + (tblFinal.flatMap leBytes64).length ≤ 2 ^ 64 := by
    rw [haux_len]; exact sp_frame_aux_bound hsp_bound
  have hphnum_toNat : (BitVec.ofNat 64 phnum).toNat = phnum := Nat.mod_eq_of_lt hphnum_lt
  have hw24 : word64OfBytesLE (tblFinal.flatMap leBytes64) 0x18 = phdrAddr := by
    change word64OfBytesLE (tblFinal.flatMap leBytes64) (8 * 3) = phdrAddr
    rw [word64OfBytesLE_flatMap_leBytes64 tblFinal 3 (by rw [htbl_len]; decide), htbl3]
  have hw32 : word64OfBytesLE (tblFinal.flatMap leBytes64) 0x20 = 56#64 := by
    change word64OfBytesLE (tblFinal.flatMap leBytes64) (8 * 4) = 56#64
    rw [word64OfBytesLE_flatMap_leBytes64 tblFinal 4 (by rw [htbl_len]; decide), htbl4]
  have hw40 : word64OfBytesLE (tblFinal.flatMap leBytes64) 0x28 = BitVec.ofNat 64 phnum := by
    change word64OfBytesLE (tblFinal.flatMap leBytes64) (8 * 5) = BitVec.ofNat 64 phnum
    rw [word64OfBytesLE_flatMap_leBytes64 tblFinal 5 (by rw [htbl_len]; decide), htbl5]
  have htdata_le : tdataVaddr.toNat ≤ 2 ^ 64 - 48 := by omega
  have hven_tls : pl.veneerAt init_libcAtom.id 0x108 = none := hpl.ven_init_tls
  have hndef_ssp : pl.undefWeak "__init_ssp" = false := hpl.ndef_init_ssp
  have hven_ssp : pl.veneerAt init_libcAtom.id 0x110 = none := hpl.ven_init_ssp
  have hx4' : rb.x4 = sp' + 0x60#64 := hx4
  sym_step
  rw [hsp_eq, hx4']
  have htls_pre :
      48 ≤ (tblFinal.flatMap leBytes64).length ∧
      (sp' + 0x60#64).toNat + (tblFinal.flatMap leBytes64).length ≤ 2 ^ 64 ∧
      word64OfBytesLE (tblFinal.flatMap leBytes64) 0x18 = phdrAddr ∧
      word64OfBytesLE (tblFinal.flatMap leBytes64) 0x20 = 56#64 ∧
      word64OfBytesLE (tblFinal.flatMap leBytes64) 0x28 = BitVec.ofNat 64 phnum ∧
      0 < phdrAddr.toNat ∧
      phdrBytes.length = 56 * (BitVec.ofNat 64 phnum).toNat ∧
      phdrAddr.toNat + 56 * (BitVec.ofNat 64 phnum).toNat ≤ 2 ^ 64 ∧
      tlsIdx < (BitVec.ofNat 64 phnum).toNat ∧
      (∀ i < (BitVec.ofNat 64 phnum).toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < (BitVec.ofNat 64 phnum).toNat, word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64 ∧
      tdataVaddr.toNat % 8 = 0 ∧
      tdataVaddr.toNat ≤ 2 ^ 64 - 48 ∧
      tdataBytes.length = 48 ∧
      pl.symAddr "_DYNAMIC" = 0#64 ∧
      pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
      (pl.atomAddr builtin_tlsAtom.id).toNat + builtinTlsBytes ≤ 2 ^ 64 ∧
      stackSzBs.length = default_stacksizeAtom.size ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size := by
    rw [hphnum_toNat]
    exact ⟨by omega, haux_bnd, hw24, hw32, hw40, hphdr_pos, hphdr_len, hphdr_bound,
      htls_lt, hphdr6, htls_iff, htls_vaddr, htls_filesz, htls_memsz, htls_align,
      htdata_align, htdata_le, htdata_len, hpl.dynamic_sym, hpl.main_tls_ne_zero,
      hpl.builtin_tls_bound, hstack_len, hlibc_len, hsys_len⟩
  sym_call htls
  sym_step
  sym_call hssp
  sym_steps 2
  rw [show AtomSep.Pure.readSlice (tblFinal.flatMap leBytes64) 88 16 =
      leBytes64 (tblFinal[11]'(by rw [htbl_len]; decide)) ++
        leBytes64 (tblFinal[12]'(by rw [htbl_len]; decide)) from
      readSlice16_flatMap_leBytes64 tblFinal 11 (by rw [htbl_len]; decide),
    word64OfBytesLE_append_leBytes64_zero, word64OfBytesLE_append_leBytes64_eight,
    word64OfBytesLE_leBytes64, htbl_uid]
  sym_steps 3
  rw [show AtomSep.Pure.readSlice (tblFinal.flatMap leBytes64) 104 16 =
      leBytes64 (tblFinal[13]'(by rw [htbl_len]; decide)) ++
        leBytes64 (tblFinal[14]'(by rw [htbl_len]; decide)) from
      readSlice16_flatMap_leBytes64 tblFinal 13 (by rw [htbl_len]; decide),
    word64OfBytesLE_append_leBytes64_zero, word64OfBytesLE_append_leBytes64_eight,
    word64OfBytesLE_leBytes64, htbl_gid]
  sym_steps 2
  rw [show AtomSep.Pure.readSlice (tblFinal.flatMap leBytes64) 184 8 =
      leBytes64 (tblFinal[23]'(by rw [htbl_len]; decide)) from
      readSlice_flatMap_leBytes64 tblFinal 23 (by rw [htbl_len]; decide),
    word64OfBytesLE_leBytes64, htbl_sec]
  sym_steps 5
  dsimp only [sp']
  sym_stack_free
  rw [BitVec.sub_add_cancel]
  let libcOut := tlsLibcOut (pl.atomAddr main_tlsAtom.id) libcBs
  have hlibc_out_len : libcOut.length = 104 := tlsLibcOut_length _ hlibc_len
  obtain ⟨hs_out2, hs_out8, hs_out30⟩ :=
    tlsLibcOut_disjoint_slices (pl.atomAddr main_tlsAtom.id) hlibc_len
  rw [hlibc2] at hs_out2
  rw [hlibc8] at hs_out8
  rw [hlibc30] at hs_out30
  sym_ret
  have hpost_upd :
      (ptsTo (pl.symAddr "__libc") .full libcOut ∗
        ((∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
          ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
          ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
          ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
          ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
          ptsTo (pl.symAddr "__progname") .full progBs)) ⊢
      |==> (LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
        initLibcRustGlobalsPost pl sp0 inputs) := by
    refine Entails.trans
      (sepConj_mono_left _
        (freeze_libcPostInitCtx_and_threaded (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs)
          libcOut hlibc_out_len hs_out2 hs_out8 hs_out30)) ?_
    refine Entails.trans ?_
      (Entails.trans
        (sepConj_mono Entails.rfl
          (Entails.trans
            (pack_initLibcRustGlobalsPost pl sp0 inputs hhw_len hsys_len hpf_len hp_len)
            (bupd_intro _)))
        (bupd_sepConj _ _))
    sep_perm
  refine Entails.trans ?_ hpost_upd
  sep_cancel

/-! ## 2. Basename Loop (`+0xec .. +0x100`) & `+0xa0 .. +0xd0` -/

private theorem init_libc_basename_loop
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (R : SepProp) (rb0 : MachineRegs)
    (rest : List (BitVec 8)) (rb : MachineRegs) (curPtr : BitVec 64) (progBs : List (BitVec 8))
    (post : BitVec 64 → SepProp) (hf : InitLibcFramePreserved rb0 rb) (hx0 : rb.x0 = curPtr + 1#64)
    (hx2 : rb.x2 = pl.symAddr "__progname") (hx4 : rb.x4 = (rb0.sp - 0x190#64) + 0x60#64)
    (hnn : 0#8 ∉ rest) (hp_len : progBs.length = prognameAtom.size)
    (hcont : ∀ (rb_out : MachineRegs) (progBs_out : List (BitVec 8)),
      InitLibcFramePreserved rb0 rb_out → rb_out.x4 = (rb0.sp - 0x190#64) + 0x60#64 →
      progBs_out.length = prognameAtom.size →
      Reaches onExit (pl.atomAddr init_libcAtom.id + 0x104#64)
        ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb_out ∗
          ptsTo (pl.symAddr "__progname") .full progBs_out ∗ R) post) :
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0xec#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb ∗
        ptsTo curPtr .discarded (rest ++ [0#8]) ∗ ptsTo (pl.symAddr "__progname") .full progBs ∗ R)
      post := by
  induction rest generalizing rb curPtr progBs with
  | nil =>
    simp only [List.nil_append]
    let rb' : MachineRegs :=
      { rb with x0 := curPtr + 1#64, x2 := pl.symAddr "__progname", x4 := (rb0.sp - 0x190#64) + 0x60#64 }
    have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx2, hx4]
    have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
    rw [hrb]; dsimp only [rb']; sym_steps 2; apply with_cur_regs; intro rb_out
    exact Reaches.mono_pre (by sep_cancel) (hcont rb_out progBs (framePreserved_of_mk hf') rfl hp_len)
  | cons b rest' ih =>
    have hb_ne : b ≠ 0#8 := fun h => hnn (h ▸ List.mem_cons_self ..)
    have hnn' : 0#8 ∉ rest' := fun h => hnn (List.mem_cons_of_mem b h)
    have _ : progBs.length = 8 := hp_len
    simp only [List.cons_append]
    refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (ptsTo_discarded_cons_split curPtr b (rest' ++ [0#8]))))) ?_
    let rb' : MachineRegs :=
      { rb with x0 := curPtr + 1#64, x2 := pl.symAddr "__progname", x4 := (rb0.sp - 0x190#64) + 0x60#64 }
    have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx2, hx4]
    have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
    rw [hrb]; dsimp only [rb']; sym_step; sym_branch hzero
    · exact absurd hzero (zext64_beq_zero_ne_true hb_ne)
    · sym_step; sym_branch _hne
      · sym_step; apply with_cur_regs; intro rb1
        have hx0_next : rb1.x0 = (curPtr + 1#64) + 1#64 := by dsimp only [rb1]; rw [BitVec.add_assoc]; rfl
        exact Reaches.mono_pre (by sep_cancel)
          (ih rb1 (curPtr + 1#64) progBs (framePreserved_of_mk hf') hx0_next rfl rfl hnn' hp_len)
      · sym_steps 3; apply with_cur_regs; intro rb1
        have hx0_next : rb1.x0 = (curPtr + 1#64) + 1#64 := by dsimp only [rb1]; rw [BitVec.add_assoc]; rfl
        exact Reaches.mono_pre (by sep_cancel)
          (ih rb1 (curPtr + 1#64) (leBytes64 (curPtr + 1#64))
            (framePreserved_of_mk hf') hx0_next rfl rfl hnn' (AtomSep.Pure.leBytes64_length _))

theorem init_libc_tid_at_0xa0
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 rb : MachineRegs) (sp0 : BitVec 64)
    (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64)
    (tlsIdx : Nat) (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (tblFinal : List (BitVec 64)) (stackSzBs hwcapBs sysinfoBs progFullBs progBs libcBs : List (BitVec 8))
    (hpl : MuslRustInitLibcPlacement pl)
    (htls : ∀ (libcBs' : List (BitVec 8)), AbiCallOk onExit (pl.symAddr "__init_tls")
      (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl)
      (staticInitTlsTidSpec pl oldTp phdrAddr (BitVec.ofNat 64 phnum) tdataVaddr tlsIdx
        .full (tblFinal.flatMap leBytes64) .discarded phdrBytes .discarded tdataBytes
        stackSzBs libcBs' .full sysinfoBs))
    (hssp : AbiCallOk onExit (pl.symAddr "__init_ssp")
      (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) dummyNoopSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 400 ≤ rb0.sp.toNat)
    (hf : InitLibcFramePreserved rb0 rb) (hx4 : rb.x4 = (rb0.sp - 0x190#64) + 0x60#64)
    (hx20 : rb.x20 = transparentArgvStrBase inputs) (hx21 : rb.x21 = Obj.pageOf (pl.symAddr "__libc"))
    (hphnum_lt : phnum < 2 ^ 64) (hphdr_pos : 0 < phdrAddr.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum) (hphdr_bound : phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (htls_lt : tlsIdx < phnum)
    (hphdr6 : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
      word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr)
    (htls_iff : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)
    (htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr)
    (htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64)
    (htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64)
    (htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64)
    (htdata_align : tdataVaddr.toNat % 8 = 0) (htdata_bound : tdataVaddr.toNat + 48 ≤ 2 ^ 64)
    (htdata_len : tdataBytes.length = 48) (htbl_len : tblFinal.length = auxCnt)
    (htbl3 : tblFinal[3]'(by rw [htbl_len]; decide) = phdrAddr)
    (htbl4 : tblFinal[4]'(by rw [htbl_len]; decide) = 56#64)
    (htbl5 : tblFinal[5]'(by rw [htbl_len]; decide) = BitVec.ofNat 64 phnum)
    (htbl6 : tblFinal[6]'(by rw [htbl_len]; decide) = 4096#64)
    (htbl_uid : tblFinal[11]'(by rw [htbl_len]; decide) = tblFinal[12]'(by rw [htbl_len]; decide))
    (htbl_gid : tblFinal[13]'(by rw [htbl_len]; decide) = tblFinal[14]'(by rw [htbl_len]; decide))
    (htbl_sec : tblFinal[23]'(by rw [htbl_len]; decide) = 0#64)
    (hstack_len : stackSzBs.length = default_stacksizeAtom.size)
    (hhw_len : hwcapBs.length = hwcapAtom.size) (hsys_len : sysinfoBs.length = sysinfoAtom.size)
    (hpf_len : progFullBs.length = progname_fullAtom.size)
    (hp_len : progBs.length = prognameAtom.size) (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc2 : AtomSep.Pure.readSlice libcBs 2 2 = [0#8, 0#8])
    (hlibc8 : AtomSep.Pure.readSlice libcBs 8 8 = leBytes64 (execveAuxvPtr sp0 inputs)) :
    let sp' := rb0.sp - 0x190#64
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0xa0#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb ∗ StackBelow sp' 96 ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21) ∗ ptsToUninit (sp' + 0x28#64) 56 ∗
        ptsTo (sp' + 0x60#64) .full (tblFinal.flatMap leBytes64) ∗
        TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
        ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗ ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
        ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
        ptsTo (pl.symAddr "__progname") .full progBs ∗ ptsTo (pl.symAddr "__libc") .full libcBs ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 496 ∗
        ⌜(copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)).toNat % 8 = 0⌝ ∗
        tpidrOwn .discarded (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)) ∗
        ptsToU32 (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id) - 0xa8#64) .discarded 1#32 ∗
        ErrnoOwn ∗
        ptsTo (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id) + 0x10#64) .full
          (tdataBytes ++ List.replicate 32 0#8) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
        TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        initLibcRustGlobalsPost pl sp0 inputs) := by
  intro sp'
  have hsp_al : sp'.toNat % 16 = 0 := sp_frame_aligned16 hsp0 hsp_bound
  have hsp_eq : rb.sp = sp' := hf.sp_eq
  have _ : (tblFinal.flatMap leBytes64).length = 304 := by rw [flatMap_leBytes64_length, htbl_len]; rfl
  have _ : libcBs.length = 104 := hlibc_len
  have _ : progFullBs.length = 8 := hpf_len
  have _ : progBs.length = 8 := hp_len
  refine reaches_dup_pers_exists (by sep_cancel) argv0_cstr_ptsTo fun s0 => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hnn, hbase_nz⟩ => ?_
  have hbase_beq : (transparentArgvStrBase inputs == 0#64) = false := beq_eq_false_iff_ne.mpr hbase_nz
  let rb' : MachineRegs :=
    { rb with sp := sp', x4 := (rb0.sp - 0x190#64) + 0x60#64, x20 := transparentArgvStrBase inputs,
              x21 := Obj.pageOf (pl.symAddr "__libc") }
  have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hsp_eq, hx4, hx20, hx21]
  have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
  rw [hrb]; dsimp only [rb']; sym_steps 2
  rw [show AtomSep.Pure.readSlice (tblFinal.flatMap leBytes64) 48 8 =
      leBytes64 (tblFinal[6]'(by rw [htbl_len]; decide)) from
      readSlice_flatMap_leBytes64 tblFinal 6 (by rw [htbl_len]; decide),
    word64OfBytesLE_leBytes64, htbl6,
    show Add.add (Obj.pageOf (pl.symAddr "__libc")) (Obj.lo12Of (pl.symAddr "__libc")) =
      pl.symAddr "__libc" from AtomSep.Pure.pageOf_add_lo12Of _]
  sym_steps 11
  let libcBs' := AtomSep.Pure.writeSlice libcBs 48 (leBytes64 4096#64)
  have hcsz : libcAtom.size = 104 := rfl
  have hlibc'_len : libcBs'.length = libcAtom.size := by
    dsimp only [libcBs']
    rw [AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]; decide), hlibc_len]
  have hlibc'2 : AtomSep.Pure.readSlice libcBs' 2 2 = [0#8, 0#8] := by
    dsimp only [libcBs']
    rwa [AtomSep.Pure.readSlice_writeSlice_disjoint
      (by rw [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]; decide) (Or.inl (by decide))]
  have hlibc'8 : AtomSep.Pure.readSlice libcBs' 8 8 = leBytes64 (execveAuxvPtr sp0 inputs) := by
    dsimp only [libcBs']
    rwa [AtomSep.Pure.readSlice_writeSlice_disjoint
      (by rw [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]; decide) (Or.inl (by decide))]
  have hlibc'30 : AtomSep.Pure.readSlice libcBs' 0x30 8 = leBytes64 4096#64 := by
    dsimp only [libcBs']
    exact AtomSep.Pure.readSlice_writeSlice_same
      (by rw [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]; decide)
  apply with_cur_regs; intro rb_ec
  exact Reaches.mono_pre (by sep_cancel)
    (init_libc_basename_loop onExit pl
      (StackBelow sp' 96 ∗ ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21) ∗ ptsToUninit (sp' + 0x28#64) 56 ∗
        ptsTo (sp' + 0x60#64) .full (tblFinal.flatMap leBytes64) ∗
        TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
        ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗ ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
        ptsTo (pl.symAddr "__progname_full") .full (leBytes64 (transparentArgvStrBase inputs)) ∗
        ptsTo (pl.symAddr "__libc") .full libcBs' ∗ BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp)
      rb0 s0 rb_ec (transparentArgvStrBase inputs) (leBytes64 (transparentArgvStrBase inputs)) _
      (framePreserved_of_mk hf') rfl rfl rfl hnn (AtomSep.Pure.leBytes64_length _)
      (fun rb_104 progBs_out hf_104 hx4_104 hp_out =>
        Reaches.mono_pre (by sep_cancel)
          (init_libc_tid_tail_at_0x104 onExit pl (initLibcCalleeCtx pl) rb0 rb_104 sp0 inputs
            phdrAddr phnum entryAddr tdataVaddr tlsIdx phdrBytes tdataBytes oldTp tblFinal
            stackSzBs hwcapBs sysinfoBs (leBytes64 (transparentArgvStrBase inputs)) progBs_out libcBs'
            hpl (htls libcBs') hssp hsp0 hsp_bound hf_104 hx4_104
            hphnum_lt hphdr_pos hphdr_len hphdr_bound htls_lt hphdr6 htls_iff
            htls_vaddr htls_filesz htls_memsz htls_align htdata_align htdata_bound htdata_len
            htbl_len htbl3 htbl4 htbl5 htbl_uid htbl_gid htbl_sec
            hstack_len hhw_len hsys_len (AtomSep.Pure.leBytes64_length _) hp_out hlibc'_len
            hlibc'2 hlibc'8 hlibc'30)))

end LibsignalBinary.Proofs.Runtime.StartupCli.InitLibcTailTid
