/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Runtime.FileIo

/-! # `libsignal_cli_io::write_file` Proofs (`LibsignalBinary.Proofs.Cli.IoWrite`) — [LibsignalBinary](../../../README.md) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.IoWrite

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiCallOk CodeAtomLoaded MachineRegs StackBelow
  CalleeSavedPreserved regsOwn ptsTo ptsToUninit fdOwn fdCredit fsEntries ValidRelFilePath
  cStringOfBytes updateFsEntries spliceFileWrite Reaches)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.FileIo (musl_close_in_runtime_ctx
  musl_open_wronly_creat_trunc_in_runtime_ctx)
open LibsignalBinary.Proofs.Cli.IoBase (ioWriteFileAtom writeFileSym IoPlacement IoLoadedCtx
  musl_write_file_sym_ok)
open LibsignalBinary.Proofs.Cli.IoDefs (writeFileOkSpec writeFileTooLongSpec writeFileNulSpec
  reaches_pure_4th reaches_inspect_regs bv_sub_of_le64 bv_min_if64 bv_add_nat64
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append ze32_zero_orr fd_slt_zero_false
  spliceFileWrite_take_step)

attribute [local simp]
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append ze32_zero_orr
private def WriteFileUntouchedCs (rb rbL : MachineRegs) : Prop :=
  rbL.x26 = rb.x26 ∧ rbL.x27 = rb.x27 ∧
  rbL.simd.v8.truncate 64 = rb.simd.v8.truncate 64 ∧
  rbL.simd.v9.truncate 64 = rb.simd.v9.truncate 64 ∧
  rbL.simd.v10.truncate 64 = rb.simd.v10.truncate 64 ∧
  rbL.simd.v11.truncate 64 = rb.simd.v11.truncate 64 ∧
  rbL.simd.v12.truncate 64 = rb.simd.v12.truncate 64 ∧
  rbL.simd.v13.truncate 64 = rb.simd.v13.truncate 64 ∧
  rbL.simd.v14.truncate 64 = rb.simd.v14.truncate 64 ∧
  rbL.simd.v15.truncate 64 = rb.simd.v15.truncate 64
private def writeFileSavedFrame (rb : MachineRegs) : SepProp :=
  let sp' := rb.sp - 80#64
  ptsTo sp' .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (sp' + 16#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x25) ∗
  ptsTo (sp' + 32#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (sp' + 48#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (sp' + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)
private theorem write_file_copy_ok_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ioWriteFileAtom pl)
    (pathPtr bytesPtr : BitVec 64) (dqPath : Dfrac) (bytes : List (BitVec 8))
    (totalLen stackRem : Nat) (rb : MachineRegs)
    (hsp_align : rb.sp.toNat % 16 = 0) (hsp_bound : 4192 ≤ rb.sp.toNat) :
    ∀ (rem pre : List (BitVec 8)) (rbL : MachineRegs),
      rem ≠ [] → 0#8 ∉ rem → pre.length + rem.length = totalLen →
      totalLen < 4096 → pathPtr.toNat + totalLen ≤ 2 ^ 64 →
      rbL.sp = rb.sp - 4192#64 → rbL.x0 = pathPtr + BitVec.ofNat 64 pre.length →
      rbL.x1 = BitVec.ofNat 64 totalLen → rbL.x8 = rb.sp - 84#64 →
      rbL.x9 = (rb.sp - 4192#64) + BitVec.ofNat 64 (12 + pre.length) →
      rbL.x11 = BitVec.ofNat 64 rem.length → rbL.x19 = BitVec.ofNat 64 bytes.length →
      rbL.x20 = bytesPtr → WriteFileUntouchedCs rb rbL →
      (∀ rEnd : MachineRegs,
        rEnd.sp = rb.sp - 4192#64 → rEnd.x1 = BitVec.ofNat 64 totalLen →
        rEnd.x19 = BitVec.ofNat 64 bytes.length → rEnd.x20 = bytesPtr →
        WriteFileUntouchedCs rb rEnd →
        Reaches onExit (pl.atomAddr ioWriteFileAtom.id + 104#64)
          (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 4192#64) stackRem ∗
            ptsToUninit (rb.sp - 4192#64) 12 ∗ ptsTo ((rb.sp - 4192#64) + 12#64) .full (pre ++ rem) ∗
            ptsToUninit ((rb.sp - 4192#64) + BitVec.ofNat 64 (12 + totalLen)) (4096 - totalLen) ∗
            ptsToUninit (rb.sp - 84#64) 4 ∗ writeFileSavedFrame rb ∗
            ptsTo pathPtr dqPath (pre ++ rem) ∗ rest) post) →
      Reaches onExit (pl.atomAddr ioWriteFileAtom.id + 76#64)
        (ctx ∗ regsOwn rbL ∗ StackBelow (rb.sp - 4192#64) stackRem ∗
          ptsToUninit (rb.sp - 4192#64) 12 ∗ ptsTo ((rb.sp - 4192#64) + 12#64) .full pre ∗
          ptsToUninit ((rb.sp - 4192#64) + BitVec.ofNat 64 (12 + pre.length)) (4096 - pre.length) ∗
          ptsToUninit (rb.sp - 84#64) 4 ∗ writeFileSavedFrame rb ∗
          ptsTo pathPtr dqPath pre ∗ ptsTo (pathPtr + BitVec.ofNat 64 pre.length) dqPath rem ∗ rest)
        post := by
  have hsp_sub_al : (rb.sp - 4192#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb.sp.toNat - 4192) % 16 = 0; omega
  intro rem
  induction rem with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons b tail ih =>
    intro pre rbL _ hnnul htot hlen hbnd hspL hx0 hx1 hx8 hx9 hx11 hx19 hx20 hcsL hk
    simp only [List.length_cons] at htot hx11
    have hb_ne : b ≠ 0#8 := fun h => hnnul (List.mem_cons.mpr (.inl h.symm))
    have hnnul_tail : 0#8 ∉ tail := fun h => hnnul (List.mem_cons_of_mem b h)
    have hsplit_src := AtomSep.ptsTo_append (addr := pathPtr + BitVec.ofNat 64 pre.length)
      (dq := dqPath) (bs1 := [b]) (bs2 := tail) (by simp; omega)
    simp only [List.length_singleton] at hsplit_src
    rw [show b :: tail = [b] ++ tail from rfl, hsplit_src]
    have hrbL_eq : rbL = { rbL with
        sp := rb.sp - 4192#64, x0 := pathPtr + BitVec.ofNat 64 pre.length,
        x1 := BitVec.ofNat 64 totalLen, x8 := rb.sp - 84#64,
        x9 := (rb.sp - 4192#64) + BitVec.ofNat 64 (12 + pre.length), x11 := BitVec.ofNat 64 (tail.length + 1),
        x19 := BitVec.ofNat 64 bytes.length, x20 := bytesPtr } := by
      cases rbL; dsimp only at hspL hx0 hx1 hx8 hx9 hx11 hx19 hx20
      subst hspL hx0 hx1 hx8 hx9 hx11 hx19 hx20; rfl
    rw [show regsOwn rbL = regsOwn _ from congrArg regsOwn hrbL_eq]; clear hrbL_eq
    dsimp only [writeFileSavedFrame]; sym_steps 3
    sym_branch hbr_nul
    · exfalso
      have hb_trunc : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hb_trunc, beq_iff_eq] at hbr_nul
      have hz := congrArg BitVec.toNat hbr_nul
      have hlt64 : b.toNat < 2 ^ 64 := Nat.lt_trans b.isLt (by decide)
      exact hb_ne (BitVec.eq_of_toNat_eq (by simpa [Nat.mod_eq_of_lt hlt64] using hz))
    · rw [show 4096 - pre.length = 1 + (4095 - pre.length) from by omega,
          AtomSep.ptsToUninit_add (by omega)]
      sym_steps 2
      have hb_trunc : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
        apply BitVec.eq_of_toNat_eq; simp
      have hmerge_src := AtomSep.ptsTo_append (addr := pathPtr) (dq := dqPath)
        (bs1 := pre) (bs2 := [b]) (by simp; omega)
      have hmerge_dst := AtomSep.ptsTo_append (addr := (rb.sp - 4192#64) + 12#64) (dq := .full)
        (bs1 := pre) (bs2 := [b]) (by simp; omega)
      have h12_eq : (rb.sp - 4192#64) + 12#64 + BitVec.ofNat 64 pre.length =
          (rb.sp - 4192#64) + BitVec.ofNat 64 (12 + pre.length) := by bv_omega
      rw [h12_eq] at hmerge_dst
      have h4_split : ptsToUninit (rb.sp - 84#64) 4 =
          (ptsToUninit (rb.sp - 84#64) 1 ∗ ptsToUninit ((rb.sp - 84#64) + 1#64) 3) :=
        AtomSep.ptsToUninit_add (m := 1) (n := 3) (by decide)
      have hadd_src : pathPtr + BitVec.ofNat 64 pre.length + 1#64 =
          pathPtr + BitVec.ofNat 64 (pre.length + 1) := by bv_omega
      have hadd_dst : (rb.sp - 4192#64) + BitVec.ofNat 64 (12 + pre.length) + 1#64 =
          (rb.sp - 4192#64) + BitVec.ofNat 64 (12 + (pre.length + 1)) := by bv_omega
      sym_branch hbr_more
      · have hne_tail : tail ≠ [] := by rintro rfl; simp at hbr_more
        have hsub1 : BitVec.ofNat 64 (tail.length + 1) - 1#64 = BitVec.ofNat 64 tail.length := by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
              bv_sub_of_le64 (by omega) (by omega), Nat.add_sub_cancel]
        refine reaches_inspect_regs fun rbNext hrbNext => ?_
        refine Reaches.bupd_left
          (Q := ctx ∗ regsOwn rbNext ∗ StackBelow (rb.sp - 4192#64) stackRem ∗
            ptsToUninit (rb.sp - 4192#64) 12 ∗ ptsTo ((rb.sp - 4192#64) + 12#64) .full (pre ++ [b]) ∗
            ptsToUninit ((rb.sp - 4192#64) + BitVec.ofNat 64 (12 + (pre.length + 1)))
              (4096 - (pre.length + 1)) ∗ ptsToUninit (rb.sp - 84#64) 4 ∗ writeFileSavedFrame rb ∗
            ptsTo pathPtr dqPath (pre ++ [b]) ∗
            ptsTo (pathPtr + BitVec.ofNat 64 (pre.length + 1)) dqPath tail ∗ rest)
          (by simp only [hb_trunc, show 4096 - (pre.length + 1) = 4095 - pre.length from by omega]
              rw [hmerge_src, hmerge_dst, h4_split, ← hadd_src, ← hadd_dst]
              dsimp only [writeFileSavedFrame]; sep_frame) ?_
        have hplen : (pre ++ [b]).length = pre.length + 1 := by simp
        rw [← hplen]
        exact ih (pre ++ [b]) rbNext hne_tail hnnul_tail (by rw [hplen]; omega) hlen hbnd
          (by rw [hrbNext]) (by rw [hrbNext]; dsimp only; rw [hplen]) (by rw [hrbNext]) (by rw [hrbNext])
          (by rw [hrbNext]; dsimp only; rw [hplen]; bv_omega) (by rw [hrbNext]; dsimp only; exact hsub1)
          (by rw [hrbNext]) (by rw [hrbNext]) (by rw [hrbNext]; exact hcsL)
          (by intro rEnd h1 h2 h3 h4 h5; simpa using hk rEnd h1 h2 h3 h4 h5)
      · cases tail with
        | cons _ restTail =>
          exfalso; simp only [List.length_cons, bne_eq_false_iff_eq] at htot hbr_more
          have hz := congrArg BitVec.toNat hbr_more
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : restTail.length + 1 + 1 < 2 ^ 64)] at hz
          change restTail.length + 1 + 1 = 1 at hz; omega
        | nil =>
          simp only [List.length_nil, Nat.zero_add] at htot; subst htot
          refine reaches_inspect_regs fun rbEnd hrbEnd => ?_
          refine Reaches.bupd_left
            (Q := ctx ∗ regsOwn rbEnd ∗ StackBelow (rb.sp - 4192#64) stackRem ∗
              ptsToUninit (rb.sp - 4192#64) 12 ∗ ptsTo ((rb.sp - 4192#64) + 12#64) .full (pre ++ [b]) ∗
              ptsToUninit ((rb.sp - 4192#64) + BitVec.ofNat 64 (12 + (pre.length + 1)))
                (4096 - (pre.length + 1)) ∗ ptsToUninit (rb.sp - 84#64) 4 ∗ writeFileSavedFrame rb ∗
              ptsTo pathPtr dqPath (pre ++ [b]) ∗ rest)
            (by simp only [hb_trunc, AtomSep.ptsTo_nil,
                  show 4096 - (pre.length + 1) = 4095 - pre.length from by omega]
                rw [hmerge_src, hmerge_dst, h4_split, ← hadd_dst]
                dsimp only [writeFileSavedFrame]; sep_frame) ?_
          exact hk rbEnd (by rw [hrbEnd]) (by rw [hrbEnd]) (by rw [hrbEnd]) (by rw [hrbEnd])
            (by rw [hrbEnd]; exact hcsL)
private theorem write_file_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl)
    (pathPtr bytesPtr : BitVec 64) (dqPath dqBytes : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes bytes : List (BitVec 8))
    (fd : Nat) (cloexec : Bool) (rb : MachineRegs)
    (hsp_align : rb.sp.toNat % 16 = 0) (hsp_bound : 4192 ≤ rb.sp.toNat)
    (hfd_ge : 3 ≤ fd) (hfd_lt : fd < FsState.maxOpenFds) (hvalid : ValidRelFilePath (cStringOfBytes pathBytes))
    (hfs_max : bytes.length ≤ FS_SAFE_MAX_FILESIZE) (hbase_bnd : bytesPtr.toNat + bytes.length ≤ 2 ^ 64) :
    let normP := normalizePath (cStringOfBytes pathBytes)
    ∀ (remFuel written : Nat) (rbL : MachineRegs),
      bytes.length - written ≤ remFuel → written ≤ bytes.length → rbL.sp = rb.sp - 4192#64 →
      rbL.x19 = BitVec.ofNat 64 bytes.length → rbL.x20 = bytesPtr →
      rbL.x21 = BitVec.ofNat 64 fd → rbL.x24 = BitVec.ofNat 64 written →
      rbL.x25 = BitVec.ofNat 64 MAX_RW_COUNT → WriteFileUntouchedCs rb rbL →
      Reaches onExit (pl.atomAddr ioWriteFileAtom.id + 172#64)
        (ctx ∗ regsOwn rbL ∗ StackBelow (rb.sp - 4192#64) 112 ∗
          ptsToUninit (rb.sp - 4192#64) 12 ∗ ptsToUninit ((rb.sp - 4192#64) + 12#64) 4096 ∗
          ptsToUninit (rb.sp - 84#64) 4 ∗ writeFileSavedFrame rb ∗ fdOwn (BitVec.ofNat 64 fd) .full
            { path := cStringOfBytes pathBytes, accMode := .wronly, append := false,
              cloexec := cloexec, offset := written } ∗
          fsEntries .full (updateFsEntries entries normP (some (.file (bytes.take written)))) ∗
          ptsTo pathPtr dqPath pathBytes ∗ ptsTo bytesPtr dqBytes bytes)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ AtomSep.sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 4304 ∗ (⌜rb'.x0 = 0#64⌝ ∗ fdCredit 1 ∗
             fsEntries .full (updateFsEntries entries normP (some (.file bytes))) ∗
             ptsTo pathPtr dqPath pathBytes ∗ ptsTo bytesPtr dqBytes bytes)) := by
  have hcode : ctx ⊢ CodeAtomLoaded ioWriteFileAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hrt : ctx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hven_wr := hpl.ven_write_file_write
  have hven_cl := hpl.ven_write_file_close
  have hsp_sub_al : (rb.sp - 4192#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb.sp.toNat - 4192) % 16 = 0; omega
  have ⟨hfd_slt, hfd_ze, _⟩ := fd_slt_zero_false hfd_lt
  have hlen_lt : bytes.length < 2 ^ 64 := by dsimp [FS_SAFE_MAX_FILESIZE] at hfs_max; omega
  intro normP remFuel
  induction remFuel with
  | zero =>
    intro written rbL hfuel hw_le hspL hx19 hx20 hx21 hx24 hx25 hcsL
    have hw_eq : written = bytes.length := by omega
    subst hw_eq
    have hrbL_eq : rbL = { rbL with
        sp := rb.sp - 4192#64, x19 := BitVec.ofNat 64 bytes.length,
        x20 := bytesPtr, x21 := BitVec.ofNat 64 fd,
        x24 := BitVec.ofNat 64 bytes.length, x25 := BitVec.ofNat 64 MAX_RW_COUNT } := by
      cases rbL; dsimp only at hspL hx19 hx20 hx21 hx24 hx25
      subst hspL hx19 hx20 hx21 hx24 hx25; rfl
    rw [show regsOwn rbL = regsOwn _ from congrArg regsOwn hrbL_eq]; clear hrbL_eq
    dsimp only [writeFileSavedFrame]; sym_steps 5
    sym_branch hbr_done
    · sym_steps 1
      simp only [ze32_zero_orr, hfd_ze]
      have hclose := musl_close_in_runtime_ctx (onExit := onExit) (BitVec.ofNat 64 fd)
        { path := cStringOfBytes pathBytes, accMode := .wronly, append := false,
          cloexec := cloexec, offset := bytes.length } hpl.runtime hrt
      have hpure_cl : ((BitVec.ofNat 64 fd).truncate 32).slt 0#32 = false ∧
          ((BitVec.ofNat 64 fd).truncate 32).zeroExtend 64 = BitVec.ofNat 64 fd ∧
          3 ≤ (BitVec.ofNat 64 fd).toNat ∧
          (BitVec.ofNat 64 fd).toNat < FsState.maxOpenFds ∧
          (FdKind.localFile = .localFile ∨ FdKind.localFile = .localDir) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FsState.maxOpenFds] at hfd_lt; omega)]
        exact ⟨hfd_slt, hfd_ze, hfd_ge, hfd_lt, .inl rfl⟩
      sym_call hclose
      rcases hcsL with ⟨h26L, h27L, v8L, v9L, v10L, v11L, v12L, v13L, v14L, v15L⟩
      have h26 := hcs.x26_eq.trans h26L; have h27 := hcs.x27_eq.trans h27L
      have d8 := hcs.d8_eq.trans v8L; have d9 := hcs.d9_eq.trans v9L
      have d10 := hcs.d10_eq.trans v10L; have d11 := hcs.d11_eq.trans v11L
      have d12 := hcs.d12_eq.trans v12L; have d13 := hcs.d13_eq.trans v13L
      have d14 := hcs.d14_eq.trans v14L; have d15 := hcs.d15_eq.trans v15L
      sym_steps 8; sym_stack_free
      rw [List.take_length]; sym_ret
    · exfalso; simp at hbr_done
  | succ fuel ih =>
    intro written rbL hfuel hw_le hspL hx19 hx20 hx21 hx24 hx25 hcsL
    by_cases hw_done : written = bytes.length
    · exact ih written rbL (by omega) hw_le hspL hx19 hx20 hx21 hx24 hx25 hcsL
    · have hw_lt : written < bytes.length := by omega
      have hw64 : written < 2 ^ 64 := Nat.lt_trans hw_lt hlen_lt
      let rem := bytes.length - written
      let want := min rem MAX_RW_COUNT
      have hmax_val : MAX_RW_COUNT = 2147479552 := rfl
      have hwant_pos : 1 ≤ want := by dsimp only [want, rem]; omega
      have hwant_le_rem : want ≤ rem := Nat.min_le_left _ _
      have hwant_le_max : want ≤ MAX_RW_COUNT := Nat.min_le_right _ _
      have hwant64 : want < 2 ^ 64 := by omega
      have hrem64 : rem < 2 ^ 64 := by dsimp only [rem]; omega
      have hmax64 : MAX_RW_COUNT < 2 ^ 64 := by decide
      have hrbL_eq : rbL = { rbL with
          sp := rb.sp - 4192#64, x19 := BitVec.ofNat 64 bytes.length,
          x20 := bytesPtr, x21 := BitVec.ofNat 64 fd,
          x24 := BitVec.ofNat 64 written, x25 := BitVec.ofNat 64 MAX_RW_COUNT } := by
        cases rbL; dsimp only at hspL hx19 hx20 hx21 hx24 hx25
        subst hspL hx19 hx20 hx21 hx24 hx25; rfl
      rw [show regsOwn rbL = regsOwn _ from congrArg regsOwn hrbL_eq]; clear hrbL_eq
      dsimp only [writeFileSavedFrame]; sym_steps 5
      sym_branch hbr_done
      · exfalso
        simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlen_lt, Nat.mod_eq_of_lt hw64] at hbr_done
        omega
      · sym_steps 3
        simp only [ze32_zero_orr, hfd_ze, bv_sub_of_le64 hlen_lt hw_le, decide_eq_true_eq]
        rw [bv_min_if64 (a := bytes.length - written) hrem64 hmax64,
            show min (bytes.length - written) MAX_RW_COUNT = want from rfl]
        let chunk := (bytes.drop written).take want
        have htl_w : (bytes.take written).length = written := List.length_take_of_le hw_le
        have hchunk_len : chunk.length = want := by
          dsimp only [chunk]; rw [List.length_take, List.length_drop]; omega
        have hbytes_eq : bytes = bytes.take written ++ (chunk ++ bytes.drop (written + want)) := by
          dsimp only [chunk]; rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
        have hsplit1 := AtomSep.ptsTo_append (addr := bytesPtr) (dq := dqBytes)
          (bs1 := bytes.take written) (bs2 := chunk ++ bytes.drop (written + want))
          (by rw [htl_w, List.length_append, hchunk_len, List.length_drop]; omega)
        have hsplit2 := AtomSep.ptsTo_append (addr := bytesPtr + BitVec.ofNat 64 written)
          (dq := dqBytes) (bs1 := chunk) (bs2 := bytes.drop (written + want))
          (by rw [hchunk_len, List.length_drop]; omega)
        rw [htl_w] at hsplit1; rw [hchunk_len] at hsplit2
        have hpts_split : ptsTo bytesPtr dqBytes bytes =
            (ptsTo bytesPtr dqBytes (bytes.take written) ∗
             ptsTo (bytesPtr + BitVec.ofNat 64 written) dqBytes chunk ∗
             ptsTo (bytesPtr + BitVec.ofNat 64 written + BitVec.ofNat 64 want) dqBytes
               (bytes.drop (written + want))) :=
          (congrArg (ptsTo bytesPtr dqBytes) hbytes_eq).trans (hsplit1.trans (congrArg _ hsplit2))
        conv in (ptsTo bytesPtr dqBytes bytes) => rw [hpts_split]
        let curEntries := updateFsEntries entries normP (some (.file (bytes.take written)))
        have hwrite := musl_write_file_sym_ok (onExit := onExit) (BitVec.ofNat 64 fd) dqBytes
          { path := cStringOfBytes pathBytes, accMode := .wronly, append := false,
            cloexec := cloexec, offset := written }
          curEntries (bytes.take written) chunk hpl hctx
        have hfd_nat : (BitVec.ofNat 64 fd).toNat = fd := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FsState.maxOpenFds] at hfd_lt; omega)]
        have _hp1 : ((BitVec.ofNat 64 fd).truncate 32).slt 0#32 = false := hfd_slt
        have _hp2 : ((BitVec.ofNat 64 fd).truncate 32).zeroExtend 64 = BitVec.ofNat 64 fd := hfd_ze
        have _hp3 : 3 ≤ (BitVec.ofNat 64 fd).toNat := by rw [hfd_nat]; exact hfd_ge
        have _hp4 : (BitVec.ofNat 64 fd).toNat < FsState.maxOpenFds := by rw [hfd_nat]; exact hfd_lt
        have _hp5 : (normalizePath (cStringOfBytes pathBytes)).isEmpty = false := hvalid.2.2.2.2
        have _hp6 : curEntries (normalizePath (cStringOfBytes pathBytes)) =
            some (.file (bytes.take written)) := AtomSep.updateFsEntries_self _ _ _
        have _hp7 : chunk.length = (BitVec.ofNat 64 want).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64, hchunk_len]
        have _hp8 : written + chunk.length ≤ FS_SAFE_MAX_FILESIZE := by
          rw [hchunk_len]; dsimp only [rem] at hwant_le_rem; omega
        have _hp9 : chunk.length ≤ MAX_RW_COUNT := by rw [hchunk_len]; exact hwant_le_max
        have _hp10 : chunk = [] → (bytesPtr + BitVec.ofNat 64 written).toNat ≤ USER_VA_LIMIT := by
          intro hnil; rw [hnil] at hchunk_len; simp at hchunk_len; omega
        sym_call hwrite
        rcases hcsL with ⟨h26L, h27L, v8L, v9L, v10L, v11L, v12L, v13L, v14L, v15L⟩
        have hcs_ret : WriteFileUntouchedCs rb rb_ret :=
          ⟨hcs.x26_eq.trans h26L, hcs.x27_eq.trans h27L,
           hcs.d8_eq.trans v8L, hcs.d9_eq.trans v9L, hcs.d10_eq.trans v10L, hcs.d11_eq.trans v11L,
           hcs.d12_eq.trans v12L, hcs.d13_eq.trans v13L, hcs.d14_eq.trans v14L, hcs.d15_eq.trans v15L⟩
        apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 want) (by sep_frame)
        intro hx0_wr
        have hsplice : spliceFileWrite (bytes.take written) written chunk =
            bytes.take (written + want) := spliceFileWrite_take_step bytes hw_le
        refine reaches_inspect_regs fun rbAfter hrbAfter => ?_
        refine Reaches.mono_pre
          (P' := ctx ∗ regsOwn rbAfter ∗ StackBelow (rb.sp - 4192#64) 112 ∗ ptsToUninit (rb.sp - 4192#64) 12 ∗
            ptsToUninit ((rb.sp - 4192#64) + 12#64) 4096 ∗ ptsToUninit (rb.sp - 84#64) 4 ∗ writeFileSavedFrame rb ∗
            fdOwn (BitVec.ofNat 64 fd) .full
              { path := cStringOfBytes pathBytes, accMode := .wronly, append := false,
                cloexec := cloexec, offset := written + want } ∗ fsEntries .full
              (updateFsEntries entries normP (some (.file (bytes.take (written + want))))) ∗
            ptsTo pathPtr dqPath pathBytes ∗ ptsTo bytesPtr dqBytes bytes)
          (by
            dsimp only [curEntries, normP, writeFileSavedFrame]
            simp only [hchunk_len, hsplice, AtomSep.updateFsEntries_idem]
            rw [hpts_split]; sep_frame) ?_
        have hx0_a : rbAfter.x0 = BitVec.ofNat 64 want := by rw [hrbAfter]; exact hx0_wr
        have hx19_a : rbAfter.x19 = BitVec.ofNat 64 bytes.length := by rw [hrbAfter]
        have hx20_a : rbAfter.x20 = bytesPtr := by rw [hrbAfter]
        have hx21_a : rbAfter.x21 = BitVec.ofNat 64 fd := by rw [hrbAfter]
        have hx22_a : rbAfter.x22 = BitVec.ofNat 64 want := by rw [hrbAfter]
        have hx24_a : rbAfter.x24 = BitVec.ofNat 64 written := by rw [hrbAfter]
        have hx25_a : rbAfter.x25 = BitVec.ofNat 64 MAX_RW_COUNT := by rw [hrbAfter]
        have hsp_a : rbAfter.sp = rb.sp - 4192#64 := by rw [hrbAfter]
        have hcs_a : WriteFileUntouchedCs rb rbAfter := by
          rw [hrbAfter]
          exact ⟨h26L, h27L,
            hcs_ret.2.2.1, hcs_ret.2.2.2.1, hcs_ret.2.2.2.2.1, hcs_ret.2.2.2.2.2.1,
            hcs_ret.2.2.2.2.2.2.1, hcs_ret.2.2.2.2.2.2.2.1,
            hcs_ret.2.2.2.2.2.2.2.2.1, hcs_ret.2.2.2.2.2.2.2.2.2⟩
        clear hrbAfter
        sym_branch hbr_cbz
        · exfalso
          rw [hx0_a, beq_iff_eq] at hbr_cbz
          have hz := congrArg BitVec.toNat hbr_cbz
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64] at hz
          change want = 0 at hz; omega
        · sym_branch hbr_tbz
          · sym_steps 2
            sym_branch hbr_loop
            · have hadd_ww : BitVec.ofNat 64 want + BitVec.ofNat 64 written =
                  BitVec.ofNat 64 (written + want) := by
                rw [bv_add_nat64 (by omega), Nat.add_comm]
              refine reaches_inspect_regs fun rbNext hrbNext => ?_
              exact ih (written + want) rbNext
                (by omega) (by dsimp only [rem] at hwant_le_rem; omega)
                (by rw [hrbNext]; exact hsp_a) (by rw [hrbNext]; exact hx19_a)
                (by rw [hrbNext]; exact hx20_a) (by rw [hrbNext]; exact hx21_a)
                (by rw [hrbNext]; dsimp only; rw [hx0_a, hx24_a, hadd_ww])
                (by rw [hrbNext]; exact hx25_a) (by rw [hrbNext]; exact hcs_a)
            · exfalso
              rw [hx0_a, hx22_a] at hbr_loop
              exact absurd (BitVec.le_refl _) (of_decide_eq_false hbr_loop)
          · exfalso
            rw [hx0_a, BitVec.getLsbD_ofNat,
                Nat.testBit_lt_two_pow (by omega : want < 2 ^ 63)] at hbr_tbz
            exact Bool.noConfusion hbr_tbz
/-- `libsignal_cli_io::write_file` satisfies `writeFileOkSpec` on valid paths (`0-sorry`). -/
theorem write_file_ok_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (pathPtr bytesPtr : BitVec 64) (dqPath dqBytes : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes bytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ioWriteFileAtom.id) ctx
      (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes) := by
  have hcode : ctx ⊢ CodeAtomLoaded ioWriteFileAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hrt : ctx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hven_open := hpl.ven_write_file_open
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [writeFileOkSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hlen, hnnul, hpbnd, hbbnd, hfsmax,
    hvalid, hnodir, hanc⟩ => ?_
  have hne_path : pathBytes ≠ [] := by rintro rfl; exact Bool.noConfusion hvalid.1
  have hpos_path : 1 ≤ pathBytes.length := by
    cases pathBytes with | nil => exact absurd rfl hne_path | cons _ _ => simp
  apply Reaches.assert_pure (φ := 4304 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp_bound4304
  have hsp_bound : 4192 ≤ rb.sp.toNat := by omega
  have hrb_eq : rb = { rb with
      x0 := pathPtr, x1 := BitVec.ofNat 64 pathBytes.length,
      x2 := bytesPtr, x3 := BitVec.ofNat 64 bytes.length } := by
    cases rb; dsimp only at hx0 hx1 hx2 hx3; subst hx0 hx1 hx2 hx3; rfl
  rw [show regsOwn rb = regsOwn _ from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 1; sym_branch hbr_le
  · sym_stack_alloc 4192
    sym_steps 10; sym_branch hbr_cbz
    · exfalso
      simp only [beq_iff_eq] at hbr_cbz
      have hz := congrArg BitVec.toNat hbr_cbz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pathBytes.length < 2 ^ 64)] at hz
      change pathBytes.length = 0 at hz; omega
    · sym_steps 4
      refine reaches_inspect_regs fun rb0 hrb0 => ?_
      have hs16 : ptsToUninit (rb.sp - 4192#64) 16 =
          (ptsToUninit (rb.sp - 4192#64) 12 ∗ ptsToUninit ((rb.sp - 4192#64) + 12#64) 4) :=
        AtomSep.ptsToUninit_add (m := 12) (n := 4) (by decide)
      have hs4088 : ptsToUninit ((rb.sp - 4192#64) + 24#64) 4088 =
          (ptsToUninit (rb.sp - 4168#64) 4084 ∗ ptsToUninit (rb.sp - 84#64) 4) := by
        have h0 : (rb.sp - 4192#64) + 24#64 = rb.sp - 4168#64 := by bv_omega
        have h1 : (rb.sp - 4168#64) + BitVec.ofNat 64 4084 = rb.sp - 84#64 := by bv_omega
        rw [h0]; simpa [h1] using AtomSep.ptsToUninit_add (addr := rb.sp - 4168#64)
          (m := 4084) (n := 4) (by decide)
      have hs4096 : ptsToUninit ((rb.sp - 4192#64) + 12#64) 4096 =
          (ptsToUninit ((rb.sp - 4192#64) + 12#64) 4 ∗
           ptsToUninit (rb.sp - 80#64 - 4096#64) 8 ∗ ptsToUninit (rb.sp - 4168#64) 4084) := by
        have h1 : ((rb.sp - 4192#64) + 12#64) + BitVec.ofNat 64 4 = rb.sp - 80#64 - 4096#64 := by
          bv_omega
        have h2 : (rb.sp - 80#64 - 4096#64) + BitVec.ofNat 64 8 = rb.sp - 4168#64 := by bv_omega
        rw [AtomSep.ptsToUninit_add (m := 4) (n := 4092) (by decide), h1,
            AtomSep.ptsToUninit_add (m := 8) (n := 4084) (by decide), h2, ← AtomSep.sepConj_assoc]
      have hf1 : (rb.sp - 4192#64) + 4128#64 = (rb.sp - 80#64) + 16#64 := by bv_omega
      have hf2 : (rb.sp - 80#64) + 16#64 + 16#64 = (rb.sp - 80#64) + 32#64 := by bv_omega
      have hf3 : (rb.sp - 80#64) + 32#64 + 16#64 = (rb.sp - 80#64) + 48#64 := by bv_omega
      have hf4 : (rb.sp - 80#64) + 48#64 + 16#64 = (rb.sp - 80#64) + 64#64 := by bv_omega
      refine Reaches.bupd_left
        (Q := ctx ∗ regsOwn rb0 ∗ StackBelow (rb.sp - 4192#64) 112 ∗
          ptsToUninit (rb.sp - 4192#64) 12 ∗ ptsTo ((rb.sp - 4192#64) + 12#64) .full [] ∗
          ptsToUninit ((rb.sp - 4192#64) + BitVec.ofNat 64 (12 + ([] : List (BitVec 8)).length))
            (4096 - ([] : List (BitVec 8)).length) ∗
          ptsToUninit (rb.sp - 84#64) 4 ∗ writeFileSavedFrame rb ∗ ptsTo pathPtr dqPath [] ∗
          ptsTo (pathPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length) dqPath pathBytes ∗
          (fdCredit 1 ∗ fsEntries .full entries ∗ ptsTo bytesPtr dqBytes bytes))
        (by
          dsimp only [writeFileSavedFrame]; simp only [List.length_nil, Nat.add_zero, Nat.sub_zero,
            BitVec.add_zero, AtomSep.ptsTo_nil, hf1, hf2, hf3, hf4]
          rw [hs16, hs4088, hs4096]; sep_frame) ?_
      refine write_file_copy_ok_loop hcode pathPtr bytesPtr dqPath bytes pathBytes.length 112
        rb hsp hsp_bound pathBytes [] rb0 hne_path hnnul (by simp) hlen hpbnd
        (by rw [hrb0]; dsimp only; bv_omega) (by rw [hrb0]; simp) (by rw [hrb0])
        (by rw [hrb0]; dsimp only; bv_omega)
        (by rw [hrb0]; dsimp only; simp only [List.length_nil, Nat.add_zero]; bv_omega)
        (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0])
        (by rw [hrb0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ?_
      intro rEnd hr_sp hr_x1 hr_x19 hr_x20 hr_cs; simp only [List.nil_append]
      have hsp_sub_al : (rb.sp - 4192#64).toNat % 16 = 0 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
        change (rb.sp.toNat - 4192) % 16 = 0; omega
      have h12_addr : (rb.sp - 4192#64) + BitVec.ofNat 64 (12 + pathBytes.length) =
          ((rb.sp - 4192#64) + 12#64) + BitVec.ofNat 64 pathBytes.length := by bv_omega
      rw [h12_addr, show 4096 - pathBytes.length = 1 + (4095 - pathBytes.length) from by omega,
          AtomSep.ptsToUninit_add (by omega)]
      have hrEnd_eq : rEnd = { rEnd with
          sp := rb.sp - 4192#64, x1 := BitVec.ofNat 64 pathBytes.length,
          x19 := BitVec.ofNat 64 bytes.length, x20 := bytesPtr } := by
        cases rEnd; dsimp only at hr_sp hr_x1 hr_x19 hr_x20; subst hr_sp hr_x1 hr_x19 hr_x20; rfl
      rw [show regsOwn rEnd = regsOwn _ from congrArg regsOwn hrEnd_eq]; clear hrEnd_eq
      dsimp only [writeFileSavedFrame]; sym_steps 6
      have hcpath_nul := AtomSep.ptsTo_append (addr := (rb.sp - 4192#64) + 12#64) (dq := .full)
        (bs1 := pathBytes) (bs2 := [0#8]) (by simp; omega)
      refine reaches_inspect_regs fun rbOpen hrbOpen => ?_
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rbOpen ∗ StackBelow (rb.sp - 4192#64) 112 ∗ ptsToUninit (rb.sp - 4192#64) 12 ∗
          ptsTo ((rb.sp - 4192#64) + 12#64) .full (pathBytes ++ [0#8]) ∗
          ptsToUninit (((rb.sp - 4192#64) + 12#64) + BitVec.ofNat 64 pathBytes.length + 1#64)
            (4095 - pathBytes.length) ∗ ptsToUninit (rb.sp - 84#64) 4 ∗ writeFileSavedFrame rb ∗ fdCredit 1 ∗
          fsEntries .full entries ∗ ptsTo pathPtr dqPath pathBytes ∗ ptsTo bytesPtr dqBytes bytes)
        (by rw [hcpath_nul]; dsimp only [writeFileSavedFrame]; sep_cancel) ?_
      rw [hrbOpen]; clear hrbOpen rbOpen
      have hopen := musl_open_wronly_creat_trunc_in_runtime_ctx (onExit := onExit)
        ((rb.sp - 4192#64) + 12#64) .full entries pathBytes hpl.runtime hrt
      have hpure_open : ((rb.sp - 4192#64) + 12#64) = ((rb.sp - 4192#64) + 12#64) ∧
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 577#64) &&& 0xffffffff0000ffff#64 |||
             BitVec.shiftLeft 8#64 16 &&& 0xffff0000#64)) &&& ~~~AtomSep.OPEN_AUX_MASK =
            AtomSep.OPEN_WRONLY_CREAT_TRUNC_BASE ∧
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 438#64))) &&&
            O_CREAT_OWNER_RW_MASK = O_CREAT_OWNER_RW_MASK ∧
          0#8 ∉ pathBytes ∧ pathBytes.length < PATH_MAX ∧
          ValidRelFilePath (cStringOfBytes pathBytes) ∧
          entries (normalizePath (cStringOfBytes pathBytes)) ≠ some .dir ∧
          ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none := by
        refine ⟨rfl, by decide, by decide, hnnul, ?_, hvalid, hnodir, hanc⟩
        dsimp [PATH_MAX]; exact hlen
      sym_call hopen; sym_open_inv as ⟨fd⟩
      rcases hr_cs with ⟨h26E, h27E, v8E, v9E, v10E, v11E, v12E, v13E, v14E, v15E⟩
      have hcs_open : WriteFileUntouchedCs rb rb_ret :=
        ⟨hcs.x26_eq.trans h26E, hcs.x27_eq.trans h27E,
         hcs.d8_eq.trans v8E, hcs.d9_eq.trans v9E, hcs.d10_eq.trans v10E, hcs.d11_eq.trans v11E,
         hcs.d12_eq.trans v12E, hcs.d13_eq.trans v13E, hcs.d14_eq.trans v14E, hcs.d15_eq.trans v15E⟩
      apply Reaches.assert_pure
        (φ := 3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ rb_ret.x0 = BitVec.ofNat 64 fd) (by sep_frame)
      rintro ⟨hfd_ge, hfd_lt, hx0_fd⟩
      have ⟨_, hfd_ze, hfd_b31⟩ := fd_slt_zero_false hfd_lt
      sym_branch hbr_fd_ok
      · sym_steps 3; refine reaches_inspect_regs fun rbLoop0 hrbLoop0 => ?_
        have hcpath_uninit : ptsToUninit ((rb.sp - 4192#64) + 12#64) 4096 =
            (ptsToUninit ((rb.sp - 4192#64) + 12#64) (pathBytes.length + 1) ∗
             ptsToUninit (((rb.sp - 4192#64) + 12#64) + BitVec.ofNat 64 pathBytes.length + 1#64)
               (4095 - pathBytes.length)) := by
          have ha : ((rb.sp - 4192#64) + 12#64) + BitVec.ofNat 64 (pathBytes.length + 1) =
              ((rb.sp - 4192#64) + 12#64) + BitVec.ofNat 64 pathBytes.length + 1#64 := by bv_omega
          rw [show (4096 : Nat) = (pathBytes.length + 1) + (4095 - pathBytes.length) from by omega,
              AtomSep.ptsToUninit_add (by omega), ha]
        refine Reaches.bupd_left
          (Q := ctx ∗ regsOwn rbLoop0 ∗ StackBelow (rb.sp - 4192#64) 112 ∗
            ptsToUninit (rb.sp - 4192#64) 12 ∗ ptsToUninit ((rb.sp - 4192#64) + 12#64) 4096 ∗
            ptsToUninit (rb.sp - 84#64) 4 ∗ writeFileSavedFrame rb ∗ fdOwn (BitVec.ofNat 64 fd) .full
              { path := cStringOfBytes pathBytes, accMode := .wronly, append := false,
                cloexec := _, offset := 0 } ∗
            fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes pathBytes))
              (some (.file (bytes.take 0)))) ∗ ptsTo pathPtr dqPath pathBytes ∗ ptsTo bytesPtr dqBytes bytes)
          (by simp only [List.take]; rw [hcpath_uninit]; dsimp only [writeFileSavedFrame]; sep_frame) ?_
        exact write_file_loop hpl hctx pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes
          fd _ rb hsp hsp_bound hfd_ge hfd_lt hvalid hfsmax hbbnd bytes.length 0 rbLoop0
          (by omega) (by omega) (by rw [hrbLoop0]) (by rw [hrbLoop0]) (by rw [hrbLoop0])
          (by rw [hrbLoop0]; dsimp only; simp only [ze32_zero_orr, hx0_fd, hfd_ze])
          (by rw [hrbLoop0]) (by rw [hrbLoop0]; dsimp only; decide)
          (by rw [hrbLoop0]; exact ⟨h26E, h27E, hcs_open.2.2.1, hcs_open.2.2.2.1,
            hcs_open.2.2.2.2.1, hcs_open.2.2.2.2.2.1, hcs_open.2.2.2.2.2.2.1,
            hcs_open.2.2.2.2.2.2.2.1, hcs_open.2.2.2.2.2.2.2.2.1, hcs_open.2.2.2.2.2.2.2.2.2⟩)
      · exfalso; rw [hx0_fd, hfd_b31] at hbr_fd_ok; exact Bool.noConfusion hbr_fd_ok
  · exfalso
    simp only [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pathBytes.length < 2 ^ 64)] at hbr_le
    change ¬ pathBytes.length ≤ 4095 at hbr_le; omega
/-- Symbol-addressed valid-path `libsignal_cli_io::write_file` contract (`0-sorry`). -/
theorem write_file_ok_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (pathPtr bytesPtr : BitVec 64) (dqPath dqBytes : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes bytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr writeFileSym) ctx
      (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes) := by
  rw [hpl.sym_write_file]
  exact write_file_ok_atom_ok pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes hpl hctx
/-- `libsignal_cli_io::write_file` satisfies `writeFileTooLongSpec` (`4096 ≤ pathLen`, `0-sorry`). -/
theorem write_file_too_long_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ioWriteFileAtom.id) ctx writeFileTooLongSpec := by
  have _ := hpl
  have hcode : ctx ⊢ CodeAtomLoaded ioWriteFileAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [writeFileTooLongSpec]
  apply Reaches.assert_pure (φ := 4096 ≤ rb.x1.toNat) (by sep_frame)
  intro hge
  sym_steps 1; sym_branch hbr
  · exfalso; simp only [decide_eq_true_eq, BitVec.le_def] at hbr
    change rb.x1.toNat ≤ 4095 at hbr; omega
  · sym_steps 1; sym_ret
/-- Symbol-addressed `writeFileTooLongSpec` contract (`0-sorry`). -/
theorem write_file_too_long_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr writeFileSym) ctx writeFileTooLongSpec := by
  rw [hpl.sym_write_file]
  exact write_file_too_long_atom_ok hpl hctx
private theorem write_file_nul_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hcode : ctx ⊢ CodeAtomLoaded ioWriteFileAtom pl)
    (pathPtr : BitVec 64) (dqPath : Dfrac) (rb : MachineRegs)
    (hsp_align : rb.sp.toNat % 16 = 0) (hsp_bound : 4192 ≤ rb.sp.toNat) :
    ∀ (rem pre : List (BitVec 8)) (rbL : MachineRegs),
      0#8 ∈ rem → pre.length + rem.length < 4096 →
      pathPtr.toNat + (pre.length + rem.length) ≤ 2 ^ 64 →
      rbL.sp = rb.sp - 4192#64 → rbL.x0 = pathPtr + BitVec.ofNat 64 pre.length →
      rbL.x8 = rb.sp - 84#64 → rbL.x9 = (rb.sp - 4192#64) + BitVec.ofNat 64 (12 + pre.length) →
      rbL.x11 = BitVec.ofNat 64 rem.length → WriteFileUntouchedCs rb rbL →
      Reaches onExit (pl.atomAddr ioWriteFileAtom.id + 76#64)
        (ctx ∗ regsOwn rbL ∗ StackBelow (rb.sp - 4192#64) 0 ∗
          ptsToUninit (rb.sp - 4192#64) 12 ∗ ptsTo ((rb.sp - 4192#64) + 12#64) .full pre ∗
          ptsToUninit ((rb.sp - 4192#64) + BitVec.ofNat 64 (12 + pre.length)) (4096 - pre.length) ∗
          ptsToUninit (rb.sp - 84#64) 4 ∗ writeFileSavedFrame rb ∗
          ptsTo pathPtr dqPath pre ∗ ptsTo (pathPtr + BitVec.ofNat 64 pre.length) dqPath rem)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ AtomSep.sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 4192 ∗
            (⌜rb'.x0 = 1#64⌝ ∗ ptsTo pathPtr dqPath (pre ++ rem))) := by
  have hsp_sub_al : (rb.sp - 4192#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb.sp.toNat - 4192) % 16 = 0; omega
  intro rem
  induction rem with
  | nil => intro _ _ hmem; exact nomatch hmem
  | cons b tail ih =>
    intro pre rbL hmem hlen hbnd hspL hx0 hx8 hx9 hx11 hcsL
    simp only [List.length_cons] at hlen hbnd hx11
    have hsplit_src := AtomSep.ptsTo_append (addr := pathPtr + BitVec.ofNat 64 pre.length)
      (dq := dqPath) (bs1 := [b]) (bs2 := tail) (by simp; omega)
    simp only [List.length_singleton] at hsplit_src
    rw [show b :: tail = [b] ++ tail from rfl, hsplit_src]
    have hrbL_eq : rbL = { rbL with
        sp := rb.sp - 4192#64, x0 := pathPtr + BitVec.ofNat 64 pre.length,
        x8 := rb.sp - 84#64, x9 := (rb.sp - 4192#64) + BitVec.ofNat 64 (12 + pre.length),
        x11 := BitVec.ofNat 64 (tail.length + 1) } := by
      cases rbL; dsimp only at hspL hx0 hx8 hx9 hx11; subst hspL hx0 hx8 hx9 hx11; rfl
    rw [show regsOwn rbL = regsOwn _ from congrArg regsOwn hrbL_eq]; clear hrbL_eq
    dsimp only [writeFileSavedFrame]; sym_steps 3
    sym_branch hbr_nul
    · have h12 : (rb.sp - 4192#64) + 12#64 + BitVec.ofNat 64 pre.length =
          (rb.sp - 4192#64) + BitVec.ofNat 64 (12 + pre.length) := by
        rw [BitVec.add_assoc, show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl,
            bv_add_nat64 (by omega)]
      have hcpath_split : ptsToUninit ((rb.sp - 4192#64) + 12#64) 4096 =
          (ptsToUninit ((rb.sp - 4192#64) + 12#64) pre.length ∗
           ptsToUninit ((rb.sp - 4192#64) + BitVec.ofNat 64 (12 + pre.length))
             (4096 - pre.length)) := by
        rw [← h12, ← AtomSep.ptsToUninit_add (by omega)]; congr 1; omega
      have hb_trunc : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
        apply BitVec.eq_of_toNat_eq; simp
      have h4_split : ptsToUninit (rb.sp - 84#64) 4 =
          (ptsToUninit (rb.sp - 84#64) 1 ∗ ptsToUninit ((rb.sp - 84#64) + 1#64) 3) :=
        AtomSep.ptsToUninit_add (m := 1) (n := 3) (by decide)
      refine reaches_inspect_regs fun rbMid hrbMid => ?_
      refine Reaches.bupd_left
        (Q := ctx ∗ regsOwn rbMid ∗ StackBelow (rb.sp - 4192#64) 0 ∗
          ptsToUninit (rb.sp - 4192#64) 12 ∗ ptsToUninit ((rb.sp - 4192#64) + 12#64) 4096 ∗
          ptsToUninit (rb.sp - 84#64) 4 ∗ writeFileSavedFrame rb ∗ ptsTo pathPtr dqPath pre ∗
          ptsTo (pathPtr + BitVec.ofNat 64 pre.length) dqPath [b] ∗
          ptsTo (pathPtr + BitVec.ofNat 64 pre.length + 1#64) dqPath tail)
        (by simp only [hb_trunc]; rw [hcpath_split, h4_split]; dsimp only [writeFileSavedFrame]; sep_frame) ?_
      rw [hrbMid]; dsimp only [writeFileSavedFrame]; sym_steps 9; sym_stack_free
      have hmerge1 := AtomSep.ptsTo_append (addr := pathPtr + BitVec.ofNat 64 pre.length)
        (dq := dqPath) (bs1 := [b]) (bs2 := tail) (by simp; omega)
      simp only [List.length_singleton] at hmerge1
      have hmerge0 := AtomSep.ptsTo_append (addr := pathPtr) (dq := dqPath)
        (bs1 := pre) (bs2 := [b] ++ tail) (by simp; omega)
      rw [← hmerge1, ← hmerge0]
      rcases hcsL with ⟨hx26, hx27, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
      sym_ret
    · have hb_ne : b ≠ 0#8 := by rintro rfl; simp at hbr_nul
      have hmem_tail : 0#8 ∈ tail := (List.mem_cons.mp hmem).resolve_left (Ne.symm hb_ne)
      have htail_pos : 1 ≤ tail.length := by
        cases tail with | nil => exact nomatch hmem_tail | cons _ _ => simp
      rw [show 4096 - pre.length = 1 + (4095 - pre.length) from by omega,
          AtomSep.ptsToUninit_add (by omega)]
      sym_steps 2; sym_branch hbr_more
      · have hsub1 : BitVec.ofNat 64 (tail.length + 1) - 1#64 = BitVec.ofNat 64 tail.length := by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
              bv_sub_of_le64 (by omega) (by omega), Nat.add_sub_cancel]
        have hb_trunc : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
          apply BitVec.eq_of_toNat_eq; simp
        have hmerge_src := AtomSep.ptsTo_append (addr := pathPtr) (dq := dqPath)
          (bs1 := pre) (bs2 := [b]) (by simp; omega)
        have hmerge_dst := AtomSep.ptsTo_append (addr := (rb.sp - 4192#64) + 12#64) (dq := .full)
          (bs1 := pre) (bs2 := [b]) (by simp; omega)
        have h12_eq : (rb.sp - 4192#64) + 12#64 + BitVec.ofNat 64 pre.length =
            (rb.sp - 4192#64) + BitVec.ofNat 64 (12 + pre.length) := by
          rw [BitVec.add_assoc, show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl,
              bv_add_nat64 (by omega)]
        rw [h12_eq] at hmerge_dst
        refine reaches_inspect_regs fun rbNext hrbNext => ?_
        rw [show pre ++ ([b] ++ tail) = (pre ++ [b]) ++ tail from by simp]
        have h4_split : ptsToUninit (rb.sp - 84#64) 4 =
            (ptsToUninit (rb.sp - 84#64) 1 ∗ ptsToUninit ((rb.sp - 84#64) + 1#64) 3) :=
          AtomSep.ptsToUninit_add (m := 1) (n := 3) (by decide)
        have hadd_src : pathPtr + BitVec.ofNat 64 pre.length + 1#64 =
            pathPtr + BitVec.ofNat 64 (pre.length + 1) := by bv_omega
        have hadd_dst : (rb.sp - 4192#64) + BitVec.ofNat 64 (12 + pre.length) + 1#64 =
            (rb.sp - 4192#64) + BitVec.ofNat 64 (12 + (pre.length + 1)) := by bv_omega
        refine Reaches.bupd_left
          (Q := ctx ∗ regsOwn rbNext ∗ StackBelow (rb.sp - 4192#64) 0 ∗ ptsToUninit (rb.sp - 4192#64) 12 ∗
            ptsTo ((rb.sp - 4192#64) + 12#64) .full (pre ++ [b]) ∗
            ptsToUninit ((rb.sp - 4192#64) + BitVec.ofNat 64 (12 + (pre.length + 1)))
              (4096 - (pre.length + 1)) ∗ ptsToUninit (rb.sp - 84#64) 4 ∗ writeFileSavedFrame rb ∗
            ptsTo pathPtr dqPath (pre ++ [b]) ∗ ptsTo (pathPtr + BitVec.ofNat 64 (pre.length + 1)) dqPath tail)
          (by
            simp only [hb_trunc, show 4096 - (pre.length + 1) = 4095 - pre.length from by omega]
            rw [hmerge_src, hmerge_dst, h4_split, ← hadd_src, ← hadd_dst]
            dsimp only [writeFileSavedFrame]; sep_frame) ?_
        have hplen : (pre ++ [b]).length = pre.length + 1 := by simp
        rw [← hplen]
        exact ih (pre ++ [b]) rbNext hmem_tail (by rw [hplen]; omega) (by rw [hplen]; omega)
          (by rw [hrbNext]) (by rw [hrbNext]; dsimp only; rw [hplen])
          (by rw [hrbNext]) (by rw [hrbNext]; dsimp only; rw [hplen]; bv_omega)
          (by rw [hrbNext]; dsimp only; exact hsub1) (by rw [hrbNext]; exact hcsL)
      · exfalso
        simp only [bne_eq_false_iff_eq] at hbr_more
        have hz := congrArg BitVec.toNat hbr_more
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tail.length + 1 < 2 ^ 64)] at hz
        change tail.length + 1 = 1 at hz; omega
/-- Interior-NUL `libsignal_cli_io::write_file` contract (`0-sorry`). -/
theorem write_file_nul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (pathPtr : BitVec 64) (dqPath : Dfrac) (pathBytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ioWriteFileAtom.id) ctx
      (writeFileNulSpec pathPtr dqPath pathBytes) := by
  have _ := hpl
  have hcode : ctx ⊢ CodeAtomLoaded ioWriteFileAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [writeFileNulSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hlen, hnul, hbnd⟩ => ?_
  have hpos : 1 ≤ pathBytes.length := by
    cases pathBytes with | nil => exact nomatch hnul | cons _ _ => simp
  apply Reaches.assert_pure (φ := 4192 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp_bound
  have hrb_eq : rb = { rb with x0 := pathPtr, x1 := BitVec.ofNat 64 pathBytes.length } := by
    cases rb; dsimp only at hx0 hx1; subst hx0 hx1; rfl
  rw [show regsOwn rb = regsOwn _ from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 1; sym_branch hbr_le
  · sym_stack_alloc 4192; sym_steps 10
    sym_branch hbr_cbz
    · exfalso; simp only [beq_iff_eq] at hbr_cbz
      have hz := congrArg BitVec.toNat hbr_cbz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pathBytes.length < 2 ^ 64)] at hz
      change pathBytes.length = 0 at hz; omega
    · sym_steps 4
      refine reaches_inspect_regs fun rb0 hrb0 => ?_
      have hs16 : ptsToUninit (rb.sp - 4192#64) 16 =
          (ptsToUninit (rb.sp - 4192#64) 12 ∗ ptsToUninit ((rb.sp - 4192#64) + 12#64) 4) :=
        AtomSep.ptsToUninit_add (m := 12) (n := 4) (by decide)
      have hs4088 : ptsToUninit ((rb.sp - 4192#64) + 24#64) 4088 =
          (ptsToUninit (rb.sp - 4168#64) 4084 ∗ ptsToUninit (rb.sp - 84#64) 4) := by
        have h0 : (rb.sp - 4192#64) + 24#64 = rb.sp - 4168#64 := by bv_omega
        have h1 : (rb.sp - 4168#64) + BitVec.ofNat 64 4084 = rb.sp - 84#64 := by bv_omega
        rw [h0]; simpa [h1] using AtomSep.ptsToUninit_add (addr := rb.sp - 4168#64)
          (m := 4084) (n := 4) (by decide)
      have hs4096 : ptsToUninit ((rb.sp - 4192#64) + 12#64) 4096 =
          (ptsToUninit ((rb.sp - 4192#64) + 12#64) 4 ∗
           ptsToUninit (rb.sp - 80#64 - 4096#64) 8 ∗ ptsToUninit (rb.sp - 4168#64) 4084) := by
        have h1 : ((rb.sp - 4192#64) + 12#64) + BitVec.ofNat 64 4 = rb.sp - 80#64 - 4096#64 := by
          bv_omega
        have h2 : (rb.sp - 80#64 - 4096#64) + BitVec.ofNat 64 8 = rb.sp - 4168#64 := by bv_omega
        rw [AtomSep.ptsToUninit_add (m := 4) (n := 4092) (by decide), h1,
            AtomSep.ptsToUninit_add (m := 8) (n := 4084) (by decide), h2, ← AtomSep.sepConj_assoc]
      have hf1 : (rb.sp - 4192#64) + 4128#64 = (rb.sp - 80#64) + 16#64 := by bv_omega
      have hf2 : (rb.sp - 80#64) + 16#64 + 16#64 = (rb.sp - 80#64) + 32#64 := by bv_omega
      have hf3 : (rb.sp - 80#64) + 32#64 + 16#64 = (rb.sp - 80#64) + 48#64 := by bv_omega
      have hf4 : (rb.sp - 80#64) + 48#64 + 16#64 = (rb.sp - 80#64) + 64#64 := by bv_omega
      refine Reaches.bupd_left
        (Q := ctx ∗ regsOwn rb0 ∗ StackBelow (rb.sp - 4192#64) 0 ∗
          ptsToUninit (rb.sp - 4192#64) 12 ∗ ptsTo ((rb.sp - 4192#64) + 12#64) .full [] ∗
          ptsToUninit ((rb.sp - 4192#64) + BitVec.ofNat 64 (12 + ([] : List (BitVec 8)).length))
            (4096 - ([] : List (BitVec 8)).length) ∗ ptsToUninit (rb.sp - 84#64) 4 ∗ writeFileSavedFrame rb ∗
          ptsTo pathPtr dqPath [] ∗
          ptsTo (pathPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length) dqPath pathBytes)
        (by
          dsimp only [writeFileSavedFrame]
          simp only [List.length_nil, Nat.add_zero, Nat.sub_zero,
            BitVec.add_zero, AtomSep.ptsTo_nil, hf1, hf2, hf3, hf4]
          rw [hs16, hs4088, hs4096]; sep_frame) ?_
      simpa using write_file_nul_loop hcode pathPtr dqPath rb hsp hsp_bound pathBytes [] rb0
        hnul (by simpa using hlen) (by simpa using hbnd)
        (by rw [hrb0]; dsimp only; bv_omega) (by rw [hrb0]; simp)
        (by rw [hrb0]; dsimp only; bv_omega)
        (by rw [hrb0]; dsimp only; simp only [List.length_nil, Nat.add_zero]; bv_omega)
        (by rw [hrb0]) (by rw [hrb0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exfalso
    simp only [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pathBytes.length < 2 ^ 64)] at hbr_le
    change ¬ pathBytes.length ≤ 4095 at hbr_le; omega
theorem write_file_nul_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (pathPtr : BitVec 64) (dqPath : Dfrac) (pathBytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr writeFileSym) ctx
      (writeFileNulSpec pathPtr dqPath pathBytes) := by
  rw [hpl.sym_write_file]
  exact write_file_nul_atom_ok pathPtr dqPath pathBytes hpl hctx
end LibsignalBinary.Proofs.Cli.IoWrite
