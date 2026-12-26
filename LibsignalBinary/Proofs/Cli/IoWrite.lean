/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Runtime.FileIo
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5IoWriteFileDecomp

/-! # `libsignal_cli_io::write_file` Proofs (`LibsignalBinary.Proofs.Cli.IoWrite`) — [LibsignalBinary](../../../README.md) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.IoWrite

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded MachineRegs
  ptsTo ptsToUninit fdOwn fdCredit fsTreeOwn stdoutStream stderrStream
  ValidRelFilePath cStringOfBytes spliceFileWrite fsResolveParentTarget? parentDir
  fsTreePathHasMode emp pure_sepConj_elim_left pure_sepConj_intro_left sepExists_elim)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.Runtime.Defs (stdioOpenTok muslOpenWronlyCreatTruncSpec muslCloseSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.FileIo (musl_close_in_runtime_ctx
  musl_open_wronly_creat_trunc_in_runtime_ctx)
open LibsignalBinary.Proofs.Cli.IoBase (ioWriteFileAtom writeFileSym IoPlacement IoLoadedCtx
  muslWriteFileSpec musl_write_file_sym_ok)
open LibsignalBinary.Proofs.Cli.IoDefs (writeFileTree writeFileOkSpec writeFileTooLongSpec
  writeFileNulSpec bv_sub_of_le64 bv_add_nat64 fd_slt_zero_false spliceFileWrite_take_step)
open ProofLib.V4 (SymId Val)
open ProofLib.Core.V5 (MidProg MidFn)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout aapcs64CallConv arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (Arm64ProgLinked Arm64ExtSound arm64ExtSound_empty
  arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_gpr
  fnSpecAt_of_abiCallOk_gpr wpProgOps_call_ext_gpr1)
open GeneratedLean.VDec.CliV5IoWriteFileDecomp (cliIoWriteFile_cc cliIoWriteFile_ccTable
  cliIoWriteFile_hints cliIoWriteFile_l1 cliIoWriteFile_l2 cliIoWriteFile_lowerSoundWith)

/-! ## 1. Pure `FsTree` & BitVec Helpers -/

private theorem updateInode_inodes_self {t : FsTree} {ino : InodeId} {inode : FsInode}
    (h : t.inodes ino = some inode) (f : FsInode → FsInode) :
    (t.updateInode ino f).inodes ino = some (f inode) := by
  simp [FsTree.updateInode, FsTree.setInode, h]

private theorem updateInode_names (t : FsTree) (ino : InodeId) (f : FsInode → FsInode) :
    (t.updateInode ino f).names = t.names := by
  unfold FsTree.updateInode
  cases t.inodes ino <;> rfl

private theorem updateInode_pathOf (t : FsTree) (ino : InodeId) (f : FsInode → FsInode) :
    (t.updateInode ino f).pathOf ino = t.pathOf ino := by
  simp [FsTree.pathOf, updateInode_names]

private theorem updateInode_lookupName (t : FsTree) (ino : InodeId) (f : FsInode → FsInode)
    (p : FsPath) : (t.updateInode ino f).lookupName p = t.lookupName p := by
  simp [FsTree.lookupName, updateInode_names]

private theorem updateInode_idem {t : FsTree} {ino : InodeId} {inode : FsInode}
    (h : t.inodes ino = some inode) (f g : FsInode → FsInode) :
    (t.updateInode ino f).updateInode ino g = t.updateInode ino (g ∘ f) := by
  simp only [FsTree.updateInode, h, FsTree.setInode, beq_self_eq_true, ↓reduceIte,
    Function.comp_apply]
  congr 1
  funext k
  by_cases hk : (k == ino) = true <;> simp [hk]

private theorem writeFileTree_update_file (tree : FsTree) (normPath : FsPath)
    (bs : List (BitVec 8))
    (hino : ∀ i, tree.lookupName normPath = some i → (tree.inodes i).isSome = true) :
    let ino := match tree.lookupName normPath with | some i => i | none => tree.nextIno
    (writeFileTree tree normPath []).updateInode ino
        (fun inode => { inode with content := .file bs }) =
      writeFileTree tree normPath bs := by
  unfold writeFileTree
  cases hlu : tree.lookupName normPath with
  | some i =>
    rcases Option.isSome_iff_exists.mp (hino i hlu) with ⟨inode, hin⟩
    simp only [updateInode_idem hin]
    rfl
  | none =>
    dsimp only [FsTree.updateInode, FsTree.setName, FsTree.allocInode, FsTree.setInode]
    simp only [beq_self_eq_true, ↓reduceIte]
    congr 1
    funext k
    by_cases hk : (k == tree.nextIno) = true <;> simp [hk]

private theorem bit63_zero_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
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
      rw [Nat.testBit_two_pow]
      simp [Ne.symm hi63]
    rw [hm, Bool.and_false]

private theorem bit31_zero_of_lt {fd : Nat} (hfd : fd < FsState.maxOpenFds) :
    BitVec.ofNat 64 fd &&& 2147483648#64 = 0#64 := by
  have hmax : FsState.maxOpenFds = 1024 := rfl
  have hlt : fd < 2 ^ 31 := by omega
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases hi31 : i = 31
  · subst hi31
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : fd < 2 ^ 64), Nat.testBit_lt_two_pow hlt, Bool.false_and]
  · have hm : (2147483648#64 : BitVec 64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 31) i = false
      rw [Nat.testBit_two_pow]
      simp [Ne.symm hi31]
    rw [hm, Bool.and_false]

private theorem entails_pure_left_pair {φ : Prop} {A B Q : SepProp} (h : φ → (A ∗ B) ⊢ Q) :
    ((⌜φ⌝ ∗ A) ∗ B) ⊢ Q :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private theorem bupd_ptsTo_uninit_frame {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} :
    (ptsTo a .full bs ∗ F) ⊢ |==> (ptsToUninit a bs.length ∗ F) :=
  Entails.trans (AtomSep.sepConj_mono_left F (AtomSep.ptsTo_uninit_of_full a bs))
    (AtomSep.bupd_frame_r _ F)

/-! ## 2. ProofLib V5 Linking Helpers for `ioWriteFileAtom` -/

private abbrev wfSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "open"
  | 1 => pl.symAddr "__errno_location"
  | 2 => pl.symAddr "write"
  | 3 => pl.symAddr "close"
  | _ => pl.atomAddr ioWriteFileAtom.id

private abbrev wfRegsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | _ => default

private abbrev wfGprPre (spec : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  spec.pre (wfRegsOfGpr xs)

private abbrev wfGprPost (spec : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  spec.post (wfRegsOfGpr xs) (wfRegsOfGpr rs)

private theorem wf_veneers_loaded {pl : LinkPlacement} {ctx : SepProp} (hpl : IoPlacement pl) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded ioWriteFileAtom pl := by
  refine Entails.trans (by sep_cancel : ctx ⊢ emp) ?_
  refine AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr _ => ?_
  have hrel : r.offset = 128 ∨ r.offset = 136 ∨ r.offset = 208 ∨ r.offset = 220 ∨ r.offset = 264 :=
    (by decide : ∀ r ∈ ioWriteFileAtom.relocs,
      r.offset = 128 ∨ r.offset = 136 ∨ r.offset = 208 ∨ r.offset = 220 ∨ r.offset = 264) r hr
  rcases hrel with h | h | h | h | h <;> rw [h]
  · exact hpl.ven_write_file_open
  · exact hpl.ven_write_file_errno1
  · exact hpl.ven_write_file_write
  · exact hpl.ven_write_file_errno2
  · exact hpl.ven_write_file_close

private theorem resolveTarget_sym_zero (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem wf_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    (maxCallee : Nat) (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl)
    (hSymEq : ext.symAddr = wfSymAddr pl) (hCcEq : ext.callConvs = cliIoWriteFile_ccTable)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hS0 : stackOf 0 ≤ maxCallee) (hS1 : stackOf 1 ≤ maxCallee)
    (hS2 : stackOf 2 ≤ maxCallee) (hS3 : stackOf 3 ≤ maxCallee)
    (hS4 : stackOf 4 = 4192 + maxCallee) :
    Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 4
        { fn := cliIoWriteFile_l2, cc := 0,
          abPred := FrameChunksAbLayout 4192 cliIoWriteFile_hints.chunks })
      ext stackOf .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded ioWriteFileAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hCcEq]; rfl) ?_
  intro envCtx _ _ _ hCalls
  rw [hSymEq, hS4]
  refine cliIoWriteFile_lowerSoundWith onExit pl ctx envCtx maxCallee
    (fun d => stackOf d.sym) hcode (wf_veneers_loaded hpl) ?_ ?_
  · intro d hd
    simp only [cliIoWriteFile_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> dsimp only <;> assumption
  · intro desc calleeCc sig spec hmem hLook hSig hCall
    simp only [cliIoWriteFile_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rw [← hCcEq] at hLook
    rcases hmem with rfl | rfl | rfl | rfl
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      have hFn := hCalls 0 1 calleeCc sig spec hLook hSig hCall
      rw [hSymEq] at hFn; exact ⟨rfl, hFn⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      have hFn := hCalls 1 2 calleeCc sig spec hLook hSig hCall
      rw [hSymEq] at hFn; exact ⟨rfl, hFn⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      have hFn := hCalls 2 1 calleeCc sig spec hLook hSig hCall
      rw [hSymEq] at hFn; exact ⟨rfl, hFn⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      have hFn := hCalls 3 3 calleeCc sig spec hLook hSig hCall
      rw [hSymEq] at hFn; exact ⟨rfl, hFn⟩

private theorem wf_bupd_blk {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {blkId : ProofLib.V4.BlockId} {args : List Val} {Pre Q : SepProp}
    (hPost : ∀ vs, (|==> post vs) ⊢ post vs)
    (hAbs : ProofLib.Core.V5.blockAbsorbsBupd cliIoWriteFile_l2 8 blkId true = true)
    (hUpd : Pre ⊢ |==> Q)
    (hCont : Q ⊢ ProofLib.V4.wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
      .erased ext {} cliIoWriteFile_l2 ab post tailPost (fun o _ => onExit o) blkId args) :
    Pre ⊢ ProofLib.V4.wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
      .erased ext {} cliIoWriteFile_l2 ab post tailPost (fun o _ => onExit o) blkId args :=
  Entails.trans hUpd (Entails.trans (AtomSep.bupd_mono hCont)
    (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch) (P := P) (fuel := 8)
      (fun _ vs => hPost vs) hAbs))

/-! ## 3. Shared V5 Byte-Copy & NUL-Scan Loop (Blocks 4–5) -/

/-- Shared V5 scan-and-copy loop over `rem` at Block 4:
copies non-NUL bytes from `pathPtr` into `ab 0 + 12#64`, branching to Block 9 on `0#8`
or Block 6 on completion. The scratch/buffer state is wrapped in `|==>` so callers can
forget prior writes before the `store .w8` op in Block 4. -/
private theorem wf_scan_loop {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {rest : SepProp}
    (hPost : ∀ vs, (|==> post vs) ⊢ post vs)
    (pathPtr bytesPtr : BitVec 64) (dqPath : Dfrac) (totalLen bytesLen : Nat)
    (hTot : totalLen < 4096) :
    ∀ (rem pre : List (BitVec 8)),
      rem ≠ [] → pre.length + rem.length = totalLen →
      (0#8 ∉ rem →
        (ptsTo (ab 0 + 12#64) .full (pre ++ rem) ∗
          ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 totalLen) (4096 - totalLen) ∗
          ptsToUninit (ab 0 + 4108#64) 1 ∗
          ptsTo pathPtr dqPath (pre ++ rem) ∗ rest) ⊢
        ProofLib.V4.wpBlockTerm
          (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
          .erased ext {} cliIoWriteFile_l2 ab post tailPost (fun o _ => onExit o) 6
          [.int .w64 (BitVec.ofNat 64 totalLen),
           .int .w64 (BitVec.ofNat 64 bytesLen),
           .int .w64 bytesPtr]) →
      (0#8 ∈ rem →
        (ptsToUninit (ab 0 + 12#64) 4096 ∗
          ptsToUninit (ab 0 + 4108#64) 1 ∗
          ptsTo pathPtr dqPath (pre ++ rem) ∗ rest) ⊢
        ProofLib.V4.wpBlockTerm
          (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
          .erased ext {} cliIoWriteFile_l2 ab post tailPost (fun o _ => onExit o) 9 []) →
      (ptsTo (pathPtr + BitVec.ofNat 64 pre.length) dqPath rem ∗
        |==> (ptsTo (ab 0 + 12#64) .full pre ∗
          ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pre.length) (4096 - pre.length) ∗
          ptsToUninit (ab 0 + 4108#64) 1 ∗
          ptsTo pathPtr dqPath pre ∗ rest)) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o))
        .erased ext {} cliIoWriteFile_l2 ab post tailPost (fun o _ => onExit o) 4
        [.int .w64 (pathPtr + BitVec.ofNat 64 pre.length),
         .int .w64 (BitVec.ofNat 64 totalLen),
         .int .w64 (BitVec.ofNat 64 bytesLen),
         .int .w64 bytesPtr,
         .int .w64 (ab 0 + 4108#64),
         .int .w64 (ab 0 + 12#64 + BitVec.ofNat 64 pre.length),
         .int .w64 (BitVec.ofNat 64 rem.length)] := by
  intro rem
  induction rem with
  | nil => intro _ hne; exact absurd rfl hne
  | cons b tail ih =>
    intro pre _ hlen hkOk hkNul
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
    have hmerge_full : (ptsTo pathPtr dqPath pre ∗
        ptsTo (pathPtr + BitVec.ofNat 64 pre.length) dqPath [b] ∗
        ptsTo (pathPtr + BitVec.ofNat 64 pre.length + 1#64) dqPath tail) =
        ptsTo pathPtr dqPath (pre ++ (b :: tail)) := by
      rw [← hsplit_src]
      exact (AtomSep.ptsTo_append (addr := pathPtr) (dq := dqPath) (bs1 := pre) (bs2 := b :: tail)
        (by simp; omega)).symm
    have hsrc_next : pathPtr + BitVec.ofNat 64 pre.length + 1#64 =
        pathPtr + BitVec.ofNat 64 (pre ++ [b]).length := by
      simp only [List.length_append, List.length_singleton]
      rw [BitVec.add_assoc]; congr 1; bv_omega
    have hdst_next : ab 0 + 12#64 + BitVec.ofNat 64 pre.length + 1#64 =
        ab 0 + 12#64 + BitVec.ofNat 64 (pre ++ [b]).length := by
      simp only [List.length_append, List.length_singleton]
      rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [hsplit_src]
    prog_enter; prog_steps 2
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (pathPtr + BitVec.ofNat 64 pre.length) dqPath [b] ∗
        ptsTo (pathPtr + BitVec.ofNat 64 pre.length + 1#64) dqPath tail) ∗
      |==> (ptsTo (ab 0 + 12#64) .full pre ∗
        ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pre.length) (4096 - pre.length) ∗
        ptsToUninit (ab 0 + 4108#64) 1 ∗
        ptsTo pathPtr dqPath pre ∗ rest)) ?_
    refine Entails.trans (AtomSep.bupd_frame_l _ _) ?_
    refine Entails.trans (AtomSep.bupd_mono ?_)
      (ProofLib.Arm64.V5.instElimBupdArm64WpOpsStore P ext {} ab (fun o _ => onExit o) ..).elim_bupd
    prog_steps_block
    by_cases hb0 : b = 0#8
    · subst hb0
      prog_branch_true by decide
      have hbuf_uninit :
          (ptsTo (ab 0 + 12#64) .full pre ∗
            ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pre.length) (4096 - pre.length)) ⊢
          |==> ptsToUninit (ab 0 + 12#64) 4096 := by
        refine Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.ptsTo_uninit_of_full _ pre)) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
        refine AtomSep.bupd_mono ?_
        have hjoin := AtomSep.ptsToUninit_add (addr := ab 0 + 12#64) (m := pre.length)
          (n := 4096 - pre.length) (by omega)
        rw [show pre.length + (4096 - pre.length) = 4096 by omega] at hjoin
        rw [hjoin]; exact Entails.rfl
      refine wf_bupd_blk hPost (by decide) ?_ (hkNul (List.mem_cons_self ..))
      refine Entails.trans (by
        rw [← hmerge_full]; sep_perm : _ ⊢
        (ptsTo (ab 0 + 12#64) .full pre ∗
          ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pre.length) (4096 - pre.length)) ∗
        ptsTo (ab 0 + 4108#64) .full [0#8] ∗
        (ptsTo pathPtr dqPath (pre ++ 0#8 :: tail) ∗ rest)) ?_
      refine Entails.trans (AtomSep.sepConj_mono hbuf_uninit
        (AtomSep.sepConj_mono (AtomSep.ptsTo_uninit_of_full (ab 0 + 4108#64) [0#8])
          (AtomSep.bupd_intro _))) ?_
      refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _)) ?_
      refine Entails.trans (AtomSep.bupd_sepConj _ _) ?_
      exact AtomSep.bupd_mono (by simp only [List.length_singleton]; sep_perm)
    · have hb_ne : (BitVec.zeroExtend 32 b == 0#32) = false := by
        rw [beq_eq_false_iff_ne]
        intro h; apply hb0
        apply BitVec.eq_of_toNat_eq
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := b.isLt; omega)] at ht
        exact ht
      prog_branch_false by simp [hb_ne]
      have hdst_split : ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pre.length) (4096 - pre.length) =
          (ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pre.length) 1 ∗
           ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pre.length + 1#64) (4095 - pre.length)) := by
        rw [show 4096 - pre.length = 1 + (4095 - pre.length) by omega]
        exact AtomSep.ptsToUninit_add (by omega)
      refine Entails.trans (by rw [hdst_split]; sep_perm : _ ⊢
        ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pre.length) 1 ∗
        ptsTo (ab 0 + 4108#64) .full [b] ∗
        ptsTo (ab 0 + 12#64) .full pre ∗
        ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pre.length + 1#64) (4095 - pre.length) ∗
        ptsTo pathPtr dqPath pre ∗
        ptsTo (pathPtr + BitVec.ofNat 64 pre.length) dqPath [b] ∗
        ptsTo (pathPtr + BitVec.ofNat 64 pre.length + 1#64) dqPath tail ∗ rest) ?_
      prog_enter; prog_steps_block
      have hmerge_dst : (ptsTo (ab 0 + 12#64) .full pre ∗
          ptsTo (ab 0 + 12#64 + BitVec.ofNat 64 pre.length) .full [b]) =
          ptsTo (ab 0 + 12#64) .full (pre ++ [b]) :=
        (AtomSep.ptsTo_append (addr := ab 0 + 12#64) (dq := .full) (bs1 := pre) (bs2 := [b])
          (by simp; omega)).symm
      cases tail with
      | nil =>
        have htot_eq : pre.length + 1 = totalLen := by simpa using hlen_cons
        prog_branch_false by simp only [List.length_singleton]; decide
        have hnb : 0#8 ∉ ([b] : List (BitVec 8)) := fun h => hb0 (List.mem_singleton.mp h).symm
        refine wf_bupd_blk hPost (by decide) ?_ (hkOk hnb)
        refine Entails.trans (by
          simp only [ProofLib.V4.Val.encodeLE, AtomSep.ptsTo_nil,
            show 4095 - pre.length = 4096 - totalLen by omega, hdst_next]
          rw [show (pre ++ [b]).length = totalLen by simp [htot_eq]]
          rw [← hmerge_dst, ← hmerge_src]
          sep_perm : _ ⊢
          ptsTo (ab 0 + 4108#64) .full [b] ∗
          (ptsTo (ab 0 + 12#64) .full (pre ++ [b]) ∗
            ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 totalLen) (4096 - totalLen) ∗
            ptsTo pathPtr dqPath (pre ++ [b]) ∗ rest)) ?_
        refine Entails.trans bupd_ptsTo_uninit_frame ?_
        exact AtomSep.bupd_mono (by simp only [List.length_singleton]; sep_perm)
      | cons b2 tail2 =>
        have hlen_c2 : (b :: b2 :: tail2).length < 2 ^ 64 := by simp at hlen_cons; omega
        have hlen_sub : BitVec.ofNat 64 (b :: b2 :: tail2).length - 1#64 =
            BitVec.ofNat 64 (b2 :: tail2).length := by
          have h1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
          rw [h1, bv_sub_of_le64 hlen_c2 (by simp)]
          simp
        prog_branch_true by
          rw [bne_iff_ne]
          intro h; have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_c2] at ht
          change (b :: b2 :: tail2).length = 1 at ht; simp at ht
        rw [hsrc_next, hdst_next, hlen_sub]
        refine Entails.trans ?_
          (ih (pre ++ [b]) (List.cons_ne_nil b2 tail2) (by simp at hlen_cons ⊢; omega)
            (fun hnt => by
              have hnb : 0#8 ∉ b :: b2 :: tail2 := fun h =>
                (List.mem_cons.mp h).elim (fun e => hb0 e.symm) hnt
              simpa [List.append_assoc] using hkOk hnb)
            (fun hmt => by
              simpa [List.append_assoc] using hkNul (List.mem_cons_of_mem b hmt)))
        refine Entails.trans (by
          simp only [ProofLib.V4.Val.encodeLE,
            show 4095 - pre.length = 4096 - (pre ++ [b]).length by simp]
          rw [← hmerge_dst, ← hmerge_src]
          sep_perm : _ ⊢
          ptsTo (pathPtr + BitVec.ofNat 64 (pre ++ [b]).length) dqPath (b2 :: tail2) ∗
          (ptsTo (ab 0 + 4108#64) .full [b] ∗
            (ptsTo (ab 0 + 12#64) .full (pre ++ [b]) ∗
              ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 (pre ++ [b]).length)
                (4096 - (pre ++ [b]).length) ∗
              ptsTo pathPtr dqPath (pre ++ [b]) ∗ rest))) ?_
        refine AtomSep.sepConj_mono Entails.rfl ?_
        refine Entails.trans bupd_ptsTo_uninit_frame ?_
        exact AtomSep.bupd_mono (by simp only [List.length_singleton]; sep_perm)

/-! ## 4. `write_file` Main Contracts (`writeFileOkSpec`, `writeFileTooLongSpec`, `writeFileNulSpec`) -/

/-- `libsignal_cli_io::write_file` satisfies `writeFileOkSpec` on valid paths (`0-sorry`). -/
theorem write_file_ok_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (pathPtr bytesPtr : BitVec 64) (dqPath dqBytes : Dfrac)
    (tree : FsTree) (pathBytes bytes outBs errBs : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ioWriteFileAtom.id) ctx
      (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs) := by
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  let stackOf : SymId → Nat
    | 0 => 112
    | 1 => 0
    | 2 => 32
    | 3 => 48
    | _ => 4304
  let mkOpenV4 (cpathPtr : BitVec 64) : ProofLib.V4.V4CallSpec SepProp :=
    mkV4GprSpec 1 3 1
      (wfGprPre (muslOpenWronlyCreatTruncSpec cpathPtr .full tree pathBytes outBs errBs))
      (wfGprPost (muslOpenWronlyCreatTruncSpec cpathPtr .full tree pathBytes outBs errBs))
  let mkWriteV4 (fd : BitVec 64) (desc : FdEntry) (curTree : FsTree) (curContent chunk : List (BitVec 8)) :
      ProofLib.V4.V4CallSpec SepProp :=
    mkV4GprSpec 1 3 1
      (wfGprPre (muslWriteFileSpec fd dqBytes desc curTree curContent chunk))
      (wfGprPost (muslWriteFileSpec fd dqBytes desc curTree curContent chunk))
  let mkCloseV4 (fd : BitVec 64) (entry : FdEntry) : ProofLib.V4.V4CallSpec SepProp :=
    mkV4GprSpec 3 1 1 (wfGprPre (muslCloseSpec fd entry)) (wfGprPost (muslCloseSpec fd entry))
  let ext : Arm64EnvCtx :=
    { symAddr := wfSymAddr pl
      callConvs := cliIoWriteFile_ccTable
      calls := fun s cId sp =>
        (s = 0 ∧ cId = 1 ∧ ∃ cpathPtr, sp = mkOpenV4 cpathPtr) ∨
        (s = 2 ∧ cId = 1 ∧ ∃ fd desc curTree curContent chunk, sp = mkWriteV4 fd desc curTree curContent chunk) ∨
        (s = 3 ∧ cId = 3 ∧ ∃ fd entry, sp = mkCloseV4 fd entry)
      callsInd := fun _ _ _ => False }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId cc sig sp hCall hLook hSig
    rcases hCall with ⟨rfl, rfl, cpathPtr, rfl⟩ | ⟨rfl, rfl, fd, desc, curTree, curContent, chunk, rfl⟩ |
      ⟨rfl, rfl, fd, entry, rfl⟩
    · have hcc : cc = aapcs64CallConv 3 1 0 0 false := Option.some.inj hLook.symm
      subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 1 112 .sysv := Option.some.inj hSig.symm
      subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
        (fun _ => by dsimp only [wfGprPre, muslOpenWronlyCreatTruncSpec, wfRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
        (fun _ _ => by dsimp only [wfGprPost, muslOpenWronlyCreatTruncSpec, wfRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
        (musl_open_wronly_creat_trunc_in_runtime_ctx cpathPtr .full tree pathBytes outBs errBs hpl.runtime hrt)
    · have hcc : cc = aapcs64CallConv 3 1 0 0 false := Option.some.inj hLook.symm
      subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 1 32 .sysv := Option.some.inj hSig.symm
      subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
        (fun _ => by dsimp only [wfGprPre, muslWriteFileSpec, wfRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
        (fun _ _ => by dsimp only [wfGprPost, muslWriteFileSpec, wfRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
        (musl_write_file_sym_ok fd dqBytes desc curTree curContent chunk hpl hctx)
    · have hcc : cc = aapcs64CallConv 1 1 0 0 false := Option.some.inj hLook.symm
      subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 1 1 48 .sysv := Option.some.inj hSig.symm
      subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
        (fun _ => by dsimp only [wfGprPre, muslCloseSpec, wfRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
        (fun _ _ => by dsimp only [wfGprPost, muslCloseSpec, wfRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
        (musl_close_in_runtime_ctx fd entry hpl.runtime hrt)
  have hLinked := wf_prog_linked 112 hpl hctx rfl rfl hExt
    (Nat.le_refl _) (by decide) (by decide) (by decide) rfl
  let targetSpec := writeFileOkSpec pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs
  refine abiCallOk_of_wpProgCall_gpr (sym := 4) (ccId := 0) (nArgs := 4) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) (wfGprPre targetSpec) (wfGprPost targetSpec)
    (fun _ => by dsimp only [wfGprPre, targetSpec, writeFileOkSpec, wfRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp only [wfGprPost, targetSpec, writeFileOkSpec, wfRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  refine Entails.trans (by sep_cancel : (ctx ∗ wfGprPre targetSpec [x0, x1, x2, x3]) ⊢
    wfGprPre targetSpec [x0, x1, x2, x3]) ?_
  dsimp only [wfGprPre, wfGprPost, targetSpec, writeFileOkSpec, wfRegsOfGpr]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hlen, hnnul, hpbnd, hbbnd, hfsmax,
    hvalid, hreg, hres, hmode, hino_wf⟩ => ?_
  subst x0 x1 x2 x3
  have hne_path : pathBytes ≠ [] := by rintro rfl; exact Bool.noConfusion hvalid.1
  have hpos_path : 1 ≤ pathBytes.length := by
    cases pathBytes with | nil => exact absurd rfl hne_path | cons _ _ => simp
  have hplen_lt64 : pathBytes.length < 2 ^ 64 := by omega
  have hblen_lt64 : bytes.length < 2 ^ 64 := by
    have : FS_SAFE_MAX_FILESIZE < 2 ^ 64 := by decide
    omega
  prog_inline; intro ab _
  prog_alloca_split (ab 0) into [12, 4, 8, 4084, 1, 3]
  prog_enter; prog_steps_block
  refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun (_hab4112 : (ab 0).toNat + 4112 ≤ 2 ^ 64) => ?_)
  prog_branch_true by
    rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hplen_lt64]
    change pathBytes.length ≤ 4095; omega
  prog_enter; prog_steps_block
  prog_branch_false by
    rw [beq_eq_false_iff_ne]; intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hplen_lt64] at ht
    change pathBytes.length = 0 at ht; omega
  prog_enter; prog_steps_block
  have hbuf_join :
      (ptsToUninit (ab 0 + 12#64) 4 ∗
        ptsTo (ab 0 + 16#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int ProofLib.V4.W.w64 0#64)) ∗
        ptsToUninit (ab 0 + 24#64) 4084) ⊢ |==> ptsToUninit (ab 0 + 12#64) 4096 := by
    refine Entails.trans (AtomSep.sepConj_mono Entails.rfl
      (AtomSep.sepConj_mono (AtomSep.ptsTo_uninit_of_full (ab 0 + 16#64) _) Entails.rfl)) ?_
    refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_frame_r _ _)) ?_
    refine Entails.trans (AtomSep.bupd_frame_l _ _) ?_
    refine AtomSep.bupd_mono ?_
    have h1 := AtomSep.ptsToUninit_add (addr := ab 0 + 12#64) (m := 4) (n := 8) (by decide)
    have h2 := AtomSep.ptsToUninit_add (addr := ab 0 + 12#64) (m := 12) (n := 4084) (by decide)
    have ha1 : (ab 0 + 12#64) + BitVec.ofNat 64 4 = ab 0 + 16#64 := by bv_omega
    have ha2 : (ab 0 + 12#64) + BitVec.ofNat 64 12 = ab 0 + 24#64 := by bv_omega
    rw [ha1] at h1; rw [ha2] at h2
    change ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 4084 ⊢ ptsToUninit (ab 0 + 12#64) 4096
    rw [h2, h1]; sep_perm
  let restScan := ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 4109#64) 3 ∗
    stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
    fsTreeOwn .full tree ∗ ptsTo bytesPtr dqBytes bytes
  have hpath0 : pathPtr = pathPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length := by
    simp [BitVec.add_zero]
  have hab12_0 : ab 0 + 12#64 = ab 0 + 12#64 + BitVec.ofNat 64 ([] : List (BitVec 8)).length := by
    simp [BitVec.add_zero]
  conv => rhs; arg 11; rw [hpath0, hab12_0]
  refine Entails.trans ?_
    (wf_scan_loop (rest := restScan)
      (fun _ => Entails.of_eq (AtomSep.bupd_trans _))
      pathPtr bytesPtr dqPath pathBytes.length bytes.length hlen
      pathBytes [] hne_path (by simp) ?_ (fun hmem => absurd hmem hnnul))
  · refine Entails.trans (by dsimp only [restScan]; rw [← hpath0]; sep_cancel : _ ⊢
      ptsTo (pathPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length) dqPath pathBytes ∗
      ((ptsToUninit (ab 0 + 12#64) 4 ∗
        ptsTo (ab 0 + 16#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int ProofLib.V4.W.w64 0#64)) ∗
        ptsToUninit (ab 0 + 24#64) 4084) ∗
       (ptsToUninit (ab 0 + 4108#64) 1 ∗ restScan))) ?_
    refine AtomSep.sepConj_mono Entails.rfl ?_
    refine Entails.trans (AtomSep.sepConj_mono_left _ hbuf_join) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
    exact AtomSep.bupd_mono (by
      simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero, AtomSep.ptsTo_nil]
      sep_perm)
  intro _
  simp only [List.nil_append]
  have hnul_split : ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pathBytes.length) (4096 - pathBytes.length) =
      (ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pathBytes.length) 1 ∗
       ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length)) := by
    rw [show 4096 - pathBytes.length = 1 + (4095 - pathBytes.length) by omega]
    exact AtomSep.ptsToUninit_add (by omega)
  refine Entails.trans (by rw [hnul_split]; sep_perm : _ ⊢
    ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pathBytes.length) 1 ∗
    ptsTo (ab 0 + 12#64) .full pathBytes ∗
    ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length) ∗
    ptsToUninit (ab 0 + 4108#64) 1 ∗ ptsTo pathPtr dqPath pathBytes ∗ restScan) ?_
  prog_enter; prog_steps_block; prog_enter; prog_steps_block
  have hcpath_nul : (ptsTo (ab 0 + 12#64) .full pathBytes ∗
      ptsTo (ab 0 + 12#64 + BitVec.ofNat 64 pathBytes.length) .full [0#8]) =
      ptsTo (ab 0 + 12#64) .full (pathBytes ++ [0#8]) :=
    (AtomSep.ptsTo_append (addr := ab 0 + 12#64) (dq := .full) (bs1 := pathBytes) (bs2 := [0#8])
      (by simp; omega)).symm
  refine wpProgOps_call_ext_gpr1
    (xs := [ab 0 + 12#64, 0x80241#64, 0o666#64])
    (F := ptsToUninit (ab 0) 12 ∗
      ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length) ∗
      ptsToUninit (ab 0 + 4108#64) 1 ∗ ptsToUninit (ab 0 + 4109#64) 3 ∗
      ptsTo pathPtr dqPath pathBytes ∗ ptsTo bytesPtr dqBytes bytes)
    rfl (Or.inl ⟨rfl, rfl, ab 0 + 12#64, rfl⟩)
    (by simp [ProofLib.V4.envGetList]) rfl
    (by
      dsimp only [wfGprPre, muslOpenWronlyCreatTruncSpec, wfRegsOfGpr, restScan]
      simp only [ProofLib.V4.Val.encodeLE]
      rw [← hcpath_nul]
      sep_cancel
      exact ⟨trivial, by decide, hnnul, hlen, hvalid, hreg,
        by rw [show (!(((0x80241#64 : BitVec 64).truncate 32 &&& O_NOFOLLOW_W32) != 0#32)) = true from by decide]; exact hres,
        hmode⟩)
    ?_
  intro fdBv
  dsimp only [wfGprPost, muslOpenWronlyCreatTruncSpec, wfRegsOfGpr]
  rw [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun fd => ?_
  refine entails_pure_left_pair fun ⟨hfd_ge, hfd_lt, hfd_eq⟩ => ?_
  subst fdBv
  have ⟨hfd_slt, hfd_ze, _⟩ := fd_slt_zero_false hfd_lt
  have hfd_nat : (BitVec.ofNat 64 fd).toNat = fd := by
    have hmax : FsState.maxOpenFds = 1024 := rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  prog_steps_block
  prog_branch_true by simp [bit31_zero_of_lt hfd_lt]
  prog_enter; prog_steps_block
  let normP := normalizePath (cStringOfBytes pathBytes)
  let ino := match tree.lookupName normP with | some i => i | none => tree.nextIno
  let baseTree := writeFileTree tree normP []
  have hmode16 : (0o666#64 : BitVec 64).truncate 16 = 0o666#16 := by decide
  have hino_isSome : ∀ i, tree.lookupName normP = some i → (tree.inodes i).isSome = true :=
    fun i hi => (hino_wf i hi).1
  have hbase_inodes : ∃ inode0, baseTree.inodes ino = some inode0 := by
    dsimp only [baseTree, ino, writeFileTree]
    cases hlu : tree.lookupName normP with
    | some i =>
      rcases Option.isSome_iff_exists.mp (hino_isSome i hlu) with ⟨inode, hin⟩
      exact ⟨{ inode with content := .file [] }, updateInode_inodes_self hin _⟩
    | none =>
      refine ⟨{ mode := (0o666#16 &&& S_IALLUGO) &&& ~~~0o022#16, content := .file [] }, ?_⟩
      simp [FsTree.setName, FsTree.allocInode]
  rcases hbase_inodes with ⟨inode0, hino_some⟩
  have hbase_pathOf : ∀ p, baseTree.pathOf ino = some p → p.isEmpty = false ∧ baseTree.lookupName p = some ino := by
    intro p hp
    dsimp only [baseTree, ino, writeFileTree] at hp ⊢
    cases hlu : tree.lookupName normP with
    | some i =>
      simp only [hlu] at hp ⊢
      rw [updateInode_pathOf] at hp
      rw [updateInode_lookupName]
      exact (hino_wf i hlu).2 p hp
    | none =>
      simp only [hlu] at hp ⊢
      simp only [FsTree.pathOf, FsTree.setName, List.find?_cons, beq_self_eq_true, Option.map_some] at hp
      injection hp with hp_eq
      subst hp_eq
      refine ⟨hvalid.2.2.2.2, ?_⟩
      simp [FsTree.lookupName, FsTree.setName]
  have hbase_eq_take0 : baseTree.updateInode ino (fun inode => { inode with content := .file (bytes.take 0) }) = baseTree := by
    simp only [List.take]
    exact writeFileTree_update_file tree normP [] hino_isSome
  have hbase_eq_bytes : baseTree.updateInode ino (fun inode => { inode with content := .file bytes }) =
      writeFileTree tree normP bytes :=
    writeFileTree_update_file tree normP bytes hino_isSome
  have hclo : (((0x80241#64 : BitVec 64).truncate 32 &&& O_CLOEXEC_W32) != 0#32) = true := by decide
  have hnb : (((0x80241#64 : BitVec 64).truncate 32 &&& O_NONBLOCK_W32) != 0#32) = false := by decide
  rw [hclo, hnb, hmode16]
  have hfd_trunc_ze : BitVec.zeroExtend 64 ((BitVec.ofNat 64 fd).truncate 32) = BitVec.ofNat 64 fd := hfd_ze
  have hfd_sw : BitVec.setWidth 64 (BitVec.ofNat 32 fd) = BitVec.ofNat 64 fd := by
    have hmax : FsState.maxOpenFds = 1024 := rfl
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : fd < 2 ^ 32), Nat.mod_eq_of_lt (by omega : fd < 2 ^ 64)]
  let staticFrame := ptsToUninit (ab 0) 12 ∗
    ptsTo (ab 0 + 12#64) .full (pathBytes ++ [0#8]) ∗
    ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length) ∗
    ptsToUninit (ab 0 + 4108#64) 1 ∗ ptsToUninit (ab 0 + 4109#64) 3 ∗
    stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
    ptsTo pathPtr dqPath pathBytes
  let loopInv (n : Nat) (args : List Val) : SepProp :=
    ∃ₛ written : Nat,
      ⌜written ≤ bytes.length ∧ bytes.length - written ≤ n ∧
        args = [.int .w64 (BitVec.ofNat 64 bytes.length), .int .w64 bytesPtr,
          .int .w64 (BitVec.ofNat 64 fd), .int .w64 (BitVec.ofNat 64 written),
          .int .w64 0x7ffff000#64]⌝ ∗
      fdOwn (BitVec.ofNat 64 fd) .full
        { ino := ino, accMode := .wronly, append := false,
          cloexec := true, nonblock := false, offset := written } ∗
      fsTreeOwn .full (baseTree.updateInode ino (fun inode => { inode with content := .file (bytes.take written) })) ∗
      ptsTo bytesPtr dqBytes bytes ∗ staticFrame
  rw [hfd_trunc_ze]
  refine Entails.trans
    (Q := loopInv bytes.length
      [.int .w64 (BitVec.ofNat 64 bytes.length), .int .w64 bytesPtr,
       .int .w64 (BitVec.ofNat 64 fd), .int .w64 0#64, .int .w64 0x7ffff000#64]) ?_ ?_
  · dsimp only [loopInv, staticFrame]
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ 0)
    rw [hbase_eq_take0]
    dsimp only [baseTree, ino, normP, writeFileTree]
    sep_cancel
    exact ⟨Nat.zero_le _, Nat.le_refl _, rfl⟩
  · refine (Nat.strongRecOn (motive := fun n => ∀ args, loopInv n args ⊢
      ProofLib.V4.wpBlockTerm _ .erased _ _ cliIoWriteFile_l2 ab _ _ _ 11 args) bytes.length ?_) _
    intro n ih args
    dsimp only [loopInv]
    refine sepExists_elim fun written => ?_
    refine pure_sepConj_elim_left fun ⟨hw_le, hfuel, hargs⟩ => ?_
    subst hargs
    have hw64 : written < 2 ^ 64 := Nat.lt_of_le_of_lt hw_le hblen_lt64
    prog_enter; prog_steps_block
    by_cases hw_done : written = bytes.length
    · subst hw_done
      have hule : (BitVec.ofNat 64 bytes.length).ule (BitVec.ofNat 64 bytes.length) = true := by
        simp [BitVec.ule]
      prog_branch_true by simp [hule]
      prog_enter; prog_steps_block
      refine wpProgOps_call_ext_gpr1
        (xs := [BitVec.ofNat 64 fd])
        (F := fsTreeOwn .full (baseTree.updateInode ino (fun inode => { inode with content := .file (bytes.take bytes.length) })) ∗
          ptsTo bytesPtr dqBytes bytes ∗ staticFrame)
        rfl (Or.inr (Or.inr ⟨rfl, rfl, BitVec.ofNat 64 fd,
          { ino := ino, accMode := .wronly, append := false, cloexec := true, nonblock := false, offset := bytes.length }, rfl⟩))
        (by simp [ProofLib.V4.envGetList, hfd_sw]) rfl
        (by
          dsimp only [wfGprPre, muslCloseSpec, wfRegsOfGpr]
          sep_cancel
          exact ⟨hfd_slt, hfd_ze, by rw [hfd_nat]; exact hfd_ge, by rw [hfd_nat]; exact hfd_lt, .inl rfl⟩)
        ?_
      intro _closeRet
      dsimp only [wfGprPost, muslCloseSpec, wfRegsOfGpr]
      refine entails_pure_left_pair fun _ => ?_
      prog_steps_block; prog_enter; prog_steps_block
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, wfGprPost, wfRegsOfGpr, staticFrame]
      rw [List.take_length, hbase_eq_bytes]
      have hcred : (fdCredit (FsState.maxOpenFds - 4) ∗ fdCredit 1) = fdCredit (FsState.maxOpenFds - 3) := by
        rw [show FsState.maxOpenFds - 3 = (FsState.maxOpenFds - 4) + 1 from by decide]
        exact (AtomSep.fdCredit_add _ _).symm
      have hcpath_all :
          (ptsTo (ab 0 + 12#64) .full (pathBytes ++ [0#8]) ∗
            ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length)) ⊢
          |==> ptsToUninit (ab 0 + 12#64) 4096 := by
        refine Entails.trans bupd_ptsTo_uninit_frame (AtomSep.bupd_mono ?_)
        have hjoin := AtomSep.ptsToUninit_add (addr := ab 0 + 12#64) (m := pathBytes.length + 1)
          (n := 4095 - pathBytes.length) (by omega)
        have hlen1 : (pathBytes ++ [0#8]).length = pathBytes.length + 1 := by simp
        have haddr1 : ab 0 + 12#64 + BitVec.ofNat 64 (pathBytes.length + 1) =
            ab 0 + 12#64 + BitVec.ofNat 64 pathBytes.length + 1#64 := by bv_omega
        rw [show pathBytes.length + 1 + (4095 - pathBytes.length) = 4096 by omega, haddr1] at hjoin
        rw [hlen1, hjoin]; exact Entails.rfl
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + 12#64) .full (pathBytes ++ [0#8]) ∗
          ptsToUninit (ab 0 + 12#64 + BitVec.ofNat 64 pathBytes.length + 1#64) (4095 - pathBytes.length)) ∗
        (ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 4108#64) 1 ∗ ptsToUninit (ab 0 + 4109#64) 3 ∗
          stdioOpenTok ∗ (fdCredit (FsState.maxOpenFds - 4) ∗ fdCredit 1) ∗ stdoutStream outBs ∗
          stderrStream errBs ∗ fsTreeOwn .full (writeFileTree tree normP bytes) ∗
          ptsTo pathPtr dqPath pathBytes ∗ ptsTo bytesPtr dqBytes bytes)) ?_
      refine Entails.trans (AtomSep.sepConj_mono_left _ hcpath_all) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
      refine Entails.trans (AtomSep.bupd_mono ?_) (Entails.of_eq (AtomSep.bupd_trans _))
      rw [hcred]
      prog_alloca_reclaim
      dsimp only [normP]; sep_cancel; simp [hule]
    · have hw_lt : written < bytes.length := by omega
      prog_branch_false by
        have hnot_ule : (BitVec.ofNat 64 bytes.length).ule (BitVec.ofNat 64 written) = false := by
          rw [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hblen_lt64, Nat.mod_eq_of_lt hw64]; omega
        simp [hnot_ule]
      let rem := bytes.length - written
      let want := min rem MAX_RW_COUNT
      have hmax_val : MAX_RW_COUNT = 0x7ffff000 := rfl
      have hwant_pos : 1 ≤ want := by dsimp only [want, rem]; omega
      have hwant_le_rem : want ≤ rem := Nat.min_le_left _ _
      have hwant_le_max : want ≤ MAX_RW_COUNT := Nat.min_le_right _ _
      have hwant64 : want < 2 ^ 64 := by omega
      have hrem64 : rem < 2 ^ 64 := by dsimp only [rem]; omega
      have hmax64 : MAX_RW_COUNT < 2 ^ 64 := by decide
      have hwant_bv :
          (if (BitVec.ofNat 64 bytes.length - BitVec.ofNat 64 written).ult 0x7ffff000#64 = true
           then BitVec.ofNat 64 bytes.length - BitVec.ofNat 64 written
           else 0x7ffff000#64) = BitVec.ofNat 64 want := by
        rw [bv_sub_of_le64 hblen_lt64 hw_le]
        change (if (BitVec.ofNat 64 rem).ult (BitVec.ofNat 64 MAX_RW_COUNT) = true
                then BitVec.ofNat 64 rem else BitVec.ofNat 64 MAX_RW_COUNT) = BitVec.ofNat 64 want
        have hlt_iff : ((BitVec.ofNat 64 rem).ult (BitVec.ofNat 64 MAX_RW_COUNT) = true) ↔ rem < MAX_RW_COUNT := by
          rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem64, Nat.mod_eq_of_lt hmax64]
        by_cases hlt : rem < MAX_RW_COUNT
        · simp [hlt_iff.mpr hlt, want, Nat.min_eq_left (Nat.le_of_lt hlt)]
        · simp [show ¬ ((BitVec.ofNat 64 rem).ult (BitVec.ofNat 64 MAX_RW_COUNT) = true) from
            fun h => hlt (hlt_iff.mp h), want, Nat.min_eq_right (Nat.le_of_not_lt hlt)]
      prog_enter; prog_steps_block
      let chunk := (bytes.drop written).take want
      have htl_w : (bytes.take written).length = written := List.length_take_of_le hw_le
      have hchunk_len : chunk.length = want := by
        dsimp only [chunk]; rw [List.length_take, List.length_drop]; omega
      have hbytes_eq :
          bytes = bytes.take written ++ (chunk ++ bytes.drop (written + want)) := by
        dsimp only [chunk]
        rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
      have hsplit1 := AtomSep.ptsTo_append (addr := bytesPtr) (dq := dqBytes)
        (bs1 := bytes.take written) (bs2 := chunk ++ bytes.drop (written + want))
        (by rw [htl_w, List.length_append, hchunk_len, List.length_drop]; omega)
      have hsplit2 := AtomSep.ptsTo_append (addr := bytesPtr + BitVec.ofNat 64 written) (dq := dqBytes)
        (bs1 := chunk) (bs2 := bytes.drop (written + want))
        (by rw [hchunk_len, List.length_drop]; omega)
      rw [htl_w] at hsplit1; rw [hchunk_len] at hsplit2
      have hpts_split :
          ptsTo bytesPtr dqBytes bytes =
            (ptsTo bytesPtr dqBytes (bytes.take written) ∗
             ptsTo (bytesPtr + BitVec.ofNat 64 written) dqBytes chunk ∗
             ptsTo (bytesPtr + BitVec.ofNat 64 written + BitVec.ofNat 64 want) dqBytes
               (bytes.drop (written + want))) :=
        (congrArg (ptsTo bytesPtr dqBytes) hbytes_eq).trans (hsplit1.trans (congrArg _ hsplit2))
      let curTree := baseTree.updateInode ino (fun inode => { inode with content := .file (bytes.take written) })
      let curDesc : FdEntry :=
        { ino := ino, accMode := .wronly, append := false, cloexec := true, nonblock := false, offset := written }
      refine wpProgOps_call_ext_gpr1
        (xs := [BitVec.ofNat 64 fd, bytesPtr + BitVec.ofNat 64 written, BitVec.ofNat 64 want])
        (F := ptsTo bytesPtr dqBytes (bytes.take written) ∗
              ptsTo (bytesPtr + BitVec.ofNat 64 written + BitVec.ofNat 64 want) dqBytes
                (bytes.drop (written + want)) ∗ staticFrame)
        rfl (Or.inr (Or.inl ⟨rfl, rfl, BitVec.ofNat 64 fd, curDesc, curTree, bytes.take written, chunk, rfl⟩))
        (by simp [ProofLib.V4.envGetList, hwant_bv, hfd_sw]) rfl
        (by
          dsimp only [wfGprPre, muslWriteFileSpec, wfRegsOfGpr, curDesc, curTree]
          rw [hpts_split]
          sep_cancel
          refine ⟨hfd_slt, hfd_ze, by rw [hfd_nat]; exact hfd_ge, by rw [hfd_nat]; exact hfd_lt,
            rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [updateInode_inodes_self hino_some]; rfl
          · intro p hp; rw [updateInode_pathOf] at hp; rw [updateInode_lookupName]; exact hbase_pathOf p hp
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64, hchunk_len]
          · rw [hchunk_len]; dsimp only [rem] at hwant_le_rem; omega
          · rw [hchunk_len]; exact hwant_le_max
          · intro hnil; rw [hnil] at hchunk_len; simp at hchunk_len; omega)
        ?_
      intro r0
      dsimp only [wfGprPost, muslWriteFileSpec, wfRegsOfGpr]
      refine entails_pure_left_pair fun hr0 => ?_
      subst r0
      have hwant_ne0 : BitVec.ofNat 64 want ≠ 0#64 := by
        intro h; have hz := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64] at hz; change want = 0 at hz; omega
      have hwant_lt63 : (BitVec.ofNat 64 want).toNat < 2 ^ 63 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64]; omega
      have hwant_bit63 : BitVec.ofNat 64 want &&& 9223372036854775808#64 = 0#64 :=
        bit63_zero_of_lt hwant_lt63
      prog_steps_block
      prog_branch_false by simp [hwant_ne0]
      prog_enter; prog_steps_block
      prog_branch_true by simp [hwant_bit63]
      prog_enter; prog_steps_block
      prog_branch_true by rw [hwant_bv]; simp [BitVec.ule]
      have hadd_ww : BitVec.ofNat 64 want + BitVec.ofNat 64 written = BitVec.ofNat 64 (written + want) := by
        rw [bv_add_nat64 (by omega), Nat.add_comm]
      rw [hadd_ww]
      refine Entails.trans ?_
        (ih (bytes.length - (written + want))
          (by dsimp only [rem] at hwant_le_rem; omega)
          [.int .w64 (BitVec.ofNat 64 bytes.length), .int .w64 bytesPtr,
           .int .w64 (BitVec.ofNat 64 fd), .int .w64 (BitVec.ofNat 64 (written + want)),
           .int .w64 0x7ffff000#64])
      dsimp only [loopInv, curDesc, curTree]
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ (written + want))
      rw [hchunk_len]; dsimp only [chunk]
      simp only [spliceFileWrite_take_step bytes hw_le, updateInode_idem hino_some]
      rw [hpts_split]
      sep_cancel
      exact ⟨by dsimp only [rem] at hwant_le_rem; omega, Nat.le_refl _, trivial⟩

/-- Symbol-addressed valid-path `libsignal_cli_io::write_file` contract (`0-sorry`). -/
theorem write_file_ok_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (pathPtr bytesPtr : BitVec 64) (dqPath dqBytes : Dfrac)
    (tree : FsTree) (pathBytes bytes outBs errBs : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr writeFileSym) ctx
      (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs) := by
  rw [hpl.sym_write_file]
  exact write_file_ok_atom_ok pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs hpl hctx

/-! ### Early-exit `writeFileTooLongSpec` (`stackNeed := 0`, 2-block `frameSize := 0` V5 certificate) -/

private def wfTooLong_ccTable : ProofLib.V4.CallConvTable ProofLib.Arm64.V4.Arm64Loc :=
  { lookup := fun id => if id == 0 then some cliIoWriteFile_cc else none }

private def wfTooLong_hints : ProofLib.Arm64.V4.Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0x0, insnsLen := 2,
          entryLocs := @ProofLib.V4.L1.LocMap.ofParams ProofLib.Arm64.V4.Arm64Loc
            ProofLib.Arm64.V4.arm64LocDecEq [.x0, .x1, .x2, .x3],
          spOff := 0,
          saved := @ProofLib.V4.L1.PreservedMap.allInReg ProofLib.Arm64.V4.Arm64Loc
            ProofLib.Arm64.V4.arm64LocDecEq .sp cliIoWriteFile_cc,
          retState := .inReg, freeSlots := [], dead := false },
        { off := 0x8, insnsLen := 2,
          entryLocs := [],
          spOff := 0,
          saved := @ProofLib.V4.L1.PreservedMap.allInReg ProofLib.Arm64.V4.Arm64Loc
            ProofLib.Arm64.V4.arm64LocDecEq .sp cliIoWriteFile_cc,
          retState := .inReg, freeSlots := [], dead := false },
        { off := 0x10, insnsLen := 0,
          entryLocs := @ProofLib.V4.L1.LocMap.ofParams ProofLib.Arm64.V4.Arm64Loc
            ProofLib.Arm64.V4.arm64LocDecEq [.x0, .x1, .x2, .x3],
          spOff := 0,
          saved := @ProofLib.V4.L1.PreservedMap.allInReg ProofLib.Arm64.V4.Arm64Loc
            ProofLib.Arm64.V4.arm64LocDecEq .sp cliIoWriteFile_cc,
          retState := .inReg, freeSlots := [], dead := true } ] }

private def wfTooLong_l1 : ProofLib.V4.V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ cliIoWriteFile_l1.blocks[0]!,
        cliIoWriteFile_l1.blocks[1]!,
        { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
          ops := [],
          term := .unreachable } ] }

private theorem wfTooLong_atom_ok :
    ProofLib.Arm64.V4.checkArm64Atom ioWriteFileAtom wfTooLong_ccTable
      wfTooLong_hints wfTooLong_l1 = true := by
  decide +kernel

private theorem wfTooLong_no_tpidr :
    ProofLib.Arm64.V4.checkAtomNoTpidr ioWriteFileAtom wfTooLong_hints = true := by
  decide +kernel

/-- `libsignal_cli_io::write_file` satisfies `writeFileTooLongSpec` (`4096 ≤ pathLen`, `0-sorry`). -/
theorem write_file_too_long_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (_hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ioWriteFileAtom.id) ctx writeFileTooLongSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded ioWriteFileAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded ioWriteFileAtom pl := wf_veneers_loaded _hpl
  let stackOf : SymId → Nat := fun _ => 0
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => pl.atomAddr ioWriteFileAtom.id) wfTooLong_ccTable
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty (fun _ => pl.atomAddr ioWriteFileAtom.id) wfTooLong_ccTable stackOf
  let P : MidProg :=
    MidProg.add MidProg.empty 0
      { fn := wfTooLong_l1, cc := 0, abPred := FrameChunksAbLayout 0 [] }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl ?_
    intro envCtx _ _ _ _
    exact ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWith
      onExit ioWriteFileAtom pl ctx wfTooLong_ccTable cliIoWriteFile_cc wfTooLong_hints wfTooLong_l1
      envCtx 0 (fun _ => 0) rfl (fun _ h => h) hcode hven wfTooLong_atom_ok wfTooLong_no_tpidr
      (fun _ hd => nomatch hd) (fun _ _ _ _ hd => nomatch hd)
  refine abiCallOk_of_wpProgCall_gpr (sym := 0) (ccId := 0) (nArgs := 4) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) (wfGprPre writeFileTooLongSpec) (wfGprPost writeFileTooLongSpec)
    (fun _ => by dsimp only [wfGprPre, writeFileTooLongSpec, wfRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp only [wfGprPost, writeFileTooLongSpec, wfRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  refine Entails.trans (by sep_cancel : (ctx ∗ wfGprPre writeFileTooLongSpec [x0, x1, x2, x3]) ⊢
    wfGprPre writeFileTooLongSpec [x0, x1, x2, x3]) ?_
  dsimp only [wfGprPre, wfGprPost, writeFileTooLongSpec, wfRegsOfGpr]
  refine AtomSep.pure_elim fun hge => ?_
  prog_inline; intro ab _
  prog_enter; prog_steps_block
  prog_branch_false by
    rw [Bool.not_eq_false', Bool.and_eq_true, Bool.not_eq_true', BitVec.ule, decide_eq_true_eq,
      beq_eq_false_iff_ne]
    refine ⟨by change 4095 ≤ x1.toNat; omega, fun h => ?_⟩
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 4095 ≤ x1.toNat; omega)] at ht
    change x1.toNat - 4095 = 0 at ht; omega
  prog_enter; prog_steps_block
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, wfGprPost, wfRegsOfGpr]
  exact AtomSep.pure_intro rfl

/-- Symbol-addressed `writeFileTooLongSpec` contract (`0-sorry`). -/
theorem write_file_too_long_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr writeFileSym) ctx writeFileTooLongSpec := by
  rw [hpl.sym_write_file]; exact write_file_too_long_atom_ok hpl hctx

/-- Interior-NUL `libsignal_cli_io::write_file` contract (`0-sorry`). -/
theorem write_file_nul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (pathPtr : BitVec 64) (dqPath : Dfrac) (pathBytes : List (BitVec 8))
    (_hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ioWriteFileAtom.id) ctx (writeFileNulSpec pathPtr dqPath pathBytes) := by
  let stackOf : SymId → Nat
    | 4 => 4192
    | _ => 0
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty (wfSymAddr pl) cliIoWriteFile_ccTable
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty (wfSymAddr pl) cliIoWriteFile_ccTable stackOf
  have hLinked := wf_prog_linked 0 _hpl hctx rfl rfl hExt
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) rfl
  let targetSpec := writeFileNulSpec pathPtr dqPath pathBytes
  refine abiCallOk_of_wpProgCall_gpr (sym := 4) (ccId := 0) (nArgs := 4) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) (wfGprPre targetSpec) (wfGprPost targetSpec)
    (fun _ => by dsimp only [wfGprPre, targetSpec, writeFileNulSpec, wfRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp only [wfGprPost, targetSpec, writeFileNulSpec, wfRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  refine Entails.trans (by sep_cancel : (ctx ∗ wfGprPre targetSpec [x0, x1, x2, x3]) ⊢
    wfGprPre targetSpec [x0, x1, x2, x3]) ?_
  dsimp only [wfGprPre, wfGprPost, targetSpec, writeFileNulSpec, wfRegsOfGpr]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hlen, hnul, hbnd⟩ => ?_
  subst x0 x1
  have hne : pathBytes ≠ [] := by rintro rfl; exact nomatch hnul
  have hpos : 1 ≤ pathBytes.length := by
    cases pathBytes with | nil => exact nomatch hnul | cons _ _ => simp
  have hplen_lt64 : pathBytes.length < 2 ^ 64 := by omega
  prog_inline; intro ab _
  prog_alloca_split (ab 0) into [12, 4, 8, 4084, 1, 3]
  prog_enter; prog_steps_block
  refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun (_hab4112 : (ab 0).toNat + 4112 ≤ 2 ^ 64) => ?_)
  prog_branch_true by
    rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hplen_lt64]
    change pathBytes.length ≤ 4095; omega
  prog_enter; prog_steps_block
  prog_branch_false by
    rw [beq_eq_false_iff_ne]; intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hplen_lt64] at ht
    change pathBytes.length = 0 at ht; omega
  prog_enter; prog_steps_block
  have hbuf_join :
      (ptsToUninit (ab 0 + 12#64) 4 ∗
        ptsTo (ab 0 + 16#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int ProofLib.V4.W.w64 0#64)) ∗
        ptsToUninit (ab 0 + 24#64) 4084) ⊢ |==> ptsToUninit (ab 0 + 12#64) 4096 := by
    refine Entails.trans (AtomSep.sepConj_mono Entails.rfl
      (AtomSep.sepConj_mono (AtomSep.ptsTo_uninit_of_full (ab 0 + 16#64) _) Entails.rfl)) ?_
    refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_frame_r _ _)) ?_
    refine Entails.trans (AtomSep.bupd_frame_l _ _) ?_
    refine AtomSep.bupd_mono ?_
    have h1 := AtomSep.ptsToUninit_add (addr := ab 0 + 12#64) (m := 4) (n := 8) (by decide)
    have h2 := AtomSep.ptsToUninit_add (addr := ab 0 + 12#64) (m := 12) (n := 4084) (by decide)
    have ha1 : (ab 0 + 12#64) + BitVec.ofNat 64 4 = ab 0 + 16#64 := by bv_omega
    have ha2 : (ab 0 + 12#64) + BitVec.ofNat 64 12 = ab 0 + 24#64 := by bv_omega
    rw [ha1] at h1; rw [ha2] at h2
    change ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 4084 ⊢ ptsToUninit (ab 0 + 12#64) 4096
    rw [h2, h1]; sep_perm
  let restScan := ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 4109#64) 3
  have hpath0 : pathPtr = pathPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length := by
    simp [BitVec.add_zero]
  have hab12_0 : ab 0 + 12#64 = ab 0 + 12#64 + BitVec.ofNat 64 ([] : List (BitVec 8)).length := by
    simp [BitVec.add_zero]
  have hx3_eq : x3 = BitVec.ofNat 64 x3.toNat := by simp
  conv => rhs; arg 11; rw [hpath0, hab12_0, hx3_eq]
  refine Entails.trans ?_
    (wf_scan_loop (rest := restScan)
      (fun _ => Entails.of_eq (AtomSep.bupd_trans _))
      pathPtr x2 dqPath pathBytes.length x3.toNat hlen
      pathBytes [] hne (by simp) (fun hnt => absurd hnul hnt) ?_)
  · refine Entails.trans (by dsimp only [restScan]; rw [← hpath0]; sep_cancel : _ ⊢
      ptsTo (pathPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length) dqPath pathBytes ∗
      ((ptsToUninit (ab 0 + 12#64) 4 ∗
        ptsTo (ab 0 + 16#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int ProofLib.V4.W.w64 0#64)) ∗
        ptsToUninit (ab 0 + 24#64) 4084) ∗
       (ptsToUninit (ab 0 + 4108#64) 1 ∗ restScan))) ?_
    refine AtomSep.sepConj_mono Entails.rfl ?_
    refine Entails.trans (AtomSep.sepConj_mono_left _ hbuf_join) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
    exact AtomSep.bupd_mono (by
      simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero, AtomSep.ptsTo_nil]
      sep_perm)
  intro _
  simp only [List.nil_append]
  prog_enter; prog_steps_block; prog_enter; prog_steps_block
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, wfGprPost, wfRegsOfGpr, restScan]
  prog_alloca_reclaim

/-- Symbol-addressed interior-NUL `libsignal_cli_io::write_file` contract (`0-sorry`). -/
theorem write_file_nul_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (pathPtr : BitVec 64) (dqPath : Dfrac) (pathBytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr writeFileSym) ctx (writeFileNulSpec pathPtr dqPath pathBytes) := by
  rw [hpl.sym_write_file]; exact write_file_nul_atom_ok pathPtr dqPath pathBytes hpl hctx

end LibsignalBinary.Proofs.Cli.IoWrite
