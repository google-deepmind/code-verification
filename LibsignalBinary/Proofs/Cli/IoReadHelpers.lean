/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Runtime.AllocShims
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5IoReadHelperDecomp

/-! # Shared `read_file`/`read_stdin` Helpers (`LibsignalBinary.Proofs.Cli.IoReadHelpers`) -/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.IoReadHelpers

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails AbiSpec AbiCallOk CodeAtomLoaded MachineRegs StackBelow
  CalleeSavedPreserved regsOwn ptsTo ptsToU64 ptsToUninit Reaches emp)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustAllocSym rustReallocSym rustDeallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx
  rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Cli.IoBase (ioFinishGrowAtom IoPlacement IoLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
  remGrowPhys remGrowPhys_step remGrowSteps remGrowSteps_step file_cap_le_max_malloc_req
  mallocSlotsCost_le_io_step reallocSlotsCost_le_io_step RustVecU8Buf rustVecU8Buf_fresh_intro
  rustVecU8Buf_realloc_intro rustVecU8Buf_append_intro reaches_open_vec_buf reaches_dealloc_vec_buf
  reaches_pure_4th bv_min_if64 bv_add_nat64 bv_shl1_nat64)
open ProofLib.V4 (SymId Val)
open ProofLib.Core.V5 (MidProg MidFn wpProgCall)
open ProofLib.Arm64.V4 (Arm64EnvCtx aapcs64CallConv arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (Arm64ProgLinked Arm64ExtSound aapcs64GprVals arm64ExtSound_empty
  arm64ExtSound_withCall_abiCallOk_gpr arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1)
open GeneratedLean.VDec.CliV5IoReadHelperDecomp (cliIoReadHelper_cc cliIoReadHelper_ccTable
  cliIoReadHelper_hints cliIoReadHelper_l2 cliIoReadHelper_lowerSoundWith)

theorem drop_length_append {α : Type} (a b : List α) : (a ++ b).drop a.length = b := by
  induction a with | nil => rfl | cons _ _ ih => simp [ih]

theorem sp_sub_align16 {sp : BitVec 64} {k : Nat} (hal : sp.toNat % 16 = 0)
    (hk16 : k % 16 = 0) (hbnd : k ≤ sp.toNat) (hk64 : k < 2 ^ 64 := by omega) :
    (sp - BitVec.ofNat 64 k).toNat % 16 = 0 := by
  have htn : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htn]; exact hbnd), htn]; omega

theorem sub96_sub32 (sp : BitVec 64) : (sp - 96#64) - 32#64 = sp - 128#64 := by bv_omega
theorem sub96_add_m32 (sp : BitVec 64) : (sp - 96#64) + (-32#64) = sp - 128#64 := by bv_omega
theorem sub96_add_m24 (sp : BitVec 64) : (sp - 96#64) + (-24#64) = (sp - 128#64) + 8#64 := by bv_omega

theorem ptsToUninit_out32 (sp : BitVec 64) :
    ptsToUninit (sp - 128#64) 32 = (ptsToUninit (sp - 128#64) 24 ∗ ptsToUninit (sp - 104#64) 8) := by
  simpa [show (sp - 128#64) + BitVec.ofNat 64 24 = sp - 104#64 by bv_omega] using
    AtomSep.ptsToUninit_add (addr := sp - 128#64) (m := 24) (n := 8) (by decide)

theorem ptsToUninit_4096_split (p : BitVec 64) {want : Nat} (hw : want ≤ 4096) :
    ptsToUninit p 4096 =
      (ptsToUninit p (BitVec.ofNat 64 want).toNat ∗
        ptsToUninit (p + BitVec.ofNat 64 want) (4096 - want)) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  conv => lhs; rw [show (4096 : Nat) = want + (4096 - want) by omega]
  exact AtomSep.ptsToUninit_add (by omega)

theorem cap_eq_zero_of_bv {cap : Nat} (hcap : cap < 2 ^ 64)
    (heq : BitVec.ofNat 64 cap = 0#64) : cap = 0 := by
  have hz := congrArg BitVec.toNat heq; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap] at hz

theorem bv_shl1_ubfm {cur : Nat} (hcur2 : 2 * cur < 2 ^ 64) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true
     then BitVec.ofNat 64 cur <<< 1 else BitVec.ofNat 64 cur >>> 1) =
      BitVec.ofNat 64 (2 * cur) := by
  have hcond : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
  rw [hcond]; simp only [↓reduceIte, bv_shl1_nat64 hcur2]

theorem bv_init_cur {cap : Nat} (hcap : cap < 2 ^ 64) :
    (if (BitVec.ofNat 64 cap == 0#64) = true then (4096#64 : BitVec 64)
     else BitVec.ofNat 64 cap) = BitVec.ofNat 64 (if cap = 0 then 4096 else cap) := by
  by_cases hc0 : cap = 0
  · subst hc0; rfl
  · have hne : (BitVec.ofNat 64 cap == 0#64) = false :=
      beq_eq_false_iff_ne.mpr fun h => hc0 (cap_eq_zero_of_bv hcap h)
    simp [hc0, hne]

theorem bv_min_cap {finalCur maxCap : Nat} (hf : finalCur < 2 ^ 64) (hm : maxCap < 2 ^ 64) :
    (if decide (BitVec.ofNat 64 finalCur < BitVec.ofNat 64 maxCap) = true
     then BitVec.ofNat 64 finalCur else BitVec.ofNat 64 maxCap) =
      BitVec.ofNat 64 (min finalCur maxCap) := by
  simp only [decide_eq_true_eq]; exact bv_min_if64 hf hm

theorem bv_min_next {capMax needed : Nat} (h1 : capMax + 1 - needed < 2 ^ 64) :
    (if decide (BitVec.ofNat 64 (capMax + 1 - needed) < 4096#64) = true
     then BitVec.ofNat 64 (capMax + 1 - needed) else 4096#64) =
      BitVec.ofNat 64 (min (capMax + 1 - needed) 4096) := by
  rw [show (4096#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl]
  simp only [decide_eq_true_eq]; exact bv_min_if64 h1 (by decide)

theorem rem_nil_of_chunk_zero {rem : List (BitVec 8)} {want : Nat} (hw : 1 ≤ want)
    (hlen0 : (rem.take want).length = 0) : rem = [] := by
  cases rem with | nil => rfl | cons _ _ => rw [List.length_take, List.length_cons] at hlen0; omega

theorem newCap_dbl_or_max {cap finalCur maxCap : Nat} (hdbl : 2 * cap ≤ finalCur) :
    2 * cap ≤ min finalCur maxCap ∨ min finalCur maxCap = maxCap := by
  by_cases hlt : finalCur < maxCap
  · exact .inl (by rw [Nat.min_eq_left (Nat.le_of_lt hlt)]; exact hdbl)
  · exact .inr (Nat.min_eq_right (Nat.le_of_not_lt hlt))

theorem reaches_bupd_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P Q F rest : SepProp} {post : BitVec 64 → SepProp}
    (hstep : P ⊢ |==> Q) (hsplit : rest ⊢ P ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ Q ∗ F) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post :=
  IoDefs.reaches_bupd_focus hstep
    (Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl hsplit))
      (by sep_perm))
    (by sep_perm) hk

private theorem abiPost_mono {rb : MachineRegs} {cap : Nat} {P Q : MachineRegs → SepProp}
    (h : ∀ rb', P rb' ⊢ Q rb') (pc' : BitVec 64) :
    (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ P rb') ⊢
    (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ Q rb') :=
  AtomSep.sepConj_mono Entails.rfl (AtomSep.sepExists_mono fun rb' =>
    AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
      (AtomSep.sepConj_mono Entails.rfl (h rb'))))

@[expose] def finishGrowVecSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (acc : List (BitVec 8))
    (maxCap cap newCap physAvail slotsAvail physCur slotsCur : Nat) : AbiSpec where
  stackNeed := 32 + max m.mallocStackNeed (max 64 m.reallocStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 = BitVec.ofNat 64 cap ∧ rb.x2 = oldPtr ∧ rb.x3 = BitVec.ofNat 64 newCap ∧
      acc.length ≤ cap ∧ cap < newCap ∧ newCap ≤ maxCap ∧ maxCap ≤ FILE_CAP ∧ 4096 ≤ newCap ∧
      (2 * cap ≤ newCap ∨ newCap = maxCap) ∧
      physAvail - IO_CALL_PHYS + remGrowPhys maxCap cap ≤ physCur ∧
      slotsAvail - IO_CALL_SLOTS + remGrowSteps maxCap cap * IO_STEP_SLOTS ≤ slotsCur⌝ ∗
    ptsToUninit outPtr 24 ∗ RustVecU8Buf m.Block cap oldPtr acc ∗ m.Heap physCur slotsCur
  post := fun _ _ =>
    ∃ₛ (newPtr : BitVec 64) (physNext slotsNext : Nat),
      ⌜physAvail - IO_CALL_PHYS + remGrowPhys maxCap newCap ≤ physNext ∧
        slotsAvail - IO_CALL_SLOTS + remGrowSteps maxCap newCap * IO_STEP_SLOTS ≤ slotsNext⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newCap) ∗
      RustVecU8Buf m.Block newCap newPtr acc ∗ m.Heap physNext slotsNext

#derive_abi_frames finishGrowVecSpec

private abbrev fgSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustReallocSym
  | 1 => pl.symAddr rustNoAllocShimSym
  | 2 => pl.symAddr rustAllocSym
  | _ => pl.atomAddr ioFinishGrowAtom.id

private abbrev regsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | _ => default

private theorem entails_pure_mid {φ : Prop} {A B C Q : SepProp} (h : φ → (A ∗ B ∗ C) ⊢ Q) :
    (A ∗ (⌜φ⌝ ∗ B) ∗ C) ⊢ Q :=
  Entails.trans (by sep_perm) (AtomSep.pure_sepConj_elim_left h)

private theorem entails_pure_left_of_pair {φ : Prop} {A B Q : SepProp} (h : φ → (A ∗ B) ⊢ Q) :
    ((⌜φ⌝ ∗ A) ∗ B) ⊢ Q :=
  Entails.trans (by sep_perm) (AtomSep.pure_sepConj_elim_left h)

private theorem fg_veneers_loaded {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : IoPlacement pl) : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded ioFinishGrowAtom pl := by
  have hemp : emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded ioFinishGrowAtom pl := by
    refine AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr _ => ?_
    have hrel : ioFinishGrowAtom.relocs =
        [{ offset := 40, kind := .call26, target := .sym rustReallocSym false, addend := 0 },
         { offset := 84, kind := .call26, target := .sym rustNoAllocShimSym false, addend := 0 },
         { offset := 96, kind := .call26, target := .sym rustAllocSym false, addend := 0 }] := rfl
    rw [hrel] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hpl.ven_fg_realloc
    · exact hpl.ven_fg_shim
    · exact hpl.ven_fg_alloc
  exact Entails.trans (by sep_cancel) hemp

private theorem ptsToUninit_split24 (p : BitVec 64) :
    ptsToUninit p 24 ⊢ ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 := by
  have h1 : ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) := by
    simpa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl] using
      AtomSep.ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)
  have h2 : ptsToUninit (p + 8#64) 16 = (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
    simpa [show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by bv_omega] using
      AtomSep.ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)
  rw [h1, h2]; sep_perm

private theorem bit63_zero_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x &&& 9223372036854775808#64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases h63 : i = 63
  · subst h63
    have hbit : x.getLsbD 63 = false := by
      simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]; rfl
    rw [hbit]; rfl
  · have hmask : (9223372036854775808#64 : BitVec 64).getLsbD i = false := by
      have : ∀ j : Fin 64, j.val ≠ 63 →
          (9223372036854775808#64 : BitVec 64).getLsbD j.val = false := by decide
      exact this ⟨i, hi⟩ h63
    simp [hmask]

theorem io_finish_grow_vec_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (acc : List (BitVec 8))
    (maxCap cap newCap physAvail slotsAvail physCur slotsCur : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr ioFinishGrowAtom.id) ctx
      (finishGrowVecSpec m outPtr oldPtr acc maxCap cap newCap physAvail slotsAvail physCur slotsCur) := by
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hcode : ctx ⊢ CodeAtomLoaded ioFinishGrowAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  let maxCalleeStack : Nat := max m.mallocStackNeed (max 64 m.reallocStackNeed)
  let stackOf : SymId → Nat
    | 0 => max 64 m.reallocStackNeed
    | 1 => 0
    | 2 => m.mallocStackNeed
    | _ => 32 + maxCalleeStack
  let reallocS := rdlReallocGrowSpec m.Heap m.Block oldPtr acc cap physCur slotsCur
    (max 64 m.reallocStackNeed)
  let allocS := rdlAllocSpec m.Heap m.Block physCur slotsCur m.mallocStackNeed
  let fgS := finishGrowVecSpec m outPtr oldPtr acc maxCap cap newCap physAvail slotsAvail physCur slotsCur
  let ext0 := Arm64EnvCtx.empty (fgSymAddr pl) cliIoReadHelper_ccTable
  let ext1 := ext0.withCall 0 1 (mkV4GprSpec 1 4 1 (fun xs => reallocS.pre (regsOfGpr xs))
    (fun xs rs => reallocS.post (regsOfGpr xs) (regsOfGpr rs)))
  let ext2 := ext1.withCall 1 2 (mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp))
  let ext := ext2.withCall 2 3 (mkV4GprSpec 3 2 1 (fun xs => allocS.pre (regsOfGpr xs))
    (fun xs rs => allocS.post (regsOfGpr xs) (regsOfGpr rs)))
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_withCall_abiCallOk_gpr
          (arm64ExtSound_empty (fgSymAddr pl) cliIoReadHelper_ccTable stackOf)
          rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (rust_realloc_in_runtime_ctx m oldPtr acc cap physCur slotsCur hpl.runtime hrt hm))
        rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt))
      rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (rust_alloc_in_runtime_ctx m physCur slotsCur hpl.runtime hrt hm)
  let mf : MidFn :=
    { fn := cliIoReadHelper_l2, cc := 0,
      abPred := ProofLib.Arm64.V4.FrameChunksAbLayout cliIoReadHelper_hints.frameSize
        cliIoReadHelper_hints.chunks }
  let P : MidProg := MidProg.add MidProg.empty 3 mf
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl ?_
    intro envCtx _ _ _ hFn
    have hCal : cliIoReadHelper_hints.callees =
        [{ sym := 0, target := .sym rustReallocSym false, addend := 0, ccId := 1, stackNeed := 0 },
         { sym := 1, target := .sym rustNoAllocShimSym false, addend := 0, ccId := 2, stackNeed := 0 },
         { sym := 2, target := .sym rustAllocSym false, addend := 0, ccId := 3, stackNeed := 0 }] := rfl
    refine cliIoReadHelper_lowerSoundWith onExit pl ctx envCtx maxCalleeStack (fun d => stackOf d.sym)
      hcode (fg_veneers_loaded hpl) (fun d hd => by
        rw [hCal] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> dsimp only [stackOf, maxCalleeStack]
        · exact Nat.le_max_right _ _
        · exact Nat.zero_le _
        · exact Nat.le_max_left _ _) ?_
    intro desc calleeCc sig spec hMem hCc hSig hCall
    rw [hCal] at hMem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩
    · simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget, ext, ext2, ext1, ext0,
        Arm64EnvCtx.withCall, Arm64EnvCtx.empty, fgSymAddr] using
        hFn 0 1 calleeCc sig spec hCc hSig hCall
    · simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget, ext, ext2, ext1, ext0,
        Arm64EnvCtx.withCall, Arm64EnvCtx.empty, fgSymAddr] using
        hFn 1 2 calleeCc sig spec hCc hSig hCall
    · simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget, ext, ext2, ext1, ext0,
        Arm64EnvCtx.withCall, Arm64EnvCtx.empty, fgSymAddr] using
        hFn 2 3 calleeCc sig spec hCc hSig hCall
  let fgPost : List (BitVec 64) → List (BitVec 64) → SepProp :=
    fun xs rs => fgS.post (regsOfGpr xs) (regsOfGpr rs)
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 3) (ccId := 0) (nArgs := 4) (nRets := 1)
    hLinked rfl (Nat.le_refl _) (fun xs => fgS.pre (regsOfGpr xs)) fgPost
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  refine Entails.trans (by sep_cancel : (ctx ∗ fgS.pre (regsOfGpr [x0, x1, x2, x3])) ⊢
    fgS.pre (regsOfGpr [x0, x1, x2, x3])) ?_
  dsimp only [fgS, finishGrowVecSpec, regsOfGpr]
  apply AtomSep.pure_sepConj_elim_left
  rintro ⟨hx0, hout_nz, hout_al, hout_bnd, hx1, hx2, hx3,
    hacc_cap, hlt, hnc_max, hmax_fc, h4096, hdbl, hphys, hslots⟩
  subst x0; subst x1; subst x2; subst x3
  have hfc : FILE_CAP = 2097152 := rfl
  have hnc_tn : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnc_nz : newCap ≠ 0 := by omega
  have hnc63 : newCap < 2 ^ 63 := by omega
  have hmmax : newCap ≤ MAX_MALLOC_REQ :=
    Nat.le_trans (Nat.le_trans hnc_max hmax_fc) file_cap_le_max_malloc_req
  have hstep_p := remGrowPhys_step hmax_fc hlt hnc_max h4096 hdbl
  have hstep_sl : remGrowSteps maxCap newCap * IO_STEP_SLOTS + IO_STEP_SLOTS ≤
      remGrowSteps maxCap cap * IO_STEP_SLOTS := by
    simpa [Nat.add_mul] using
      Nat.mul_le_mul_right IO_STEP_SLOTS (remGrowSteps_step hmax_fc hlt hnc_max h4096 hdbl)
  have hms := mallocSlotsCost_le_io_step newCap; have hrs := reallocSlotsCost_le_io_step newCap
  have hrp_eq : reallocPhysCost newCap = mallocPhysCost newCap := rfl
  have hbit63 : BitVec.ofNat 64 newCap &&& 9223372036854775808#64 = 0#64 :=
    bit63_zero_of_lt (by rw [hnc_tn]; omega)
  have hnc_bv_ne : BitVec.ofNat 64 newCap ≠ 0#64 := fun hz =>
    hnc_nz (by rw [← hnc_tn, hz]; rfl)
  refine Entails.trans (AtomSep.sepConj_mono (ptsToUninit_split24 outPtr) Entails.rfl) ?_
  prog_inline; intro ab _
  dsimp only [List.map]
  prog_enter; prog_steps
  prog_branch_false by simp [hbit63]
  prog_steps
  by_cases hcap0 : cap = 0
  · subst hcap0
    have hacc_nil : acc = [] := List.eq_nil_of_length_eq_zero (by omega); subst hacc_nil
    dsimp only [RustVecU8Buf]; simp only [ite_true]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜True ∧ oldPtr ≠ 0#64⌝ ∗
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8 ∗
        m.Heap physCur slotsCur)) ?_
    apply AtomSep.pure_sepConj_elim_left; intro _
    prog_branch_true by decide
    prog_steps
    prog_branch_false by simp [hnc_bv_ne]
    prog_steps
    refine wpProgOps_call_ext_gpr0 (xs := [])
      (F := ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗
        ptsToUninit (outPtr + 16#64) 8 ∗ m.Heap physCur slotsCur)
      rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)) rfl rfl
      (by sep_perm) ?_
    prog_steps
    refine wpProgOps_call_ext_gpr1 (xs := [BitVec.ofNat 64 newCap, 1#64])
      (F := ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8)
      rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl ?_ ?_
    · dsimp only [allocS, rdlAllocSpec, regsOfGpr]
      have hφ : 1 ≤ (BitVec.ofNat 64 newCap).toNat ∧
          (BitVec.ofNat 64 newCap).toNat ≤ MAX_MALLOC_REQ ∧ (1#64 : BitVec 64).toNat ≤ 16 ∧
          (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 newCap).toNat ∧
          mallocPhysCost (BitVec.ofNat 64 newCap).toNat ≤ physCur ∧
          mallocSlotsCost (BitVec.ofNat 64 newCap).toNat ≤ slotsCur := by
        rw [hnc_tn, show (1#64 : BitVec 64).toNat = 1 from rfl]
        exact ⟨by omega, hmmax, by omega, by omega, by omega, by omega⟩
      exact Entails.trans (AtomSep.pure_sepConj_intro_left hφ Entails.rfl) (by sep_perm)
    · intro newPtr
      dsimp only [allocS, rdlAllocSpec, regsOfGpr]; rw [hnc_tn]
      refine entails_pure_left_of_pair fun ⟨hnp_nz, hnp_al, hnp_va, hnp_bnd⟩ => ?_
      prog_steps
      prog_branch_true by simp [hnp_nz]
      prog_steps
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, fgPost, fgS, finishGrowVecSpec]
      have hpack := rustVecU8Buf_fresh_intro m.Block hnc_nz hnc63 hnp_nz hnp_al hnp_va hnp_bnd
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ newPtr)
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ (physCur - mallocPhysCost newCap))
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ (slotsCur - mallocSlotsCost newCap))
      refine AtomSep.pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
          ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newCap) ∗
          m.Heap (physCur - mallocPhysCost newCap) (slotsCur - mallocSlotsCost newCap)) ∗
        (ptsToUninit newPtr newCap ∗ m.Block newPtr newCap)) ?_
      exact Entails.trans (AtomSep.sepConj_mono Entails.rfl hpack) (by sep_perm)
  · have hcap_tn : (BitVec.ofNat 64 cap).toNat = cap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcap_bv_ne : BitVec.ofNat 64 cap ≠ 0#64 := fun hz => hcap0 (by rw [← hcap_tn, hz]; rfl)
    dsimp only [RustVecU8Buf]; simp only [hcap0, ↓reduceIte]
    refine entails_pure_mid fun ⟨_, _, hptr_nz, _, _, _⟩ => ?_
    prog_branch_false by simp [hcap_bv_ne]
    prog_steps
    refine wpProgOps_call_ext_gpr1
      (xs := [oldPtr, BitVec.ofNat 64 cap, 1#64, BitVec.ofNat 64 newCap])
      (F := ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8)
      rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
          (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))) rfl rfl ?_ ?_
    · dsimp only [reallocS, rdlReallocGrowSpec, regsOfGpr]
      have hφ : oldPtr = oldPtr ∧ oldPtr ≠ 0#64 ∧ (1#64 : BitVec 64).toNat ≤ 16 ∧
          (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 newCap).toNat ∧
          acc.length ≤ cap ∧ cap ≤ (BitVec.ofNat 64 newCap).toNat ∧
          1 ≤ (BitVec.ofNat 64 newCap).toNat ∧ (BitVec.ofNat 64 newCap).toNat ≤ MAX_MALLOC_REQ ∧
          reallocPhysCost (BitVec.ofNat 64 newCap).toNat ≤ physCur ∧
          reallocSlotsCost (BitVec.ofNat 64 newCap).toNat ≤ slotsCur := by
        rw [hnc_tn, show (1#64 : BitVec 64).toNat = 1 from rfl]
        exact ⟨rfl, hptr_nz, by omega, by omega, hacc_cap, Nat.le_of_lt hlt, by omega, hmmax,
          by omega, by omega⟩
      exact Entails.trans (AtomSep.pure_sepConj_intro_left hφ Entails.rfl) (by sep_perm)
    · intro newPtr
      dsimp only [reallocS, rdlReallocGrowSpec, regsOfGpr]; rw [hnc_tn]
      refine entails_pure_left_of_pair fun ⟨hnp_nz, hnp_al, hnp_va, hnp_bnd⟩ => ?_
      prog_steps
      prog_branch_true by simp [hnp_nz]
      prog_steps
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, fgPost, fgS, finishGrowVecSpec]
      have hpack := rustVecU8Buf_realloc_intro m.Block (acc := acc) hnc_nz (by omega) hnc63
        hnp_nz hnp_al hnp_va hnp_bnd
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ newPtr)
      refine Entails.trans ?_ (AtomSep.sepExists_intro _
        (physCur - reallocPhysCost newCap + freePhysRefund cap))
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ (slotsCur - reallocSlotsCost newCap))
      refine AtomSep.pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
          ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newCap) ∗
          m.Heap (physCur - reallocPhysCost newCap + freePhysRefund cap)
            (slotsCur - reallocSlotsCost newCap)) ∗
        (ptsTo newPtr .full acc ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
          m.Block newPtr newCap)) ?_
      exact Entails.trans (AtomSep.sepConj_mono Entails.rfl hpack) (by sep_perm)

@[expose] def memcpyAppendVecSpec (block : BitVec 64 → Nat → SepProp)
    (newCap : Nat) (newPtr chunkPtr : BitVec 64) (acc chunk : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = newPtr + BitVec.ofNat 64 acc.length ∧ rb.x1 = chunkPtr ∧
      rb.x2 = BitVec.ofNat 64 chunk.length ∧ newCap ≠ 0 ∧ acc.length + chunk.length ≤ newCap ∧
      newCap < 2 ^ 63 ∧ chunkPtr.toNat + chunk.length ≤ 2 ^ 64⌝ ∗
    ptsTo chunkPtr .full chunk ∗ RustVecU8Buf block newCap newPtr acc
  post := fun _ _ => ptsTo chunkPtr .full chunk ∗ RustVecU8Buf block newCap newPtr (acc ++ chunk)

#derive_abi_frames memcpyAppendVecSpec

theorem memcpy_append_vec_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (newCap : Nat) (newPtr chunkPtr : BitVec 64)
    (acc chunk : List (BitVec 8)) (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyAppendVecSpec block newCap newPtr chunkPtr acc chunk) := by
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx RuntimeLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [memcpyAppendVecSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hnc_nz, hneed_nc, hnc63, hcbnd⟩ => ?_
  have hch_tn : rb.x2.toNat = chunk.length := by rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine reaches_open_vec_buf hnc_nz (by sep_cancel; try exact Entails.rfl) fun _ _ hnp_nz hnp_al hnp_va hnp_bnd => ?_
  have hdst_split : ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) (newCap - acc.length) =
      (ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) chunk.length ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (acc.length + chunk.length))
          (newCap - (acc.length + chunk.length))) := by
    conv => lhs; rw [show newCap - acc.length = chunk.length + (newCap - (acc.length + chunk.length)) by omega]
    rw [AtomSep.ptsToUninit_add (by omega), BitVec.add_assoc, bv_add_nat64 (by omega)]
  let F := ptsTo newPtr .full acc ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 (acc.length + chunk.length))
      (newCap - (acc.length + chunk.length)) ∗ block newPtr newCap
  have hmc := AbiCallOk.def_iff.mp
    (AbiCallOk.frame F (AbiCallOk.mono_ctx hmc_ctx
      (memcpy_uninit_sym_ok (onExit := onExit) .full chunk hpl.runtime.sym_memcpy))) rb 0 hsp (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post (abiPost_mono fun _ => ?_) hmc)
  · dsimp only [AbiSpec.frame, memcpyUninitSpec, F]
    rw [hdst_split, hx0, hx1, hch_tn]
    have hφ : chunk.length = chunk.length ∧
        (newPtr + BitVec.ofNat 64 acc.length).toNat + chunk.length ≤ 2 ^ 64 ∧
        chunkPtr.toNat + chunk.length ≤ 2 ^ 64 := by
      refine ⟨rfl, ?_, hcbnd⟩
      have hnp_va' : newPtr.toNat + newCap < 2 ^ 64 :=
        Nat.lt_of_le_of_lt hnp_va (by decide : USER_VA_LIMIT < 2 ^ 64)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : acc.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    exact Entails.trans (AtomSep.pure_sepConj_intro_left hφ Entails.rfl) (by sep_perm)
  · dsimp only [AbiSpec.frame, memcpyUninitSpec, F]; rw [hx0, hx1]
    have happ := rustVecU8Buf_append_intro block (acc := acc) (chunk := chunk)
      hnc_nz hneed_nc hnc63 hnp_nz hnp_al hnp_va hnp_bnd
    exact Entails.trans (by sep_cancel) (AtomSep.sepConj_mono Entails.rfl happ)

@[expose] def deallocVecBufSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (acc : List (BitVec 8))
    (cap physCur slotsCur : Nat) : AbiSpec where
  stackNeed := m.freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ cap ≠ 0⌝ ∗ RustVecU8Buf m.Block cap ptr acc ∗ m.Heap physCur slotsCur
  post := fun _ _ => m.Heap (physCur + freePhysRefund cap) slotsCur

#derive_abi_frames deallocVecBufSpec

theorem io_dealloc_vec_buf_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (acc : List (BitVec 8))
    (cap physCur slotsCur : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (deallocVecBufSpec m ptr acc cap physCur slotsCur) := by
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [deallocVecBufSpec]
  refine reaches_pure_4th fun ⟨hx0, hcap_nz⟩ => ?_
  refine reaches_dealloc_vec_buf hcap_nz (by sep_cancel; try exact Entails.rfl) fun hptr_nz => ?_
  have hdl := AbiCallOk.def_iff.mp
    (rust_dealloc_block_in_runtime_ctx (onExit := onExit) m ptr cap physCur slotsCur
      hpl.runtime hrt hm) rb m.freeStackNeed hsp (Nat.le_refl _)
  refine Reaches.mono_pre ?_ hdl
  dsimp only [freeBlockBudgetSpec]
  have hφ : rb.x0 = ptr ∧ ptr ≠ 0#64 := ⟨hx0, hptr_nz⟩
  exact Entails.trans (AtomSep.pure_sepConj_intro_left hφ Entails.rfl) (by sep_perm)

/-- Registers preserved across the geometric capacity-doubling loop in `read_file`/`read_stdin`. -/
@[expose] def DblKeepRegs (r1 r2 : MachineRegs) : Prop :=
  r2.x19 = r1.x19 ∧ r2.x20 = r1.x20 ∧ r2.x21 = r1.x21 ∧ r2.x23 = r1.x23 ∧
  r2.x24 = r1.x24 ∧ r2.x25 = r1.x25 ∧ r2.x26 = r1.x26 ∧ r2.x27 = r1.x27 ∧
  r2.x28 = r1.x28 ∧ r2.x29 = r1.x29 ∧ r2.x0 = r1.x0 ∧ r2.simd = r1.simd

theorem dblKeepRegs_trans {r1 r2 r3 : MachineRegs}
    (h12 : DblKeepRegs r1 r2) (h23 : DblKeepRegs r2 r3) : DblKeepRegs r1 r3 := by
  rcases h12 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
  rcases h23 with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12⟩

end LibsignalBinary.Proofs.Cli.IoReadHelpers
