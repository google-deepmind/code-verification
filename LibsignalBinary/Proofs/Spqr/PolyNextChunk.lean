/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedSend -- proof-setup: allow-public-import
import ProofLib.VDec
import VerifiedLibraries.RustStd
import GeneratedLean.SpqrAtoms
import GeneratedLean.VDec.SpqrPolyNextChunkDecomp
import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase
import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecConv

/-!
# SPQR v1.6.0 **Export 17** `<PolyEncoder as Encoder>::next_chunk` (`PolyNextChunk`)

VDec-backed top-level lifting and exported `AbiCallOk` contracts (`PolyEncoderOwn`,
`PolyEncoderTag64Own`, and `ChunkedSend.polyEncoderNextChunkPtrSpec`) for
`polyEncoderNextChunkAtom` (`spqrPolyEncoderNextChunkSym`, **Export 17**) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunk

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit StackBelow Reaches
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RWDataAtomInit dataAtomRealizesSlice_bounds)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoVerification.LibsignalSpqrV1 (PolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrPolyEncoderNextChunkSym PolySliceOwn PointSliceOwn PolyEncoderOwn ChunkOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderTag64Own)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuInitDeps storageAtom SpqrCpuStorageReadyAt)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv SpqrOnceStorageAt SpqrCpuStorageHwReady)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderNextChunkAtom SpqrPolyExtDeps)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  pointsToPolysVal PolyEncoderNextChunkMaxOk pointAtVal chunkAtLoopVal polyNextChunkVal
  SpqrPolyNextChunkPlacement SpqrPolyNextChunkCodeCtx
  nextChunkPhysCost nextChunkSlotsCost nextChunkStackNeed polyEncoderNextChunkSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedSend (polyEncoderNextChunkPtrSpec)
open GeneratedLean.VDec.SpqrPolyNextChunkDecomp (
  spqrPolyNextChunkMachCFG spqrPolyNextChunkHints spqrPolyNextChunkIR
  spqrPolyNextChunk_decompiled spqrPolyNextChunk_all64
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase (
  pnMaxCalleeStack pnCallees pnCallees_ok pnCorePost pnRetPost pnTailPost
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecConv (ir_entry_0)
open VDec.Lift (
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_ctx_on
  irFnOkWithCtx_abiSret1 FrameLayout
)

/-- `GF(2^16)` complete-point interpolation bound (`pt.value.length ≤ 65536`), automatically implied
whenever `physAvail ≤ MAX_MALLOC_REQ`. -/
@[expose] def PolyEncoderNextChunkBound (enc : PolyEncoder) (physAvail : Nat) : Prop :=
  (match enc.s with | .points pts => ∀ pt ∈ pts, pt.value.length ≤ 65536 | .polys _ => True) ∨
  physAvail ≤ MAX_MALLOC_REQ

theorem polyEncoderNextChunkBound_of_phys (enc : PolyEncoder) {physAvail : Nat}
    (h : physAvail ≤ MAX_MALLOC_REQ) : PolyEncoderNextChunkBound enc physAvail := Or.inr h

theorem polyEncoderNextChunkBound_of_pts {enc : PolyEncoder} (physAvail : Nat)
    (h : match enc.s with | .points pts => ∀ pt ∈ pts, pt.value.length ≤ 65536 | .polys _ => True) :
    PolyEncoderNextChunkBound enc physAvail := Or.inl h

private theorem ptsToU64_eq_u32_pad0 (addr : BitVec 64) (lo : BitVec 32) (w : BitVec 64)
    (hbs : leBytes64 w = leBytes32 lo ++ leBytes32 0#32 := by decide) :
    ptsToU64 addr .full w = (ptsToU32 addr .full lo ∗ ptsTo (addr + 4#64) .full (leBytes32 0#32)) := by
  unfold ptsToU64 ptsToU32
  rw [hbs, AtomSep.ptsTo_append (by simp), AtomSep.length_leBytes32]

private theorem spqrOnceStorageInv_align8 (pl : LinkPlacement) :
    SpqrOnceStorageInv pl ⊢ ⌜(pl.atomAddr storageAtom.id).toNat % 8 = 0⌝ ∗ SpqrOnceStorageInv pl := by
  unfold SpqrOnceStorageInv
  apply sepExists_elim; intro init
  cases init with
  | false =>
    unfold SpqrOnceStorageAt LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit RWDataAtomInit
    apply sepExists_elim; intro slice
    apply pure_sepConj_elim_left; intro hreal
    have hb := dataAtomRealizesSlice_bounds hreal
    have hal : storageAtom.align.max 1 = 8 := by decide
    rw [hal] at hb
    refine pure_sepConj_intro_left hb.2.1 ?_
    refine Entails.trans ?_ (sepExists_intro (SpqrOnceStorageAt pl) false)
    exact Entails.trans (pure_sepConj_intro_left hreal Entails.rfl)
      (sepExists_intro (fun sl => ⌜AtomSep.ObjLink.dataAtomRealizesSlice storageAtom pl sl = true⌝ ∗
        ptsTo (pl.atomAddr storageAtom.id) .full sl) slice)
  | true =>
    unfold SpqrOnceStorageAt SpqrCpuStorageHwReady SpqrCpuStorageReadyAt
    dsimp only
    refine pure_sepConj_elim_left fun h => ?_
    refine pure_sepConj_intro_left h.1 ?_
    refine Entails.trans ?_ (sepExists_intro (SpqrOnceStorageAt pl) true)
    exact pure_sepConj_intro_left h Entails.rfl

private theorem chunkAtLoopVal_wf (idx16 : BitVec 16) :
    ∀ (rem i : Nat) (self : PolyEncoder),
      (match self.s with | .points pts => pts.length = 16 | .polys polys => polys.length = 16) →
      (match (chunkAtLoopVal idx16 i rem self).1.s with
       | .points pts => pts.length = 16 | .polys polys => polys.length = 16)
  | 0, _, _, h => h
  | rem + 1, i, self, h => by
    unfold chunkAtLoopVal
    have hp : match (pointAtVal self ((idx16.toNat * 16 + i) % 16) ((idx16.toNat * 16 + i) / 16)).1.s with
        | .points pts => pts.length = 16 | .polys polys => polys.length = 16 := by
      unfold pointAtVal
      rcases self with ⟨idx, s⟩
      cases s with
      | points pts =>
        dsimp only at h ⊢; split_ifs
        · exact h
        · simp [pointsToPolysVal, h]
      | polys polys => exact h
    exact chunkAtLoopVal_wf idx16 rem (i + 1) _ hp

private theorem polyNextChunkVal_wf {enc : PolyEncoder} (hwf : PolyEncoderNextChunkMaxOk enc) :
    match (polyNextChunkVal enc).1.s with
    | .points pts => pts.length = 16 | .polys polys => polys.length = 16 := by
  unfold polyNextChunkVal; dsimp only
  apply chunkAtLoopVal_wf
  unfold PolyEncoderNextChunkMaxOk at hwf
  cases hs : enc.s with
  | points pts => rw [hs] at hwf; exact hwf.1
  | polys polys => rw [hs] at hwf; exact hwf.1

private theorem chunkAtLoopVal_idx (idx16 : BitVec 16) :
    ∀ (rem i : Nat) (self : PolyEncoder), (chunkAtLoopVal idx16 i rem self).1.idx = self.idx
  | 0, _, _ => rfl
  | rem + 1, i, self => by
    unfold chunkAtLoopVal
    have hp : (pointAtVal self ((idx16.toNat * 16 + i) % 16) ((idx16.toNat * 16 + i) / 16)).1.idx = self.idx := by
      unfold pointAtVal
      cases self.s with
      | points _ => dsimp only; split <;> rfl
      | polys _ => rfl
    exact (chunkAtLoopVal_idx idx16 rem (i + 1) _).trans hp

private theorem polyNextChunkVal_idx (enc : PolyEncoder) :
    (polyNextChunkVal enc).1.idx = enc.idx + 1#32 := by
  unfold polyNextChunkVal; dsimp only; rw [chunkAtLoopVal_idx]

section Top
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {m : MallocngIface onExit pl}

private def pnPadCoreSpec (m : MallocngIface onExit pl)
    (selfPtr sretPtr : BitVec 64) (pad0 pad1 : List (BitVec 8)) (enc : PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv postGoalSep : SepProp) : AbiSpec where
  stackNeed := nextChunkStackNeed allocSN deallocSN reallocSN hwcapStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad0.length = 4 ∧
      PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc physAvail ∧
      nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail⌝ ∗
    ptsTo (selfPtr + 4#64) .full pad0 ∗ ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗
    ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
    (match enc.s with
     | .points pts => ptsToU32 selfPtr .full 0#32 ∗ PointSliceOwn m.Block (selfPtr + 8#64) .full pts
     | .polys polys => ptsToU32 selfPtr .full 1#32 ∗ PolySliceOwn m.Block (selfPtr + 8#64) .full polys) ∗
    ptsToUninit sretPtr 0x22 ∗ ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ => postGoalSep

private theorem irReaches_ret0_noTail {fn : VDec.IR.IRFn} {callees : VDec.IR.CalleeEnv}
    {ab : VDec.IR.AllocaId → BitVec 64}
    {post1 post2 tailPost1 tailPost2 : List VDec.IR.Val → SepProp}
    {bid : VDec.IR.BlockId} {args : List VDec.IR.Val} {P : SepProp}
    (hret0 : fn.blocks.all (fun b => match b.term with
      | .ret vals => vals.isEmpty
      | .tailCall _ _ | .tailCallIndirect .. => false
      | _ => true) = true := by decide)
    (hmono0 : post1 [] ⊢ post2 [])
    (h : VDec.IR.IRReaches fn callees ab post1 bid args P tailPost1) :
    VDec.IR.IRReaches fn callees ab post2 bid args P tailPost2 := by
  induction h with
  | conseq hpre _ ih => exact .conseq hpre ih
  | bupd hupd _ ih => exact .bupd hupd ih
  | pure_left _ ih => exact .pure_left fun hp => ih hp
  | exists_left _ ih => exact .exists_left fun x => ih x
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len fun bs hbs => ih bs hbs
  | @step_block _ _ _ b K hb hwp _ ih =>
    have hok : (match b.term with
      | .ret vals => vals.isEmpty
      | .tailCall _ _ | .tailCallIndirect .. => false
      | _ => true) = true := List.all_eq_true.mp hret0 b (List.mem_of_getElem? hb)
    refine VDec.IR.IRReachesCore.step_block hb ?_ ih
    refine VDec.IR.wpOps_mono (fun env' P' ht => ?_) hwp
    cases hbt : b.term with
    | jump t a => rw [hbt] at ht; exact ht
    | condBr c tb ta fb fa => rw [hbt] at ht; exact ht
    | ret vals =>
      rw [hbt] at ht hok
      cases vals with
      | nil => exact Entails.trans ht (AtomSep.bupd_mono hmono0)
      | cons _ _ => simp at hok
    | tailCall sym a => simp [hbt] at hok
    | callNoRet sym a => rw [hbt] at ht; exact ht
    | tailCallIndirect tgt a _ _ => simp [hbt] at hok
    | switch scrut cases => rw [hbt] at ht; exact ht
    | unreachable => rw [hbt] at ht; exact ht

private theorem poly_encoder_next_chunk_pad_core_ok [SepPersistent ctx]
    {allocSN deallocSN reallocSN hwcapStackNeed : Nat}
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapInv : SepProp}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (selfPtr sretPtr : BitVec 64) (pad0 pad1 : List (BitVec 8)) (enc : PolyEncoder)
    (physAvail slotsAvail : Nat) (postGoalSep : SepProp)
    (hpost : pnCorePost m selfPtr sretPtr pad0 pad1 enc physAvail slotsAvail
      lseAddr dqLse lseFlag hwcapInv ⊢ postGoalSep) :
    AbiCallOk onExit (pl.atomAddr polyEncoderNextChunkAtom.id) ctx
      (pnPadCoreSpec m selfPtr sretPtr pad0 pad1 enc physAvail slotsAvail
        allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv postGoalSep) := by
  have hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_ctx_on
    polyEncoderNextChunkAtom spqrPolyNextChunkMachCFG spqrPolyNextChunkHints spqrPolyNextChunkIR
    (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
    (pnPadCoreSpec m selfPtr sretPtr pad0 pad1 enc physAvail slotsAvail
      allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv postGoalSep)
    1 0 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed)
    hcode spqrPolyNextChunk_decompiled spqrPolyNextChunk_all64
    rfl rfl rfl rfl
    {} (pnCallees_ok m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hpl hctx hdeps hcpu)
    (irFnOkWithCtx_abiSret1 fun ab sretW selfW hab => ?_) (by decide)
    (FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  dsimp only [pnPadCoreSpec]
  ir_pure_left ⟨hself_eq, hsret_eq, hself_bnd, hpad0, hwf, hbnd, hphys, hslots⟩
  subst selfW sretW
  have hab0_b : (ab 0).toNat + 1316 ≤ 2 ^ 64 := Nat.le_trans (hab 0 1316 rfl).2 (by decide)
  have hsret_bnd_lem : ptsToUninit sretPtr 0x22 ⊢ ⌜sretPtr.toNat + 0x22 ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 0x22 :=
    AtomSep.assert_pure_left (Entails.trans (AtomSep.ptsToUninit_va_bound (by decide))
      (AtomSep.pure_elim fun h => AtomSep.pure_intro (Nat.le_trans h (by decide))))
  ir_sep_rw [spqrOnceStorageInv_align8 pl, hsret_bnd_lem]
  ir_pure_left hsret_b
  ir_pure_left halign_stor
  ir_sep_rw [hctx]
  exact irReaches_ret0_noTail (post1 := pnRetPost postGoalSep ab) (hret0 := by decide) (hmono0 := Entails.rfl)
    (VDec.IR.IRReaches.conseq (by dsimp only [PolyNextChunkVDecBase.pnIR]; cases enc.s <;> { dsimp only; sep_cancel })
      (ir_entry_0 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab postGoalSep
        selfPtr sretPtr pad0 pad1 enc physAvail slotsAvail hpl halign_stor hab0_b hself_bnd hsret_b hpad0
        hwf hbnd hphys hslots hpost))

/-- Atom-level `AbiCallOk` for `<PolyEncoder as Encoder>::next_chunk` (`polyEncoderNextChunkAtom`). -/
theorem poly_encoder_next_chunk_atom_ok [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (hbnd : PolyEncoderNextChunkBound enc physAvail) :
    AbiCallOk onExit (pl.atomAddr polyEncoderNextChunkAtom.id) ctx
      (polyEncoderNextChunkSpec m selfPtr sretPtr enc
        physAvail slotsAvail allocSN deallocSN reallocSN
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0_align
  dsimp only [polyEncoderNextChunkSpec]
  conv => arg 3; unfold PolyEncoderOwn; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Reaches.exists_left; intro pad0; apply Reaches.exists_left; intro pad1
  refine Reaches.assert_pure
    (φ := (rb0.x0 = selfPtr ∧ rb0.x8 = sretPtr) ∧
          (selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad0.length = 4 ∧ pad1.length = 4) ∧
          (PolyEncoderNextChunkMaxOk enc ∧ nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail))
    (by sep_cancel) fun ⟨⟨hx0, hx8⟩, ⟨hself_bnd, hpad0, hpad1⟩, ⟨hwf, hphys, hslots⟩⟩ => ?_
  have hout_wf := polyNextChunkVal_wf hwf
  have hrepack_enc :
      pnCorePost m selfPtr sretPtr pad0 pad1 enc physAvail slotsAvail lseAddr dqLse lseFlag hwcapInv ⊢
      PolyEncoderOwn m.Block selfPtr .full (polyNextChunkVal enc).1 ∗
      ChunkOwn sretPtr .full (polyNextChunkVal enc).2 ∗
      (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (physAvail - nextChunkPhysCost enc) (slotsAvail - nextChunkSlotsCost enc)) := by
    have hidx_out := polyNextChunkVal_idx enc
    unfold pnCorePost PolyEncoderOwn; rw [hidx_out]
    cases hs_out : (polyNextChunkVal enc).1.s with
    | points pts' =>
      rw [hs_out] at hout_wf; dsimp only at hout_wf
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad0))
      dsimp only; refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad1))
      rw [eq_true (And.intro hself_bnd (And.intro hpad0 hpad1)), eq_true hout_wf,
          AtomSep.pure_true, AtomSep.emp_sepConj, AtomSep.emp_sepConj]
      sep_perm
    | polys polys' =>
      rw [hs_out] at hout_wf; dsimp only at hout_wf
      let pad0' := match enc.s with | .points _ => leBytes32 0#32 | .polys _ => pad0
      have hpad0' : pad0'.length = 4 := by dsimp only [pad0']; cases enc.s <;> [rfl; exact hpad0]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad0'))
      dsimp only; refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad1))
      rw [eq_true (And.intro hself_bnd (And.intro hpad0' hpad1)), eq_true hout_wf,
          AtomSep.pure_true, AtomSep.emp_sepConj, AtomSep.emp_sepConj]
      sep_perm
  have hcore := poly_encoder_next_chunk_pad_core_ok hpl hctx hdeps hcpu
    selfPtr sretPtr pad0 pad1 enc physAvail slotsAvail _ hrepack_enc
    rb0 (nextChunkStackNeed allocSN deallocSN reallocSN hwcapStackNeed) hsp0_align (Nat.le_refl _)
  refine Reaches.mono_pre ?_ hcore
  dsimp only [pnPadCoreSpec]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨hx0, hx8, hself_bnd, hpad0, hwf, hbnd, hphys, hslots⟩ Entails.rfl))))
  cases enc.s <;> { dsimp only; sep_cancel }

/-- Exported symbol-level `AbiCallOk` for **Export 17** `spqrPolyEncoderNextChunkSym`
(`polyEncoderNextChunkSpec`, definitionally equal to `ChunkedSend.polyEncoderNextChunkPtrSpec`). -/
theorem spqr_poly_encoder_next_chunk_sym_ok [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (hbnd : PolyEncoderNextChunkBound enc physAvail) :
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkSpec m selfPtr sretPtr enc
        physAvail slotsAvail allocSN deallocSN reallocSN
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) := by
  rw [hpl.sym_next_chunk]
  exact poly_encoder_next_chunk_atom_ok m selfPtr sretPtr enc
    physAvail slotsAvail allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
    hpl hctx hdeps hcpu hbnd

/-- `ChunkedSend.polyEncoderNextChunkPtrSpec` form with `PolyEncoderNextChunkBound` bundled inside `extraPre`. -/
theorem spqr_poly_encoder_next_chunk_chunked_ok [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv) :
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkPtrSpec m.Block selfPtr sretPtr enc
        (polyNextChunkVal enc).1 (polyNextChunkVal enc).2
        (⌜PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc physAvail ∧
          nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail⌝ ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ m.Heap physAvail slotsAvail)
        (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap (physAvail - nextChunkPhysCost enc) (slotsAvail - nextChunkSlotsCost enc))
        (nextChunkStackNeed allocSN deallocSN reallocSN hwcapStackNeed)) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0_align
  dsimp only [polyEncoderNextChunkPtrSpec]
  refine Reaches.assert_pure
    (φ := PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc physAvail ∧
          nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail)
    (by sep_cancel) fun ⟨hwf, hbnd, hp, hs⟩ => ?_
  have hdrop :
      (⌜PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc physAvail ∧
         nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail⌝ ∗
       ptsToU8 lseAddr dqLse lseFlag) ⊢
      ⌜PolyEncoderNextChunkMaxOk enc ∧ nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag :=
    pure_sepConj_elim_left fun _ => pure_sepConj_intro_left ⟨hwf, hp, hs⟩ Entails.rfl
  refine Reaches.mono_pre (by dsimp only [polyEncoderNextChunkSpec]; sep_rw [hdrop]; sep_cancel)
    (spqr_poly_encoder_next_chunk_sym_ok m selfPtr sretPtr enc
      physAvail slotsAvail allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      hpl hctx hdeps hcpu hbnd rb0 _ hsp0_align (Nat.le_refl _))

/-- 64-bit discriminant (`PolyEncoderTag64Own`) contract for `<PolyEncoder as Encoder>::next_chunk`. -/
@[expose] def polyEncoderNextChunkTag64Spec (m : MallocngIface onExit pl)
    (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) : AbiSpec where
  stackNeed := nextChunkStackNeed allocSN deallocSN reallocSN hwcapStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr⌝ ∗
    PolyEncoderTag64Own m.Block selfPtr .full enc ∗
    ptsToUninit sretPtr 0x22 ∗
    (⌜PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc physAvail ∧
      nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail⌝ ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap physAvail slotsAvail)
  post := fun _ _ =>
    PolyEncoderTag64Own m.Block selfPtr .full (polyNextChunkVal enc).1 ∗
    ChunkOwn sretPtr .full (polyNextChunkVal enc).2 ∗
    (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap (physAvail - nextChunkPhysCost enc) (slotsAvail - nextChunkSlotsCost enc))

#derive_abi_frames polyEncoderNextChunkTag64Spec

/-- Exported `PolyEncoderTag64Own` `AbiCallOk` for **Export 17** `spqrPolyEncoderNextChunkSym`. -/
theorem spqr_poly_encoder_next_chunk_tag64_sym_ok [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv) :
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkTag64Spec m selfPtr sretPtr enc
        physAvail slotsAvail allocSN deallocSN reallocSN
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) := by
  rw [hpl.sym_next_chunk]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0_align
  dsimp only [polyEncoderNextChunkTag64Spec]
  conv => arg 3; unfold PolyEncoderTag64Own; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Reaches.exists_left; intro pad1
  refine Reaches.assert_pure
    (φ := (rb0.x0 = selfPtr ∧ rb0.x8 = sretPtr) ∧ (selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4) ∧
          (PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc physAvail ∧
           nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail))
    (by sep_cancel) fun ⟨⟨hx0, hx8⟩, ⟨hself_bnd, hpad1⟩, ⟨hwf, hbnd, hphys, hslots⟩⟩ => ?_
  have hout_wf := polyNextChunkVal_wf hwf
  have hrepack_t64 :
      pnCorePost m selfPtr sretPtr (leBytes32 0#32) pad1 enc physAvail slotsAvail lseAddr dqLse lseFlag hwcapInv ⊢
      PolyEncoderTag64Own m.Block selfPtr .full (polyNextChunkVal enc).1 ∗
      ChunkOwn sretPtr .full (polyNextChunkVal enc).2 ∗
      (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (physAvail - nextChunkPhysCost enc) (slotsAvail - nextChunkSlotsCost enc)) := by
    have hidx_out := polyNextChunkVal_idx enc
    unfold pnCorePost PolyEncoderTag64Own; rw [hidx_out]
    cases hs_out : (polyNextChunkVal enc).1.s with
    | points pts' =>
      rw [hs_out] at hout_wf; dsimp only at hout_wf
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad1))
      dsimp only; rw [ptsToU64_eq_u32_pad0 selfPtr 0#32 0#64,
        eq_true (And.intro hself_bnd hpad1), eq_true hout_wf, AtomSep.pure_true, AtomSep.emp_sepConj, AtomSep.emp_sepConj]
      sep_perm
    | polys polys' =>
      rw [hs_out] at hout_wf; dsimp only at hout_wf
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad1))
      dsimp only
      cases enc.s <;> dsimp only <;>
        (rw [ptsToU64_eq_u32_pad0 selfPtr 1#32 1#64,
          eq_true (And.intro hself_bnd hpad1), eq_true hout_wf, AtomSep.pure_true, AtomSep.emp_sepConj, AtomSep.emp_sepConj];
         sep_perm)
  have hcore := poly_encoder_next_chunk_pad_core_ok hpl hctx hdeps hcpu
    selfPtr sretPtr (leBytes32 0#32) pad1 enc physAvail slotsAvail _ hrepack_t64
    rb0 (nextChunkStackNeed allocSN deallocSN reallocSN hwcapStackNeed) hsp0_align (Nat.le_refl _)
  refine Reaches.mono_pre ?_ hcore
  dsimp only [pnPadCoreSpec]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨hx0, hx8, hself_bnd, rfl, hwf, hbnd, hphys, hslots⟩ Entails.rfl))))
  cases enc.s <;> dsimp only
  · rw [ptsToU64_eq_u32_pad0 selfPtr 0#32 0#64]; sep_cancel
  · rw [ptsToU64_eq_u32_pad0 selfPtr 1#32 0x1#64]; sep_cancel

end Top

end LibsignalBinary.Proofs.Spqr.PolyNextChunk
