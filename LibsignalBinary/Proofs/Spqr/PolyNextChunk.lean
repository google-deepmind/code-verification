/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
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
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd
import GeneratedLean.SpqrAtoms
import GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp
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
open GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp (
  spqrPolyNextChunk_cc spqrPolyNextChunk_ccTable spqrPolyNextChunk_hints
  spqrPolyNextChunk_l2 spqrPolyNextChunk_lowerSoundWith_liveVeneers
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase (
  pnEntrySym pnProg pnMaxCalleeStack pnStackOf pnSymAddr pnExt pnExt_sound
  pnLiveVeneers_of_placement pnCorePost pnRetPost
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecConv (v5_entry_0)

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

private theorem pnProgLinked [SepPersistent ctx]
    {allocSN deallocSN reallocSN hwcapStackNeed : Nat}
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapInv : SepProp}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv) :
    ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx pnProg
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      (pnStackOf allocSN deallocSN reallocSN hwcapStackNeed) .sysv where
  extSound := pnExt_sound m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
    hpl hctx hdeps hcpu
  fnLower := by
    intro sym mf cc envCtx hLookup hCc hSym hInd hTab hCalls
    dsimp only [pnProg, ProofLib.Core.V5.MidProg.add, ProofLib.Core.V5.MidProg.empty] at hLookup
    split at hLookup
    · rename_i hsym_eq
      subst hsym_eq
      have hmf := (Option.some.inj hLookup).symm
      subst hmf
      have hcc_eq : cc = spqrPolyNextChunk_cc := Option.some.inj (hCc.symm.trans rfl)
      subst hcc_eq
      have hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl :=
        Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
      dsimp only [pnExt, pnSymAddr, pnStackOf, pnEntrySym]
      refine spqrPolyNextChunk_lowerSoundWith_liveVeneers onExit pl ctx envCtx
        (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed)
        (fun _ => pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed)
        hcode (pnLiveVeneers_of_placement hpl) (fun _ _ => Nat.le_refl _) ?_ ?_ ?_
      · intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [spqrPolyNextChunk_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨rfl, ?_⟩ <;>
          (have hc := hCalls _ _ calleeCc sig spec hcc
             (by simpa [pnStackOf] using hsig) hcall;
           dsimp only [pnExt, pnSymAddr] at hc;
           first | (rw [AtomSep.ObjLink.LinkPlacement.resolveTarget_sym_zero]; exact hc)
                 | (rw [AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero]; exact hc)
                 | exact hc)
      · intro desc hmem
        rw [hSym]
        simp only [spqrPolyNextChunk_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only [pnExt, pnSymAddr];
           first | (rw [AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero]; rfl)
                 | (dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase];
                    rw [BitVec.add_zero]; rfl))
      · intro desc hmem
        rw [hSym]
        simp only [spqrPolyNextChunk_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only [pnExt, pnSymAddr];
           rw [AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero,
             show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl)
    · cases hLookup

private theorem pnFrameChunks_ab1 {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hLayout : ProofLib.Arm64.V4.FrameChunksAbLayout
      spqrPolyNextChunk_hints.frameSize spqrPolyNextChunk_hints.chunks ab) :
    ab 1 = ab 0 + 1336#64 := by
  rcases hLayout with ⟨sp0, _, rfl⟩
  have hoff : ProofLib.Arm64.V4.frameChunksAbOffsetAux
      (-(spqrPolyNextChunk_hints.frameSize : Int)) spqrPolyNextChunk_hints.chunks 1 = some (-120) := by decide
  have hrel := ProofLib.Arm64.V4.frameChunksAb_satisfies_rel sp0
    spqrPolyNextChunk_hints.frameSize spqrPolyNextChunk_hints.chunks 1 (-120) hoff
  have hdiff : BitVec.ofInt 64 (-120 - ProofLib.Arm64.V4.frameChunksLocalBaseOff
      spqrPolyNextChunk_hints.frameSize spqrPolyNextChunk_hints.chunks) = 1336#64 := by decide
  rw [hdiff] at hrel
  exact hrel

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
  let ext := pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
  let sn := pnStackOf allocSN deallocSN reallocSN hwcapStackNeed
  let abi := pnPadCoreSpec m selfPtr sretPtr pad0 pad1 enc physAvail slotsAvail
    allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv postGoalSep
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        match args with
        | [.int .w64 sretW, .int .w64 selfW] =>
          ⌜selfW = selfPtr ∧ sretW = sretPtr ∧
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
        | _ => ⌜False⌝
      post := fun _ _ => postGoalSep }
  have hLinked := pnProgLinked hpl hctx hdeps hcpu
  have hCore : AbiCallOk onExit (ext.symAddr pnEntrySym) ctx
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec spqrPolyNextChunk_cc (sn pnEntrySym) v4Spec) .sysv := by
    refine ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_ctx (sym := pnEntrySym) (ccId := 0)
      (cc := spqrPolyNextChunk_cc) (tp := 0#64) (spec := v4Spec)
      hLinked rfl (sig := AtomSep.ABI.V2.CallSig.sret 1 (sn pnEntrySym) .sysv) rfl fun args => ?_
    dsimp only [v4Spec]
    split
    · rename_i sretW selfW
      refine ProofLib.Core.V5.wpProgCall_enter (A := ProofLib.Arm64.V4.arm64V4Arch)
        (mf := { cc := 0, fn := spqrPolyNextChunk_l2,
                 abPred := ProofLib.Arm64.V4.FrameChunksAbLayout spqrPolyNextChunk_hints.frameSize spqrPolyNextChunk_hints.chunks })
        (hLookup := rfl) (hCc := rfl) fun ab hLayout => ?_
      have hab1 : ab 1 = ab 0 + 1336#64 := pnFrameChunks_ab1 hLayout
      have hsret_bnd_lem : ptsToUninit sretPtr 0x22 ⊢
          ⌜sretPtr.toNat + 0x22 ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 0x22 :=
        AtomSep.assert_pure_left (Entails.trans (AtomSep.ptsToUninit_va_bound (by decide))
          (AtomSep.pure_elim fun h => AtomSep.pure_intro (Nat.le_trans h (by decide))))
      have hallocas : spqrPolyNextChunk_l2.allocas = [{ size := 1328, align := 16 }, { size := 8, align := 8 }] := rfl
      dsimp only [ProofLib.Core.V5.midAllocaRes]
      rw [hallocas]
      dsimp only [ProofLib.Core.V5.midAllocaResAux,
        ProofLib.Arm64.V4.arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
      change (_ ∗ _) ⊢ ProofLib.V4.wpFnTerm _ _ _ _ _ _ (fun _ => |==> (_ ∗ _)) (fun _ => |==> (_ ∗ _)) _ _
      rw [hab1]
      refine Entails.trans (by sep_perm)
        (pure_sepConj_elim_left (φ := selfW = selfPtr ∧ sretW = sretPtr ∧
            selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad0.length = 4 ∧
            PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc physAvail ∧
            nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail)
          fun ⟨hself_eq, hsret_eq, hself_bnd, hpad0, hwf, hbnd, hphys, hslots⟩ => ?_)
      subst selfW sretW
      refine Entails.trans (by sep_perm)
        (pure_sepConj_elim_left (φ := (ab 0).toNat + 1328 ≤ 2 ^ 64) fun hab0_b => ?_)
      refine Entails.trans (by sep_perm)
        (pure_sepConj_elim_left (φ := (ab 0 + 1336#64).toNat + 8 ≤ 2 ^ 64) fun hab1_b => ?_)
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (spqrOnceStorageInv_align8 pl)) ?_)
      refine Entails.trans (by sep_perm)
        (pure_sepConj_elim_left (φ := (pl.atomAddr storageAtom.id).toNat % 8 = 0) fun halign_stor => ?_)
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hsret_bnd_lem) ?_)
      refine Entails.trans (by sep_perm)
        (pure_sepConj_elim_left (φ := sretPtr.toNat + 0x22 ≤ 2 ^ 64) fun hsret_b => ?_)
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hctx) ?_)
      dsimp only [ProofLib.V4.wpFnTerm]
      have hpost' : (pnCorePost m selfPtr sretPtr pad0 pad1 enc physAvail slotsAvail
          lseAddr dqLse lseFlag hwcapInv ∗ ptsToUninit (ab 0 + 1336#64) 8) ⊢
          (postGoalSep ∗ ptsToUninit (ab 0 + 1336#64) 8) :=
        sepConj_mono_left _ hpost
      have hcore := v5_entry_0 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv ab (postGoalSep ∗ ptsToUninit (ab 0 + 1336#64) 8)
        selfPtr sretPtr pad0 pad1 enc physAvail slotsAvail
        hpl halign_stor hab0_b hself_bnd hsret_b hpad0 hwf hbnd hphys hslots hpost'
      have hret_mono : ∀ vs : List ProofLib.V4.Val,
          pnRetPost (postGoalSep ∗ ptsToUninit (ab 0 + 1336#64) 8) ab vs ⊢
          |==> ((⌜(ab 0).toNat + 1328 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1328 ∗
                 ⌜(ab 0 + 1336#64).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0 + 1336#64) 8 ∗
                 AtomSep.emp) ∗ postGoalSep) := fun _ =>
        AtomSep.bupd_mono (Entails.trans (by sep_perm)
          (sepConj_mono_left _ (pure_sepConj_intro_left hab0_b
            (sepConj_mono_right _ (pure_sepConj_intro_left hab1_b Entails.rfl)))))
      refine Entails.trans ?_ (Entails.trans hcore
        (ProofLib.Arm64.V5.wpBlockTerm_mono_sep hret_mono hret_mono))
      cases enc.s <;> { dsimp only; sep_cancel }
    · exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
  rw [AbiCallOk.def_iff] at hCore ⊢
  intro rb cap hsp hcap
  have hStack : sn pnEntrySym ≤ abi.stackNeed := by
    simp only [sn, pnStackOf, pnEntrySym, pnMaxCalleeStack, abi, pnPadCoreSpec, nextChunkStackNeed, spqrPolyNextChunk_hints]
    omega
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, abi, pnPadCoreSpec,
        ProofLib.Arm64.V4.readCallConvArgs, spqrPolyNextChunk_cc,
        ProofLib.Arm64.V4.Arm64Loc.readMachineRegs, List.map]
      exact Entails.rfl))))
    (fun _ => Entails.rfl)
    (hCore rb cap hsp (Nat.le_trans hStack hcap))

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
