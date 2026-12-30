/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import

import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5ChunkedRecvEkHdrDecomp
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `HeaderSent::recv_ct1_chunk` Contract (`ChunkedRecvEkHdrSent`)

Proves the `0-sorry` `AbiCallOk` contract `header_sent_recv_ct1_chunk_ok` for
`HeaderSent::recv_ct1_chunk` (`headerSentRecvCt1ChunkAtom`) via ProofLib V5
(`GeneratedLean.VDec.SpqrV5ChunkedRecvEkHdrDecomp`) in [LibsignalBinary](../../../README.md),
re-exported from `ChunkedRecvEkSimple`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent

open AsmCore (leBytes64 leBytes128 word128OfBytesLE)
open AsmCore.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac SepPersistent SepProp emp ptsTo ptsToU64 ptsToUninit)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1
  (Chunk Epoch MlKem PolyDecoder SortedSetPt spqrAuthApi spqrPolyApi)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk (HeaderSentRecvChunk)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs
  (HeaderSentRecvCt1OutOwn headerSentRecvCt1ChunkSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement
  (DecoderRecvWf SpqrRecvCodeCtx SpqrRecvPlacement dropGlueSortedSet16Atom
   headerSentRecvCt1ChunkAtom)
open LibsignalBinary.Proofs.Spqr.Defs
  (AuthenticatorOwn ChunkOwn PolyDecoderOwn PolyEncoderOwn SortedSetSliceOwn SpqrByteVecOwn
   SpqrOptByteVecOwn extMemcpySym spqrPolyDecoderAddChunkSym spqrPolyDecoderDecodedMsgSym
   vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.PolyBase (PolyDecoderWf)
open LibsignalBinary.Proofs.Spqr.StatesDefs
  (ChunkedCt1ReceivedOwn ChunkedHeaderSentOwn UnchunkedEkSentCt1ReceivedOwn UnchunkedEkSentOwn)
open ProofLib.Arm64.V4
  (Arm64AbiLowerSoundTermNoTpidrWith Arm64EnvCtx Arm64Loc AtomLiveVeneersLoaded
   aapcs64CallConv aapcs64Sret
   arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers arm64V4Arch
   atomLiveVeneersLoaded_of_relocs callConvToCallSig? fnUsesTlsBase)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5
  (Arm64ExtSound Arm64ProgLinked aapcs64GprVals abiCallOk_of_wpProgCall_gpr
   abiCallOk_seam_fnSpecAt arm64ProgLinked_add arm64ProgLinked_empty
   mkV4SretSpec wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr0_bupd
   wpProgOps_call_ext_gpr1 wpProgOps_call_ext_gpr1_bupd wpProgOps_call_ext_sret)
open ProofLib.Core.V5 (MidProg)
open ProofLib.V4 (CallConvId SymId V4CallSpec Val)
open VerifiedLibraries.Mallocng (MallocngIface)

open GeneratedLean.VDec.SpqrV5ChunkedRecvEkHdrDecomp
  (spqrChunkedRecvEkHdr_atom_ok spqrChunkedRecvEkHdr_cc spqrChunkedRecvEkHdr_ccTable
   spqrChunkedRecvEkHdr_hints spqrChunkedRecvEkHdr_l1 spqrChunkedRecvEkHdr_l2)
open scoped LibsignalBinary.Proofs.Common.FastSep

@[expose] public def hdrSentPhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkPhysNeed + deps.decodedMsgPhysNeed self.receiving_ct1.ptsNeeded

@[expose] public def hdrSentSlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed self.receiving_ct1.ptsNeeded

@[expose] public def hdrSentStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  0x620 + Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN deps.dropSortedSet16SN)

/-! ### V5 Program, External Call Specs, and Linking -/

private def hdrSentSym : SymId := 10

private def hdrSentProg : MidProg :=
  MidProg.add MidProg.empty hdrSentSym
    { fn := spqrChunkedRecvEkHdr_l2
      cc := 0
      abPred := ProofLib.Arm64.V4.FrameChunksAbLayout
        spqrChunkedRecvEkHdr_hints.frameSize spqrChunkedRecvEkHdr_hints.chunks }

private def hdrSentSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr extMemcpySym
  | 1 => pl.symAddr spqrPolyDecoderAddChunkSym
  | 2 => pl.symAddr spqrPolyDecoderDecodedMsgSym
  | 3 => pl.atomAddr dropGlueSortedSet16Atom.id
  | 4 => pl.resolveTarget (.atom { unit := "spqr", idx := 413 } 0) 0
  | 5 => pl.symAddr "_RINvNtCs2kXltWtc1W_4core9panicking13assert_failedyyEB4_"
  | 10 => pl.atomAddr headerSentRecvCt1ChunkAtom.id
  | _ => 0#64

private def hdrSentStackOf {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : SymId → Nat
  | 0 => 0
  | 1 => deps.addChunkSN
  | 2 => deps.decodedMsgSN
  | 3 => deps.dropSortedSet16SN
  | 10 => hdrSentStackNeed deps
  | _ => 0

private def memcpyV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun xs => match xs with
      | [dst, src, len] =>
        ⌜srcBs.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧
          src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst len.toNat ∗ ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [r0] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
      | _, _ => ⌜False⌝)

private def addChunkV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac) (dec dec' : PolyDecoder) (chunk : Chunk)
    (pa sa physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 0
    (fun xs => match xs with
      | [sP, cP] =>
        ⌜sP = selfPtr ∧ cP = chunkPtr ∧ dec.addChunk chunk = .ok dec' ∧ PolyDecoderWf dec ∧
          selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
          chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
        PolyDecoderOwn block selfPtr .full dec ∗ ChunkOwn chunkPtr dqChunk chunk ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      ∃ₛ pa' sa' : Nat,
        ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa' ∧
          PolyDecoderWf dec' ∧ dec'.ptsNeeded = dec.ptsNeeded⌝ ∗
        PolyDecoderOwn block selfPtr .full dec' ∗ ChunkOwn chunkPtr dqChunk chunk ∗ heap pa' sa')

private def decodedMsgV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac) (dec : PolyDecoder)
    (optMsg : Option (List (BitVec 8))) (pa sa physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  mkV4SretSpec 3 1
    (fun sr xs => match xs with
      | [sP] =>
        ⌜sP = selfPtr ∧ sr = sretPtr ∧ dec.decodedMessage = .ok optMsg ∧ DecoderRecvWf dec ∧
          selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
          sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
          physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
        ptsToUninit sretPtr 24 ∗ PolyDecoderOwn block selfPtr dqDec dec ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      ∃ₛ pa' sa' : Nat,
        ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        SpqrOptByteVecOwn block sretPtr .full optMsg ∗
        PolyDecoderOwn block selfPtr dqDec dec ∗ heap pa' sa')

private def dropSortedSet16V4Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sets : List SortedSetPt)
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 4 1 0
    (fun xs => match xs with
      | [p] =>
        ⌜p = ptr ∧ ptr.toNat + 0x180 ≤ 2 ^ 64⌝ ∗
        SortedSetSliceOwn block ptr .full sets ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      ∃ₛ pa' : Nat, ⌜pa ≤ pa'⌝ ∗ ptsToUninit ptr 0x180 ∗ heap pa' sa)

private def hdrSentExtCalls {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) :
    SymId → CallConvId → V4CallSpec SepProp → Prop
  | 0, 1, sp => ∃ dq srcBs, sp = memcpyV4Spec dq srcBs
  | 1, 2, sp => ∃ selfP chunkP dqC dec dec' ch pa sa,
      sp = addChunkV4Spec m.Heap m.Block selfP chunkP dqC dec dec' ch pa sa
        deps.addChunkPhysNeed deps.addChunkSlotsNeed
  | 2, 3, sp => ∃ selfP sretP dqD dec optMsg pa sa,
      sp = decodedMsgV4Spec m.Heap m.Block selfP sretP dqD dec optMsg pa sa
        (deps.decodedMsgPhysNeed dec.ptsNeeded) (deps.decodedMsgSlotsNeed dec.ptsNeeded)
  | 3, 4, sp => ∃ ptr sets pa sa, sets.length = 16 ∧
      sp = dropSortedSet16V4Spec m.Heap m.Block ptr sets pa sa
  | _, _, _ => False

private def hdrSentExt {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Arm64EnvCtx where
  symAddr := hdrSentSymAddr pl
  callConvs := spqrChunkedRecvEkHdr_ccTable
  calls := hdrSentExtCalls deps
  callsInd := fun _ _ _ => False

private theorem hdrSent_cc0_eq :
    spqrChunkedRecvEkHdr_ccTable.lookup 0 = some spqrChunkedRecvEkHdr_cc := by decide +kernel
private theorem hdrSent_cc0 :
    spqrChunkedRecvEkHdr_ccTable.lookup 0 = some (aapcs64CallConv 4 0 0 0 false) := by decide +kernel
private theorem hdrSent_cc1 :
    spqrChunkedRecvEkHdr_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide +kernel
private theorem hdrSent_cc2 :
    spqrChunkedRecvEkHdr_ccTable.lookup 2 = some (aapcs64CallConv 2 0 0 0 false) := by decide +kernel
private theorem hdrSent_cc3 :
    spqrChunkedRecvEkHdr_ccTable.lookup 3 = some (aapcs64Sret 1) := by decide +kernel
private theorem hdrSent_cc4 :
    spqrChunkedRecvEkHdr_ccTable.lookup 4 = some (aapcs64CallConv 1 0 0 0 false) := by decide +kernel

private theorem hdrSentExt_sound {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) :
    Arm64ExtSound onExit ctx (hdrSentExt deps) (hdrSentStackOf deps) .sysv := by
  intro sym ccId cc sig sp hCall hCc hSig
  dsimp only [hdrSentExt] at hCall hCc ⊢
  rcases sym with _ | _ | _ | _ | _
  · rcases ccId with _ | _ | _
    · exact False.elim hCall
    · rcases hCall with ⟨dq, srcBs, rfl⟩
      rw [hdrSent_cc1] at hCc; cases hCc
      exact abiCallOk_seam_fnSpecAt hSig (Nat.le_refl 0)
        (fun _ => AtomSep.Entails.refl _) (fun _ _ => AtomSep.Entails.refl _)
        (deps.memcpy_ok dq srcBs)
    · exact False.elim hCall
  · rcases ccId with _ | _ | _ | _
    · exact False.elim hCall
    · exact False.elim hCall
    · rcases hCall with ⟨selfP, chunkP, dqC, dec, dec', ch, pa, sa, rfl⟩
      rw [hdrSent_cc2] at hCc; cases hCc
      exact abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _)
        (fun _ => AtomSep.Entails.refl _) (fun _ _ => AtomSep.Entails.refl _)
        (deps.poly_add_chunk_ok selfP chunkP dqC dec dec' ch pa sa)
    · exact False.elim hCall
  · rcases ccId with _ | _ | _ | _ | _
    · exact False.elim hCall
    · exact False.elim hCall
    · exact False.elim hCall
    · rcases hCall with ⟨selfP, sretP, dqD, dec, optMsg, pa, sa, rfl⟩
      rw [hdrSent_cc3] at hCc; cases hCc
      exact abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _)
        (fun _ => AtomSep.Entails.refl _) (fun _ _ => AtomSep.Entails.refl _)
        (deps.poly_decoded_msg_ok selfP sretP dqD dec optMsg pa sa)
    · exact False.elim hCall
  · rcases ccId with _ | _ | _ | _ | _ | _
    · exact False.elim hCall
    · exact False.elim hCall
    · exact False.elim hCall
    · exact False.elim hCall
    · rcases hCall with ⟨ptr, sets, pa, sa, hlen, rfl⟩
      rw [hdrSent_cc4] at hCc; cases hCc
      exact abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _)
        (fun _ => AtomSep.Entails.refl _) (fun _ _ => AtomSep.Entails.refl _)
        (deps.drop_sorted_set16_ok ptr sets pa sa hlen)
    · exact False.elim hCall
  · exact False.elim hCall

private def hdrSentAllowedVeneerOffsets : List Nat :=
  [0x64, 0x70, 0x7c, 0xe4, 0xf4, 0x108, 0x134, 0x15c, 0x16c, 0x1a0, 0x1c0]

private def hdrSentLiveRelocsCovered : Bool :=
  headerSentRecvCt1ChunkAtom.relocs.all fun r =>
    if (r.kind == .call26 || r.kind == .jump26) &&
       spqrChunkedRecvEkHdr_hints.blocks.any
         (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
      hdrSentAllowedVeneerOffsets.contains r.offset
    else true

private theorem hdrSentLiveRelocsCovered_true : hdrSentLiveRelocsCovered = true := by
  decide +kernel

private theorem hdrSent_liveVeneers {pl : LinkPlacement} (hpl : SpqrRecvPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded headerSentRecvCt1ChunkAtom spqrChunkedRecvEkHdr_hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have hAll := List.all_eq_true.mp hdrSentLiveRelocsCovered_true r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  have hl : spqrChunkedRecvEkHdr_hints.blocks.any
      (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  simp only [hk, hl, Bool.and_self, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hAll
  exact hpl.ven_hdr_sent r.offset hAll

private theorem hdrSent_codeLoaded {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded headerSentRecvCt1ChunkAtom pl := by
  refine AtomSep.Entails.trans hctx ?_
  unfold SpqrRecvCodeCtx; sep_frame

private theorem hdrSent_pres :
    ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ spqrChunkedRecvEkHdr_cc.preservedLocs :=
  fun _ h => h

private theorem hdrSent_noTls : fnUsesTlsBase spqrChunkedRecvEkHdr_l1 = false := by
  decide +kernel

private theorem hdrSentProg_linked {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m) :
    Arm64ProgLinked onExit ctx hdrSentProg (hdrSentExt deps) (hdrSentStackOf deps) .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty (hdrSentExt_sound deps))
    (cc := spqrChunkedRecvEkHdr_cc) hdrSent_cc0_eq ?_
  intro envCtx hSym _ _ hCalls
  have hCode : ctx ⊢ CodeAtomLoaded headerSentRecvCt1ChunkAtom pl := hdrSent_codeLoaded hctx
  have hCtxEmp : ctx ⊢ emp := by sep_frame
  have hVen : ctx ⊢ AtomLiveVeneersLoaded headerSentRecvCt1ChunkAtom spqrChunkedRecvEkHdr_hints pl :=
    AtomSep.Entails.trans hCtxEmp (hdrSent_liveVeneers hpl)
  have hLow1 :
      Arm64AbiLowerSoundTermNoTpidrWith onExit
        (pl.atomAddr headerSentRecvCt1ChunkAtom.id) ctx envCtx
        spqrChunkedRecvEkHdr_cc (hdrSentStackNeed deps) .sysv
        (ProofLib.Arm64.V4.FrameChunksAbLayout
          spqrChunkedRecvEkHdr_hints.frameSize spqrChunkedRecvEkHdr_hints.chunks)
        spqrChunkedRecvEkHdr_l1 := by
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
      onExit headerSentRecvCt1ChunkAtom pl ctx
      spqrChunkedRecvEkHdr_ccTable spqrChunkedRecvEkHdr_cc
      spqrChunkedRecvEkHdr_hints spqrChunkedRecvEkHdr_l1 envCtx
      (Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN deps.dropSortedSet16SN))
      (fun d => hdrSentStackOf deps d.sym)
      hdrSent_cc0_eq hdrSent_pres hdrSent_noTls
      hCode hVen spqrChunkedRecvEkHdr_atom_ok ?_ ?_ (hSyms := ?_)
    · intro d hd
      simp only [spqrChunkedRecvEkHdr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [hdrSentStackOf]
    · intro d calleeCc sig spec hd hccD hsigD hcallD
      have hccE : (hdrSentExt deps).callConvs.lookup d.ccId = some calleeCc := hccD
      have hWeak : pl.isUndefWeakTarget d.target = false := by
        simp only [spqrChunkedRecvEkHdr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl <;> rfl
      have hTarget : envCtx.symAddr d.sym = pl.resolveTarget d.target d.addend := by
        rw [hSym]
        simp only [spqrChunkedRecvEkHdr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · simp [hdrSentExt, hdrSentSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget, extMemcpySym]
        · simp [hdrSentExt, hdrSentSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget,
            spqrPolyDecoderAddChunkSym]
        · simp [hdrSentExt, hdrSentSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget,
            spqrPolyDecoderDecodedMsgSym]
        · simp [hdrSentExt, hdrSentSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget,
            dropGlueSortedSet16Atom]; rfl
        · simp [hdrSentExt, hdrSentSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget]
      have hFlav : d.flavor = .sysv := by
        simp only [spqrChunkedRecvEkHdr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hFlav] at hsigD
      refine ⟨hWeak, ?_⟩
      rw [← hTarget, hSym]
      exact hCalls d.sym d.ccId calleeCc sig spec hccE hsigD hcallD
    · intro s hs
      rw [hSym]
      simp only [spqrChunkedRecvEkHdr_hints, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl; rfl
  have hRef := ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased emp
    (inferInstance : SepPersistent emp) spqrChunkedRecvEkHdr_l1
    ProofLib.V4.L2.L2Hints.default
    (by intro _ r hr; cases hr) (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (ProofLib.V4.L2.raiseFn_meta .erased spqrChunkedRecvEkHdr_l1 .default).2.2
    hCtxEmp hRef hLow1

/-! ### Pure / SL Helpers & Call Wrappers -/

private theorem ptsTo_join_3 (p : BitVec 64) (a b c : List (BitVec 8))
    (ha : a.length = 48) (hb : b.length = 24) (hc : c.length = 8) :
    (ptsTo p .full a ∗ ptsTo (p + 48#64) .full b ∗ ptsTo (p + 72#64) .full c) =
      ptsTo p .full (a ++ b ++ c) := by
  have h1 : ptsTo p .full (a ++ b) = (ptsTo p .full a ∗ ptsTo (p + 48#64) .full b) := by
    rw [AtomSep.ptsTo_append (by omega), ha]
  have h2 : ptsTo p .full ((a ++ b) ++ c) =
      (ptsTo p .full (a ++ b) ∗ ptsTo (p + 72#64) .full c) := by
    rw [AtomSep.ptsTo_append (by simp [ha, hb, hc]), List.length_append, ha, hb]
  rw [h2, h1, AtomSep.sepConj_assoc]

private theorem ptsTo_80_to_5x16 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 80) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗
       ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 64#64) .full (bs.drop 64)) := by
  rw [LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase.ptsTo_split_at p bs 64 (by omega),
      LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase.ptsTo_64_to_4x16 p (bs.take 64) (by simp; omega)]
  simp only [List.take_take, List.drop_take, Nat.min_eq_left (by omega : 16 ≤ 64),
    Nat.min_eq_left (by omega : 16 ≤ 48), Nat.min_eq_left (by omega : 16 ≤ 32)]
  simp only [AtomSep.sepConj_assoc]

private theorem ptsTo_16_to_2x8 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 16) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 8) ∗ ptsTo (p + 8#64) .full (bs.drop 8)) :=
  LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase.ptsTo_split_at p bs 8 (by omega)

private theorem ptsTo_32_from_8_16_8 (p : BitVec 64) (a b c : List (BitVec 8))
    (ha : a.length = 8) (hb : b.length = 16) (hc : c.length = 8) :
    (ptsTo p .full a ∗ ptsTo (p + 8#64) .full b ∗ ptsTo (p + 24#64) .full c) =
      ptsTo p .full (a ++ b ++ c) := by
  have h1 : ptsTo p .full (a ++ b) = (ptsTo p .full a ∗ ptsTo (p + 8#64) .full b) := by
    rw [AtomSep.ptsTo_append (by omega), ha]
  have h2 : ptsTo p .full ((a ++ b) ++ c) =
      (ptsTo p .full (a ++ b) ∗ ptsTo (p + 24#64) .full c) := by
    rw [AtomSep.ptsTo_append (by simp [ha, hb, hc]), List.length_append, ha, hb]
  rw [h2, h1, AtomSep.sepConj_assoc]

private theorem ptsTo_32_to_2x16 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) :=
  LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase.ptsTo_split_at p bs 16 (by omega)

private theorem u64_pair_eq_ptsTo16 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
  change (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) = _
  rw [AtomSep.ptsTo_append (by simp)]; simp

private theorem polyDecoderOwn_pts_len (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderOwn block p .full dec ⊢
      ⌜dec.pts.length = 16⌝ ∗ PolyDecoderOwn block p .full dec := by
  unfold PolyDecoderOwn
  refine AtomSep.sepExists_elim fun pad => ?_
  refine AtomSep.pure_sepConj_elim_left fun h => ?_
  refine AtomSep.pure_sepConj_intro_left h.2.1 ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ pad)
  exact AtomSep.pure_sepConj_intro_left h (AtomSep.Entails.refl _)

private theorem polyDecoder_prepare_drop (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderOwn block p .full dec ⊢
      |==> (⌜dec.pts.length = 16⌝ ∗
        SortedSetSliceOwn block p .full dec.pts ∗ ptsToUninit (p + 0x180#64) 16) := by
  unfold PolyDecoderOwn
  refine AtomSep.sepExists_elim fun _pad => ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hpBnd, hlen16, _, hpadLen⟩ => ?_
  refine AtomSep.Entails.trans ?_
    (AtomSep.bupd_mono (AtomSep.pure_sepConj_intro_left hlen16 (AtomSep.Entails.refl _)))
  have h1 : ptsToU64 (p + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ⊢
      |==> ptsToUninit (p + 0x180#64) 8 := by
    change ptsTo (p + 0x180#64) .full (leBytes64 _) ⊢ _
    rw [show (8 : Nat) = (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)).length by simp]
    exact AtomSep.IPM.ptsTo_to_uninit (L := AtomSep.IPM.instIpmLogicAtomSep) _ _
  have h2 : AtomSep.ptsToU8 (p + 0x188#64) .full (if dec.isComplete = true then 1#8 else 0#8) ⊢
      |==> ptsToUninit (p + 0x188#64) 1 := by
    change ptsTo (p + 0x188#64) .full [_] ⊢ _
    exact AtomSep.IPM.ptsTo_to_uninit (L := AtomSep.IPM.instIpmLogicAtomSep) _ _
  have h3 : ptsTo (p + 0x189#64) .full _pad ⊢ |==> ptsToUninit (p + 0x189#64) 7 := by
    rw [← hpadLen]; exact AtomSep.IPM.ptsTo_to_uninit (L := AtomSep.IPM.instIpmLogicAtomSep) _ _
  have hTail :
      (ptsToU64 (p + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
       AtomSep.ptsToU8 (p + 0x188#64) .full (if dec.isComplete = true then 1#8 else 0#8) ∗
       ptsTo (p + 0x189#64) .full _pad) ⊢ |==> ptsToUninit (p + 0x180#64) 16 := by
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono h1
        (AtomSep.Entails.trans (AtomSep.sepConj_mono h2 h3) (AtomSep.bupd_sepConj _ _))) ?_
    refine AtomSep.Entails.trans (AtomSep.bupd_sepConj _ _) ?_
    refine AtomSep.bupd_mono ?_
    have s1 := AtomSep.ptsToUninit_split (p + 0x180#64) 8 8 (by bv_omega)
    have s2 := AtomSep.ptsToUninit_split (p + 0x188#64) 1 7 (by bv_omega)
    have a1 : (p + 0x180#64) + 8#64 = p + 0x188#64 := by bv_omega
    have a2 : (p + 0x188#64) + 1#64 = p + 0x189#64 := by bv_omega
    rw [show (16 : Nat) = 8 + 8 from rfl, s1, a1, show (8 : Nat) = 1 + 7 from rfl, s2, a2]
    exact AtomSep.Entails.refl _
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hTail) ?_
  exact AtomSep.bupd_frame_l _ _

private theorem encode_decode_w128 (bs : List (BitVec 8)) (h : bs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 bs))) = bs := by
  have htake : List.take 16 (List.drop 0 bs) = bs := by simp [h]
  rw [htake]; dsimp only [Val.decodeLE, Val.encodeLE]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp [h]

private theorem encode_decode_w64 (bs : List (BitVec 8)) (h : bs.length = 8) :
    Val.encodeLE .w64 (Val.decodeLE .w64 (List.take 8 (List.drop 0 bs))) = bs := by
  have htake : List.take 8 (List.drop 0 bs) = bs := by simp [h]
  rw [htake]; dsimp only [Val.decodeLE, Val.encodeLE]
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; simp [h]

private theorem sep_exists_l {α : Sort _} {Φ : α → SepProp} {P Q : SepProp}
    (h : ∀ x, Φ x ∗ P ⊢ Q) : (∃ₛ x, Φ x) ∗ P ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.sepExists_elim h

private theorem sep_bupd_elim {P Q : SepProp} (h : P ⊢ |==> Q) : (|==> P) ⊢ |==> Q := by
  rw [← AtomSep.bupd_trans Q]; exact AtomSep.bupd_mono h

private theorem bupd_ptsTo_len (p : BitVec 64) (bs : List (BitVec 8)) {n : Nat}
    (h : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  rw [← h]; exact AtomSep.IPM.ptsTo_to_uninit (L := AtomSep.IPM.instIpmLogicAtomSep) p bs

private theorem bupd_pair_uninit {P₁ P₂ Q₁ Q₂ : SepProp}
    (h1 : P₁ ⊢ |==> Q₁) (h2 : P₂ ⊢ |==> Q₂) : (P₁ ∗ P₂) ⊢ |==> (Q₁ ∗ Q₂) :=
  AtomSep.Entails.trans (AtomSep.sepConj_mono h1 h2) (AtomSep.bupd_sepConj Q₁ Q₂)

private theorem uninit_join (p : BitVec 64) (a b : Nat) (h : p.toNat + (a + b) ≤ 2 ^ 64)
    {q : BitVec 64} (hq : p + BitVec.ofNat 64 a = q) :
    (ptsToUninit p a ∗ ptsToUninit q b) = ptsToUninit p (a + b) := by
  rw [← hq]
  exact (AtomSep.ptsToUninit_split p a b (by omega)).symm

private theorem midAllocaRes_1504 (ab : ProofLib.V4.AllocaId → BitVec 64)
    (hbnd : (ab 0).toNat + 1504 ≤ 2 ^ 64) :
    ptsToUninit (ab 0) 1504 ⊢
      ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
        spqrChunkedRecvEkHdr_l2.allocas ab := by
  have halloc : spqrChunkedRecvEkHdr_l2.allocas = [{ size := 1504, align := 16 }] :=
    (ProofLib.V4.L2.raiseFn_meta .erased spqrChunkedRecvEkHdr_l1 .default).2.2
  rw [halloc]
  change ptsToUninit (ab 0) 1504 ⊢ ⌜(ab 0).toNat + 1504 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 1504 ∗ emp)
  rw [AtomSep.sepConj_emp]
  exact AtomSep.pure_sepConj_intro_left hbnd (AtomSep.Entails.refl _)

private theorem sep_open_reloc {sz : Nat} {P : BitVec 64 → SepProp}
    (ptr : BitVec 64) (hrel : LibsignalBinary.Proofs.Spqr.RelocOwn.Relocatable sz P)
    (hbnd : ptr.toNat + sz ≤ 2 ^ 64) {R Q : SepProp}
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H ⊢ P dst)) →
      ptsTo ptr .full bs ∗ H ∗ R ⊢ Q) :
    P ptr ∗ R ⊢ Q := by
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono (hrel ptr hbnd) (AtomSep.Entails.refl _)) ?_
  refine sep_exists_l fun bs => sep_exists_l fun H => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hlen, hrep⟩ => ?_
  rw [AtomSep.sepConj_assoc]; exact hk bs H hlen hrep

private theorem hdrSent_call_memcpy {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {deps : SpqrRecvDeps F K onExit pl ctx m}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp}
    {dst src len : BitVec 64} {bs : List (BitVec 8)} {Frame : SepProp}
    (hArgs : ProofLib.V4.envGetList env argVars = [dst, src, len].map (Val.int .w64))
    (hLen : bs.length = len.toNat) (hDst : dst.toNat + len.toNat ≤ 2 ^ 64)
    (hSrc : src.toNat + len.toNat ≤ 2 ^ 64)
    (hCont : ∀ r0 : BitVec 64,
      ((ptsTo dst .full bs ∗ ptsTo src .full bs ∗ ⌜r0 = dst⌝) ∗ Frame) ⊢
      ProofLib.V4.wpOps
        (ProofLib.Core.V5.progArch arm64V4Arch .erased hdrSentProg (hdrSentExt deps) cfg (fun o _ => onExit o))
        .erased (hdrSentExt deps) cfg ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    ((ptsToUninit dst len.toNat ∗ ptsTo src .full bs) ∗ Frame) ⊢
      ProofLib.V4.wpOps
        (ProofLib.Core.V5.progArch arm64V4Arch .erased hdrSentProg (hdrSentExt deps) cfg (fun o _ => onExit o))
        .erased (hdrSentExt deps) cfg ab (fun o _ => onExit o) (.call 0 1 argVars :: rest) env k :=
  wpProgOps_call_ext_gpr1 (xs := [dst, src, len])
    (preFn := fun xs => match xs with
      | [d, s, l] =>
        ⌜bs.length = l.toNat ∧ d.toNat + l.toNat ≤ 2 ^ 64 ∧ s.toNat + l.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit d l.toNat ∗ ptsTo s .full bs
      | _ => ⌜False⌝)
    (postFn := fun xs rs => match xs, rs with
      | [d, s, _], [r0] => ptsTo d .full bs ∗ ptsTo s .full bs ∗ ⌜r0 = d⌝
      | _, _ => ⌜False⌝)
    rfl ⟨.full, bs, rfl⟩ hArgs rfl
    (AtomSep.sepConj_mono
      (AtomSep.pure_sepConj_intro_left ⟨hLen, hDst, hSrc⟩ (AtomSep.Entails.refl _))
      (AtomSep.Entails.refl _))
    hCont

private theorem hdrSent_call_memcpy_bupd {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {deps : SpqrRecvDeps F K onExit pl ctx m}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp}
    {dst src len : BitVec 64} {bs : List (BitVec 8)} {Pre Frame : SepProp}
    (hArgs : ProofLib.V4.envGetList env argVars = [dst, src, len].map (Val.int .w64))
    (hLen : bs.length = len.toNat) (hDst : dst.toNat + len.toNat ≤ 2 ^ 64)
    (hSrc : src.toNat + len.toNat ≤ 2 ^ 64)
    (hPre : Pre ⊢ |==> ((ptsToUninit dst len.toNat ∗ ptsTo src .full bs) ∗ Frame))
    (hCont : ∀ r0 : BitVec 64,
      ((ptsTo dst .full bs ∗ ptsTo src .full bs ∗ ⌜r0 = dst⌝) ∗ Frame) ⊢
      ProofLib.V4.wpOps
        (ProofLib.Core.V5.progArch arm64V4Arch .erased hdrSentProg (hdrSentExt deps) cfg (fun o _ => onExit o))
        .erased (hdrSentExt deps) cfg ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢
      ProofLib.V4.wpOps
        (ProofLib.Core.V5.progArch arm64V4Arch .erased hdrSentProg (hdrSentExt deps) cfg (fun o _ => onExit o))
        .erased (hdrSentExt deps) cfg ab (fun o _ => onExit o) (.call 0 1 argVars :: rest) env k :=
  wpProgOps_call_ext_gpr1_bupd (xs := [dst, src, len])
    (preFn := fun xs => match xs with
      | [d, s, l] =>
        ⌜bs.length = l.toNat ∧ d.toNat + l.toNat ≤ 2 ^ 64 ∧ s.toNat + l.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit d l.toNat ∗ ptsTo s .full bs
      | _ => ⌜False⌝)
    (postFn := fun xs rs => match xs, rs with
      | [d, s, _], [r0] => ptsTo d .full bs ∗ ptsTo s .full bs ∗ ⌜r0 = d⌝
      | _, _ => ⌜False⌝)
    rfl ⟨.full, bs, rfl⟩ hArgs rfl
    (AtomSep.Entails.trans hPre
      (AtomSep.bupd_mono (AtomSep.sepConj_mono
        (AtomSep.pure_sepConj_intro_left ⟨hLen, hDst, hSrc⟩ (AtomSep.Entails.refl _))
        (AtomSep.Entails.refl _))))
    hCont

private theorem selfPtr_to_uninit (selfPtr : BitVec 64)
    (bsEk bsUc u0 u1 u2 u3 u4 bsDec : List (BitVec 8))
    (hLenEk : bsEk.length = 400) (hLenUc : bsUc.length = 80) (hLenDec : bsDec.length = 400)
    (hu0 : bsUc.take 16 = u0) (hu1 : (bsUc.drop 16).take 16 = u1)
    (hu2 : (bsUc.drop 32).take 16 = u2) (hu3 : (bsUc.drop 48).take 16 = u3)
    (hu4 : bsUc.drop 64 = u4) :
    (ptsTo selfPtr .full bsEk ∗
     ptsTo (selfPtr + 0x190#64) .full u0 ∗ ptsTo (selfPtr + 0x1a0#64) .full u1 ∗
     ptsTo (selfPtr + 0x1b0#64) .full u2 ∗ ptsTo (selfPtr + 0x1c0#64) .full u3 ∗
     ptsTo (selfPtr + 0x1d0#64) .full u4 ∗
     ptsTo (selfPtr + 0x1e0#64) .full bsDec) ⊢ |==> ptsToUninit selfPtr 0x370 := by
  have hUcSelf :
      (ptsTo (selfPtr + 0x190#64) .full u0 ∗ ptsTo (selfPtr + 0x1a0#64) .full u1 ∗
       ptsTo (selfPtr + 0x1b0#64) .full u2 ∗ ptsTo (selfPtr + 0x1c0#64) .full u3 ∗
       ptsTo (selfPtr + 0x1d0#64) .full u4) = ptsTo (selfPtr + 0x190#64) .full bsUc := by
    rw [← hu0, ← hu1, ← hu2, ← hu3, ← hu4]
    have o1 : (selfPtr + 0x190#64) + 16#64 = selfPtr + 0x1a0#64 := by bv_omega
    have o2 : (selfPtr + 0x190#64) + 32#64 = selfPtr + 0x1b0#64 := by bv_omega
    have o3 : (selfPtr + 0x190#64) + 48#64 = selfPtr + 0x1c0#64 := by bv_omega
    have o4 : (selfPtr + 0x190#64) + 64#64 = selfPtr + 0x1d0#64 := by bv_omega
    rw [← o1, ← o2, ← o3, ← o4, ← ptsTo_80_to_5x16 _ bsUc hLenUc]
  have p1 : ptsTo selfPtr .full (bsEk ++ bsUc) =
      (ptsTo selfPtr .full bsEk ∗ ptsTo (selfPtr + 0x190#64) .full bsUc) := by
    rw [AtomSep.ptsTo_append (by omega), hLenEk]
  have p2 : ptsTo selfPtr .full ((bsEk ++ bsUc) ++ bsDec) =
      (ptsTo selfPtr .full (bsEk ++ bsUc) ∗ ptsTo (selfPtr + 0x1e0#64) .full bsDec) := by
    rw [AtomSep.ptsTo_append (by simp [hLenEk, hLenUc, hLenDec]), List.length_append, hLenEk, hLenUc]
  have hEq :
      (ptsTo selfPtr .full bsEk ∗
       ptsTo (selfPtr + 0x190#64) .full u0 ∗ ptsTo (selfPtr + 0x1a0#64) .full u1 ∗
       ptsTo (selfPtr + 0x1b0#64) .full u2 ∗ ptsTo (selfPtr + 0x1c0#64) .full u3 ∗
       ptsTo (selfPtr + 0x1d0#64) .full u4 ∗
       ptsTo (selfPtr + 0x1e0#64) .full bsDec) = ptsTo selfPtr .full (bsEk ++ bsUc ++ bsDec) := by
    calc _ = (ptsTo selfPtr .full bsEk ∗
              (ptsTo (selfPtr + 0x190#64) .full u0 ∗ ptsTo (selfPtr + 0x1a0#64) .full u1 ∗
               ptsTo (selfPtr + 0x1b0#64) .full u2 ∗ ptsTo (selfPtr + 0x1c0#64) .full u3 ∗
               ptsTo (selfPtr + 0x1d0#64) .full u4) ∗
              ptsTo (selfPtr + 0x1e0#64) .full bsDec) := by simp only [AtomSep.sepConj_assoc]
      _ = (ptsTo selfPtr .full bsEk ∗ ptsTo (selfPtr + 0x190#64) .full bsUc ∗
            ptsTo (selfPtr + 0x1e0#64) .full bsDec) := by rw [hUcSelf]
      _ = ptsTo selfPtr .full (bsEk ++ bsUc ++ bsDec) := by rw [p2, p1, AtomSep.sepConj_assoc]
  rw [hEq]
  exact bupd_ptsTo_len selfPtr _ (by simp [hLenEk, hLenUc, hLenDec])

/-! ### Block 4 (`optMsg = none`, `.stillReceiving`) -/

private theorem hdrSent_block4_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk) (dec1 : PolyDecoder)
    (physAvail slotsAvail pa2 sa2 : Nat)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    (bsA bsDk bsDec bsUc u0 u1 u2 u3 u4 tail16 : List (BitVec 8))
    (HA HDk : SepProp)
    (houtBnd : outPtr.toNat + 0x370 ≤ 2 ^ 64) (hselfBnd : selfPtr.toNat + 0x370 ≤ 2 ^ 64)
    (habBnd : (ab 0).toNat + 1504 ≤ 2 ^ 64)
    (hDecRecvWf1 : DecoderRecvWf dec1)
    (hpa2 : physAvail - hdrSentPhysNeed deps self ≤ pa2)
    (hsa2 : slotsAvail - hdrSentSlotsNeed deps self ≤ sa2)
    (hLenA : bsA.length = 48) (hLenDk : bsDk.length = 24) (hLenDec : bsDec.length = 400)
    (hbsUcDef : bsUc = bsA ++ bsDk ++ leBytes64 self.uc.epoch) (hLenUc : bsUc.length = 80)
    (hu0 : bsUc.take 16 = u0) (hu1 : (bsUc.drop 16).take 16 = u1)
    (hu2 : (bsUc.drop 32).take 16 = u2) (hu3 : (bsUc.drop 48).take 16 = u3)
    (hu4 : bsUc.drop 64 = u4)
    (hLenU0 : u0.length = 16) (hLenU1 : u1.length = 16) (hLenU2 : u2.length = 16)
    (hLenU3 : u3.length = 16) (hLenU4 : u4.length = 16) (hTail16 : tail16.length = 16)
    (hRepA : ∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 →
      ptsTo dst .full bsA ∗ HA ⊢ AuthenticatorOwn m.Block dst .full self.uc.auth)
    (hRepDk : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      ptsTo dst .full bsDk ∗ HDk ⊢ SpqrByteVecOwn m.Block dst .full self.uc.dk) :
    (ptsToU64 (ab 0 + 504#64) .full vecNoneNicheWord ∗
     ptsTo (ab 0 + 504#64 + 8#64) .full tail16 ∗
     PolyDecoderOwn m.Block (ab 0 + 104#64) .full dec1 ∗
     m.Heap pa2 sa2 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
     ptsTo (selfPtr + 0x1e0#64) .full bsDec ∗
     ptsTo (ab 0 + 80#64) .full u4 ∗ ptsTo (ab 0 + 64#64) .full u3 ∗
     ptsTo (ab 0 + 16#64) .full u0 ∗ ptsTo (ab 0 + 48#64) .full u2 ∗
     ptsTo (ab 0 + 32#64) .full u1 ∗
     ptsTo (selfPtr + 0x190#64) .full u0 ∗ ptsTo (selfPtr + 0x1a0#64) .full u1 ∗
     ptsTo (selfPtr + 0x1b0#64) .full u2 ∗ ptsTo (selfPtr + 0x1c0#64) .full u3 ∗
     ptsTo (selfPtr + 0x1d0#64) .full u4 ∗
     HDk ∗ HA ∗
     ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (Val.int .w64 epoch)) ∗
     ptsTo (ab 0) .full (leBytes64 0#64) ∗
     ptsToUninit outPtr 880 ∗
     PolyEncoderOwn m.Block selfPtr .full self.sending_ek ∗
     ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToUninit (ab 0 + 528#64) 96 ∗
     ptsToUninit (ab 0 + 624#64) 880) ⊢
    ProofLib.V4.wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch .erased hdrSentProg (hdrSentExt deps) { } (fun o _ => onExit o))
      .erased (hdrSentExt deps) { } spqrChunkedRecvEkHdr_l2 ab
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
          spqrChunkedRecvEkHdr_l2.allocas ab ∗
        ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
          ∃ₛ physAfter slotsAfter : Nat,
            ⌜physAvail - hdrSentPhysNeed deps self ≤ physAfter ∧
              slotsAvail - hdrSentSlotsNeed deps self ≤ slotsAfter⌝ ∗
            HeaderSentRecvCt1OutOwn m.Block outPtr .full
              (.stillReceiving { uc := self.uc, sending_ek := self.sending_ek, receiving_ct1 := dec1 }) ∗
            ptsToUninit selfPtr 0x370 ∗ ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap physAfter slotsAfter))
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
          spqrChunkedRecvEkHdr_l2.allocas ab ∗
        ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
          ∃ₛ physAfter slotsAfter : Nat,
            ⌜physAvail - hdrSentPhysNeed deps self ≤ physAfter ∧
              slotsAvail - hdrSentSlotsNeed deps self ≤ slotsAfter⌝ ∗
            HeaderSentRecvCt1OutOwn m.Block outPtr .full
              (.stillReceiving { uc := self.uc, sending_ek := self.sending_ek, receiving_ct1 := dec1 }) ∗
            ptsToUninit selfPtr 0x370 ∗ ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap physAfter slotsAfter))
      (fun o _ => onExit o) 4
      [Val.int .w64 selfPtr, Val.int .w64 outPtr, Val.int .w64 (ab 0 + 528#64)] := by
  have hAb104Bnd : (ab 0 + 104#64).toNat + 400 ≤ 2 ^ 64 := by bv_omega
  have hAb1104Bnd : (ab 0 + 1104#64).toNat + 400 ≤ 2 ^ 64 := by bv_omega
  have hAb624_400 : (ab 0 + 624#64).toNat + 400 ≤ 2 ^ 64 := by bv_omega
  have hAb624_880 : (ab 0 + 624#64).toNat + 880 ≤ 2 ^ 64 := by bv_omega
  have hSelf400 : selfPtr.toNat + 400 ≤ 2 ^ 64 := by omega
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ PolyDecoderOwn m.Block (ab 0 + 104#64) .full dec1 ∗ _) ?_
  refine sep_open_reloc (ab 0 + 104#64)
    (LibsignalBinary.Proofs.Spqr.RelocOwn.relocatable_polyDecoderOwn m.Block dec1)
    hAb104Bnd fun bsDec1 HDec1 hLenDec1 hRepDec1 => ?_
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ PolyEncoderOwn m.Block selfPtr .full self.sending_ek ∗ _) ?_
  refine sep_open_reloc selfPtr
    (LibsignalBinary.Proofs.Spqr.RelocOwn.relocatable_polyEncoderOwn m.Block self.sending_ek)
    hSelf400 fun bsEk HEk hLenEk hRepEk => ?_
  have hAb624Split :
      ptsToUninit (ab 0 + 624#64) 880 =
        (ptsToUninit (ab 0 + 624#64) 400 ∗
         ptsToUninit (ab 0 + 1024#64) 16 ∗ ptsToUninit (ab 0 + 1040#64) 16 ∗
         ptsToUninit (ab 0 + 1056#64) 16 ∗ ptsToUninit (ab 0 + 1072#64) 16 ∗
         ptsToUninit (ab 0 + 1088#64) 16 ∗ ptsToUninit (ab 0 + 1104#64) 400) := by
    have s1 := AtomSep.ptsToUninit_split (ab 0 + 624#64) 400 480 (by bv_omega)
    have s2 := AtomSep.ptsToUninit_split (ab 0 + 1024#64) 16 464 (by bv_omega)
    have s3 := AtomSep.ptsToUninit_split (ab 0 + 1040#64) 16 448 (by bv_omega)
    have s4 := AtomSep.ptsToUninit_split (ab 0 + 1056#64) 16 432 (by bv_omega)
    have s5 := AtomSep.ptsToUninit_split (ab 0 + 1072#64) 16 416 (by bv_omega)
    have s6 := AtomSep.ptsToUninit_split (ab 0 + 1088#64) 16 400 (by bv_omega)
    have a1 : (ab 0 + 624#64) + 400#64 = ab 0 + 1024#64 := by bv_omega
    have a2 : (ab 0 + 1024#64) + 16#64 = ab 0 + 1040#64 := by bv_omega
    have a3 : (ab 0 + 1040#64) + 16#64 = ab 0 + 1056#64 := by bv_omega
    have a4 : (ab 0 + 1056#64) + 16#64 = ab 0 + 1072#64 := by bv_omega
    have a5 : (ab 0 + 1072#64) + 16#64 = ab 0 + 1088#64 := by bv_omega
    have a6 : (ab 0 + 1088#64) + 16#64 = ab 0 + 1104#64 := by bv_omega
    rw [show (880 : Nat) = 400 + 480 from rfl, s1, a1,
        show (480 : Nat) = 16 + 464 from rfl, s2, a2,
        show (464 : Nat) = 16 + 448 from rfl, s3, a3,
        show (448 : Nat) = 16 + 432 from rfl, s4, a4,
        show (432 : Nat) = 16 + 416 from rfl, s5, a5,
        show (416 : Nat) = 16 + 400 from rfl, s6, a6]
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (ab 0 + 624#64) 880 ∗ _) ?_
  rw [hAb624Split]
  prog_enter
  prog_steps_block
  -- Call 4a: `memcpy(ab 0 + 1104, ab 0 + 104, 0x190)`
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1104#64) (0x190#64).toNat ∗ ptsTo (ab 0 + 104#64) .full bsDec1) ∗ _) ?_
  refine hdrSent_call_memcpy rfl (by simp [hLenDec1]) hAb1104Bnd hAb104Bnd fun _r1 => ?_
  prog_steps_block
  dsimp only [ProofLib.V4.MemW.bytes]
  rw [encode_decode_w128 u0 hLenU0, encode_decode_w128 u1 hLenU1, encode_decode_w128 u2 hLenU2,
      encode_decode_w128 u3 hLenU3, encode_decode_w128 u4 hLenU4]
  -- Call 4b: `memcpy(ab 0 + 624, selfPtr, 0x190)`
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 624#64) (0x190#64).toNat ∗ ptsTo selfPtr .full bsEk) ∗ _) ?_
  refine hdrSent_call_memcpy rfl (by simp [hLenEk]) hAb624_400 hSelf400 fun _r2 => ?_
  -- Join `ab 0 + 624` -> 880B `bsOut`
  have hAb624Join :
      (ptsTo (ab 0 + 624#64) .full bsEk ∗
       ptsTo (ab 0 + 1024#64) .full u0 ∗ ptsTo (ab 0 + 1040#64) .full u1 ∗
       ptsTo (ab 0 + 1056#64) .full u2 ∗ ptsTo (ab 0 + 1072#64) .full u3 ∗
       ptsTo (ab 0 + 1088#64) .full u4 ∗
       ptsTo (ab 0 + 1104#64) .full bsDec1) =
      ptsTo (ab 0 + 624#64) .full (bsEk ++ bsUc ++ bsDec1) := by
    have hUc80 :
        (ptsTo (ab 0 + 1024#64) .full u0 ∗ ptsTo (ab 0 + 1040#64) .full u1 ∗
         ptsTo (ab 0 + 1056#64) .full u2 ∗ ptsTo (ab 0 + 1072#64) .full u3 ∗
         ptsTo (ab 0 + 1088#64) .full u4) = ptsTo (ab 0 + 1024#64) .full bsUc := by
      rw [← hu0, ← hu1, ← hu2, ← hu3, ← hu4]
      have o1 : (ab 0 + 1024#64) + 16#64 = ab 0 + 1040#64 := by bv_omega
      have o2 : (ab 0 + 1024#64) + 32#64 = ab 0 + 1056#64 := by bv_omega
      have o3 : (ab 0 + 1024#64) + 48#64 = ab 0 + 1072#64 := by bv_omega
      have o4 : (ab 0 + 1024#64) + 64#64 = ab 0 + 1088#64 := by bv_omega
      rw [← o1, ← o2, ← o3, ← o4, ← ptsTo_80_to_5x16 _ bsUc hLenUc]
    have p1 : ptsTo (ab 0 + 624#64) .full (bsEk ++ bsUc) =
        (ptsTo (ab 0 + 624#64) .full bsEk ∗ ptsTo (ab 0 + 1024#64) .full bsUc) := by
      rw [AtomSep.ptsTo_append (by omega), hLenEk]
      have h1024 : (ab 0 + 624#64) + 400#64 = ab 0 + 1024#64 := by bv_omega
      rw [h1024]
    have p2 : ptsTo (ab 0 + 624#64) .full ((bsEk ++ bsUc) ++ bsDec1) =
        (ptsTo (ab 0 + 624#64) .full (bsEk ++ bsUc) ∗ ptsTo (ab 0 + 1104#64) .full bsDec1) := by
      rw [AtomSep.ptsTo_append (by simp [hLenEk, hLenUc, hLenDec1]), List.length_append, hLenEk, hLenUc]
      have h1104 : (ab 0 + 624#64) + 480#64 = ab 0 + 1104#64 := by bv_omega
      rw [h1104]
    calc _ = (ptsTo (ab 0 + 624#64) .full bsEk ∗
              (ptsTo (ab 0 + 1024#64) .full u0 ∗ ptsTo (ab 0 + 1040#64) .full u1 ∗
               ptsTo (ab 0 + 1056#64) .full u2 ∗ ptsTo (ab 0 + 1072#64) .full u3 ∗
               ptsTo (ab 0 + 1088#64) .full u4) ∗
              ptsTo (ab 0 + 1104#64) .full bsDec1) := by simp only [AtomSep.sepConj_assoc]
      _ = (ptsTo (ab 0 + 624#64) .full bsEk ∗ ptsTo (ab 0 + 1024#64) .full bsUc ∗
            ptsTo (ab 0 + 1104#64) .full bsDec1) := by rw [hUc80]
      _ = ptsTo (ab 0 + 624#64) .full (bsEk ++ bsUc ++ bsDec1) := by rw [p2, p1, AtomSep.sepConj_assoc]
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0 + 624#64) .full bsEk ∗
         ptsTo (ab 0 + 1024#64) .full u0 ∗ ptsTo (ab 0 + 1040#64) .full u1 ∗
         ptsTo (ab 0 + 1056#64) .full u2 ∗ ptsTo (ab 0 + 1072#64) .full u3 ∗
         ptsTo (ab 0 + 1088#64) .full u4 ∗
         ptsTo (ab 0 + 1104#64) .full bsDec1) ∗ _) ?_
  rw [hAb624Join]
  -- Call 4c: `memcpy(outPtr, ab 0 + 624, 0x370)`
  prog_steps_block
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit outPtr (0x370#64).toNat ∗
         ptsTo (ab 0 + 624#64) .full (bsEk ++ bsUc ++ bsDec1)) ∗ _) ?_
  refine hdrSent_call_memcpy rfl (by simp [hLenEk, hLenUc, hLenDec1]) houtBnd hAb624_880 fun _r3 => ?_
  -- Repack output
  have hOutRepack :
      (ptsTo outPtr .full (bsEk ++ bsUc ++ bsDec1) ∗ HEk ∗ HA ∗ HDk ∗ HDec1) ⊢
        HeaderSentRecvCt1OutOwn m.Block outPtr .full
          (.stillReceiving { uc := self.uc, sending_ek := self.sending_ek, receiving_ct1 := dec1 }) := by
    have hs1 : ptsTo outPtr .full ((bsEk ++ bsUc) ++ bsDec1) =
        (ptsTo outPtr .full (bsEk ++ bsUc) ∗ ptsTo (outPtr + 0x1e0#64) .full bsDec1) := by
      rw [AtomSep.ptsTo_append (by simp [hLenEk, hLenUc, hLenDec1]), List.length_append, hLenEk, hLenUc]
    have hs2 : ptsTo outPtr .full (bsEk ++ bsUc) =
        (ptsTo outPtr .full bsEk ∗ ptsTo (outPtr + 0x190#64) .full bsUc) := by
      rw [AtomSep.ptsTo_append (by simp [hLenEk, hLenUc]), hLenEk]
    have hs3 : ptsTo (outPtr + 0x190#64) .full bsUc =
        (ptsTo (outPtr + 0x190#64) .full bsA ∗
         ptsTo ((outPtr + 0x190#64) + 0x30#64) .full bsDk ∗
         ptsToU64 ((outPtr + 0x190#64) + 0x48#64) .full self.uc.epoch) := by
      rw [hbsUcDef, ← ptsTo_join_3 (outPtr + 0x190#64) bsA bsDk (leBytes64 self.uc.epoch)
        hLenA hLenDk (by simp)]; rfl
    rw [hs1, hs2, hs3]
    unfold HeaderSentRecvCt1OutOwn ChunkedHeaderSentOwn UnchunkedEkSentOwn
    refine AtomSep.pure_sepConj_intro_left hDecRecvWf1 ?_
    refine AtomSep.pure_sepConj_intro_left houtBnd ?_
    refine AtomSep.Entails.trans (by sep_perm :
      _ ⊢ (ptsTo outPtr .full bsEk ∗ HEk) ∗
          ((ptsTo (outPtr + 0x190#64) .full bsA ∗ HA) ∗
           (ptsTo ((outPtr + 0x190#64) + 0x30#64) .full bsDk ∗ HDk) ∗
           ptsToU64 ((outPtr + 0x190#64) + 0x48#64) .full self.uc.epoch) ∗
          (ptsTo (outPtr + 0x1e0#64) .full bsDec1 ∗ HDec1)) ?_
    exact AtomSep.sepConj_mono (hRepEk outPtr (by omega))
      (AtomSep.sepConj_mono
        (AtomSep.pure_sepConj_intro_left (by bv_omega : (outPtr + 0x190#64).toNat + 0x50 ≤ 2 ^ 64)
          (AtomSep.sepConj_mono (hRepA (outPtr + 0x190#64) (by bv_omega))
            (AtomSep.sepConj_mono (hRepDk ((outPtr + 0x190#64) + 0x30#64) (by bv_omega))
              (AtomSep.Entails.refl _))))
        (hRepDec1 (outPtr + 0x1e0#64) (by bv_omega)))
  have hSelfUninit := selfPtr_to_uninit selfPtr bsEk bsUc u0 u1 u2 u3 u4 bsDec
    hLenEk hLenUc hLenDec hu0 hu1 hu2 hu3 hu4
  -- Reclaim all 1504B of `ab 0` deterministically
  have hStackReclaim :
      (ptsTo (ab 0) .full (leBytes64 0#64) ∗
       ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (Val.int .w64 epoch)) ∗
       ptsTo (ab 0 + 16#64) .full u0 ∗ ptsTo (ab 0 + 32#64) .full u1 ∗
       ptsTo (ab 0 + 48#64) .full u2 ∗ ptsTo (ab 0 + 64#64) .full u3 ∗
       ptsTo (ab 0 + 80#64) .full u4 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
       ptsTo (ab 0 + 104#64) .full bsDec1 ∗
       ptsToU64 (ab 0 + 504#64) .full vecNoneNicheWord ∗
       ptsTo (ab 0 + 504#64 + 8#64) .full tail16 ∗
       ptsToUninit (ab 0 + 528#64) 96 ∗
       ptsTo (ab 0 + 624#64) .full (bsEk ++ bsUc ++ bsDec1)) ⊢
      |==> ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
        spqrChunkedRecvEkHdr_l2.allocas ab := by
    have h0 := bupd_ptsTo_len (ab 0) (leBytes64 0#64) (n := 8) (by simp)
    have h1 := bupd_ptsTo_len (ab 0 + 8#64) (Val.encodeLE .w64 (Val.int .w64 epoch)) (n := 8) (by simp [Val.encodeLE])
    have h2 := bupd_ptsTo_len (ab 0 + 16#64) u0 hLenU0
    have h3 := bupd_ptsTo_len (ab 0 + 32#64) u1 hLenU1
    have h4 := bupd_ptsTo_len (ab 0 + 48#64) u2 hLenU2
    have h5 := bupd_ptsTo_len (ab 0 + 64#64) u3 hLenU3
    have h6 := bupd_ptsTo_len (ab 0 + 80#64) u4 hLenU4
    have h7 : ptsToUninit (ab 0 + 96#64) 8 ⊢ |==> ptsToUninit (ab 0 + 96#64) 8 := AtomSep.bupd_intro _
    have h8 := bupd_ptsTo_len (ab 0 + 104#64) bsDec1 hLenDec1
    have h9 : ptsToU64 (ab 0 + 504#64) .full vecNoneNicheWord ⊢ |==> ptsToUninit (ab 0 + 504#64) 8 :=
      bupd_ptsTo_len (ab 0 + 504#64) (leBytes64 vecNoneNicheWord) (n := 8) (by simp)
    have h10 := bupd_ptsTo_len (ab 0 + 504#64 + 8#64) tail16 hTail16
    have h11 : ptsToUninit (ab 0 + 528#64) 96 ⊢ |==> ptsToUninit (ab 0 + 528#64) 96 := AtomSep.bupd_intro _
    have h12 := bupd_ptsTo_len (ab 0 + 624#64) (bsEk ++ bsUc ++ bsDec1) (n := 880) (by simp [hLenEk, hLenUc, hLenDec1])
    refine AtomSep.Entails.trans
      (bupd_pair_uninit h0 (bupd_pair_uninit h1 (bupd_pair_uninit h2 (bupd_pair_uninit h3
        (bupd_pair_uninit h4 (bupd_pair_uninit h5 (bupd_pair_uninit h6 (bupd_pair_uninit h7
          (bupd_pair_uninit h8 (bupd_pair_uninit h9 (bupd_pair_uninit h10
            (bupd_pair_uninit h11 h12)))))))))))) ?_
    refine AtomSep.bupd_mono ?_
    simp only [← AtomSep.sepConj_assoc]
    rw [uninit_join (ab 0) 8 8 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 16 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 32 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 48 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 64 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 80 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 96 8 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 104 400 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 504 8 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 512 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 528 96 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 624 880 (by bv_omega) (by bv_omega)]
    exact midAllocaRes_1504 ab habBnd
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.Arm64.V4.Bridges.matchGprList]
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0) .full (leBytes64 0#64) ∗
         ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (Val.int .w64 epoch)) ∗
         ptsTo (ab 0 + 16#64) .full u0 ∗ ptsTo (ab 0 + 32#64) .full u1 ∗
         ptsTo (ab 0 + 48#64) .full u2 ∗ ptsTo (ab 0 + 64#64) .full u3 ∗
         ptsTo (ab 0 + 80#64) .full u4 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
         ptsTo (ab 0 + 104#64) .full bsDec1 ∗
         ptsToU64 (ab 0 + 504#64) .full vecNoneNicheWord ∗
         ptsTo (ab 0 + 504#64 + 8#64) .full tail16 ∗
         ptsToUninit (ab 0 + 528#64) 96 ∗
         ptsTo (ab 0 + 624#64) .full (bsEk ++ bsUc ++ bsDec1)) ∗
        (ptsTo selfPtr .full bsEk ∗
         ptsTo (selfPtr + 0x190#64) .full u0 ∗ ptsTo (selfPtr + 0x1a0#64) .full u1 ∗
         ptsTo (selfPtr + 0x1b0#64) .full u2 ∗ ptsTo (selfPtr + 0x1c0#64) .full u3 ∗
         ptsTo (selfPtr + 0x1d0#64) .full u4 ∗
         ptsTo (selfPtr + 0x1e0#64) .full bsDec) ∗
        (ptsTo outPtr .full (bsEk ++ bsUc ++ bsDec1) ∗ HEk ∗ HA ∗ HDk ∗ HDec1) ∗
        ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap pa2 sa2 ∗ _) ?_
  refine AtomSep.Entails.trans
    (bupd_pair_uninit hStackReclaim
      (AtomSep.Entails.trans
        (AtomSep.sepConj_mono hSelfUninit (AtomSep.sepConj_mono hOutRepack (AtomSep.Entails.refl _)))
        (AtomSep.bupd_frame_r _ _))) ?_
  refine AtomSep.bupd_mono ?_
  refine AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ pa2)
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ sa2)
  refine AtomSep.pure_sepConj_intro_left ⟨hpa2, hsa2⟩ ?_
  sep_frame

/-! ### Block 2 & Block 3 (`optMsg = some ct1`, `.done`) -/

private theorem hdrSent_block2_3_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk) (dec1 : PolyDecoder) (ct1 : List (BitVec 8))
    (physAvail slotsAvail pa2 sa2 cap : Nat) (bufPtr : BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    (bsA bsDk bsDec bsUc u0 u1 u2 u3 u4 : List (BitVec 8))
    (HA HDk : SepProp)
    (hEpEq : epoch = self.uc.epoch)
    (houtBnd : outPtr.toNat + 0x370 ≤ 2 ^ 64) (hselfBnd : selfPtr.toNat + 0x370 ≤ 2 ^ 64)
    (habBnd : (ab 0).toNat + 1504 ≤ 2 ^ 64)
    (hpa2 : physAvail - hdrSentPhysNeed deps self ≤ pa2)
    (hsa2 : slotsAvail - hdrSentSlotsNeed deps self ≤ sa2)
    (hCt1Le : ct1.length ≤ cap) (hCap63 : cap < 2 ^ 63)
    (hBufNe : bufPtr ≠ 0#64) (hBufBnd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hLenA : bsA.length = 48) (hLenDk : bsDk.length = 24) (hLenDec : bsDec.length = 400)
    (hbsUcDef : bsUc = bsA ++ bsDk ++ leBytes64 self.uc.epoch) (hLenUc : bsUc.length = 80)
    (hu0 : bsUc.take 16 = u0) (hu1 : (bsUc.drop 16).take 16 = u1)
    (hu2 : (bsUc.drop 32).take 16 = u2) (hu3 : (bsUc.drop 48).take 16 = u3)
    (hu4 : bsUc.drop 64 = u4)
    (hLenU0 : u0.length = 16) (hLenU1 : u1.length = 16) (hLenU2 : u2.length = 16)
    (hLenU3 : u3.length = 16) (hLenU4 : u4.length = 16)
    (hRepA : ∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 →
      ptsTo dst .full bsA ∗ HA ⊢ AuthenticatorOwn m.Block dst .full self.uc.auth)
    (hRepDk : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      ptsTo dst .full bsDk ∗ HDk ⊢ SpqrByteVecOwn m.Block dst .full self.uc.dk) :
    (ptsToU64 (ab 0 + 504#64) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (ab 0 + 504#64 + 8#64) .full bufPtr ∗
     ptsToU64 (ab 0 + 504#64 + 16#64) .full (BitVec.ofNat 64 ct1.length) ∗
     (if cap = 0 then emp else
       ptsTo bufPtr .full ct1 ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 ct1.length) (cap - ct1.length) ∗
       m.Block bufPtr cap) ∗
     PolyDecoderOwn m.Block (ab 0 + 104#64) .full dec1 ∗
     m.Heap pa2 sa2 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
     ptsTo (selfPtr + 0x1e0#64) .full bsDec ∗
     ptsTo (ab 0 + 80#64) .full u4 ∗ ptsTo (ab 0 + 64#64) .full u3 ∗
     ptsTo (ab 0 + 16#64) .full u0 ∗ ptsTo (ab 0 + 48#64) .full u2 ∗
     ptsTo (ab 0 + 32#64) .full u1 ∗
     ptsTo (selfPtr + 0x190#64) .full u0 ∗ ptsTo (selfPtr + 0x1a0#64) .full u1 ∗
     ptsTo (selfPtr + 0x1b0#64) .full u2 ∗ ptsTo (selfPtr + 0x1c0#64) .full u3 ∗
     ptsTo (selfPtr + 0x1d0#64) .full u4 ∗
     HDk ∗ HA ∗
     ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (Val.int .w64 epoch)) ∗
     ptsTo (ab 0) .full (leBytes64 0#64) ∗
     ptsToUninit outPtr 880 ∗
     PolyEncoderOwn m.Block selfPtr .full self.sending_ek ∗
     ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToUninit (ab 0 + 528#64) 96 ∗
     ptsToUninit (ab 0 + 624#64) 880) ⊢
    ProofLib.V4.wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch .erased hdrSentProg (hdrSentExt deps) { } (fun o _ => onExit o))
      .erased (hdrSentExt deps) { } spqrChunkedRecvEkHdr_l2 ab
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
          spqrChunkedRecvEkHdr_l2.allocas ab ∗
        ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
          ∃ₛ physAfter slotsAfter : Nat,
            ⌜physAvail - hdrSentPhysNeed deps self ≤ physAfter ∧
              slotsAvail - hdrSentSlotsNeed deps self ≤ slotsAfter⌝ ∗
            HeaderSentRecvCt1OutOwn m.Block outPtr .full
              (.done { uc := { epoch := self.uc.epoch, auth := self.uc.auth, dk := self.uc.dk, ct1 := ct1 },
                       sending_ek := self.sending_ek }) ∗
            ptsToUninit selfPtr 0x370 ∗ ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap physAfter slotsAfter))
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
          spqrChunkedRecvEkHdr_l2.allocas ab ∗
        ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
          ∃ₛ physAfter slotsAfter : Nat,
            ⌜physAvail - hdrSentPhysNeed deps self ≤ physAfter ∧
              slotsAvail - hdrSentSlotsNeed deps self ≤ slotsAfter⌝ ∗
            HeaderSentRecvCt1OutOwn m.Block outPtr .full
              (.done { uc := { epoch := self.uc.epoch, auth := self.uc.auth, dk := self.uc.dk, ct1 := ct1 },
                       sending_ek := self.sending_ek }) ∗
            ptsToUninit selfPtr 0x370 ∗ ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap physAfter slotsAfter))
      (fun o _ => onExit o) 2
      [Val.int .w64 selfPtr, Val.int .w64 outPtr, Val.int .w64 (ab 0 + 528#64), Val.int .w64 epoch] := by
  have hu4Drop : u4.drop 8 = leBytes64 self.uc.epoch := by
    rw [← hu4, hbsUcDef]; simp [List.drop_drop, List.drop_append, hLenA, hLenDk]
  have hAb80Split :
      ptsTo (ab 0 + 80#64) .full u4 =
        (ptsTo (ab 0 + 80#64) .full (u4.take 8) ∗ ptsToU64 (ab 0 + 88#64) .full self.uc.epoch) := by
    rw [ptsTo_16_to_2x8 (ab 0 + 80#64) u4 hLenU4, hu4Drop]
    have h88 : (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 := by bv_omega
    rw [h88]; rfl
  have hAb624Split2 :
      ptsToUninit (ab 0 + 624#64) 880 =
        (ptsToUninit (ab 0 + 624#64) 8 ∗ ptsToUninit (ab 0 + 632#64) 392 ∗
         ptsToUninit (ab 0 + 1024#64) 16 ∗ ptsToUninit (ab 0 + 1040#64) 16 ∗
         ptsToUninit (ab 0 + 1056#64) 16 ∗ ptsToUninit (ab 0 + 1072#64) 16 ∗
         ptsToUninit (ab 0 + 1088#64) 16 ∗ ptsToUninit (ab 0 + 1104#64) 16 ∗
         ptsToUninit (ab 0 + 1120#64) 384) := by
    have s0 := AtomSep.ptsToUninit_split (ab 0 + 624#64) 8 872 (by bv_omega)
    have s1 := AtomSep.ptsToUninit_split (ab 0 + 632#64) 392 480 (by bv_omega)
    have s2 := AtomSep.ptsToUninit_split (ab 0 + 1024#64) 16 464 (by bv_omega)
    have s3 := AtomSep.ptsToUninit_split (ab 0 + 1040#64) 16 448 (by bv_omega)
    have s4 := AtomSep.ptsToUninit_split (ab 0 + 1056#64) 16 432 (by bv_omega)
    have s5 := AtomSep.ptsToUninit_split (ab 0 + 1072#64) 16 416 (by bv_omega)
    have s6 := AtomSep.ptsToUninit_split (ab 0 + 1088#64) 16 400 (by bv_omega)
    have s7 := AtomSep.ptsToUninit_split (ab 0 + 1104#64) 16 384 (by bv_omega)
    have a0 : (ab 0 + 624#64) + 8#64 = ab 0 + 632#64 := by bv_omega
    have a1 : (ab 0 + 632#64) + 392#64 = ab 0 + 1024#64 := by bv_omega
    have a2 : (ab 0 + 1024#64) + 16#64 = ab 0 + 1040#64 := by bv_omega
    have a3 : (ab 0 + 1040#64) + 16#64 = ab 0 + 1056#64 := by bv_omega
    have a4 : (ab 0 + 1056#64) + 16#64 = ab 0 + 1072#64 := by bv_omega
    have a5 : (ab 0 + 1072#64) + 16#64 = ab 0 + 1088#64 := by bv_omega
    have a6 : (ab 0 + 1088#64) + 16#64 = ab 0 + 1104#64 := by bv_omega
    have a7 : (ab 0 + 1104#64) + 16#64 = ab 0 + 1120#64 := by bv_omega
    rw [show (880 : Nat) = 8 + 872 from rfl, s0, a0,
        show (872 : Nat) = 392 + 480 from rfl, s1, a1,
        show (480 : Nat) = 16 + 464 from rfl, s2, a2,
        show (464 : Nat) = 16 + 448 from rfl, s3, a3,
        show (448 : Nat) = 16 + 432 from rfl, s4, a4,
        show (432 : Nat) = 16 + 416 from rfl, s5, a5,
        show (416 : Nat) = 16 + 400 from rfl, s6, a6,
        show (400 : Nat) = 16 + 384 from rfl, s7, a7]
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ ptsTo (ab 0 + 80#64) .full u4 ∗ ptsToUninit (ab 0 + 624#64) 880 ∗ _) ?_
  rw [hAb80Split, hAb624Split2]
  -- Enter Block 2 (`epoch != self.uc.epoch` is false) -> Block 3
  prog_enter
  prog_steps_block
  simp only [hEpEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Prepare Block 3
  have hSelf400 : selfPtr.toNat + 400 ≤ 2 ^ 64 := by omega
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ PolyEncoderOwn m.Block selfPtr .full self.sending_ek ∗ _) ?_
  refine sep_open_reloc selfPtr
    (LibsignalBinary.Proofs.Spqr.RelocOwn.relocatable_polyEncoderOwn m.Block self.sending_ek)
    hSelf400 fun bsEk HEk hLenEk hRepEk => ?_
  have hSelf1d0Split :
      ptsTo (selfPtr + 0x1d0#64) .full u4 =
        (ptsTo (selfPtr + 0x1d0#64) .full (u4.take 8) ∗ ptsTo (selfPtr + 0x1d8#64) .full (u4.drop 8)) := by
    rw [ptsTo_16_to_2x8 (selfPtr + 0x1d0#64) u4 hLenU4]
    have h1d8 : (selfPtr + 0x1d0#64) + 8#64 = selfPtr + 0x1d8#64 := by bv_omega
    rw [h1d8]
  have hCt1LoJoin :
      (ptsToU64 (ab 0 + 504#64) .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (ab 0 + 504#64 + 8#64) .full bufPtr) =
      ptsTo (ab 0 + 504#64) .full (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr) :=
    u64_pair_eq_ptsTo16 _ _ _
  have hAb528Split :
      ptsToUninit (ab 0 + 528#64) 96 =
        (ptsToUninit (ab 0 + 528#64) 16 ∗ ptsToUninit (ab 0 + 544#64) 16 ∗
         ptsToUninit (ab 0 + 560#64) 16 ∗ ptsToUninit (ab 0 + 576#64) 16 ∗
         ptsToUninit (ab 0 + 592#64) 8 ∗ ptsToUninit (ab 0 + 600#64) 16 ∗
         ptsToUninit (ab 0 + 616#64) 8) := by
    symm
    simp only [← AtomSep.sepConj_assoc]
    rw [uninit_join (ab 0 + 528#64) 16 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0 + 528#64) 32 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0 + 528#64) 48 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0 + 528#64) 64 8 (by bv_omega) (by bv_omega),
        uninit_join (ab 0 + 528#64) 72 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0 + 528#64) 88 8 (by bv_omega) (by bv_omega)]
  have hOutSplit :
      ptsToUninit outPtr 880 =
        (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 496 ∗
         ptsToUninit (outPtr + 0x1f8#64) 8 ∗ ptsToUninit (outPtr + 0x200#64) 368) := by
    have s1 := AtomSep.ptsToUninit_split outPtr 8 872 (by omega)
    have s2 := AtomSep.ptsToUninit_split (outPtr + 8#64) 496 376 (by bv_omega)
    have s3 := AtomSep.ptsToUninit_split (outPtr + 0x1f8#64) 8 368 (by bv_omega)
    have a2 : (outPtr + 8#64) + 496#64 = outPtr + 0x1f8#64 := by bv_omega
    have a3 : (outPtr + 0x1f8#64) + 8#64 = outPtr + 0x200#64 := by bv_omega
    rw [show (880 : Nat) = 8 + 872 from rfl, s1,
        show (872 : Nat) = 496 + 376 from rfl, s2, a2,
        show (376 : Nat) = 8 + 368 from rfl, s3, a3]
  have h520Eq : ptsToU64 (ab 0 + 504#64 + 16#64) .full (BitVec.ofNat 64 ct1.length) =
      ptsToU64 (ab 0 + 520#64) .full (BitVec.ofNat 64 ct1.length) := by
    have h520Addr : ab 0 + 504#64 + 16#64 = ab 0 + 520#64 := by bv_omega
    rw [h520Addr]
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ ptsTo (selfPtr + 0x1d0#64) .full u4 ∗
        (ptsToU64 (ab 0 + 504#64) .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (ab 0 + 504#64 + 8#64) .full bufPtr) ∗
        ptsToU64 (ab 0 + 504#64 + 16#64) .full (BitVec.ofNat 64 ct1.length) ∗
        ptsToUninit (ab 0 + 528#64) 96 ∗ ptsToUninit outPtr 880 ∗ _) ?_
  rw [hSelf1d0Split, hCt1LoJoin, h520Eq, hAb528Split, hOutSplit]
  generalize hu4Lo : u4.take 8 = u4Lo
  generalize hct1Lo : leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr = ct1Lo16
  have hLenU4Lo : u4Lo.length = 8 := by rw [← hu4Lo]; simp [hLenU4]
  have hLenCt1Lo : ct1Lo16.length = 16 := by rw [← hct1Lo]; simp
  prog_enter
  prog_steps_block 30
  prog_steps_block 5
  dsimp only [ProofLib.V4.MemW.bytes]
  rw [encode_decode_w128 u0 hLenU0, encode_decode_w128 u1 hLenU1, encode_decode_w128 u2 hLenU2,
      encode_decode_w128 u3 hLenU3, encode_decode_w128 ct1Lo16 hLenCt1Lo, encode_decode_w64 u4Lo hLenU4Lo]
  -- Rejoin `ab 0 + 592` (8B) + `600` (16B) + `616` (8B) -> 2×16B at `592`, `608`
  set bsTail32 := u4Lo ++ ct1Lo16 ++ leBytes64 (BitVec.ofNat 64 ct1.length) with hbsTail32Def
  have hLenTail32 : bsTail32.length = 32 := by simp [hbsTail32Def, hLenU4Lo, hLenCt1Lo]
  have h592Split :
      (ptsTo (ab 0 + 592#64) .full u4Lo ∗ ptsTo (ab 0 + 600#64) .full ct1Lo16 ∗
       ptsTo (ab 0 + 616#64) .full (Val.encodeLE .w64 (Val.int .w64 (BitVec.ofNat 64 ct1.length)))) =
      (ptsTo (ab 0 + 592#64) .full (bsTail32.take 16) ∗
       ptsTo (ab 0 + 608#64) .full (bsTail32.drop 16)) := by
    have o8 : (ab 0 + 592#64) + 8#64 = ab 0 + 600#64 := by bv_omega
    have o24 : (ab 0 + 592#64) + 24#64 = ab 0 + 616#64 := by bv_omega
    have o16 : (ab 0 + 592#64) + 16#64 = ab 0 + 608#64 := by bv_omega
    change (ptsTo (ab 0 + 592#64) .full u4Lo ∗ ptsTo (ab 0 + 600#64) .full ct1Lo16 ∗
      ptsTo (ab 0 + 616#64) .full (leBytes64 (BitVec.ofNat 64 ct1.length))) = _
    rw [← o8, ← o24, ptsTo_32_from_8_16_8 (ab 0 + 592#64) u4Lo ct1Lo16
      (leBytes64 (BitVec.ofNat 64 ct1.length)) hLenU4Lo hLenCt1Lo (by simp),
      ← hbsTail32Def, ptsTo_32_to_2x16 _ bsTail32 hLenTail32, o16]
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0 + 592#64) .full u4Lo ∗ ptsTo (ab 0 + 600#64) .full ct1Lo16 ∗
         ptsTo (ab 0 + 616#64) .full (Val.encodeLE .w64 (Val.int .w64 (BitVec.ofNat 64 ct1.length)))) ∗ _) ?_
  rw [h592Split]
  generalize ht0 : bsTail32.take 16 = t0
  generalize ht1 : bsTail32.drop 16 = t1
  have hLenT0 : t0.length = 16 := by rw [← ht0]; simp [hLenTail32]
  have hLenT1 : t1.length = 16 := by rw [← ht1]; simp [hLenTail32]
  prog_steps_block
  dsimp only [ProofLib.V4.MemW.bytes]
  rw [encode_decode_w128 t0 hLenT0, encode_decode_w128 t1 hLenT1]
  -- Call 3a: `memcpy(ab 0 + 624, selfPtr, 0x190)`
  have hAb624_400 : (ab 0 + 624#64).toNat + 400 ≤ 2 ^ 64 := by bv_omega
  have h624Bupd :
      (ptsTo (ab 0 + 624#64) .full (Val.encodeLE .w64 (Val.int .w64 self.uc.epoch)) ∗
       ptsToUninit (ab 0 + 632#64) 392) ⊢ |==> ptsToUninit (ab 0 + 624#64) 400 := by
    have h1 := bupd_ptsTo_len (ab 0 + 624#64)
      (Val.encodeLE .w64 (Val.int .w64 self.uc.epoch)) (n := 8) (by simp [Val.encodeLE])
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono h1 (AtomSep.Entails.refl _)) ?_
    refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) ?_
    refine AtomSep.bupd_mono ?_
    rw [uninit_join (ab 0 + 624#64) 8 392 (by bv_omega) (by bv_omega)]
    exact AtomSep.Entails.refl _
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ ((ptsTo (ab 0 + 624#64) .full (Val.encodeLE .w64 (Val.int .w64 self.uc.epoch)) ∗
          ptsToUninit (ab 0 + 632#64) 392) ∗ ptsTo selfPtr .full bsEk) ∗ _) ?_
  refine hdrSent_call_memcpy_bupd rfl (by simp [hLenEk]) hAb624_400 hSelf400
    (AtomSep.Entails.trans
      (AtomSep.sepConj_mono
        (AtomSep.Entails.trans (AtomSep.sepConj_mono h624Bupd (AtomSep.Entails.refl _))
          (AtomSep.bupd_frame_r _ _))
        (AtomSep.Entails.refl _))
      (AtomSep.bupd_frame_r _ _))
    fun _r1 => ?_
  -- Join `ab 0 + 624` (400B) + `ab 0 + 1024..1120` (96B) -> 496B (`0x1f0`)
  set ct1Bytes := ct1Lo16 ++ leBytes64 (BitVec.ofNat 64 ct1.length) with hct1BytesDef
  have hLenCt1Bytes : ct1Bytes.length = 24 := by simp [hct1BytesDef, hLenCt1Lo]
  have h96Eq : (bsUc.take 64 ++ bsTail32) = bsA ++ bsDk ++ ct1Bytes := by
    have hUc72 : bsUc.take 64 ++ u4Lo = bsA ++ bsDk := by
      rw [← hu4Lo, ← hu4, hbsUcDef]
      have h1 : (bsA ++ bsDk ++ leBytes64 self.uc.epoch).take 64 ++
          ((bsA ++ bsDk ++ leBytes64 self.uc.epoch).drop 64).take 8 =
          (bsA ++ bsDk ++ leBytes64 self.uc.epoch).take 72 := by rw [← List.take_add]
      rw [h1, List.take_append_of_le_length (by simp [hLenA, hLenDk]),
          List.take_of_length_le (by simp [hLenA, hLenDk])]
    rw [hbsTail32Def, hct1BytesDef]; simp only [← List.append_assoc, hUc72]
  have hAb624Join496 :
      (ptsTo (ab 0 + 624#64) .full bsEk ∗
       ptsTo (ab 0 + 1024#64) .full u0 ∗ ptsTo (ab 0 + 1040#64) .full u1 ∗
       ptsTo (ab 0 + 1056#64) .full u2 ∗ ptsTo (ab 0 + 1072#64) .full u3 ∗
       ptsTo (ab 0 + 1088#64) .full t0 ∗ ptsTo (ab 0 + 1104#64) .full t1) =
      ptsTo (ab 0 + 624#64) .full (bsEk ++ (bsA ++ bsDk ++ ct1Bytes)) := by
    have h64 :
        (ptsTo (ab 0 + 1024#64) .full u0 ∗ ptsTo (ab 0 + 1040#64) .full u1 ∗
         ptsTo (ab 0 + 1056#64) .full u2 ∗ ptsTo (ab 0 + 1072#64) .full u3) =
        ptsTo (ab 0 + 1024#64) .full (bsUc.take 64) := by
      rw [← hu0, ← hu1, ← hu2, ← hu3]
      have o1 : (ab 0 + 1024#64) + 16#64 = ab 0 + 1040#64 := by bv_omega
      have o2 : (ab 0 + 1024#64) + 32#64 = ab 0 + 1056#64 := by bv_omega
      have o3 : (ab 0 + 1024#64) + 48#64 = ab 0 + 1072#64 := by bv_omega
      have h4x := LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase.ptsTo_64_to_4x16
        (ab 0 + 1024#64) (bsUc.take 64) (by simp [hLenUc])
      simp only [List.take_take, List.drop_take, Nat.min_eq_left (by omega : 16 ≤ 64),
        Nat.min_eq_left (by omega : 16 ≤ 48), Nat.min_eq_left (by omega : 16 ≤ 32)] at h4x
      rw [← o1, ← o2, ← o3, ← h4x]
    have h32 :
        (ptsTo (ab 0 + 1088#64) .full t0 ∗ ptsTo (ab 0 + 1104#64) .full t1) =
        ptsTo (ab 0 + 1088#64) .full bsTail32 := by
      rw [← ht0, ← ht1]
      have o16 : (ab 0 + 1088#64) + 16#64 = ab 0 + 1104#64 := by bv_omega
      rw [← o16, ← ptsTo_32_to_2x16 _ bsTail32 hLenTail32]
    have h96 :
        (ptsTo (ab 0 + 1024#64) .full (bsUc.take 64) ∗ ptsTo (ab 0 + 1088#64) .full bsTail32) =
        ptsTo (ab 0 + 1024#64) .full (bsA ++ bsDk ++ ct1Bytes) := by
      have o64 : (ab 0 + 1024#64) + 64#64 = ab 0 + 1088#64 := by bv_omega
      have hl64 : (bsUc.take 64).length = 64 := by simp [hLenUc]
      have hApp : ptsTo (ab 0 + 1024#64) .full (bsUc.take 64 ++ bsTail32) =
          (ptsTo (ab 0 + 1024#64) .full (bsUc.take 64) ∗
           ptsTo ((ab 0 + 1024#64) + BitVec.ofNat 64 (bsUc.take 64).length) .full bsTail32) :=
        AtomSep.ptsTo_append (by rw [hl64, hLenTail32]; omega)
      rw [← h96Eq, hApp, hl64, o64]
    have h496 :
        ptsTo (ab 0 + 624#64) .full (bsEk ++ (bsA ++ bsDk ++ ct1Bytes)) =
        (ptsTo (ab 0 + 624#64) .full bsEk ∗
         ptsTo (ab 0 + 1024#64) .full (bsA ++ bsDk ++ ct1Bytes)) := by
      rw [AtomSep.ptsTo_append (by simp [hLenEk, hLenA, hLenDk, hLenCt1Bytes]), hLenEk]
      have h1024 : (ab 0 + 624#64) + 400#64 = ab 0 + 1024#64 := by bv_omega
      rw [h1024]
    calc _ = (ptsTo (ab 0 + 624#64) .full bsEk ∗
              ((ptsTo (ab 0 + 1024#64) .full u0 ∗ ptsTo (ab 0 + 1040#64) .full u1 ∗
                ptsTo (ab 0 + 1056#64) .full u2 ∗ ptsTo (ab 0 + 1072#64) .full u3) ∗
               (ptsTo (ab 0 + 1088#64) .full t0 ∗ ptsTo (ab 0 + 1104#64) .full t1))) := by
              simp only [AtomSep.sepConj_assoc]
      _ = (ptsTo (ab 0 + 624#64) .full bsEk ∗
            (ptsTo (ab 0 + 1024#64) .full (bsUc.take 64) ∗
             ptsTo (ab 0 + 1088#64) .full bsTail32)) := by rw [h64, h32]
      _ = ptsTo (ab 0 + 624#64) .full (bsEk ++ (bsA ++ bsDk ++ ct1Bytes)) := by rw [h96, h496]
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0 + 624#64) .full bsEk ∗
         ptsTo (ab 0 + 1024#64) .full u0 ∗ ptsTo (ab 0 + 1040#64) .full u1 ∗
         ptsTo (ab 0 + 1056#64) .full u2 ∗ ptsTo (ab 0 + 1072#64) .full u3 ∗
         ptsTo (ab 0 + 1088#64) .full t0 ∗ ptsTo (ab 0 + 1104#64) .full t1) ∗ _) ?_
  rw [hAb624Join496]
  -- Call 3b: `memcpy(outPtr + 8, ab 0 + 624, 0x1f0)`
  prog_steps_block
  have hOut8_496 : (outPtr + 8#64).toNat + 496 ≤ 2 ^ 64 := by bv_omega
  have hAb624_496 : (ab 0 + 624#64).toNat + 496 ≤ 2 ^ 64 := by bv_omega
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (outPtr + 8#64) (0x1f0#64).toNat ∗
         ptsTo (ab 0 + 624#64) .full (bsEk ++ (bsA ++ bsDk ++ ct1Bytes))) ∗ _) ?_
  refine hdrSent_call_memcpy rfl (by simp [hLenEk, hLenA, hLenDk, hLenCt1Bytes])
    hOut8_496 hAb624_496 fun _r2 => ?_
  prog_steps_block
  -- Materialize `ptsToUninit (outPtr + 0x200#64) 368` into `tail368` before the last call
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (outPtr + 0x200#64) 368 ∗ _) ?_
  refine (ProofLib.Core.V5.instElimUninitWpOpsProgCall
    arm64V4Arch hdrSentProg (hdrSentExt deps) { } ab (fun o _ => onExit o)
    3 4 [2] [] _ _).elim_uninit (outPtr + 0x200#64) 368 _ fun tail368 hTail368 => ?_
  change (ptsTo (outPtr + 0x200#64) .full tail368 ∗ _) ⊢ _
  -- Call 3c: `drop_glue<[SortedSetPt; 16]>(ab 0 + 104)`
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ PolyDecoderOwn m.Block (ab 0 + 104#64) .full dec1 ∗ _) ?_
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono (polyDecoderOwn_pts_len m.Block (ab 0 + 104#64) dec1) (AtomSep.Entails.refl _)) ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun hDecPts16 => ?_
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ (PolyDecoderOwn m.Block (ab 0 + 104#64) .full dec1 ∗ m.Heap pa2 sa2) ∗ _) ?_
  refine wpProgOps_call_ext_gpr0_bupd
    (xs := [ab 0 + 104#64])
    (preFn := fun xs => match xs with
      | [p] =>
        ⌜p = ab 0 + 104#64 ∧ (ab 0 + 104#64).toNat + 0x180 ≤ 2 ^ 64⌝ ∗
        SortedSetSliceOwn m.Block (ab 0 + 104#64) .full dec1.pts ∗ m.Heap pa2 sa2
      | _ => ⌜False⌝)
    (postFn := fun _ _ =>
      ∃ₛ pa' : Nat, ⌜pa2 ≤ pa'⌝ ∗ ptsToUninit (ab 0 + 104#64) 0x180 ∗ m.Heap pa' sa2)
    rfl ⟨ab 0 + 104#64, dec1.pts, pa2, sa2, hDecPts16, rfl⟩ rfl rfl
    (by
      refine AtomSep.Entails.trans
        (AtomSep.sepConj_mono
          (AtomSep.sepConj_mono
            (polyDecoder_prepare_drop m.Block (ab 0 + 104#64) dec1)
            (AtomSep.Entails.refl _))
          (AtomSep.Entails.refl _)) ?_
      refine AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_frame_r _ _) (AtomSep.Entails.refl _)) ?_
      refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) ?_
      refine AtomSep.bupd_mono ?_
      rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun _ => ?_
      refine AtomSep.Entails.trans (by sep_perm :
        _ ⊢ (SortedSetSliceOwn m.Block (ab 0 + 104#64) .full dec1.pts ∗ m.Heap pa2 sa2) ∗ _) ?_
      exact AtomSep.sepConj_mono
        (AtomSep.pure_sepConj_intro_left ⟨rfl, by bv_omega⟩ (AtomSep.Entails.refl _))
        (AtomSep.Entails.refl _)) ?_
  refine sep_exists_l fun pa3 => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun hpa3 => ?_
  -- Repack `.done` output
  have hOutDoneRepack :
      (ptsTo outPtr .full (Val.encodeLE .w64 (Val.int .w64 2#64)) ∗
       ptsTo (outPtr + 8#64) .full (bsEk ++ (bsA ++ bsDk ++ ct1Bytes)) ∗
       ptsTo (outPtr + 0x1f8#64) .full (Val.encodeLE .w64 (Val.int .w64 self.uc.epoch)) ∗
       ptsTo (outPtr + 0x200#64) .full tail368 ∗
       HEk ∗ HA ∗ HDk ∗
       (if cap = 0 then emp else
          ptsTo bufPtr .full ct1 ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 ct1.length) (cap - ct1.length) ∗
          m.Block bufPtr cap)) ⊢
      HeaderSentRecvCt1OutOwn m.Block outPtr .full
        (.done { uc := { epoch := self.uc.epoch, auth := self.uc.auth, dk := self.uc.dk, ct1 := ct1 },
                 sending_ek := self.sending_ek }) := by
    have hs1 : ptsTo (outPtr + 8#64) .full (bsEk ++ (bsA ++ bsDk ++ ct1Bytes)) =
        (ptsTo (outPtr + 8#64) .full bsEk ∗
         ptsTo ((outPtr + 8#64) + 0x190#64) .full (bsA ++ bsDk ++ ct1Bytes)) := by
      rw [AtomSep.ptsTo_append (by simp [hLenEk, hLenA, hLenDk, hLenCt1Bytes]), hLenEk]
    have hs2 : ptsTo ((outPtr + 8#64) + 0x190#64) .full (bsA ++ bsDk ++ ct1Bytes) =
        (ptsTo ((outPtr + 8#64) + 0x190#64) .full bsA ∗
         ptsTo (((outPtr + 8#64) + 0x190#64) + 0x30#64) .full bsDk ∗
         ptsTo (((outPtr + 8#64) + 0x190#64) + 0x48#64) .full ct1Bytes) := by
      have p1 : ptsTo ((outPtr + 8#64) + 0x190#64) .full (bsA ++ bsDk) =
          (ptsTo ((outPtr + 8#64) + 0x190#64) .full bsA ∗
           ptsTo (((outPtr + 8#64) + 0x190#64) + 0x30#64) .full bsDk) := by
        rw [AtomSep.ptsTo_append (by omega), hLenA]
      have p2 : ptsTo ((outPtr + 8#64) + 0x190#64) .full ((bsA ++ bsDk) ++ ct1Bytes) =
          (ptsTo ((outPtr + 8#64) + 0x190#64) .full (bsA ++ bsDk) ∗
           ptsTo (((outPtr + 8#64) + 0x190#64) + 0x48#64) .full ct1Bytes) := by
        rw [AtomSep.ptsTo_append (by simp [hLenA, hLenDk, hLenCt1Bytes]), List.length_append, hLenA, hLenDk]
      rw [p2, p1, AtomSep.sepConj_assoc]
    have hsCt1 : ptsTo (((outPtr + 8#64) + 0x190#64) + 0x48#64) .full ct1Bytes =
        (ptsToU64 (((outPtr + 8#64) + 0x190#64) + 0x48#64) .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 ((((outPtr + 8#64) + 0x190#64) + 0x48#64) + 8#64) .full bufPtr ∗
         ptsToU64 ((((outPtr + 8#64) + 0x190#64) + 0x48#64) + 16#64) .full (BitVec.ofNat 64 ct1.length)) := by
      rw [hct1BytesDef, ← hct1Lo]
      have q1 : ptsTo (((outPtr + 8#64) + 0x190#64) + 0x48#64) .full
          ((leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr) ++ leBytes64 (BitVec.ofNat 64 ct1.length)) =
          (ptsTo (((outPtr + 8#64) + 0x190#64) + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr) ∗
           ptsTo ((((outPtr + 8#64) + 0x190#64) + 0x48#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 ct1.length))) := by
        rw [AtomSep.ptsTo_append (by simp)]; simp
      rw [q1, ← u64_pair_eq_ptsTo16, AtomSep.sepConj_assoc]
      rfl
    rw [hs1, hs2, hsCt1]
    unfold HeaderSentRecvCt1OutOwn ChunkedCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ tail368)
    refine AtomSep.pure_sepConj_intro_left ⟨houtBnd, hTail368⟩ ?_
    have hEpAddr : ((outPtr + 8#64) + 0x190#64) + 0x60#64 = outPtr + 0x1f8#64 := by bv_omega
    rw [hEpAddr]
    have hCt1Own :
        (ptsToU64 (((outPtr + 8#64) + 0x190#64) + 0x48#64) .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 ((((outPtr + 8#64) + 0x190#64) + 0x48#64) + 8#64) .full bufPtr ∗
         ptsToU64 ((((outPtr + 8#64) + 0x190#64) + 0x48#64) + 16#64) .full (BitVec.ofNat 64 ct1.length) ∗
         (if cap = 0 then emp else
            ptsTo bufPtr .full ct1 ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 ct1.length) (cap - ct1.length) ∗
            m.Block bufPtr cap)) ⊢
        SpqrByteVecOwn m.Block (((outPtr + 8#64) + 0x190#64) + 0x48#64) .full ct1 := by
      unfold SpqrByteVecOwn
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ cap)
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bufPtr)
      simp only [↓reduceIte]
      exact AtomSep.pure_sepConj_intro_left ⟨by bv_omega, hCt1Le, hCap63, hBufNe, hBufBnd⟩
        (AtomSep.Entails.refl _)
    change (ptsToU64 outPtr .full 2#64 ∗ _ ∗ ptsToU64 (outPtr + 0x1f8#64) .full self.uc.epoch ∗ _) ⊢ _
    refine AtomSep.Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 outPtr .full 2#64 ∗
          ((ptsTo (outPtr + 8#64) .full bsEk ∗ HEk) ∗
           ((ptsTo ((outPtr + 8#64) + 0x190#64) .full bsA ∗ HA) ∗
            (ptsTo (((outPtr + 8#64) + 0x190#64) + 0x30#64) .full bsDk ∗ HDk) ∗
            (ptsToU64 (((outPtr + 8#64) + 0x190#64) + 0x48#64) .full (BitVec.ofNat 64 cap) ∗
             ptsToU64 ((((outPtr + 8#64) + 0x190#64) + 0x48#64) + 8#64) .full bufPtr ∗
             ptsToU64 ((((outPtr + 8#64) + 0x190#64) + 0x48#64) + 16#64) .full (BitVec.ofNat 64 ct1.length) ∗
             (if cap = 0 then emp else
                ptsTo bufPtr .full ct1 ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 ct1.length) (cap - ct1.length) ∗
                m.Block bufPtr cap)) ∗
            ptsToU64 (outPtr + 0x1f8#64) .full self.uc.epoch)) ∗
          ptsTo (outPtr + 0x200#64) .full tail368) ?_
    exact AtomSep.sepConj_mono (AtomSep.Entails.refl _)
      (AtomSep.sepConj_mono
        (AtomSep.pure_sepConj_intro_left (by bv_omega)
          (AtomSep.sepConj_mono (hRepEk (outPtr + 8#64) (by bv_omega))
            (AtomSep.pure_sepConj_intro_left (by bv_omega)
              (AtomSep.sepConj_mono (hRepA ((outPtr + 8#64) + 0x190#64) (by bv_omega))
                (AtomSep.sepConj_mono (hRepDk (((outPtr + 8#64) + 0x190#64) + 0x30#64) (by bv_omega))
                  (AtomSep.sepConj_mono hCt1Own (AtomSep.Entails.refl _)))))))
        (AtomSep.Entails.refl _))
  -- Turn `selfPtr` back into `|==> ptsToUninit selfPtr 880`
  have hSelfUninit2 :
      (ptsTo selfPtr .full bsEk ∗
       ptsTo (selfPtr + 0x190#64) .full u0 ∗ ptsTo (selfPtr + 0x1a0#64) .full u1 ∗
       ptsTo (selfPtr + 0x1b0#64) .full u2 ∗ ptsTo (selfPtr + 0x1c0#64) .full u3 ∗
       ptsTo (selfPtr + 0x1d0#64) .full u4Lo ∗ ptsTo (selfPtr + 0x1d8#64) .full (u4.drop 8) ∗
       ptsTo (selfPtr + 0x1e0#64) .full bsDec) ⊢ |==> ptsToUninit selfPtr 0x370 := by
    have hU4Back :
        (ptsTo (selfPtr + 0x1d0#64) .full u4Lo ∗ ptsTo (selfPtr + 0x1d8#64) .full (u4.drop 8)) =
        ptsTo (selfPtr + 0x1d0#64) .full u4 := by rw [← hu4Lo, ← hSelf1d0Split]
    refine AtomSep.Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (selfPtr + 0x1d0#64) .full u4Lo ∗ ptsTo (selfPtr + 0x1d8#64) .full (u4.drop 8)) ∗ _) ?_
    rw [hU4Back]
    refine AtomSep.Entails.trans (by sep_perm :
      _ ⊢ ptsTo selfPtr .full bsEk ∗
          ptsTo (selfPtr + 0x190#64) .full u0 ∗ ptsTo (selfPtr + 0x1a0#64) .full u1 ∗
          ptsTo (selfPtr + 0x1b0#64) .full u2 ∗ ptsTo (selfPtr + 0x1c0#64) .full u3 ∗
          ptsTo (selfPtr + 0x1d0#64) .full u4 ∗ ptsTo (selfPtr + 0x1e0#64) .full bsDec) ?_
    exact selfPtr_to_uninit selfPtr bsEk bsUc u0 u1 u2 u3 u4 bsDec
      hLenEk hLenUc hLenDec hu0 hu1 hu2 hu3 hu4
  -- Reclaim all 1504B of `ab 0` deterministically
  have hStackReclaim2 :
      (ptsTo (ab 0) .full (leBytes64 0#64) ∗
       ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (Val.int .w64 self.uc.epoch)) ∗
       ptsTo (ab 0 + 16#64) .full u0 ∗ ptsTo (ab 0 + 32#64) .full u1 ∗
       ptsTo (ab 0 + 48#64) .full u2 ∗ ptsTo (ab 0 + 64#64) .full u3 ∗
       ptsTo (ab 0 + 80#64) .full u4Lo ∗ ptsToU64 (ab 0 + 88#64) .full self.uc.epoch ∗
       ptsToUninit (ab 0 + 96#64) 8 ∗
       ptsToUninit (ab 0 + 104#64) 0x180 ∗ ptsToUninit (ab 0 + 104#64 + 0x180#64) 16 ∗
       ptsTo (ab 0 + 504#64) .full ct1Lo16 ∗ ptsToU64 (ab 0 + 520#64) .full (BitVec.ofNat 64 ct1.length) ∗
       ptsTo (ab 0 + 528#64) .full u0 ∗ ptsTo (ab 0 + 544#64) .full u1 ∗
       ptsTo (ab 0 + 560#64) .full u2 ∗ ptsTo (ab 0 + 576#64) .full u3 ∗
       ptsTo (ab 0 + 592#64) .full t0 ∗ ptsTo (ab 0 + 608#64) .full t1 ∗
       ptsTo (ab 0 + 624#64) .full (bsEk ++ (bsA ++ bsDk ++ ct1Bytes)) ∗
       ptsToUninit (ab 0 + 1120#64) 384) ⊢
      |==> ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
        spqrChunkedRecvEkHdr_l2.allocas ab := by
    have h0 := bupd_ptsTo_len (ab 0) (leBytes64 0#64) (n := 8) (by simp)
    have h1 := bupd_ptsTo_len (ab 0 + 8#64) (Val.encodeLE .w64 (Val.int .w64 self.uc.epoch)) (n := 8) (by simp [Val.encodeLE])
    have h2 := bupd_ptsTo_len (ab 0 + 16#64) u0 hLenU0
    have h3 := bupd_ptsTo_len (ab 0 + 32#64) u1 hLenU1
    have h4 := bupd_ptsTo_len (ab 0 + 48#64) u2 hLenU2
    have h5 := bupd_ptsTo_len (ab 0 + 64#64) u3 hLenU3
    have h6 := bupd_ptsTo_len (ab 0 + 80#64) u4Lo hLenU4Lo
    have h7 : ptsToU64 (ab 0 + 88#64) .full self.uc.epoch ⊢ |==> ptsToUninit (ab 0 + 88#64) 8 :=
      bupd_ptsTo_len (ab 0 + 88#64) (leBytes64 self.uc.epoch) (n := 8) (by simp)
    have h8 : ptsToUninit (ab 0 + 96#64) 8 ⊢ |==> ptsToUninit (ab 0 + 96#64) 8 := AtomSep.bupd_intro _
    have h9 : ptsToUninit (ab 0 + 104#64) 0x180 ⊢ |==> ptsToUninit (ab 0 + 104#64) 0x180 := AtomSep.bupd_intro _
    have h10 : ptsToUninit (ab 0 + 104#64 + 0x180#64) 16 ⊢ |==> ptsToUninit (ab 0 + 104#64 + 0x180#64) 16 := AtomSep.bupd_intro _
    have h11 := bupd_ptsTo_len (ab 0 + 504#64) ct1Lo16 hLenCt1Lo
    have h12 : ptsToU64 (ab 0 + 520#64) .full (BitVec.ofNat 64 ct1.length) ⊢ |==> ptsToUninit (ab 0 + 520#64) 8 :=
      bupd_ptsTo_len (ab 0 + 520#64) (leBytes64 (BitVec.ofNat 64 ct1.length)) (n := 8) (by simp)
    have h13 := bupd_ptsTo_len (ab 0 + 528#64) u0 hLenU0
    have h14 := bupd_ptsTo_len (ab 0 + 544#64) u1 hLenU1
    have h15 := bupd_ptsTo_len (ab 0 + 560#64) u2 hLenU2
    have h16 := bupd_ptsTo_len (ab 0 + 576#64) u3 hLenU3
    have h17 := bupd_ptsTo_len (ab 0 + 592#64) t0 hLenT0
    have h18 := bupd_ptsTo_len (ab 0 + 608#64) t1 hLenT1
    have h19 := bupd_ptsTo_len (ab 0 + 624#64) (bsEk ++ (bsA ++ bsDk ++ ct1Bytes)) (n := 496)
      (by simp [hLenEk, hLenA, hLenDk, hLenCt1Bytes])
    have h20 : ptsToUninit (ab 0 + 1120#64) 384 ⊢ |==> ptsToUninit (ab 0 + 1120#64) 384 := AtomSep.bupd_intro _
    refine AtomSep.Entails.trans
      (bupd_pair_uninit h0 (bupd_pair_uninit h1 (bupd_pair_uninit h2 (bupd_pair_uninit h3
        (bupd_pair_uninit h4 (bupd_pair_uninit h5 (bupd_pair_uninit h6 (bupd_pair_uninit h7
          (bupd_pair_uninit h8 (bupd_pair_uninit h9 (bupd_pair_uninit h10 (bupd_pair_uninit h11
            (bupd_pair_uninit h12 (bupd_pair_uninit h13 (bupd_pair_uninit h14 (bupd_pair_uninit h15
              (bupd_pair_uninit h16 (bupd_pair_uninit h17 (bupd_pair_uninit h18
                (bupd_pair_uninit h19 h20)))))))))))))))))))) ?_
    refine AtomSep.bupd_mono ?_
    simp only [← AtomSep.sepConj_assoc]
    rw [uninit_join (ab 0) 8 8 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 16 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 32 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 48 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 64 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 80 8 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 88 8 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 96 8 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 104 384 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 488 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 504 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 520 8 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 528 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 544 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 560 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 576 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 592 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 608 16 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 624 496 (by bv_omega) (by bv_omega),
        uninit_join (ab 0) 1120 384 (by bv_omega) (by bv_omega)]
    exact midAllocaRes_1504 ab habBnd
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.Arm64.V4.Bridges.matchGprList]
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0) .full (leBytes64 0#64) ∗
         ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (Val.int .w64 self.uc.epoch)) ∗
         ptsTo (ab 0 + 16#64) .full u0 ∗ ptsTo (ab 0 + 32#64) .full u1 ∗
         ptsTo (ab 0 + 48#64) .full u2 ∗ ptsTo (ab 0 + 64#64) .full u3 ∗
         ptsTo (ab 0 + 80#64) .full u4Lo ∗ ptsToU64 (ab 0 + 88#64) .full self.uc.epoch ∗
         ptsToUninit (ab 0 + 96#64) 8 ∗
         ptsToUninit (ab 0 + 104#64) 0x180 ∗ ptsToUninit (ab 0 + 104#64 + 0x180#64) 16 ∗
         ptsTo (ab 0 + 504#64) .full ct1Lo16 ∗ ptsToU64 (ab 0 + 520#64) .full (BitVec.ofNat 64 ct1.length) ∗
         ptsTo (ab 0 + 528#64) .full u0 ∗ ptsTo (ab 0 + 544#64) .full u1 ∗
         ptsTo (ab 0 + 560#64) .full u2 ∗ ptsTo (ab 0 + 576#64) .full u3 ∗
         ptsTo (ab 0 + 592#64) .full t0 ∗ ptsTo (ab 0 + 608#64) .full t1 ∗
         ptsTo (ab 0 + 624#64) .full (bsEk ++ (bsA ++ bsDk ++ ct1Bytes)) ∗
         ptsToUninit (ab 0 + 1120#64) 384) ∗
        (ptsTo selfPtr .full bsEk ∗
         ptsTo (selfPtr + 0x190#64) .full u0 ∗ ptsTo (selfPtr + 0x1a0#64) .full u1 ∗
         ptsTo (selfPtr + 0x1b0#64) .full u2 ∗ ptsTo (selfPtr + 0x1c0#64) .full u3 ∗
         ptsTo (selfPtr + 0x1d0#64) .full u4Lo ∗ ptsTo (selfPtr + 0x1d8#64) .full (u4.drop 8) ∗
         ptsTo (selfPtr + 0x1e0#64) .full bsDec) ∗
        (ptsTo outPtr .full (Val.encodeLE .w64 (Val.int .w64 2#64)) ∗
         ptsTo (outPtr + 8#64) .full (bsEk ++ (bsA ++ bsDk ++ ct1Bytes)) ∗
         ptsTo (outPtr + 0x1f8#64) .full (Val.encodeLE .w64 (Val.int .w64 self.uc.epoch)) ∗
         ptsTo (outPtr + 0x200#64) .full tail368 ∗
         HEk ∗ HA ∗ HDk ∗
         (if cap = 0 then emp else
            ptsTo bufPtr .full ct1 ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 ct1.length) (cap - ct1.length) ∗
            m.Block bufPtr cap)) ∗
        ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap pa3 sa2 ∗ _) ?_
  refine AtomSep.Entails.trans
    (bupd_pair_uninit hStackReclaim2
      (AtomSep.Entails.trans
        (AtomSep.sepConj_mono hSelfUninit2 (AtomSep.sepConj_mono hOutDoneRepack (AtomSep.Entails.refl _)))
        (AtomSep.bupd_frame_r _ _))) ?_
  refine AtomSep.bupd_mono ?_
  refine AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ pa3)
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ sa2)
  refine AtomSep.pure_sepConj_intro_left ⟨by omega, hsa2⟩ ?_
  sep_frame

/-! ### Top-Level `AbiCallOk` Theorem -/

/-- `AbiCallOk` for `HeaderSent::recv_ct1_chunk` (`headerSentRecvCt1ChunkAtom`). -/
public theorem header_sent_recv_ct1_chunk_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk)
    (res : HeaderSentRecvChunk spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr headerSentRecvCt1ChunkAtom.id) ctx
      (headerSentRecvCt1ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self epoch chunk res physAvail slotsAvail
        (hdrSentPhysNeed deps self) (hdrSentSlotsNeed deps self) (hdrSentStackNeed deps)) := by
  refine abiCallOk_of_wpProgCall_gpr
    (hdrSentProg_linked hpl hctx deps) (sym := hdrSentSym) (ccId := 0) (tp := 0#64)
    hdrSent_cc0 (Nat.le_refl _)
    (fun xs =>
      ⌜xs = [outPtr, selfPtr, epoch, chunkPtr] ∧
        self.recv_ct1_chunk epoch chunk = .ok res ∧ DecoderRecvWf self.receiving_ct1 ∧
        outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x370 ≤ 2 ^ 64 ∧
        selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x370 ≤ 2 ^ 64 ∧
        chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧
        hdrSentPhysNeed deps self ≤ physAvail ∧ hdrSentSlotsNeed deps self ≤ slotsAvail⌝ ∗
      ptsToUninit outPtr 0x370 ∗
      ChunkedHeaderSentOwn m.Block selfPtr .full self ∗
      ChunkOwn chunkPtr dqChunk chunk ∗
      m.Heap physAvail slotsAvail)
    (fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - hdrSentPhysNeed deps self ≤ physAfter ∧
          slotsAvail - hdrSentSlotsNeed deps self ≤ slotsAfter⌝ ∗
        HeaderSentRecvCt1OutOwn m.Block outPtr .full res ∗
        ptsToUninit selfPtr 0x370 ∗
        ChunkOwn chunkPtr dqChunk chunk ∗
        m.Heap physAfter slotsAfter)
    (fun rb => by
      dsimp only [headerSentRecvCt1ChunkSpec, aapcs64GprVals]
      refine AtomSep.pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, hrest⟩ => ?_
      exact AtomSep.pure_sepConj_intro_left ⟨by simp [h0, h1, h2, h3], hrest⟩
        (AtomSep.Entails.refl _))
    (fun _ _ => AtomSep.Entails.refl _) ?_
  intro xs _
  have hDropCtx : ctx ⊢ emp := by sep_frame
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono hDropCtx (AtomSep.Entails.refl _)) ?_
  rw [AtomSep.emp_sepConj]
  refine AtomSep.pure_sepConj_elim_left
    fun ⟨hxs, hok, hwfDec, _, houtBnd, _, hselfBnd, hchunkBnd, hphysLe, hslotsLe⟩ => ?_
  subst hxs
  obtain ⟨hEpEq, dec1, optMsg, hAdd, hDec, hRes⟩ :=
    LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase.unpack_hdrSent_ok hok
  prog_inline; intro ab habLay; dsimp only [List.map]
  have habAl16 : (ab 0).toNat % 16 = 0 := by
    change ProofLib.Arm64.V4.FrameChunksAbLayout
      spqrChunkedRecvEkHdr_hints.frameSize spqrChunkedRecvEkHdr_hints.chunks ab at habLay
    unfold ProofLib.Arm64.V4.FrameChunksAbLayout at habLay
    rcases habLay with ⟨sp0, hsp16, rfl⟩
    have hoff : ProofLib.Arm64.V4.frameChunksAb sp0
        spqrChunkedRecvEkHdr_hints.frameSize spqrChunkedRecvEkHdr_hints.chunks 0 =
        sp0 + (-1568#64) := by
      dsimp only [ProofLib.Arm64.V4.frameChunksAb]; congr 1
    rw [hoff]; bv_omega
  prog_alloca_split (ab 0) into [8, 8, 16, 16, 16, 16, 16, 8, 400, 24, 96, 880]
  change (_ ∗ ⌜(ab 0).toNat + 1504 ≤ 2 ^ 64⌝ ∗
      ((ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
        ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
        ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
        ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
        ptsToUninit (ab 0 + 104#64) 400 ∗ ptsToUninit (ab 0 + 504#64) 24 ∗
        ptsToUninit (ab 0 + 528#64) 96 ∗ ptsToUninit (ab 0 + 624#64) 880) ∗ emp)) ⊢ _
  rw [AtomSep.sepConj_emp]
  have hSelfUnp :
      ChunkedHeaderSentOwn m.Block selfPtr .full self ⊢
        PolyEncoderOwn m.Block selfPtr .full self.sending_ek ∗
        AuthenticatorOwn m.Block (selfPtr + 0x190#64) .full self.uc.auth ∗
        SpqrByteVecOwn m.Block (selfPtr + 0x1c0#64) .full self.uc.dk ∗
        ptsToU64 (selfPtr + 0x1d8#64) .full self.uc.epoch ∗
        PolyDecoderOwn m.Block (selfPtr + 0x1e0#64) .full self.receiving_ct1 := by
    unfold ChunkedHeaderSentOwn UnchunkedEkSentOwn
    refine AtomSep.pure_sepConj_elim_left fun _ => ?_
    have h1 : (selfPtr + 0x190#64) + 0x30#64 = selfPtr + 0x1c0#64 := by bv_omega
    have h2 : (selfPtr + 0x190#64) + 0x48#64 = selfPtr + 0x1d8#64 := by bv_omega
    rw [h1, h2]; sep_frame
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono
    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
      (AtomSep.sepConj_mono hSelfUnp (AtomSep.Entails.refl _)))
    (AtomSep.Entails.refl _)) ?_
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ ⌜(ab 0).toNat + 1504 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit outPtr 0x370 ∗
       PolyEncoderOwn m.Block selfPtr .full self.sending_ek ∗
       AuthenticatorOwn m.Block (selfPtr + 0x190#64) .full self.uc.auth ∗
       SpqrByteVecOwn m.Block (selfPtr + 0x1c0#64) .full self.uc.dk ∗
       ptsToU64 (selfPtr + 0x1d8#64) .full self.uc.epoch ∗
       PolyDecoderOwn m.Block (selfPtr + 0x1e0#64) .full self.receiving_ct1 ∗
       ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap physAvail slotsAvail ∗
       ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
       ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
       ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
       ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
       ptsToUninit (ab 0 + 104#64) 400 ∗ ptsToUninit (ab 0 + 504#64) 24 ∗
       ptsToUninit (ab 0 + 528#64) 96 ∗ ptsToUninit (ab 0 + 624#64) 880)) ?_
  refine AtomSep.pure_sepConj_elim_left fun habBnd => ?_
  -- Block 0 (`epoch ≠ self.uc.epoch` is false) -> Block 1
  prog_enter
  prog_steps_block
  prog_branch
  have hSelf190 : (selfPtr + 0x190#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hSelf1c0 : (selfPtr + 0x1c0#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hSelf1e0 : (selfPtr + 0x1e0#64).toNat + 400 ≤ 2 ^ 64 := by bv_omega
  have hAb104Bnd : (ab 0 + 104#64).toNat + 400 ≤ 2 ^ 64 := by bv_omega
  have hAb104Al : (ab 0 + 104#64).toNat % 8 = 0 := by bv_omega
  have hAb504Bnd : (ab 0 + 504#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hAb504Al : (ab 0 + 504#64).toNat % 8 = 0 := by bv_omega
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ AuthenticatorOwn m.Block (selfPtr + 0x190#64) .full self.uc.auth ∗ _) ?_
  refine sep_open_reloc (selfPtr + 0x190#64)
    (LibsignalBinary.Proofs.Spqr.RelocOwn.relocatable_authenticatorOwn m.Block self.uc.auth)
    hSelf190 fun bsA HA hLenA hRepA => ?_
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ SpqrByteVecOwn m.Block (selfPtr + 0x1c0#64) .full self.uc.dk ∗ _) ?_
  refine sep_open_reloc (selfPtr + 0x1c0#64)
    (LibsignalBinary.Proofs.Spqr.RelocOwn.relocatable_spqrByteVecOwn m.Block self.uc.dk)
    hSelf1c0 fun bsDk HDk hLenDk hRepDk => ?_
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ PolyDecoderOwn m.Block (selfPtr + 0x1e0#64) .full self.receiving_ct1 ∗ _) ?_
  refine sep_open_reloc (selfPtr + 0x1e0#64)
    (LibsignalBinary.Proofs.Spqr.RelocOwn.relocatable_polyDecoderOwn m.Block self.receiving_ct1)
    hSelf1e0 fun bsDec HDec hLenDec hRepDec => ?_
  set bsUc := bsA ++ bsDk ++ leBytes64 self.uc.epoch with hbsUcDef
  have hLenUc : bsUc.length = 80 := by simp [hbsUcDef, hLenA, hLenDk]
  have hUcJoin :
      (ptsTo (selfPtr + 0x190#64) .full bsA ∗
       ptsTo (selfPtr + 0x1c0#64) .full bsDk ∗
       ptsToU64 (selfPtr + 0x1d8#64) .full self.uc.epoch) =
      (ptsTo (selfPtr + 0x190#64) .full (bsUc.take 16) ∗
       ptsTo (selfPtr + 0x1a0#64) .full ((bsUc.drop 16).take 16) ∗
       ptsTo (selfPtr + 0x1b0#64) .full ((bsUc.drop 32).take 16) ∗
       ptsTo (selfPtr + 0x1c0#64) .full ((bsUc.drop 48).take 16) ∗
       ptsTo (selfPtr + 0x1d0#64) .full (bsUc.drop 64)) := by
    have ha1 : (selfPtr + 0x190#64) + 48#64 = selfPtr + 0x1c0#64 := by bv_omega
    have ha2 : (selfPtr + 0x190#64) + 72#64 = selfPtr + 0x1d8#64 := by bv_omega
    have hb1 : (selfPtr + 0x190#64) + 16#64 = selfPtr + 0x1a0#64 := by bv_omega
    have hb2 : (selfPtr + 0x190#64) + 32#64 = selfPtr + 0x1b0#64 := by bv_omega
    have hb3 : (selfPtr + 0x190#64) + 48#64 = selfPtr + 0x1c0#64 := by bv_omega
    have hb4 : (selfPtr + 0x190#64) + 64#64 = selfPtr + 0x1d0#64 := by bv_omega
    change (ptsTo (selfPtr + 0x190#64) .full bsA ∗
      ptsTo (selfPtr + 0x1c0#64) .full bsDk ∗
      ptsTo (selfPtr + 0x1d8#64) .full (leBytes64 self.uc.epoch)) = _
    rw [← ha1, ← ha2, ptsTo_join_3 (selfPtr + 0x190#64) bsA bsDk (leBytes64 self.uc.epoch)
      hLenA hLenDk (by simp), ← hbsUcDef, ptsTo_80_to_5x16 _ bsUc hLenUc, hb1, hb2, hb3, hb4]
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (selfPtr + 0x190#64) .full bsA ∗
         ptsTo (selfPtr + 0x1c0#64) .full bsDk ∗
         ptsToU64 (selfPtr + 0x1d8#64) .full self.uc.epoch) ∗ _) ?_
  rw [hUcJoin]
  generalize hu0 : bsUc.take 16 = u0
  generalize hu1 : (bsUc.drop 16).take 16 = u1
  generalize hu2 : (bsUc.drop 32).take 16 = u2
  generalize hu3 : (bsUc.drop 48).take 16 = u3
  generalize hu4 : bsUc.drop 64 = u4
  have hLenU0 : u0.length = 16 := by rw [← hu0]; simp [hLenUc]
  have hLenU1 : u1.length = 16 := by rw [← hu1]; simp [hLenUc]
  have hLenU2 : u2.length = 16 := by rw [← hu2]; simp [hLenUc]
  have hLenU3 : u3.length = 16 := by rw [← hu3]; simp [hLenUc]
  have hLenU4 : u4.length = 16 := by rw [← hu4]; simp [hLenUc]
  -- Block 1
  prog_enter
  prog_steps_block
  dsimp only [ProofLib.V4.MemW.bytes]
  rw [encode_decode_w128 u0 hLenU0, encode_decode_w128 u1 hLenU1, encode_decode_w128 u2 hLenU2,
      encode_decode_w128 u3 hLenU3, encode_decode_w128 u4 hLenU4]
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 104#64) (0x190#64).toNat ∗ ptsTo (selfPtr + 0x1e0#64) .full bsDec) ∗ _) ?_
  refine hdrSent_call_memcpy rfl (by simp [hLenDec]) hAb104Bnd hSelf1e0 fun _r0 => ?_
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0 + 104#64) .full bsDec ∗ HDec) ∗ _) ?_
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono (hRepDec (ab 0 + 104#64) hAb104Bnd) (AtomSep.Entails.refl _)) ?_
  prog_steps_block
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ (PolyDecoderOwn m.Block (ab 0 + 104#64) .full self.receiving_ct1 ∗
         ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap physAvail slotsAvail) ∗ _) ?_
  refine wpProgOps_call_ext_gpr0
    (xs := [ab 0 + 104#64, chunkPtr])
    (preFn := fun xs => match xs with
      | [sP, cP] =>
        ⌜sP = ab 0 + 104#64 ∧ cP = chunkPtr ∧
          self.receiving_ct1.addChunk chunk = .ok dec1 ∧ PolyDecoderWf self.receiving_ct1 ∧
          (ab 0 + 104#64).toNat % 8 = 0 ∧ (ab 0 + 104#64).toNat + 0x190 ≤ 2 ^ 64 ∧
          chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧
          deps.addChunkPhysNeed ≤ physAvail ∧ deps.addChunkSlotsNeed ≤ slotsAvail⌝ ∗
        PolyDecoderOwn m.Block (ab 0 + 104#64) .full self.receiving_ct1 ∗
        ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (postFn := fun _ _ =>
      ∃ₛ pa' sa' : Nat,
        ⌜physAvail - deps.addChunkPhysNeed ≤ pa' ∧ slotsAvail - deps.addChunkSlotsNeed ≤ sa' ∧
          PolyDecoderWf dec1 ∧ dec1.ptsNeeded = self.receiving_ct1.ptsNeeded⌝ ∗
        PolyDecoderOwn m.Block (ab 0 + 104#64) .full dec1 ∗
        ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap pa' sa')
    rfl ⟨ab 0 + 104#64, chunkPtr, dqChunk, self.receiving_ct1, dec1, chunk, physAvail, slotsAvail, rfl⟩
    rfl rfl
    (AtomSep.sepConj_mono
      (AtomSep.pure_sepConj_intro_left
        ⟨rfl, rfl, hAdd, hwfDec.1, hAb104Al, hAb104Bnd, hchunkBnd,
          by dsimp only [hdrSentPhysNeed] at hphysLe; omega,
          by dsimp only [hdrSentSlotsNeed] at hslotsLe; omega⟩
        (AtomSep.Entails.refl _))
      (AtomSep.Entails.refl _)) ?_
  refine sep_exists_l fun pa1 => sep_exists_l fun sa1 => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hpa1, hsa1, hwfDec1, hptsEq⟩ => ?_
  have hDecRecvWf1 : DecoderRecvWf dec1 := ⟨hwfDec1, hptsEq ▸ hwfDec.2⟩
  prog_steps_block
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 504#64) 24 ∗
         PolyDecoderOwn m.Block (ab 0 + 104#64) .full dec1 ∗ m.Heap pa1 sa1) ∗ _) ?_
  refine wpProgOps_call_ext_sret
    (sretPtr := ab 0 + 504#64) (xs := [ab 0 + 104#64])
    (preFn := fun sr xs => match xs with
      | [sP] =>
        ⌜sP = ab 0 + 104#64 ∧ sr = ab 0 + 504#64 ∧
          dec1.decodedMessage = .ok optMsg ∧ DecoderRecvWf dec1 ∧
          (ab 0 + 104#64).toNat % 8 = 0 ∧ (ab 0 + 104#64).toNat + 0x190 ≤ 2 ^ 64 ∧
          (ab 0 + 504#64).toNat % 8 = 0 ∧ (ab 0 + 504#64).toNat + 24 ≤ 2 ^ 64 ∧
          deps.decodedMsgPhysNeed dec1.ptsNeeded ≤ pa1 ∧
          deps.decodedMsgSlotsNeed dec1.ptsNeeded ≤ sa1⌝ ∗
        ptsToUninit (ab 0 + 504#64) 24 ∗
        PolyDecoderOwn m.Block (ab 0 + 104#64) .full dec1 ∗ m.Heap pa1 sa1
      | _ => ⌜False⌝)
    (postFn := fun _ _ =>
      ∃ₛ pa' sa' : Nat,
        ⌜pa1 - deps.decodedMsgPhysNeed dec1.ptsNeeded ≤ pa' ∧
          sa1 - deps.decodedMsgSlotsNeed dec1.ptsNeeded ≤ sa'⌝ ∗
        SpqrOptByteVecOwn m.Block (ab 0 + 504#64) .full optMsg ∗
        PolyDecoderOwn m.Block (ab 0 + 104#64) .full dec1 ∗ m.Heap pa' sa')
    rfl ⟨ab 0 + 104#64, ab 0 + 504#64, .full, dec1, optMsg, pa1, sa1, rfl⟩
    rfl rfl
    (AtomSep.sepConj_mono
      (AtomSep.pure_sepConj_intro_left
        ⟨rfl, rfl, hDec, hDecRecvWf1, hAb104Al, hAb104Bnd, hAb504Al, hAb504Bnd,
          by dsimp only [hdrSentPhysNeed] at hphysLe; rw [hptsEq]; omega,
          by dsimp only [hdrSentSlotsNeed] at hslotsLe; rw [hptsEq]; omega⟩
        (AtomSep.Entails.refl _))
      (AtomSep.Entails.refl _)) ?_
  refine sep_exists_l fun pa2 => sep_exists_l fun sa2 => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hpa2, hsa2⟩ => ?_
  have hpa2Tot : physAvail - hdrSentPhysNeed deps self ≤ pa2 := by
    dsimp only [hdrSentPhysNeed]; rw [← hptsEq]; omega
  have hsa2Tot : slotsAvail - hdrSentSlotsNeed deps self ≤ sa2 := by
    dsimp only [hdrSentSlotsNeed]; rw [← hptsEq]; omega
  cases optMsg with
  | none =>
    dsimp only at hRes; subst hRes
    unfold SpqrOptByteVecOwn
    rw [AtomSep.sepConj_assoc]
    refine sep_exists_l fun tail16 => ?_
    rw [AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨_, hTail16⟩ => ?_
    dsimp only [vecNoneNicheWord]
    prog_steps_block
    simp only [BitVec.reduceAdd, beq_self_eq_true, ↓reduceIte]
    refine AtomSep.Entails.trans (by sep_frame : _ ⊢ _)
      (hdrSent_block4_ok deps outPtr selfPtr chunkPtr dqChunk self epoch chunk dec1
        physAvail slotsAvail pa2 sa2 ab bsA bsDk bsDec bsUc u0 u1 u2 u3 u4 tail16 HA HDk
        houtBnd hselfBnd habBnd hDecRecvWf1 hpa2Tot hsa2Tot hLenA hLenDk hLenDec
        hbsUcDef hLenUc hu0 hu1 hu2 hu3 hu4 hLenU0 hLenU1 hLenU2 hLenU3 hLenU4 hTail16 hRepA hRepDk)
  | some ct1 =>
    dsimp only at hRes; subst hRes
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono
        (AtomSep.sepConj_mono
          (LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase.spqrOptByteVecOwn_some_elim m.Block (ab 0 + 504#64) ct1)
          (AtomSep.Entails.refl _))
        (AtomSep.Entails.refl _)) ?_
    rw [AtomSep.sepConj_assoc]
    refine sep_exists_l fun cap => sep_exists_l fun bufPtr => ?_
    rw [AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨_, hCt1Le, hCap63, hBufNe, hBufBnd⟩ => ?_
    prog_steps_block
    have hCapNe : (BitVec.ofNat 64 cap + 1#64 == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]; bv_omega
    simp only [hCapNe, Bool.false_eq_true, ↓reduceIte]
    refine AtomSep.Entails.trans (by sep_frame : _ ⊢ _)
      (hdrSent_block2_3_ok deps outPtr selfPtr chunkPtr dqChunk self epoch chunk dec1 ct1
        physAvail slotsAvail pa2 sa2 cap bufPtr ab bsA bsDk bsDec bsUc u0 u1 u2 u3 u4 HA HDk
        hEpEq houtBnd hselfBnd habBnd hpa2Tot hsa2Tot hCt1Le hCap63 hBufNe hBufBnd
        hLenA hLenDk hLenDec hbsUcDef hLenUc hu0 hu1 hu2 hu3 hu4 hLenU0 hLenU1 hLenU2 hLenU3 hLenU4
        hRepA hRepDk)

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent
