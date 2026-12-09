/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
import ProofLib.VDec
import GeneratedLean.VDec.SpqrHdrSentRecvCt1Decomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure

/-!
# SPQR v1.6.0 `HeaderSent::recv_ct1_chunk` Contract (`ChunkedRecvEkHdrSent`)

Proves the `0-sorry` `AbiCallOk` contract `header_sent_recv_ct1_chunk_ok` for
`HeaderSent::recv_ct1_chunk` (`headerSentRecvCt1ChunkAtom`) via VDec
(`GeneratedLean.VDec.SpqrHdrSentRecvCt1Decomp`) in [LibsignalBinary](../../../README.md),
re-exported from `ChunkedRecvEkSimple`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_mono ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VDec.IR (CalleeEnv IRReaches)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom
  calleeEntryOk_abi_sret abiCallSpec abiCallSpecSret abiCallPost
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyDecoder MlKem spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk (HeaderSentRecvChunk)
open GeneratedLean.VDec.SpqrHdrSentRecvCt1Decomp (
  spqrHdrSentRecvCt1MachCFG spqrHdrSentRecvCt1Hints spqrHdrSentRecvCt1IR
  spqrHdrSentRecvCt1_decompiled spqrHdrSentRecvCt1_all64 spqrHdrSentRecvCt1_relocs_eq
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrOptByteVecOwn AuthenticatorOwn
  ChunkOwn SortedSetSliceOwn PolyEncoderOwn PolyDecoderOwn
  spqrPolyDecoderAddChunkSym spqrPolyDecoderDecodedMsgSym
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_spqrByteVecOwn relocatable_authenticatorOwn
  relocatable_polyEncoderOwn relocatable_polyDecoderOwn ptsToUninit_split2
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedEkSentOwn UnchunkedEkSentCt1ReceivedOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx DecoderRecvWf
  headerSentRecvCt1ChunkAtom dropGlueSortedSet16Atom cap_ne_niche_words
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps polyDecoderAddChunkCallSpec polyDecoderDecodedMsgCallSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  HeaderSentRecvCt1OutOwn headerSentRecvCt1ChunkSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (
  unpack_hdrSent_ok ir_add_z_iff leBytes64_eq_self leBytes128_eq_self
  ptsTo_split_at spqrOptByteVecOwn_some_elim
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure (add_one_eq_zero_iff)

/-! ## 1. Resource Budgets & Local Helpers -/

@[expose] def hdrSentPhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkPhysNeed + deps.decodedMsgPhysNeed self.receiving_ct1.ptsNeeded

@[expose] def hdrSentSlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed self.receiving_ct1.ptsNeeded

@[expose] def hdrSentStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  0x620 + Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN deps.dropSortedSet16SN)

private theorem ptsTo_join_3 (p : BitVec 64) (a b c : List (BitVec 8))
    (ha : a.length = 48) (hb : b.length = 24) (hc : c.length = 8) :
    (ptsTo p .full a ∗ ptsTo (p + 48#64) .full b ∗ ptsTo (p + 72#64) .full c) = ptsTo p .full (a ++ b ++ c) := by
  rw [List.append_assoc, ptsTo_append (by simp [ha, hb, hc]), ha, ptsTo_append (by simp [hb, hc]), hb]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_80_to_16_32_32 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 80) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗ ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 64#64) .full (bs.drop 64)) := by
  rw [ptsTo_split_at p bs 16 (by omega) (by omega),
      ptsTo_split_at (p + 16#64) (bs.drop 16) 16 (by simp [h]) (by simp [h]),
      ptsTo_split_at (p + 16#64 + 16#64) ((bs.drop 16).drop 16) 16 (by simp [h]) (by simp [h]),
      ptsTo_split_at (p + 16#64 + 16#64 + 16#64) (((bs.drop 16).drop 16).drop 16) 16 (by simp [h]) (by simp [h])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]

private theorem ptsTo_80_to_32_32_8_8 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 80) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗ ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 64#64) .full ((bs.drop 64).take 8) ∗ ptsTo (p + 72#64) .full (bs.drop 72)) := by
  rw [ptsTo_80_to_16_32_32 p bs h, ptsTo_split_at (p + 64#64) (bs.drop 64) 8 (by simp [h]) (by simp [h])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]

private theorem polyDecoder_drop_ready (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderOwn block p .full dec ⊢
      |==> ∃ₛ sets : List CryptoVerification.LibsignalSpqrV1.SortedSetPt,
        ⌜sets.length = 16⌝ ∗ SortedSetSliceOwn block p .full sets ∗ ptsToUninit (p + 0x180#64) 16 := by
  unfold PolyDecoderOwn; apply sepExists_elim; intro _pad; apply pure_sepConj_elim_left; rintro ⟨_, hlen16, _, _⟩
  apply Entails.trans _ (bupd_mono (sepExists_intro _ dec.pts))
  refine Entails.trans ?_ (bupd_mono (pure_sepConj_intro_left hlen16 Entails.rfl))
  rw [ptsToUninit_split2 (p + 0x180#64) 8 8 (by decide), ptsToUninit_split2 ((p + 0x180#64) + 8#64) 1 7 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame

/-! ## 2. `HeaderSent::recv_ct1_chunk` (`header_sent_recv_ct1_chunk_ok`) -/

set_option maxHeartbeats 600000 in
/-- `AbiCallOk` for `HeaderSent::recv_ct1_chunk` (`headerSentRecvCt1ChunkAtom`). -/
theorem header_sent_recv_ct1_chunk_ok {F : ShaCompress} {K : MlKem}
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
  have hcode : ctx ⊢ CodeAtomLoaded headerSentRecvCt1ChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hnoVen : ∀ r ∈ headerSentRecvCt1ChunkAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.veneerAt headerSentRecvCt1ChunkAtom.id r.offset = none := by
    intro r hr hk
    have hall : (headerSentRecvCt1ChunkAtom.relocs.all fun x =>
        !(x.kind == .call26 || x.kind == .jump26) ||
        decide (x.offset ∈ [0x64, 0x70, 0x7c, 0xe4, 0xf4, 0x108, 0x134, 0x15c, 0x16c, 0x1a0, 0x1c0])) = true := by
      dsimp only [headerSentRecvCt1ChunkAtom]; rw [spqrHdrSentRecvCt1_relocs_eq]; decide
    have hr' := List.all_eq_true.mp hall r hr
    have hck : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hk with h | h <;> simp [h]
    simp only [hck, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hr'
    exact hpl.ven_hdr_sent r.offset hr'
  let mcs := max deps.addChunkSN (max deps.decodedMsgSN deps.dropSortedSet16SN)
  let callees : CalleeEnv := calleeEnvOfList pl spqrHdrSentRecvCt1MachCFG.symSigs [
    fun sp => ∃ p outP dq d opt pa0 sa0,
      sp = abiCallSpecSret 1 0 (polyDecoderDecodedMsgCallSpec m.Heap m.Block p outP dq d opt pa0 sa0
        (deps.decodedMsgPhysNeed d.ptsNeeded) (deps.decodedMsgSlotsNeed d.ptsNeeded) deps.decodedMsgSN),
    fun sp => ∃ p cp dqC d d' ch pa0 sa0,
      sp = abiCallSpec 2 0 (polyDecoderAddChunkCallSpec m.Heap m.Block p cp dqC d d' ch pa0 sa0
        deps.addChunkPhysNeed deps.addChunkSlotsNeed deps.addChunkSN),
    fun sp => ∃ bs, sp = abiCallSpec 3 1 (memcpyUninitSpec .full bs),
    fun sp => ∃ p sets pa0 sa0, sets.length = 16 ∧
      sp = abiCallSpec 1 0 (dropGlueSpec m.Heap p 0x180 (SortedSetSliceOwn m.Block p .full sets) pa0 sa0 deps.dropSortedSet16SN)
  ]
  have hcallees : VDec.Lift.CalleeAbiEnv onExit headerSentRecvCt1ChunkAtom pl ctx mcs
      spqrHdrSentRecvCt1MachCFG.symSigs callees spqrHdrSentRecvCt1MachCFG.sretSyms := by
    apply calleeAbiEnv_ofList; intro i sym hget
    match i with
    | 0 =>
      cases hget
      exact calleeEntryOk_abi_sret (symId := 0) (symName := spqrPolyDecoderDecodedMsgSym) (argCount := 1) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨p, outP, dq, d, opt, pa0, sa0, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [polyDecoderDecodedMsgCallSpec, mcs]; omega,
            deps.poly_decoded_msg_ok p outP dq d opt pa0 sa0⟩
    | 1 =>
      cases hget
      exact calleeEntryOk_abi (symId := 1) (symName := spqrPolyDecoderAddChunkSym) (argCount := 2) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨p, cp, dqC, d, d', ch, pa0, sa0, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [polyDecoderAddChunkCallSpec, mcs]; omega,
            deps.poly_add_chunk_ok p cp dqC d d' ch pa0 sa0⟩
    | 2 =>
      cases hget
      exact calleeEntryOk_abi (symId := 2) (symName := "memcpy") (argCount := 3) (retCount := 1) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨bs, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [memcpyUninitSpec, mcs]; omega, deps.memcpy_ok .full bs⟩
    | 3 =>
      cases hget
      exact calleeEntryOk_abi_atom (symId := 3) (calleeId := dropGlueSortedSet16Atom.id) (argCount := 1) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨p, sets, pa0, sa0, h16, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [dropGlueSpec, mcs]; omega,
            deps.drop_sorted_set16_ok p sets pa0 sa0 h16⟩
    | _ + 4 => cases hget
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16 headerSentRecvCt1ChunkAtom
    spqrHdrSentRecvCt1MachCFG spqrHdrSentRecvCt1Hints spqrHdrSentRecvCt1IR callees _ 4 0 mcs
    hcode spqrHdrSentRecvCt1_decompiled spqrHdrSentRecvCt1_all64 rfl rfl rfl rfl {} hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (Nat.zero_le _))
  intro ab args hab
  rcases hab with ⟨hab_bnds, hab_mod⟩
  rcases hab_bnds 0 1488 rfl with ⟨_, hab_bnd⟩
  have hab_al16 : (ab 0).toNat % 16 = 0 := by simpa using hab_mod 0 16 rfl
  dsimp only [USER_VA_LIMIT] at hab_bnd
  have hpack_none : ∀ {vs : List VDec.IR.Val} {P tp : List VDec.IR.Val → SepProp} {spec : AbiSpec},
      VDec.Lift.packArgsAux {} 0 4 vs = none →
      IRReaches spqrHdrSentRecvCt1IR callees ab P spqrHdrSentRecvCt1IR.entry vs
        ((abiCallSpec 4 0 spec).pre vs ∗ VDec.IR.allocasUninit ab spqrHdrSentRecvCt1IR.allocas 0) (tailPost := tp) := by
    intro vs P tp spec hv
    simp only [abiCallSpec, VDec.Lift.abiCallPre, hv, Option.elim]
    exact IRReaches.pure_left False.elim
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩
  · exact hpack_none rfl
  · cases a0 <;> exact hpack_none rfl
  · cases a0 <;> cases a1 <;> exact hpack_none rfl
  · cases a0 <;> cases a1 <;> cases a2 <;> exact hpack_none rfl
  swap
  · cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> exact hpack_none rfl
  cases a0 with | i64 x0 => _ | _ => exact hpack_none rfl
  cases a1 with | i64 x1 => _ | _ => exact hpack_none rfl
  cases a2 with | i64 x2 => _ | _ => exact hpack_none rfl
  cases a3 with | i64 x3 => _ | _ => exact hpack_none rfl
  dsimp only [abiCallSpec, VDec.Lift.abiCallPre, VDec.Lift.packArgsAux, Option.elim,
    headerSentRecvCt1ChunkSpec, hdrSentPhysNeed, hdrSentSlotsNeed, hdrSentStackNeed,
    spqrHdrSentRecvCt1IR, VDec.IR.allocasUninit]
  simp only [sepConj_emp]
  ir_pure_left ⟨hx0, hx1, hx2, hx3, hok, hdec_wf, hout_al, hout_bnd, hself_al, hself_bnd, hchk_bnd, hpa, hsa⟩
  change x0 = outPtr at hx0; change x1 = selfPtr at hx1; change x2 = epoch at hx2; change x3 = chunkPtr at hx3
  rw [hx0, hx1, hx2, hx3]
  obtain ⟨hep, dec1, optMsg, hadd, hmsg, hres⟩ := unpack_hdrSent_ok hok
  rcases self with ⟨⟨epSelf, auth, dk⟩, sendingEk, receivingCt1⟩
  dsimp only [spqrPolyApi, spqrAuthApi] at *
  have hep' : epSelf = epoch := hep.symm
  subst epSelf
  let tailPost : List VDec.IR.Val → SepProp := abiCallPost
    (headerSentRecvCt1ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
      ⟨⟨epoch, auth, dk⟩, sendingEk, receivingCt1⟩ epoch chunk res physAvail slotsAvail
      (deps.addChunkPhysNeed + deps.decodedMsgPhysNeed receivingCt1.ptsNeeded)
      (deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed receivingCt1.ptsNeeded)
      (0x620 + mcs))
    [.i64 outPtr, .i64 selfPtr, .i64 epoch, .i64 chunkPtr] 0
  change IRReaches spqrHdrSentRecvCt1IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 1488 ∗ emp) 0 _ _ tailPost
  conv => arg 7; dsimp only [ChunkedHeaderSentOwn, UnchunkedEkSentOwn, spqrPolyApi, spqrAuthApi]
  ir_pure_left _; ir_pure_left huc_bnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_apply (relocatable_polyEncoderOwn m.Block sendingEk selfPtr (by omega))
  ir_exists encBs; ir_exists Henc; ir_pure_left ⟨henc_len, henc_rec⟩
  ir_sep_apply (relocatable_authenticatorOwn m.Block auth (selfPtr + 0x190#64) (by omega))
  ir_exists authBs; ir_exists Hauth; ir_pure_left ⟨hauth_len, hauth_rec⟩
  ir_sep_apply (relocatable_spqrByteVecOwn m.Block dk (selfPtr + 0x1c0#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 0x1c0) (n2 := 24) (by omega)))
  ir_exists dkBs; ir_exists Hdk; ir_pure_left ⟨hdk_len, hdk_rec⟩
  ir_sep_apply (relocatable_polyDecoderOwn m.Block receivingCt1 (selfPtr + 0x1e0#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 0x1e0) (n2 := 0x190) hself_bnd))
  ir_exists dec0Bs; ir_exists Hdec0; ir_pure_left ⟨hdec0_len, hdec0_rec⟩
  -- B0: check epoch == self.uc.epoch -> B1
  ir_enter; ir_steps; ir_branch hne_ep
  · exfalso; simp at hne_ep
  · -- B1: split alloca, save uc80, memcpy dec0, add_chunk, decoded_message
    let uc80Bs := authBs ++ dkBs ++ leBytes64 epoch
    have huc80_len : uc80Bs.length = 80 := by simp [uc80Bs, hauth_len, hdk_len]
    have huc80_join :
        (ptsTo (selfPtr + 0x190#64) .full authBs ∗ ptsTo (selfPtr + 0x1c0#64) .full dkBs ∗
         ptsToU64 (selfPtr + 0x1d8#64) .full epoch) = ptsTo (selfPtr + 0x190#64) .full uc80Bs := by
      have h := ptsTo_join_3 (selfPtr + 0x190#64) authBs dkBs (leBytes64 epoch) hauth_len hdk_len (by simp)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
    ir_sep_rw [huc80_join]
    ir_sep_rw [ptsTo_80_to_16_32_32 (selfPtr + 0x190#64) uc80Bs huc80_len]
    simp only [BitVec.add_assoc]
    ir_alloca_split (ab 0) [16, 32, 32, 8, 400, 24, 976]
    ir_enter; ir_steps
    ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full dec0Bs)) with rvMc0
    · ir_sep_apply (hdec0_rec (ab 0 + 88#64) (add_ofNat_bound (ptr := ab 0) (n1 := 88) (n2 := 400) (by omega)))
      ir_steps
      ir_call (abiCallSpec 2 0 (polyDecoderAddChunkCallSpec m.Heap m.Block (ab 0 + 88#64) chunkPtr dqChunk
        receivingCt1 dec1 chunk physAvail slotsAvail deps.addChunkPhysNeed deps.addChunkSlotsNeed deps.addChunkSN))
      · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1, hwf_dec1, hpts_eq⟩
        have hd_wf1 : DecoderRecvWf dec1 := ⟨hwf_dec1, by rw [hpts_eq]; exact hdec_wf.2⟩
        ir_steps
        ir_call (abiCallSpecSret 1 0 (polyDecoderDecodedMsgCallSpec m.Heap m.Block (ab 0 + 88#64)
          (ab 0 + 488#64) .full dec1 optMsg pa1 sa1
          (deps.decodedMsgPhysNeed dec1.ptsNeeded) (deps.decodedMsgSlotsNeed dec1.ptsNeeded) deps.decodedMsgSN))
        · ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
          rw [hpts_eq] at hpa2 hsa2
          have hrt0 := leBytes128_eq_self (uc80Bs.take 16) (by simp [huc80_len])
          have hrt1 := leBytes128_eq_self ((uc80Bs.drop 16).take 16) (by simp [huc80_len])
          have hrt2 := leBytes128_eq_self ((uc80Bs.drop 32).take 16) (by simp [huc80_len])
          have hrt3 := leBytes128_eq_self ((uc80Bs.drop 48).take 16) (by simp [huc80_len])
          have hrt4 := leBytes128_eq_self (uc80Bs.drop 64) (by simp [huc80_len])
          simp only [hrt0, hrt1, hrt2, hrt3, hrt4]
          ir_sep_rw [(ptsTo_80_to_16_32_32 (selfPtr + 0x190#64) uc80Bs huc80_len).symm]
          ir_sep_rw [ptsTo_80_to_32_32_8_8 (selfPtr + 0x190#64) uc80Bs huc80_len]
          simp only [BitVec.add_assoc]
          cases optMsg with
          | none =>
            subst hres
            dsimp only [SpqrOptByteVecOwn]
            ir_exists optTail; ir_pure_left ⟨_, hoptTail⟩
            ir_steps; ir_branch hbr
            · -- B4 (`none` -> `.stillReceiving`)
              ir_sep_apply (relocatable_polyDecoderOwn m.Block dec1 (ab 0 + 88#64)
                (add_ofNat_bound (ptr := ab 0) (n1 := 88) (n2 := 400) (by omega)))
              ir_exists dec1Bs; ir_exists Hdec1; ir_pure_left ⟨hdec1_len, hdec1_rec⟩
              ir_alloca_split (ab 0 + 512#64) [96, 400, 32, 32, 16, 400]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              ir_enter; ir_steps
              ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full dec1Bs)) with rvMc1
              · -- Re-merge `selfPtr + 0x1d0` (8+8 -> 16) for loadQ at `selfPtr + 0x1d0`
                have h64_16 :
                    (ptsTo (selfPtr + 0x1d0#64) .full ((uc80Bs.drop 64).take 8) ∗
                     ptsTo (selfPtr + 0x1d8#64) .full (uc80Bs.drop 72)) =
                    ptsTo (selfPtr + 0x1d0#64) .full (uc80Bs.drop 64) := by
                  have h := (ptsTo_split_at (selfPtr + 0x1d0#64) (uc80Bs.drop 64) 8 (by simp [huc80_len]) (by simp [huc80_len])).symm
                  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at h; exact h
                ir_sep_rw [h64_16]
                ir_steps
                ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full encBs)) with rvMc2
                · simp only [hrt0, hrt1, hrt2, hrt3, hrt4]
                  have hstk_uc80 :
                      (ptsTo (ab 0 + 1008#64) .full (uc80Bs.take 16) ∗
                       ptsTo (ab 0 + 1024#64) .full ((uc80Bs.drop 16).take 16) ∗
                       ptsTo (ab 0 + 1040#64) .full ((uc80Bs.drop 32).take 16) ∗
                       ptsTo (ab 0 + 1056#64) .full ((uc80Bs.drop 48).take 16) ∗
                       ptsTo (ab 0 + 1072#64) .full (uc80Bs.drop 64)) =
                      ptsTo (ab 0 + 1008#64) .full uc80Bs := by
                    have h := (ptsTo_80_to_16_32_32 (ab 0 + 1008#64) uc80Bs huc80_len).symm
                    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
                  ir_sep_rw [hstk_uc80]
                  have hstk_880 :
                      (ptsTo (ab 0 + 608#64) .full encBs ∗
                       ptsTo (ab 0 + 1008#64) .full uc80Bs ∗
                       ptsTo (ab 0 + 1088#64) .full dec1Bs) =
                      ptsTo (ab 0 + 608#64) .full (encBs ++ uc80Bs ++ dec1Bs) := by
                    symm
                    rw [List.append_assoc,
                        ptsTo_append (by simp [henc_len, huc80_len, hdec1_len]), henc_len,
                        ptsTo_append (by simp [huc80_len, hdec1_len]), huc80_len]
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]
                  ir_sep_rw [hstk_880]
                  ir_steps
                  ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (encBs ++ uc80Bs ++ dec1Bs))) with rvMc3
                  · -- Split `outPtr` (880B) back into `encBs`, `authBs`, `dkBs`, `epoch`, `dec1Bs`
                    have hout_split :
                        ptsTo outPtr .full (encBs ++ uc80Bs ++ dec1Bs) =
                        (ptsTo outPtr .full encBs ∗ ptsTo (outPtr + 0x190#64) .full authBs ∗
                         ptsTo (outPtr + 0x1c0#64) .full dkBs ∗ ptsToU64 (outPtr + 0x1d8#64) .full epoch ∗
                         ptsTo (outPtr + 0x1e0#64) .full dec1Bs) := by
                      have h1 : ptsTo outPtr .full (encBs ++ uc80Bs ++ dec1Bs) =
                          (ptsTo outPtr .full encBs ∗ ptsTo (outPtr + 0x190#64) .full uc80Bs ∗
                           ptsTo (outPtr + 0x1e0#64) .full dec1Bs) := by
                        rw [List.append_assoc,
                            ptsTo_append (by simp [henc_len, huc80_len, hdec1_len]), henc_len,
                            ptsTo_append (by simp [huc80_len, hdec1_len]), huc80_len]
                        simp only [BitVec.add_assoc, BitVec.reduceAdd]
                      have h2 := (ptsTo_join_3 (outPtr + 0x190#64) authBs dkBs (leBytes64 epoch)
                        hauth_len hdk_len (by simp)).symm
                      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2
                      rw [h1, h2]; sep_perm
                    ir_sep_rw [hout_split]
                    ir_sep_apply (henc_rec outPtr (by omega))
                    ir_sep_apply (hauth_rec (outPtr + 0x190#64)
                      (add_ofNat_bound (ptr := outPtr) (n1 := 0x190) (n2 := 48) (by omega)))
                    ir_sep_apply (hdk_rec (outPtr + 0x1c0#64)
                      (add_ofNat_bound (ptr := outPtr) (n1 := 0x1c0) (n2 := 24) (by omega)))
                    ir_sep_apply (hdec1_rec (outPtr + 0x1e0#64)
                      (add_ofNat_bound (ptr := outPtr) (n1 := 0x1e0) (n2 := 0x190) hout_bnd))
                    -- Reclaim `selfPtr` (880B) and `ab 0` (1488B)
                    have hself_uc80 :
                        (ptsTo (selfPtr + 0x190#64) .full (uc80Bs.take 16) ∗
                         ptsTo (selfPtr + 0x1a0#64) .full ((uc80Bs.drop 16).take 16) ∗
                         ptsTo (selfPtr + 0x1b0#64) .full ((uc80Bs.drop 32).take 16) ∗
                         ptsTo (selfPtr + 0x1c0#64) .full ((uc80Bs.drop 48).take 16) ∗
                         ptsTo (selfPtr + 0x1d0#64) .full (uc80Bs.drop 64)) =
                        ptsTo (selfPtr + 0x190#64) .full uc80Bs := by
                      have h := (ptsTo_80_to_16_32_32 (selfPtr + 0x190#64) uc80Bs huc80_len).symm
                      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
                    ir_sep_rw [hself_uc80]
                    ir_alloca_reclaim selfPtr [400, 80, 400]
                    ir_alloca_reclaim (ab 0) [16, 16, 16, 16, 16, 8, 400, 8, 16, 96, 880]
                    ir_steps
                    dsimp only [tailPost, abiCallPost, headerSentRecvCt1ChunkSpec,
                      HeaderSentRecvCt1OutOwn, ChunkedHeaderSentOwn, UnchunkedEkSentOwn,
                      spqrPolyApi, spqrAuthApi]
                    have hout_400_bnd := add_ofNat_bound (ptr := outPtr) (n1 := 0x190) (n2 := 0x50) (by omega)
                    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa2))
                    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa2))
                    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl))
                    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (pure_sepConj_intro_left hd_wf1 Entails.rfl)))
                    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (pure_sepConj_intro_left hout_bnd Entails.rfl)))
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]
                    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hout_400_bnd Entails.rfl)))))
                    sep_cancel
                  · exact ⟨encBs ++ uc80Bs ++ dec1Bs, rfl⟩
                  · refine ⟨by simp [henc_len, huc80_len, hdec1_len], hout_bnd,
                      add_ofNat_bound (ptr := ab 0) (n1 := 608) (n2 := 880) (by omega)⟩
                · exact ⟨encBs, rfl⟩
                · refine ⟨by simp [henc_len],
                    add_ofNat_bound (ptr := ab 0) (n1 := 608) (n2 := 400) (by omega),
                    by change selfPtr.toNat + 400 ≤ 2 ^ 64; omega⟩
              · exact ⟨dec1Bs, rfl⟩
              · refine ⟨by simp [hdec1_len],
                  add_ofNat_bound (ptr := ab 0) (n1 := 1088) (n2 := 400) (by omega),
                  add_ofNat_bound (ptr := ab 0) (n1 := 88) (n2 := 400) (by omega)⟩
            · exfalso; revert hbr; decide
          | some ct1 =>
            subst hres
            ir_sep_apply (spqrOptByteVecOwn_some_elim m.Block (ab 0 + 488#64) ct1)
            ir_exists ct1Cap; ir_exists ct1Ptr
            ir_pure_left ⟨_, hct1_le, hct1_cap, hct1_ne, hct1_bnd⟩
            have hcap_ne := (cap_ne_niche_words hct1_cap).1
            ir_steps; ir_branch hbr
            · exfalso; rw [ir_add_z_iff] at hbr; exact hcap_ne ((add_one_eq_zero_iff _).mp hbr)
            · -- B2: check saved ep at `ab 0 + 72` == epSelf -> B3
              have h64_split :
                  ptsTo (ab 0 + 64#64) .full (uc80Bs.drop 64) =
                  (ptsTo (ab 0 + 64#64) .full ((uc80Bs.drop 64).take 8) ∗
                   ptsToU64 (ab 0 + 72#64) .full epoch) := by
                have h := ptsTo_split_at (ab 0 + 64#64) (uc80Bs.drop 64) 8 (by simp [huc80_len]) (by simp [huc80_len])
                simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at h
                have h72 : uc80Bs.drop 72 = leBytes64 epoch := by
                  simp [uc80Bs, List.drop_append, hauth_len, hdk_len]
                rw [h72] at h; exact h
              ir_sep_rw [h64_split]
              ir_alloca_split (ab 0 + 512#64) [32, 32, 8, 16, 8, 8, 392, 32, 32, 32, 384]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              ir_enter; ir_steps; ir_branch hne_ep2
              · exfalso; simp at hne_ep2
              · -- B3: assemble `done` result on stack, memcpy to `outPtr + 8`, drop `dec1`
                have h488_16 :
                    (ptsToU64 (ab 0 + 488#64) .full (BitVec.ofNat 64 ct1Cap) ∗
                     ptsToU64 (ab 0 + 496#64) .full ct1Ptr) =
                    ptsTo (ab 0 + 488#64) .full (leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Ptr) := by
                  change (ptsTo (ab 0 + 488#64) .full _ ∗ ptsTo (ab 0 + 496#64) .full _) = _
                  rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                ir_sep_rw [h488_16]
                have hct1_16_len : (leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Ptr).length = 16 := by simp
                ir_alloca_split outPtr [8, 496, 8, 368]
                refine VDec.IR.IRReaches.materialize_uninit_pre (outPtr + 0x200#64) 368 (by sep_perm) fun tail368 htail368 => ?_
                ir_enter; ir_steps
                have hrt64 := leBytes64_eq_self ((uc80Bs.drop 64).take 8) (by simp [huc80_len])
                simp only [hrt0, hrt1, hrt2, hrt3, leBytes128_eq_self _ hct1_16_len]
                have h576_2x16 :
                    (ptsToU64 (ab 0 + 576#64) .full (word64OfBytesLE ((uc80Bs.drop 64).take 8) 0) ∗
                     ptsTo (ab 0 + 584#64) .full (leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Ptr) ∗
                     ptsToU64 (ab 0 + 600#64) .full (BitVec.ofNat 64 ct1.length)) =
                    (ptsTo (ab 0 + 576#64) .full (((uc80Bs.drop 64).take 8) ++ leBytes64 (BitVec.ofNat 64 ct1Cap)) ∗
                     ptsTo (ab 0 + 592#64) .full (leBytes64 ct1Ptr ++ leBytes64 (BitVec.ofNat 64 ct1.length))) := by
                  change (ptsTo (ab 0 + 576#64) .full _ ∗ _ ∗ ptsTo (ab 0 + 600#64) .full _) = _
                  rw [hrt64, ptsTo_append (addr := ab 0 + 584#64) (by simp), AtomSep.Pure.leBytes64_length,
                      ptsTo_append (addr := ab 0 + 576#64) (by simp [huc80_len]),
                      ptsTo_append (addr := ab 0 + 592#64) (by simp)]
                  simp only [List.length_take, List.length_drop, huc80_len, Nat.reduceSub,
                    Nat.min_eq_left (by omega : 8 ≤ 16), AtomSep.Pure.leBytes64_length,
                    BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
                ir_sep_rw [h576_2x16]
                -- Reclaim `ab 0 + 608` (8B written with `epoch` + 392B uninit -> 400B uninit) for memcpy
                ir_alloca_reclaim (ab 0 + 608#64) [8, 392]
                simp only [BitVec.add_assoc]
                ir_steps
                ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full encBs)) with rvMc1
                · have hrt576 := leBytes128_eq_self (((uc80Bs.drop 64).take 8) ++ leBytes64 (BitVec.ofNat 64 ct1Cap)) (by simp [huc80_len])
                  have hrt592 := leBytes128_eq_self (leBytes64 ct1Ptr ++ leBytes64 (BitVec.ofNat 64 ct1.length)) (by simp)
                  simp only [hrt576, hrt592]
                  have hstk_496 :
                      (ptsTo (ab 0 + 608#64) .full encBs ∗
                       ptsTo (ab 0 + 1008#64) .full (uc80Bs.take 16) ∗
                       ptsTo (ab 0 + 1024#64) .full ((uc80Bs.drop 16).take 16) ∗
                       ptsTo (ab 0 + 1040#64) .full ((uc80Bs.drop 32).take 16) ∗
                       ptsTo (ab 0 + 1056#64) .full ((uc80Bs.drop 48).take 16) ∗
                       ptsTo (ab 0 + 1072#64) .full (((uc80Bs.drop 64).take 8) ++ leBytes64 (BitVec.ofNat 64 ct1Cap)) ∗
                       ptsTo (ab 0 + 1088#64) .full (leBytes64 ct1Ptr ++ leBytes64 (BitVec.ofNat 64 ct1.length))) =
                      ptsTo (ab 0 + 608#64) .full
                        (encBs ++ authBs ++ dkBs ++
                          leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Ptr ++
                          leBytes64 (BitVec.ofNat 64 ct1.length)) := by
                    have h72 : authBs ++ dkBs =
                        uc80Bs.take 16 ++ (uc80Bs.drop 16).take 16 ++ (uc80Bs.drop 32).take 16 ++
                        (uc80Bs.drop 48).take 16 ++ (uc80Bs.drop 64).take 8 := by
                      have h1 : uc80Bs.take 72 = authBs ++ dkBs := by
                        change ((authBs ++ dkBs) ++ leBytes64 epoch).take 72 = _
                        rw [List.take_append_of_le_length (by simp [hauth_len, hdk_len]),
                            List.take_of_length_le (by simp [hauth_len, hdk_len])]
                      rw [← h1]
                      have htake : ∀ (n m : Nat) (l : List (BitVec 8)),
                          l.take (n + m) = l.take n ++ (l.drop n).take m := by
                        intro n m l; induction n generalizing l with
                        | zero => simp
                        | succ n ih => cases l <;> simp [ih, Nat.succ_add]
                      rw [show (72 : Nat) = 64 + 8 by rfl, htake 64 8,
                          show (64 : Nat) = 48 + 16 by rfl, htake 48 16,
                          show (48 : Nat) = 32 + 16 by rfl, htake 32 16,
                          show (32 : Nat) = 16 + 16 by rfl, htake 16 16]
                    have hfull :
                        encBs ++ authBs ++ dkBs ++ leBytes64 (BitVec.ofNat 64 ct1Cap) ++
                          leBytes64 ct1Ptr ++ leBytes64 (BitVec.ofNat 64 ct1.length) =
                        encBs ++ (uc80Bs.take 16 ++ ((uc80Bs.drop 16).take 16 ++
                          ((uc80Bs.drop 32).take 16 ++ ((uc80Bs.drop 48).take 16 ++
                          (((uc80Bs.drop 64).take 8 ++ leBytes64 (BitVec.ofNat 64 ct1Cap)) ++
                          (leBytes64 ct1Ptr ++ leBytes64 (BitVec.ofNat 64 ct1.length))))))) := by
                      rw [show encBs ++ authBs ++ dkBs = encBs ++ (authBs ++ dkBs) by simp [List.append_assoc], h72]
                      simp only [List.append_assoc]
                    symm
                    rw [hfull,
                        ptsTo_append (by simp [henc_len, huc80_len]), henc_len,
                        ptsTo_append (by simp [huc80_len]),
                        ptsTo_append (by simp [huc80_len]),
                        ptsTo_append (by simp [huc80_len]),
                        ptsTo_append (by simp [huc80_len]),
                        ptsTo_append (by simp [huc80_len])]
                    simp only [List.length_take, List.length_drop, List.length_append, huc80_len,
                      AtomSep.Pure.leBytes64_length, Nat.reduceSub, Nat.reduceAdd,
                      Nat.min_eq_left (by omega : 16 ≤ 80), Nat.min_eq_left (by omega : 16 ≤ 64),
                      Nat.min_eq_left (by omega : 16 ≤ 48), Nat.min_eq_left (by omega : 16 ≤ 32),
                      Nat.min_eq_left (by omega : 8 ≤ 16), BitVec.add_assoc, BitVec.reduceAdd]
                  ir_sep_rw [hstk_496]
                  ir_steps
                  ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full
                    (encBs ++ authBs ++ dkBs ++ leBytes64 (BitVec.ofNat 64 ct1Cap) ++
                      leBytes64 ct1Ptr ++ leBytes64 (BitVec.ofNat 64 ct1.length)))) with rvMc2
                  · ir_sep_apply (polyDecoder_drop_ready m.Block (ab 0 + 88#64) dec1)
                    ir_exists sets16; ir_pure_left hsets16
                    ir_steps
                    ir_call (abiCallSpec 1 0 (dropGlueSpec m.Heap (ab 0 + 88#64) 0x180
                      (SortedSetSliceOwn m.Block (ab 0 + 88#64) .full sets16) pa2 sa2 deps.dropSortedSet16SN))
                    · ir_exists pa3; ir_pure_left hpa3
                      have hout_split :
                          ptsTo (outPtr + 8#64) .full
                            (encBs ++ authBs ++ dkBs ++ leBytes64 (BitVec.ofNat 64 ct1Cap) ++
                              leBytes64 ct1Ptr ++ leBytes64 (BitVec.ofNat 64 ct1.length)) =
                          (ptsTo (outPtr + 8#64) .full encBs ∗ ptsTo (outPtr + 0x198#64) .full authBs ∗
                           ptsTo (outPtr + 0x1c8#64) .full dkBs ∗
                           ptsToU64 (outPtr + 0x1e0#64) .full (BitVec.ofNat 64 ct1Cap) ∗
                           ptsToU64 (outPtr + 0x1e8#64) .full ct1Ptr ∗
                           ptsToU64 (outPtr + 0x1f0#64) .full (BitVec.ofNat 64 ct1.length)) := by
                        simp only [List.append_assoc]
                        rw [ptsTo_append (by simp [henc_len, hauth_len, hdk_len]), henc_len,
                            ptsTo_append (by simp [hauth_len, hdk_len]), hauth_len,
                            ptsTo_append (by simp [hdk_len]), hdk_len,
                            ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
                            ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
                        simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
                      ir_sep_rw [hout_split]
                      ir_sep_apply (henc_rec (outPtr + 8#64)
                        (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 400) (by omega)))
                      ir_sep_apply (hauth_rec (outPtr + 0x198#64)
                        (add_ofNat_bound (ptr := outPtr) (n1 := 0x198) (n2 := 48) (by omega)))
                      ir_sep_apply (hdk_rec (outPtr + 0x1c8#64)
                        (add_ofNat_bound (ptr := outPtr) (n1 := 0x1c8) (n2 := 24) (by omega)))
                      have hself_uc80 :
                          (ptsTo (selfPtr + 0x190#64) .full (uc80Bs.take 16) ∗
                           ptsTo (selfPtr + 0x1a0#64) .full ((uc80Bs.drop 16).take 16) ∗
                           ptsTo (selfPtr + 0x1b0#64) .full ((uc80Bs.drop 32).take 16) ∗
                           ptsTo (selfPtr + 0x1c0#64) .full ((uc80Bs.drop 48).take 16) ∗
                           ptsTo (selfPtr + 0x1d0#64) .full ((uc80Bs.drop 64).take 8) ∗
                           ptsTo (selfPtr + 0x1d8#64) .full (uc80Bs.drop 72)) =
                          ptsTo (selfPtr + 0x190#64) .full uc80Bs := by
                        have h := (ptsTo_80_to_32_32_8_8 (selfPtr + 0x190#64) uc80Bs huc80_len).symm
                        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
                      ir_sep_rw [hself_uc80]
                      ir_alloca_reclaim selfPtr [400, 80, 400]
                      ir_alloca_reclaim (ab 0) [16, 16, 16, 16, 8, 8, 8, 384, 16, 16, 8, 16, 16, 16, 16, 16, 16, 496, 384]
                      ir_steps
                      dsimp only [tailPost, abiCallPost, headerSentRecvCt1ChunkSpec,
                        HeaderSentRecvCt1OutOwn, ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn,
                        SpqrByteVecOwn, spqrPolyApi, spqrAuthApi]
                      simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
                      have h8 := add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 0x1f8) (by omega)
                      have h198 := add_ofNat_bound (ptr := outPtr) (n1 := 0x198) (n2 := 0x68) (by omega)
                      have h1e0 := add_ofNat_bound (ptr := outPtr) (n1 := 0x1e0) (n2 := 24) (by omega)
                      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa3))
                      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa2))
                      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl))
                      refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (sepExists_intro _ tail368)))
                      refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hout_bnd, htail368⟩ Entails.rfl)))
                      have hct1_pack :
                          (ptsToU64 (outPtr + 0x1e0#64) .full (BitVec.ofNat 64 ct1Cap) ∗
                           ptsToU64 (outPtr + 0x1e8#64) .full ct1Ptr ∗
                           ptsToU64 (outPtr + 0x1f0#64) .full (BitVec.ofNat 64 ct1.length) ∗
                           (if ct1Cap = 0 then emp
                            else ptsTo ct1Ptr .full ct1 ∗
                              ptsToUninit (ct1Ptr + BitVec.ofNat 64 ct1.length) (ct1Cap - ct1.length) ∗
                              m.Block ct1Ptr ct1Cap)) ⊢
                          ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
                            ⌜(outPtr + 0x1e0#64).toNat + 24 ≤ 2 ^ 64 ∧ ct1.length ≤ cap ∧ cap < 2 ^ 63 ∧
                              bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
                            ptsToU64 (outPtr + 0x1e0#64) .full (BitVec.ofNat 64 cap) ∗
                            ptsToU64 (outPtr + 0x1e8#64) .full bufPtr ∗
                            ptsToU64 (outPtr + 0x1f0#64) .full (BitVec.ofNat 64 ct1.length) ∗
                            (if cap = 0 then emp
                             else ptsTo bufPtr .full ct1 ∗
                               ptsToUninit (bufPtr + BitVec.ofNat 64 ct1.length) (cap - ct1.length) ∗
                               m.Block bufPtr cap) := by
                        refine Entails.trans ?_ (sepExists_intro _ ct1Cap)
                        refine Entails.trans ?_ (sepExists_intro _ ct1Ptr)
                        exact pure_sepConj_intro_left ⟨h1e0, hct1_le, hct1_cap, hct1_ne, hct1_bnd⟩ Entails.rfl
                      sep_rw [hct1_pack]
                      refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left h8 Entails.rfl)))))
                      refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (pure_sepConj_intro_left h198 Entails.rfl))))))
                      sep_cancel
                    · exact ⟨ab 0 + 88#64, sets16, pa2, sa2, hsets16, rfl⟩
                    · exact ⟨rfl, add_ofNat_bound (ptr := ab 0) (n1 := 88) (n2 := 0x180) (by omega)⟩
                  · exact ⟨_, rfl⟩
                  · refine ⟨by simp [henc_len, hauth_len, hdk_len],
                      add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 496) (by omega),
                      add_ofNat_bound (ptr := ab 0) (n1 := 608) (n2 := 496) (by omega)⟩
                · exact ⟨encBs, rfl⟩
                · refine ⟨by simp [henc_len],
                    add_ofNat_bound (ptr := ab 0) (n1 := 608) (n2 := 400) (by omega),
                    by change selfPtr.toNat + 400 ≤ 2 ^ 64; omega⟩
        · exact ⟨ab 0 + 88#64, ab 0 + 488#64, .full, dec1, optMsg, pa1, sa1, rfl⟩
        · refine ⟨rfl, rfl, hmsg, hd_wf1,
            by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega,
            add_ofNat_bound (ptr := ab 0) (n1 := 88) (n2 := 0x190) (by omega),
            by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega,
            add_ofNat_bound (ptr := ab 0) (n1 := 488) (n2 := 24) (by omega),
            by rw [hpts_eq]; omega, by rw [hpts_eq]; omega⟩
      · exact ⟨ab 0 + 88#64, chunkPtr, dqChunk, receivingCt1, dec1, chunk, physAvail, slotsAvail, rfl⟩
      · refine ⟨rfl, rfl, hadd, hdec_wf.1,
          by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega,
          add_ofNat_bound (ptr := ab 0) (n1 := 88) (n2 := 0x190) (by omega),
          hchk_bnd, by omega, by omega⟩
    · exact ⟨dec0Bs, rfl⟩
    · refine ⟨by simp [hdec0_len],
        add_ofNat_bound (ptr := ab 0) (n1 := 88) (n2 := 400) (by omega),
        add_ofNat_bound (ptr := selfPtr) (n1 := 0x1e0) (n2 := 0x190) hself_bnd⟩

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent
