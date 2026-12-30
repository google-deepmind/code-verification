/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.ABI.FrameAuto
public meta import ProofLib.Arm64.ABI.FrameAuto
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMutators1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.VDec.ProtoV5OutgoingTrApplyDecomp
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue

/-! # `SessionState`, `SessionRecord`, & Ratchet Mutators (`Protocol.SessionMutators`) — `0-sorry` `AbiCallOk` contracts (`_atom_ok` and `_sym_ok`) and `.FrameX16` / `.FrameX30` -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMutators

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsToUninit_zero sepExists_intro sepImp_intro sepImp_mp_symm pure_sepConj_elim_left sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_left bupd_intro bupd_mono bupd_frame_r)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noVeneers)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ChainKey OutgoingTripleRatchet)
open CryptoGames.LibsignalSessionApi (Session)
open VerifiedLibraries.Mallocng (MallocngIface abiCallOk_exists_pre)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustAllocSym rdlAllocSpec rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ProtoMessageKeyData ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData SessionStructureOwn ChainKeyAt PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt OutgoingTripleRatchetOwn)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (dealloc_no_refund_in_runtime_ctx leBytes128_pair_of_len32 leBytes128_pair64 SessionCoreFrame)
open LibsignalBinary.Generated.Protocol (rNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet22apply_to_session_stateAtom)
open GeneratedLean.VDec.ProtoV5OutgoingTrApplyDecomp (protoOutgoingTrApply_ccTable protoOutgoingTrApply_hints protoOutgoingTrApply_l2 protoOutgoingTrApply_lowerSoundWith)
open ProofLib.V4 (SymId Val)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg wpProgCall midAllocaRes bupd_sep_pair)
open ProofLib.Arm64.V5 (aapcs64GprVals Arm64ExtSound Arm64ProgLinked arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_gpr arm64NoTpidr_to_with wpProgOps_call_ext_gpr0_bupd)

export LibsignalBinary.Proofs.Protocol.SessionMutators1 (spqrChainParamsAtom spqrChainParamsSym spqrChainParamsSpec spqr_chain_params_atom_ok spqr_chain_params_sym_ok)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (spqrChainParamsSpec_frameX16 spqrChainParamsSpec_frameX30 setUnackKyberPreKeyIdSpec_frameX16 setUnackKyberPreKeyIdSpec_frameX30)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (setUnackKyberPreKeyIdAtom setUnackKyberPreKeyIdSym setUnackKyberPreKeyIdSpec set_unack_kyber_pre_key_id_atom_ok set_unack_kyber_pre_key_id_sym_ok)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (setKyberCiphertextAtom setKyberCiphertextSym setKyberCiphertextSpec set_kyber_ciphertext_atom_ok set_kyber_ciphertext_sym_ok)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (setKyberCiphertextSpec_frameX16 setKyberCiphertextSpec_frameX30 clearUnackPreKeyMsgSpec_frameX16 clearUnackPreKeyMsgSpec_frameX30)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (clearUnackPreKeyMsgAtom clearUnackPreKeyMsgSym clearUnackPreKeyMsgSpec clear_unack_pre_key_msg_atom_ok clear_unack_pre_key_msg_sym_ok)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (setSessionStateAtom setSessionStateSym setSessionStateRawSpec set_session_state_raw_atom_ok set_session_state_raw_sym_ok)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30 setSessionStateSpec_frameX16 setSessionStateSpec_frameX30)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (setSessionStateSpec set_session_state_atom_ok set_session_state_sym_ok chainKeyToPbSpec_frameX16 chainKeyToPbSpec_frameX30)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (chainKeyToPbAtom chainKeyToPbSym chainKeyToPbSpec chain_key_to_pb_atom_ok chain_key_to_pb_sym_ok)

abbrev otrApplyToSessionStateAtom := rNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet22apply_to_session_stateAtom
@[expose] def otrApplyToSessionStateSym : String := "_RNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet22apply_to_session_state"

/-! ## 7. `OutgoingTripleRatchet::apply_to_session_state` (`otrApplyToSessionStateAtom`) -/

@[expose] def applyOtrChain (ck : ChainKey) (oldSc : Option ProtoChainData) : ProtoChainData :=
  match oldSc with
  | some ch => { ch with chainKey := some (.ofChainKey ck) }
  | none => { senderRatchetKey := [], senderRatchetKeyPrivate := [], messageKeys := [], chainKey := some (.ofChainKey ck) }

@[expose] def applyOtrProto (otr : OutgoingTripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) : ProtoSessionData :=
  { sd with pqRatchetState := otr.pqrState, senderChain := some (applyOtrChain otr.senderChainKey sd.senderChain) }

theorem applyOtrProto_ofSession (otr : OutgoingTripleRatchet (List (BitVec 8))) (s : Session (List (BitVec 8))) (hsc : s.state.senderChain.isSome) :
    applyOtrProto otr (.ofSession s) = .ofSession { s with state := otr.applyToSessionState s.state } := by
  cases h : s.state.senderChain with
  | none => simp [h] at hsc
  | some _ => simp [applyOtrProto, applyOtrChain, ProtoSessionData.ofSession, OutgoingTripleRatchet.applyToSessionState, ProtoChainData.ofSenderChain, h]

@[expose] def otrApplyToSessionStateSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (otrPtr statePtr : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (physAvail slotsAvail allocStackNeed freeStackNeed : Nat) : AbiSpec :=
  { stackNeed := 128 + max allocStackNeed freeStackNeed
    pre := fun rb => ⌜rb.x0 = otrPtr ∧ rb.x1 = statePtr ∧ mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗ OutgoingTripleRatchetOwn block otrPtr .full otr ∗ SessionStructureOwn block statePtr .full sd ∗ heap physAvail slotsAvail
    post := fun _ _ => ptsToUninit otrPtr 200 ∗ SessionStructureOwn block statePtr .full (applyOtrProto otr sd) ∗ heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) }
#derive_abi_frames otrApplyToSessionStateSpec

/-! ### ProofLib V5 External Specs & Program Linking -/

private abbrev otrSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym | 1 => pl.symAddr rustAllocSym | 2 => pl.symAddr rustDeallocSym | _ => pl.atomAddr otrApplyToSessionStateAtom.id

private abbrev otrStackOf (an fn : Nat) : SymId → Nat
  | 0 => 0 | 1 => an | 2 => fn | _ => 128 + max an fn

private def alloc32Pre (heap : Nat → Nat → SepProp) (pa sa : Nat) : List (BitVec 64) → SepProp
  | [sz, al] => ⌜sz = 32#64 ∧ al = 1#64 ∧ mallocPhysCost 32 ≤ pa ∧ mallocSlotsCost 32 ≤ sa⌝ ∗ heap pa sa
  | _ => ⌜False⌝

private def alloc32Post (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [sz, _], [o] => ⌜o ≠ 0#64 ∧ o.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit o sz.toNat ∗ block o sz.toNat ∗ heap (pa - mallocPhysCost sz.toNat) (sa - mallocSlotsCost sz.toNat)
  | _, _ => ⌜False⌝

private def deallocAnyPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pa sa : Nat) : List (BitVec 64) → SepProp
  | [ptr, _, _] => ∃ₛ req : Nat, ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
  | _ => ⌜False⌝

private def deallocAnyPost (heap : Nat → Nat → SepProp) (pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp | _, _ => heap pa sa

private abbrev otrExt (pl : LinkPlacement) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pa sa : Nat) : Arm64EnvCtx :=
  (((Arm64EnvCtx.empty (otrSymAddr pl) protoOutgoingTrApply_ccTable).withCall 0 1
      (mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp))).withCall 1 2
      (mkV4GprSpec 2 2 1 (alloc32Pre heap pa sa) (alloc32Post heap block pa sa))).withCall 2 3
      (mkV4GprSpec 3 3 0 (deallocAnyPre heap block (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
        (deallocAnyPost heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)))

private def otrProg : MidProg := MidProg.add MidProg.empty 3 { fn := protoOutgoingTrApply_l2, cc := 0, abPred := fun _ => True }

private theorem otr_dealloc_any_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      { stackNeed := m.freeStackNeed
        pre := fun rb => ∃ₛ req : Nat, ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 req ∗ m.Block rb.x0 req ∗ m.Heap pa sa
        post := fun _ _ => m.Heap pa sa } := by
  let exSpec : AbiSpec := { stackNeed := m.freeStackNeed, pre := fun rb => ∃ₛ p : BitVec 64 × Nat, (freeBlockNoRefundSpec m.Heap m.Block p.1 p.2 pa sa m.freeStackNeed).pre rb, post := fun _ _ => m.Heap pa sa }
  refine AbiCallOk.conseq (spec := exSpec) (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
    (abiCallOk_exists_pre fun p => dealloc_no_refund_in_runtime_ctx m p.1 p.2 pa sa hpl hrt hm)
  refine AtomSep.sepExists_elim fun req => Entails.trans ?_ (sepExists_intro _ (rb.x0, req))
  dsimp only [exSpec, freeBlockNoRefundSpec]; refine pure_sepConj_elim_left fun hne => AtomSep.pure_sepConj_intro_left ⟨rfl, hne⟩ Entails.rfl

private theorem otrExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    Arm64ExtSound onExit ctx (otrExt pl m.Heap m.Block pa sa) (otrStackOf m.mallocStackNeed m.freeStackNeed) .sysv := by
  refine arm64ExtSound_withCall_abiCallOk_gpr
    (arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_empty (otrSymAddr pl) protoOutgoingTrApply_ccTable (otrStackOf m.mallocStackNeed m.freeStackNeed))
        rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt))
      rfl (Nat.le_refl _)
      (fun rb => by
        dsimp only [alloc32Pre, aapcs64GprVals, rdlAllocSpec]
        refine pure_sepConj_elim_left fun ⟨h0, h1, hpa, hsa⟩ => ?_; rw [h0, h1]
        exact AtomSep.pure_sepConj_intro_left ⟨by decide, by decide, by decide, by decide, hpa, hsa⟩ Entails.rfl)
      (fun rb rb' => by
        dsimp only [alloc32Post, aapcs64GprVals, rdlAllocSpec]
        exact pure_sepConj_elim_left fun ⟨hne, _, _, hbnd⟩ => AtomSep.pure_sepConj_intro_left ⟨hne, hbnd⟩ Entails.rfl)
      (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm))
    rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (otr_dealloc_any_ok m (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) hpl hrt hm)

private theorem otrProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolRatchetCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    Arm64ProgLinked onExit ctx otrProg (otrExt pl m.Heap m.Block pa sa) (otrStackOf m.mallocStackNeed m.freeStackNeed) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded otrApplyToSessionStateAtom pl := Entails.trans hctx (by unfold ProtocolRatchetCoreCtx; sep_cancel)
  have hemp : ctx ⊢ emp := by sep_cancel
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded otrApplyToSessionStateAtom pl :=
    Entails.trans hemp (atomVeneersLoaded_of_noVeneers (hpl.no_veneers otrApplyToSessionStateAtom.id))
  refine arm64ProgLinked_add (arm64ProgLinked_empty (otrExt_sound m pa sa hpl hrt hm)) rfl fun envCtx hSym _ _ hCalls => ?_
  let stackOf := otrStackOf m.mallocStackNeed m.freeStackNeed
  exact arm64NoTpidr_to_with (protoOutgoingTrApply_lowerSoundWith onExit pl ctx envCtx (max m.mallocStackNeed m.freeStackNeed)
    (fun d => stackOf d.sym) hcode hven
    (by intro d hd; simp only [protoOutgoingTrApply_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> simp only [stackOf, otrStackOf] <;> omega)
    (by
      intro desc calleeCc sig spec hmem hcc hsig hcall
      simp only [protoOutgoingTrApply_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact ⟨rfl, by simpa [Arm64EnvCtx.withCall, Arm64EnvCtx.empty, LinkPlacement.resolveTarget, otrSymAddr, rustNoAllocShimSym] using hCalls 0 1 calleeCc sig spec hcc hsig hcall⟩
      · exact ⟨rfl, by simpa [Arm64EnvCtx.withCall, Arm64EnvCtx.empty, LinkPlacement.resolveTarget, otrSymAddr, rustAllocSym] using hCalls 1 2 calleeCc sig spec hcc hsig hcall⟩
      · exact ⟨rfl, by simpa [Arm64EnvCtx.withCall, Arm64EnvCtx.empty, LinkPlacement.resolveTarget, otrSymAddr, rustDeallocSym] using hCalls 2 3 calleeCc sig spec hcc hsig hcall⟩)).forget

/-! ### Pure / Separation-Logic Helpers -/

private theorem bupd_ptsTo_len {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst h; exact AtomSep.IPM.ptsTo_to_uninit p bs

private theorem bupd_u64_uninit (p w : BitVec 64) : ptsToU64 p .full w ⊢ |==> ptsToUninit p 8 := bupd_ptsTo_len (n := 8) (by simp)

private theorem bupd_ptsTo_merge {p q : BitVec 64} {P Q : SepProp} {m n k : Nat} (hP : P ⊢ |==> ptsToUninit p m) (hQ : Q ⊢ |==> ptsToUninit q n) (hq : p + BitVec.ofNat 64 m = q) (hk : m + n = k) : (P ∗ Q) ⊢ |==> ptsToUninit p k := by
  subst hq hk; exact Entails.trans (bupd_sep_pair hP hQ) (bupd_mono AtomSep.IPM.ptsToUninit_merge)

private theorem bupd_vec_data_uninit (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) :
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢ |==> ptsToUninit bufPtr cap :=
  bupd_ptsTo_merge (bupd_ptsTo_len rfl) (bupd_intro _) rfl (Nat.add_sub_of_le hle)

private theorem entails_bupd_wp {P P' Q : SepProp} [AtomSep.IPM.ElimBupd Q] (h : P ⊢ |==> P') (hk : P' ⊢ Q) : P ⊢ Q :=
  Entails.trans h (Entails.trans (bupd_mono hk) (AtomSep.IPM.ElimBupd.elim_bupd (Q := Q)))

private theorem ptsToU64_pair_128 (p w0 w1 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) = ptsTo p .full (leBytes128 (word128OfBytesLE (leBytes64 w0 ++ leBytes64 w1) 0)) := by
  rw [leBytes128_pair64]; dsimp only [ptsToU64]
  conv => rhs; rw [AtomSep.ptsTo_split_at (n := 8) (by simp) (by simp)]
  rw [List.take_left' (by simp), List.drop_left' (by simp)]

private theorem ptsTo_split_u64_head {p : BitVec 64} {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs = (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsTo (p + 8#64) .full (bs.drop 8)) := by
  dsimp only [ptsToU64]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]; exact AtomSep.ptsTo_split_at h8 hb

private theorem ptsTo_split_u32_head {p : BitVec 64} {bs : List (BitVec 8)} (h4 : 4 ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗ ptsTo (p + 4#64) .full (bs.drop 4)) := by
  dsimp only [ptsToU32]; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]; exact AtomSep.ptsTo_split_at h4 hb

private theorem pack_vec_u8 (block : BitVec 64 → Nat → SepProp) (p b : BitVec 64) (c : Nat) (bs : List (BitVec 8))
    (hp : p.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ c) (hc63 : c < 2 ^ 63) (hne : b ≠ 0#64) (hbnd : b.toNat + c ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 c) ∗ ptsToU64 (p + 8#64) .full b ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      if c = 0 then emp else ptsTo b .full bs ∗ ptsToUninit (b + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block b c) ⊢
    RustVecU8Own block p .full bs := by
  dsimp only [RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) c); refine Entails.trans ?_ (sepExists_intro _ b)
  refine AtomSep.pure_sepConj_intro_left ⟨hp, hle, hc63, hne, hbnd⟩ ?_; simp only [↓reduceIte]; sep_frame

private theorem pack_vec_mk (block : BitVec 64 → Nat → SepProp) (p b : BitVec 64) (c : Nat) (mks : List ProtoMessageKeyData)
    (hp : p.toNat + 24 ≤ 2 ^ 64) (hle : mks.length ≤ c) (hc63 : c < 2 ^ 63) (h104 : 104 * c < 2 ^ 63) (hne : b ≠ 0#64) (hal : b.toNat % 8 = 0) (hbnd : b.toNat + 104 * c ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 c) ∗ ptsToU64 (p + 8#64) .full b ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 mks.length) ∗
      if c = 0 then emp else ProtoMessageKeySliceOwn block b .full mks ∗ ptsToUninit (b + BitVec.ofNat 64 (104 * mks.length)) (104 * (c - mks.length)) ∗ block b (104 * c)) ⊢
    VecProtoMessageKeyOwn block p .full mks := by
  dsimp only [VecProtoMessageKeyOwn]; refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) c); refine Entails.trans ?_ (sepExists_intro _ b)
  refine AtomSep.pure_sepConj_intro_left ⟨hp, hle, hc63, h104, hne, hal, hbnd⟩ ?_; simp only [↓reduceIte]; sep_frame

private theorem otr_forget_176 (otrPtr : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8))) (pad : List (BitVec 8)) (hpad7 : pad.length = 7) (k0 k1 : BitVec 128) :
    (KeyPairAt (otrPtr + 0x18#64) .full otr.senderRatchetKey ∗ IdentityKeyAt (otrPtr + 0x58#64) .full otr.localIdentityKey ∗ IdentityKeyAt (otrPtr + 0x78#64) .full otr.remoteIdentityKey ∗
      ptsTo (otrPtr + 0x98#64) .full (leBytes128 k0) ∗ ptsTo (otrPtr + 0xa8#64) .full (leBytes128 k1) ∗
      ptsToU32 (otrPtr + 0xb8#64) .full otr.senderChainKey.index ∗ ptsToU32 (otrPtr + 0xbc#64) .full otr.previousCounter ∗
      ptsToU8 (otrPtr + 0xc0#64) .full otr.sessionVersion ∗ ptsTo (otrPtr + 0xc1#64) .full pad) ⊢ |==> ptsToUninit (otrPtr + 0x18#64) 176 := by
  dsimp only [KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
  have h1 := bupd_ptsTo_merge (bupd_ptsTo_len (p := otrPtr + 0x18#64) otr.senderRatchetKey.publicKey.bytes.toList_length) (bupd_ptsTo_len (p := otrPtr + 0x18#64 + 32#64) otr.senderRatchetKey.privateKey.bytes.toList_length) (by bv_omega) rfl
  have h2 := bupd_ptsTo_merge (bupd_ptsTo_len (p := otrPtr + 0x58#64) otr.localIdentityKey.publicKey.bytes.toList_length) (bupd_ptsTo_len (p := otrPtr + 0x78#64) otr.remoteIdentityKey.publicKey.bytes.toList_length) (by bv_omega) rfl
  have h3 := bupd_ptsTo_merge (bupd_ptsTo_len (p := otrPtr + 0x98#64) (bs := leBytes128 k0) (n := 16) (by simp)) (bupd_ptsTo_len (p := otrPtr + 0xa8#64) (bs := leBytes128 k1) (n := 16) (by simp)) (by bv_omega) rfl
  have h4 := bupd_ptsTo_merge (bupd_ptsTo_len (p := otrPtr + 0xb8#64) (bs := leBytes32 otr.senderChainKey.index) (n := 4) (by simp)) (bupd_ptsTo_len (p := otrPtr + 0xbc#64) (bs := leBytes32 otr.previousCounter) (n := 4) (by simp)) (by bv_omega) rfl
  have h5 := bupd_ptsTo_merge (bupd_ptsTo_len (p := otrPtr + 0xc0#64) (bs := [otr.sessionVersion]) (n := 1) rfl) (bupd_ptsTo_len (p := otrPtr + 0xc1#64) hpad7) (by bv_omega) rfl
  exact Entails.trans (by dsimp only [ptsToU32, ptsToU8]; sep_cancel) (bupd_ptsTo_merge (bupd_ptsTo_merge h1 h2 (by bv_omega) rfl) (bupd_ptsTo_merge h3 (bupd_ptsTo_merge h4 h5 (by bv_omega) rfl) (by bv_omega) rfl) (by bv_omega) rfl)

private def OtrScPrefix (statePtr : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64) : SepProp :=
  ptsToU64 (statePtr + 0x90#64) .full w0 ∗ ptsToU64 (statePtr + 0x98#64) .full w1 ∗ ptsToU64 (statePtr + 0xa0#64) .full w2 ∗
  ptsToU64 (statePtr + 0xa8#64) .full w3 ∗ ptsToU64 (statePtr + 0xb0#64) .full w4 ∗ ptsToU64 (statePtr + 0xb8#64) .full w5 ∗
  ptsToU64 (statePtr + 0xc0#64) .full w6 ∗ ptsToU64 (statePtr + 0xc8#64) .full w7 ∗ ptsToU64 (statePtr + 0xd0#64) .full w8

private def OtrScTarget (block : BitVec 64 → Nat → SepProp) (statePtr : BitVec 64) (tch : ProtoChainData) : SepProp :=
  RustVecU8Own block (statePtr + 0x90#64) .full tch.senderRatchetKey ∗
  RustVecU8Own block (statePtr + 0xa8#64) .full tch.senderRatchetKeyPrivate ∗
  VecProtoMessageKeyOwn block (statePtr + 0xc0#64) .full tch.messageKeys

private theorem otr_pack_sc (block : BitVec 64 → Nat → SepProp) (statePtr newCkBuf : BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (oldSc : Option ProtoChainData)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64) (ckPad : List (BitVec 8))
    (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64) (hckNe : newCkBuf ≠ 0#64) (hckBnd : newCkBuf.toNat + 32 ≤ 2 ^ 64) (hckPad : ckPad.length = 4) :
    (OtrScPrefix statePtr w0 w1 w2 w3 w4 w5 w6 w7 w8 ∗
      (OtrScPrefix statePtr w0 w1 w2 w3 w4 w5 w6 w7 w8 -∗ OtrScTarget block statePtr (applyOtrChain otr.senderChainKey oldSc)) ∗
      ptsToU64 (statePtr + 0xd8#64) .full 32#64 ∗ ptsToU64 (statePtr + 0xe0#64) .full newCkBuf ∗
      ptsToU64 (statePtr + 0xe8#64) .full 32#64 ∗ ptsToU32 (statePtr + 0xf0#64) .full otr.senderChainKey.index ∗
      ptsTo (statePtr + 0xf4#64) .full ckPad ∗ ptsTo newCkBuf .full (keyToBytes32 otr.senderChainKey.key) ∗ block newCkBuf 32) ⊢
    OptProtoChainOwn block (statePtr + 0x90#64) .full (some (applyOtrChain otr.senderChainKey oldSc)) := by
  have hkey32 : (keyToBytes32 otr.senderChainKey.key).length = 32 := by simp [keyToBytes32]
  have hsc104 : (statePtr + 0x90#64).toNat + 104 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x90#64 : BitVec 64).toNat = 144 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hd8_32 : (statePtr + 0xd8#64).toNat + 32 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0xd8#64 : BitVec 64).toNat = 216 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  sep_rw [sepImp_mp_symm (OtrScPrefix statePtr w0 w1 w2 w3 w4 w5 w6 w7 w8) (OtrScTarget block statePtr (applyOtrChain otr.senderChainKey oldSc))]
  dsimp only [OptProtoChainOwn, ProtoChainOwn, OtrScTarget, OptProtoChainKeyOwn]
  have hck_eq : (applyOtrChain otr.senderChainKey oldSc).chainKey = some (.ofChainKey otr.senderChainKey) := by cases oldSc <;> rfl
  rw [hck_eq, show (statePtr + 0x90#64) + 24#64 = statePtr + 0xa8#64 by bv_omega, show (statePtr + 0x90#64) + 48#64 = statePtr + 0xc0#64 by bv_omega, show (statePtr + 0x90#64) + 72#64 = statePtr + 0xd8#64 by bv_omega]
  dsimp only [ProtoChainKeyData.ofChainKey]
  refine AtomSep.pure_sepConj_intro_left hsc104 ?_
  have hpack_v := pack_vec_u8 block (statePtr + 0xd8#64) newCkBuf 32 (keyToBytes32 otr.senderChainKey.key) (by omega) (by omega) (by decide) hckNe hckBnd
  have h32z : (32 = 0) = False := by decide
  simp only [hkey32, h32z, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd] at hpack_v
  have hpack_ck : (ptsToU64 (statePtr + 0xd8#64) .full 32#64 ∗ ptsToU64 (statePtr + 0xe0#64) .full newCkBuf ∗ ptsToU64 (statePtr + 0xe8#64) .full 32#64 ∗ ptsToU32 (statePtr + 0xf0#64) .full otr.senderChainKey.index ∗ ptsTo (statePtr + 0xf4#64) .full ckPad ∗ ptsTo newCkBuf .full (keyToBytes32 otr.senderChainKey.key) ∗ block newCkBuf 32) ⊢
      (∃ₛ pad : List (BitVec 8), ⌜(statePtr + 0xd8#64).toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗ RustVecU8Own block (statePtr + 0xd8#64) .full (keyToBytes32 otr.senderChainKey.key) ∗ ptsToU32 ((statePtr + 0xd8#64) + 24#64) .full otr.senderChainKey.index ∗ ptsTo ((statePtr + 0xd8#64) + 28#64) .full pad) := by
    refine Entails.trans ?_ (sepExists_intro _ ckPad)
    refine AtomSep.pure_sepConj_intro_left ⟨hd8_32, hckPad⟩ ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [hpack_v]; sep_frame
  sep_rw [hpack_ck]; sep_frame

/-! ### Block-Level V5 WP Proofs (`B7`, `B5`+`B6`, `B2`+`B3`, `B0`+`B1`+`B4`) -/

private abbrev otrBlk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) (tp : BitVec 64) (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp) (bid : ProofLib.V4.BlockId) (args : List Val) : SepProp :=
  ProofLib.V4.wpBlockTerm
    (ProofLib.Core.V5.progArch arm64V4Arch .erased otrProg (otrExt pl heap block pa sa) { tlsBase := tp } (fun o _ => onExit o))
    .erased (otrExt pl heap block pa sa) { tlsBase := tp } protoOutgoingTrApply_l2 ab post post (fun o _ => onExit o) bid args

private abbrev otrRetPost (ab : ProofLib.V4.AllocaId → BitVec 64) (P : SepProp) : List Val → SepProp :=
  fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoOutgoingTrApply_l2.allocas ab ∗ matchGprList 0 rets fun _ => P)

private abbrev otrB5Args (newCkBuf otrPtr statePtr : BitVec 64) (ab : ProofLib.V4.AllocaId → BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64) : List Val :=
  [.int .w64 newCkBuf, .int .w64 otrPtr, .int .w64 statePtr, .int .w64 (ab 0 + 32#64),
   .int .w64 w0, .int .w64 w7, .int .w64 w5, .int .w64 w8, .int .w64 w4, .int .w64 w2, .int .w64 w3, .int .w64 w6, .int .w64 w1]

private theorem otr_b7_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (otrPtr statePtr : BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (pa sa : Nat) (tp : BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (oldCap oldBuf oldLen : BitVec 64) (P176 S8a S8b F : SepProp)
    (h176 : P176 ⊢ |==> ptsToUninit (otrPtr + 0x18#64) 176) (hS8a : S8a ⊢ |==> ptsToUninit (ab 0 + 8#64) 8)
    (hS8b : S8b ⊢ |==> ptsToUninit (ab 0 + 16#64) 8) (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64) :
    (RustVecU8Own block otrPtr .full otr.pqrState ∗ P176 ∗
      ptsToU64 (statePtr + 0x78#64) .full oldCap ∗ ptsToU64 (statePtr + 0x80#64) .full oldBuf ∗ ptsToU64 (statePtr + 0x88#64) .full oldLen ∗
      ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗ S8a ∗ S8b ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToU32 (ab 0 + 28#64) .full otr.senderChainKey.index ∗ F) ⊢
    otrBlk onExit pl heap block pa sa tp ab (otrRetPost ab (ptsToUninit otrPtr 200 ∗ RustVecU8Own block (statePtr + 0x78#64) .full otr.pqrState ∗ F))
      7 [.int .w64 otrPtr, .int .w64 (statePtr + 0x78#64)] := by
  have hpq24 : (statePtr + 0x78#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x78#64 : BitVec 64).toNat = 120 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  wp_erased_enter_l2
  conv => arg 1; lhs; dsimp only [RustVecU8Own]
  simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun pqCap => AtomSep.sepExists_elim fun pqBuf => pure_sepConj_elim_left fun ⟨_, hpqLe, hpq63, hpqNe, hpqBnd⟩ => ?_
  have hpair := ptsToU64_pair_128 otrPtr (BitVec.ofNat 64 pqCap) pqBuf
  have holdPair : (ptsToU64 (statePtr + 0x78#64) .full oldCap ∗ ptsToU64 (statePtr + 0x80#64) .full oldBuf) = ptsTo (statePtr + 0x78#64) .full (leBytes128 (word128OfBytesLE (leBytes64 oldCap ++ leBytes64 oldBuf) 0)) := by
    simpa [show (statePtr + 0x78#64) + 8#64 = statePtr + 0x80#64 by bv_omega] using ptsToU64_pair_128 (statePtr + 0x78#64) oldCap oldBuf
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 otrPtr .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (otrPtr + 8#64) .full pqBuf) ∗ (ptsToU64 (statePtr + 0x78#64) .full oldCap ∗ ptsToU64 (statePtr + 0x80#64) .full oldBuf) ∗ _) ?_
  rw [hpair, holdPair]; prog_steps_block
  have h128eq : ProofLib.V4.Val.encodeLE .w128 (.v128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) 0)) = leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) 0) := rfl
  have h64eq : ProofLib.V4.Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 otr.pqrState.length)) = leBytes64 (BitVec.ofNat 64 otr.pqrState.length) := rfl
  rw [h128eq, h64eq]
  have hforg200 : (ptsTo otrPtr .full (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) 0)) ∗ ptsToU64 (otrPtr + 16#64) .full (BitVec.ofNat 64 otr.pqrState.length) ∗ P176) ⊢ |==> ptsToUninit otrPtr 200 := by
    have h24 := bupd_ptsTo_merge (bupd_ptsTo_len (n := 16) (p := otrPtr) (bs := leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) 0)) (by rw [leBytes128_pair64]; simp))
      (bupd_u64_uninit (otrPtr + 16#64) (BitVec.ofNat 64 otr.pqrState.length)) rfl rfl
    exact Entails.trans (by sep_perm) (bupd_ptsTo_merge h24 h176 rfl rfl)
  refine entails_bupd_wp (P' := (ptsToUninit otrPtr 200 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8) ∗ _)
    (Entails.trans (by sep_perm : _ ⊢ ((ptsTo otrPtr .full (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) 0)) ∗ ptsToU64 (otrPtr + 16#64) .full (BitVec.ofNat 64 otr.pqrState.length) ∗ P176) ∗ (S8a ∗ S8b)) ∗ _)
      (Entails.trans (sepConj_mono_left _ (bupd_sep_pair hforg200 (bupd_sep_pair hS8a hS8b))) (bupd_frame_r _ _))) ?_
  dsimp only [otrRetPost]; prog_reclaim; dsimp only [matchGprList]
  have hpack_pq := pack_vec_u8 block (statePtr + 0x78#64) pqBuf pqCap otr.pqrState hpq24 hpqLe hpq63 hpqNe hpqBnd
  rw [← sepConj_assoc (ptsToU64 (statePtr + 0x78#64) .full _), show (statePtr + 0x78#64) + 8#64 = (statePtr + 0x78#64) + 8#64 from rfl, ptsToU64_pair_128] at hpack_pq
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_pq; dsimp only [ptsToU64] at hpack_pq
  conv => arg 1; simp only [↓reduceIte]
  sep_rw [hpack_pq]; sep_frame

private theorem otr_b5_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (otrPtr statePtr newCkBuf : BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (oldPq : List (BitVec 8)) (oldSc : Option ProtoChainData) (pa sa : Nat) (tp : BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64) (ckPad : List (BitVec 8)) (P176 S8a S8b : SepProp)
    (h176 : P176 ⊢ |==> ptsToUninit (otrPtr + 0x18#64) 176) (hS8a : S8a ⊢ |==> ptsToUninit (ab 0 + 8#64) 8) (hS8b : S8b ⊢ |==> ptsToUninit (ab 0 + 16#64) 8)
    (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64) (hckNe : newCkBuf ≠ 0#64) (hckBnd : newCkBuf.toNat + 32 ≤ 2 ^ 64) (hckPad : ckPad.length = 4)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : BitVec 64) (s12 : BitVec 32) :
    (RustVecU8Own block otrPtr .full otr.pqrState ∗ P176 ∗ RustVecU8Own block (statePtr + 0x78#64) .full oldPq ∗
      OtrScPrefix statePtr s0 s1 s2 s3 s4 s5 s6 s7 s8 ∗
      ptsToU64 (statePtr + 0xd8#64) .full s9 ∗ ptsToU64 (statePtr + 0xe0#64) .full s10 ∗ ptsToU64 (statePtr + 0xe8#64) .full s11 ∗
      ptsToU32 (statePtr + 0xf0#64) .full s12 ∗ ptsTo (statePtr + 0xf4#64) .full ckPad ∗
      ptsTo newCkBuf .full (keyToBytes32 otr.senderChainKey.key) ∗ block newCkBuf 32 ∗
      (OtrScPrefix statePtr w0 w1 w2 w3 w4 w5 w6 w7 w8 -∗ OtrScTarget block statePtr (applyOtrChain otr.senderChainKey oldSc)) ∗
      heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
      ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗ S8a ∗ S8b ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToU32 (ab 0 + 28#64) .full otr.senderChainKey.index) ⊢
    otrBlk onExit pl heap block pa sa tp ab
      (otrRetPost ab (ptsToUninit otrPtr 200 ∗ RustVecU8Own block (statePtr + 0x78#64) .full otr.pqrState ∗ OptProtoChainOwn block (statePtr + 0x90#64) .full (some (applyOtrChain otr.senderChainKey oldSc)) ∗ heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)))
      5 (otrB5Args newCkBuf otrPtr statePtr ab w0 w1 w2 w3 w4 w5 w6 w7 w8) := by
  wp_erased_enter_l2
  refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own block (statePtr + 0x78#64) .full oldPq ∗ _) ?_
  conv => arg 1; lhs; dsimp only [RustVecU8Own]
  simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun oldPqCap => AtomSep.sepExists_elim fun oldPqBuf => pure_sepConj_elim_left fun ⟨_, holdPqLe, holdPq63, holdPqNe, _⟩ => ?_
  dsimp only [OtrScPrefix]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  have hpack := otr_pack_sc block statePtr newCkBuf otr oldSc w0 w1 w2 w3 w4 w5 w6 w7 w8 ckPad hst344 hckNe hckBnd hckPad
  dsimp only [OtrScPrefix, ptsToU64, ptsToU32, ProofLib.V4.Val.encodeLE] at hpack ⊢
  sep_rw [hpack]
  have hb7 := otr_b7_wp (onExit := onExit) (pl := pl) heap block otrPtr statePtr otr pa sa tp ab
    (BitVec.ofNat 64 oldPqCap) oldPqBuf (BitVec.ofNat 64 oldPq.length) P176 S8a S8b
    (OptProtoChainOwn block (statePtr + 0x90#64) .full (some (applyOtrChain otr.senderChainKey oldSc)) ∗ heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)) h176 hS8a hS8b hst344
  by_cases hpq0 : oldPqCap = 0
  · subst hpq0; simp only [↓reduceIte]; prog_branch
    dsimp only [ptsToU64, ptsToU32] at hb7; exact Entails.trans (by sep_perm) hb7
  · simp only [hpq0, ↓reduceIte]
    have hpqNe0 : BitVec.ofNat 64 oldPqCap ≠ 0#64 := by intro h; have h1 := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.reducePow] at h1; omega
    prog_branch; wp_erased_enter_l2; prog_steps_block
    refine wpProgOps_call_ext_gpr0_bupd (xs := [oldPqBuf, BitVec.ofNat 64 oldPqCap, 1#64])
      (F := RustVecU8Own block otrPtr .full otr.pqrState ∗ P176 ∗ ptsToU64 (statePtr + 0x78#64) .full (BitVec.ofNat 64 oldPqCap) ∗ ptsToU64 (statePtr + 0x80#64) .full oldPqBuf ∗ ptsToU64 (statePtr + 0x88#64) .full (BitVec.ofNat 64 oldPq.length) ∗ OptProtoChainOwn block (statePtr + 0x90#64) .full (some (applyOtrChain otr.senderChainKey oldSc)) ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗ S8a ∗ S8b ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToU32 (ab 0 + 28#64) .full otr.senderChainKey.index)
      rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ..) rfl rfl ?_ ?_
    · dsimp only [deallocAnyPre, ptsToU64, ptsToU32]
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo oldPqBuf .full oldPq ∗ ptsToUninit (oldPqBuf + BitVec.ofNat 64 oldPq.length) (oldPqCap - oldPq.length)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_vec_data_uninit oldPqBuf oldPqCap oldPq holdPqLe)) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ oldPqCap))
      refine Entails.trans ?_ (sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left holdPqNe Entails.rfl)); sep_frame
    · dsimp only [deallocAnyPost, ProofLib.V4.wpOps, ProofLib.V4.wpTerm]; exact Entails.trans (by sep_perm) hb7

private theorem otr_b2_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (otrPtr statePtr newCkBuf : BitVec 64)
    (pa sa : Nat) (tp : BitVec 64) (ab : ProofLib.V4.AllocaId → BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 oldCkTag : BitVec 64)
    (post : List Val → SepProp) (F : SepProp)
    (hBr : (OtrScPrefix statePtr w0 w1 w2 w3 w4 w5 w6 w7 w8 ∗ ptsToU64 (statePtr + 0xd8#64) .full oldCkTag ∗ F) ⊢
      if (ProofLib.V4.evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 (oldCkTag - 1#64) 3#64 && oldCkTag + 2#64 != 0#64) = true then
        otrBlk onExit pl heap block pa sa tp ab post 5 (otrB5Args newCkBuf otrPtr statePtr ab w0 w1 w2 w3 w4 w5 w6 w7 w8)
      else
        otrBlk onExit pl heap block pa sa tp ab post 3 (.int .w64 newCkBuf :: .int .w64 oldCkTag :: (otrB5Args newCkBuf otrPtr statePtr ab w0 w1 w2 w3 w4 w5 w6 w7 w8).tail)) :
    (OtrScPrefix statePtr w0 w1 w2 w3 w4 w5 w6 w7 w8 ∗ ptsToU64 (statePtr + 0xd8#64) .full oldCkTag ∗ F) ⊢
    otrBlk onExit pl heap block pa sa tp ab post 2 [.int .w64 newCkBuf, .int .w64 otrPtr, .int .w64 statePtr, .int .w64 (ab 0 + 32#64), .int .w64 w0] := by
  wp_erased_enter_l2; dsimp only [OtrScPrefix]; prog_steps_block; dsimp only [OtrScPrefix] at hBr; exact hBr

private theorem otr_b2_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (otrPtr statePtr newCkBuf : BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (oldPq : List (BitVec 8)) (ch : ProtoChainData) (pa sa : Nat) (tp : BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64) (P176 : SepProp)
    (h176 : P176 ⊢ |==> ptsToUninit (otrPtr + 0x18#64) 176) (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64) (hckNe : newCkBuf ≠ 0#64) (hckBnd : newCkBuf.toNat + 32 ≤ 2 ^ 64) :
    (RustVecU8Own block otrPtr .full otr.pqrState ∗ P176 ∗ RustVecU8Own block (statePtr + 0x78#64) .full oldPq ∗
      OtrScPrefix statePtr w0 w1 w2 w3 w4 w5 w6 w7 w8 ∗ OptProtoChainKeyOwn block (statePtr + 0xd8#64) .full ch.chainKey ∗
      ptsTo newCkBuf .full (keyToBytes32 otr.senderChainKey.key) ∗ block newCkBuf 32 ∗
      (OtrScPrefix statePtr w0 w1 w2 w3 w4 w5 w6 w7 w8 -∗ OtrScTarget block statePtr (applyOtrChain otr.senderChainKey (some ch))) ∗
      heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
      ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToU32 (ab 0 + 28#64) .full otr.senderChainKey.index) ⊢
    otrBlk onExit pl heap block pa sa tp ab
      (otrRetPost ab (ptsToUninit otrPtr 200 ∗ RustVecU8Own block (statePtr + 0x78#64) .full otr.pqrState ∗ OptProtoChainOwn block (statePtr + 0x90#64) .full (some (applyOtrChain otr.senderChainKey (some ch))) ∗ heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)))
      2 [.int .w64 newCkBuf, .int .w64 otrPtr, .int .w64 statePtr, .int .w64 (ab 0 + 32#64), .int .w64 w0] := by
  cases hck_case : ch.chainKey with
  | none =>
    refine Entails.trans (by sep_perm : _ ⊢ OptProtoChainKeyOwn block (statePtr + 0xd8#64) .full none ∗ _) ?_
    dsimp only [OptProtoChainKeyOwn, DefsLayout.vecNoneNicheWord]; simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun ckTail => pure_sepConj_elim_left fun ⟨_, hckTail⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ OtrScPrefix statePtr w0 w1 w2 w3 w4 w5 w6 w7 w8 ∗ ptsToU64 (statePtr + 0xd8#64) .full 18446744073709551615#64 ∗ _) ?_
    refine otr_b2_step heap block otrPtr statePtr newCkBuf pa sa tp ab w0 w1 w2 w3 w4 w5 w6 w7 w8 18446744073709551615#64 _ _ ?_
    have hcond : ((ProofLib.V4.evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 (18446744073709551615#64 - 1#64) 3#64 && 18446744073709551615#64 + 2#64 != 0#64) = true) = True := by decide
    simp only [hcond, ↓reduceIte]
    rw [ptsTo_split_u64_head (bs := ckTail) (by omega) (by omega), ptsTo_split_u64_head (bs := ckTail.drop 8) (by simp [hckTail]) (by simp [hckTail]), ptsTo_split_u32_head (bs := (ckTail.drop 8).drop 8) (by simp [hckTail]) (by simp [hckTail])]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop]
    have hb5 := otr_b5_wp (onExit := onExit) (pl := pl) heap block otrPtr statePtr newCkBuf otr oldPq (some ch) pa sa tp ab
      w0 w1 w2 w3 w4 w5 w6 w7 w8 (ckTail.drop 20) P176 (ptsToUninit (ab 0 + 8#64) 8) (ptsToUninit (ab 0 + 16#64) 8)
      h176 (bupd_intro _) (bupd_intro _) hst344 hckNe hckBnd (by simp [hckTail])
      w0 w1 w2 w3 w4 w5 w6 w7 w8 18446744073709551615#64 (word64OfBytesLE ckTail 0) (word64OfBytesLE (ckTail.drop 8) 0) (word32OfBytesLE (ckTail.drop 16) 0)
    exact Entails.trans (by sep_perm) hb5
  | some oldCk =>
    refine Entails.trans (by sep_perm : _ ⊢ OptProtoChainKeyOwn block (statePtr + 0xd8#64) .full (some oldCk) ∗ _) ?_
    dsimp only [OptProtoChainKeyOwn]; simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun oldCkPad => pure_sepConj_elim_left fun ⟨_, holdCkPad⟩ => ?_
    conv => arg 1; lhs; dsimp only [RustVecU8Own]
    simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun oldCkCap => AtomSep.sepExists_elim fun oldCkBuf => pure_sepConj_elim_left fun ⟨_, holdCkLe, holdCk63, holdCkNe, _⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm : _ ⊢ OtrScPrefix statePtr w0 w1 w2 w3 w4 w5 w6 w7 w8 ∗ ptsToU64 (statePtr + 0xd8#64) .full (BitVec.ofNat 64 oldCkCap) ∗ _) ?_
    refine otr_b2_step heap block otrPtr statePtr newCkBuf pa sa tp ab w0 w1 w2 w3 w4 w5 w6 w7 w8 (BitVec.ofNat 64 oldCkCap) _ _ ?_
    by_cases hck0 : oldCkCap = 0
    · subst hck0; simp only [↓reduceIte]
      have hcond : ((ProofLib.V4.evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 (BitVec.ofNat 64 0 - 1#64) 3#64 && BitVec.ofNat 64 0 + 2#64 != 0#64) = true) = True := by decide
      simp only [hcond, ↓reduceIte]
      have hb5 := otr_b5_wp (onExit := onExit) (pl := pl) heap block otrPtr statePtr newCkBuf otr oldPq (some ch) pa sa tp ab
        w0 w1 w2 w3 w4 w5 w6 w7 w8 oldCkPad P176 (ptsToUninit (ab 0 + 8#64) 8) (ptsToUninit (ab 0 + 16#64) 8)
        h176 (bupd_intro _) (bupd_intro _) hst344 hckNe hckBnd holdCkPad
        w0 w1 w2 w3 w4 w5 w6 w7 w8 0#64 oldCkBuf (BitVec.ofNat 64 oldCk.key.length) oldCk.index
      exact Entails.trans (by sep_perm) hb5
    · simp only [hck0, ↓reduceIte]
      have hovf : ProofLib.V4.evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 (BitVec.ofNat 64 oldCkCap - 1#64) 3#64 = false := by
        dsimp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits]; rw [decide_eq_false_iff_not]
        have hsub : (BitVec.ofNat 64 oldCkCap - 1#64).toNat = oldCkCap - 1 := by
          rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.reducePow]; omega)]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
        rw [hsub]; simp only [BitVec.toNat_ofNat]; omega
      simp only [hovf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter_l2; prog_steps_block
      refine wpProgOps_call_ext_gpr0_bupd (xs := [oldCkBuf, BitVec.ofNat 64 oldCkCap, 1#64])
        (F := RustVecU8Own block otrPtr .full otr.pqrState ∗ P176 ∗ RustVecU8Own block (statePtr + 0x78#64) .full oldPq ∗ OtrScPrefix statePtr w0 w1 w2 w3 w4 w5 w6 w7 w8 ∗ ptsToU64 (statePtr + 0xd8#64) .full (BitVec.ofNat 64 oldCkCap) ∗ ptsToU64 (statePtr + 0xe0#64) .full oldCkBuf ∗ ptsToU64 (statePtr + 0xe8#64) .full (BitVec.ofNat 64 oldCk.key.length) ∗ ptsToU32 (statePtr + 0xf0#64) .full oldCk.index ∗ ptsTo (statePtr + 0xf4#64) .full oldCkPad ∗ ptsTo newCkBuf .full (keyToBytes32 otr.senderChainKey.key) ∗ block newCkBuf 32 ∗ (OtrScPrefix statePtr w0 w1 w2 w3 w4 w5 w6 w7 w8 -∗ OtrScTarget block statePtr (applyOtrChain otr.senderChainKey (some ch))) ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 w7) ∗ ptsTo (ab 0 + 16#64) .full (leBytes64 newCkBuf) ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToU32 (ab 0 + 28#64) .full otr.senderChainKey.index)
        rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ..) rfl rfl ?_ ?_
      · dsimp only [deallocAnyPre, ProofLib.V4.Val.encodeLE]
        refine Entails.trans (by sep_perm : _ ⊢ (ptsTo oldCkBuf .full oldCk.key ∗ ptsToUninit (oldCkBuf + BitVec.ofNat 64 oldCk.key.length) (oldCkCap - oldCk.key.length)) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (bupd_vec_data_uninit oldCkBuf oldCkCap oldCk.key holdCkLe)) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ oldCkCap))
        refine Entails.trans ?_ (sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left holdCkNe Entails.rfl)); sep_frame
      · dsimp only [deallocAnyPost]
        prog_pure; prog_load; prog_pure_n 2; prog_load; prog_pure_n 2
        dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]
        have hb5 := otr_b5_wp (onExit := onExit) (pl := pl) heap block otrPtr statePtr newCkBuf otr oldPq (some ch) pa sa tp ab
          w0 w1 w2 w3 w4 w5 w6 w7 w8 oldCkPad P176 (ptsToU64 (ab 0 + 8#64) .full w7) (ptsToU64 (ab 0 + 16#64) .full newCkBuf)
          h176 (bupd_u64_uninit _ _) (bupd_u64_uninit _ _) hst344 hckNe hckBnd holdCkPad
          w0 w1 w2 w3 w4 w5 w6 w7 w8 (BitVec.ofNat 64 oldCkCap) oldCkBuf (BitVec.ofNat 64 oldCk.key.length) oldCk.index
        dsimp only [ptsToU64] at hb5 ⊢; exact Entails.trans (by sep_perm) hb5

private theorem otr_field_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (otrPtr statePtr : BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (oldPq : List (BitVec 8)) (oldSc : Option ProtoChainData) (pa sa : Nat) (tp : BitVec 64) :
    (⌜statePtr.toNat + 344 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ pa ∧ mallocSlotsCost 32 ≤ sa⌝ ∗ OutgoingTripleRatchetOwn block otrPtr .full otr ∗
      RustVecU8Own block (statePtr + 0x78#64) .full oldPq ∗ OptProtoChainOwn block (statePtr + 0x90#64) .full oldSc ∗ heap pa sa) ⊢
    wpProgCall arm64V4Arch .erased otrProg (otrExt pl heap block pa sa) { tlsBase := tp } (fun o _ => onExit o)
      3 0 [.int .w64 otrPtr, .int .w64 statePtr]
      (fun rets => matchGprList 0 rets fun _ =>
        ptsToUninit otrPtr 200 ∗ RustVecU8Own block (statePtr + 0x78#64) .full otr.pqrState ∗
        OptProtoChainOwn block (statePtr + 0x90#64) .full (some (applyOtrChain otr.senderChainKey oldSc)) ∗
        heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)) := by
  prog_inline; intro ab _; dsimp only [List.map]; wp_erased_enter_l2
  dsimp only [OutgoingTripleRatchetOwn, ChainKeyAt]; simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hst344, hpa, hsa⟩ => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun padOtr => ?_; simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, hpadOtr7⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(otrPtr + 0x98#64).toNat + 36 ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun _ => ?_)
  rw [show (otrPtr + 0x98#64) + 0x20#64 = otrPtr + 0xb8#64 by bv_omega]
  prog_alloca_split (ab 0) into [8, 8, 8, 4, 4]
  prog_steps_block; prog_ext_call! => _; prog_steps_block; prog_ext_call! => newCkBuf
  rw [show (32#64 : BitVec 64).toNat = 32 from rfl]; simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hckNe, hckBnd⟩ => ?_
  prog_steps_block; prog_branch; wp_erased_enter_l2
  have hkey32 : (keyToBytes32 otr.senderChainKey.key).length = 32 := by simp [keyToBytes32]
  have hkeyPair := leBytes128_pair_of_len32 hkey32
  let k0 := word128OfBytesLE (keyToBytes32 otr.senderChainKey.key) 0
  let k1 := word128OfBytesLE (keyToBytes32 otr.senderChainKey.key) 16
  have hkeySplit : ∀ p : BitVec 64, ptsTo p .full (keyToBytes32 otr.senderChainKey.key) = (ptsTo p .full (leBytes128 k0) ∗ ptsTo (p + 0x10#64) .full (leBytes128 k1)) := fun p => by
    conv => lhs; rw [← hkeyPair]
    rw [AtomSep.ptsTo_split_at (n := 16) (by simp) (by simp), List.take_left' (by simp), List.drop_left' (by simp), show p + BitVec.ofNat 64 16 = p + 0x10#64 by bv_omega]
  have hckSplit : ptsToUninit newCkBuf 32 = (ptsToUninit newCkBuf 16 ∗ ptsToUninit (newCkBuf + 0x10#64) 16) := by
    simpa [show newCkBuf + BitVec.ofNat 64 16 = newCkBuf + 0x10#64 by bv_omega] using AtomSep.ptsToUninit_split newCkBuf 16 16 (by decide)
  rw [hkeySplit (otrPtr + 0x98#64), show (otrPtr + 0x98#64) + 0x10#64 = otrPtr + 0xa8#64 by bv_omega, hckSplit]
  let P176 := KeyPairAt (otrPtr + 0x18#64) .full otr.senderRatchetKey ∗ IdentityKeyAt (otrPtr + 0x58#64) .full otr.localIdentityKey ∗ IdentityKeyAt (otrPtr + 0x78#64) .full otr.remoteIdentityKey ∗ ptsTo (otrPtr + 0x98#64) .full (leBytes128 k0) ∗ ptsTo (otrPtr + 0xa8#64) .full (leBytes128 k1) ∗ ptsToU32 (otrPtr + 0xb8#64) .full otr.senderChainKey.index ∗ ptsToU32 (otrPtr + 0xbc#64) .full otr.previousCounter ∗ ptsToU8 (otrPtr + 0xc0#64) .full otr.sessionVersion ∗ ptsTo (otrPtr + 0xc1#64) .full padOtr
  have h176 : P176 ⊢ |==> ptsToUninit (otrPtr + 0x18#64) 176 := otr_forget_176 otrPtr otr padOtr hpadOtr7 k0 k1
  cases oldSc with
  | none =>
    refine Entails.trans (by sep_perm : _ ⊢ OptProtoChainOwn block (statePtr + 0x90#64) .full none ∗ _) ?_
    dsimp only [OptProtoChainOwn, DefsLayout.vecNoneNicheWord]; simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun scTail => pure_sepConj_elim_left fun ⟨hsc104, hscTail⟩ => ?_
    prog_steps_block; prog_branch; wp_erased_enter_l2; prog_pure_n 9
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.Val.encodeLE]
    have hwand_emp : emp ⊢ (OtrScPrefix statePtr 0#64 1#64 0#64 0#64 1#64 0#64 0#64 8#64 0#64 -∗ OtrScTarget block statePtr (applyOtrChain otr.senderChainKey none)) := by
      refine sepImp_intro ?_; rw [emp_sepConj]; dsimp only [OtrScPrefix, OtrScTarget, applyOtrChain]
      have ha8 : (statePtr + 0xa8#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0xa8#64 : BitVec 64).toNat = 168 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      have hc0 : (statePtr + 0xc0#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0xc0#64 : BitVec 64).toNat = 192 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      have hv1 := pack_vec_u8 block (statePtr + 0x90#64) 1#64 0 [] (by omega) (Nat.zero_le 0) (by decide) (by decide) (by decide)
      have hv2 := pack_vec_u8 block (statePtr + 0xa8#64) 1#64 0 [] ha8 (Nat.zero_le 0) (by decide) (by decide) (by decide)
      have hv3 := pack_vec_mk block (statePtr + 0xc0#64) 8#64 0 [] hc0 (Nat.zero_le 0) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [List.length_nil, ↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd] at hv1 hv2 hv3
      sep_rw [hv1]; sep_rw [hv2]; sep_rw [hv3]; sep_frame
    rw [ptsTo_split_u64_head (bs := scTail) (by omega) (by omega),
        ptsTo_split_u64_head (bs := scTail.drop 8) (by simp [hscTail]) (by simp [hscTail]),
        ptsTo_split_u64_head (bs := (scTail.drop 8).drop 8) (by simp [hscTail]) (by simp [hscTail]),
        ptsTo_split_u64_head (bs := ((scTail.drop 8).drop 8).drop 8) (by simp [hscTail]) (by simp [hscTail]),
        ptsTo_split_u64_head (bs := (((scTail.drop 8).drop 8).drop 8).drop 8) (by simp [hscTail]) (by simp [hscTail]),
        ptsTo_split_u64_head (bs := ((((scTail.drop 8).drop 8).drop 8).drop 8).drop 8) (by simp [hscTail]) (by simp [hscTail]),
        ptsTo_split_u64_head (bs := (((((scTail.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) (by simp [hscTail]) (by simp [hscTail]),
        ptsTo_split_u64_head (bs := ((((((scTail.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) (by simp [hscTail]) (by simp [hscTail]),
        ptsTo_split_u64_head (bs := (((((((scTail.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) (by simp [hscTail]) (by simp [hscTail]),
        ptsTo_split_u64_head (bs := ((((((((scTail.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) (by simp [hscTail]) (by simp [hscTail]),
        ptsTo_split_u64_head (bs := (((((((((scTail.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) (by simp [hscTail]) (by simp [hscTail]),
        ptsTo_split_u32_head (bs := ((((((((((scTail.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) (by simp [hscTail]) (by simp [hscTail])]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop]
    have hb5 := otr_b5_wp (onExit := onExit) (pl := pl) heap block otrPtr statePtr newCkBuf otr oldPq none pa sa tp ab
      0#64 1#64 0#64 0#64 1#64 0#64 0#64 8#64 0#64 (scTail.drop 92) P176 (ptsToUninit (ab 0 + 8#64) 8) (ptsToUninit (ab 0 + 16#64) 8)
      h176 (bupd_intro _) (bupd_intro _) hst344 hckNe hckBnd (by simp [hscTail])
      18446744073709551615#64 (word64OfBytesLE scTail 0) (word64OfBytesLE (scTail.drop 8) 0) (word64OfBytesLE (scTail.drop 16) 0)
      (word64OfBytesLE (scTail.drop 24) 0) (word64OfBytesLE (scTail.drop 32) 0) (word64OfBytesLE (scTail.drop 40) 0)
      (word64OfBytesLE (scTail.drop 48) 0) (word64OfBytesLE (scTail.drop 56) 0) (word64OfBytesLE (scTail.drop 64) 0)
      (word64OfBytesLE (scTail.drop 72) 0) (word64OfBytesLE (scTail.drop 80) 0) (word32OfBytesLE (scTail.drop 88) 0)
    rw [hkeySplit newCkBuf] at hb5; dsimp only [P176, OtrScPrefix, ptsToU32] at hb5
    refine Entails.trans ?_ hb5; sep_rw [hwand_emp]; dsimp only [OtrScPrefix]; sep_frame
  | some ch =>
    refine Entails.trans (by sep_perm : _ ⊢ OptProtoChainOwn block (statePtr + 0x90#64) .full (some ch) ∗ _) ?_
    conv => arg 1; lhs; dsimp only [OptProtoChainOwn, ProtoChainOwn]
    simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    conv => arg 1; lhs; dsimp only [RustVecU8Own]
    simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun c1 => AtomSep.sepExists_elim fun b1 => pure_sepConj_elim_left fun ⟨hb1_24, hle1, hc1_63, hne1, hbnd1⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own block ((statePtr + 0x90#64) + 24#64) .full ch.senderRatchetKeyPrivate ∗ _) ?_
    conv => arg 1; lhs; dsimp only [RustVecU8Own]
    simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun c2 => AtomSep.sepExists_elim fun b2 => pure_sepConj_elim_left fun ⟨hb2_24, hle2, hc2_63, hne2, hbnd2⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ VecProtoMessageKeyOwn block ((statePtr + 0x90#64) + 48#64) .full ch.messageKeys ∗ _) ?_
    conv => arg 1; lhs; dsimp only [VecProtoMessageKeyOwn]
    simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun c3 => AtomSep.sepExists_elim fun b3 => pure_sepConj_elim_left fun ⟨hb3_24, hle3, hc3_63, h104_3, hne3, hal3, hbnd3⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb2_24 hb3_24 ⊢
    prog_steps_block
    have hc1_ne : BitVec.ofNat 64 c1 + 1#64 ≠ 0#64 := by intro h; have h1 := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at h1; omega
    prog_branch; dsimp only [ProofLib.V4.Val.encodeLE]
    let H1 := if c1 = 0 then emp else ptsTo b1 .full ch.senderRatchetKey ∗ ptsToUninit (b1 + BitVec.ofNat 64 ch.senderRatchetKey.length) (c1 - ch.senderRatchetKey.length) ∗ block b1 c1
    let H2 := if c2 = 0 then emp else ptsTo b2 .full ch.senderRatchetKeyPrivate ∗ ptsToUninit (b2 + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (c2 - ch.senderRatchetKeyPrivate.length) ∗ block b2 c2
    let H3 := if c3 = 0 then emp else ProtoMessageKeySliceOwn block b3 .full ch.messageKeys ∗ ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ block b3 (104 * c3)
    have hwand_some : (H1 ∗ H2 ∗ H3) ⊢ (OtrScPrefix statePtr (BitVec.ofNat 64 c1) b1 (BitVec.ofNat 64 ch.senderRatchetKey.length) (BitVec.ofNat 64 c2) b2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (BitVec.ofNat 64 c3) b3 (BitVec.ofNat 64 ch.messageKeys.length) -∗ OtrScTarget block statePtr (applyOtrChain otr.senderChainKey (some ch))) := by
      refine sepImp_intro ?_; dsimp only [OtrScPrefix, OtrScTarget, applyOtrChain]
      have hv1 := pack_vec_u8 block (statePtr + 0x90#64) b1 c1 ch.senderRatchetKey hb1_24 hle1 hc1_63 hne1 hbnd1
      have hv2 := pack_vec_u8 block (statePtr + 0xa8#64) b2 c2 ch.senderRatchetKeyPrivate hb2_24 hle2 hc2_63 hne2 hbnd2
      have hv3 := pack_vec_mk block (statePtr + 0xc0#64) b3 c3 ch.messageKeys hb3_24 hle3 hc3_63 h104_3 hne3 hal3 hbnd3
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hv2 hv3; dsimp only [H1, H2, H3]
      sep_rw [hv1]; sep_rw [hv2]; sep_rw [hv3]; sep_frame
    have hb2 := otr_b2_wp (onExit := onExit) (pl := pl) heap block otrPtr statePtr newCkBuf otr oldPq ch pa sa tp ab
      (BitVec.ofNat 64 c1) b1 (BitVec.ofNat 64 ch.senderRatchetKey.length) (BitVec.ofNat 64 c2) b2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
      (BitVec.ofNat 64 c3) b3 (BitVec.ofNat 64 ch.messageKeys.length) P176 h176 hst344 hckNe hckBnd
    rw [hkeySplit newCkBuf] at hb2; dsimp only [P176, ptsToU32] at hb2; dsimp only [H1, H2, H3] at hwand_some
    refine Entails.trans ?_ hb2; conv => arg 1; simp only [↓reduceIte]
    sep_rw [hwand_some]; dsimp only [OtrScPrefix]; sep_frame

private def otrFieldSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (otrPtr statePtr : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8))) (oldPq : List (BitVec 8)) (oldSc : Option ProtoChainData) (pa sa an fn : Nat) : AbiSpec :=
  { stackNeed := 128 + max an fn
    pre := fun rb => ⌜rb.x0 = otrPtr ∧ rb.x1 = statePtr ∧ statePtr.toNat + 344 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ pa ∧ mallocSlotsCost 32 ≤ sa⌝ ∗ OutgoingTripleRatchetOwn block otrPtr .full otr ∗ RustVecU8Own block (statePtr + 0x78#64) .full oldPq ∗ OptProtoChainOwn block (statePtr + 0x90#64) .full oldSc ∗ heap pa sa
    post := fun _ _ => ptsToUninit otrPtr 200 ∗ RustVecU8Own block (statePtr + 0x78#64) .full otr.pqrState ∗ OptProtoChainOwn block (statePtr + 0x90#64) .full (some (applyOtrChain otr.senderChainKey oldSc)) ∗ heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) }

private theorem otr_field_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (otrPtr statePtr : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (oldPq : List (BitVec 8)) (oldSc : Option ProtoChainData) (pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolRatchetCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr otrApplyToSessionStateAtom.id) ctx (otrFieldSpec m.Heap m.Block otrPtr statePtr otr oldPq oldSc pa sa m.mallocStackNeed m.freeStackNeed) := by
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    ⌜xs = [otrPtr, statePtr] ∧ statePtr.toNat + 344 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ pa ∧ mallocSlotsCost 32 ≤ sa⌝ ∗
    OutgoingTripleRatchetOwn m.Block otrPtr .full otr ∗ RustVecU8Own m.Block (statePtr + 0x78#64) .full oldPq ∗ OptProtoChainOwn m.Block (statePtr + 0x90#64) .full oldSc ∗ m.Heap pa sa
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    ptsToUninit otrPtr 200 ∗ RustVecU8Own m.Block (statePtr + 0x78#64) .full otr.pqrState ∗ OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (some (applyOtrChain otr.senderChainKey oldSc)) ∗ m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 3) (ccId := 0) (nArgs := 2) (nRets := 0)
    (otrProg_linked m pa sa hpl hctx hrt hm) rfl (Nat.le_refl _) preFn postFn ?_ (fun _ _ => Entails.rfl) ?_
  · intro rb; dsimp only [otrFieldSpec, preFn, aapcs64GprVals]
    exact pure_sepConj_elim_left fun ⟨hx0, hx1, hbnd, hpa, hsa⟩ => AtomSep.pure_sepConj_intro_left ⟨by simp [hx0, hx1], hbnd, hpa, hsa⟩ Entails.rfl
  · intro xs _
    refine Entails.trans (by sep_cancel : (ctx ∗ preFn xs) ⊢ preFn xs) ?_
    dsimp only [preFn, postFn]
    refine pure_sepConj_elim_left fun ⟨hxs, hbnd, hpa, hsa⟩ => ?_
    subst hxs; dsimp only [List.map]
    exact Entails.trans (AtomSep.pure_sepConj_intro_left ⟨hbnd, hpa, hsa⟩ Entails.rfl) (otr_field_wp m.Heap m.Block otrPtr statePtr otr oldPq oldSc pa sa 0#64)

theorem otr_apply_to_session_state_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (otrPtr statePtr : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolRatchetCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr otrApplyToSessionStateAtom.id) ctx (otrApplyToSessionStateSpec m.Heap m.Block otrPtr statePtr otr sd physAvail slotsAvail m.mallocStackNeed m.freeStackNeed) := by
  let R := SessionCoreFrame m.Block statePtr sd ∗ OptPendingPreKeyOwn m.Block (statePtr + 0xf8#64) .full sd.pendingPreKey ∗ OptPendingKyberOwn m.Block (statePtr + 0x128#64) .full sd.pendingKyberPreKey
  refine AbiCallOk.conseq (spec := (otrFieldSpec m.Heap m.Block otrPtr statePtr otr sd.pqRatchetState sd.senderChain physAvail slotsAvail m.mallocStackNeed m.freeStackNeed).frame R) (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_) ((otr_field_ok m otrPtr statePtr otr sd.pqRatchetState sd.senderChain physAvail slotsAvail hpl hctx hrt hm).frame R)
  · dsimp only [otrApplyToSessionStateSpec, otrFieldSpec, AbiSpec.frame, SessionStructureOwn, R, SessionCoreFrame]
    simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hx0, hx1, hpa, hsa⟩ => ?_
    have hp : ∀ Q, (OutgoingTripleRatchetOwn m.Block otrPtr .full otr ∗ ⌜statePtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ Q) = (⌜statePtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ OutgoingTripleRatchetOwn m.Block otrPtr .full otr ∗ Q) := fun _ => by sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun hbnd => ?_
    refine AtomSep.pure_sepConj_intro_left ⟨hx0, hx1, hbnd, hpa, hsa⟩ ?_
    refine Entails.trans (AtomSep.pure_sepConj_intro_left hbnd Entails.rfl) ?_; sep_frame
  · dsimp only [otrApplyToSessionStateSpec, otrFieldSpec, AbiSpec.frame, SessionStructureOwn, applyOtrProto, R, SessionCoreFrame]; sep_frame

theorem otr_apply_to_session_state_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (otrPtr statePtr : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolRatchetCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr otrApplyToSessionStateSym) ctx (otrApplyToSessionStateSpec m.Heap m.Block otrPtr statePtr otr sd physAvail slotsAvail m.mallocStackNeed m.freeStackNeed) := by
  unfold otrApplyToSessionStateSym; rw [hpl.sym_03]; exact otr_apply_to_session_state_atom_ok m otrPtr statePtr otr sd physAvail slotsAvail hpl hctx hrt hm

end LibsignalBinary.Proofs.Protocol.SessionMutators
