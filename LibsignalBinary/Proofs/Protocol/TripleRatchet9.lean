/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet7 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.SessionBuild3
import LibsignalBinary.Proofs.Protocol.TripleRatchet9a
import LibsignalBinary.Proofs.Protocol.TripleRatchet9b

/-!
# `OutgoingTripleRatchet::from_session_state` Entry & Top-Level Contracts (`Protocol.TripleRatchet9`, `P118`)

Completes `0-sorry` verification of `P118` (`OutgoingTripleRatchet::from_session_state`,
`0x263f50`, `hpl.sym_02`) across entry validation (`+0x000 .. +0x0a0`) and top-level `AbiCallOk`
contracts (`otr_from_session_state_of_exact_remote_ik_atom_ok`, `otr_from_session_state_atom_ok`,
`otr_from_session_state_sym_ok`, and `otr_from_session_state_of_remote_ik_spec_sym_ok`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet9

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac CalleeSavedPreserved SepProp
  SepPersistent Entails Reaches emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add sepExists_intro emp_sepConj)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym ProtocolPlacementCore
  ProtocolCoreCtx ProtocolAllocDropCtx ProtocolSessionCtx ProtocolRatchetPqxdhCtx
  ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainOwn
  OptProtoChainOwn ProtoSessionData SessionStructureOwn PublicKeyAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey RemoteIkResultOwn
  sessionStateRemoteIkSpec)
open LibsignalBinary.Proofs.Protocol.CoreCurve (curveKeyPairDecode CurvePubKeyResultOwn
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
  public_key_deserialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_forget_ptsTo
  reaches_mat_uninit reaches_merge_uninit ofNat64_add_one_ne_zero
  SimdCsEq simdCsEq_refl simdCsEq_v8_15 simdCsEq_step)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (list_len8_expand list_len32_expand
  zext64_trunc8 trunc32_zext64 le32_w32 le64_w64 w64_off8
  deser_cases vec_slice_borrow)
open LibsignalBinary.Proofs.Protocol.SessionBuild3 (session_state_remote_ik_exact_sym_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (otrFromSessionStateAtom
  otrFromSessionStateSym)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (protoSenderChainDecode
  RemoteIkExactResultOwn sessionStateRemoteIkExactSpec
  otrExtract otrSessionAfter otrFromPhysNeed otrFromSlotsNeed otrFromStackNeed
  otrFromSessionStateSpec cst16_off120_extract OtrSavedStack
  reaches_forget_ptsTo_merge otr_err_tail_19c)
open LibsignalBinary.Proofs.Protocol.TripleRatchet7 (sessionStateRemoteIkSym)
open LibsignalBinary.Proofs.Protocol.TripleRatchet9a (OtrSessRest session_otr_open
  session_otr_close otr_sr_deser_err_044)
open LibsignalBinary.Proofs.Protocol.TripleRatchet9b (otr_sk_ok_0a0)
open LibsignalBinary.Generated.Protocol (cst16_off120Atom cst16_off120AtomId)

attribute [local simp]
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30

local macro "merge_uninit_at" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_merge_uninit $p $m $n (by decide)
      (by rw [show $p + BitVec.ofNat 64 $m = $p2 by bv_omega]; sep_frame; exact Entails.rfl) ?_)

local macro "forget_ptsTo_merge" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_forget_ptsTo_merge $p $p2 $m $n (by bv_omega) (by decide) ?_
      (by sep_frame; exact Entails.rfl) ?_ <;> [simp; skip])

set_option maxHeartbeats 360000 in
/-- Entry `+0x000 .. +0x0a0` & full `AbiCallOk` parameterized by exact `remote_identity_key`. -/
theorem otr_from_session_state_of_exact_remote_ik_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (otrSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : otrFromPhysNeed ≤ physNeed := by omega)
    (hslots : otrFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : otrFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr otrFromSessionStateAtom.id) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have _ := hphys; have _ := hslots
  have hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hcst120 : ctx ⊢ ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (cst16_off120_extract pl))
  have hv040 := hpl.no_veneers otrFromSessionStateAtom.id 0x40
  intro rb0 reqStack hsp_al hstack_req
  have hstack_need : otrFromStackNeed m ≤ reqStack := Nat.le_trans hstack hstack_req
  have hstack176 : 384 + 176 ≤ reqStack := by unfold otrFromStackNeed at hstack_need; omega
  have _ : 384 ≤ reqStack := by omega
  dsimp only [otrFromSessionStateSpec]
  sym_open_inv as ⟨hx8, hx0, hsret_al, hsret200, _hpn, _hsln⟩
  subst hx8 hx0
  sep_rw [session_otr_open m.Block rb0.x0 sd]
  sym_open_inv as ⟨hsd344⟩
  sym_stack_alloc 384
  have hsp_bound : 384 ≤ rb0.sp.toNat := ‹384 ≤ rb0.sp.toNat›
  stack_frame split (rb0.sp - 384#64) [288, 16, 16, 16, 16, 16, 16]
  cases hsc_eq : sd.senderChain with
  | none =>
    have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by
      simp [otrExtract, hsc_eq]
    have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, hsc_eq]
    rw [hextr, hafter]
    conv => arg 3; dsimp only [OptProtoChainOwn, ptsToU64]
    sym_open_inv as ⟨tail96, hsc104, htail96⟩
    sym_steps to 0x2c
    sym_branch heq_sc
    sym_steps to 0x19c
    have hrep_sc :
        (ptsTo (rb0.x0 + 0x90#64) .full (leBytes64 vecNoneNicheWord) ∗
          ptsTo (rb0.x0 + 0x90#64 + 8#64) .full tail96) ⊢
        OptProtoChainOwn m.Block (rb0.x0 + 0x90#64) .full sd.senderChain := by
      rw [hsc_eq]; dsimp only [OptProtoChainOwn, ptsToU64]
      refine Entails.trans ?_ (sepExists_intro _ tail96)
      rw [pure_eq_emp ⟨hsc104, htail96⟩, emp_sepConj]; sep_frame
    sep_rw [hrep_sc]
    sep_rw [session_otr_close m.Block rb0.x0 sd sd.pqRatchetState hsd344]
    have hsaved :
        (ptsTo (rb0.sp - 384#64 + 288#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 384#64 + 304#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
          ptsTo (rb0.sp - 384#64 + 320#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
          ptsTo (rb0.sp - 384#64 + 336#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
          ptsTo (rb0.sp - 384#64 + 352#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
          ptsTo (rb0.sp - 384#64 + 368#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
        OtrSavedStack (rb0.sp - 384#64) rb0 := Entails.rfl
    sep_rw [hsaved]
    sym_bind_regs r19c
    exact Reaches.mono_pre (by sep_frame)
      (otr_err_tail_19c m sd .missingSenderChain reqStack physAvail slotsAvail physNeed slotsNeed
        rb0 r19c hcode hcst120 hsret_al hsret200 hsp_al hsp_bound
        (by unfold otrFromStackNeed at hstack_need; omega) rfl rfl (simdCsEq_refl rb0))
  | some ch =>
    conv in (OptProtoChainOwn m.Block (rb0.x0 + 0x90#64) .full _) =>
      dsimp only [OptProtoChainOwn, ProtoChainOwn]
    sym_open_inv as ⟨hsc104⟩
    conv in (RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full _) => dsimp only [RustVecU8Own]
    sym_open_inv as ⟨capSr, bufSr, hsrHdr24, hsrLe, hsr63, hsrNe, hsrBnd⟩
    conv in (RustVecU8Own m.Block ((rb0.x0 + 0x90#64) + 24#64) .full _) => dsimp only [RustVecU8Own]
    sym_open_inv as ⟨capSk, bufSk, hskHdr24, hskLe, hsk63, hskNe, hskBnd⟩
    obtain ⟨hbufSr_eq, hbufSr_bnd⟩ := vec_slice_borrow (block := m.Block) (dq := .full) hsrLe hsrBnd
    simp only [↓reduceIte] at hbufSr_eq
    conv => arg 3; simp only [↓reduceIte]; rw [hbufSr_eq]
    rw [show (rb0.x0 + 0x90#64) + 8#64 = rb0.x0 + 0x98#64 by bv_omega,
        show (rb0.x0 + 0x90#64) + 16#64 = rb0.x0 + 0xa0#64 by bv_omega,
        show (rb0.x0 + 0x90#64) + 24#64 = rb0.x0 + 0xa8#64 by bv_omega,
        show (rb0.x0 + 0x90#64) + 48#64 = rb0.x0 + 0xc0#64 by bv_omega,
        show (rb0.x0 + 0x90#64) + 72#64 = rb0.x0 + 0xd8#64 by bv_omega,
        show (rb0.x0 + 0xa8#64) + 16#64 = rb0.x0 + 0xb8#64 by bv_omega]
    conv => arg 3; dsimp only [ptsToU64]
    sym_steps to 0x2c
    sym_branch heq_sc
    · exfalso
      rw [ofNat64_add_one_ne_zero hsr63] at heq_sc
      cases heq_sc
    · have hsaved :
          (ptsTo (rb0.sp - 384#64 + 288#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 384#64 + 304#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
            ptsTo (rb0.sp - 384#64 + 320#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
            ptsTo (rb0.sp - 384#64 + 336#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
            ptsTo (rb0.sp - 384#64 + 352#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
            ptsTo (rb0.sp - 384#64 + 368#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
          OtrSavedStack (rb0.sp - 384#64) rb0 := Entails.rfl
      sep_rw [hsaved]
      have hsplit288 : ptsToUninit (rb0.sp - 384#64) 288 =
          (ptsToUninit (rb0.sp - 384#64) 232 ∗
            ptsToUninit (rb0.sp - 384#64 + 0xe8#64) 40 ∗
            ptsToUninit (rb0.sp - 384#64 + 0x110#64) 16) := by
        rw [ptsToUninit_add (addr := rb0.sp - 384#64) (m := 232) (n := 56) (by decide),
            ptsToUninit_add (addr := rb0.sp - 384#64 + 232#64) (m := 40) (n := 16) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hsplit288]
      sym_steps to 0x40
      have hsub38 : rb0.sp - 384#64 + 0x120#64 - 0x38#64 = rb0.sp - 384#64 + 0xe8#64 := by bv_omega
      rw [hsub38]
      have hsret40 : (rb0.sp - 384#64 + 0xe8#64).toNat + 40 ≤ 2 ^ 64 := by bv_omega
      have hlenSr63 : ch.senderRatchetKey.length < 2 ^ 63 := by omega
      sym_bind_regs rPreDes
      have hsPreDes : SimdCsEq rb0 rPreDes := simdCsEq_refl rb0
      sym_call (public_key_deserialize_sym_ok (rb0.sp - 384#64 + 0xe8#64) bufSr .full
        ch.senderRatchetKey hpl hcore hlog hlog_align hlog_bnd)
      have hcs_des := ‹CalleeSavedPreserved _ _›
      have hsimd_des := simdCsEq_step hsPreDes hcs_des
      have hrep_sr_vec :
          (ptsTo (rb0.x0 + 0x90#64) .full (leBytes64 (BitVec.ofNat 64 capSr)) ∗
            ptsTo (rb0.x0 + 0x98#64) .full (leBytes64 bufSr) ∗
            ptsTo (rb0.x0 + 0xa0#64) .full (leBytes64 (BitVec.ofNat 64 ch.senderRatchetKey.length)) ∗
            ptsTo bufSr .full ch.senderRatchetKey ∗
            (if capSr = 0 then emp
             else ptsToUninit (bufSr + BitVec.ofNat 64 ch.senderRatchetKey.length)
               (capSr - ch.senderRatchetKey.length) ∗ m.Block bufSr capSr)) ⊢
          RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full ch.senderRatchetKey := by
        dsimp only [RustVecU8Own, ptsToU64]
        refine Entails.trans ?_ (sepExists_intro _ capSr)
        refine Entails.trans ?_ (sepExists_intro _ bufSr)
        simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
        rw [pure_eq_emp ⟨hsrHdr24, hsrLe, hsr63, hsrNe, hsrBnd⟩, emp_sepConj, hbufSr_eq]
        sep_frame
      sep_rw [hrep_sr_vec]
      have hrep_sk_vec_err :
          (ptsTo (rb0.x0 + 0xa8#64) .full (leBytes64 (BitVec.ofNat 64 capSk)) ∗
            ptsTo (rb0.x0 + 0xa8#64 + 8#64) .full (leBytes64 bufSk) ∗
            ptsTo (rb0.x0 + 0xb8#64) .full (leBytes64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)) ∗
            (if capSk = 0 then emp
             else ptsTo bufSk .full ch.senderRatchetKeyPrivate ∗
               (ptsToUninit (bufSk + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
                  (capSk - ch.senderRatchetKeyPrivate.length) ∗ m.Block bufSk capSk))) ⊢
          RustVecU8Own m.Block (rb0.x0 + 0xa8#64) .full ch.senderRatchetKeyPrivate := by
        dsimp only [RustVecU8Own, ptsToU64]
        refine Entails.trans ?_ (sepExists_intro _ capSk)
        refine Entails.trans ?_ (sepExists_intro _ bufSk)
        simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
        rw [pure_eq_emp ⟨by bv_omega, hskLe, hsk63, hskNe, hskBnd⟩, emp_sepConj]
        sep_frame
      have hrep_sess_err :
          (RustVecU8Own m.Block (rb0.x0 + 0x78#64) .full sd.pqRatchetState ∗
            RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full ch.senderRatchetKey ∗
            RustVecU8Own m.Block (rb0.x0 + 0xa8#64) .full ch.senderRatchetKeyPrivate ∗
            VecProtoMessageKeyOwn m.Block (rb0.x0 + 0xc0#64) .full ch.messageKeys ∗
            OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full ch.chainKey ∗
            ptsToU32 (rb0.x0 + 0x148#64) .full sd.sessionVersion ∗
            OtrSessRest m.Block rb0.x0 sd) ⊢
          SessionStructureOwn m.Block rb0.x0 .full sd := by
        refine Entails.trans ?_ (session_otr_close m.Block rb0.x0 sd sd.pqRatchetState hsd344)
        rw [hsc_eq]; dsimp only [OptProtoChainOwn, ProtoChainOwn]
        rw [pure_eq_emp hsc104, emp_sepConj]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
      rcases deser_cases ch.senderRatchetKey with ⟨srPk, hdes⟩ | hdes | ⟨t, hdes⟩ | ⟨n, hdes⟩
      · -- `.ok srPk`
        rw [hdes]; conv => arg 3; dsimp only [CurvePubKeyResultOwn, PublicKeyAt, ptsToU8]
        sym_open_inv as ⟨pad7_sr, _, hpad7_sr, _⟩
        rcases list_len32_expand srPk.bytes.toList_length with
          ⟨sr0, sr1, sr2, sr3, sr4, sr5, sr6, sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14, sr15,
           sr16, sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31, hsr_eq⟩
        rw [hsr_eq]
        have hsplit232 : ptsToUninit (rb0.sp - 384#64) 232 =
            (ptsToUninit (rb0.sp - 384#64) 152 ∗
              ptsToUninit (rb0.sp - 384#64 + 0x98#64) 8 ∗
              ptsToUninit (rb0.sp - 384#64 + 0xa0#64) 32 ∗
              ptsToUninit (rb0.sp - 384#64 + 0xc0#64) 8 ∗
              ptsToUninit (rb0.sp - 384#64 + 0xc8#64) 1 ∗
              ptsToUninit (rb0.sp - 384#64 + 0xc9#64) 31) := by
          rw [ptsToUninit_add (addr := rb0.sp - 384#64) (m := 152) (n := 80) (by decide),
              ptsToUninit_add (addr := rb0.sp - 384#64 + 152#64) (m := 8) (n := 72) (by decide),
              ptsToUninit_add (addr := rb0.sp - 384#64 + 152#64 + 8#64) (m := 32) (n := 40) (by decide),
              ptsToUninit_add (addr := rb0.sp - 384#64 + 152#64 + 8#64 + 32#64) (m := 8) (n := 32) (by decide),
              ptsToUninit_add (addr := rb0.sp - 384#64 + 152#64 + 8#64 + 32#64 + 8#64) (m := 1) (n := 31) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [hsplit232]
        refine reaches_mat_uninit (rb0.sp - 384#64 + 0x98#64) 8
          (by sep_frame; exact Entails.rfl) fun u98 hu98 => ?_
        rcases list_len8_expand hu98 with ⟨u0, u1, u2, u3, u4, u5, u6, pad9f, rfl⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sym_steps to 0x8c
        conv in (ptsTo (rb0.sp - 384#64 + 0x98#64) .full _) =>
          arg 3
          (conv => arg 3; dsimp only [Carbon.Pure.readSlice, List.drop, List.take]; simp only [trunc32_zext64, le32_w32])
          dsimp only [Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
            List.drop, List.take, List.cons_append, List.nil_append]
        sym_steps to 0x9c
        conv in (ptsTo (rb0.sp - 384#64 + 0x98#64) .full _) =>
          arg 3
          (conv => arg 3; dsimp only [Carbon.Pure.readSlice, List.drop, List.take]; simp only [trunc32_zext64, le32_w32])
          dsimp only [Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
            List.drop, List.take, List.cons_append, List.nil_append]
        dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
        simp only [zext64_trunc8, le64_w64, w64_off8]
        sep_rw [hrep_sk_vec_err]
        refine reaches_forget_ptsTo (rb0.sp - 384#64 + 0x109#64) 7
          (by sep_frame; exact Entails.rfl) hpad7_sr ?_
        refine reaches_forget_ptsTo (rb0.sp - 384#64 + 0xe9#64) 32
          (by sep_frame; exact Entails.rfl) rfl ?_
        refine reaches_forget_ptsTo (rb0.sp - 384#64 + 0xe8#64) 1
          (by sep_frame; exact Entails.rfl) rfl ?_
        merge_uninit_at (rb0.sp - 384#64 + 0x109#64) (rb0.sp - 384#64 + 0x110#64) 7 16
        merge_uninit_at (rb0.sp - 384#64 + 0xe9#64) (rb0.sp - 384#64 + 0x109#64) 32 23
        merge_uninit_at (rb0.sp - 384#64 + 0xe8#64) (rb0.sp - 384#64 + 0xe9#64) 1 55
        merge_uninit_at (rb0.sp - 384#64 + 0xc9#64) (rb0.sp - 384#64 + 0xe8#64) 31 56
        by_cases hsk32 : ch.senderRatchetKeyPrivate.length = 32
        · sym_branch hne_sk
          · exfalso; rw [hsk32] at hne_sk; exact absurd hne_sk (by decide)
          · have h98_eq : [sr0, sr1, sr2, sr3, sr4, sr5, sr6, pad9f] =
                ((srPk.bytes.toList.take 7) ++ [pad9f]) := by rw [hsr_eq]; rfl
            have hc0_eq : [sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30] =
                (srPk.bytes.toList.drop 23 |>.take 8) := by rw [hsr_eq]; rfl
            have hc8_eq : [sr31] = (srPk.bytes.toList.drop 31 |>.take 1) := by rw [hsr_eq]; rfl
            rw [h98_eq, hc0_eq, hc8_eq]
            sym_bind_regs r0a0
            exact Reaches.mono_pre (by sep_frame)
              (otr_sk_ok_0a0 m sd ch srPk pad9f
                reqStack physAvail slotsAvail physNeed slotsNeed rb0 r0a0
                hpl hcode hcore hdrop hlog hcst120 hrt hm hRemoteIk
                hlog_align hlog_bnd hsret_al hsret200 hsd344 hsc_eq hdes hsk32
                hsp_al hsp_bound hstack_need
                rfl rfl rfl rfl
                (by dsimp only [r0a0]; rw [hsr_eq]; rfl)
                (by dsimp only [r0a0]; rw [hsr_eq]; rfl)
                (simdCsEq_v8_15 hsimd_des))
        · have hnone_dec : sd.senderChain.bind protoSenderChainDecode = none := by
            simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes, hsk32]
          have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by
            simp [otrExtract, hnone_dec]
          have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, hnone_dec]
          rw [hextr, hafter]
          sym_branch hne_sk
          · sym_steps to 0x19c
            sep_rw [hrep_sess_err]
            forget_ptsTo_merge (rb0.sp - 384#64 + 0xc8#64) (rb0.sp - 384#64 + 0xc9#64) 1 87
            forget_ptsTo_merge (rb0.sp - 384#64 + 0xc0#64) (rb0.sp - 384#64 + 0xc8#64) 8 88
            merge_uninit_at (rb0.sp - 384#64 + 0xa0#64) (rb0.sp - 384#64 + 0xc0#64) 32 96
            forget_ptsTo_merge (rb0.sp - 384#64 + 0x98#64) (rb0.sp - 384#64 + 0xa0#64) 8 128
            refine reaches_merge_uninit (rb0.sp - 384#64) 152 136 (by decide)
              (by sep_frame; exact Entails.rfl) ?_
            sym_bind_regs r19c
            exact Reaches.mono_pre (by sep_frame)
              (otr_err_tail_19c m sd .missingSenderChain reqStack physAvail slotsAvail physNeed slotsNeed
                rb0 r19c hcode hcst120 hsret_al hsret200 hsp_al hsp_bound
                (by unfold otrFromStackNeed at hstack_need; omega) rfl rfl (simdCsEq_v8_15 hsimd_des))
          · exfalso
            apply hsk32
            simp only [bne_eq_false_iff_eq] at hne_sk
            have ht := congrArg BitVec.toNat hne_sk
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ch.senderRatchetKeyPrivate.length < 2 ^ 64)] at ht
            exact ht
      · -- `.error .noKeyTypeIdentifier`
        have hnone_dec : sd.senderChain.bind protoSenderChainDecode = none := by
          simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes]
        rw [show otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) by simp [otrExtract, hnone_dec],
            show otrSessionAfter sd = sd by simp [otrSessionAfter, hnone_dec], hdes]
        conv => arg 3; dsimp only [CurvePubKeyResultOwn, ptsToU64]
        sym_open_inv as ⟨pad7, tail24, _, hpad7, htail24⟩
        sep_rw [hrep_sk_vec_err]; sep_rw [hrep_sess_err]
        refine reaches_forget_ptsTo (rb0.sp - 384#64 + 0xe8#64 + 16#64) 24 (by sep_frame; exact Entails.rfl) htail24 ?_
        refine reaches_forget_ptsTo (rb0.sp - 384#64 + 0xe8#64 + 8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
        refine reaches_forget_ptsTo (rb0.sp - 384#64 + 0xe8#64 + 1#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
        merge_uninit_at (rb0.sp - 384#64 + 0xe8#64 + 16#64) (rb0.sp - 384#64 + 0x110#64) 24 16
        merge_uninit_at (rb0.sp - 384#64 + 0xe8#64 + 8#64) (rb0.sp - 384#64 + 0xe8#64 + 16#64) 8 40
        merge_uninit_at (rb0.sp - 384#64 + 0xe8#64 + 1#64) (rb0.sp - 384#64 + 0xe8#64 + 8#64) 7 48
        rw [show (rb0.sp - 384#64 + 0xe8#64) + 1#64 = rb0.sp - 384#64 + 0xe9#64 by bv_omega]
        sym_bind_regs rErr
        exact Reaches.mono_pre (by sep_frame)
          (otr_sr_deser_err_044 m sd reqStack physAvail slotsAvail physNeed slotsNeed rb0 rErr
            hcode hcst120 hsret_al hsret200 hsp_al hsp_bound
            (by unfold otrFromStackNeed at hstack_need; omega)
            rfl rfl rfl (simdCsEq_v8_15 hsimd_des))
      · -- `.error (.badKeyType t)`
        have hnone_dec : sd.senderChain.bind protoSenderChainDecode = none := by
          simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes]
        rw [show otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) by simp [otrExtract, hnone_dec],
            show otrSessionAfter sd = sd by simp [otrSessionAfter, hnone_dec], hdes]
        conv => arg 3; dsimp only [CurvePubKeyResultOwn]
        sym_open_inv as ⟨pad7, tail30, _, hpad7, htail30⟩
        sep_rw [hrep_sk_vec_err]; sep_rw [hrep_sess_err]
        refine reaches_forget_ptsTo (rb0.sp - 384#64 + 0xe8#64 + 10#64) 30 (by sep_frame; exact Entails.rfl) htail30 ?_
        refine reaches_forget_ptsTo (rb0.sp - 384#64 + 0xe8#64 + 8#64) 2 (by sep_frame; exact Entails.rfl) rfl ?_
        refine reaches_forget_ptsTo (rb0.sp - 384#64 + 0xe8#64 + 1#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
        merge_uninit_at (rb0.sp - 384#64 + 0xe8#64 + 10#64) (rb0.sp - 384#64 + 0x110#64) 30 16
        merge_uninit_at (rb0.sp - 384#64 + 0xe8#64 + 8#64) (rb0.sp - 384#64 + 0xe8#64 + 10#64) 2 46
        merge_uninit_at (rb0.sp - 384#64 + 0xe8#64 + 1#64) (rb0.sp - 384#64 + 0xe8#64 + 8#64) 7 48
        rw [show (rb0.sp - 384#64 + 0xe8#64) + 1#64 = rb0.sp - 384#64 + 0xe9#64 by bv_omega]
        sym_bind_regs rErr
        exact Reaches.mono_pre (by sep_frame)
          (otr_sr_deser_err_044 m sd reqStack physAvail slotsAvail physNeed slotsNeed rb0 rErr
            hcode hcst120 hsret_al hsret200 hsp_al hsp_bound
            (by unfold otrFromStackNeed at hstack_need; omega)
            rfl rfl rfl (simdCsEq_v8_15 hsimd_des))
      · -- `.error (.badKeyLength n)`
        have hnone_dec : sd.senderChain.bind protoSenderChainDecode = none := by
          simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes]
        rw [show otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) by simp [otrExtract, hnone_dec],
            show otrSessionAfter sd = sd by simp [otrSessionAfter, hnone_dec], hdes]
        conv => arg 3; dsimp only [CurvePubKeyResultOwn, ptsToU64]
        sym_open_inv as ⟨pad7, tail16, _, hpad7, htail16⟩
        sep_rw [hrep_sk_vec_err]; sep_rw [hrep_sess_err]
        refine reaches_forget_ptsTo (rb0.sp - 384#64 + 0xe8#64 + 24#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
        refine reaches_forget_ptsTo (rb0.sp - 384#64 + 0xe8#64 + 16#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
        refine reaches_forget_ptsTo (rb0.sp - 384#64 + 0xe8#64 + 8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
        refine reaches_forget_ptsTo (rb0.sp - 384#64 + 0xe8#64 + 1#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
        merge_uninit_at (rb0.sp - 384#64 + 0xe8#64 + 24#64) (rb0.sp - 384#64 + 0x110#64) 16 16
        merge_uninit_at (rb0.sp - 384#64 + 0xe8#64 + 16#64) (rb0.sp - 384#64 + 0xe8#64 + 24#64) 8 32
        merge_uninit_at (rb0.sp - 384#64 + 0xe8#64 + 8#64) (rb0.sp - 384#64 + 0xe8#64 + 16#64) 8 40
        merge_uninit_at (rb0.sp - 384#64 + 0xe8#64 + 1#64) (rb0.sp - 384#64 + 0xe8#64 + 8#64) 7 48
        rw [show (rb0.sp - 384#64 + 0xe8#64) + 1#64 = rb0.sp - 384#64 + 0xe9#64 by bv_omega]
        sym_bind_regs rErr
        exact Reaches.mono_pre (by sep_frame)
          (otr_sr_deser_err_044 m sd reqStack physAvail slotsAvail physNeed slotsNeed rb0 rErr
            hcode hcst120 hsret_al hsret200 hsp_al hsp_bound
            (by unfold otrFromStackNeed at hstack_need; omega)
            rfl rfl rfl (simdCsEq_v8_15 hsimd_des))

/-- Self-contained `AbiCallOk` for `P118` (`otrFromSessionStateAtom`) discharging
`SessionState::remote_identity_key` via `Protocol.SessionBuild3`. -/
theorem otr_from_session_state_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : otrFromPhysNeed ≤ physNeed := by omega)
    (hslots : otrFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : otrFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr otrFromSessionStateAtom.id) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  otr_from_session_state_of_exact_remote_ik_atom_ok m sretPtr statePtr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl hcore hrat hdrop hro hlog hrt hm
    (fun remSret => session_state_remote_ik_exact_sym_ok m.Block remSret statePtr .full
      (otrSessionAfter sd) 176 hpl hcore hsess hdrop hlog (by omega) hlog_align hlog_bnd)
    hlog_align hlog_bnd hphys hslots hstack

/-- Symbol-level `AbiCallOk` for `P118` (`otrFromSessionStateSym`, `hpl.sym_02`). -/
theorem otr_from_session_state_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : otrFromPhysNeed ≤ physNeed := by omega)
    (hslots : otrFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : otrFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr otrFromSessionStateSym) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr otrFromSessionStateSym = _ from hpl.sym_02]
  exact otr_from_session_state_atom_ok m sretPtr statePtr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed
    hpl hcore hsess hrat hdrop hro hlog hrt hm hlog_align hlog_bnd hphys hslots hstack

/-- Lifts `DefsSpecsHkdf.sessionStateRemoteIkSpec` (when `sd.remoteIdentityPublic` is valid or
empty) to `otrFromSessionStateSpec` without requiring `ProtocolSessionCtx`. -/
theorem otr_from_session_state_of_remote_ik_spec_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hok : sd.remoteIdentityPublic.isEmpty = true ∨
      ∃ ik, decodeIdentityKey sd.remoteIdentityPublic = .ok ik)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIkSpec : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkSpec m.Block remSret statePtr .full (otrSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : otrFromPhysNeed ≤ physNeed := by omega)
    (hslots : otrFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : otrFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr otrFromSessionStateSym) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr otrFromSessionStateSym = _ from hpl.sym_02]
  have hrem_eq : (otrSessionAfter sd).remoteIdentityPublic = sd.remoteIdentityPublic := by
    rcases TripleRatchet4.otr_session_after_eq sd with h | h <;> rw [h]
  refine otr_from_session_state_of_exact_remote_ik_atom_ok m sretPtr statePtr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl hcore hrat hdrop hro hlog hrt hm
    (fun remSret rb cap hsp hcap => ?_) hlog_align hlog_bnd hphys hslots hstack
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hRemoteIkSpec remSret rb cap hsp hcap))
  · dsimp only [sessionStateRemoteIkSpec, sessionStateRemoteIkExactSpec]
    sep_cancel; rcases ‹_ ∧ _› with ⟨h1, h2, _, h4, h5⟩; exact ⟨h1, h2, h4, h5⟩
  · intro pc'; dsimp only [sessionStateRemoteIkSpec, sessionStateRemoteIkExactSpec]
    rw [hrem_eq]
    rcases hok with hemp | ⟨ik, hik⟩
    · simp only [hemp, ↓reduceIte]; dsimp only [RemoteIkExactResultOwn, RemoteIkResultOwn]
      exact Entails.rfl
    · cases hemp : sd.remoteIdentityPublic.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, hik, Except.map]
        dsimp only [RemoteIkExactResultOwn, RemoteIkResultOwn]; exact Entails.rfl
      · simp only [↓reduceIte]; dsimp only [RemoteIkExactResultOwn, RemoteIkResultOwn]
        exact Entails.rfl

end LibsignalBinary.Proofs.Protocol.TripleRatchet9
