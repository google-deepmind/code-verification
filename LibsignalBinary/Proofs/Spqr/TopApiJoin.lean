/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `spqr::recv` Shared Relocation Interface, `OptVnWordOwn`, & V1 Continuation (`TopApiJoin`)

Provides `RecvRelocFacts`, `OptVnWordOwn` (and its conversions `optVnPB_to_word` /
`optVnWord_to_pb`), and the pure post-negotiation V1 continuation `recvV1Post` / `recvV1PhysNeed` /
`recvV1SlotsNeed` for **Export 32** (`spqr::recv`) in ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiJoin

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono_left sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Epoch ChainPB VersionNegotiationPB PqRatchetState V1State
  Error Recv MsgPreamble PqRatchetStatePB SpqrApiResult
  spqrDeps spqrHkdfWith chainFrom
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptChainParamsPBOwn OptChainPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (Relocatable)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps recvV1CoreCost)

/-! ## 1. Struct Relocation Facts (`RecvRelocFacts`) -/

/-- Struct relocation facts used by `TopApiVDec*` and `Cli.LinkSpqrPanics3` (proved in
`TopApiReloc.lean`). -/
structure RecvRelocFacts (_F : ShaCompress) (block : BitVec 64 → Nat → SepProp) : Prop where
  reloc_err : ∀ err : Error, Relocatable 24 (fun p => SpqrErrorOwn p .full err)
  reloc_vn : ∀ opt : Option VersionNegotiationPB,
    Relocatable 48 (fun p => OptVersionNegotiationPBOwn block p .full opt)
  reloc_opt_chain_pb : ∀ opt : Option ChainPB,
    Relocatable 80 (fun p => OptChainPBOwn block p .full opt)
  reloc_v1_pb : ∀ pb : V1State, Relocatable 224 (fun p => V1StatePBOwn block p .full pb)
  reloc_opt_inner_pb : ∀ opt : Option PqRatchetState.Inner,
    Relocatable 224 (fun p => OptPqRatchetInnerPBOwn block p .full opt)
  reloc_pq_pb : ∀ st : PqRatchetState,
    Relocatable 352 (fun p => PqRatchetStatePBOwn block p .full st)

/-! ## 2. `OptVnWordOwn` & Pure V1 Continuation (`recvV1Post`) -/

/-- `OptVersionNegotiationPBOwn` (`48` B at `ptr`) paired with its leading `u64` word `vnWord`
(`vecNoneNicheWord = -1` when `none`, `BitVec.ofNat 64 cap` with `cap < 2 ^ 63` when `some vn`). -/
@[expose] def OptVnWordOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (vnWord : BitVec 64) (optVn : Option VersionNegotiationPB) : SepProp :=
  match optVn with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x30 ≤ 2 ^ 64 ∧ tail.length = 40 ∧ vnWord = vecNoneNicheWord⌝ ∗
      ptsToU64 ptr .full vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) .full tail
  | some vn =>
    ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ∃ₛ pad : List (BitVec 8),
      ⌜ptr.toNat + 0x30 ≤ 2 ^ 64 ∧ pad.length = 4 ∧
        vnWord = BitVec.ofNat 64 cap ∧
        vn.authKey.length ≤ cap ∧ cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
      (if cap = 0 then emp
       else ptsTo bufPtr .full vn.authKey ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
         block bufPtr cap) ∗
      OptChainParamsPBOwn (ptr + 0x18#64) .full vn.chainParams ∗
      ptsToU32 (ptr + 0x24#64) .full vn.direction ∗
      ptsToU32 (ptr + 0x28#64) .full vn.minVersion ∗
      ptsTo (ptr + 0x2c#64) .full pad

theorem optVnPB_to_word (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (optVn : Option VersionNegotiationPB) :
    OptVersionNegotiationPBOwn block ptr .full optVn ⊢
      ∃ₛ vnWord : BitVec 64, OptVnWordOwn block ptr vnWord optVn := by
  cases optVn with
  | none =>
    dsimp only [OptVersionNegotiationPBOwn, OptVnWordOwn]
    refine sepExists_elim fun tail => ?_
    refine pure_sepConj_elim_left fun ⟨hb, ht⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left ⟨hb, ht, rfl⟩ ?_
    sep_cancel
  | some vn =>
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn, SpqrByteVecOwn, OptVnWordOwn]
    refine sepExists_elim fun pad => ?_
    refine pure_sepConj_elim_left fun ⟨hb, hpad⟩ => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun bufPtr => ?_
    simp only [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hlen, hcap, hnz, hbuf⟩ => ?_
    simp only [↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ pad)
    refine pure_sepConj_intro_left ⟨hb, hpad, rfl, hlen, hcap, hnz, hbuf⟩ ?_
    sep_cancel

theorem optVnWord_to_pb (block : BitVec 64 → Nat → SepProp)
    (ptr vnWord : BitVec 64) (optVn : Option VersionNegotiationPB) :
    OptVnWordOwn block ptr vnWord optVn ⊢
      OptVersionNegotiationPBOwn block ptr .full optVn := by
  cases optVn with
  | none =>
    dsimp only [OptVnWordOwn, OptVersionNegotiationPBOwn]
    refine sepExists_elim fun tail => ?_
    refine pure_sepConj_elim_left fun ⟨hb, ht, _⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left ⟨hb, ht⟩ ?_
    sep_cancel
  | some vn =>
    dsimp only [OptVnWordOwn, OptVersionNegotiationPBOwn, VersionNegotiationPBOwn, SpqrByteVecOwn]
    refine sepExists_elim fun cap => ?_
    refine sepExists_elim fun bufPtr => ?_
    refine sepExists_elim fun pad => ?_
    refine pure_sepConj_elim_left fun ⟨hb, hpad, _, hlen, hcap, hnz, hbuf⟩ => ?_
    have hb24 : ptr.toNat + 24 ≤ 2 ^ 64 := by omega
    refine Entails.trans ?_ (sepExists_intro _ pad)
    refine pure_sepConj_intro_left ⟨hb, hpad⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr))
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hb24, hlen, hcap, hnz, hbuf⟩ Entails.rfl))
    simp only [↓reduceIte]
    sep_cancel

/-- Pure post-negotiation V1 continuation matching `Top.recv` (`src/lib.rs:429–485`). -/
@[expose] def recvV1Post (F : ShaCompress) (K : MlKem)
    (mp : MsgPreamble) (statePb : PqRatchetStatePB V1State) : SpqrApiResult Recv :=
  let D := spqrDeps F K
  let hkdf := spqrHkdfWith F
  match statePb.inner with
  | none => .ok { state := [], key := none }
  | some pb => do
    let sckaMsg ← D.msgDeserialize mp.epoch mp.remaining
    let st0 ← D.statesFromPb pb
    let (key, st1) ← D.statesRecv st0 sckaMsg
    if mp.epoch == 0#64 then
      .error (.panic .recvEpochUnderflow)
    else do
      let msgKeyEpoch : Epoch := mp.epoch - 1#64
      let chain0 ← SpqrApiResult.ofError (chainFrom hkdf statePb.chain statePb.versionNegotiation)
      let chain1 ←
        match key with
        | some epochSecret => SpqrApiResult.ofChainPanic (chain0.addEpoch hkdf epochSecret)
        | none => pure chain0
      let (chain2, msgKey) ← SpqrApiResult.ofChainResult (chain1.recvKey hkdf msgKeyEpoch mp.index)
      let newStateBytes := D.encodeState {
        inner := some (D.statesIntoPb st1)
        versionNegotiation := none
        chain := some chain2.intoPb
      }
      let outKey := if msgKey.isEmpty then none else some msgKey
      .ok { state := newStateBytes, key := outKey }

@[expose] def recvV1PhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (mp : MsgPreamble) (statePb : PqRatchetStatePB V1State) : Nat :=
  recvV1CoreCost F K d.msgDeserPhys d.statesFromPbPhys d.statesRecvPhys d.chainFromPhys
    d.chainAddEpochPhys d.chainRecvKeyPhys d.statesIntoPbPhys d.chainIntoPbPhys d.encPhys
    mp statePb

@[expose] def recvV1SlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (mp : MsgPreamble) (statePb : PqRatchetStatePB V1State) : Nat :=
  recvV1CoreCost F K d.msgDeserSlots d.statesFromPbSlots d.statesRecvSlots d.chainFromSlots
    d.chainAddEpochSlots d.chainRecvKeySlots d.statesIntoPbSlots d.chainIntoPbSlots d.encSlots
    mp statePb

end LibsignalBinary.Proofs.Spqr.TopApiJoin
