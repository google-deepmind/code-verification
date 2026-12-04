/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiInner -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `spqr::recv` Shared Join-Point Contracts & Relocation Interface (`TopApiJoin`)

Shared `RecvEnv` context bundle, `OptVnWordOwn` / `PreSlotOwn` stack slot invariants,
`RecvRelocFacts` interface, and exact `Reaches` join-point specifications (`RecvAt418`, `RecvAt9f4`,
`RecvAt3b0`, `RecvAt3c0`, `RecvAt3a8`, `RecvAt370`, `RecvAt364`, `RecvAt9cc`, `RecvAta50`,
`RecvAt604`, `RecvAt138`) for parallel verification of **Export 32** (`spqr::recv`) in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiJoin

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left pers_dup
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Epoch ChainPB Chain VersionNegotiationPB PqRatchetState V1State
  States Message Error Recv MsgPreamble PqRatchetStatePB SpqrApiResult
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  msgPreamble chainFrom recv
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptChainParamsPBOwn ChainPBOwn OptChainPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn ChainOwn MessageOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus3Word V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (Relocatable)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom RecvResultOwn)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx SimdD8To15Eq)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (SpqrTopApiPlacement RecvFrameSavedOwn)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvV1CoreCost recvPhysNeed recvSlotsNeed
)
open LibsignalBinary.Generated.Spqr (cst16_offa0Atom cst16_offb0Atom)

/-! ## 1. Read-Only `spqr::recv` Invocation Context (`RecvEnv`) -/

/-- Read-only invocation environment and preconditions for one call to `spqr::recv`. -/
structure RecvEnv (F : ShaCompress) (K : MlKem)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m) where
  rb : MachineRegs
  stateVecPtr : BitVec 64
  msgVecPtr : BitVec 64
  sretPtr : BitVec 64
  dqSt : Dfrac
  dqMsg : Dfrac
  stateBs : List (BitVec 8)
  msgBs : List (BitVec 8)
  extraPre : SepProp
  physAvail : Nat
  slotsAvail : Nat
  hpl : SpqrTopApiPlacement pl
  hcode : ctx ⊢ CodeAtomLoaded spqrRecvAtom pl
  hro_a0 : ctx ⊢ RODataAtomLoaded cst16_offa0Atom pl
  hro_b0 : ctx ⊢ RODataAtomLoaded cst16_offb0Atom pl
  hlog : ctx ⊢ SpqrMaxLogOffCtx pl
  hx0 : rb.x0 = stateVecPtr
  hx1 : rb.x1 = msgVecPtr
  hx8 : rb.x8 = sretPtr
  hsp : rb.sp.toNat % 16 = 0
  hsp_bound : 0x1380 ≤ rb.sp.toNat
  hst_nz : stateVecPtr ≠ 0#64
  hst_al : stateVecPtr.toNat % 8 = 0
  hst_bnd : stateVecPtr.toNat + 24 ≤ 2 ^ 64
  hmsg_nz : msgVecPtr ≠ 0#64
  hmsg_al : msgVecPtr.toNat % 8 = 0
  hmsg_bnd : msgVecPtr.toNat + 24 ≤ 2 ^ 64
  hsret_nz : sretPtr ≠ 0#64
  hsret_al : sretPtr.toNat % 8 = 0
  hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64
  hstate_lt32 : stateBs.length < 2 ^ 32
  hmsg_lt61 : msgBs.length < 2 ^ 61
  hno_panic : !(recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs).isPanic
  hphys : recvPhysNeed d stateBs msgBs ≤ physAvail
  hslots : recvSlotsNeed d stateBs msgBs ≤ slotsAvail
  hmax : physAvail ≤ MAX_MALLOC_REQ

/-- Frame base `sp = rb.sp - 0x1380#64` (`4992` B below entry `sp`). -/
@[expose] def RecvEnv.spF {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) : BitVec 64 :=
  e.rb.sp - 0x1380#64

/-- Frame pointer `x29 = rb.sp - 0x60#64` (`96` B below entry `sp`). -/
@[expose] def RecvEnv.fp {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) : BitVec 64 :=
  e.rb.sp - 0x60#64

/-- Canonical return postcondition of `spqrRecvSpec` under `AbiCallOk.of_exact_stack`. -/
@[expose] def RecvEnv.exitPost {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = e.rb.x30⌝ ∗
    ∃ₛ rb', ⌜CalleeSavedPreserved e.rb rb'⌝ ∗
      regsOwn rb' ∗
      StackBelow e.rb.sp (recvStackNeed d) ∗
      (∃ₛ physAfter slotsAfter : Nat,
        ⌜e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ physAfter ∧
          e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ slotsAfter⌝ ∗
        RecvResultOwn m.Block e.sretPtr .full
          (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap physAfter slotsAfter ∗
        e.extraPre)

/-! ## 2. Relocation & Niche Inspection Interface (`RecvRelocFacts`) -/

/-- Struct relocation and `OptPqRatchetInnerPBOwn` word-0 niche inspection facts used by
`TopApiNegotiate`, `TopApiV1`, and `TopApiCleanup` (proved in `TopApiReloc.lean`). -/
structure RecvRelocFacts (F : ShaCompress) (block : BitVec 64 → Nat → SepProp) : Prop where
  reloc_err : ∀ err : Error, Relocatable 24 (fun p => SpqrErrorOwn p .full err)
  reloc_msg : ∀ msg : Message spqrPolyApi, Relocatable 48 (fun p => MessageOwn p .full msg)
  reloc_chain : ∀ ch : Chain, Relocatable 88 (fun p => ChainOwn block p .full ch)
  reloc_vn : ∀ opt : Option VersionNegotiationPB,
    Relocatable 48 (fun p => OptVersionNegotiationPBOwn block p .full opt)
  reloc_chain_pb : ∀ pb : ChainPB, Relocatable 80 (fun p => ChainPBOwn block p .full pb)
  reloc_opt_chain_pb : ∀ opt : Option ChainPB,
    Relocatable 80 (fun p => OptChainPBOwn block p .full opt)
  reloc_v1_pb : ∀ pb : V1State, Relocatable 224 (fun p => V1StatePBOwn block p .full pb)
  reloc_opt_inner_pb : ∀ opt : Option PqRatchetState.Inner,
    Relocatable 224 (fun p => OptPqRatchetInnerPBOwn block p .full opt)
  reloc_pq_pb : ∀ st : PqRatchetState,
    Relocatable 352 (fun p => PqRatchetStatePBOwn block p .full st)
  reloc_states : ∀ st : States spqrPolyApi (spqrAuthApi F),
    Relocatable 928 (fun p => StatesOwn (F := F) block p .full st)
  inner_word0 : ∀ {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ptr : BitVec 64}
      {opt : Option PqRatchetState.Inner} {A B C rest : SepProp} {post : BitVec 64 → SepProp},
    ptr.toNat + 0xe0 ≤ 2 ^ 64 →
    (∀ (w0 : BitVec 64) (bsTail : List (BitVec 8)) (H : SepProp),
      bsTail.length = 216 →
      (w0 = nicheMinus3Word ↔ opt = none) →
      (opt = none → H = emp) →
      (∀ dst : BitVec 64, dst.toNat + 0xe0 ≤ 2 ^ 64 →
        (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ H) ⊢
          OptPqRatchetInnerPBOwn block dst .full opt) →
      Reaches onExit pc
        (A ∗ B ∗ C ∗ ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H ∗ rest) post) →
    Reaches onExit pc (A ∗ B ∗ C ∗ OptPqRatchetInnerPBOwn block ptr .full opt ∗ rest) post

/-! ## 3. `OptVnWordOwn`, `PreSlotOwn`, & Pure V1 Continuation (`recvV1Post`) -/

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

/-- Non-`none` `Option PqRatchetState.Inner` slot invariant (`none` impossible, `some (.v1 v)` =
`V1StatePBOwn`), matching `drop_in_place<Option<v1_state::InnerState>>` (`dropGluePbInnerStateAtom`). -/
abbrev PreInnerSomeOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) : Option PqRatchetState.Inner → SepProp
  | none => ⌜False⌝
  | some (.v1 v) => V1StatePBOwn block ptr dq v

/-- Stack slot `[spF + 0x00 .. spF + 0x160)` (`352` B) holding residual `pre` fields when
`dropPre = true` (`w26 = 1`) or uninitialized bytes when `dropPre = false` (`w26 = 0`). -/
@[expose] def PreSlotOwn (block : BitVec 64 → Nat → SepProp)
    (spF x20 : BitVec 64) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB)
    (preInner : Option PqRatchetState.Inner) : SepProp :=
  if dropPre then
    OptVnWordOwn block spF x20 preVn ∗
    ptsToUninit (spF + 0x30#64) 0x50 ∗
    PreInnerSomeOwn block (spF + 0x80#64) .full preInner
  else
    ptsToUninit spF 0x160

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

/-! ## 4. Temporary Persistent Fact Helpers (`reaches_with_pers` / `reaches_drop_2nd`) -/

theorem reaches_with_pers {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C P R : SepProp} [SepPersistent C] {post : BitVec 64 → SepProp}
    (hp : C ⊢ P) (hk : Reaches onExit pc (C ∗ P ∗ R) post) : Reaches onExit pc (C ∗ R) post := by
  refine Reaches.mono_pre ?_ hk
  refine Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup C))) ?_
  rw [sepConj_assoc]; exact sepConj_mono_right C (sepConj_mono_left R hp)

theorem reaches_drop_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C P R : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (C ∗ R) post) : Reaches onExit pc (C ∗ P ∗ R) post :=
  Reaches.mono_pre (by sep_cancel) hk

/-! ## 5. Exact Join-Point Specifications Across Shards -/

/-- `+0x418`: Epilogue (`add sp, #0x1320; ldp x20..x30; ret`). -/
@[expose] def RecvAt418 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs) (pa sa : Nat) : Prop :=
  cur.sp = e.spF →
  SimdD8To15Eq e.rb cur →
  e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa →
  e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa →
  Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x418#64)
    (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
      ptsToUninit e.spF 0x1320 ∗
      RecvResultOwn m.Block e.sretPtr .full
        (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
      m.Heap pa sa ∗ e.extraPre)
    e.exitPost

/-- `+0x9f4`: Drop `pre.vn` (via `x20`) and `pre.inner` (`+0x40c`), when `pre.chain` is already
uninit at `[spF + 0x30 .. spF + 0x80)`. -/
@[expose] def RecvAt9f4 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (pa sa : Nat) : Prop :=
  cur.sp = e.spF →
  SimdD8To15Eq e.rb cur →
  e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa →
  e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa →
  Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x9f4#64)
    (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
      OptVnWordOwn m.Block e.spF cur.x20 preVn ∗
      ptsToUninit (e.spF + 0x30#64) 0x50 ∗
      PreInnerSomeOwn m.Block (e.spF + 0x80#64) .full preInner ∗
      ptsToUninit (e.spF + 0x160#64) (0x1320 - 0x160) ∗
      RecvResultOwn m.Block e.sretPtr .full
        (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
      m.Heap pa sa ∗ e.extraPre)
    e.exitPost

/-- `+0x3c0`: Inline drop of `pre.chain` (`[spF + 0x30..0x80)`) and conditional drop of
`pre.inner` via `x26` (`+0x404`), with `[spF + 0x00..0x30)` already uninit. -/
@[expose] def RecvAt3c0 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (preChain : Option ChainPB) (preInner : Option PqRatchetState.Inner)
    (pa sa : Nat) : Prop :=
  cur.sp = e.spF →
  SimdD8To15Eq e.rb cur →
  (cur.x26 = nicheMinus3Word ↔ preInner = none) →
  e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa →
  e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa →
  Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x3c0#64)
    (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
      ptsToUninit e.spF 0x30 ∗
      OptChainPBOwn m.Block (e.spF + 0x30#64) .full preChain ∗
      OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full preInner ∗
      ptsToUninit (e.spF + 0x160#64) (0x1320 - 0x160) ∗
      RecvResultOwn m.Block e.sretPtr .full
        (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
      m.Heap pa sa ∗ e.extraPre)
    e.exitPost

/-- `+0x3b0`: Deallocates non-zero-capacity `pre.vn.authKey` (`cur.x20 ≠ 0#64`) then falls into
`+0x3c0`. -/
@[expose] def RecvAt3b0 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (vn : VersionNegotiationPB) (preChain : Option ChainPB)
    (preInner : Option PqRatchetState.Inner) (pa sa : Nat) : Prop :=
  cur.sp = e.spF →
  SimdD8To15Eq e.rb cur →
  cur.x20 ≠ 0#64 →
  (cur.x26 = nicheMinus3Word ↔ preInner = none) →
  e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa →
  e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa →
  Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x3b0#64)
    (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
      OptVnWordOwn m.Block e.spF cur.x20 (some vn) ∗
      OptChainPBOwn m.Block (e.spF + 0x30#64) .full preChain ∗
      OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full preInner ∗
      ptsToUninit (e.spF + 0x160#64) (0x1320 - 0x160) ∗
      RecvResultOwn m.Block e.sretPtr .full
        (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
      m.Heap pa sa ∗ e.extraPre)
    e.exitPost

/-- `+0x3a8`: Full drop of `pre` (`cmp x20, #1; b.lt 0x3c0; 3b0: ...`). -/
@[expose] def RecvAt3a8 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (preVn : Option VersionNegotiationPB) (preChain : Option ChainPB)
    (preInner : Option PqRatchetState.Inner) (pa sa : Nat) : Prop :=
  cur.sp = e.spF →
  SimdD8To15Eq e.rb cur →
  (cur.x26 = nicheMinus3Word ↔ preInner = none) →
  e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa →
  e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa →
  Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x3a8#64)
    (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
      OptVnWordOwn m.Block e.spF cur.x20 preVn ∗
      OptChainPBOwn m.Block (e.spF + 0x30#64) .full preChain ∗
      OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full preInner ∗
      ptsToUninit (e.spF + 0x160#64) (0x1320 - 0x160) ∗
      RecvResultOwn m.Block e.sretPtr .full
        (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
      m.Heap pa sa ∗ e.extraPre)
    e.exitPost

/-- `+0x370`: Branch on `cbz w26, 0x418; b 0x9f4` after `statePb` is fully dropped. -/
@[expose] def RecvAt370 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (pa sa : Nat) : Prop :=
  cur.sp = e.spF →
  SimdD8To15Eq e.rb cur →
  cur.x26 = (if dropPre then 1#64 else 0#64) →
  e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa →
  e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa →
  Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x370#64)
    (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
      PreSlotOwn m.Block e.spF cur.x20 dropPre preVn preInner ∗
      ptsToUninit (e.spF + 0x160#64) (0x1320 - 0x160) ∗
      RecvResultOwn m.Block e.sretPtr .full
        (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
      m.Heap pa sa ∗ e.extraPre)
    e.exitPost

/-- `+0x364`: Drop `statePb.chain` at `[spF + 0x190..0x1e0)`, then fall into `+0x370`. -/
@[expose] def RecvAt364 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (stChain : Option ChainPB) (pa sa : Nat) : Prop :=
  cur.sp = e.spF →
  SimdD8To15Eq e.rb cur →
  cur.x26 = (if dropPre then 1#64 else 0#64) →
  e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa →
  e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa →
  Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x364#64)
    (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
      PreSlotOwn m.Block e.spF cur.x20 dropPre preVn preInner ∗
      ptsToUninit (e.spF + 0x160#64) 0x30 ∗
      OptChainPBOwn m.Block (e.spF + 0x190#64) .full stChain ∗
      ptsToUninit (e.spF + 0x1e0#64) (0x1320 - 0x1e0) ∗
      RecvResultOwn m.Block e.sretPtr .full
        (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
      m.Heap pa sa ∗ e.extraPre)
    e.exitPost

/-- `+0x9cc`: Drop `statePb.vn` (`[spF + 0x160..0x190)`) and `statePb.chain`
(`[spF + 0x190..0x1e0)`), then branch on `tbz w26, #0, 0x418` (`+0x9f0`). -/
@[expose] def RecvAt9cc {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (stVn : Option VersionNegotiationPB) (stChain : Option ChainPB)
    (pa sa : Nat) : Prop :=
  cur.sp = e.spF →
  SimdD8To15Eq e.rb cur →
  cur.x26 = (if dropPre then 1#64 else 0#64) →
  e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa →
  e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa →
  Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x9cc#64)
    (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
      PreSlotOwn m.Block e.spF cur.x20 dropPre preVn preInner ∗
      OptVersionNegotiationPBOwn m.Block (e.spF + 0x160#64) .full stVn ∗
      OptChainPBOwn m.Block (e.spF + 0x190#64) .full stChain ∗
      ptsToUninit (e.spF + 0x1e0#64) (0x1320 - 0x1e0) ∗
      RecvResultOwn m.Block e.sretPtr .full
        (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
      m.Heap pa sa ∗ e.extraPre)
    e.exitPost

/-- `+0xa50`: Drop `statePb.vn` via `x23` (`[spF + 0x160..0x190)`), with `[spF + 0x190..0x1320)`
already uninit, then branch on `tbz w26, #0, 0x418; b 0x9f4`. -/
@[expose] def RecvAta50 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (stVn : Option VersionNegotiationPB) (pa sa : Nat) : Prop :=
  cur.sp = e.spF →
  SimdD8To15Eq e.rb cur →
  cur.x26 = (if dropPre then 1#64 else 0#64) →
  e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa →
  e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa →
  Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0xa50#64)
    (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
      PreSlotOwn m.Block e.spF cur.x20 dropPre preVn preInner ∗
      OptVnWordOwn m.Block (e.spF + 0x160#64) cur.x23 stVn ∗
      ptsToUninit (e.spF + 0x190#64) (0x1320 - 0x190) ∗
      RecvResultOwn m.Block e.sretPtr .full
        (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
      m.Heap pa sa ∗ e.extraPre)
    e.exitPost

/-- `+0x604`: Post-negotiation V1 core (`Message::deserialize` -> `States::from_pb` ->
`States::recv` -> `chain_from` -> `Chain::{add_epoch, recv_key}` -> `States::into_pb` ->
`Chain::into_pb` -> `PqRatchetState::encode_to_vec` -> empty-key filter -> drops). -/
@[expose] def RecvAt604 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp)
    (dropPre : Bool) (preVn : Option VersionNegotiationPB)
    (preInner : Option PqRatchetState.Inner)
    (statePb : PqRatchetStatePB V1State) (pb : V1State)
    (pa sa : Nat) : Prop :=
  cur.sp = e.spF →
  cur.x29 = e.fp →
  cur.x19 = e.sretPtr →
  cur.x27 = e.spF + 0x790#64 →
  cur.x22 = mp.epoch →
  cur.x21.truncate 32 = mp.index →
  cur.x24 = remPtr →
  cur.x23 = BitVec.ofNat 64 mp.remaining.length →
  cur.x26 = (if dropPre then 1#64 else 0#64) →
  SimdD8To15Eq e.rb cur →
  mp.remaining.length < 2 ^ 61 →
  (mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64) →
  statePb.inner = some pb →
  recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb →
  recvV1PhysNeed d mp statePb ≤ pa →
  e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa - recvV1PhysNeed d mp statePb →
  recvV1SlotsNeed d mp statePb ≤ sa →
  e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa - recvV1SlotsNeed d mp statePb →
  pa ≤ MAX_MALLOC_REQ →
  ((ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ⊢
    SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs) →
  Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x604#64)
    (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
      PreSlotOwn m.Block e.spF cur.x20 dropPre preVn preInner ∗
      OptVersionNegotiationPBOwn m.Block (e.spF + 0x160#64) .full statePb.versionNegotiation ∗
      OptChainPBOwn m.Block (e.spF + 0x190#64) .full statePb.chain ∗
      V1StatePBOwn m.Block (e.spF + 0x1e0#64) .full pb ∗
      ptsToUninit (e.spF + 0x2c0#64) (0x1320 - 0x2c0) ∗
      ptsToUninit e.sretPtr 0x30 ∗
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
      ptsTo remPtr e.dqMsg mp.remaining ∗
      msgRest ∗
      m.Heap pa sa ∗ e.extraPre)
    e.exitPost

/-- `+0x138`: Post-preamble entry into `decode_state` and version negotiation. -/
@[expose] def RecvAt138 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp) : Prop :=
  msgPreamble e.msgBs = .ok mp →
  cur.sp = e.spF →
  cur.x29 = e.fp →
  cur.x0 = e.stateVecPtr →
  cur.x19 = e.sretPtr →
  cur.x22 = mp.epoch →
  cur.x21.truncate 32 = mp.index →
  cur.x25.truncate 32 = mp.version.zeroExtend 32 →
  cur.x24 = remPtr →
  cur.x23 = BitVec.ofNat 64 mp.remaining.length →
  SimdD8To15Eq e.rb cur →
  mp.remaining.length < 2 ^ 61 →
  (mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64) →
  ((ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ⊢
    SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs) →
  Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x138#64)
    (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
      ptsToUninit e.spF 0x1320 ∗
      ptsToUninit e.sretPtr 0x30 ∗
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
      ptsTo remPtr e.dqMsg mp.remaining ∗
      msgRest ∗
      m.Heap e.physAvail e.slotsAvail ∗ e.extraPre)
    e.exitPost

end LibsignalBinary.Proofs.Spqr.TopApiJoin
