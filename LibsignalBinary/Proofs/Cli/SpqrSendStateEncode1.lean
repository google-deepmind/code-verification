/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeBase
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom

/-!
# SPQR State Encoding Part 1: `V1Word0Tag` & Stage 1 Allocation (`Cli.SpqrSendStateEncode1`)

Defines `V1Word0Tag` tracking the `sp + 0x12e0` discriminant word held in `x20` across
`0x12f0..0x2174` of `spqr::send::<Coins>` (`spqrSendCoinsAtom`) in
[LibsignalBinary](../../../README.md),
and proves `step_len_and_alloc_1004_tag_ok` (`0x1004..0x1388` / `0x15e8`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendStateEncode1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (MachineRegs SepProp SepPersistent Dfrac Entails ptsTo ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full StackBelow regsOwn Reaches bupd_mono bupd_sepConj
  bupd_frame_r sepConj_emp emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left
  sepExists_intro sepExists_sepConj_left pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem PqRatchetState V1State VersionNegotiationPB Send
  spqrDeps spqrHkdfWith send)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen_bounds)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own vecNoneNicheWord)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx
  spqrSendCoinsAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn OptChainPBOwn
  OptVersionNegotiationPBOwn reaches_pull_pure_4 reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (nicheMinus2Word OptProtoAuthenticatorOwn
  OptPolyEncoderPBOwn OptPolyDecoderPBOwn UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn V1StatePBOwn SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad spqrSendTapeAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets CliSpqrSendExtDeps
  spqrSendNextPtrAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (SavedCalleeRegsOwn ChainSlotAt0x60
  SplitOptChainPBOwn SplitMsgKeyVecOwn SendEncodeAt1004)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (relocatable_optVersionNegotiationPBOwn
  bytes_eq_leBytes64 bytes_split_16 ptsToUninit_split2)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (relocatable_v1StatePBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (callee_saved_regs_eq reaches_merge_uninit
  bupd_rest)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (prostEncodedLenSpec_frameX16
  prostEncodedLenSpec_frameX30 optMsgFieldLen optVersionNegotiationPBFieldEncodedLen
  optChainPBFieldEncodedLen optPqRatchetInnerFieldEncodedLen pqRatchetStateEncodedLen
  pqRatchetStateEncodedLen_eq_encodeState_length pqRatchetState_subbounds_of_lt
  chainPB_encodedLen_eq_encode_length)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs (hw_clz_lsr6_eq_varintLen
  ofNat_add_comm_eq msg_wrap_eq adds_ofNat_hs_false msg_wrap_ls_false
  msg_wrap_hi_false ofNat_pos_eq_zero_false reaches_peek_byteVec)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self
  shiftAtomPl_no_veneers liftSymOk liftAtomOk reaches_with_subAtom exit_subAtom
  encSub1004Atom encSub1004Atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeBase (SpqrSendEncodeMidLenDeps EncodeSavedRegs
  encodeSavedRegs_step encodeSavedRegs_call ctx_spqr_send_code encodeState_pos_of_v1
  toQChunks qChunksPtsTo uninit16n ptsTo_eq_qChunks ptsToUninit_eq_16n
  reaches_peek_optVn_word0 step_vn_encoded_len_10c4)

attribute [local irreducible] CliSpqrSendLoadedCtx
set_option maxRecDepth 100000

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30

/-! ## 1. `V1Word0Tag` & Stage 1/2 Frame Bundle -/

/-- Exact invariant relating `v1Pb` at `sp + 0x12e0` to its leading 64-bit word `w` held in `x20`. -/
@[expose] def V1Word0Tag (pb : V1State) (w : BitVec 64) : Prop :=
  match pb.innerState with
  | none => w = nicheMinus2Word
  | some (.keysUnsampled _) => w = 0x8000000000000000#64
  | some (.keysSampled _) => w = 0x8000000000000001#64
  | some (.headerSent _) => w = 0x8000000000000002#64
  | some (.ct1Received _) => w = 0x8000000000000003#64
  | some (.ekSentCt1Received _) => w = 0x8000000000000004#64
  | some (.noHeaderReceived _) => w = 0x8000000000000005#64
  | some (.headerReceived _) => w = 0x8000000000000006#64
  | some (.ct1Sampled v) =>
    match v.uc with | none => w = vecNoneNicheWord | some _ => ∃ cap : Nat, cap < 2 ^ 63 ∧ w = BitVec.ofNat 64 cap
  | some (.ekReceivedCt1Sampled _) => w = 0x8000000000000008#64
  | some (.ct1Acknowledged _) => w = 0x8000000000000009#64
  | some (.ct2Sampled _) => w = 0x800000000000000a#64

/-- Pure invariants propagated from Stage 1 (`0x1384`) into Stage 2 (`0x1388` / `0x15e8 .. 0x18bc`). -/
structure Stage1Facts (F : ShaCompress) (K : MlKem) (sretPtr : BitVec 64)
    (stateBs tape : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed calleeStack : Nat)
    (rb0 rb rCur : MachineRegs) (bufPtr : BitVec 64) (physAfter slotsAfter : Nat)
    (newPb : PqRatchetState) (v1Pb' : V1State) (out : Send) (msgKey : List (BitVec 8)) : Prop where
  (saved : EncodeSavedRegs rb0 rb rCur sretPtr) (v1_tag : V1Word0Tag v1Pb' rCur.x20)
  (x25_eq : rCur.x25 = rb.x25) (x25_iff : rb.x25 = vecNoneNicheWord ↔ newPb.chain = none)
  (pos_len : 1 ≤ out.state.length) (len31 : out.state.length < 2 ^ 31)
  (buf_nz : bufPtr ≠ 0#64) (buf_bnd : bufPtr.toNat + out.state.length ≤ 2 ^ 64)
  (pa_le : physAvail - physNeed ≤ physAfter) (sa_le : slotsAvail - slotsNeed ≤ slotsAfter)
  (sp0_al : rb0.sp.toNat % 16 = 0) (sp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
  (sret_al : sretPtr.toNat % 8 = 0) (sret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
  (x21_20 : rb.x21 = vecNoneNicheWord ∨ rb.x20 = 0#64) (inner_eq : newPb.inner = some (.v1 v1Pb'))
  (enc_eq : encodeState newPb = out.state) (msg_ne : out.msg ≠ [])
  (key_eq : out.key = (if msgKey.isEmpty then none else some msgKey))
  (send_ok : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 = .ok out)

/-- Frame untouched throughout `0x1388..0x184c` + `0x19c4..0x2df0` and consumed at `0x184c..0x18bc`. -/
@[expose] def Stage2EpilogueFrame (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8)) (rb0 rb : MachineRegs) (bufPtr : BitVec 64)
    (physAfter slotsAfter : Nat) (out : Send) (msgKey : List (BitVec 8)) : SepProp :=
  let sp := rb0.sp - 0x1f80#64
  SplitMsgKeyVecOwn block (sp + 0x08#64) (sp + 0x28#64) rb.x22 msgKey ∗
  ptsToU64 (sp + 0x18#64) .full rb.x22 ∗ ptsToU64 (sp + 0x20#64) .full rb.x20 ∗
  ptsToUninit (sp + 0x30#64) 0x30 ∗ ChainSlotAt0x60 block sp rb.x23 ∗
  ptsToUninit (sp + 0xb0#64) (0x590 - 0xb0) ∗ block bufPtr out.state.length ∗
  ptsToUninit (sp + 0x5a8#64) (0xff0 - 0x5a8) ∗ SpqrByteVecOwn block (sp + 0xff0#64) .full out.msg ∗
  ptsToUninit (sp + 0x1008#64) (0x1260 - 0x1008) ∗ ptsToUninit (sp + 0x13c0#64) (0x1f20 - 0x13c0) ∗
  SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗ ptsToUninit sretPtr 0x48 ∗
  RustVecU8Own block stateHdrPtr dqState stateBs ∗
  CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
    (spqrSendTapeAfter F K stateBs tape) ∗ heap physAfter slotsAfter

theorem v1Word0Tag_add3_false {pb : V1State} {w : BitVec 64} (htag : V1Word0Tag pb w) :
    (w + 3#64 == 0#64) = false := by
  unfold V1Word0Tag at htag; cases his : pb.innerState <;> simp only [his] at htag
  · subst htag; decide
  · rename_i is; cases is <;> simp only at htag
    case ct1Sampled v =>
      cases huc : v.uc <;> simp only [huc] at htag
      · subst htag; decide
      · rcases htag with ⟨cap, hcap63, rfl⟩; apply Bool.eq_false_iff.mpr; intro h
        have heq := congrArg BitVec.toNat (eq_of_beq h)
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at heq; omega
    all_goals (subst htag; decide)

theorem v1Word0Tag_add2_iff {pb : V1State} {w : BitVec 64} (htag : V1Word0Tag pb w) :
    (w + 2#64 == 0#64) = true ↔ pb.innerState = none := by
  unfold V1Word0Tag at htag; cases his : pb.innerState <;> simp only [his] at htag
  · subst htag; simp only [iff_true]; decide
  · rename_i is; simp only [reduceCtorEq, iff_false, Bool.not_eq_true]; cases is <;> simp only at htag
    case ct1Sampled v =>
      cases huc : v.uc <;> simp only [huc] at htag
      · subst htag; decide
      · rcases htag with ⟨cap, hcap63, rfl⟩; apply Bool.eq_false_iff.mpr; intro h
        have heq := congrArg BitVec.toNat (eq_of_beq h)
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at heq; omega
    all_goals (subst htag; decide)

set_option hygiene false in
local macro "peek_v1_tag" tagLit:term "," bodyOwn:term "," tailOff:term "," tailLen:num : tactic =>
  `(tactic| (
    unfold V1StatePBOwn; rw [his]; dsimp only
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜p.toNat + 224 ≤ 2 ^ 64 ∧ tail.length = $tailLen⌝ ∗
        (ptsToU64 p dq $tagLit ∗ ($bodyOwn ∗ ptsTo (p + $tailOff) dq tail) ∗ Frame) by sep_perm)
      (Reaches.pure_left fun hbd => ?_)
    exact hk $tagLit _ (by unfold V1Word0Tag; rw [his])
      (by unfold V1StatePBOwn; rw [his]; dsimp only
          refine Entails.trans ?_ (sepExists_intro _ tail)
          exact pure_sepConj_intro_left hbd (by sep_perm))))

/-- Peeks the leading 64-bit word `w` of `V1StatePBOwn` together with `V1Word0Tag pb w`. -/
theorem reaches_peek_v1State_word0_tag {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (pb : V1State) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ V1StatePBOwn block p dq pb ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), V1Word0Tag pb w →
      ((ptsToU64 p dq w ∗ rest) ⊢ V1StatePBOwn block p dq pb) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  cases his : pb.innerState with
  | none =>
    unfold V1StatePBOwn; rw [his]; dsimp only
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜p.toNat + 224 ≤ 2 ^ 64 ∧ tail.length = 216⌝ ∗
        (ptsToU64 p dq nicheMinus2Word ∗ ptsTo (p + 8#64) dq tail ∗ Frame) by sep_perm)
      (Reaches.pure_left fun hbd => ?_)
    exact hk nicheMinus2Word (ptsTo (p + 8#64) dq tail) (by unfold V1Word0Tag; rw [his])
      (by unfold V1StatePBOwn; rw [his]; dsimp only
          refine Entails.trans ?_ (sepExists_intro _ tail)
          exact pure_sepConj_intro_left hbd (by sep_perm))
  | some is =>
    cases is with
    | keysUnsampled v => peek_v1_tag 0x8000000000000000#64, (ChunkedKeysUnsampledPBOwn block (p + 8#64) dq v), 64#64, 160
    | keysSampled v => peek_v1_tag 0x8000000000000001#64, (ChunkedKeysSampledPBOwn block (p + 8#64) dq v), 168#64, 56
    | headerSent v => peek_v1_tag 0x8000000000000002#64, (ChunkedHeaderSentPBOwn block (p + 8#64) dq v), 184#64, 40
    | ct1Received v => peek_v1_tag 0x8000000000000003#64, (ChunkedCt1ReceivedPBOwn block (p + 8#64) dq v), 168#64, 56
    | ekSentCt1Received v => peek_v1_tag 0x8000000000000004#64, (ChunkedEkSentCt1ReceivedPBOwn block (p + 8#64) dq v), 152#64, 72
    | noHeaderReceived v => peek_v1_tag 0x8000000000000005#64, (ChunkedNoHeaderReceivedPBOwn block (p + 8#64) dq v), 104#64, 120
    | headerReceived v => peek_v1_tag 0x8000000000000006#64, (ChunkedHeaderReceivedPBOwn block (p + 8#64) dq v), 128#64, 96
    | ct1Sampled v =>
      unfold V1StatePBOwn; rw [his]; dsimp only [ChunkedCt1SampledPBOwn]
      refine Reaches.mono_pre
        (show _ ⊢ ⌜p.toNat + 224 ≤ 2 ^ 64⌝ ∗ (OptUnchunkedCt1SentPBOwn block p dq v.uc ∗
          (OptPolyEncoderPBOwn block (p + 0x80#64) dq v.sendingCt1 ∗
            OptPolyDecoderPBOwn block (p + 0xb8#64) dq v.receivingEk) ∗ Frame) by sep_perm)
        (Reaches.pure_left fun hp224 => ?_)
      cases huc : v.uc with
      | none =>
        unfold OptUnchunkedCt1SentPBOwn; dsimp only
        rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
        refine Reaches.mono_pre
          (show _ ⊢ ⌜p.toNat + 128 ≤ 2 ^ 64 ∧ tail.length = 120⌝ ∗
            (ptsToU64 p dq vecNoneNicheWord ∗ (ptsTo (p + 8#64) dq tail ∗
              OptPolyEncoderPBOwn block (p + 0x80#64) dq v.sendingCt1 ∗
              OptPolyDecoderPBOwn block (p + 0xb8#64) dq v.receivingEk) ∗ Frame) by sep_perm)
          (Reaches.pure_left fun hbd => ?_)
        exact hk vecNoneNicheWord _ (by unfold V1Word0Tag; rw [his]; dsimp only; rw [huc])
          (by unfold V1StatePBOwn; rw [his]; dsimp only [ChunkedCt1SampledPBOwn]; rw [huc]
              have htail_in : ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail ⊢
                  OptUnchunkedCt1SentPBOwn block p dq none := by
                dsimp only [OptUnchunkedCt1SentPBOwn]
                refine Entails.trans ?_ (sepExists_intro _ tail)
                exact pure_sepConj_intro_left hbd (by sep_perm)
              refine pure_sepConj_intro_left hp224 ?_; sep_rw [htail_in]; sep_perm)
      | some u =>
        unfold OptUnchunkedCt1SentPBOwn; dsimp only [UnchunkedCt1SentPBOwn]
        refine Reaches.mono_pre
          (show _ ⊢ ⌜p.toNat + 128 ≤ 2 ^ 64⌝ ∗ (SpqrByteVecOwn block p dq u.hdr ∗
            (SpqrByteVecOwn block (p + 0x18#64) dq u.es ∗ SpqrByteVecOwn block (p + 0x30#64) dq u.ct1 ∗
              OptProtoAuthenticatorOwn block (p + 0x48#64) dq u.auth ∗ ptsToU64 (p + 0x78#64) dq u.epoch ∗
              OptPolyEncoderPBOwn block (p + 0x80#64) dq v.sendingCt1 ∗
              OptPolyDecoderPBOwn block (p + 0xb8#64) dq v.receivingEk) ∗ Frame) by sep_perm)
          (Reaches.pure_left fun hp128 => ?_)
        refine reaches_peek_byteVec p dq u.hdr (by sep_frame; exact Entails.rfl)
          fun cap restVec hcap63 hrepackVec => ?_
        refine Reaches.mono_pre (by sep_perm) (hk (BitVec.ofNat 64 cap)
          (restVec ∗ SpqrByteVecOwn block (p + 0x18#64) dq u.es ∗ SpqrByteVecOwn block (p + 0x30#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (p + 0x48#64) dq u.auth ∗ ptsToU64 (p + 0x78#64) dq u.epoch ∗
            OptPolyEncoderPBOwn block (p + 0x80#64) dq v.sendingCt1 ∗
            OptPolyDecoderPBOwn block (p + 0xb8#64) dq v.receivingEk)
          (by unfold V1Word0Tag; rw [his]; dsimp only; rw [huc]; exact ⟨cap, hcap63, rfl⟩) ?_)
        unfold V1StatePBOwn; rw [his]; dsimp only [ChunkedCt1SampledPBOwn]
        unfold OptUnchunkedCt1SentPBOwn; rw [huc]; dsimp only [UnchunkedCt1SentPBOwn]
        refine pure_sepConj_intro_left hp224 ?_; rw [sepConj_assoc]
        refine pure_sepConj_intro_left hp128 ?_; sep_rw [hrepackVec]; sep_perm
    | ekReceivedCt1Sampled v => peek_v1_tag 0x8000000000000008#64, (ChunkedEkReceivedCt1SampledPBOwn block (p + 8#64) dq v), 192#64, 32
    | ct1Acknowledged v => peek_v1_tag 0x8000000000000009#64, (ChunkedCt1AcknowledgedPBOwn block (p + 8#64) dq v), 176#64, 48
    | ct2Sampled v => peek_v1_tag 0x800000000000000a#64, (ChunkedCt2SampledPBOwn block (p + 8#64) dq v), 120#64, 104

/-! ## 2. Stage 1 (`0x1004..0x1388` / `0x15e8`) Preserving `V1Word0Tag` in `x20` -/

private theorem ofNat64_getLsbD_63_false {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow hn]

private theorem pull3rd (A B C D : SepProp) : A ∗ (B ∗ (C ∗ D)) = C ∗ (A ∗ B ∗ D) := by
  rw [← sepConj_assoc A B, ← sepConj_assoc (A ∗ B) C, Carbon.sepConj_comm (A ∗ B) C,
    sepConj_assoc C (A ∗ B) D, sepConj_assoc A B D]

private theorem step_reassemble_1004_to_10c0 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {ctxSub : SepProp} [SepPersistent ctxSub] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb : MachineRegs} {sretPtr sp : BitVec 64}
    (newPb : PqRatchetState) (v1Pb' : V1State) (frame : SepProp) {post : BitVec 64 → SepProp}
    (_hsub : ctxSub ⊢ CodeAtomLoaded encSub1004Atom plSub) (hsp_eq : sp = rb0.sp - 0x1f80#64)
    (_hsp_al : sp.toNat % 16 = 0) (hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64)
    (hs0 : EncodeSavedRegs rb0 rb rb sretPtr)
    (hx24 : rb.x24 = sp + 0x1260#64) (hx26 : rb.x26 = sp + 0x1260#64)
    (hk : ∀ (rC0 : MachineRegs) (vnW0 : BitVec 64), EncodeSavedRegs rb0 rb rC0 sretPtr →
      rC0.x22 = rb.x22 → rC0.x24 = sp + 0x1260#64 → rC0.x25 = rb.x25 → rC0.x26 = vnW0 →
      rC0.pstate = Carbon.addPState vnW0 1#64 →
      ((vnW0 + 1#64 == 0#64) = true ↔ newPb.versionNegotiation = none) →
      (rb.x25 = vecNoneNicheWord ↔ newPb.chain = none) →
      Reaches onExit (plSub.atomAddr encSub1004Atom.id + 0x0bc#64)
        (ctxSub ∗ regsOwn rC0 ∗ ptsToUninit (sp + 0x10#64) 8 ∗ ptsToUninit (sp + 0x18#64) 8 ∗
          ptsToU64 (sp + 0x20#64) .full rb.x20 ∗ ptsToUninit (sp + 0x30#64) 0x30 ∗
          ptsToUninit (sp + 0x590#64) 0xe0 ∗ ptsToUninit (sp + 0xd90#64) 0x48 ∗
          OptVersionNegotiationPBOwn block (sp + 0x1260#64) .full newPb.versionNegotiation ∗
          OptChainPBOwn block (sp + 0x1290#64) .full newPb.chain ∗
          V1StatePBOwn block (sp + 0x12e0#64) .full v1Pb' ∗ frame) post) :
    Reaches onExit (plSub.atomAddr encSub1004Atom.id + 0x0#64)
      (ctxSub ∗ regsOwn rb ∗ ptsToUninit (sp + 0x10#64) 0x18 ∗
        OptVersionNegotiationPBOwn block (sp + 0x30#64) .full newPb.versionNegotiation ∗
        V1StatePBOwn block (sp + 0x590#64) .full v1Pb' ∗
        SplitOptChainPBOwn block rb.x25 (sp + 0xd90#64) newPb.chain ∗
        ptsToUninit (sp + 0x1260#64) 0x160 ∗ frame) post := by
  have hr_sp : rb.sp = sp := hs0.1.trans hsp_eq.symm
  have hrelVn := relocatable_optVersionNegotiationPBOwn block newPb.versionNegotiation
    (sp + 0x30#64) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hrelV1 := relocatable_v1StatePBOwn block v1Pb'
    (sp + 0x590#64) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  refine Reaches.mono_pre (by
    sep_rw [hrelVn, hrelV1]; dsimp only [SplitOptChainPBOwn]
    simp only [sepExists_sepConj_left, Carbon.sepExists_sepConj_right]; exact Entails.rfl) ?_
  refine Reaches.exists_left fun bsCh => Reaches.exists_left fun HCh =>
    Reaches.exists_left fun bsVn => Reaches.exists_left fun HVn =>
    Reaches.exists_left fun bsV1 => Reaches.exists_left fun HV1 => ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜bsVn.length = 48 ∧ ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
        (ptsTo dst .full bsVn ∗ HVn) ⊢ OptVersionNegotiationPBOwn block dst .full newPb.versionNegotiation⌝ ∗
      ⌜bsV1.length = 224 ∧ ∀ dst, dst.toNat + 224 ≤ 2 ^ 64 →
        (ptsTo dst .full bsV1 ∗ HV1) ⊢ V1StatePBOwn block dst .full v1Pb'⌝ ∗
      ⌜bsCh.length = 72 ∧ (rb.x25 = vecNoneNicheWord ↔ newPb.chain = none) ∧
        ∀ dst, dst.toNat + 0x50 ≤ 2 ^ 64 →
          (ptsTo dst .full (leBytes64 rb.x25 ++ bsCh) ∗ HCh) ⊢ OptChainPBOwn block dst .full newPb.chain⌝ ∗
      (ctxSub ∗ regsOwn rb ∗ ptsToUninit (sp + 0x10#64) 0x18 ∗
        ptsTo (sp + 0x30#64) .full bsVn ∗ ptsTo (sp + 0x590#64) .full bsV1 ∗
        ptsTo (sp + 0xd90#64) .full bsCh ∗ ptsToUninit (sp + 0x1260#64) 0x160 ∗
        HVn ∗ HV1 ∗ HCh ∗ frame) by sep_perm)
    (Reaches.pure_left fun ⟨hlenVn, hrecVn⟩ => Reaches.pure_left fun ⟨hlenV1, hrecV1⟩ =>
     Reaches.pure_left fun ⟨hlenCh, hx25_iff, hrecCh⟩ => ?_)
  let qv0 := word128OfBytesLE bsVn 0; let qv1 := word128OfBytesLE (bsVn.drop 16) 0
  let qv2 := word128OfBytesLE (bsVn.drop 32) 0
  have hbsVn_eq : bsVn = (leBytes128 qv0 ++ leBytes128 qv1) ++ leBytes128 qv2 := by
    have s1 := bytes_split_16 (bs := bsVn) (by omega)
    have s2 := bytes_split_16 (bs := bsVn.drop 16) (by simp [hlenVn])
    have s3 : bsVn.drop 32 = leBytes128 qv2 := by
      have t := bytes_split_16 (bs := bsVn.drop 32) (by simp [hlenVn])
      rw [show (bsVn.drop 32).drop 16 = [] by simp [hlenVn], List.append_nil] at t; exact t
    rw [List.drop_drop] at s2; rw [s3] at s2; rw [s2, ← List.append_assoc] at s1; exact s1
  have hsplitVn : ptsTo (sp + 0x30#64) .full bsVn = (ptsTo (sp + 0x30#64) .full
      (leBytes128 qv0 ++ leBytes128 qv1) ∗ ptsTo (sp + 0x50#64) .full (leBytes128 qv2)) := by
    conv_lhs => rw [hbsVn_eq]
    have ha := ptsTo_append (addr := sp + 0x30#64) (dq := .full)
      (bs1 := leBytes128 qv0 ++ leBytes128 qv1) (bs2 := leBytes128 qv2) (by simp)
    simp only [List.length_append, Carbon.Pure.leBytes128_length] at ha
    rwa [show (sp + 0x30#64) + BitVec.ofNat 64 32 = sp + 0x50#64 by rw [BitVec.add_assoc]; rfl] at ha
  let ch64 := bsCh.take 64; let ch8w := word64OfBytesLE (bsCh.drop 64) 0
  have hch64_len : ch64.length = 16 * 4 := by simp [ch64, hlenCh]
  have hbsCh_eq : bsCh = ch64 ++ leBytes64 ch8w := by
    conv_lhs => rw [← List.take_append_drop 64 bsCh]
    rw [← bytes_eq_leBytes64 (bs := bsCh.drop 64) (by simp [hlenCh])]
  have hsplitCh : ptsTo (sp + 0xd90#64) .full bsCh =
      (qChunksPtsTo (sp + 0xd90#64) (toQChunks 4 ch64) ∗ ptsToU64 (sp + 0xdd0#64) .full ch8w) := by
    conv_lhs => rw [hbsCh_eq]
    have ha := ptsTo_append (addr := sp + 0xd90#64) (dq := .full) (bs1 := ch64) (bs2 := leBytes64 ch8w) (by simp [hch64_len])
    rw [hch64_len, show (sp + 0xd90#64) + BitVec.ofNat 64 64 = sp + 0xdd0#64 by rw [BitVec.add_assoc]; rfl] at ha
    rw [ha, ptsTo_eq_qChunks 4 (sp + 0xd90#64) ch64 hch64_len (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]; rfl
  have hsplitV1 := ptsTo_eq_qChunks 14 (sp + 0x590#64) bsV1 hlenV1 (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hsplitU10 : ptsToUninit (sp + 0x10#64) 0x18 =
      (ptsToUninit (sp + 0x10#64) 8 ∗ ptsToUninit (sp + 0x18#64) 8 ∗ ptsToUninit (sp + 0x20#64) 8) := by
    rw [show (0x18 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_split2 (sp + 0x10#64) 8 16 (by decide),
      ptsToUninit_split2 ((sp + 0x10#64) + 8#64) 8 8 (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsplitU1260 : ptsToUninit (sp + 0x1260#64) 0x160 = (uninit16n (sp + 0x1260#64) 3 ∗
      ptsToUninit (sp + 0x1290#64) 8 ∗ uninit16n (sp + 0x1298#64) 4 ∗ ptsToUninit (sp + 0x12d8#64) 8 ∗ uninit16n (sp + 0x12e0#64) 14) := by
    have hb1260 : (sp + 0x1260#64).toNat + 0x160 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [show (0x160 : Nat) = 48 + (8 + (64 + (8 + 224))) from rfl,
      ptsToUninit_split2 (sp + 0x1260#64) 48 304 (by decide), ptsToUninit_split2 _ 8 296 (by decide),
      ptsToUninit_split2 _ 64 232 (by decide), ptsToUninit_split2 _ 8 224 (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    change (ptsToUninit (sp + 0x1260#64) (16 * 3) ∗ (ptsToUninit (sp + 0x1290#64) 8 ∗
      (ptsToUninit (sp + 0x1298#64) (16 * 4) ∗ (ptsToUninit (sp + 0x12d8#64) 8 ∗ ptsToUninit (sp + 0x12e0#64) (16 * 14))))) = _
    rw [ptsToUninit_eq_16n 3 (sp + 0x1260#64) (by omega),
      ptsToUninit_eq_16n 4 (sp + 0x1298#64) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      ptsToUninit_eq_16n 14 (sp + 0x12e0#64) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
  rw [hsplitVn, hsplitV1, hsplitCh, hsplitU10, hsplitU1260]
  dsimp only [toQChunks, qChunksPtsTo, uninit16n]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp]
  conv => arg 3; arg 2; arg 1; rw [show rb = { rb with sp := sp, x24 := sp + 0x1260#64, x26 := sp + 0x1260#64 } by
    cases rb; dsimp at hr_sp hx24 hx26; subst hr_sp hx24 hx26; rfl]
  sym_steps to 0x024
  have hmergeVnDst : (ptsTo (sp + 0x1260#64) .full (leBytes128 qv0) ∗
      ptsTo (sp + 0x1270#64) .full (leBytes128 qv1) ∗
      ptsTo (sp + 0x1280#64) .full (leBytes128 qv2) ∗ HVn) ⊢
      OptVersionNegotiationPBOwn block (sp + 0x1260#64) .full newPb.versionNegotiation := by
    have h01 := ptsTo_append (addr := sp + 0x1260#64) (dq := .full) (bs1 := leBytes128 qv0) (bs2 := leBytes128 qv1) (by simp)
    rw [Carbon.Pure.leBytes128_length, show (sp + 0x1260#64) + 16#64 = sp + 0x1270#64 by rw [BitVec.add_assoc]; rfl] at h01
    have h012 := ptsTo_append (addr := sp + 0x1260#64) (dq := .full)
      (bs1 := leBytes128 qv0 ++ leBytes128 qv1) (bs2 := leBytes128 qv2) (by simp)
    simp only [List.length_append, Carbon.Pure.leBytes128_length] at h012
    rw [show (sp + 0x1260#64) + BitVec.ofNat 64 32 = sp + 0x1280#64 by rw [BitVec.add_assoc]; rfl, ← hbsVn_eq] at h012
    exact Entails.trans (by sep_rw [h01.symm, h012.symm]; exact Entails.rfl)
      (hrecVn (sp + 0x1260#64) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  refine reaches_peek_optVn_word0 (sp + 0x1260#64) .full newPb.versionNegotiation
    (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      (ptsTo (sp + 0x1260#64) .full (leBytes128 qv0) ∗ ptsTo (sp + 0x1270#64) .full (leBytes128 qv1) ∗
        ptsTo (sp + 0x1280#64) .full (leBytes128 qv2) ∗ HVn) ∗ _) (sepConj_mono_left _ hmergeVnDst))
    fun vnW0 restVn hvn_iff hrepackVn => ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ctxSub ∗ regsOwn _ ∗ _) ?_
  sym_steps to 0x0bc
  have hfoldV1Dst := ptsTo_eq_qChunks 14 (sp + 0x12e0#64) bsV1 hlenV1 (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  dsimp only [toQChunks, qChunksPtsTo] at hfoldV1Dst; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at hfoldV1Dst
  have hfoldCh64Dst := ptsTo_eq_qChunks 4 (sp + 0x1298#64) ch64 hch64_len (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  dsimp only [toQChunks, qChunksPtsTo] at hfoldCh64Dst; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at hfoldCh64Dst
  have hfoldChDst : (ptsToU64 (sp + 0x1290#64) .full rb.x25 ∗ ptsTo (sp + 0x1298#64) .full ch64 ∗
      ptsToU64 (sp + 0x12d8#64) .full ch8w ∗ HCh) ⊢ OptChainPBOwn block (sp + 0x1290#64) .full newPb.chain := by
    have ha1 := ptsTo_append (addr := sp + 0x1298#64) (dq := .full) (bs1 := ch64) (bs2 := leBytes64 ch8w) (by simp [hch64_len])
    rw [hch64_len, show (sp + 0x1298#64) + BitVec.ofNat 64 64 = sp + 0x12d8#64 by rw [BitVec.add_assoc]; rfl, ← hbsCh_eq] at ha1
    have ha0 := ptsTo_append (addr := sp + 0x1290#64) (dq := .full) (bs1 := leBytes64 rb.x25) (bs2 := bsCh) (by simp [hlenCh])
    rw [Carbon.Pure.leBytes64_length, show (sp + 0x1290#64) + 8#64 = sp + 0x1298#64 by rw [BitVec.add_assoc]; rfl] at ha0
    change (ptsTo (sp + 0x1290#64) .full (leBytes64 rb.x25) ∗
      ptsTo (sp + 0x1298#64) .full ch64 ∗ ptsTo (sp + 0x12d8#64) .full (leBytes64 ch8w) ∗ HCh) ⊢ _
    exact Entails.trans (by sep_rw [ha1.symm, ha0.symm]; exact Entails.rfl)
      (hrecCh (sp + 0x1290#64) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hsrcFree : (ptsTo (sp + 0x30#64) .full bsVn ∗ ptsTo (sp + 0x590#64) .full bsV1 ∗ ptsTo (sp + 0xd90#64) .full bsCh) ⊢
      |==> (ptsToUninit (sp + 0x30#64) 0x30 ∗ ptsToUninit (sp + 0x590#64) 0xe0 ∗ ptsToUninit (sp + 0xd90#64) 0x48) := by
    have f1 : ptsTo (sp + 0x30#64) .full bsVn ⊢ |==> ptsToUninit (sp + 0x30#64) 0x30 := by simpa [hlenVn] using ptsTo_uninit_of_full (sp + 0x30#64) bsVn
    have f2 : ptsTo (sp + 0x590#64) .full bsV1 ⊢ |==> ptsToUninit (sp + 0x590#64) 0xe0 := by simpa [hlenV1] using ptsTo_uninit_of_full (sp + 0x590#64) bsV1
    have f3 : ptsTo (sp + 0xd90#64) .full bsCh ⊢ |==> ptsToUninit (sp + 0xd90#64) 0x48 := by simpa [hlenCh] using ptsTo_uninit_of_full (sp + 0xd90#64) bsCh
    exact Entails.trans (sepConj_mono f1 (Entails.trans (sepConj_mono f2 f3) (bupd_sepConj _ _))) (bupd_sepConj _ _)
  have hsrcVnBack := hsplitVn.symm
  have hsrcV1Back := hsplitV1.symm; dsimp only [toQChunks, qChunksPtsTo] at hsrcV1Back
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at hsrcV1Back
  have hsrcChBack := hsplitCh.symm; dsimp only [toQChunks, qChunksPtsTo] at hsrcChBack
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at hsrcChBack
  refine bupd_rest _ (hbupd := ?_) (hreach := hk _ vnW0
    (encodeSavedRegs_step hs0 (hsp := hr_sp.symm)) rfl rfl rfl rfl rfl hvn_iff hx25_iff)
  have hrecV1Dst := hrecV1 (sp + 0x12e0#64) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  let kept := ptsToUninit (sp + 0x10#64) 8 ∗ ptsToUninit (sp + 0x18#64) 8 ∗
    ptsToU64 (sp + 0x20#64) .full rb.x20 ∗
    OptVersionNegotiationPBOwn block (sp + 0x1260#64) .full newPb.versionNegotiation ∗
    OptChainPBOwn block (sp + 0x1290#64) .full newPb.chain ∗
    V1StatePBOwn block (sp + 0x12e0#64) .full v1Pb' ∗ frame
  refine Entails.trans ?_ (Entails.trans (sepConj_mono_left kept hsrcFree)
    (Entails.trans (bupd_frame_r _ kept) (bupd_mono (by dsimp only [kept, ptsToU64]; sep_perm))))
  sep_rw [← hfoldV1Dst, ← hfoldCh64Dst, hsrcVnBack, hsrcV1Back, hsrcChBack]
  sep_rw [hrepackVn, hfoldChDst, hrecV1Dst]; dsimp only [kept, ptsToU64]; sep_perm

set_option maxHeartbeats 400000 in
/-- Stage 1 (`0x1004..0x1388` / `0x15e8`) preserving `V1Word0Tag v1Pb' rAfter.x20` for Stage 2. -/
theorem step_len_and_alloc_1004_tag_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {B : CliSpqrSendBudgets} {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac}
    {stateBs tape : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack : Nat}
    {rb0 rb : MachineRegs} {newPb : PqRatchetState} {v1Pb' : V1State}
    {out : Send} {msgKey : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hlen_deps : SpqrSendEncodeMidLenDeps onExit pl ctx m.Block)
    (hphys : mallocPhysCost out.state.length ≤ encodePhysNeed)
    (hslots : mallocSlotsCost out.state.length ≤ encodeSlotsNeed)
    (hstack : Nat.max m.mallocStackNeed 96 ≤ calleeStack)
    (hk_none : ∀ (rAfter : MachineRegs) (bufPtr : BitVec 64) (physAfter slotsAfter : Nat),
      let sp := rb0.sp - 0x1f80#64
      newPb.versionNegotiation = none →
      Stage1Facts F K sretPtr stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack
        rb0 rb rAfter bufPtr physAfter slotsAfter newPb v1Pb' out msgKey →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x15e8#64)
        (ctx ∗ regsOwn rAfter ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x08 ∗
          ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr out.state.length [] ∗
          OptVersionNegotiationPBOwn m.Block (sp + 0x1260#64) .full newPb.versionNegotiation ∗
          OptChainPBOwn m.Block (sp + 0x1290#64) .full newPb.chain ∗
          V1StatePBOwn m.Block (sp + 0x12e0#64) .full v1Pb' ∗
          Stage2EpilogueFrame pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
            stateBs tape rb0 rb bufPtr physAfter slotsAfter out msgKey) post)
    (hk_some : ∀ (vn : VersionNegotiationPB) (rAfter : MachineRegs) (bufPtr : BitVec 64)
        (physAfter slotsAfter : Nat),
      let sp := rb0.sp - 0x1f80#64
      newPb.versionNegotiation = some vn → rAfter.x0 = bufPtr →
      Stage1Facts F K sretPtr stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack
        rb0 rb rAfter bufPtr physAfter slotsAfter newPb v1Pb' out msgKey →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1388#64)
        (ctx ∗ regsOwn rAfter ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x08 ∗
          ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr out.state.length [] ∗
          OptVersionNegotiationPBOwn m.Block (sp + 0x1260#64) .full (some vn) ∗
          OptChainPBOwn m.Block (sp + 0x1290#64) .full newPb.chain ∗
          V1StatePBOwn m.Block (sp + 0x12e0#64) .full v1Pb' ∗
          Stage2EpilogueFrame pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
            stateBs tape rb0 rb bufPtr physAfter slotsAfter out msgKey) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1004#64)
      (ctx ∗ SendEncodeAt1004 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
        calleeStack rb0 rb newPb v1Pb' out msgKey) post := by
  have hcode := ctx_spqr_send_code hctx; dsimp only [SendEncodeAt1004]
  rw [Carbon.sepExists_sepConj_right]; refine Reaches.exists_left fun physMid => ?_
  rw [Carbon.sepExists_sepConj_right]; refine Reaches.exists_left fun slotsMid => ?_
  rw [← sepConj_assoc, Carbon.sepConj_comm ctx _, sepConj_assoc]
  refine Reaches.pure_left fun ⟨hsp_rb, hsp0_al, hsp0_bnd, hsimd0, hx19_0, hx24_0, hx26_0,
    hx28_0, hx29_0, hsret_al, hsret_bnd, hx21_20, hinner, henc_eq, hlen31, hmsg_ne, hkey_eq,
    hsend_ok, henc_phys, henc_slots, hpa_sub, hsa_sub⟩ => ?_
  let sp := rb0.sp - 0x1f80#64
  have hsp_toNat : sp.toNat = rb0.sp.toNat - 0x1f80 := by
    dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hpos_len : 1 ≤ out.state.length := henc_eq ▸ encodeState_pos_of_v1 hinner
  have hsub_bnds := pqRatchetState_subbounds_of_lt (st := newPb) (B := 2 ^ 31) (by rw [henc_eq]; exact hlen31)
  have hpq_eq : pqRatchetStateEncodedLen newPb = out.state.length :=
    (pqRatchetStateEncodedLen_eq_encodeState_length newPb).1.trans (congrArg List.length henc_eq)
  have hs0 : EncodeSavedRegs rb0 rb rb sretPtr := ⟨hsp_rb, hx19_0, rfl, rfl, hx28_0, hx29_0, hsimd0⟩
  have hsplit1008 : ptsToUninit (sp + 0x1008#64) (0x1f20 - 0x1008) =
      (ptsToUninit (sp + 0x1008#64) (0x1260 - 0x1008) ∗ ptsToUninit (sp + 0x1260#64) 0x160 ∗
        ptsToUninit (sp + 0x13c0#64) (0x1f20 - 0x13c0)) := by
    rw [show (0x1f20 - 0x1008 : Nat) = (0x1260 - 0x1008) + (0x160 + (0x1f20 - 0x13c0)) by decide,
      ptsToUninit_split2 (sp + 0x1008#64) (0x1260 - 0x1008) _ (by decide),
      ptsToUninit_split2 _ 0x160 _ (by decide)]; simp only [BitVec.add_assoc]; rfl
  rw [hsplit1008]
  refine reaches_with_subAtom encSub1004Atom 0x1004 0 hcode encSub1004Atom_ok rfl ?_
  intro plSub ctxSub hsub; have _ : SepPersistent ctxSub := inferInstance
  have hno_ven : ∀ id off, plSub.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers
  let midTail : SepProp :=
    SplitMsgKeyVecOwn m.Block (sp + 0x08#64) (sp + 0x28#64) rb.x22 msgKey ∗
    ChainSlotAt0x60 m.Block sp rb.x23 ∗ ptsToUninit (sp + 0xb0#64) (0x590 - 0xb0) ∗
    SpqrByteVecOwn m.Block (sp + 0xff0#64) .full out.msg ∗
    ptsToUninit (sp + 0x1008#64) (0x1260 - 0x1008) ∗ ptsToUninit (sp + 0x13c0#64) (0x1f20 - 0x13c0) ∗
    SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗ ptsToUninit sretPtr 0x48 ∗
    RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
    CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape) (spqrSendTapeAfter F K stateBs tape)
  let restFrame : SepProp :=
    StackBelow sp calleeStack ∗ ptsToUninit sp 0x08 ∗ ptsToUninit (sp + 0x670#64) (0xd90 - 0x670) ∗
    ptsToUninit (sp + 0xdd8#64) (0xff0 - 0xdd8) ∗ midTail ∗ m.Heap physMid slotsMid
  refine Reaches.mono_pre (show _ ⊢ ctxSub ∗ regsOwn rb ∗ ptsToUninit (sp + 0x10#64) 0x18 ∗
      OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full newPb.versionNegotiation ∗
      V1StatePBOwn m.Block (sp + 0x590#64) .full v1Pb' ∗
      SplitOptChainPBOwn m.Block rb.x25 (sp + 0xd90#64) newPb.chain ∗
      ptsToUninit (sp + 0x1260#64) 0x160 ∗ restFrame by dsimp only [restFrame, midTail]; sep_perm) ?_
  refine step_reassemble_1004_to_10c0 newPb v1Pb' restFrame hsub rfl hsp_al hsp_top hs0 hx24_0
    hx26_0 fun rC0 vnW0 hsC0 hx22_C0 hx24_C0 hx25_C0 hx26_C0 hpst_C0 hvn_iff hx25_iff => ?_
  suffices h12a4 : ∀ (rA : MachineRegs), EncodeSavedRegs rb0 rb rA sretPtr →
      rA.x20 = BitVec.ofNat 64 (optVersionNegotiationPBFieldEncodedLen newPb.versionNegotiation) →
      rA.x22 = rb.x22 → rA.x24 = sp + 0x1260#64 → rA.x25 = rb.x25 → rA.x26 = vnW0 →
      Reaches onExit (plSub.atomAddr encSub1004Atom.id + 0x2a0#64)
        (ctxSub ∗ regsOwn rA ∗ ptsToUninit (sp + 0x10#64) 8 ∗ ptsToUninit (sp + 0x18#64) 8 ∗
          ptsToU64 (sp + 0x20#64) .full rb.x20 ∗ ptsToUninit (sp + 0x30#64) 0x30 ∗
          ptsToUninit (sp + 0x590#64) 0xe0 ∗ ptsToUninit (sp + 0xd90#64) 0x48 ∗
          OptVersionNegotiationPBOwn m.Block (sp + 0x1260#64) .full newPb.versionNegotiation ∗
          OptChainPBOwn m.Block (sp + 0x1290#64) .full newPb.chain ∗
          V1StatePBOwn m.Block (sp + 0x12e0#64) .full v1Pb' ∗ restFrame) post by
    have hrC0_sp : rC0.sp = sp := hsC0.1
    have hrC0_eq : rC0 = { rC0 with sp := sp, pstate := Carbon.addPState vnW0 1#64 } := by
      cases rC0; dsimp at hrC0_sp hpst_C0; subst hrC0_sp hpst_C0; rfl
    conv => arg 3; arg 2; arg 1; rw [hrC0_eq]
    sym_branch hbr_vn
    · have hvn_none : newPb.versionNegotiation = none := hvn_iff.mp hbr_vn; sym_steps to 0x2a0
      exact h12a4 _ (encodeSavedRegs_step hsC0 (hsp := hrC0_sp.symm))
        (by simp [hvn_none, optVersionNegotiationPBFieldEncodedLen]) hx22_C0 hx24_C0 hx25_C0 hx26_C0
    · cases hvn : newPb.versionNegotiation with
      | none => exact False.elim (Bool.eq_false_iff.mp hbr_vn (hvn_iff.mpr hvn))
      | some vn =>
        conv => arg 3; arg 2; arg 1; rw [← hrC0_eq]
        refine Reaches.mono_pre (Carbon.sepConj_mono_right ctxSub
          (Carbon.sepConj_mono_right _ (by sep_frame; exact Entails.rfl :
            _ ⊢ OptVersionNegotiationPBOwn m.Block (sp + 0x1260#64) .full (some vn) ∗ _))) ?_
        refine step_vn_encoded_len_10c4 vn _ hsub rfl hsp_al hsC0
          fun rNext hsN hx20N hx22N hx24N hx25N hx26N => Reaches.mono_pre (by rw [hvn]; sep_perm)
            (h12a4 rNext hsN (by rw [hvn]; exact hx20N)
              (hx22N.trans hx22_C0) (hx24N.trans hx24_C0) (hx25N.trans hx25_C0) (hx26N.trans hx26_C0))
  intro rA hsA hx20_A hx22_A hx24_A hx25_A hx26_A; dsimp only [restFrame]; have hrA_sp : rA.sp = sp := hsA.1
  conv => arg 3; arg 2; arg 1; rw [show rA = { rA with
      sp := sp, x20 := BitVec.ofNat 64 (optVersionNegotiationPBFieldEncodedLen newPb.versionNegotiation),
      x22 := rb.x22, x24 := sp + 0x1260#64, x25 := rb.x25, x26 := vnW0 } by
    cases rA; dsimp at hrA_sp hx20_A hx22_A hx24_A hx25_A hx26_A; subst hrA_sp hx20_A hx22_A hx24_A hx25_A hx26_A; rfl]
  sym_steps to 0x2a8
  suffices h12e8 : ∀ (rB : MachineRegs), EncodeSavedRegs rb0 rb rB sretPtr →
      rB.x8 = BitVec.ofNat 64 (optChainPBFieldEncodedLen newPb.chain) →
      rB.x20 = BitVec.ofNat 64 (optVersionNegotiationPBFieldEncodedLen newPb.versionNegotiation) →
      rB.x24 = sp + 0x1260#64 → rB.x25 = rb.x25 → rB.x26 = vnW0 →
      Reaches onExit (plSub.atomAddr encSub1004Atom.id + 0x2e4#64)
        (ctxSub ∗ regsOwn rB ∗ ptsToUninit (sp + 0x10#64) 8 ∗ ptsToU64 (sp + 0x18#64) .full rb.x22 ∗
          ptsToU64 (sp + 0x20#64) .full rb.x20 ∗ ptsToUninit (sp + 0x30#64) 0x30 ∗
          ptsToUninit (sp + 0x590#64) 0xe0 ∗ ptsToUninit (sp + 0xd90#64) 0x48 ∗
          OptVersionNegotiationPBOwn m.Block (sp + 0x1260#64) .full newPb.versionNegotiation ∗
          OptChainPBOwn m.Block (sp + 0x1290#64) .full newPb.chain ∗
          V1StatePBOwn m.Block (sp + 0x12e0#64) .full v1Pb' ∗ StackBelow sp calleeStack ∗
          ptsToUninit sp 0x08 ∗ ptsToUninit (sp + 0x670#64) (0xd90 - 0x670) ∗
          ptsToUninit (sp + 0xdd8#64) (0xff0 - 0xdd8) ∗ midTail ∗ m.Heap physMid slotsMid) post by
    sym_branch hbr_ch
    · have hch_none : newPb.chain = none := by
        apply hx25_iff.mp
        have h := congrArg (· - 1#64) (eq_of_beq (by simpa using hbr_ch) : rb.x25 + 1#64 = 0#64)
        rwa [BitVec.add_sub_cancel] at h
      sym_steps to 0x2e4
      exact reaches_perm_from_2nd (h12e8 _ (encodeSavedRegs_step hsA (hsp := hrA_sp.symm))
        (by simp [hch_none, optChainPBFieldEncodedLen]) rfl rfl rfl rfl) (by dsimp only [ptsToU64]; sep_perm)
    · cases hch : newPb.chain with
      | none => exfalso; simp [hx25_iff.mpr hch, vecNoneNicheWord] at hbr_ch
      | some ch =>
        have hch_lt31 := (hsub_bnds.2.2.1 ch hch).2; have hch_lt63 : ch.encodedLen < 2 ^ 63 := by omega
        have _hv2b0 := hno_ven encSub1004Atom.id 0x2b0; dsimp only [OptChainPBOwn]; sym_steps to 0x2b0
        sym_call (liftAtomOk encSub1004Atom 0x1004 (hlen_deps.enc_chain (sp + 0x1290#64) .full ch))
        refine reaches_pull_pure_4 fun hx0_ch => ?_
        have hs_ch := encodeSavedRegs_call (encodeSavedRegs_step hsA (hsp := hrA_sp.symm)) hcs
        have hr_ch_sp : rb_ret.sp = sp := hs_ch.1; rw [callee_saved_regs_eq hcs]
        conv => arg 3; arg 2; arg 1; rw [show rb_ret = { rb_ret with
            sp := sp, x0 := BitVec.ofNat 64 ch.encodedLen,
            x20 := BitVec.ofNat 64 (optVersionNegotiationPBFieldEncodedLen newPb.versionNegotiation),
            x24 := sp + 0x1260#64, x25 := rb.x25, x26 := vnW0 } by
          have hx20 := hcs.x20_eq; have hx24 := hcs.x24_eq; have hx25 := hcs.x25_eq; have hx26 := hcs.x26_eq
          cases rb_ret; dsimp at hr_ch_sp hx0_ch hx20 hx24 hx25 hx26; subst hr_ch_sp hx0_ch hx20 hx24 hx25 hx26; rfl]
        sym_steps to 0x2d8; sym_branch hbr_hi
        · have hx8_ch : BitVec.ofNat 64 ch.encodedLen +
              (((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 ch.encodedLen ||| 1#64)) ^^^ 63#64) +
                (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 ch.encodedLen ||| 1#64)) ^^^ 63#64) <<< 3 +
                73#64) >>> 6) + 1#64 = BitVec.ofNat 64 (optChainPBFieldEncodedLen (some ch)) := by
            rw [hw_clz_lsr6_eq_varintLen, msg_wrap_eq]
            have heq_ch := chainPB_encodedLen_eq_encode_length ch
            dsimp only [optChainPBFieldEncodedLen, optMsgFieldLen]; rw [heq_ch.1, heq_ch.2.1]
          refine reaches_perm_from_2nd
            (h12e8 _ (encodeSavedRegs_step hs_ch (hsp := hr_ch_sp.symm)) ?_ rfl rfl rfl rfl)
            (by rw [hch]; dsimp only [OptChainPBOwn, ptsToU64]; sep_perm)
          dsimp only; rw [hch]; exact hx8_ch
        · rw [hw_clz_lsr6_eq_varintLen] at hbr_hi
          have hvb := (varintLen_bounds (BitVec.ofNat 64 ch.encodedLen)).2
          exact False.elim (msg_wrap_hi_false (by omega) hbr_hi)
  intro rB hsB hx8_B hx20_B hx24_B hx25_B hx26_B; have hrB_sp : rB.sp = sp := hsB.1
  conv => arg 3; arg 2; arg 1; rw [show rB = { rB with
      sp := sp, x8 := BitVec.ofNat 64 (optChainPBFieldEncodedLen newPb.chain),
      x20 := BitVec.ofNat 64 (optVersionNegotiationPBFieldEncodedLen newPb.versionNegotiation),
      x24 := sp + 0x1260#64, x25 := rb.x25, x26 := vnW0 } by
    cases rB; dsimp at hrB_sp hx8_B hx20_B hx24_B hx25_B hx26_B; subst hrB_sp hx8_B hx20_B hx24_B hx25_B hx26_B; rfl]
  sym_steps to 0x2e8
  have hfit1 : optChainPBFieldEncodedLen newPb.chain +
      optVersionNegotiationPBFieldEncodedLen newPb.versionNegotiation < 2 ^ 64 := by
    unfold pqRatchetStateEncodedLen at hpq_eq; omega
  sym_branch hbr_hs1
  · exact False.elim (adds_ofNat_hs_false hfit1 hbr_hs1)
  · refine Reaches.mono_pre (Carbon.sepConj_mono_right ctxSub
      (Carbon.sepConj_mono_right _ (by sep_frame; exact Entails.rfl :
        _ ⊢ V1StatePBOwn m.Block (sp + 0x12e0#64) .full v1Pb' ∗ _))) ?_
    rw [pull3rd ctxSub]
    refine reaches_peek_v1State_word0_tag (sp + 0x12e0#64) .full v1Pb' Entails.rfl
      fun v1W0 restV1 hv1_tag hrepackV1 => ?_
    have hv1_ne3 := v1Word0Tag_add3_false hv1_tag
    rw [← sepConj_assoc (ptsToU64 _ _ _), ← pull3rd ctxSub]; sym_steps to 0x2f4; sym_branch hbr_v1
    · sym_steps to 0x304
      have _hv304 := hno_ven encSub1004Atom.id 0x304
      have hv1_lt31 := (hsub_bnds.2.2.2 v1Pb' hinner).2; have hv1_lt63 : v1Pb'.encodedLen < 2 ^ 63 := by omega
      refine Reaches.mono_pre (Carbon.sepConj_mono_right ctxSub (Carbon.sepConj_mono_right _
        (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsToU64 (sp + 0x12e0#64) .full v1W0 ∗ restV1) ∗ _)
          (sepConj_mono_left _ hrepackV1)))) ?_
      sym_call (liftAtomOk encSub1004Atom 0x1004 (hlen_deps.enc_v1 (sp + 0x12e0#64) .full v1Pb'))
      refine reaches_pull_pure_4 fun hx0_v1 => ?_
      have hs_v1 := encodeSavedRegs_call (encodeSavedRegs_step hsB (hsp := hrB_sp.symm)) hcs
      have hr_v1_sp : rb_ret.sp = sp := hs_v1.1; have hr_v1_x20 : rb_ret.x20 = v1W0 := hcs.x20_eq
      rw [callee_saved_regs_eq hcs]
      conv => arg 3; arg 2; arg 1; rw [show rb_ret = { rb_ret with
          sp := sp, x0 := BitVec.ofNat 64 v1Pb'.encodedLen, x20 := v1W0,
          x22 := BitVec.ofNat 64 (optVersionNegotiationPBFieldEncodedLen newPb.versionNegotiation +
            optChainPBFieldEncodedLen newPb.chain),
          x24 := sp + 0x1260#64, x25 := rb.x25, x26 := vnW0 } by
        have h22_eq : rb_ret.x22 = BitVec.ofNat 64 (optChainPBFieldEncodedLen newPb.chain) +
            BitVec.ofNat 64 (optVersionNegotiationPBFieldEncodedLen newPb.versionNegotiation) := hcs.x22_eq
        rw [ofNat_add_comm_eq] at h22_eq; cases hcs; cases rb_ret
        dsimp at hr_v1_sp hx0_v1 hr_v1_x20 h22_eq; subst hr_v1_sp hx0_v1 hr_v1_x20 h22_eq; congr]
      sym_steps to 0x32c; sym_branch hbr_ls2
      · rw [hw_clz_lsr6_eq_varintLen] at hbr_ls2
        have hvb := (varintLen_bounds (BitVec.ofNat 64 v1Pb'.encodedLen)).2
        exact False.elim (msg_wrap_ls_false (by omega) hbr_ls2)
      · have hx8_v1 : BitVec.ofNat 64 v1Pb'.encodedLen +
            (((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 v1Pb'.encodedLen ||| 1#64)) ^^^ 63#64) +
              (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 v1Pb'.encodedLen ||| 1#64)) ^^^ 63#64) <<< 3 +
              73#64) >>> 6) + 1#64 = BitVec.ofNat 64 (optPqRatchetInnerFieldEncodedLen newPb.inner) := by
          rw [hw_clz_lsr6_eq_varintLen, msg_wrap_eq, hinner]; rfl
        conv => arg 3; arg 2; arg 1; rw [hx8_v1]
        sym_steps to 0x334
        have hsum_tot : optVersionNegotiationPBFieldEncodedLen newPb.versionNegotiation +
            optChainPBFieldEncodedLen newPb.chain +
            optPqRatchetInnerFieldEncodedLen newPb.inner = out.state.length := hpq_eq
        sym_branch hbr_hs2
        · exact False.elim (adds_ofNat_hs_false (by omega) hbr_hs2)
        · conv => arg 3; arg 2; arg 1; rw [ofNat_add_comm_eq, hsum_tot]
          sym_branch hbr_tbz
          · sym_steps to 0x350; sym_branch hbr_cbz24
            · exact False.elim (ofNat_pos_eq_zero_false hpos_len (by omega) hbr_cbz24)
            · have _hv354 := hno_ven encSub1004Atom.id 0x354; have _hv364 := hno_ven encSub1004Atom.id 0x364
              sym_call (liftSymOk encSub1004Atom 0x1004 (deps.runtime.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx))
              have hs_sh := encodeSavedRegs_call (encodeSavedRegs_step hs_v1 (hsp := hr_v1_sp.symm)) hcs
              have hr_sh_sp : rb_ret.sp = sp := hs_sh.1; have hr_sh_x20 : rb_ret.x20 = v1W0 := hcs.x20_eq
              rw [callee_saved_regs_eq hcs]
              conv => arg 3; arg 2; arg 1; rw [show rb_ret = { rb_ret with
                  sp := sp, x20 := v1W0, x24 := BitVec.ofNat 64 out.state.length, x26 := vnW0 } by
                have hx24_sh := hcs.x24_eq; have hx26_sh := hcs.x26_eq
                cases rb_ret; dsimp at hr_sh_sp hr_sh_x20 hx24_sh hx26_sh
                subst hr_sh_sp hr_sh_x20 hx24_sh hx26_sh; rfl]
              sym_steps to 0x364
              have hreq_eq : (BitVec.ofNat 64 out.state.length).toNat = out.state.length := Nat.mod_eq_of_lt (by omega)
              have hmax_req : out.state.length ≤ MAX_MALLOC_REQ :=
                Nat.le_trans (Nat.le_of_lt hlen31) (by decide : 2 ^ 31 ≤ MAX_MALLOC_REQ)
              have hphys_req : mallocPhysCost (BitVec.ofNat 64 out.state.length).toNat ≤ physMid := by rw [hreq_eq]; omega
              have hslots_req : mallocSlotsCost (BitVec.ofNat 64 out.state.length).toNat ≤ slotsMid := by rw [hreq_eq]; omega
              sym_call (liftSymOk encSub1004Atom 0x1004 (deps.runtime.rust_alloc_ok m physMid slotsMid hrt_ctx hm_ctx))
              sym_open_inv as ⟨hbuf_nz, _, _, hbuf_bnd⟩; rw [hreq_eq] at hbuf_bnd ⊢
              have hs_al := encodeSavedRegs_call (encodeSavedRegs_step hs_sh (hsp := hr_sh_sp.symm)) hcs
              have hr_al_sp : rb_ret.sp = sp := hs_al.1; have hr_al_x20 : rb_ret.x20 = v1W0 := hcs.x20_eq
              rw [callee_saved_regs_eq hcs]
              conv => arg 3; arg 2; arg 1; rw [show rb_ret = { rb_ret with
                  sp := sp, x20 := v1W0, x24 := BitVec.ofNat 64 out.state.length, x26 := vnW0 } by
                have hx24_al := hcs.x24_eq; have hx26_al := hcs.x26_eq
                cases rb_ret; dsimp at hr_al_sp hr_al_x20 hx24_al hx26_al
                subst hr_al_sp hr_al_x20 hx24_al hx26_al; rfl]
              have hsplit590 : ptsToUninit (sp + 0x590#64) 0xe0 =
                  (ptsToUninit (sp + 0x590#64) 8 ∗ ptsToUninit (sp + 0x598#64) 8 ∗
                    ptsToUninit (sp + 0x5a0#64) 8 ∗ ptsToUninit (sp + 0x5a8#64) (0x670 - 0x5a8)) := by
                rw [show (0xe0 : Nat) = 8 + (8 + (8 + (0x670 - 0x5a8))) by decide,
                  ptsToUninit_split2 (sp + 0x590#64) 8 _ (by decide),
                  ptsToUninit_split2 _ 8 _ (by decide), ptsToUninit_split2 _ 8 _ (by decide)]
                simp only [BitVec.add_assoc]; rfl
              rw [hsplit590]
              refine reaches_merge_uninit (sp + 0xd90#64) 0x48 (0xff0 - 0xdd8) (by decide)
                (by sep_frame; exact Entails.rfl)
                (reaches_merge_uninit (sp + 0x670#64) (0xd90 - 0x670) (0xff0 - 0xd90) (by decide)
                  (by rw [show (sp + 0x670#64) + BitVec.ofNat 64 (0xd90 - 0x670) = sp + 0xd90#64 by
                    rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl)
                  (reaches_merge_uninit (sp + 0x5a8#64) (0x670 - 0x5a8) (0xff0 - 0x670) (by decide)
                    (by rw [show (sp + 0x5a8#64) + BitVec.ofNat 64 (0x670 - 0x5a8) = sp + 0x670#64 by
                      rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_))
              rw [show (0x670 - 0x5a8) + ((0xd90 - 0x670) + (0x48 + (0xff0 - 0xdd8))) =
                0xff0 - 0x5a8 by decide, ← pull3rd ctxSub]
              sym_steps to 0x368; sym_branch hbr_oom
              · exfalso; exact hbuf_nz (eq_of_beq hbr_oom)
              · sym_steps to 0x380
                have hpackCap : (ptsToU64 (sp + 0x590#64) .full (BitVec.ofNat 64 out.state.length) ∗
                    ptsToU64 (sp + 0x598#64) .full rb_ret.x0 ∗ ptsToU64 (sp + 0x5a0#64) .full 0#64 ∗
                    ptsToUninit rb_ret.x0 out.state.length) ⊢
                    SpqrByteVecCapOwn (sp + 0x590#64) rb_ret.x0 out.state.length [] := by
                  dsimp only [SpqrByteVecCapOwn]; have hc_ne : out.state.length ≠ 0 := by omega
                  simp only [hc_ne, ↓reduceIte, List.length_nil, Nat.sub_zero, BitVec.add_zero, ptsTo_nil, emp_sepConj]
                  exact pure_sepConj_intro_left ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
                    by omega, by omega, hbuf_nz, hbuf_bnd⟩ (by dsimp only [ptsToU64]; sep_perm)
                refine Reaches.mono_pre (Carbon.sepConj_mono_right ctxSub
                  (Carbon.sepConj_mono_right _ (Entails.trans
                    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl : _ ⊢
                      (ptsToU64 (sp + 0x590#64) .full (BitVec.ofNat 64 out.state.length) ∗
                        ptsToU64 (sp + 0x598#64) .full rb_ret.x0 ∗ ptsToU64 (sp + 0x5a0#64) .full 0#64 ∗
                        ptsToUninit rb_ret.x0 out.state.length) ∗ _) (sepConj_mono_left _ hpackCap)))) ?_
                sym_branch hbr_1384
                · refine exit_subAtom 0x15e8#64 (by
                    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
                  exact reaches_perm_from_2nd
                    (hk_none _ rb_ret.x0 (physMid - mallocPhysCost out.state.length)
                      (slotsMid - mallocSlotsCost out.state.length) (hvn_iff.mp hbr_1384)
                      ⟨encodeSavedRegs_step hs_al (hsp := hr_al_sp.symm), hv1_tag, rfl, hx25_iff,
                        hpos_len, hlen31, hbuf_nz, hbuf_bnd, by omega, by omega, hsp0_al, hsp0_bnd,
                        hsret_al, hsret_bnd, hx21_20, hinner, henc_eq, hmsg_ne, hkey_eq, hsend_ok⟩)
                    (by dsimp only [Stage2EpilogueFrame, midTail, ptsToU64]; sep_perm)
                · cases hvn : newPb.versionNegotiation with
                  | none => exact False.elim (Bool.eq_false_iff.mp hbr_1384 (hvn_iff.mpr hvn))
                  | some vn =>
                    refine exit_subAtom 0x1388#64 (by
                      dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
                    exact reaches_perm_from_2nd
                      (hk_some vn _ rb_ret.x0 (physMid - mallocPhysCost out.state.length)
                        (slotsMid - mallocSlotsCost out.state.length) hvn rfl
                        ⟨encodeSavedRegs_step hs_al (hsp := hr_al_sp.symm), hv1_tag, rfl, hx25_iff,
                          hpos_len, hlen31, hbuf_nz, hbuf_bnd, by omega, by omega, hsp0_al, hsp0_bnd,
                          hsret_al, hsret_bnd, hx21_20, hinner, henc_eq, hmsg_ne, hkey_eq, hsend_ok⟩)
                      (by rw [← hvn]; dsimp only [Stage2EpilogueFrame, midTail, ptsToU64]; sep_perm)
          · exfalso; rw [ofNat64_getLsbD_63_false (by omega)] at hbr_tbz; simp at hbr_tbz
    · exfalso; simp [bne, hv1_ne3] at hbr_v1

end LibsignalBinary.Proofs.Cli.SpqrSendStateEncode1
