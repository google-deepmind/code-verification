/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Protocol.SessionBuild1

/-!
# `SessionState::unacknowledged_pre_key_message_items` (`Protocol.SessionBuild4b`, `P067`)

`0-sorry` verification of `SessionState::unacknowledged_pre_key_message_items` (`0x26635c`, `82i`)
for [LibsignalBinary](../../../README.md),
`rfl`-identical to `Cli.ExtDepsProtocol2.sessionStateUnackItemsSpec` with concrete `unackEval`
and frame lemma `unackEval_clear_pqr`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild4b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches
  CodeAtomLoaded RODataAtomLoaded
  regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add
  sepExists_intro sepExists_elim sepConj_mono sepConj_mono_left sepConj_mono_right
  emp_sepConj pure_sepConj_intro_left pure_sepConj_elim_left pers_dup bupd_intro
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (PublicKey)
open LibsignalBinary.Proofs.Runtime.Defs (TimespecVal systemTimeAddPure)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym ProtocolPlacementCore ProtocolCoreCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolFmtAndErrRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord PublicKeyAt RustVecU8Own
  OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurvePubKeyResultOwn public_key_deserialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit
  SimdCsEq simdCsEq_refl simdCsEq_upd simdCsEq_v8_15 simdCsEq_step
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  OptPendingPreKeyU32Own SessionStructureU32Own
  sessionStructureU32Own_to_own sessionStructureOwn_none_eq_u32
)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  list_len8_expand list_len32_expand
  trunc8_zero zext64_trunc8 trunc32_zext64 trunc16_zext64
  le16_w16 le32_w32 le64_w64 w64_off8 deser_cases vec_slice_borrow
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_319Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_319AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_320AtomId
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36unacknowledged_pre_key_message_itemsAtom
)

/-! ## 1. Symbol, Return Envelope, Pure `unackEval`, & `AbiSpec`s (`rfl`-Aligned) -/

abbrev sessionUnackItemsAtom :=
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36unacknowledged_pre_key_message_itemsAtom

@[expose] def sessionStateUnackItemsSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36unacknowledged_pre_key_message_items"

/-- `8`-byte `Option<PreKeyId>` (`rfl`-identical to `Cli.ExtDepsTypes.OptPreKeyIdAt`). -/
@[expose] def OptPreKeyIdAt (ptr : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail4 : List (BitVec 8),
      ⌜ptr.toNat + 8 ≤ 2 ^ 64 ∧ tail4.length = 4⌝ ∗
      ptsToU32 ptr dq 0#32 ∗
      ptsTo (ptr + 4#64) dq tail4
  | some id =>
    ⌜ptr.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToU32 ptr dq 1#32 ∗
    ptsToU32 (ptr + 4#64) dq id

/-- Borrowed `UnacknowledgedPreKeyMessageItems<'a>` payload (`88 = 0x58` B, `align 8`;
`rfl`-identical to `Cli.ExtDepsProtocolLayout.UnackItemsVal`). -/
structure UnackItemsVal where
  preKeyId : Option (BitVec 32)
  kyberPreKeyId : Option (BitVec 32)
  tvSec : BitVec 64
  tvNsec : BitVec 32
  baseKey : PublicKey
  kyberCtSlice : Option (BitVec 64 × List (BitVec 8))
  signedPreKeyId : BitVec 32

/-- `88 = 0x58`-byte `Result<Option<UnacknowledgedPreKeyMessageItems<'a>>, InvalidSessionError>`
(`rfl`-identical to `Cli.ExtDepsProtocolLayout.UnackItemsResultOwn`). -/
@[expose] def UnackItemsResultOwn (sretPtr : BitVec 64)
    (res : Option (Option UnackItemsVal)) : SepProp :=
  match res with
  | some (some it) =>
    ∃ₛ padTs4 padEnd4 : List (BitVec 8),
      ⌜sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧ padTs4.length = 4 ∧ padEnd4.length = 4⌝ ∗
      OptPreKeyIdAt sretPtr .full it.preKeyId ∗
      OptPreKeyIdAt (sretPtr + 8#64) .full it.kyberPreKeyId ∗
      ptsToU64 (sretPtr + 0x10#64) .full it.tvSec ∗
      ptsToU32 (sretPtr + 0x18#64) .full it.tvNsec ∗
      ptsTo (sretPtr + 0x1c#64) .full padTs4 ∗
      PublicKeyAt (sretPtr + 0x20#64) .full it.baseKey ∗
      (match it.kyberCtSlice with
       | none =>
         ∃ₛ tail8 : List (BitVec 8),
           ⌜tail8.length = 8⌝ ∗
           ptsToU64 (sretPtr + 0x40#64) .full 0#64 ∗
           ptsTo (sretPtr + 0x48#64) .full tail8
       | some (ctPtr, ctBs) =>
         ⌜ctPtr ≠ 0#64 ∧ ctBs.length < 2 ^ 63 ∧ ctPtr.toNat + ctBs.length ≤ 2 ^ 64⌝ ∗
         ptsToU64 (sretPtr + 0x40#64) .full ctPtr ∗
         ptsToU64 (sretPtr + 0x48#64) .full (BitVec.ofNat 64 ctBs.length)) ∗
      ptsToU32 (sretPtr + 0x50#64) .full it.signedPreKeyId ∗
      ptsTo (sretPtr + 0x54#64) .full padEnd4
  | some none =>
    ∃ₛ tail84 : List (BitVec 8),
      ⌜sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧ tail84.length = 84⌝ ∗
      ptsToU32 sretPtr .full 2#32 ∗
      ptsTo (sretPtr + 4#64) .full tail84
  | none =>
    ∃ₛ pad4 tail64 : List (BitVec 8), ∃ₛ sPtr : BitVec 64, ∃ₛ sBs : List (BitVec 8),
      ⌜sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧ tail64.length = 64 ∧
        sPtr ≠ 0#64 ∧ sBs.length < 2 ^ 63 ∧ sPtr.toNat + sBs.length ≤ 2 ^ 64⌝ ∗
      ptsToU32 sretPtr .full 0xffffffff#32 ∗
      ptsTo (sretPtr + 4#64) .full pad4 ∗
      ptsToU64 (sretPtr + 8#64) .full sPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 sBs.length) ∗
      ptsTo (sretPtr + 24#64) .full tail64 ∗
      ptsTo sPtr .discarded sBs

/-- Concrete pure evaluator for `SessionState::unacknowledged_pre_key_message_items`. -/
@[expose] def unackEval (sd : ProtoSessionData) :
    Option (Option (Option (BitVec 32) × Option (BitVec 32) ×
      BitVec 64 × BitVec 32 × PublicKey × Option (List (BitVec 8)) × BitVec 32)) :=
  match sd.pendingPreKey with
  | none => some none
  | some p =>
    match PublicKey.deserialize p.baseKey with
    | .error _ => none
    | .ok bk =>
      some (some (p.preKeyId,
        sd.pendingKyberPreKey.map (·.preKeyId),
        p.timestamp, 0#32, bk,
        sd.pendingKyberPreKey.map (·.ciphertext),
        p.signedPreKeyId))

theorem unackEval_clear_pqr (sd : ProtoSessionData) :
    unackEval { sd with pqRatchetState := [] } = unackEval sd := rfl

/-- `SessionStructureU32Own` contract for `SessionState::unacknowledged_pre_key_message_items`. -/
@[expose] def sessionStateUnackItemsU32Spec (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 0x58 ∗ SessionStructureU32Own block selfPtr dq sd
  post := fun _ _ =>
    (match unackEval sd with
     | none => UnackItemsResultOwn sretPtr none ∗ SessionStructureU32Own block selfPtr dq sd
     | some none => UnackItemsResultOwn sretPtr (some none) ∗ SessionStructureU32Own block selfPtr dq sd
     | some (some (opkId, kpkId, tvSec, tvNsec, bk, none, spkId)) =>
       UnackItemsResultOwn sretPtr
         (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, none, spkId⟩)) ∗
       SessionStructureU32Own block selfPtr dq sd
     | some (some (opkId, kpkId, tvSec, tvNsec, bk, some ctBs, spkId)) =>
       ∃ₛ ctPtr : BitVec 64, ∃ₛ dqCt : Dfrac, ∃ₛ restore : SepProp,
         UnackItemsResultOwn sretPtr
           (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, some (ctPtr, ctBs), spkId⟩)) ∗
         ptsTo ctPtr dqCt ctBs ∗
         restore ∗
         ((ptsTo ctPtr dqCt ctBs ∗ restore) -∗ SessionStructureU32Own block selfPtr dq sd))

@[simp] theorem sessionStateUnackItemsU32Spec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (sn : Nat) :
    (sessionStateUnackItemsU32Spec block sretPtr selfPtr dq sd sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateUnackItemsU32Spec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (sn : Nat) :
    (sessionStateUnackItemsU32Spec block sretPtr selfPtr dq sd sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SessionState::unacknowledged_pre_key_message_items` (`rfl`-identical to
`Cli.ExtDepsProtocol2.sessionStateUnackItemsSpec`). -/
@[expose] def sessionStateUnackItemsSpec (block : BitVec 64 → Nat → SepProp)
    (evalFn : ProtoSessionData → Option (Option (Option (BitVec 32) × Option (BitVec 32) ×
      BitVec 64 × BitVec 32 × PublicKey × Option (List (BitVec 8)) × BitVec 32)))
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 0x58 ∗ SessionStructureOwn block selfPtr dq sd
  post := fun _ _ =>
    (match evalFn sd with
     | none => UnackItemsResultOwn sretPtr none ∗ SessionStructureOwn block selfPtr dq sd
     | some none => UnackItemsResultOwn sretPtr (some none) ∗ SessionStructureOwn block selfPtr dq sd
     | some (some (opkId, kpkId, tvSec, tvNsec, bk, none, spkId)) =>
       UnackItemsResultOwn sretPtr
         (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, none, spkId⟩)) ∗
       SessionStructureOwn block selfPtr dq sd
     | some (some (opkId, kpkId, tvSec, tvNsec, bk, some ctBs, spkId)) =>
       ∃ₛ ctPtr : BitVec 64, ∃ₛ dqCt : Dfrac, ∃ₛ restore : SepProp,
         UnackItemsResultOwn sretPtr
           (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, some (ctPtr, ctBs), spkId⟩)) ∗
         ptsTo ctPtr dqCt ctBs ∗
         restore ∗
         ((ptsTo ctPtr dqCt ctBs ∗ restore) -∗ SessionStructureOwn block selfPtr dq sd))

@[simp] theorem sessionStateUnackItemsSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (evalFn : ProtoSessionData → Option (Option (Option (BitVec 32) × Option (BitVec 32) ×
      BitVec 64 × BitVec 32 × PublicKey × Option (List (BitVec 8)) × BitVec 32)))
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (sn : Nat) :
    (sessionStateUnackItemsSpec block evalFn sretPtr selfPtr dq sd sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateUnackItemsSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (evalFn : ProtoSessionData → Option (Option (Option (BitVec 32) × Option (BitVec 32) ×
      BitVec 64 × BitVec 32 × PublicKey × Option (List (BitVec 8)) × BitVec 32)))
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (sn : Nat) :
    (sessionStateUnackItemsSpec block evalFn sretPtr selfPtr dq sd sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Pure & Byte-Slice Helpers -/

theorem reaches_push_past_ctx_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A ctx R rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ R ∗ A ∗ rest) post) :
    Reaches onExit pc (A ∗ ctx ∗ R ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) hk

theorem reaches_push3_past_ctx_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C ctx R rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ R ∗ A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ctx ∗ R ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) hk

theorem reaches_push4_past_ctx_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D ctx R rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ R ∗ A ∗ B ∗ C ∗ D ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ctx ∗ R ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) hk

theorem ofNat64_add_one_ne_zero {cap : Nat} (h63 : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; bv_omega

private theorem systemTimeAdd_epoch_secs (ts : BitVec 64) :
    systemTimeAddPure ⟨0#64, 0#32⟩ ts 0#32 = ⟨ts, 0#32⟩ := by
  have hlt : (0#32 : BitVec 32).toNat + (0#32 : BitVec 32).toNat < 1000000000 := by
    change 0 < 1000000000; omega
  dsimp only [systemTimeAddPure]
  simp only [hlt, ↓reduceIte, BitVec.zero_add]; rfl

private theorem list_len12_expand {bs : List (BitVec 8)} (h : bs.length = 12) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11,
      bs = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] := by
  rcases bs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5,
    _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rfl⟩

local macro "norm_slice" : tactic => `(tactic|
  (try conv in (ptsTo _ .full (Carbon.Pure.writeSlice _ _ _)) =>
    arg 3
    (conv =>
      arg 3
      dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
      (try simp only [trunc8_zero, trunc32_zext64, trunc16_zext64, zext64_trunc8,
        w64_off8, le16_w16, le32_w32, le64_w64, List.cons_append, List.nil_append]))
    dsimp only [Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
      List.drop, List.take, List.cons_append, List.nil_append]))

/-! ## 3. Shared `Ok(Some bk)` Write Continuation (`+0x07c..+0x144`) -/

set_option maxHeartbeats 400000 in
private theorem unack_ok_some_kp_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (rb rb1 : MachineRegs) (reqStack : Nat)
    (dq : Dfrac) (sd : ProtoSessionData) (p : ProtoPendingPreKeyData) (bk : PublicKey)
    (kp : DefsLayout.ProtoPendingKyberData) (wTag wId : BitVec 32) (CoreFrame PpkFrame : SepProp)
    (hpkb : sd.pendingKyberPreKey = some kp)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionUnackItemsAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bnd : 176 ≤ rb.sp.toNat) (hstack176 : 176 ≤ reqStack)
    (hsretAl : rb.x8.toNat % 8 = 0) (hsret88 : rb.x8.toNat + 0x58 ≤ 2 ^ 64)
    (hts63 : p.timestamp.toNat < 2 ^ 63)
    (hopk_id : ptsTo rb.x8 .full (leBytes32 wTag ++ leBytes32 wId) ⊢ OptPreKeyIdAt rb.x8 .full p.preKeyId)
    (hppk_repack :
      (CoreFrame ∗ RustVecU8Own block (rb.x0 + 0x78#64) dq sd.pqRatchetState ∗
       OptProtoChainOwn block (rb.x0 + 0x90#64) dq sd.senderChain ∗ PpkFrame ∗
       ptsToU64 (rb.x0 + 0x118#64) dq p.timestamp) ⊢
      (OptPendingKyberOwn block (rb.x0 + 0x128#64) dq sd.pendingKyberPreKey -∗
       SessionStructureU32Own block rb.x0 dq sd))
    (hrb1_sp : rb1.sp = rb.sp - 176#64) (hrb1_x29 : rb1.x29 = rb.sp - 176#64 + 96#64)
    (hrb1_x19 : rb1.x19 = rb.x8) (hrb1_x20 : rb1.x20 = rb.x0)
    (hrb1_x21 : rb1.x21 = p.signedPreKeyId.zeroExtend 64)
    (hrb1_x22 : rb1.x22 = wTag.zeroExtend 64) (hrb1_x23 : rb1.x23 = wId.zeroExtend 64)
    (hx27 : rb1.x27 = rb.x27) (hx28 : rb1.x28 = rb.x28) (hsimd1 : SimdCsEq rb rb1) :
    Reaches onExit (pl.atomAddr sessionUnackItemsAtom.id + 0x4c#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 176#64) (reqStack - 176) ∗
       ptsToUninit (rb.sp - 176#64) 4 ∗ ptsToUninit (rb.sp - 176#64 + 4#64) 12 ∗
       ptsToUninit (rb.sp - 176#64 + 16#64) 8 ∗ ptsToUninit (rb.sp - 176#64 + 24#64) 1 ∗
       ptsToUninit (rb.sp - 176#64 + 25#64) 7 ∗ ptsToUninit (rb.sp - 176#64 + 32#64) 16 ∗
       CurvePubKeyResultOwn (rb.sp - 176#64 + 48#64) .full (.ok bk) ∗
       ptsToUninit (rb.sp - 176#64 + 88#64) 8 ∗
       ptsTo (rb.sp - 176#64 + 96#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
       ptsTo (rb.sp - 176#64 + 112#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
       ptsTo (rb.sp - 176#64 + 128#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
       ptsTo (rb.sp - 176#64 + 144#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
       ptsTo (rb.sp - 176#64 + 160#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
       ptsToUninit rb.x8 0x58 ∗ CoreFrame ∗
       RustVecU8Own block (rb.x0 + 0x78#64) dq sd.pqRatchetState ∗
       OptProtoChainOwn block (rb.x0 + 0x90#64) dq sd.senderChain ∗ PpkFrame ∗
       ptsToU64 (rb.x0 + 0x118#64) dq p.timestamp ∗
       OptPendingKyberOwn block (rb.x0 + 0x128#64) dq (some kp))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp reqStack ∗
        (∃ₛ ctPtr : BitVec 64, ∃ₛ dqCt : Dfrac, ∃ₛ restore : SepProp,
          UnackItemsResultOwn rb.x8
            (some (some ⟨p.preKeyId, some kp.preKeyId, p.timestamp, 0#32, bk,
              some (ctPtr, kp.ciphertext), p.signedPreKeyId⟩)) ∗
          ptsTo ctPtr dqCt kp.ciphertext ∗ restore ∗
          ((ptsTo ctPtr dqCt kp.ciphertext ∗ restore) -∗
            SessionStructureU32Own block rb.x0 dq sd))) := by
  have hvbc := hpl.no_veneers sessionUnackItemsAtom.id 0xbc
  have hrb1_eta : rb1 = { rb1 with
      sp := rb.sp - 176#64, x29 := rb.sp - 176#64 + 96#64,
      x19 := rb.x8, x20 := rb.x0, x21 := p.signedPreKeyId.zeroExtend 64,
      x22 := wTag.zeroExtend 64, x23 := wId.zeroExtend 64,
      x27 := rb.x27, x28 := rb.x28 } := by
    cases rb1; subst_vars; rfl
  conv in (regsOwn rb1) => rw [hrb1_eta]
  dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
  sym_open_inv as ⟨pad7, _, hpad7, _⟩
  dsimp only [OptPendingKyberOwn]
  sym_open_inv as ⟨kbPad4, hkb32, hkbPad4⟩
  conv in (RustVecU8Own block (rb.x0 + 0x128#64) dq kp.ciphertext) => dsimp only [RustVecU8Own]
  sym_open_inv as ⟨capCt, ctPtr, hctHdr, hctLe, hct63, hctNe, hctBnd⟩
  rcases list_len32_expand bk.bytes.toList_length with
    ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
     p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, hbk_eq⟩
  rw [hbk_eq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  obtain ⟨hct_eq, hct_slice_bnd⟩ := vec_slice_borrow (block := block) (dq := dq) hctLe hctBnd
  sep_rw [Entails.of_eq hct_eq]
  refine reaches_mat_uninit (rb.sp - 176#64 + 4#64) 12 (by sep_frame; exact Entails.rfl) fun sc12 hsc12 => ?_
  rcases list_len12_expand hsc12 with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rfl⟩
  refine reaches_mat_uninit (rb.sp - 176#64 + 88#64) 8 (by sep_frame; exact Entails.rfl) fun sc8 hsc8 => ?_
  rcases list_len8_expand hsc8 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  rw [ptsToUninit_add (addr := rb.x8) (m := 8) (n := 80) (by decide),
      ptsToUninit_add (addr := rb.x8 + 8#64) (m := 8) (n := 72) (by decide),
      ptsToUninit_add (addr := rb.x8 + 8#64 + 8#64) (m := 8) (n := 64) (by decide),
      ptsToUninit_add (addr := rb.x8 + 8#64 + 8#64 + 8#64) (m := 4) (n := 60) (by decide),
      ptsToUninit_add (addr := rb.x8 + 8#64 + 8#64 + 8#64 + 4#64) (m := 36) (n := 24) (by decide),
      ptsToUninit_add (addr := rb.x8 + 8#64 + 8#64 + 8#64 + 4#64 + 36#64) (m := 16) (n := 8) (by decide),
      ptsToUninit_add (addr := rb.x8 + 8#64 + 8#64 + 8#64 + 4#64 + 36#64 + 16#64) (m := 4) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_mat_uninit (rb.x8 + 28#64) 36 (by sep_frame; exact Entails.rfl) fun out36 hout36 => ?_
  rcases out36 with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, out32⟩⟩⟩⟩ <;> try (simp at hout36; done)
  rcases list_len32_expand (bs := out32) (by simp at hout36; omega) with
    ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
     c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, rfl⟩
  refine reaches_mat_uninit (rb.x8 + 84#64) 4 (by sep_frame; exact Entails.rfl) fun padEnd4 hpe4 => ?_
  apply reaches_push4_past_ctx_regs
  apply reaches_push_past_ctx_regs
  sym_steps to 0x84
  sym_step; sym_step
  sym_chunk_steps (latch := false) to 0x94; norm_slice
  sym_chunk_steps (latch := false) to 0xa0; norm_slice
  sym_steps to 0xbc
  have hlt0 : (0#32 : BitVec 32).toNat + (0#32 : BitVec 32).toNat < 1000000000 := by
    change 0 < 1000000000; omega
  have hadd_pre : (⟨0#64, 0#32⟩ : TimespecVal).WellFormed ∧
      (0#32 : BitVec 32).toNat < 1000000000 ∧
      p.timestamp.toNat < 2 ^ 63 ∧
      (0#64 : BitVec 64).toInt + (p.timestamp.toNat : Int) +
        (if (0#32 : BitVec 32).toNat + (0#32 : BitVec 32).toNat < 1000000000 then 0 else 1) < 2 ^ 63 := by
    refine ⟨by change 0 < 1000000000; omega, by change 0 < 1000000000; omega, hts63, ?_⟩
    simp only [hlt0, ↓reduceIte]; change (0 : Int) + _ + 0 < 2 ^ 63; omega
  sym_call (rt.system_time_add_ok ⟨0#64, 0#32⟩ p.timestamp 0#32 hrt)
  have hcs_add := ‹CalleeSavedPreserved _ _›
  have hsimd2 := simdCsEq_step (simdCsEq_v8_15 hsimd1) hcs_add
  rw [systemTimeAdd_epoch_secs p.timestamp]
  sym_open_inv as ⟨hret_x0, hret_w1⟩
  sym_steps to 0xc4
  sym_branch heq
  · exfalso; rw [ofNat64_add_one_ne_zero hct63] at heq; cases heq
  · sym_steps to 0xe8
    sym_chunk_steps (latch := false) to 0xf4; norm_slice
    sym_chunk_steps (latch := false) to 0xf8; norm_slice
    sym_chunk_steps (latch := false) to 0x108; norm_slice
    sym_chunk_steps (latch := false) to 0x110; norm_slice
    sym_chunk_steps (latch := false) to 0x118; norm_slice
    sym_chunk_steps (latch := false) to 0x11c; norm_slice
    sym_chunk_steps (latch := false) to 0x120; norm_slice
    sym_chunk_steps (latch := false) to 0x124; norm_slice
    refine reaches_forget_ptsTo (rb.sp - 176#64 + 81#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
    apply reaches_push_past_ctx_regs
    sym_steps
    stack_frame join (rb.sp - 176#64)
    sym_stack_free
    rcases simdCsEq_v8_15 hsimd2 with ⟨dv8, dv9, dv10, dv11, dv12, dv13, dv14, dv15⟩
    sym_ret
    refine Entails.trans ?_ (bupd_intro _)
    let ctRem : SepProp :=
      if capCt = 0 then emp
      else if dq = .full then
        ptsToUninit (ctPtr + BitVec.ofNat 64 kp.ciphertext.length) (capCt - kp.ciphertext.length) ∗
        block ctPtr capCt
      else emp
    let restoreProp : SepProp :=
      CoreFrame ∗
      RustVecU8Own block (rb.x0 + 0x78#64) dq sd.pqRatchetState ∗
      OptProtoChainOwn block (rb.x0 + 0x90#64) dq sd.senderChain ∗
      PpkFrame ∗
      ptsToU64 (rb.x0 + 0x118#64) dq p.timestamp ∗
      ptsToU64 (rb.x0 + 296#64) dq (BitVec.ofNat 64 capCt) ∗
      ptsToU64 (rb.x0 + 304#64) dq ctPtr ∗
      ptsToU64 (rb.x0 + 312#64) dq (BitVec.ofNat 64 kp.ciphertext.length) ∗
      ctRem ∗
      ptsToU32 (rb.x0 + 320#64) dq kp.preKeyId ∗
      ptsTo (rb.x0 + 324#64) dq kbPad4
    refine Entails.trans ?_ (sepExists_intro (fun cp => ∃ₛ dqc, ∃ₛ r, _) ctPtr)
    refine Entails.trans ?_ (sepExists_intro (fun dqc => ∃ₛ r, _) dq)
    refine Entails.trans ?_ (sepExists_intro _ restoreProp)
    have hwand : (ptsTo ctPtr dq kp.ciphertext ∗ restoreProp) ⊢
        SessionStructureU32Own block rb.x0 dq sd := by
      dsimp only [restoreProp, ctRem]
      have hvec_ct : (ptsToU64 (rb.x0 + 296#64) dq (BitVec.ofNat 64 capCt) ∗
          ptsToU64 (rb.x0 + 304#64) dq ctPtr ∗
          ptsToU64 (rb.x0 + 312#64) dq (BitVec.ofNat 64 kp.ciphertext.length) ∗
          ptsTo ctPtr dq kp.ciphertext ∗ ctRem) ⊢
          RustVecU8Own block (rb.x0 + 0x128#64) dq kp.ciphertext := by
        dsimp only [RustVecU8Own, ctRem]
        refine Entails.trans ?_ (sepExists_intro _ capCt)
        refine Entails.trans ?_ (sepExists_intro _ ctPtr)
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [hct_eq, pure_eq_emp ⟨hctHdr, hctLe, hct63, hctNe, hctBnd⟩, emp_sepConj]; sep_perm
      sep_rw [hvec_ct]
      have hkb_some : (RustVecU8Own block (rb.x0 + 0x128#64) dq kp.ciphertext ∗
          ptsToU32 (rb.x0 + 320#64) dq kp.preKeyId ∗
          ptsTo (rb.x0 + 324#64) dq kbPad4) ⊢
          OptPendingKyberOwn block (rb.x0 + 0x128#64) dq sd.pendingKyberPreKey := by
        rw [hpkb]; dsimp only [OptPendingKyberOwn]
        refine Entails.trans ?_ (sepExists_intro _ kbPad4)
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [pure_eq_emp ⟨hkb32, hkbPad4⟩, emp_sepConj]; sep_perm
      sep_rw [hkb_some]
      exact Entails.trans (by sep_perm) (Carbon.sepImp_elim hppk_repack)
    have hwand_emp : emp ⊢
        ((ptsTo ctPtr dq kp.ciphertext ∗ restoreProp) -∗ SessionStructureU32Own block rb.x0 dq sd) :=
      Carbon.sepImp_intro (by rw [emp_sepConj]; exact hwand)
    dsimp only [UnackItemsResultOwn, PublicKeyAt]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun pt => ∃ₛ pe, _) [a0, a1, a2, a3]))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ padEnd4))
    have hout36_split : ptsTo (rb.x8 + 28#64) .full
        (a0 :: a1 :: a2 :: a3 :: [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
         p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) =
        (ptsTo (rb.x8 + 28#64) .full [a0, a1, a2, a3] ∗
         ptsTo (rb.x8 + 32#64) .full
           [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
            p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) := by
      change ptsTo _ .full ([a0, a1, a2, a3] ++ _) = _
      rw [ptsTo_append (by simp)]
      dsimp only [List.length_cons, List.length_nil]
      rw [show rb.x8 + 28#64 + BitVec.ofNat 64 4 = rb.x8 + 32#64 by bv_omega]
    rw [show ptsTo (rb.x8 + 28#64) .full _ = _ from hout36_split, ← hbk_eq]
    rw [hret_x0, hret_w1]
    sep_rw [hopk_id]
    have hkpk_some : ptsTo (rb.x8 + 8#64) .full
        (leBytes32 (BitVec.truncate 32 1#64) ++ leBytes32 kp.preKeyId) ⊢
        OptPreKeyIdAt (rb.x8 + 8#64) .full (some kp.preKeyId) := by
      dsimp only [OptPreKeyIdAt, ptsToU32]
      rw [ptsTo_append (by simp), pure_eq_emp (by bv_omega), emp_sepConj]
      simpa [BitVec.add_assoc, BitVec.reduceAdd] using Entails.rfl
    sep_rw [hkpk_some]
    have hct_some : ptsTo (rb.x8 + 64#64) .full
        (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 kp.ciphertext.length)) =
        (ptsToU64 (rb.x8 + 0x40#64) .full ctPtr ∗
         ptsToU64 (rb.x8 + 0x48#64) .full (BitVec.ofNat 64 kp.ciphertext.length)) := by
      dsimp only [ptsToU64]; rw [ptsTo_append (by simp)]
      simp [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hct_some]
    dsimp only [restoreProp, ctRem, ptsToU64, ptsToU32]
    rw [pure_eq_emp ⟨hsret88, rfl, hpe4⟩,
        pure_eq_emp (by bv_omega : (rb.x8 + 32#64).toNat + 32 ≤ 2 ^ 64),
        pure_eq_emp ⟨hctNe, by omega, hct_slice_bnd⟩]
    simp only [emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hwand_emp)))
    sep_cancel

set_option maxHeartbeats 400000 in
theorem unack_ok_some_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (rb rb1 : MachineRegs) (reqStack : Nat)
    (dq : Dfrac) (sd : ProtoSessionData) (p : ProtoPendingPreKeyData) (bk : PublicKey)
    (wTag wId : BitVec 32) (CoreFrame PpkFrame : SepProp)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionUnackItemsAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bnd : 176 ≤ rb.sp.toNat) (hstack176 : 176 ≤ reqStack)
    (hsretAl : rb.x8.toNat % 8 = 0) (hsret88 : rb.x8.toNat + 0x58 ≤ 2 ^ 64)
    (hts63 : p.timestamp.toNat < 2 ^ 63)
    (hopk_id : (ptsTo (rb.x8) .full (leBytes32 wTag ++ leBytes32 wId)) ⊢
      OptPreKeyIdAt rb.x8 .full p.preKeyId)
    (hppk_repack :
      (CoreFrame ∗
       RustVecU8Own block (rb.x0 + 0x78#64) dq sd.pqRatchetState ∗
       OptProtoChainOwn block (rb.x0 + 0x90#64) dq sd.senderChain ∗
       PpkFrame ∗
       ptsToU64 (rb.x0 + 0x118#64) dq p.timestamp) ⊢
      (OptPendingKyberOwn block (rb.x0 + 0x128#64) dq sd.pendingKyberPreKey -∗
       SessionStructureU32Own block rb.x0 dq sd))
    (hrb1_sp : rb1.sp = rb.sp - 176#64)
    (hrb1_x29 : rb1.x29 = rb.sp - 176#64 + 96#64)
    (hrb1_x19 : rb1.x19 = rb.x8)
    (hrb1_x20 : rb1.x20 = rb.x0)
    (hrb1_x21 : rb1.x21 = p.signedPreKeyId.zeroExtend 64)
    (hrb1_x22 : rb1.x22 = wTag.zeroExtend 64)
    (hrb1_x23 : rb1.x23 = wId.zeroExtend 64)
    (hx27 : rb1.x27 = rb.x27) (hx28 : rb1.x28 = rb.x28)
    (hsimd1 : SimdCsEq rb rb1) :
    Reaches onExit (pl.atomAddr sessionUnackItemsAtom.id + 0x4c#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 176#64) (reqStack - 176) ∗
       ptsToUninit (rb.sp - 176#64) 4 ∗
       ptsToUninit (rb.sp - 176#64 + 4#64) 12 ∗
       ptsToUninit (rb.sp - 176#64 + 16#64) 8 ∗
       ptsToUninit (rb.sp - 176#64 + 24#64) 1 ∗
       ptsToUninit (rb.sp - 176#64 + 25#64) 7 ∗
       ptsToUninit (rb.sp - 176#64 + 32#64) 16 ∗
       CurvePubKeyResultOwn (rb.sp - 176#64 + 48#64) .full (.ok bk) ∗
       ptsToUninit (rb.sp - 176#64 + 88#64) 8 ∗
       ptsTo (rb.sp - 176#64 + 96#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
       ptsTo (rb.sp - 176#64 + 112#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
       ptsTo (rb.sp - 176#64 + 128#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
       ptsTo (rb.sp - 176#64 + 144#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
       ptsTo (rb.sp - 176#64 + 160#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
       ptsToUninit rb.x8 0x58 ∗
       CoreFrame ∗
       RustVecU8Own block (rb.x0 + 0x78#64) dq sd.pqRatchetState ∗
       OptProtoChainOwn block (rb.x0 + 0x90#64) dq sd.senderChain ∗
       PpkFrame ∗
       ptsToU64 (rb.x0 + 0x118#64) dq p.timestamp ∗
       OptPendingKyberOwn block (rb.x0 + 0x128#64) dq sd.pendingKyberPreKey)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp reqStack ∗
        (match sd.pendingKyberPreKey with
         | none =>
           UnackItemsResultOwn rb.x8
             (some (some ⟨p.preKeyId, none, p.timestamp, 0#32, bk, none, p.signedPreKeyId⟩)) ∗
           SessionStructureU32Own block rb.x0 dq sd
         | some kp =>
           ∃ₛ ctPtr : BitVec 64, ∃ₛ dqCt : Dfrac, ∃ₛ restore : SepProp,
             UnackItemsResultOwn rb.x8
               (some (some ⟨p.preKeyId, some kp.preKeyId, p.timestamp, 0#32, bk,
                 some (ctPtr, kp.ciphertext), p.signedPreKeyId⟩)) ∗
             ptsTo ctPtr dqCt kp.ciphertext ∗
             restore ∗
             ((ptsTo ctPtr dqCt kp.ciphertext ∗ restore) -∗
               SessionStructureU32Own block rb.x0 dq sd))) := by
  cases hpkb : sd.pendingKyberPreKey with
  | some kp =>
    exact unack_ok_some_kp_tail block rb rb1 reqStack dq sd p bk kp wTag wId CoreFrame PpkFrame
      hpkb hpl rt hcode hrt hsp hsp_bnd hstack176 hsretAl hsret88 hts63
      hopk_id hppk_repack hrb1_sp hrb1_x29 hrb1_x19 hrb1_x20 hrb1_x21 hrb1_x22 hrb1_x23 hx27 hx28 hsimd1
  | none =>
    have hvbc := hpl.no_veneers sessionUnackItemsAtom.id 0xbc
    have hrb1_eta : rb1 = { rb1 with
        sp := rb.sp - 176#64, x29 := rb.sp - 176#64 + 96#64,
        x19 := rb.x8, x20 := rb.x0, x21 := p.signedPreKeyId.zeroExtend 64,
        x22 := wTag.zeroExtend 64, x23 := wId.zeroExtend 64,
        x27 := rb.x27, x28 := rb.x28 } := by
      cases rb1; subst_vars; rfl
    conv in (regsOwn rb1) => rw [hrb1_eta]
    dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
    sym_open_inv as ⟨pad7, _, hpad7, _⟩
    dsimp only [OptPendingKyberOwn]
    sym_open_inv as ⟨kbTail24, hkb32, hkbTail24⟩
    rcases list_len32_expand bk.bytes.toList_length with
      ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
       p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, hbk_eq⟩
    rw [hbk_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_mat_uninit (rb.sp - 176#64 + 4#64) 12 (by sep_frame; exact Entails.rfl) fun sc12 hsc12 => ?_
    rcases list_len12_expand hsc12 with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rfl⟩
    refine reaches_mat_uninit (rb.sp - 176#64 + 88#64) 8 (by sep_frame; exact Entails.rfl) fun sc8 hsc8 => ?_
    rcases list_len8_expand hsc8 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
    rw [ptsToUninit_add (addr := rb.x8) (m := 8) (n := 80) (by decide),
        ptsToUninit_add (addr := rb.x8 + 8#64) (m := 8) (n := 72) (by decide),
        ptsToUninit_add (addr := rb.x8 + 8#64 + 8#64) (m := 8) (n := 64) (by decide),
        ptsToUninit_add (addr := rb.x8 + 8#64 + 8#64 + 8#64) (m := 4) (n := 60) (by decide),
        ptsToUninit_add (addr := rb.x8 + 8#64 + 8#64 + 8#64 + 4#64) (m := 36) (n := 24) (by decide),
        ptsToUninit_add (addr := rb.x8 + 8#64 + 8#64 + 8#64 + 4#64 + 36#64) (m := 16) (n := 8) (by decide),
        ptsToUninit_add (addr := rb.x8 + 8#64 + 8#64 + 8#64 + 4#64 + 36#64 + 16#64) (m := 4) (n := 4) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_mat_uninit (rb.x8 + 28#64) 36 (by sep_frame; exact Entails.rfl) fun out36 hout36 => ?_
    rcases out36 with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, out32⟩⟩⟩⟩ <;> try (simp at hout36; done)
    rcases list_len32_expand (bs := out32) (by simp at hout36; omega) with
      ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
       c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, rfl⟩
    refine reaches_mat_uninit (rb.x8 + 84#64) 4 (by sep_frame; exact Entails.rfl) fun padEnd4 hpe4 => ?_
    apply reaches_push4_past_ctx_regs
    sym_steps to 0x84
    sym_step; sym_step
    sym_chunk_steps (latch := false) to 0x94; norm_slice
    sym_chunk_steps (latch := false) to 0xa0; norm_slice
    sym_steps to 0xbc
    have hlt0 : (0#32 : BitVec 32).toNat + (0#32 : BitVec 32).toNat < 1000000000 := by
      change 0 < 1000000000; omega
    have hadd_pre : (⟨0#64, 0#32⟩ : TimespecVal).WellFormed ∧
        (0#32 : BitVec 32).toNat < 1000000000 ∧
        p.timestamp.toNat < 2 ^ 63 ∧
        (0#64 : BitVec 64).toInt + (p.timestamp.toNat : Int) +
          (if (0#32 : BitVec 32).toNat + (0#32 : BitVec 32).toNat < 1000000000 then 0 else 1) < 2 ^ 63 := by
      refine ⟨by change 0 < 1000000000; omega, by change 0 < 1000000000; omega, hts63, ?_⟩
      simp only [hlt0, ↓reduceIte]; change (0 : Int) + _ + 0 < 2 ^ 63; omega
    sym_call (rt.system_time_add_ok ⟨0#64, 0#32⟩ p.timestamp 0#32 hrt)
    have hcs_add := ‹CalleeSavedPreserved _ _›
    have hsimd2 := simdCsEq_step (simdCsEq_v8_15 hsimd1) hcs_add
    rw [systemTimeAdd_epoch_secs p.timestamp]
    sym_open_inv as ⟨hret_x0, hret_w1⟩
    sym_steps to 0xc4
    sym_branch heq
    sym_chunk_steps (latch := false) to 0xf4; norm_slice
    sym_chunk_steps (latch := false) to 0xf8; norm_slice
    sym_chunk_steps (latch := false) to 0x108; norm_slice
    sym_chunk_steps (latch := false) to 0x110; norm_slice
    sym_chunk_steps (latch := false) to 0x118; norm_slice
    sym_chunk_steps (latch := false) to 0x11c; norm_slice
    sym_chunk_steps (latch := false) to 0x120; norm_slice
    sym_chunk_steps (latch := false) to 0x124; norm_slice
    refine reaches_forget_ptsTo (rb.sp - 176#64 + 81#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
    apply reaches_push_past_ctx_regs
    sym_steps
    stack_frame join (rb.sp - 176#64)
    sym_stack_free
    rcases simdCsEq_v8_15 hsimd2 with ⟨dv8, dv9, dv10, dv11, dv12, dv13, dv14, dv15⟩
    sym_ret
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [UnackItemsResultOwn, PublicKeyAt]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun pt => ∃ₛ pe, _) [a0, a1, a2, a3]))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ padEnd4))
    have hout36_split : ptsTo (rb.x8 + 28#64) .full
        (a0 :: a1 :: a2 :: a3 :: [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
         p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) =
        (ptsTo (rb.x8 + 28#64) .full [a0, a1, a2, a3] ∗
         ptsTo (rb.x8 + 32#64) .full
           [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
            p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) := by
      change ptsTo _ .full ([a0, a1, a2, a3] ++ _) = _
      rw [ptsTo_append (by simp)]
      dsimp only [List.length_cons, List.length_nil]
      rw [show rb.x8 + 28#64 + BitVec.ofNat 64 4 = rb.x8 + 32#64 by bv_omega]
    rw [show ptsTo (rb.x8 + 28#64) .full _ = _ from hout36_split, ← hbk_eq]
    rw [hret_x0, hret_w1]
    sep_rw [hopk_id]
    have hkpk_none : ptsTo (rb.x8 + 8#64) .full
        (leBytes32 (BitVec.truncate 32 0#64) ++ leBytes32 (BitVec.truncate 32 rb_ret.x10)) ⊢
        OptPreKeyIdAt (rb.x8 + 8#64) .full none := by
      dsimp only [OptPreKeyIdAt, ptsToU32]
      refine Entails.trans ?_ (sepExists_intro _ (leBytes32 (BitVec.truncate 32 rb_ret.x10)))
      rw [ptsTo_append (by simp), pure_eq_emp ⟨by bv_omega, by simp⟩, emp_sepConj]
      simpa [BitVec.add_assoc, BitVec.reduceAdd] using Entails.rfl
    sep_rw [hkpk_none]
    have hct_none : ptsTo (rb.x8 + 64#64) .full (leBytes64 0#64 ++ leBytes64 rb_ret.x9) ⊢
        ∃ₛ tail8 : List (BitVec 8), ⌜tail8.length = 8⌝ ∗
          ptsToU64 (rb.x8 + 0x40#64) .full 0#64 ∗ ptsTo (rb.x8 + 0x48#64) .full tail8 := by
      refine Entails.trans ?_ (sepExists_intro _ (leBytes64 rb_ret.x9))
      dsimp only [ptsToU64]; rw [ptsTo_append (by simp), pure_eq_emp (by simp), emp_sepConj]
      simpa [BitVec.add_assoc, BitVec.reduceAdd] using Entails.rfl
    sep_rw [hct_none]
    have hkb_repack : (ptsToU64 (rb.x0 + 296#64) dq vecNoneNicheWord ∗
        ptsTo (rb.x0 + 304#64) dq kbTail24) ⊢
        OptPendingKyberOwn block (rb.x0 + 0x128#64) dq sd.pendingKyberPreKey := by
      rw [hpkb]; dsimp only [OptPendingKyberOwn]
      refine Entails.trans ?_ (sepExists_intro _ kbTail24)
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [pure_eq_emp ⟨hkb32, hkbTail24⟩, emp_sepConj]; sep_perm
    sep_rw [hkb_repack]
    sep_rw [Carbon.sepImp_elim hppk_repack]
    dsimp only [ptsToU64, ptsToU32]
    rw [pure_eq_emp ⟨hsret88, rfl, hpe4⟩, emp_sepConj, pure_eq_emp (by bv_omega), emp_sepConj]
    sep_cancel

end LibsignalBinary.Proofs.Protocol.SessionBuild4b
