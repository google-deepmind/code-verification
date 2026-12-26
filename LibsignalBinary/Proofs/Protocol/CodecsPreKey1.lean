/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5PreKey01Decomp

/-!
# `PreKeyRecord::key_pair` & `PreKeyRecord::deserialize` Specs (`Protocol.CodecsPreKey1`)

Defines `preKeyRecordKeyPairSpec` and `preKeyRecordDeserializeSpec` (`rfl`-aligned with
`Cli.ExtDepsProtocol1` and `Cli.StoresSpecs`) and proves `0-sorry` `AbiCallOk` for `P049`
`PreKeyRecord::key_pair` (`preKeyRecordKeyPairSym`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPreKey1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp SepPersistent
  Entails Reaches CodeAtomLoaded emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add
  sepExists_intro sepExists_mono sepConj_assoc sepConj_mono
  pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (Val MemW)
open ProofLib.Arm64.V4 (FrameChunksAbLayout)
open ProofLib.Arm64.V5 (Arm64ExtCallee abiCallOk_of_midFn_ext_sret_first aapcs64GprVals)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (SignalProtocolError PublicKey KeyPair djbType)
open CryptoVerification.RecordCodecs (PreKeyRecord)
open LibsignalBinary.Generated.Protocol (
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pairAtom
)
open GeneratedLean.VDec.ProtoV5PreKey01Decomp (
  protoPreKey01_ccTable protoPreKey01_hints protoPreKey01_l2 protoPreKey01_lowerSoundWith
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag RustVecU8Own KeyPairAt PublicKeyAt PrivateKeyAt
  PreKeyRecordOwn SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurveKeyPairResultOwn CurveKeyPairSerdeResultOwn curveKeyPairDecode
  curveKeyPairFromPubPrivSym curveKeyPairFromPubPrivSpec
  curve_key_pair_from_public_and_private_sym_ok
)

/-! ## 1. Mangled Symbols, Heap Budgets, & `AbiSpec`s (`rfl`-Aligned with `Cli`) -/

@[expose] def preKeyRecordDeserializeSym : String :=
  "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord11deserialize"

@[expose] def preKeyRecordKeyPairSym : String :=
  "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pair"

/-- `FILE_CAP = 2 ^ 21 = 2,097,152` B (`rfl`-identical to `Cli.IoDefs.FILE_CAP`). -/
@[expose] def FILE_CAP : Nat := 2097152

/-- Per-growth physical-memory ceiling (`rfl`-identical to `Cli.IoDefs.IO_STEP_PHYS`). -/
@[expose] def IO_STEP_PHYS : Nat := 2200000

/-- Per-growth `vaSlots` ceiling (`rfl`-identical to `Cli.IoDefs.IO_STEP_SLOTS`). -/
@[expose] def IO_STEP_SLOTS : Nat := 36

/-- Record decode physical budget (`rfl`-identical to `Cli.StoresDefs.DECODE_SPK_PHYS`). -/
@[expose] def DECODE_SPK_PHYS : Nat := (2 * FILE_CAP + 8) * IO_STEP_PHYS

/-- Record decode `vaSlots` budget (`rfl`-identical to `Cli.StoresDefs.DECODE_SPK_SLOTS`). -/
@[expose] def DECODE_SPK_SLOTS : Nat := (2 * FILE_CAP + 8) * IO_STEP_SLOTS

/-- `56`-byte `Result<PreKeyRecord, SPE>` (`rfl`-identical to `Cli.StoresDefs.PreKeyRecordResultOwn`). -/
@[expose] def PreKeyRecordResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (res : Except SignalProtocolError PreKeyRecord) : SepProp :=
  match res with
  | .ok rec =>
    PreKeyRecordOwn block sretPtr .full rec.preKey.publicKey rec.preKey.privateKey rec.preKey.id
  | .error err =>
    ⌜sretPtr.toNat + 56 ≤ 2 ^ 64⌝ ∗
    ptsToU64 sretPtr .full vecNoneNicheWord ∗
    SignalProtocolErrorOwn block (sretPtr + 8#64) .full err

/-- `PreKeyRecord::key_pair(recPtr @ x0, sretPtr @ x8 : 72 B)` (`rfl`-identical to
`Cli.ExtDepsProtocol1.preKeyRecordKeyPairSpec`). -/
@[expose] def preKeyRecordKeyPairSpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (pubBs privBs : List (BitVec 8)) (preKeyId : BitVec 32) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = recPtr ∧ sretPtr.toNat + 72 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 72 ∗ PreKeyRecordOwn block recPtr dqRec pubBs privBs preKeyId
  post := fun _ _ =>
    CurveKeyPairSerdeResultOwn block sretPtr .full (curveKeyPairDecode pubBs privBs) ∗
    PreKeyRecordOwn block recPtr dqRec pubBs privBs preKeyId

#derive_abi_frames preKeyRecordKeyPairSpec

/-- `PreKeyRecord::deserialize(sretPtr @ x8 : 56 B, slicePtr @ x0, sliceLen @ x1)`
(budget-parameterized `(physNeed, slotsNeed, stackNeed)` contract synced with `Cli.StoresSpecs`). -/
@[expose] def preKeyRecordDeserializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 56 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PreKeyRecordResultOwn m.Block sretPtr (PreKeyRecord.deserialize bs) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa

#derive_abi_frames preKeyRecordDeserializeSpec

/-! ## 2. `P049` `PreKeyRecord::key_pair` (`preKeyRecordKeyPairSym`, `75i`, ProofLib V5) -/

private theorem uninit_72_serde_err {p : BitVec 64} :
    ptsToUninit p 72 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 8 ∗
       ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 32 ∗ ptsToUninit (p + 56#64) 16) := by
  rw [ptsToUninit_add (addr := p) (m := 1) (n := 71) (by decide +kernel),
    ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 64) (by decide +kernel),
    ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 8) (n := 56) (by decide +kernel),
    ptsToUninit_add (addr := p + 1#64 + 7#64 + 8#64) (m := 8) (n := 48) (by decide +kernel),
    ptsToUninit_add (addr := p + 1#64 + 7#64 + 8#64 + 8#64) (m := 32) (n := 16) (by decide +kernel)]
  simp only [BitVec.add_assoc]; rfl

private theorem ptsTo_cons_split {p p' : BitVec 64} {b : BitVec 8} {rest : List (BitVec 8)}
    (hp' : p + 1#64 = p') (hlen : 1 + rest.length ≤ 2 ^ 64) :
    ptsTo p .full (b :: rest) = (ptsToU8 p .full b ∗ ptsTo p' .full rest) := by
  subst hp'; dsimp only [ptsToU8]
  change ptsTo p .full ([b] ++ rest) = _
  rw [ptsTo_append (by simpa using hlen), List.length_singleton]

private theorem leBytes64_badKeyType (t : BitVec 8) :
    leBytes64 (1#64 ||| (t.zeroExtend 64 <<< 8)) = [1#8, t, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
  revert t; decide +kernel

private theorem serde_err_post_intro {block : BitVec 64 → Nat → SepProp}
    {sretPtr : BitVec 64} {w2 : BitVec 64} {pad7 mid32 tail16 : List (BitVec 8)}
    {err : SignalProtocolError} (tag : Nat)
    (hsret72 : sretPtr.toNat + 72 ≤ 2 ^ 64)
    (hpad7 : pad7.length = 7) (hmid32 : mid32.length = 32) (htail16 : tail16.length = 16)
    (htag : isSpeCopyTag tag = true := by decide +kernel) (hne : tag ≠ 23 := by decide +kernel)
    (hm : ∀ rv, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err := by exact fun _ h => h) :
    (ptsTo sretPtr .full [1#8] ∗ ptsTo (sretPtr + 16#64) .full (leBytes64 w2) ∗
     ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) ∗
     ptsTo (sretPtr + 1#64) .full pad7 ∗ ptsTo (sretPtr + 24#64) .full mid32 ∗
     ptsTo (sretPtr + 56#64) .full tail16) ⊢
    CurveKeyPairSerdeResultOwn block sretPtr .full (.error err) := by
  dsimp only [CurveKeyPairSerdeResultOwn, SignalProtocolErrorOwn, ptsToU8]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  refine pure_sepConj_intro_left ⟨hsret72, hpad7, htail16⟩ ?_
  have hspe : (ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 w2) ∗ ptsTo (sretPtr + 24#64) .full mid32) ⊢
      ∃ₛ rv, ⌜SpeMatchesModel rv err⌝ ∗
        SignalProtocolErrorValOwn block (sretPtr + 8#64) .full rv := by
    refine Entails.trans ?_ (sepExists_intro _ (.copy tag (leBytes64 w2 ++ mid32)))
    refine pure_sepConj_intro_left (hm _ (fun _ h => by injection h with h'; exact hne h')) ?_
    dsimp only [SignalProtocolErrorValOwn, ptsToU64]
    refine pure_sepConj_intro_left ⟨by bv_omega, htag, by simp [Arm64.leBytes64, hmid32]⟩ ?_
    rw [ptsTo_append (bs1 := leBytes64 w2) (by simp [Arm64.leBytes64, hmid32])]
    have hlen8 : (leBytes64 w2).length = 8 := rfl
    rw [hlen8]; simp only [BitVec.add_assoc]; sep_cancel
  sep_rw [hspe]; sep_cancel

private theorem curveKeyPairDecode_cases (pubBs privBs : List (BitVec 8)) :
    (∃ kp, curveKeyPairDecode pubBs privBs = .ok kp) ∨
      curveKeyPairDecode pubBs privBs = .error .noKeyTypeIdentifier ∨
      (∃ t, curveKeyPairDecode pubBs privBs = .error (.badKeyType t)) ∨
      (∃ n, curveKeyPairDecode pubBs privBs = .error (.badKeyLength n)) := by
  unfold curveKeyPairDecode PublicKey.deserialize; cases pubBs with
  | nil => exact Or.inr (Or.inl rfl)
  | cons b0 rest =>
    by_cases hb0 : b0 = djbType
    · subst hb0; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; by_cases h32 : 32 ≤ rest.length
      · simp only [h32, ↓reduceDIte]; by_cases hp : privBs.length = 32
        · simp only [hp, ↓reduceDIte]; exact Or.inl ⟨_, rfl⟩
        · simp only [hp, ↓reduceDIte]; exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
      · simp only [h32, ↓reduceDIte]; exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
    · simp only [ne_eq, hb0, not_false_eq_true, ↓reduceIte]; exact Or.inr (Or.inr (Or.inl ⟨b0, rfl⟩))

private def VecU8TailOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
  (if cap = 0 then emp
   else if dq = .full then
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
   else emp)

private theorem rustVecU8_expose (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧
          bs.length < 2 ^ 63 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗ ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr dq bs ∗ VecU8TailOwn block hdrPtr bufPtr dq cap bs := by
  dsimp only [RustVecU8Own, VecU8TailOwn]
  refine sepExists_mono fun cap => sepExists_mono fun bufPtr =>
    pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, by omega, by omega⟩ ?_
  by_cases hc : cap = 0
  · subst hc; have h0 : bs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h2)
    subst h0; simp only [↓reduceIte, ptsTo_nil]; sep_perm
  · simp only [hc, ↓reduceIte]; sep_perm

private theorem rustVecU8_repack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8))
    (hhdr24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hbsCap : bs.length ≤ cap)
    (hcap63 : cap < 2 ^ 63) (hbufNe : bufPtr ≠ 0#64) (hbufCap : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗ ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr dq bs ∗ VecU8TailOwn block hdrPtr bufPtr dq cap bs) ⊢
      RustVecU8Own block hdrPtr dq bs := by
  dsimp only [RustVecU8Own, VecU8TailOwn]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap⟩ ?_
  by_cases hc : cap = 0
  · subst hc; have h0 : bs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hbsCap)
    subst h0; simp only [↓reduceIte, ptsTo_nil]; sep_perm
  · simp only [hc, ↓reduceIte]; sep_perm

private def kpFromPubPrivPre (dqRec : Dfrac) (pubBs privBs : List (BitVec 8))
    (sretPtr : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [pubPtr, pubLen, privPtr, privLen] =>
    ⌜pubLen = BitVec.ofNat 64 pubBs.length ∧ privLen = BitVec.ofNat 64 privBs.length ∧
      pubBs.length < 2 ^ 63 ∧ privBs.length < 2 ^ 63 ∧
      sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pubPtr.toNat + pubBs.length ≤ 2 ^ 64 ∧
      privPtr.toNat + privBs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 72 ∗ ptsTo pubPtr dqRec pubBs ∗ ptsTo privPtr dqRec privBs
  | _ => ⌜False⌝

private def kpFromPubPrivPost (dqRec : Dfrac) (pubBs privBs : List (BitVec 8))
    (sretPtr : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [pubPtr, _, privPtr, _] =>
    CurveKeyPairResultOwn sretPtr .full (curveKeyPairDecode pubBs privBs) ∗
    ptsTo pubPtr dqRec pubBs ∗ ptsTo privPtr dqRec privBs
  | _ => ⌜False⌝

private theorem kp_from_pub_priv_poly_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqRec : Dfrac) (pubBs privBs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.symAddr curveKeyPairFromPubPrivSym) ctx
      ⟨192, fun rb => kpFromPubPrivPre dqRec pubBs privBs rb.x8 (aapcs64GprVals 4 rb),
        fun rb _ => kpFromPubPrivPost dqRec pubBs privBs rb.x8 (aapcs64GprVals 4 rb)⟩ := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  have h := (AbiCallOk.def_iff.mp (curve_key_pair_from_public_and_private_sym_ok (onExit := onExit)
    rb.x8 rb.x0 rb.x2 dqRec dqRec pubBs privBs hpl hcore hlog hlog_align hlog_bnd)) rb cap hsp hcap
  refine Reaches.mono_pre ?_ h
  dsimp only [kpFromPubPrivPre, curveKeyPairFromPubPrivSpec, aapcs64GprVals]
  refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ?_
  exact pure_sepConj_intro_left ⟨rfl, rfl, h1, rfl, h2, h3, h4, h5, h6, h7⟩ Entails.rfl

private theorem frameChunks_prekey01_ab1 {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout protoPreKey01_hints.frameSize protoPreKey01_hints.chunks ab) :
    ab 1 = ab 0 + 104#64 := by
  rcases hab with ⟨sp0, _, rfl⟩
  change sp0 + (-8#64) = sp0 + (-112#64) + 104#64
  bv_omega

private theorem getElem_copy_hit {α : Type _} {dst src dst' : List α} {off srcOff len i : Nat}
    (heq : dst.take off ++ (src.drop srcOff).take len ++ dst.drop (off + len) = dst')
    (hsrc : srcOff + len ≤ src.length) (hdst : off + len ≤ dst.length)
    (hlo : off ≤ i) (hhi : i < off + len) (hi' : i < dst'.length) :
    dst'[i]'hi' = src[srcOff + (i - off)]'(by omega) := by
  subst heq
  have ht : (dst.take off).length = off := by simp; omega
  have hs : ((src.drop srcOff).take len).length = len := by simp; omega
  rw [List.getElem_append_left (by simp [ht, hs]; omega), List.getElem_append_right (by omega)]
  simp [ht, List.getElem_take, List.getElem_drop]

private theorem getElem_copy_miss {α : Type _} {dst src dst' : List α} {off srcOff len i : Nat}
    (heq : dst.take off ++ (src.drop srcOff).take len ++ dst.drop (off + len) = dst')
    (hsrc : srcOff + len ≤ src.length) (hdst : off + len ≤ dst.length)
    (hout : i < off ∨ off + len ≤ i) (hi' : i < dst'.length) :
    dst'[i]'hi' = dst[i]'(by
      subst heq; simp [show ((src.drop srcOff).take len).length = len by simp; omega] at hi'; omega) := by
  subst heq
  have ht : (dst.take off).length = off := by simp; omega
  have hs : ((src.drop srcOff).take len).length = len := by simp; omega
  rcases hout with h1 | h2
  · rw [List.getElem_append_left (by simp [ht, hs]; omega), List.getElem_append_left (by omega), List.getElem_take]
  · rw [List.getElem_append_right (by simp [ht, hs]; omega), List.getElem_drop]; congr 1; simp [ht, hs]; omega

private theorem step_store_slice0 {prog : ProofLib.Core.V5.MidProg}
    {ext : ProofLib.Arm64.V4.Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect ProofLib.Arm64.V4.arm64V4Arch.DivW) → Prop}
    {P F : SepProp} {w : MemW} {addrVar valVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {base : BitVec 64} {bs newBs : List (BitVec 8)}
    (hPull : P ⊢ ptsTo base .full bs ∗ F) (hAddr : (ProofLib.V4.envGet env addrVar).as64 = base)
    (hVal : Val.encodeLE w (ProofLib.V4.envGet env valVar) = newBs)
    (hNewLen : newBs.length = w.bytes) (hBound : w.bytes ≤ bs.length)
    (hCont : (ptsTo base .full (newBs ++ bs.drop w.bytes) ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased prog ext cfg onExit)
        .erased ext cfg ab onExit rest env k) :
    P ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased prog ext cfg onExit)
      .erased ext cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  Entails.trans hPull
    (ProofLib.Core.V5.wpOps_store_slice0_erased
      (A := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased prog ext cfg onExit)
      hAddr hVal hNewLen hBound rfl hCont)

private theorem block4_copy_ok {prog : ProofLib.Core.V5.MidProg}
    {ext : ProofLib.Arm64.V4.Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect ProofLib.Arm64.V4.arm64V4Arch.DivW) → Prop}
    {sretPtr : BitVec 64} {kp : KeyPair} {sc0 sc1 out65 : List (BitVec 8)} {F : SepProp}
    (hab1 : ab 1 = ab 0 + 104#64) (hsc0 : sc0.length = 8) (hsc1 : sc1.length = 8) (hout65 : out65.length = 65)
    (hRet : ∀ (in73' sc1' : List (BitVec 8)), in73'.length = 73 → sc1'.length = 8 →
      (ptsTo (ab 0) .full in73' ∗ ptsTo (ab 1) .full sc1' ∗
       ptsTo sretPtr .full ([0#8] ++ (kp.publicKey.bytes.toList ++ kp.privateKey.bytes.toList)) ∗ F) ⊢
      post []) :
    (ptsTo (ab 0) .full (sc0 ++ [0#8] ++ kp.publicKey.bytes.toList ++ kp.privateKey.bytes.toList) ∗
     ptsTo (ab 1) .full sc1 ∗ ptsTo sretPtr .full out65 ∗ F) ⊢
    ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased prog ext cfg onExit)
      .erased ext cfg protoPreKey01_l2 ab post tailPost onExit 4
      [Val.int .w64 sretPtr, Val.int .w64 (ab 0 + 80#64)] := by
  have hab_fp : ab 0 + 80#64 = ab 1 - 24#64 := by rw [hab1]; bv_omega
  rw [hab_fp]
  generalize hin73_eq : sc0 ++ [0#8] ++ kp.publicKey.bytes.toList ++ kp.privateKey.bytes.toList = in73
  have hin73_len : in73.length = 73 := by
    subst hin73_eq; simp [hsc0, kp.publicKey.bytes.toList_length, kp.privateKey.bytes.toList_length]
  prog_enter
  prog_steps
  rw [Val.encodeLE_decodeLE .w32 (by simp [MemW.bytes, hin73_len]), List.take_zero, List.nil_append, Nat.zero_add]
  generalize hsc1_1 : (in73.drop 9).take 4 ++ sc1.drop 4 = sc1_1
  have hsc1_1_len : sc1_1.length = 8 := by subst hsc1_1; simp [hin73_len, hsc1]
  prog_steps
  rw [Val.encodeLE_decodeLE .w32 (by simp [MemW.bytes, hin73_len]),
      Val.encodeLE_decodeLE .w32 (by simp [MemW.bytes, hin73_len]),
      List.take_zero, List.nil_append, Nat.zero_add]
  generalize hsc1_2 : sc1_1.take 3 ++ (in73.drop 12).take 4 ++ sc1_1.drop (3 + 4) = sc1_2
  have hsc1_2_len : sc1_2.length = 8 := by subst hsc1_2; simp [hin73_len, hsc1_1_len]
  generalize hin73_1 : (in73.drop 18).take 4 ++ in73.drop 4 = in73_1
  have hin73_1_len : in73_1.length = 73 := by subst hin73_1; simp [hin73_len]
  prog_steps; rw [Val.encodeLE_decodeLE .w16 (by simp [MemW.bytes, hin73_len])]
  generalize hin73_2 : in73_1.take 4 ++ (in73.drop 22).take 2 ++ in73_1.drop (4 + 2) = hin73_2'
  have hin73_2_len : hin73_2'.length = 73 := by subst hin73_2; simp [hin73_len, hin73_1_len]
  prog_steps; rw [Val.encodeLE_decodeLE .w32 (by simp [MemW.bytes, hsc1_2_len])]
  generalize hout1 : out65.take 1 ++ (sc1_2.drop 0).take 4 ++ out65.drop (1 + 4) = out1
  have hout1_len : out1.length = 65 := by subst hout1; simp [hout65, hsc1_2_len]
  prog_steps; rw [Val.encodeLE_decodeLE .w128 (by simp [MemW.bytes, hin73_len])]
  generalize hout2 : out1.take 49 ++ (in73.drop 57).take 16 ++ out1.drop (49 + 16) = out2
  have hout2_len : out2.length = 65 := by subst hout2; simp [hout1_len, hin73_len]
  prog_steps; rw [Val.encodeLE_decodeLE .w32 (by simp [MemW.bytes, hsc1_2_len])]
  generalize hout3 : out2.take 4 ++ (sc1_2.drop 3).take 4 ++ out2.drop (4 + 4) = out3
  have hout3_len : out3.length = 65 := by subst hout3; simp [hout2_len, hsc1_2_len]
  prog_steps; rw [Val.encodeLE_decodeLE .w16 (by simp [MemW.bytes, hin73_2_len])]
  generalize hout4 : out3.take 8 ++ (hin73_2'.drop 16).take 2 ++ out3.drop (8 + 2) = out4
  have hout4_len : out4.length = 65 := by subst hout4; simp [hout3_len, hin73_2_len]
  prog_steps; rw [Val.encodeLE_decodeLE .w32 (by simp [MemW.bytes, hin73_2_len])]
  generalize hout5 : out4.take 10 ++ (hin73_2'.drop 0).take 4 ++ out4.drop (10 + 4) = out5
  have hout5_len : out5.length = 65 := by subst hout5; simp [hout4_len, hin73_2_len]
  prog_steps; rw [Val.encodeLE_decodeLE .w128 (by simp [MemW.bytes, hin73_2_len])]
  generalize hout6 : out5.take 40 ++ (hin73_2'.drop 48).take 16 ++ out5.drop (40 + 16) = out6
  have hout6_len : out6.length = 65 := by subst hout6; simp [hout5_len, hin73_2_len]
  prog_steps; rw [Val.encodeLE_decodeLE .w128 (by simp [MemW.bytes, hin73_2_len])]
  generalize hout7 : out6.take 24 ++ (hin73_2'.drop 32).take 16 ++ out6.drop (24 + 16) = out7
  have hout7_len : out7.length = 65 := by subst hout7; simp [hout6_len, hin73_2_len]
  prog_steps; rw [Val.encodeLE_decodeLE .w16 (by simp [MemW.bytes, hin73_2_len])]
  generalize hout8 : out7.take 14 ++ (hin73_2'.drop 4).take 2 ++ out7.drop (14 + 2) = out8
  have hout8_len : out8.length = 65 := by subst hout8; simp [hout7_len, hin73_2_len]
  prog_steps; rw [Val.encodeLE_decodeLE .w64 (by simp [MemW.bytes, hin73_2_len])]
  generalize hout9 : out8.take 16 ++ (hin73_2'.drop 24).take 8 ++ out8.drop (16 + 8) = out9
  have hout9_len : out9.length = 65 := by subst hout9; simp [hout8_len, hin73_2_len]
  refine step_store_slice0 (base := sretPtr) (bs := out9) (newBs := [0#8])
    (by sep_cancel; exact Entails.rfl) rfl rfl rfl (by simp [MemW.bytes, hout9_len]) ?_
  dsimp only [MemW.bytes]
  prog_steps
  have hout_eq : [0#8] ++ out9.drop 1 =
      [0#8] ++ (kp.publicKey.bytes.toList ++ kp.privateKey.bytes.toList) := by
    have hpk := kp.publicKey.bytes.toList_length
    have hsk := kp.privateKey.bytes.toList_length
    have hsc1_2_get : ∀ j (hj : j < 7), sc1_2[j]'(by omega) = in73[9 + j]'(by omega) := by
      intro j hj; by_cases h3 : j < 3
      · rw [getElem_copy_miss hsc1_2 (by omega) (by omega) (Or.inl h3),
          getElem_copy_hit (off := 0) (by simpa using hsc1_1) (by omega) (by omega) (by omega) (by omega)]; rfl
      · rw [getElem_copy_hit hsc1_2 (by omega) (by omega) (by omega) (by omega)]; congr 1; omega
    have hin73_2_lo : ∀ j (hj : j < 6), hin73_2'[j]'(by omega) = in73[18 + j]'(by omega) := by
      intro j hj; by_cases h4 : j < 4
      · rw [getElem_copy_miss hin73_2 (by omega) (by omega) (Or.inl h4),
          getElem_copy_hit (off := 0) (by simpa using hin73_1) (by omega) (by omega) (by omega) h4]; rfl
      · rw [getElem_copy_hit hin73_2 (by omega) (by omega) (by omega) hj]; congr 1; omega
    have hin73_2_hi : ∀ j (hj : 8 ≤ j) (hj' : j < 73), hin73_2'[j]'(by omega) = in73[j]'(by omega) := fun j hj hj' => by
      rw [getElem_copy_miss hin73_2 (by omega) (by omega) (Or.inr (by omega)),
        getElem_copy_miss (off := 0) (by simpa using hin73_1) (by omega) (by omega) (Or.inr (by omega))]
    have hin73_rhs : ∀ j (hj : j < 65),
        in73[8 + j]'(by omega) =
          ([0#8] ++ (kp.publicKey.bytes.toList ++ kp.privateKey.bytes.toList))[j]'(by simp [hpk, hsk]; omega) := by
      intro j hj
      have h3 : in73 = sc0 ++ ([0#8] ++ (kp.publicKey.bytes.toList ++ kp.privateKey.bytes.toList)) := by
        rw [← hin73_eq]; simp [List.append_assoc]
      cases h3; rw [List.getElem_append_right (by omega)]; congr 1; omega
    refine List.ext_getElem (by simp [hout9_len, hpk, hsk]) fun i hi1 hi2 => ?_
    have hi : i < 65 := by simp [hout9_len] at hi1; omega
    by_cases h0 : i = 0
    · subst h0; rfl
    have hL : ([0#8] ++ out9.drop 1)[i]'hi1 = out9[i]'(by omega) := by
      rw [List.getElem_append_right (by simp; omega), List.getElem_drop]; simp only [List.length_singleton]; congr 1; omega
    rw [hL, ← hin73_rhs i hi]
    by_cases h16 : 16 ≤ i ∧ i < 24
    · rw [getElem_copy_hit hout9 (by omega) (by omega) h16.1 h16.2, hin73_2_hi _ (by omega) (by omega)]; congr 1; omega
    rw [getElem_copy_miss hout9 (by omega) (by omega) (by omega)]
    by_cases h14 : 14 ≤ i ∧ i < 16
    · rw [getElem_copy_hit hout8 (by omega) (by omega) h14.1 h14.2, hin73_2_lo _ (by omega)]; congr 1; omega
    rw [getElem_copy_miss hout8 (by omega) (by omega) (by omega)]
    by_cases h24 : 24 ≤ i ∧ i < 40
    · rw [getElem_copy_hit hout7 (by omega) (by omega) h24.1 h24.2, hin73_2_hi _ (by omega) (by omega)]; congr 1; omega
    rw [getElem_copy_miss hout7 (by omega) (by omega) (by omega)]
    by_cases h40 : 40 ≤ i ∧ i < 56
    · rw [getElem_copy_hit hout6 (by omega) (by omega) h40.1 h40.2, hin73_2_hi _ (by omega) (by omega)]; congr 1; omega
    rw [getElem_copy_miss hout6 (by omega) (by omega) (by omega)]
    by_cases h10 : 10 ≤ i ∧ i < 14
    · rw [getElem_copy_hit hout5 (by omega) (by omega) h10.1 h10.2, hin73_2_lo _ (by omega)]; congr 1; omega
    rw [getElem_copy_miss hout5 (by omega) (by omega) (by omega)]
    by_cases h8 : 8 ≤ i ∧ i < 10
    · rw [getElem_copy_hit hout4 (by omega) (by omega) h8.1 h8.2, hin73_2_hi _ (by omega) (by omega)]; congr 1; omega
    rw [getElem_copy_miss hout4 (by omega) (by omega) (by omega)]
    by_cases h4 : 4 ≤ i ∧ i < 8
    · rw [getElem_copy_hit hout3 (by omega) (by omega) h4.1 h4.2, hsc1_2_get _ (by omega)]; congr 1; omega
    rw [getElem_copy_miss hout3 (by omega) (by omega) (by omega)]
    by_cases h49 : 49 ≤ i
    · rw [getElem_copy_hit hout2 (by omega) (by omega) h49 (by omega)]; congr 1; omega
    rw [getElem_copy_miss hout2 (by omega) (by omega) (by omega)]
    rw [getElem_copy_hit hout1 (by omega) (by omega) (by omega) (by omega), hsc1_2_get _ (by omega)]; congr 1; omega
  rw [hout_eq]
  exact Entails.trans (by sep_cancel) (hRet hin73_2' sc1_2 hin73_2_len hsc1_2_len)

private theorem preKeyRecordOwn_elim (block : BitVec 64 → Nat → SepProp)
    (recPtr : BitVec 64) (dqRec : Dfrac) (pubBs privBs : List (BitVec 8)) (preKeyId : BitVec 32) :
    PreKeyRecordOwn block recPtr dqRec pubBs privBs preKeyId ⊢
      ∃ₛ recPad : List (BitVec 8), ⌜recPtr.toNat + 56 ≤ 2 ^ 64 ∧ recPad.length = 4⌝ ∗
        RustVecU8Own block recPtr dqRec pubBs ∗ RustVecU8Own block (recPtr + 24#64) dqRec privBs ∗
        ptsToU32 (recPtr + 48#64) dqRec preKeyId ∗ ptsTo (recPtr + 52#64) dqRec recPad :=
  Entails.rfl

private theorem preKeyRecordOwn_intro (block : BitVec 64 → Nat → SepProp)
    (recPtr : BitVec 64) (dqRec : Dfrac) (pubBs privBs : List (BitVec 8))
    (preKeyId : BitVec 32) (recPad : List (BitVec 8))
    (hrec56 : recPtr.toNat + 56 ≤ 2 ^ 64) (hrecPad : recPad.length = 4) :
    (RustVecU8Own block recPtr dqRec pubBs ∗ RustVecU8Own block (recPtr + 24#64) dqRec privBs ∗
     ptsToU32 (recPtr + 48#64) dqRec preKeyId ∗ ptsTo (recPtr + 52#64) dqRec recPad) ⊢
    PreKeyRecordOwn block recPtr dqRec pubBs privBs preKeyId := by
  unfold PreKeyRecordOwn
  refine Entails.trans ?_ (sepExists_intro _ recPad)
  exact pure_sepConj_intro_left ⟨hrec56, hrecPad⟩ Entails.rfl

theorem pre_key_record_key_pair_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (pubBs privBs : List (BitVec 8)) (preKeyId : BitVec 32)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pairAtom.id)
      ctx (preKeyRecordKeyPairSpec block sretPtr recPtr dqRec pubBs privBs preKeyId 304) := by
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pairAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pairAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  have hkp := kp_from_pub_priv_poly_ok (onExit := onExit) dqRec pubBs privBs hpl hcore hlog hlog_align hlog_bnd
  let callees : List (Arm64ExtCallee onExit ctx protoPreKey01_ccTable .sysv) :=
    [Arm64ExtCallee.ofAbiCallOkSret (ccTable := protoPreKey01_ccTable) 0 1 4
      (pl.symAddr curveKeyPairFromPubPrivSym)
      (kpFromPubPrivPre dqRec pubBs privBs) (kpFromPubPrivPost dqRec pubBs privBs)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hkp (by decide +kernel)]
  refine abiCallOk_of_midFn_ext_sret_first (ccTable := protoPreKey01_ccTable) 1 0 1 protoPreKey01_l2
    callees 304
    (fun s xs => match xs with
      | [r] => ⌜s = sretPtr ∧ r = recPtr ∧ sretPtr.toNat + 72 ≤ 2 ^ 64⌝ ∗
          ptsToUninit sretPtr 72 ∗ PreKeyRecordOwn block recPtr dqRec pubBs privBs preKeyId
      | _ => ⌜False⌝)
    (fun _ _ => CurveKeyPairSerdeResultOwn block sretPtr .full (curveKeyPairDecode pubBs privBs) ∗
      PreKeyRecordOwn block recPtr dqRec pubBs privBs preKeyId)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls => by
      refine protoPreKey01_lowerSoundWith onExit pl ctx envCtx 192
        (fun d => Arm64ExtCallee.stackOf 1 304 callees d.sym)
        hcode hven
        (by intro d hd; simp [protoPreKey01_hints] at hd; subst hd; exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls ?_)
      intro d hd; simp [protoPreKey01_hints] at hd; subst hd
      refine ⟨rfl, rfl, ?_⟩
      simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOkSret, curveKeyPairFromPubPrivSym])
    ?_ (by decide +kernel) (by rfl) (Nat.le_refl _)
    (hNodup := by simp [callees, Arm64ExtCallee.ofAbiCallOkSret])
    (hSelfNotIn := by simp [callees, Arm64ExtCallee.ofAbiCallOkSret])
  intro s xs hLen
  match xs with
  | [r] =>
      prog_inline; intro ab hab
      have hab1 : ab 1 = ab 0 + 104#64 := frameChunks_prekey01_ab1 hab
      prog_alloca_split (ab 0) into [8, 72]
      ipm enter as [[hCtx, [pure hPrePure, hsret, hRecIn]], [pure hab0Bnd, [hAb0Lo, hAb0Hi], pure hab1Bnd, hAb1, _]]
      rcases hPrePure with ⟨hs, hr, hsret72⟩; subst s r
      ipm have exists recPad, [pure hRecPure, hPubVec, hPrivVec, hId, hRecPad] consuming hRecIn by
        preKeyRecordOwn_elim block recPtr dqRec pubBs privBs preKeyId
      rcases hRecPure with ⟨hrec56, hrecPad⟩
      ipm have exists pubCap, exists pubPtr, [pure hPubPure, hPubPtr, hPubLen, hPubBuf, hPubTail] consuming hPubVec by rustVecU8_expose block recPtr dqRec pubBs
      rcases hPubPure with ⟨hpub24, hpubCap, hpubCap63, hpubNe, hpubCapBd, hpub63, hpub_bnd⟩
      ipm have exists privCap, exists privPtr, [pure hPrivPure, hPrivPtr, hPrivLen, hPrivBuf, hPrivTail] consuming hPrivVec by rustVecU8_expose block (recPtr + 24#64) dqRec privBs
      rcases hPrivPure with ⟨hpriv24, hprivCap, hprivCap63, hprivNe, hprivCapBd, hpriv63, hpriv_bnd⟩
      ipm exit
      have hprivOff8 : (recPtr + 24#64) + 8#64 = recPtr + 32#64 := by bv_omega
      have hprivOff16 : (recPtr + 24#64) + 16#64 = recPtr + 40#64 := by bv_omega
      rw [hprivOff8, hprivOff16]
      prog_enter
      prog_steps_block
      prog_ext_call! => _
      · exact ⟨rfl, rfl, hpub63, hpriv63, by bv_omega, hpub_bnd, hpriv_bnd⟩
      -- Repack `PreKeyRecordOwn` once before splitting into the 4 result cases.
      rw [← hprivOff8, ← hprivOff16]
      ipm enter as [[hRes, hPubBuf, hPrivBuf], _, [[[[[[[[[[[_, hSret], hAb0Lo], hAb1], hId], hRecPad], hPubPtr], hPubLen], hPubTail], hPrivPtr], hPrivLen], hPrivTail]]
      ipm have hPubVec consuming [hPubPtr, hPubLen, hPubBuf, hPubTail] by
        rustVecU8_repack block recPtr pubPtr dqRec pubCap pubBs hpub24 hpubCap hpubCap63 hpubNe hpubCapBd
      ipm have hPrivVec consuming [hPrivPtr, hPrivLen, hPrivBuf, hPrivTail] by
        rustVecU8_repack block (recPtr + 24#64) privPtr dqRec privCap privBs hpriv24 hprivCap hprivCap63 hprivNe hprivCapBd
      ipm have hRec consuming [hPubVec, hPrivVec, hId, hRecPad] by
        preKeyRecordOwn_intro block recPtr dqRec pubBs privBs preKeyId recPad hrec56 hrecPad
      have hab0_16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_omega
      have hab0_24 : ab 0 + 8#64 + 16#64 = ab 0 + 24#64 := by bv_omega
      rcases curveKeyPairDecode_cases pubBs privBs with ⟨kp, hdec⟩ | herr
      · -- Case 1: `.ok kp` (Block 4: 65-byte copy)
        rw [hdec]
        dsimp only [CurveKeyPairResultOwn, KeyPairAt, PublicKeyAt, PrivateKeyAt]
        ipm have exists pad7_in, [pure hInP, hInTag, [pure _, [pure _, hInPub], pure _, hInPriv], hInPad7] from hyp hRes
        rcases hInP with ⟨_, hpad_in⟩
        rw [ptsToUninit_add (addr := sretPtr) (m := 65) (n := 7) (by decide +kernel)]
        ipm exit
        prog_pure
        prog_materialize (ab 0); intro sc0 hsc0
        prog_materialize (ab (0 + 1)); intro sc1 hsc1
        prog_materialize sretPtr; intro out65 hout65
        prog_materialize (sretPtr + 65#64); intro pad7 hpad7
        prog_steps_block
        have hin73 : (ptsTo (ab 0) .full sc0 ∗ ptsToU8 (ab 0 + 8#64) .full 0#8 ∗
            ptsTo (ab 0 + 8#64 + 1#64) .full kp.publicKey.bytes.toList ∗
            ptsTo (ab 0 + 8#64 + 1#64 + 32#64) .full kp.privateKey.bytes.toList) =
            ptsTo (ab 0) .full (sc0 ++ [0#8] ++ kp.publicKey.bytes.toList ++ kp.privateKey.bytes.toList) := by
          dsimp only [ptsToU8]
          have hpk := kp.publicKey.bytes.toList_length; have hsk := kp.privateKey.bytes.toList_length
          rw [ptsTo_append (by simp [hsc0, hpk, hsk]), ptsTo_append (by simp [hsc0, hpk]), ptsTo_append (by simp [hsc0])]
          simp only [List.length_append, List.length_singleton, hsc0, hpk, BitVec.add_assoc, sepConj_assoc]; rfl
        sep_rw [Entails.of_eq hin73]
        refine Entails.trans (by sep_cancel; exact Entails.rfl)
          (block4_copy_ok (ab := ab) (sretPtr := sretPtr) (kp := kp) (sc0 := sc0) (sc1 := sc1) (out65 := out65)
            hab1 hsc0 hsc1 hout65 fun in73' sc1' hin73'_len hsc1'_len => ?_)
        prog_reclaim
        have hout_split : ptsTo sretPtr .full ([0#8] ++ (kp.publicKey.bytes.toList ++ kp.privateKey.bytes.toList)) =
            (ptsToU8 sretPtr .full 0#8 ∗ ptsTo (sretPtr + 1#64) .full kp.publicKey.bytes.toList ∗
             ptsTo (sretPtr + 1#64 + 32#64) .full kp.privateKey.bytes.toList) := by
          dsimp only [ptsToU8]
          have hpk := kp.publicKey.bytes.toList_length; have hsk := kp.privateKey.bytes.toList_length
          rw [ptsTo_append (by simp [hpk, hsk]), List.length_singleton, ptsTo_append (by simp [hpk, hsk]), hpk]
        rw [hout_split]
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, CurveKeyPairSerdeResultOwn, KeyPairAt, PublicKeyAt, PrivateKeyAt]
        refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ pad7) Entails.rfl)
        sep_cancel; all_goals bv_omega
      · -- Cases 2-4: `.error` branches (Blocks 1 -> {2->3, 2->7, 5->6} -> 9)
        rw [uninit_72_serde_err (p := sretPtr)]
        rcases herr with hdec | ⟨t, hdec⟩ | ⟨n, hdec⟩ <;> (rw [hdec]; dsimp only [CurveKeyPairResultOwn])
        on_goal 1 =>
          ipm have exists pad7_in, exists tail48_in, [pure hInP, hInTag, hInPad7, hInW0, hInW1, hInTail] from hyp hRes
          rcases hInP with ⟨_, hpad_in, htail_in⟩
          rw [hab0_16, hab0_24, show ptsToU64 (ab 0 + 16#64) .full 0#64 =
              (ptsToU8 (ab 0 + 16#64) .full 0#8 ∗ ptsTo (ab 0 + 17#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) from
            ptsTo_cons_split (p' := ab 0 + 17#64) (by bv_omega) (by decide +kernel)]
        on_goal 2 =>
          ipm have exists pad7_in, exists tail48_in, exists extra_in, [pure hInP, hInTag, hInPad7, hInW0, hInW1, hInTail] from hyp hRes
          rcases hInP with ⟨_, hpad_in, htail_in⟩
          have hlet : ptsToU64 (ab 0 + 16#64) .full (1#64 ||| (t.zeroExtend 64 <<< 8)) =
              (ptsToU8 (ab 0 + 16#64) .full 1#8 ∗ ptsToU8 (ab 0 + 17#64) .full t ∗
                ptsTo (ab 0 + 18#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
            dsimp only [ptsToU64]; rw [leBytes64_badKeyType,
              ptsTo_cons_split (p' := ab 0 + 17#64) (by bv_omega) (by simp),
              ptsTo_cons_split (p' := ab 0 + 18#64) (by bv_omega) (by simp)]
          rw [hab0_16, hab0_24, hlet]
        on_goal 3 =>
          ipm have exists pad7_in, exists pad7b_in, exists tail48_in, [pure hInP, hInTag, hInPad7, hInW0, hInW1, hInTail] from hyp hRes
          rcases hInP with ⟨_, hpad_in, hpad7b_in, htail_in⟩
          rw [hab0_16, hab0_24, ptsTo_cons_split (p' := ab 0 + 17#64) (by bv_omega) (by simp [hpad7b_in])]
        all_goals
          ipm exit; prog_pure
          prog_materialize (sretPtr + 1#64); intro pad7 hpad7
          prog_materialize (sretPtr + 24#64); intro mid32 hmid32
          prog_materialize (sretPtr + 56#64); intro tail16 htail16
          prog_steps; prog_reclaim
          dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, Val.asInt]
        · sep_rw [serde_err_post_intro (err := .noKeyTypeIdentifier) 7 hsret72 hpad7 hmid32 htail16]; sep_cancel
        · sep_rw [serde_err_post_intro (err := .badKeyType t) 8 hsret72 hpad7 hmid32 htail16]; sep_cancel
        · sep_rw [serde_err_post_intro (err := .badKeyLength n) 9 hsret72 hpad7 hmid32 htail16]; sep_cancel

theorem pre_key_record_key_pair_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (pubBs privBs : List (BitVec 8)) (preKeyId : BitVec 32)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr preKeyRecordKeyPairSym) ctx
      (preKeyRecordKeyPairSpec block sretPtr recPtr dqRec pubBs privBs preKeyId 304) := by
  rw [show pl.symAddr preKeyRecordKeyPairSym = _ from hpl.sym_44]
  exact pre_key_record_key_pair_atom_ok block sretPtr recPtr dqRec pubBs privBs preKeyId
    hpl hcore hcodecs hlog hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.CodecsPreKey1
