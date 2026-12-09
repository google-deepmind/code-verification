/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) `.rodata`, Packers, & VDec Frame Helpers (`CodecsWireMsg7a`)

Shared `.rodata` constant lemmas (`ro16SpeTag`, `ro_cst8_offa8_pts`, `ro_cst16_4f0..520_pts`),
`SignalMessageResultOwn` error packers, `OptVecHeapOwn` / `CleanupVecOwn` conversions,
pure `SignalMessage.tryFrom` unfolding, and `SmCalleeSavedArea` ↔ `framePrivateOwn` bridges
for the VDec proofs in `CodecsWireMsg6`, `CodecsWireMsg7c`, and `CodecsWireMsg7`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open AtomSep (
  SepProp Dfrac Entails MachineRegs
  conditionHolds_CS_addPState emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full bupd_intro bupd_mono bupd_frame_r
  sepConj_assoc sepConj_mono_left sepExists sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom RODataAtomLoaded
  realizeRODataBytes roDataAtomLoaded_realizes_bytes
)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (
  PublicKey SignalMessage SignalProtocolError preKyberVersion currentVersion macLength
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolMergedRoCtx
  ro_alias_cst8_offa8 ro_alias_cst16_off4f0
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag SpeRuntimeVal SpeMatchesModel
  SignalProtocolErrorValOwn SignalProtocolErrorOwn SignalMessageOwn SignalMessageResultOwn
  RustVecU8Own OptVecU8Own
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  SmCalleeSavedArea smSubStackNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (add_off_bd)
open LibsignalBinary.Generated.Protocol (
  cst8_offa8Atom cst16_off4f0Atom cst16_off500Atom cst16_off510Atom cst16_off520Atom
)

/-! ## 1. `.rodata` Constant Extraction -/

/-- `SignalProtocolError` copy-variant tag stored in the upper 64 bits of a 16-byte `.rodata`
`Err(SPE)` header constant. -/
@[expose] def ro16SpeTag (atom : ObjDataAtom) : Nat :=
  ((Arm64.word64OfBytesLE atom.bytes 8) - speTagBaseWord).toNat

theorem ro_cst8_offa8_pts {pl : LinkPlacement} {ctx : SepProp}
    (hpl : ProtocolPlacementCore pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst8_offa8Atom.id) .discarded (leBytes64 1#64) := by
  have hro : ctx ⊢ RODataAtomLoaded cst8_offa8Atom pl :=
    Entails.trans (Entails.trans hmerged (by unfold ProtocolMergedRoCtx; sep_cancel))
      (ro_alias_cst8_offa8 hpl)
  have hb : realizeRODataBytes cst8_offa8Atom pl = leBytes64 1#64 := by
    change cst8_offa8Atom.bytes = _; decide
  exact hb ▸ Entails.trans hro (roDataAtomLoaded_realizes_bytes cst8_offa8Atom pl)

theorem ro_cst16_4f0_pts {pl : LinkPlacement} {ctx : SepProp}
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst16_off4f0Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off4f0Atom))) := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_off4f0Atom pl :=
    Entails.trans (Entails.trans hcodecs (by unfold ProtocolCodecsCoreCtx; sep_cancel))
      (ro_alias_cst16_off4f0 hpl)
  have hb : realizeRODataBytes cst16_off4f0Atom pl =
      leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off4f0Atom)) := by
    change cst16_off4f0Atom.bytes = _; decide
  exact hb ▸ Entails.trans hro (roDataAtomLoaded_realizes_bytes cst16_off4f0Atom pl)

theorem ro_cst16_500_pts {pl : LinkPlacement} {ctx : SepProp}
    (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst16_off500Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off500Atom))) := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_off500Atom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreCtx; sep_cancel)
  have hb : realizeRODataBytes cst16_off500Atom pl =
      leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off500Atom)) := by
    change cst16_off500Atom.bytes = _; decide
  exact hb ▸ Entails.trans hro (roDataAtomLoaded_realizes_bytes cst16_off500Atom pl)

theorem ro_cst16_510_pts {pl : LinkPlacement} {ctx : SepProp}
    (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst16_off510Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off510Atom))) := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_off510Atom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreCtx; sep_cancel)
  have hb : realizeRODataBytes cst16_off510Atom pl =
      leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off510Atom)) := by
    change cst16_off510Atom.bytes = _; decide
  exact hb ▸ Entails.trans hro (roDataAtomLoaded_realizes_bytes cst16_off510Atom pl)

theorem ro_cst16_520_pts {pl : LinkPlacement} {ctx : SepProp}
    (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst16_off520Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off520Atom))) := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_off520Atom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreCtx; sep_cancel)
  have hb : realizeRODataBytes cst16_off520Atom pl =
      leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off520Atom)) := by
    change cst16_off520Atom.bytes = _; decide
  exact hb ▸ Entails.trans hro (roDataAtomLoaded_realizes_bytes cst16_off520Atom pl)

theorem ro16_4f0_ok : isSpeCopyTag (ro16SpeTag cst16_off4f0Atom) = true ∧
    ro16SpeTag cst16_off4f0Atom ≠ 23 := by decide

theorem ro16_500_ok : isSpeCopyTag (ro16SpeTag cst16_off500Atom) = true ∧
    ro16SpeTag cst16_off500Atom ≠ 23 := by decide

theorem ro16_510_ok : isSpeCopyTag (ro16SpeTag cst16_off510Atom) = true ∧
    ro16SpeTag cst16_off510Atom ≠ 23 := by decide

theorem ro16_520_ok : isSpeCopyTag (ro16SpeTag cst16_off520Atom) = true ∧
    ro16SpeTag cst16_off520Atom ≠ 23 := by decide

/-! ## 2. `SignalMessageResultOwn` Error Packers & `SmTryFromResOwn` -/

@[expose] def SmNonDupErr (err : SignalProtocolError) : Prop :=
  (∀ ci cnt, err ≠ .duplicatedMessage ci cnt) ∧
  (∀ mt r, err ≠ .invalidMessage mt r) ∧
  err ≠ .panic

theorem smNonDup_invalidProtobuf : SmNonDupErr .invalidProtobufEncoding :=
  ⟨fun _ _ h => SignalProtocolError.noConfusion h,
   fun _ _ h => SignalProtocolError.noConfusion h,
   fun h => SignalProtocolError.noConfusion h⟩

theorem smNonDup_tooShort (n : Nat) : SmNonDupErr (.ciphertextMessageTooShort n) :=
  ⟨fun _ _ h => SignalProtocolError.noConfusion h,
   fun _ _ h => SignalProtocolError.noConfusion h,
   fun h => SignalProtocolError.noConfusion h⟩

theorem smNonDup_legacyVer (v : BitVec 8) : SmNonDupErr (.legacyCiphertextVersion v) :=
  ⟨fun _ _ h => SignalProtocolError.noConfusion h,
   fun _ _ h => SignalProtocolError.noConfusion h,
   fun h => SignalProtocolError.noConfusion h⟩

theorem smNonDup_unrecVer (v : BitVec 8) : SmNonDupErr (.unrecognizedCiphertextVersion v) :=
  ⟨fun _ _ h => SignalProtocolError.noConfusion h,
   fun _ _ h => SignalProtocolError.noConfusion h,
   fun h => SignalProtocolError.noConfusion h⟩

theorem speMatchesModel_of_nonDup {tag : Nat} {pl40 : List (BitVec 8)} {err : SignalProtocolError}
    (hne23 : tag ≠ 23) (hnd : SmNonDupErr err) :
    SpeMatchesModel (.copy tag pl40) err := by
  cases err with
  | duplicatedMessage ci cnt => exact absurd rfl (hnd.1 ci cnt)
  | invalidMessage mt r => exact absurd rfl (hnd.2.1 mt r)
  | panic => exact absurd rfl hnd.2.2
  | _ => intro _ h; injection h with ht _; exact hne23 ht

theorem pack_sm_err_copy {block : BitVec 64 → Nat → SepProp} {sretPtr : BitVec 64}
    {tag : Nat} {payload40 tail64 : List (BitVec 8)} {err : SignalProtocolError}
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23) (hnd : SmNonDupErr err)
    (hp40 : payload40.length = 40) (ht64 : tail64.length = 64) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
      ptsTo (sretPtr + 0x10#64) .full payload40 ∗
      ptsTo (sretPtr + 0x38#64) .full tail64) ⊢
      SignalMessageResultOwn block sretPtr .full (.error err) := by
  have hsret8 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := add_off_bd (off := 8) (by omega)
  have hadd16 : (sretPtr + 8#64) + 8#64 = sretPtr + 0x10#64 := by bv_omega
  have hmm : SpeMatchesModel (.copy tag payload40) err := speMatchesModel_of_nonDup hne23 hnd
  have hval : (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
      ptsTo (sretPtr + 0x10#64) .full payload40) ⊢
      SignalProtocolErrorOwn block (sretPtr + 8#64) .full err := by
    unfold SignalProtocolErrorOwn
    let F : SpeRuntimeVal → SepProp := fun rv =>
      ⌜SpeMatchesModel rv err⌝ ∗ SignalProtocolErrorValOwn block (sretPtr + 8#64) .full rv
    refine Entails.trans ?_ (sepExists_intro F (.copy tag payload40))
    dsimp only [F, SignalProtocolErrorValOwn]
    rw [hadd16]
    exact pure_sepConj_intro_left hmm
      (pure_sepConj_intro_left ⟨hsret8, hcopy, hp40⟩ Entails.rfl)
  unfold SignalMessageResultOwn
  let G : List (BitVec 8) → SepProp := fun tl =>
    ⌜sretPtr.toNat + 120 ≤ 2 ^ 64 ∧ tl.length = 64⌝ ∗
    ptsToU64 sretPtr .full vecNoneNicheWord ∗
    SignalProtocolErrorOwn block (sretPtr + 8#64) .full err ∗
    ptsTo (sretPtr + 0x38#64) .full tl
  refine Entails.trans ?_ (sepExists_intro G tail64)
  dsimp only [G]
  refine pure_sepConj_intro_left ⟨hsret, ht64⟩ ?_
  sep_rw [hval]; sep_frame

@[expose] def SmTryFromResOwn (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (res : Except SignalProtocolError SignalMessage) : SepProp :=
  match res with
  | .ok sm => SignalMessageOwn block sretPtr .full sm sm.addresses
  | .error err => SignalMessageResultOwn block sretPtr .full (.error err)

theorem sm_tryFrom_of_valid_ver {bs : List (BitVec 8)} {verByte : BitVec 8}
    (hbs9 : 9 ≤ bs.length) (hver : verByte = bs.headD 0)
    (hv3 : ¬ (verByte >>> 4 < preKyberVersion))
    (hv4 : ¬ (currentVersion < verByte >>> 4)) :
    SignalMessage.tryFrom protoSignalCodec bs =
      match protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) with
      | none => .error .invalidProtobufEncoding
      | some p =>
        match p.ratchetKey with
        | none => .error .invalidProtobufEncoding
        | some rk =>
          match PublicKey.deserialize rk with
          | .error err => .error err
          | .ok pk =>
            match p.counter with
            | none => .error .invalidProtobufEncoding
            | some cnt =>
              match p.ciphertext with
              | none => .error .invalidProtobufEncoding
              | some ct =>
                .ok { messageVersion := verByte >>> 4
                      senderRatchetKey := pk
                      counter := cnt
                      previousCounter := p.previousCounter.getD 0
                      ciphertext := ct
                      pqRatchet := p.pqRatchet.getD []
                      addresses := p.addresses
                      serialized := bs } := by
  have hnot_lt9 : ¬ (bs.length < macLength + 1) := by unfold macLength; omega
  unfold SignalMessage.tryFrom
  rw [← hver]
  simp only [hnot_lt9, hv3, hv4, ↓reduceIte]
  dsimp only [macLength]
  cases protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) with
  | none => rfl
  | some p =>
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    cases p.ratchetKey with
    | none => rfl
    | some rk =>
      dsimp only
      cases PublicKey.deserialize rk with
      | error _ => rfl
      | ok _ =>
        dsimp only
        cases p.counter with
        | none => rfl
        | some _ =>
          dsimp only
          cases p.ciphertext with
          | none => rfl
          | some _ => rfl

/-! ## 3. `OptVecHeapOwn`, `CleanupVecOwn`, & BitVec Helpers -/

@[expose] def OptVecHeapOwn (block : BitVec 64 → Nat → SepProp)
    (capW ptrW : BitVec 64) (opt : Option (List (BitVec 8))) : SepProp :=
  match opt with
  | none => ⌜capW = vecNoneNicheWord⌝ ∗ emp
  | some bs =>
    ∃ₛ cap : Nat,
      ⌜capW = BitVec.ofNat 64 cap ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
        ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64⌝ ∗
      (if cap = 0 then emp
       else ptsTo ptrW .full bs ∗
         ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
         block ptrW cap)

@[expose] def CleanupVecOwn (block : BitVec 64 → Nat → SepProp)
    (capW ptrW : BitVec 64) : SepProp :=
  ∃ₛ allocCap : Nat,
    ⌜(allocCap = 0 ∧ (capW = vecNoneNicheWord ∨ capW = 0#64)) ∨
      (1 ≤ allocCap ∧ allocCap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 allocCap ∧
        ptrW ≠ 0#64 ∧ ptrW.toNat + allocCap ≤ 2 ^ 64)⌝ ∗
    (if allocCap = 0 then emp else ptsToUninit ptrW allocCap ∗ block ptrW allocCap)

private theorem split_bytes16 (bs : List (BitVec 8)) (h : bs.length = 16) :
    bs = leBytes64 (Arm64.word64OfBytesLE bs 0) ++ leBytes64 (Arm64.word64OfBytesLE bs 8) := by
  have ht := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  have hd := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 8) (off := 0) (by simp [h])
  have hoff8 : Arm64.word64OfBytesLE (bs.drop 8) 0 = Arm64.word64OfBytesLE bs 8 := by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at h; rfl
  rw [List.drop_zero] at ht hd
  rw [List.take_of_length_le (by simp [h]), hoff8] at hd
  conv => lhs; rw [← List.take_append_drop 8 bs]
  rw [ht, hd]

theorem optVecU8_to_words (block : BitVec 64 → Nat → SepProp)
    (slot : BitVec 64) (opt : Option (List (BitVec 8))) :
    OptVecU8Own block slot .full opt ⊢
      ∃ₛ capW : BitVec 64, ∃ₛ ptrW : BitVec 64, ∃ₛ lenW : BitVec 64,
        ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧
          (∀ bs, opt = some bs → lenW = BitVec.ofNat 64 bs.length)⌝ ∗
        ptsToU64 slot .full capW ∗
        ptsToU64 (slot + 8#64) .full ptrW ∗
        ptsToU64 (slot + 16#64) .full lenW ∗
        OptVecHeapOwn block capW ptrW opt := by
  let Body : BitVec 64 → BitVec 64 → BitVec 64 → SepProp := fun cW pW lW =>
    ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ (∀ bs, opt = some bs → lW = BitVec.ofNat 64 bs.length)⌝ ∗
    ptsToU64 slot .full cW ∗
    ptsToU64 (slot + 8#64) .full pW ∗
    ptsToU64 (slot + 16#64) .full lW ∗
    OptVecHeapOwn block cW pW opt
  cases opt with
  | none =>
    dsimp only [OptVecU8Own]
    refine sepExists_elim fun tail16 => pure_sepConj_elim_left fun ⟨hs24, ht16⟩ => ?_
    let pW := Arm64.word64OfBytesLE tail16 0
    let lW := Arm64.word64OfBytesLE tail16 8
    have ht_split : ptsTo (slot + 8#64) .full tail16 =
        (ptsToU64 (slot + 8#64) .full pW ∗ ptsToU64 (slot + 16#64) .full lW) := by
      conv => lhs; rw [split_bytes16 tail16 ht16]
      rw [ptsTo_append (by dsimp [leBytes64]; omega),
        show (leBytes64 pW).length = 8 from rfl,
        show (slot + 8#64) + 8#64 = slot + 16#64 by bv_omega]; rfl
    refine Entails.trans ?_
      (Entails.trans (sepExists_intro (Body vecNoneNicheWord pW) lW)
        (Entails.trans (sepExists_intro (fun p => sepExists (Body vecNoneNicheWord p)) pW)
          (sepExists_intro (fun c => sepExists fun p => sepExists (Body c p)) vecNoneNicheWord)))
    dsimp only [Body, OptVecHeapOwn]; rw [ht_split]
    have hp1 : slot.toNat + 24 ≤ 2 ^ 64 ∧ ∀ bs : List (BitVec 8), (none : Option (List (BitVec 8))) = some bs → lW = BitVec.ofNat 64 bs.length :=
      ⟨hs24, fun _ h => nomatch h⟩
    have hp2 : vecNoneNicheWord = vecNoneNicheWord := rfl
    sep_frame
  | some bs =>
    dsimp only [OptVecU8Own, RustVecU8Own]
    refine sepExists_elim fun cap => sepExists_elim fun bufPtr =>
      pure_sepConj_elim_left fun ⟨hs24, hle, hc63, hnz, hbnd⟩ => ?_
    let cW := BitVec.ofNat 64 cap
    let lW := BitVec.ofNat 64 bs.length
    refine Entails.trans ?_
      (Entails.trans (sepExists_intro (Body cW bufPtr) lW)
        (Entails.trans (sepExists_intro (fun p => sepExists (Body cW p)) bufPtr)
          (sepExists_intro (fun c => sepExists fun p => sepExists (Body c p)) cW)))
    dsimp only [Body, OptVecHeapOwn]
    let H : Nat → SepProp := fun c =>
      ⌜cW = BitVec.ofNat 64 c ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + c ≤ 2 ^ 64⌝ ∗
      (if c = 0 then emp
       else ptsTo bufPtr .full bs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block bufPtr c)
    have hheap : (if cap = 0 then emp
        else ptsTo bufPtr .full bs ∗
          (if (Dfrac.full : Dfrac) = .full then
             ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
           else emp)) ⊢ sepExists H := by
      simp only [↓reduceIte]
      exact Entails.trans (pure_sepConj_intro_left ⟨rfl, hle, hc63, hnz, hbnd⟩ Entails.rfl)
        (sepExists_intro H cap)
    have hp1 : slot.toNat + 24 ≤ 2 ^ 64 ∧ ∀ bs' : List (BitVec 8), some bs = some bs' → lW = BitVec.ofNat 64 bs'.length :=
      ⟨hs24, fun _ h => by injection h with h'; subst h'; rfl⟩
    sep_rw [hheap]; sep_frame

theorem optVecHeapOwn_to_cleanup (block : BitVec 64 → Nat → SepProp)
    (capW ptrW : BitVec 64) (opt : Option (List (BitVec 8))) :
    OptVecHeapOwn block capW ptrW opt ⊢ |==> CleanupVecOwn block capW ptrW := by
  let C : Nat → SepProp := fun allocCap =>
    ⌜(allocCap = 0 ∧ (capW = vecNoneNicheWord ∨ capW = 0#64)) ∨
      (1 ≤ allocCap ∧ allocCap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 allocCap ∧
        ptrW ≠ 0#64 ∧ ptrW.toNat + allocCap ≤ 2 ^ 64)⌝ ∗
    (if allocCap = 0 then emp else ptsToUninit ptrW allocCap ∗ block ptrW allocCap)
  cases opt with
  | none =>
    dsimp only [OptVecHeapOwn, CleanupVecOwn]
    refine pure_sepConj_elim_left fun hcw => ?_
    exact Entails.trans
      (pure_sepConj_intro_left (Or.inl ⟨rfl, Or.inl hcw⟩) Entails.rfl)
      (Entails.trans (sepExists_intro C 0) (bupd_intro _))
  | some bs =>
    dsimp only [OptVecHeapOwn, CleanupVecOwn]
    refine sepExists_elim fun cap => pure_sepConj_elim_left fun ⟨hcw, hle, hc63, hnz, hbnd⟩ => ?_
    by_cases hc0 : cap = 0
    · subst hc0; simp only [↓reduceIte] at hcw ⊢
      exact Entails.trans
        (pure_sepConj_intro_left (Or.inl ⟨rfl, Or.inr hcw⟩) Entails.rfl)
        (Entails.trans (sepExists_intro C 0) (bupd_intro _))
    · simp only [hc0, ↓reduceIte]
      have hdem : (ptsTo ptrW .full bs ∗
          ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptrW cap) ⊢
          |==> (ptsToUninit ptrW cap ∗ block ptrW cap) := by
        refine Entails.trans
          (Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptrW bs)) (bupd_frame_r _ _)) ?_
        refine bupd_mono ?_
        rw [← sepConj_assoc, ← ptsToUninit_add (by omega), show bs.length + (cap - bs.length) = cap by omega]
        exact Entails.rfl
      refine Entails.trans hdem (bupd_mono ?_)
      have hp : (cap = 0 ∧ (capW = vecNoneNicheWord ∨ capW = 0#64)) ∨
          (1 ≤ cap ∧ cap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 cap ∧
            ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64) :=
        Or.inr ⟨by omega, hc63, hcw, hnz, hbnd⟩
      exact Entails.trans
        (by dsimp only [C]; rw [ite_eq_right_iff.mpr fun h => False.elim (hc0 h)]; exact pure_sepConj_intro_left hp Entails.rfl)
        (sepExists_intro C cap)

theorem repack_rustVecU8_from_heapOwn (block : BitVec 64 → Nat → SepProp)
    {hdr capW ptrW : BitVec 64} {bs : List (BitVec 8)} (hhdr : hdr.toNat + 24 ≤ 2 ^ 64) :
    (OptVecHeapOwn block capW ptrW (some bs) ∗
      ptsToU64 hdr .full capW ∗ ptsToU64 (hdr + 8#64) .full ptrW ∗
      ptsToU64 (hdr + 16#64) .full (BitVec.ofNat 64 bs.length)) ⊢
      RustVecU8Own block hdr .full bs := by
  unfold OptVecHeapOwn; dsimp only; rw [sepExists_sepConj_left]
  refine sepExists_elim fun cap => ?_; simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hcw, hle, hc63, hnz, hbnd⟩ => ?_; subst hcw
  unfold RustVecU8Own
  let V : Nat → BitVec 64 → SepProp := fun c p =>
    ⌜hdr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ p ≠ 0#64 ∧ p.toNat + c ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdr .full (BitVec.ofNat 64 c) ∗ ptsToU64 (hdr + 8#64) .full p ∗
    ptsToU64 (hdr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    (if c = 0 then emp else ptsTo p .full bs ∗
      (if (Dfrac.full : Dfrac) = .full then
         ptsToUninit (p + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block p c else emp))
  refine Entails.trans ?_ (Entails.trans (sepExists_intro (V cap) ptrW)
    (sepExists_intro (fun c => sepExists (V c)) cap))
  dsimp only [V]; simp only [↓reduceIte]
  have hp : hdr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64 := ⟨hhdr, hle, hc63, hnz, hbnd⟩
  sep_frame

theorem pack_rustVecU8_empty (block : BitVec 64 → Nat → SepProp)
    {hdr : BitVec 64} (hhdr : hdr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdr .full 0#64 ∗ ptsToU64 (hdr + 8#64) .full 1#64 ∗
      ptsToU64 (hdr + 16#64) .full 0#64) ⊢
      RustVecU8Own block hdr .full [] := by
  unfold RustVecU8Own
  let V : Nat → BitVec 64 → SepProp := fun c p =>
    ⌜hdr.toNat + 24 ≤ 2 ^ 64 ∧ ([] : List (BitVec 8)).length ≤ c ∧ c < 2 ^ 63 ∧
      p ≠ 0#64 ∧ p.toNat + c ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdr .full (BitVec.ofNat 64 c) ∗ ptsToU64 (hdr + 8#64) .full p ∗
    ptsToU64 (hdr + 16#64) .full (BitVec.ofNat 64 ([] : List (BitVec 8)).length) ∗
    (if c = 0 then emp else ptsTo p .full [] ∗
      (if (Dfrac.full : Dfrac) = .full then
         ptsToUninit (p + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (c - ([] : List (BitVec 8)).length) ∗ block p c
       else emp))
  refine Entails.trans ?_ (Entails.trans (sepExists_intro (V 0) 1#64)
    (sepExists_intro (fun c => sepExists (V c)) 0))
  dsimp only [V, List.length_nil]; simp only [↓reduceIte]
  have hp : hdr.toNat + 24 ≤ 2 ^ 64 ∧ 0 ≤ 0 ∧ 0 < 2 ^ 63 ∧
      (1#64 : BitVec 64) ≠ 0#64 ∧ (1#64 : BitVec 64).toNat + 0 ≤ 2 ^ 64 :=
    ⟨hhdr, Nat.le_refl _, by decide, by decide, by decide⟩
  sep_frame

theorem slt_one_of_zero_or_neg1 {capW : BitVec 64}
    (h : capW = vecNoneNicheWord ∨ capW = 0#64) :
    BitVec.slt capW 1#64 = true := by
  rcases h with rfl | rfl <;> decide

theorem slt_one_of_pos_cap {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 cap) 1#64 = false := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.slt, BitVec.toInt, htn, show (1#64 : BitVec 64).toNat = 1 from rfl,
    decide_eq_false_iff_not]; omega

theorem hi_cmn3_sub1_of_zero_or_neg1 {capW : BitVec 64}
    (h : capW = vecNoneNicheWord ∨ capW = 0#64) :
    ConditionHolds .HI (AtomSep.addPState (capW - 1#64) 3#64) = true := by
  rcases h with rfl | rfl <;> decide

theorem hi_cmn3_sub1_of_pos_cap {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    ConditionHolds .HI (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hle : 1#64 ≤ BitVec.ofNat 64 cap := by rw [BitVec.le_def, htn]; exact h1
  have hsub_tn : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by
    rw [BitVec.toNat_sub_of_le hle, htn, show (1#64 : BitVec 64).toNat = 1 from rfl]
  have hcs : (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64).c = false := by
    change ConditionHolds .CS (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false
    rw [conditionHolds_CS_addPState, hsub_tn, show (3#64 : BitVec 64).toNat = 3 from rfl]
    exact decide_eq_false (by omega)
  simp [ConditionHolds, hcs]

theorem optVec_capW_ne_neg2 {capW : BitVec 64}
    (h : capW = vecNoneNicheWord ∨ ∃ cap : Nat, cap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 cap) :
    capW + 2#64 ≠ 0#64 := by
  rcases h with rfl | ⟨cap, hc63, rfl⟩
  · decide
  · intro heq; have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := cap) (by omega),
      show (2#64 : BitVec 64).toNat = 2 from rfl, show (0#64 : BitVec 64).toNat = 0 from rfl,
      Nat.mod_eq_of_lt (a := cap + 2) (by omega)] at ht; omega

theorem sm_post_stack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    m.freeStackNeed ≤ smSubStackNeed m ∧
    32 + m.freeStackNeed ≤ smSubStackNeed m ∧
    32 + Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed) ≤ smSubStackNeed m ∧
    48 + m.mallocStackNeed ≤ smSubStackNeed m := by
  unfold smSubStackNeed
  have hmax : Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed) ≤
      64 + m.freeStackNeed + m.reallocStackNeed :=
    Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

/-! ## 4. Shared VDec `framePrivateOwn` ↔ `SmCalleeSavedArea` Bridge -/

private theorem slotOwn_savedD8 (pl : LinkPlacement) (rb0 : MachineRegs) (env : List VDec.IR.Val)
    (n : Nat) (addr atomBase : BitVec 64) :
    VDec.Lift.slotOwn pl rb0 env n addr 8 (some (.savedD .d8)) atomBase =
      (∃ₛ v : BitVec 64, ⌜v = rb0.simd.v8.truncate 64⌝ ∗ ptsToU64 addr .full v) := rfl

private theorem slotOwn_savedCallee (pl : LinkPlacement) (rb0 : MachineRegs) (env : List VDec.IR.Val)
    (n : Nat) (addr atomBase : BitVec 64) (r : VDec.Lift.CalleeReg) :
    VDec.Lift.slotOwn pl rb0 env n addr 8 (some (.savedCallee r)) atomBase =
      (∃ₛ v : BitVec 64, ⌜v = r.read rb0⌝ ∗ ptsToU64 addr .full v) := rfl

private theorem ptsToU64_to_slotEq (addr v0 : BitVec 64) :
    ptsToU64 addr .full v0 ⊢ (∃ₛ v : BitVec 64, ⌜v = v0⌝ ∗ ptsToU64 addr .full v) :=
  Entails.trans (pure_sepConj_intro_left rfl Entails.rfl)
    (sepExists_intro (fun v => ⌜v = v0⌝ ∗ ptsToU64 addr .full v) v0)

private theorem slotEq_to_ptsToU64 (addr v0 : BitVec 64) :
    (∃ₛ v : BitVec 64, ⌜v = v0⌝ ∗ ptsToU64 addr .full v) ⊢ ptsToU64 addr .full v0 :=
  sepExists_elim fun _ => pure_sepConj_elim_left fun h => h ▸ Entails.rfl

private theorem pts_pair_u64 (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) := by
  rw [ptsTo_append (by dsimp [leBytes64]; omega), show (leBytes64 a).length = 8 from rfl]; rfl

theorem smCalleeSavedArea_to_framePrivate (pl : LinkPlacement) (rb0 : MachineRegs)
    (env : List VDec.IR.Val) (n : Nat) (spF atomBase : BitVec 64)
    (hspF : spF = rb0.sp - 432#64)
    (slots : List (Option VDec.Lift.SymVal))
    (hslots : slots = [some (.savedD .d8), some (.savedCallee .x29), some (.savedCallee .x30),
      some (.savedCallee .x28), some (.savedCallee .x27), some (.savedCallee .x26),
      some (.savedCallee .x25), some (.savedCallee .x24), some (.savedCallee .x23),
      some (.savedCallee .x22), some (.savedCallee .x21), some (.savedCallee .x20),
      some (.savedCallee .x19)])
    (lay : VDec.Lift.FrameLayout)
    (hlay : lay.frameSize = 432 ∧ lay.regions =
      [.alloca 0 0 320, .slot 0 320 8, .alloca 1 328 8,
       .slot 1 336 8, .slot 2 344 8, .slot 3 352 8, .slot 4 360 8,
       .slot 5 368 8, .slot 6 376 8, .slot 7 384 8, .slot 8 392 8,
       .slot 9 400 8, .slot 10 408 8, .slot 11 416 8, .slot 12 424 8]) :
    SmCalleeSavedArea spF rb0 ⊢ VDec.Lift.framePrivateOwn pl lay rb0 env n slots atomBase := by
  unfold VDec.Lift.framePrivateOwn
  rw [hlay.1, hlay.2, hslots, ← hspF]
  simp only [VDec.Lift.framePrivateOwnAux, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.join, Option.bind_some, id_eq, slotOwn_savedD8, slotOwn_savedCallee,
    VDec.Lift.CalleeReg.read]
  unfold SmCalleeSavedArea
  simp only [pts_pair_u64, BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [ptsToU64_to_slotEq (spF + 320#64), ptsToU64_to_slotEq (spF + 336#64),
    ptsToU64_to_slotEq (spF + 344#64), ptsToU64_to_slotEq (spF + 352#64),
    ptsToU64_to_slotEq (spF + 360#64), ptsToU64_to_slotEq (spF + 368#64),
    ptsToU64_to_slotEq (spF + 376#64), ptsToU64_to_slotEq (spF + 384#64),
    ptsToU64_to_slotEq (spF + 392#64), ptsToU64_to_slotEq (spF + 400#64),
    ptsToU64_to_slotEq (spF + 408#64), ptsToU64_to_slotEq (spF + 416#64),
    ptsToU64_to_slotEq (spF + 424#64)]
  sep_frame

theorem framePrivate_to_smCalleeSavedArea (pl : LinkPlacement) (rb0 : MachineRegs)
    (env : List VDec.IR.Val) (n : Nat) (spF atomBase : BitVec 64)
    (hspF : spF = rb0.sp - 432#64)
    (slots : List (Option VDec.Lift.SymVal))
    (hslots : slots = [some (.savedD .d8), some (.savedCallee .x29), some (.savedCallee .x30),
      some (.savedCallee .x28), some (.savedCallee .x27), some (.savedCallee .x26),
      some (.savedCallee .x25), some (.savedCallee .x24), some (.savedCallee .x23),
      some (.savedCallee .x22), some (.savedCallee .x21), some (.savedCallee .x20),
      some (.savedCallee .x19)])
    (lay : VDec.Lift.FrameLayout)
    (hlay : lay.frameSize = 432 ∧ lay.regions =
      [.alloca 0 0 320, .slot 0 320 8, .alloca 1 328 8,
       .slot 1 336 8, .slot 2 344 8, .slot 3 352 8, .slot 4 360 8,
       .slot 5 368 8, .slot 6 376 8, .slot 7 384 8, .slot 8 392 8,
       .slot 9 400 8, .slot 10 408 8, .slot 11 416 8, .slot 12 424 8]) :
    VDec.Lift.framePrivateOwn pl lay rb0 env n slots atomBase ⊢ SmCalleeSavedArea spF rb0 := by
  unfold VDec.Lift.framePrivateOwn
  rw [hlay.1, hlay.2, hslots, ← hspF]
  simp only [VDec.Lift.framePrivateOwnAux, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.join, Option.bind_some, id_eq, slotOwn_savedD8, slotOwn_savedCallee,
    VDec.Lift.CalleeReg.read]
  unfold SmCalleeSavedArea
  simp only [pts_pair_u64, BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [slotEq_to_ptsToU64 (spF + 320#64), slotEq_to_ptsToU64 (spF + 336#64),
    slotEq_to_ptsToU64 (spF + 344#64), slotEq_to_ptsToU64 (spF + 352#64),
    slotEq_to_ptsToU64 (spF + 360#64), slotEq_to_ptsToU64 (spF + 368#64),
    slotEq_to_ptsToU64 (spF + 376#64), slotEq_to_ptsToU64 (spF + 384#64),
    slotEq_to_ptsToU64 (spF + 392#64), slotEq_to_ptsToU64 (spF + 400#64),
    slotEq_to_ptsToU64 (spF + 408#64), slotEq_to_ptsToU64 (spF + 416#64),
    slotEq_to_ptsToU64 (spF + 424#64)]
  sep_frame

theorem simdCalleePreservedMask_fe_of_eq {rb0 rb : MachineRegs}
    (h : LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq rb0 rb) :
    VDec.Lift.SimdCalleePreservedMask 0xfe#8 rb0 rb := by
  rcases h with ⟨h9, h10, h11, h12, h13, h14, h15⟩
  intro c hc
  cases c with
  | d8 => simp [VDec.Lift.SimdCalleeReg.bitIdx] at hc
  | d9 => exact h9
  | d10 => exact h10
  | d11 => exact h11
  | d12 => exact h12
  | d13 => exact h13
  | d14 => exact h14
  | d15 => exact h15

theorem simd9To15Eq_of_mask_fe {rb0 rb : MachineRegs}
    (h : VDec.Lift.SimdCalleePreservedMask 0xfe#8 rb0 rb) :
    LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq rb0 rb :=
  ⟨h .d9 rfl, h .d10 rfl, h .d11 rfl, h .d12 rfl, h .d13 rfl, h .d14 rfl, h .d15 rfl⟩

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a
