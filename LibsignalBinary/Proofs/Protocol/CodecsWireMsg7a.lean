/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) `.rodata`, Error Packers, Heap Unpack, & Epilogue (`CodecsWireMsg7a`)

Proves `.rodata` constant realization lemmas (`cst8_offa8Atom`, `cst16_off4f0..520Atom`),
`SignalMessageResultOwn` error packers for all 7 `SignalMessage.tryFrom` error variants,
`OptVecU8Own` register-unpack / `CleanupVecOwn` / condition-flag helpers, and the shared
function epilogue `sm_epilogue_at_450` (`+0x450..+0x470`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow conditionHolds_CS_addPState
  regsOwn emp ptsTo ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add ptsTo_uninit_of_full stackBelow_free_uninit
  Reaches bupd_intro bupd_mono bupd_frame_r
  sepConj_assoc sepConj_mono_left
  sepExists sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (
  LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  realizeRODataBytes roDataAtomLoaded_realizes_bytes
)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (SignalProtocolError)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx ProtocolMergedRoCtx
  ro_alias_cst8_offa8 ro_alias_cst16_off4f0
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag SpeRuntimeVal SpeMatchesModel
  SignalProtocolErrorValOwn SignalProtocolErrorOwn SignalMessageResultOwn
  RustVecU8Own OptVecU8Own
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  SmCalleeSavedArea Simd9To15Eq smSubStackNeed smTryFromStackNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (
  reaches_forget_any reaches_materialize_any
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom add_off_bd reaches_with_regs
)
open LibsignalBinary.Generated.Protocol (
  cst8_offa8Atom cst16_off4f0Atom cst16_off500Atom cst16_off510Atom cst16_off520Atom
)

/-! ## 1. `.rodata` Constant Extraction & `128`-Bit Store Split Helpers -/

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
    have hr : realizeRODataBytes cst8_offa8Atom pl = cst8_offa8Atom.bytes := rfl
    rw [hr]; decide
  exact hb ▸ Entails.trans hro (roDataAtomLoaded_realizes_bytes cst8_offa8Atom pl)

theorem ro_cst16_4f0_pts {pl : LinkPlacement} {ctx : SepProp}
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst16_off4f0Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off4f0Atom))) := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_off4f0Atom pl :=
    Entails.trans (Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel))
      (ro_alias_cst16_off4f0 hpl)
  have hb : realizeRODataBytes cst16_off4f0Atom pl =
      leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off4f0Atom)) := by
    have hr : realizeRODataBytes cst16_off4f0Atom pl = cst16_off4f0Atom.bytes := rfl
    rw [hr]; decide
  exact hb ▸ Entails.trans hro (roDataAtomLoaded_realizes_bytes cst16_off4f0Atom pl)

theorem ro_cst16_500_pts {pl : LinkPlacement} {ctx : SepProp}
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst16_off500Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off500Atom))) := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_off500Atom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hb : realizeRODataBytes cst16_off500Atom pl =
      leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off500Atom)) := by
    have hr : realizeRODataBytes cst16_off500Atom pl = cst16_off500Atom.bytes := rfl
    rw [hr]; decide
  exact hb ▸ Entails.trans hro (roDataAtomLoaded_realizes_bytes cst16_off500Atom pl)

theorem ro_cst16_510_pts {pl : LinkPlacement} {ctx : SepProp}
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst16_off510Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off510Atom))) := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_off510Atom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hb : realizeRODataBytes cst16_off510Atom pl =
      leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off510Atom)) := by
    have hr : realizeRODataBytes cst16_off510Atom pl = cst16_off510Atom.bytes := rfl
    rw [hr]; decide
  exact hb ▸ Entails.trans hro (roDataAtomLoaded_realizes_bytes cst16_off510Atom pl)

theorem ro_cst16_520_pts {pl : LinkPlacement} {ctx : SepProp}
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst16_off520Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off520Atom))) := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_off520Atom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hb : realizeRODataBytes cst16_off520Atom pl =
      leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off520Atom)) := by
    have hr : realizeRODataBytes cst16_off520Atom pl = cst16_off520Atom.bytes := rfl
    rw [hr]; decide
  exact hb ▸ Entails.trans hro (roDataAtomLoaded_realizes_bytes cst16_off520Atom pl)

theorem ro16_4f0_ok : isSpeCopyTag (ro16SpeTag cst16_off4f0Atom) = true ∧
    ro16SpeTag cst16_off4f0Atom ≠ 23 := by decide

theorem ro16_500_ok : isSpeCopyTag (ro16SpeTag cst16_off500Atom) = true ∧
    ro16SpeTag cst16_off500Atom ≠ 23 := by decide

theorem ro16_510_ok : isSpeCopyTag (ro16SpeTag cst16_off510Atom) = true ∧
    ro16SpeTag cst16_off510Atom ≠ 23 := by decide

theorem ro16_520_ok : isSpeCopyTag (ro16SpeTag cst16_off520Atom) = true ∧
    ro16SpeTag cst16_off520Atom ≠ 23 := by decide

theorem w64_pair_0 (a b : BitVec 64) :
    Arm64.word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a :=
  Carbon.Pure.word64OfBytesLE_leBytes64 a

theorem w64_pair_8 (a b : BitVec 64) :
    Arm64.word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b :=
  Carbon.Pure.word64OfBytesLE_leBytes64 b

theorem w64_single_0 (a : BitVec 64) :
    Arm64.word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a) 0 8) 0 = a :=
  Carbon.Pure.word64OfBytesLE_leBytes64 a

theorem q0_ro16_split {sretPtr : BitVec 64} (_hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (w1 : BitVec 64) :
    ptsTo sretPtr .full
      (Arm64.leBytes128 (Arm64.word128OfBytesLE
        (Carbon.Pure.readSlice (leBytes64 vecNoneNicheWord ++ leBytes64 w1) 0 16) 0)) =
      (ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 8#64) .full w1) := by
  let u := leBytes64 vecNoneNicheWord ++ leBytes64 w1
  have hu : u.length = 16 := by simp [u, leBytes64]
  have hrs : Carbon.Pure.readSlice u 0 16 = u := by
    simp [Carbon.Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hu)]
  have h128 : Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice u 0 16) 0) = u := by
    rw [hrs, Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hu]), List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq hu)]
  rw [h128]
  dsimp only [u]
  rw [ptsTo_append (by dsimp [leBytes64]; omega),
    show (leBytes64 vecNoneNicheWord).length = 8 from rfl]
  rfl

/-! ## 2. `SignalMessageResultOwn` Error Packers (`120` B at `sretPtr`) -/

/-- Non-`DuplicatedMessage` / non-`InvalidMessage` / non-`Panic` errors matched by any
`SpeRuntimeVal.copy tag payload40` with `tag ≠ 23`. -/
@[expose] def SmNonDupErr (err : SignalProtocolError) : Prop :=
  (∀ ci cnt, err ≠ .duplicatedMessage ci cnt) ∧
  (∀ mt r, err ≠ .invalidMessage mt r) ∧
  err ≠ .panic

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

/-- Packs `SignalMessageResultOwn block sretPtr .full (.error err)` from a `k`-byte payload prefix
at `sretPtr + 0x10` (`k ≤ 40`) and `ptsToUninit (sretPtr + (16 + k)) (104 - k)`. -/
theorem reaches_pack_sm_err {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (tag : Nat) (payloadK : List (BitVec 8)) (err : SignalProtocolError)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23) (hnd : SmNonDupErr err)
    (hk : payloadK.length ≤ 40)
    (hperm : P ⊢
      (ptsToU64 sretPtr .full vecNoneNicheWord ∗
        ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
        ptsTo (sretPtr + 0x10#64) .full payloadK ∗
        ptsToUninit (sretPtr + BitVec.ofNat 64 (16 + payloadK.length)) (104 - payloadK.length)) ∗
      Frame)
    (hcont : Reaches onExit pc
      (SignalMessageResultOwn block sretPtr .full (.error err) ∗ Frame) post) :
    Reaches onExit pc P post := by
  let k := payloadK.length
  have h104 : 104 - k = (40 - k) + 64 := by omega
  have haddr38 :
      (sretPtr + BitVec.ofNat 64 (16 + k)) + BitVec.ofNat 64 (40 - k) = sretPtr + 0x38#64 := by
    have hk_eq : (16 + k) + (40 - k) = 56 := by omega
    have h1 : (sretPtr + BitVec.ofNat 64 (16 + k)) + BitVec.ofNat 64 (40 - k) =
        sretPtr + BitVec.ofNat 64 ((16 + k) + (40 - k)) := by bv_omega
    rw [h1, hk_eq]
  have hsplit : ptsToUninit (sretPtr + BitVec.ofNat 64 (16 + k)) (104 - k) =
      (ptsToUninit (sretPtr + BitVec.ofNat 64 (16 + k)) (40 - k) ∗
        ptsToUninit (sretPtr + 0x38#64) 64) := by
    rw [h104, ptsToUninit_add (by omega), haddr38]
  refine Reaches.mono_pre hperm ?_
  rw [hsplit]
  refine reaches_materialize_any (sretPtr + BitVec.ofNat 64 (16 + k)) (40 - k)
    (by sep_frame; exact Entails.rfl) fun pad hpad => ?_
  refine reaches_materialize_any (sretPtr + 0x38#64) 64
    (by sep_frame; exact Entails.rfl) fun tail64 htail64 => ?_
  have hsret16 : (sretPtr + 0x10#64).toNat + 40 ≤ 2 ^ 64 := add_off_bd (off := 16) (by omega)
  have haddr_k : (sretPtr + 0x10#64) + BitVec.ofNat 64 k = sretPtr + BitVec.ofNat 64 (16 + k) := by
    bv_omega
  have hjoin : (ptsTo (sretPtr + 0x10#64) .full payloadK ∗
      ptsTo (sretPtr + BitVec.ofNat 64 (16 + k)) .full pad) =
      ptsTo (sretPtr + 0x10#64) .full (payloadK ++ pad) := by
    have h := (ptsTo_append (addr := sretPtr + 0x10#64) (dq := .full)
      (bs1 := payloadK) (bs2 := pad) (by rw [hpad]; dsimp [k] at *; omega)).symm
    dsimp only [k] at haddr_k
    rwa [haddr_k] at h
  have hp40 : (payloadK ++ pad).length = 40 := by rw [List.length_append, hpad]; dsimp [k]; omega
  have hpack := pack_sm_err_copy (block := block) hsret hcopy hne23 hnd hp40 htail64
  refine Reaches.mono_pre ?_ hcont
  sep_rw [Entails.of_eq hjoin]; sep_rw [hpack]; sep_frame

/-- Specialized 16-byte `str q0, [x19]` error packer (`k = 0`, `ptsToUninit (sretPtr + 0x10) 104`). -/
theorem reaches_pack_sm_err16 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (tag : Nat) (err : SignalProtocolError)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23) (hnd : SmNonDupErr err)
    (hperm : P ⊢
      (ptsTo sretPtr .full
        (Arm64.leBytes128 (Arm64.word128OfBytesLE
          (Carbon.Pure.readSlice
            (leBytes64 vecNoneNicheWord ++
              leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0 16) 0)) ∗
        ptsToUninit (sretPtr + 0x10#64) 104) ∗ Frame)
    (hcont : Reaches onExit pc
      (SignalMessageResultOwn block sretPtr .full (.error err) ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine reaches_pack_sm_err block sretPtr tag [] err hsret hcopy hne23 hnd (by decide) ?_ hcont
  refine Entails.trans hperm ?_
  rw [q0_ro16_split hsret (speTagBaseWord + BitVec.ofNat 64 tag), List.length_nil, ptsTo_nil]
  dsimp only [Nat.add_zero, Nat.sub_zero]
  sep_frame

/-! ## 3. `OptVecU8Own` Unpack, `OptVecHeapOwn`, `CleanupVecOwn`, & Condition Flags -/

/-- Heap-only component of an `Option<Vec<u8>>` after its 3 header words `(capW, ptrW, lenW)` have
been loaded into registers/stack scratch. -/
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

/-- Unified deallocation-ready resource for an `Option<Vec<u8>>` (`allocCap = 0` covers both
`None` (`-1`) and `Some` with `cap = 0`). -/
@[expose] def CleanupVecOwn (block : BitVec 64 → Nat → SepProp)
    (capW ptrW : BitVec 64) : SepProp :=
  ∃ₛ allocCap : Nat,
    ⌜(allocCap = 0 ∧ (capW = vecNoneNicheWord ∨ capW = 0#64)) ∨
      (1 ≤ allocCap ∧ allocCap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 allocCap ∧
        ptrW ≠ 0#64 ∧ ptrW.toNat + allocCap ≤ 2 ^ 64)⌝ ∗
    (if allocCap = 0 then emp else ptsToUninit ptrW allocCap ∗ block ptrW allocCap)

private theorem split_bytes16 (bs : List (BitVec 8)) (h : bs.length = 16) :
    bs = leBytes64 (Arm64.word64OfBytesLE bs 0) ++ leBytes64 (Arm64.word64OfBytesLE bs 8) := by
  have ht := Carbon.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  have hd := Carbon.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 8) (off := 0) (by simp [h])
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
        ptsTo slot .full (leBytes64 capW ++ leBytes64 ptrW) ∗
        ptsToU64 (slot + 16#64) .full lenW ∗
        OptVecHeapOwn block capW ptrW opt := by
  let Body : BitVec 64 → BitVec 64 → BitVec 64 → SepProp := fun cW pW lW =>
    ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ (∀ bs, opt = some bs → lW = BitVec.ofNat 64 bs.length)⌝ ∗
    ptsTo slot .full (leBytes64 cW ++ leBytes64 pW) ∗
    ptsToU64 (slot + 16#64) .full lW ∗
    OptVecHeapOwn block cW pW opt
  cases opt with
  | none =>
    dsimp only [OptVecU8Own]
    refine sepExists_elim fun tail16 => pure_sepConj_elim_left fun ⟨hs24, ht16⟩ => ?_
    let pW := Arm64.word64OfBytesLE tail16 0
    let lW := Arm64.word64OfBytesLE tail16 8
    have hsp16 := split_bytes16 tail16 ht16
    have ht_split : ptsTo (slot + 8#64) .full tail16 =
        (ptsToU64 (slot + 8#64) .full pW ∗ ptsToU64 (slot + 16#64) .full lW) := by
      conv => lhs; rw [hsp16]
      rw [ptsTo_append (by dsimp [leBytes64]; omega),
        show (leBytes64 pW).length = 8 from rfl,
        show (slot + 8#64) + 8#64 = slot + 16#64 by bv_omega]
      rfl
    have h01 : (ptsToU64 slot .full vecNoneNicheWord ∗ ptsToU64 (slot + 8#64) .full pW) =
        ptsTo slot .full (leBytes64 vecNoneNicheWord ++ leBytes64 pW) := by
      have h := (ptsTo_append (addr := slot) (dq := .full)
        (bs1 := leBytes64 vecNoneNicheWord) (bs2 := leBytes64 pW) (by dsimp [leBytes64]; omega)).symm
      rwa [show (leBytes64 vecNoneNicheWord).length = 8 from rfl] at h
    refine Entails.trans ?_
      (Entails.trans (sepExists_intro (Body vecNoneNicheWord pW) lW)
        (Entails.trans (sepExists_intro (fun p => sepExists (Body vecNoneNicheWord p)) pW)
          (sepExists_intro (fun c => sepExists fun p => sepExists (Body c p)) vecNoneNicheWord)))
    dsimp only [Body, OptVecHeapOwn]
    rw [ht_split, ← sepConj_assoc, h01]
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
    have h01 : (ptsToU64 slot .full cW ∗ ptsToU64 (slot + 8#64) .full bufPtr) =
        ptsTo slot .full (leBytes64 cW ++ leBytes64 bufPtr) := by
      have h := (ptsTo_append (addr := slot) (dq := .full)
        (bs1 := leBytes64 cW) (bs2 := leBytes64 bufPtr) (by dsimp [leBytes64]; omega)).symm
      rwa [show (leBytes64 cW).length = 8 from rfl] at h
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
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (c - bs.length) ∗
         block bufPtr c)
    have hheap : (if cap = 0 then emp
        else ptsTo bufPtr .full bs ∗
          (if (Dfrac.full : Dfrac) = .full then
             ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
           else emp)) ⊢ sepExists H := by
      simp only [↓reduceIte]
      exact Entails.trans
        (pure_sepConj_intro_left ⟨rfl, hle, hc63, hnz, hbnd⟩ Entails.rfl)
        (sepExists_intro H cap)
    rw [← sepConj_assoc, h01]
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
      exact Entails.trans (by dsimp only [C]; rw [ite_eq_right_iff.mpr fun h => False.elim (hc0 h)]; exact pure_sepConj_intro_left hp Entails.rfl)
        (sepExists_intro C cap)

theorem reaches_optVecHeap_to_cleanup {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64)
    (opt : Option (List (BitVec 8)))
    (hperm : P ⊢ OptVecHeapOwn block capW ptrW opt ∗ Frame)
    (hk : Reaches onExit pc (CleanupVecOwn block capW ptrW ∗ Frame) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm
    (Reaches.bupd_left
      (Entails.trans (sepConj_mono_left Frame (optVecHeapOwn_to_cleanup block capW ptrW opt))
        (bupd_frame_r _ Frame)) hk)

theorem repack_rustVecU8_from_heapOwn (block : BitVec 64 → Nat → SepProp)
    {hdr capW ptrW : BitVec 64} {bs : List (BitVec 8)} (hhdr : hdr.toNat + 24 ≤ 2 ^ 64) :
    (OptVecHeapOwn block capW ptrW (some bs) ∗
      ptsToU64 hdr .full capW ∗ ptsToU64 (hdr + 8#64) .full ptrW ∗
      ptsToU64 (hdr + 16#64) .full (BitVec.ofNat 64 bs.length)) ⊢
      RustVecU8Own block hdr .full bs := by
  unfold OptVecHeapOwn
  dsimp only
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun cap => ?_
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hcw, hle, hc63, hnz, hbnd⟩ => ?_
  subst hcw
  unfold RustVecU8Own
  let V : Nat → BitVec 64 → SepProp := fun c p =>
    ⌜hdr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ p ≠ 0#64 ∧ p.toNat + c ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdr .full (BitVec.ofNat 64 c) ∗ ptsToU64 (hdr + 8#64) .full p ∗
    ptsToU64 (hdr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    (if c = 0 then emp
     else ptsTo p .full bs ∗
       (if (Dfrac.full : Dfrac) = .full then
          ptsToUninit (p + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block p c
        else emp))
  refine Entails.trans ?_
    (Entails.trans (sepExists_intro (V cap) ptrW)
      (sepExists_intro (fun c => sepExists (V c)) cap))
  dsimp only [V]
  have hp : hdr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64 := ⟨hhdr, hle, hc63, hnz, hbnd⟩
  simp only [↓reduceIte]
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
    (if c = 0 then emp
     else ptsTo p .full [] ∗
       (if (Dfrac.full : Dfrac) = .full then
          ptsToUninit (p + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
            (c - ([] : List (BitVec 8)).length) ∗ block p c
        else emp))
  refine Entails.trans ?_
    (Entails.trans (sepExists_intro (V 0) 1#64)
      (sepExists_intro (fun c => sepExists (V c)) 0))
  dsimp only [V, List.length_nil]
  simp only [↓reduceIte]
  have hp : hdr.toNat + 24 ≤ 2 ^ 64 ∧ 0 ≤ 0 ∧ 0 < 2 ^ 63 ∧
      (1#64 : BitVec 64) ≠ 0#64 ∧ (1#64 : BitVec 64).toNat + 0 ≤ 2 ^ 64 :=
    ⟨hhdr, Nat.le_refl _, by decide, by decide, by decide⟩
  sep_frame

theorem slt_one_of_zero_or_neg1 {capW : BitVec 64}
    (h : capW = vecNoneNicheWord ∨ capW = 0#64) :
    decide (BitVec.slt capW 1#64) = true := by
  rcases h with rfl | rfl <;> decide

theorem slt_one_of_pos_cap {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    decide (BitVec.slt (BitVec.ofNat 64 cap) 1#64) = false := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [decide_eq_false_iff_not]
  simp only [BitVec.slt, BitVec.toInt, htn, show (1#64 : BitVec 64).toNat = 1 from rfl,
    decide_eq_true_eq]
  omega

theorem hi_cmn3_sub1_of_zero_or_neg1 {capW : BitVec 64}
    (h : capW = vecNoneNicheWord ∨ capW = 0#64) :
    ConditionHolds .HI (Carbon.addPState (capW - 1#64) 3#64) = true := by
  rcases h with rfl | rfl <;> decide

theorem hi_cmn3_sub1_of_pos_cap {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    ConditionHolds .HI (Carbon.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hle : 1#64 ≤ BitVec.ofNat 64 cap := by rw [BitVec.le_def, htn]; exact h1
  have hsub_tn : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by
    rw [BitVec.toNat_sub_of_le hle, htn, show (1#64 : BitVec 64).toNat = 1 from rfl]
  have hcs : (Carbon.addPState (BitVec.ofNat 64 cap - 1#64) 3#64).c = false := by
    change ConditionHolds .CS (Carbon.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false
    rw [conditionHolds_CS_addPState, hsub_tn, show (3#64 : BitVec 64).toNat = 3 from rfl]
    exact decide_eq_false (by omega)
  simp [ConditionHolds, hcs]

theorem optVec_capW_ne_neg2 {capW : BitVec 64}
    (h : capW = vecNoneNicheWord ∨ ∃ cap : Nat, cap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 cap) :
    (capW + 2#64 == 0#64) = false := by
  rcases h with rfl | ⟨cap, hc63, rfl⟩
  · decide
  · rw [Bool.eq_false_iff]; intro heq; rw [beq_iff_eq] at heq
    have htn : (BitVec.ofNat 64 cap).toNat = cap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, htn, show (2#64 : BitVec 64).toNat = 2 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at ht
    omega

theorem optVec_capW_add1_zero_of_none : (vecNoneNicheWord + 1#64 == 0#64) = true := by decide

theorem optVec_capW_add1_ne_zero_of_cap {cap : Nat} (hc63 : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq; rw [beq_iff_eq] at heq
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, htn, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at ht
  omega

/-! ## 4. Shared Epilogue `sm_epilogue_at_450` (`+0x450..+0x470`) -/

private theorem merge_uninit_at {spF : BitVec 64} (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit spF m ∗ ptsToUninit (spF + BitVec.ofNat 64 m) n) = ptsToUninit spF (m + n) :=
  (ptsToUninit_add h).symm

/-- Shared `P035` epilogue (`+0x450..+0x470`): restores `SmCalleeSavedArea`, frees the `432`-byte
stack frame back into `StackBelow rb0.sp (smTryFromStackNeed m)`, and executes `ret`. -/
theorem sm_epilogue_at_450 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs) (spF : BitVec 64) (Post : SepProp)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64)
    (hr_sp : r.sp = spF) (hsimd : Simd9To15Eq rb0 r) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x450#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗ Post)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  have hr_eq : r = { r with sp := spF } := by
    cases r; dsimp at hr_sp; subst hr_sp; rfl
  unfold SmCalleeSavedArea
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn { r with sp := spF } ∗ StackBelow spF (smSubStackNeed m) ∗
      ptsToU64 (spF + 0x140#64) .full (rb0.simd.v8.truncate 64) ∗
      ptsTo (spF + 0x150#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (spF + 0x160#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
      ptsTo (spF + 0x170#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
      ptsTo (spF + 0x180#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo (spF + 0x190#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
      ptsTo (spF + 0x1a0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
      ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗ Post by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps to 0x470
  refine reaches_with_regs fun rRet hrRet => ?_
  refine reaches_forget_any (spF + 0x140#64) (leBytes64 (rb0.simd.v8.truncate 64)) 8
    (by simp [leBytes64]) (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x150#64) (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) 16
    (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x160#64) (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) 16
    (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x170#64) (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) 16
    (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x180#64) (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) 16
    (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x190#64) (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) 16
    (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x1a0#64) (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) 16
    (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
  have hframe_merge :
      (ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x140#64) 8 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ptsToUninit (spF + 0x150#64) 16 ∗ ptsToUninit (spF + 0x160#64) 16 ∗
        ptsToUninit (spF + 0x170#64) 16 ∗ ptsToUninit (spF + 0x180#64) 16 ∗
        ptsToUninit (spF + 0x190#64) 16 ∗ ptsToUninit (spF + 0x1a0#64) 16) =
        ptsToUninit spF 432 := by
    have m1 : (ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x140#64) 8) = ptsToUninit spF 328 :=
      merge_uninit_at (spF := spF) 320 8 (by decide)
    have m2 : (ptsToUninit spF 328 ∗ ptsToUninit (spF + 0x148#64) 8) = ptsToUninit spF 336 :=
      merge_uninit_at (spF := spF) 328 8 (by decide)
    have m3 : (ptsToUninit spF 336 ∗ ptsToUninit (spF + 0x150#64) 16) = ptsToUninit spF 352 :=
      merge_uninit_at (spF := spF) 336 16 (by decide)
    have m4 : (ptsToUninit spF 352 ∗ ptsToUninit (spF + 0x160#64) 16) = ptsToUninit spF 368 :=
      merge_uninit_at (spF := spF) 352 16 (by decide)
    have m5 : (ptsToUninit spF 368 ∗ ptsToUninit (spF + 0x170#64) 16) = ptsToUninit spF 384 :=
      merge_uninit_at (spF := spF) 368 16 (by decide)
    have m6 : (ptsToUninit spF 384 ∗ ptsToUninit (spF + 0x180#64) 16) = ptsToUninit spF 400 :=
      merge_uninit_at (spF := spF) 384 16 (by decide)
    have m7 : (ptsToUninit spF 400 ∗ ptsToUninit (spF + 0x190#64) 16) = ptsToUninit spF 416 :=
      merge_uninit_at (spF := spF) 400 16 (by decide)
    have m8 : (ptsToUninit spF 416 ∗ ptsToUninit (spF + 0x1a0#64) 16) = ptsToUninit spF 432 :=
      merge_uninit_at (spF := spF) 416 16 (by decide)
    simp only [← sepConj_assoc]
    rw [m1, m2, m3, m4, m5, m6, m7, m8]
  have hfree_sb : (StackBelow spF (smSubStackNeed m) ∗ ptsToUninit spF 432) =
      StackBelow rb0.sp (smTryFromStackNeed m) := by
    rw [hspF_def, stackBelow_free_uninit h432_le, Nat.add_comm (smSubStackNeed m) 432]
    rfl
  have hsp_ret : rRet.sp = rb0.sp := by rw [hrRet]; dsimp only; rw [hspF_def]; bv_omega
  have hx30_ret : rRet.x30 = rb0.x30 := by rw [hrRet]
  have hcs : CalleeSavedPreserved rb0 rRet := by
    rcases hsimd with ⟨hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
    refine
      { x19_eq := by rw [hrRet]
        x20_eq := by rw [hrRet]
        x21_eq := by rw [hrRet]
        x22_eq := by rw [hrRet]
        x23_eq := by rw [hrRet]
        x24_eq := by rw [hrRet]
        x25_eq := by rw [hrRet]
        x26_eq := by rw [hrRet]
        x27_eq := by rw [hrRet]
        x28_eq := by rw [hrRet]
        x29_eq := by rw [hrRet]
        sp_eq := hsp_ret
        d8_eq := by rw [hrRet]; dsimp only; bv_omega
        d9_eq := by rw [hrRet]; exact hd9
        d10_eq := by rw [hrRet]; exact hd10
        d11_eq := by rw [hrRet]; exact hd11
        d12_eq := by rw [hrRet]; exact hd12
        d13_eq := by rw [hrRet]; exact hd13
        d14_eq := by rw [hrRet]; exact hd14
        d15_eq := by rw [hrRet]; exact hd15 }
  have hrRet_eq : rRet = { rRet with x30 := rb0.x30, sp := rb0.sp } := by
    cases rRet; dsimp at hx30_ret hsp_ret; subst hx30_ret hsp_ret; rfl
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn { rRet with x30 := rb0.x30, sp := rb0.sp } ∗
      StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post by
      sep_rw [Entails.of_eq (congrArg regsOwn hrRet_eq)]
      sep_rw [Entails.of_eq hframe_merge]; sep_rw [Entails.of_eq hfree_sb]; sep_frame) ?_
  sym_step
  exact Reaches.ret rfl (hrRet_eq ▸ hcs)
    (Entails.trans (by sep_frame) (bupd_intro _))

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a
