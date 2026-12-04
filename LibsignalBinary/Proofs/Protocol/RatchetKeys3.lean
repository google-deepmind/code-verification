/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys3a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `MessageKeyGenerator::generate_keys` Seed Entry (`Protocol.RatchetKeys3`)

Proves `message_key_gen_generate_keys_atom_ok` and `message_key_gen_generate_keys_sym_ok` (`P111`)
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.RatchetKeys3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac StackBelow SepProp SepPersistent
  Entails Reaches Reaches_ptsTo_va_bound regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left
  sepConj_assoc emp_sepConj
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames (effectiveHkdfSalt)
open CryptoGames.HKDF (Salt hkdfExtract)
open CryptoGames.LibsignalSession (ShaCompress MessageKeyGenerator)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCryptoCtx ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own OptVecU8Own
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  EdPointRep ProtocolExtCrypto
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractRawBytes hkdfExtractRawBytes_eq_hkdfExtract
  HkdfSaltRegs HkdfSaltMem hkdfExtractSpec hkdfExtractSpec_frameX16 hkdfExtractSpec_frameX30
  hkdf_extract_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (
  hkdf_expand_multi_info_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_pure_4th ptsToU64_pair_eq simdCsEq_refl memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  mkgGenerateKeysAtom mkgGenerateKeysSym messageKeyGenGenerateKeysSym
  MessageKeyGeneratorOwn MessageKeysAt
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys3a (
  simdCsEq_trans_csp
  messageKeyGenGenerateKeysCallSpec messageKeyGenGenerateKeysCallSpec_frameX16
  messageKeyGenGenerateKeysCallSpec_frameX30 mkg_after_extract_ok
)

export LibsignalBinary.Proofs.Protocol.RatchetKeys3a (
  messageKeyGenGenerateKeysCallSpec messageKeyGenGenerateKeysCallSpec_frameX16
  messageKeyGenGenerateKeysCallSpec_frameX30
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30

private theorem hkdfExtractRawBytes_some_nil_eq_none (F : ShaCompress) (ikm : List (BitVec 8)) :
    hkdfExtractRawBytes F (some []) ikm = hkdfExtractRawBytes F none ikm := by
  rw [hkdfExtractRawBytes_eq_hkdfExtract F (some []) (by intro s hs; cases hs; decide) ikm,
      hkdfExtractRawBytes_eq_hkdfExtract F none (by intro s hs; cases hs) ikm]
  rfl

private theorem cap_add1_ne_zero {cap : Nat} (h63 : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq; rw [beq_iff_eq] at heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
  omega

/-- `AbiSpec` for `MessageKeyGenerator::generate_keys` when `pqKeyOpt` is `Some(vec![])`
(`some []`, which HKDF-Extracts identically to `salt = none`, DEV-SPQR2). -/
@[expose] def messageKeyGenGenerateKeysSomeNilCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mkgPtr optKeyPtr sretPtr : BitVec 64)
    (mkg : MessageKeyGenerator) (physAvail slotsAvail stackNeed : Nat) : Carbon.AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = mkgPtr ∧ rb.x1 = optKeyPtr ∧ rb.x8 = sretPtr ∧
      optKeyPtr.toNat % 8 = 0 ∧ optKeyPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 0x54 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 0x54 ∗
    MessageKeyGeneratorOwn block mkgPtr .full mkg ∗
    OptVecU8Own block optKeyPtr .full (some []) ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail ≤ physAfter ∧ slotsAvail ≤ slotsAfter⌝ ∗
      MessageKeysAt sretPtr .full (mkg.generateKeys F none) ∗
      ptsToUninit mkgPtr 0x58 ∗
      ptsToUninit optKeyPtr 24 ∗
      heap physAfter slotsAfter

private def mkgGenCoreSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator)
    (saltOpt : Option (List (BitVec 8))) (saltOut : Salt)
    (physAvail slotsAvail stackNeed : Nat) : Carbon.AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = mkgPtr ∧ rb.x1 = optKeyPtr ∧ rb.x8 = sretPtr ∧
      optKeyPtr.toNat % 8 = 0 ∧ optKeyPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 0x54 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 0x54 ∗ MessageKeyGeneratorOwn block mkgPtr .full mkg ∗
    OptVecU8Own block optKeyPtr .full saltOpt ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail ≤ physAfter ∧ slotsAvail ≤ slotsAfter⌝ ∗
      MessageKeysAt sretPtr .full (mkg.generateKeys F saltOut) ∗
      ptsToUninit mkgPtr 0x58 ∗ ptsToUninit optKeyPtr 24 ∗ heap physAfter slotsAfter

set_option maxHeartbeats 400000 in
/-- Shared core proof for `MessageKeyGenerator::generate_keys` (`P111`) unifying `salt = none`,
`salt = some s32`, and `pqKeyOpt = some []`. -/
private theorem mkg_generate_keys_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator)
    (saltOpt : Option (List (BitVec 8))) (saltOut : Salt)
    (hsalt_spec : (saltOpt = none ∧ saltOut = none) ∨
      (saltOpt = some [] ∧ saltOut = none) ∨
      (∃ s32 : List.Vector (BitVec 8) 32, saltOpt = some s32.toList ∧ saltOut = some s32))
    (physAvail slotsAvail stackNeed : Nat)
    (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr mkgGenerateKeysAtom.id) ctx
      (mkgGenCoreSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg saltOpt saltOut
        physAvail slotsAvail stackNeed) := by
  let minStack := 496 + max 5120 m.freeStackNeed
  refine AbiCallOk.conseq
    (spec := mkgGenCoreSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg saltOpt saltOut
      physAvail slotsAvail minStack)
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded mkgGenerateKeysAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have v64 := hpl.no_veneers mkgGenerateKeysAtom.id 0x64
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  have hexpand := fun hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen =>
    hkdf_expand_multi_info_atom_ok F (m.Heap physAvail slotsAvail)
      hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo
      prk info okmLen hcrypto hpl.no_veneers
      (hextCrypto.sha256_compress_ok physAvail slotsAvail) hmemcpy hmemset
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [mkgGenCoreSpec, MessageKeyGeneratorOwn, RustVecU8Own]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx8, hoptAl, hopt24, hsret84⟩ => ?_
  subst hx0 hx1 hx8
  sym_open_inv as ⟨pad4, tail52, seedCap, seedPtr, hmAl, hm88, hp4, ht52, _, hsLe, hs63, hsNe, hsBnd⟩
  simp only [↓reduceIte,
    show (rb0.x0 + 8#64) + 16#64 = rb0.x0 + 24#64 by bv_omega]
  have hseed_pts :
      (if seedCap = 0 then emp
       else ptsTo seedPtr .full mkg.seed ∗
         ptsToUninit (seedPtr + BitVec.ofNat 64 mkg.seed.length) (seedCap - mkg.seed.length) ∗
         m.Block seedPtr seedCap) =
      (ptsTo seedPtr .full mkg.seed ∗
        if seedCap = 0 then emp
        else ptsToUninit (seedPtr + BitVec.ofNat 64 mkg.seed.length) (seedCap - mkg.seed.length) ∗
          m.Block seedPtr seedCap) := by
    by_cases h0 : seedCap = 0
    · subst h0; have hnil : mkg.seed = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hnil, Carbon.ptsTo_nil]
    · simp [h0]
  rw [hseed_pts]
  refine Reaches.mono_pre (by sep_rw [ptsToU64_pair_eq (rb0.x0 + 8#64)]; exact Entails.rfl) ?_
  have hseed_with_bound :
      ∀ {P post},
        (P ⊢ ptsTo seedPtr .full mkg.seed ∗ (ptsTo seedPtr .full mkg.seed -∗ P)) →
        (mkg.seed.length < 2 ^ 59 → Reaches onExit (pl.atomAddr mkgGenerateKeysAtom.id) P post) →
        Reaches onExit (pl.atomAddr mkgGenerateKeysAtom.id) P post := by
    intro P post hsp_p hk
    by_cases hnil : mkg.seed = []
    · exact hk (by simp [hnil])
    · refine Reaches.mono_pre hsp_p (Reaches_ptsTo_va_bound hnil fun hva => ?_)
      have h59 : mkg.seed.length < 2 ^ 59 := by have : USER_VA_LIMIT = 2 ^ 48 := rfl; omega
      exact Reaches.mono_pre
        (Entails.trans (by sep_perm) (Carbon.sepImp_mp (ptsTo seedPtr .full mkg.seed) P)) (hk h59)
  refine hseed_with_bound (by sep_frame; exact Carbon.sepImp_intro (by sep_frame)) fun hseed59 => ?_
  have hseedBnd : seedPtr.toNat + mkg.seed.length ≤ 2 ^ 64 := by omega
  sym_stack_alloc 496
  have hsp496 : 496 ≤ rb0.sp.toNat := by omega
  have _hdstAl : ((rb0.sp - 496#64) + 0xe0#64).toNat % 4 = 0 := by have := rb0.sp.isLt; bv_omega
  have _hdstBnd : ((rb0.sp - 496#64) + 0xe0#64).toNat + 176 ≤ 2 ^ 64 := by have := rb0.sp.isLt; bv_omega
  have hrun_extract :
      ∀ (optW0 optW1 optW2 saltPtr : BitVec 64) (saltDropRest : SepProp),
        (if (optW0 + 1#64 == 0#64) = true then 0#64 else optW1) = saltPtr →
        HkdfSaltRegs saltPtr optW2 saltPtr saltOpt →
        hkdfExtractRawBytes F saltOpt mkg.seed =
          hkdfExtractRawBytes F (saltOut.map List.Vector.toList) mkg.seed →
        ((saltOut = none ∧ (optW0 = vecNoneNicheWord ∨ optW0 = 0#64) ∧
            (HkdfSaltMem saltPtr .full saltOpt ∗ saltDropRest) = emp) ∨
          (∃ saltBs : List (BitVec 8), ∃ saltCap : Nat,
            ((saltBs = [] ∧ saltOut = none) ∨
              ∃ s32 : List.Vector (BitVec 8) 32, saltBs = s32.toList ∧ saltOut = some s32) ∧
            1 ≤ saltCap ∧ saltBs.length ≤ saltCap ∧ saltCap < 2 ^ 63 ∧ optW1 ≠ 0#64 ∧
            optW0 = BitVec.ofNat 64 saltCap ∧
            (HkdfSaltMem saltPtr .full saltOpt ∗ saltDropRest) =
              (ptsTo optW1 .full saltBs ∗
                ptsToUninit (optW1 + BitVec.ofNat 64 saltBs.length) (saltCap - saltBs.length) ∗
                m.Block optW1 saltCap))) →
        Reaches onExit (pl.atomAddr mkgGenerateKeysAtom.id)
          (ctx ∗ regsOwn rb0 ∗ StackBelow (rb0.sp - 496#64) (minStack - 496) ∗
            ptsToUninit (rb0.sp - 496#64) 496 ∗ ptsToUninit rb0.x8 0x54 ∗
            ptsToU32 rb0.x0 .full 1#32 ∗ ptsTo (rb0.x0 + 4#64) .full pad4 ∗
            ptsTo (rb0.x0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 seedCap) ++ leBytes64 seedPtr) ∗
            ptsToU64 (rb0.x0 + 24#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
            ptsTo seedPtr .full mkg.seed ∗
            (if seedCap = 0 then emp
             else ptsToUninit (seedPtr + BitVec.ofNat 64 mkg.seed.length)
               (seedCap - mkg.seed.length) ∗ m.Block seedPtr seedCap) ∗
            ptsToU32 (rb0.x0 + 0x20#64) .full mkg.counter ∗
            ptsTo (rb0.x0 + 0x24#64) .full tail52 ∗
            ptsTo rb0.x1 .full (leBytes64 optW0 ++ leBytes64 optW1) ∗
            ptsToU64 (rb0.x1 + 16#64) .full optW2 ∗
            HkdfSaltMem saltPtr .full saltOpt ∗ saltDropRest ∗
            m.Heap physAvail slotsAvail)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
            ⌜Carbon.CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp minStack ∗
            (∃ₛ physAfter slotsAfter : Nat,
              ⌜physAvail ≤ physAfter ∧ slotsAvail ≤ slotsAfter⌝ ∗
              MessageKeysAt rb0.x8 .full (mkg.generateKeys F saltOut) ∗
              ptsToUninit rb0.x0 0x58 ∗ ptsToUninit rb0.x1 24 ∗ m.Heap physAfter slotsAfter)) := by
    intro optW0 optW1 optW2 saltPtr saltDropRest harg0 hsaltRegs hprkEq hsaltDrop
    sym_steps
    repeat rw [BitVec.add_assoc]
    rw [show (48#64 : BitVec 64) + 32#64 = 80#64 from rfl,
        show (16#64 : BitVec 64) + 16#64 = 32#64 from rfl,
        show (24#64 : BitVec 64) + 32#64 = 56#64 from rfl,
        show (24#64 : BitVec 64) + 16#64 = 40#64 from rfl,
        show (8#64 : BitVec 64) + 56#64 = 64#64 from rfl,
        show (8#64 : BitVec 64) + 40#64 = 48#64 from rfl,
        show (8#64 : BitVec 64) + 24#64 = 32#64 from rfl,
        show (416#64 : BitVec 64) + 64#64 = 0x1e0#64 from rfl,
        show (416#64 : BitVec 64) + 48#64 = 0x1d0#64 from rfl,
        show (416#64 : BitVec 64) + 32#64 = 0x1c0#64 from rfl,
        show (416#64 : BitVec 64) + 8#64 = 0x1a8#64 from rfl]
    conv in ptsToUninit ((rb0.sp - 496#64) + 80#64) 320 =>
      rw [show (320 : Nat) = 144 + 176 from rfl, Carbon.ptsToUninit_add (by decide)]
    rw [show ((rb0.sp - 496#64) + 80#64) + BitVec.ofNat 64 144 = (rb0.sp - 496#64) + 0xe0#64 by bv_omega,
        show ((rb0.sp - 496#64) + 0x190#64) - 0xb0#64 = (rb0.sp - 496#64) + 0xe0#64 by bv_omega,
        harg0]
    have hext := hkdf_extract_atom_ok F (m.Heap physAvail slotsAvail)
      ((rb0.sp - 496#64) + 0xe0#64) saltPtr seedPtr .full .full
      saltOpt mkg.seed hcrypto hpl.no_veneers
      (hextCrypto.sha256_compress_ok physAvail slotsAvail) hmemcpy hmemset
    dsimp only [hkdfExtractSpec] at hext
    have _hcap_ext : 5072 ≤ minStack - 496 := by
      dsimp only [minStack]; have := Nat.le_max_left 5120 m.freeStackNeed; omega
    sym_call hext
    have hs1 := simdCsEq_trans_csp (simdCsEq_refl rb0) ‹_›
    rw [hprkEq, ← ptsToU64_pair_eq (rb0.x0 + 8#64), ← ptsToU64_pair_eq rb0.x1,
        show (rb0.x0 + 8#64) + 8#64 = rb0.x0 + 16#64 by bv_omega]
    sym_bind_regs rb1
    refine Reaches.mono_pre ?_
      (mkg_after_extract_ok m F rb0 rb1 mkg saltOut pad4 tail52 seedCap seedPtr
        optW0 optW1 optW2 (HkdfSaltMem saltPtr .full saltOpt ∗ saltDropRest)
        physAvail slotsAvail minStack hcode hpl hrat hrt hm hexpand hsp0 (Nat.le_refl _)
        hsp496 hsret84 hp4 ht52 hsLe hs63 hsNe
        rfl rfl rfl rfl rfl rfl rfl (by dsimp [rb1]; simp) rfl hs1 hsaltDrop)
    rw [show (rb0.sp - 496#64 + 224#64) + 32#64 = rb0.sp - 496#64 + 256#64 by bv_omega]
    sep_frame
  rcases hsalt_spec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨s32, rfl, rfl⟩
  · dsimp only [OptVecU8Own]
    sym_open_inv as ⟨optTail16, _, ht16⟩
    have hsplit16 : optTail16 =
        leBytes64 (word64OfBytesLE optTail16 0) ++ leBytes64 (word64OfBytesLE optTail16 8) := by
      have h0 := Carbon.Pure.leBytes64_word64OfBytesLE (xs := optTail16) (off := 0) (by omega)
      have h8 := Carbon.Pure.leBytes64_word64OfBytesLE (xs := optTail16) (off := 8) (by omega)
      simp only [List.drop_zero] at h0
      have hd8 : (optTail16.drop 8).take 8 = optTail16.drop 8 := List.take_of_length_le (by simp [ht16])
      rw [h0, h8, hd8, List.take_append_drop]
    conv in ptsTo (rb0.x1 + 8#64) .full _ =>
      rw [hsplit16, ptsTo_append (by simp),
          show (leBytes64 (word64OfBytesLE optTail16 0)).length = 8 by simp,
          show (rb0.x1 + 8#64) + 8#64 = rb0.x1 + 16#64 by bv_omega]
    conv in ptsTo (rb0.x1 + 8#64) .full _ => change ptsToU64 (rb0.x1 + 8#64) .full (word64OfBytesLE optTail16 0)
    conv in ptsTo (rb0.x1 + 16#64) .full _ => change ptsToU64 (rb0.x1 + 16#64) .full (word64OfBytesLE optTail16 8)
    refine Reaches.mono_pre (by sep_rw [ptsToU64_pair_eq rb0.x1]; exact Entails.rfl) <|
      Reaches.mono_pre (by dsimp only [HkdfSaltMem]; sep_frame)
        (hrun_extract vecNoneNicheWord (word64OfBytesLE optTail16 0) (word64OfBytesLE optTail16 8)
          0#64 emp (by rw [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide]; rfl)
          rfl rfl (Or.inl ⟨rfl, Or.inl rfl, by simp [HkdfSaltMem]⟩))
  · dsimp only [OptVecU8Own, RustVecU8Own]
    sym_open_inv as ⟨saltCap, saltPtr, _, hsaltLe, hsalt63, hsaltNe, hsaltBnd⟩
    simp only [↓reduceIte, List.length_nil, Nat.sub_zero, Carbon.ptsTo_nil, emp_sepConj,
      BitVec.add_zero] at hsaltLe ⊢
    refine Reaches.mono_pre (by sep_rw [ptsToU64_pair_eq rb0.x1]; exact Entails.rfl) ?_
    have harg0 : (if (BitVec.ofNat 64 saltCap + 1#64 == 0#64) = true then 0#64 else saltPtr) = saltPtr := by
      rw [cap_add1_ne_zero hsalt63]; rfl
    have hregs : HkdfSaltRegs saltPtr 0#64 saltPtr (some []) :=
      ⟨rfl, hsaltNe, rfl, by simp; omega, by decide⟩
    by_cases hsc0 : saltCap = 0
    · subst hsc0; simp only [↓reduceIte]
      refine Reaches.mono_pre (by dsimp only [HkdfSaltMem]; rw [Carbon.ptsTo_nil]; sep_frame)
        (hrun_extract 0#64 saltPtr 0#64 saltPtr emp harg0 hregs
          (hkdfExtractRawBytes_some_nil_eq_none F mkg.seed)
          (Or.inl ⟨rfl, Or.inr rfl, by simp [HkdfSaltMem, Carbon.ptsTo_nil]⟩))
    · simp only [hsc0, ↓reduceIte]
      refine Reaches.mono_pre (by dsimp only [HkdfSaltMem]; rw [Carbon.ptsTo_nil]; sep_frame)
        (hrun_extract (BitVec.ofNat 64 saltCap) saltPtr 0#64 saltPtr
          (ptsToUninit saltPtr saltCap ∗ m.Block saltPtr saltCap) harg0 hregs
          (hkdfExtractRawBytes_some_nil_eq_none F mkg.seed)
          (Or.inr ⟨[], saltCap, Or.inl ⟨rfl, rfl⟩, by omega, Nat.zero_le _, hsalt63, hsaltNe, rfl,
            by simp [HkdfSaltMem, Carbon.ptsTo_nil]⟩))
  · dsimp only [OptVecU8Own, RustVecU8Own]
    have hs32_len : s32.toList.length = 32 := s32.2
    sym_open_inv as ⟨saltCap, saltPtr, _, hsalt32, hsalt63, hsaltNe, hsaltBnd⟩
    rw [hs32_len] at hsalt32 ⊢
    have hne0 : saltCap ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    have harg0 : (if (BitVec.ofNat 64 saltCap + 1#64 == 0#64) = true then 0#64 else saltPtr) = saltPtr := by
      rw [cap_add1_ne_zero hsalt63]; rfl
    have hregs : HkdfSaltRegs saltPtr 32#64 saltPtr (some s32.toList) :=
      ⟨rfl, hsaltNe, by simp [hs32_len], by rw [hs32_len]; omega, by rw [hs32_len]; decide⟩
    refine Reaches.mono_pre (by sep_rw [ptsToU64_pair_eq rb0.x1]; exact Entails.rfl) <|
      Reaches.mono_pre (by dsimp only [HkdfSaltMem]; sep_frame)
        (hrun_extract (BitVec.ofNat 64 saltCap) saltPtr 32#64 saltPtr
          (ptsToUninit (saltPtr + 32#64) (saltCap - 32) ∗ m.Block saltPtr saltCap) harg0 hregs rfl
          (Or.inr ⟨s32.toList, saltCap, Or.inr ⟨s32, rfl, rfl⟩, by omega,
            by rw [hs32_len]; exact hsalt32, hsalt63, hsaltNe, rfl,
            by dsimp only [HkdfSaltMem]; rw [hs32_len]⟩))

/-- Core `.seed g` proof for `MessageKeyGenerator::generate_keys` (`0-sorry`). -/
theorem message_key_gen_generate_keys_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat)
    (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr mkgGenerateKeysAtom.id) ctx
      (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr
        mkg salt physAvail slotsAvail stackNeed) :=
  mkg_generate_keys_core m F mkgPtr optKeyPtr sretPtr mkg (salt.map List.Vector.toList) salt
    (match salt with | none => Or.inl ⟨rfl, rfl⟩ | some s32 => Or.inr (Or.inr ⟨s32, rfl, rfl⟩))
    physAvail slotsAvail stackNeed hstack hpl hrat hcrypto hrt hm hextCrypto hmemset

/-- `MessageKeyGenerator::generate_keys` when `pqKeyOpt = some []` (`0-sorry`). -/
theorem message_key_gen_generate_keys_some_nil_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator)
    (physAvail slotsAvail stackNeed : Nat)
    (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysSomeNilCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr
        mkg physAvail slotsAvail stackNeed) := by
  unfold mkgGenerateKeysSym; rw [hpl.sym_45]
  exact mkg_generate_keys_core m F mkgPtr optKeyPtr sretPtr mkg (some []) none
    (Or.inr (Or.inl ⟨rfl, rfl⟩)) physAvail slotsAvail stackNeed hstack hpl hrat hcrypto hrt hm
    hextCrypto hmemset

theorem message_key_gen_generate_keys_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat)
    (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr messageKeyGenGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr
        mkg salt physAvail slotsAvail stackNeed) := by
  unfold messageKeyGenGenerateKeysSym mkgGenerateKeysSym
  rw [hpl.sym_45]
  exact message_key_gen_generate_keys_atom_ok m F mkgPtr optKeyPtr sretPtr mkg salt
    physAvail slotsAvail stackNeed hstack hpl hrat hcrypto hrt hm hextCrypto hmemset

end LibsignalBinary.Proofs.Protocol.RatchetKeys3
