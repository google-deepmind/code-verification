/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDrops3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a

/-!
# `message_decrypt_prekey` `+0x2070 -> +0x2cd4 -> +0x3054` SPE Push & Loop Exit (`Cli.HandshakeDecryptPrekeyPrev2e`)

Proves `PrevSpeSliceOwn`, `relocAny_speAnyOwn`, `mdp_prev_2070_to_2cd4`, and `mdp_prev_2cd4_to_3054`
for the archived-session version-mismatch path of `message_decrypt_prekey` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsToUninit_add StackBelow regsOwn Reaches
  sepConj_assoc emp_sepConj sepConj_emp sepExists_mono sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_nil ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own vecNoneNicheWord speTagBaseWord SpeRuntimeVal
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  messageDecryptPrekeyClosureAtom
  tryDecryptFromRecordClosureSpec_frameX16 tryDecryptFromRecordClosureSpec_frameX30
  try_decrypt_from_record_closure_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.HandshakeDrops3 (handshake_drop_glue_session_structure_hrm_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (spe_copy_tag_own)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  ptsToU128_pair_eq readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SimdV10To15Eq simdV10To15Eq_step
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs simdV10To15Eq_upd
  reaches_pers_extract liftMdpSymOk liftMdpAtomOk reaches_with_mdpSub
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (reaches_exit_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  reaches_sep_pure_left RelocAny relocAny_ptsTo relocAny_exists
  relocAny_congr relocAny_pair relocAny_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a (
  mdpPrev2070Atom mdpPrev2070Atom_ok hrm_ctx_cst8_50_bytes
)

attribute [local simp]
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
  tryDecryptFromRecordClosureSpec_frameX16 tryDecryptFromRecordClosureSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

/-! ## 1. `PrevSpeSliceOwn`, `relocAny_speAnyOwn`, & Spatial Split Helpers -/

/-- Contiguous slice of `n` `48`-byte `SignalProtocolError` values in the `errors` `Vec` buffer
(definitionally equal to `HandshakeDecryptPrekey3a1.SpeSliceOwn` on concrete lengths `0, 1, 2`). -/
@[expose] def PrevSpeSliceOwn (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) : Nat → SepProp
  | 0 => emp
  | k + 1 => SignalProtocolErrorAnyOwn block ptr .full ∗ PrevSpeSliceOwn block (ptr + 48#64) k

private theorem relocAny_speValOwn (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (rv : SpeRuntimeVal) : RelocAny (fun p => SignalProtocolErrorValOwn block p dq rv) dq 48 := by
  cases rv with
  | copy tag pl40 =>
    intro src; dsimp only [SignalProtocolErrorValOwn]
    refine pure_sepConj_elim_left fun ⟨_, htag, hlen⟩ => ?_
    let w := speTagBaseWord + BitVec.ofNat 64 tag
    have h48 := relocAny_pair (n1 := 8) (n2 := 40) (by decide)
      (by simpa [leBytes64] using relocAny_ptsTo dq (leBytes64 w))
      (hlen ▸ relocAny_ptsTo dq pl40) src
    dsimp only at h48
    refine Entails.trans h48 (sepExists_mono fun raw => sepExists_mono fun H => ?_)
    refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
    exact pure_sepConj_intro_left
      ⟨hl, fun dst hdst => pure_sepConj_intro_left ⟨hdst, htag, hlen⟩ (hr dst hdst)⟩ Entails.rfl
  | withString tag strBs tail16 =>
    intro src; dsimp only [SignalProtocolErrorValOwn]
    refine pure_sepConj_elim_left fun ⟨_, htag, hlen⟩ => ?_
    let w := speTagBaseWord + BitVec.ofNat 64 tag
    have h48 := relocAny_congr
      (Q := fun p => ptsToU64 p dq w ∗ RustVecU8Own block (p + 8#64) dq strBs ∗ ptsTo (p + 32#64) dq tail16)
      (fun p => by
        dsimp only [ptsToU64, BitVec.ofNat_eq_ofNat]
        rw [show (p + 8#64) + 24#64 = p + 32#64 by bv_omega])
      (relocAny_pair (n1 := 8) (n2 := 40) (by decide)
        (by simpa [leBytes64] using relocAny_ptsTo dq (leBytes64 w))
        (relocAny_pair (n1 := 24) (n2 := 16) (by decide)
          (relocAny_vecU8 block dq strBs) (hlen ▸ relocAny_ptsTo dq tail16))) src
    dsimp only at h48
    refine Entails.trans h48 (sepExists_mono fun raw => sepExists_mono fun H => ?_)
    refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
    exact pure_sepConj_intro_left
      ⟨hl, fun dst hdst => pure_sepConj_intro_left ⟨hdst, htag, hlen⟩ (hr dst hdst)⟩ Entails.rfl
  | sessionNotFound opt tail =>
    cases opt with
    | none =>
      intro src; dsimp only [SignalProtocolErrorValOwn]
      refine pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
      have h48 := relocAny_pair (n1 := 8) (n2 := 40) (by decide)
        (by simpa [leBytes64] using relocAny_ptsTo dq (leBytes64 vecNoneNicheWord))
        (hlen ▸ relocAny_ptsTo dq tail) src
      dsimp only at h48
      refine Entails.trans h48 (sepExists_mono fun raw => sepExists_mono fun H => ?_)
      refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨hl, fun dst hdst => pure_sepConj_intro_left ⟨hdst, hlen⟩ (hr dst hdst)⟩ Entails.rfl
    | some nameBs =>
      intro src; dsimp only [SignalProtocolErrorValOwn]
      refine pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
      have h48 := relocAny_pair (n1 := 24) (n2 := 24) (by decide)
        (relocAny_vecU8 block dq nameBs) (hlen ▸ relocAny_ptsTo dq tail) src
      dsimp only at h48
      refine Entails.trans h48 (sepExists_mono fun raw => sepExists_mono fun H => ?_)
      refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨hl, fun dst hdst => pure_sepConj_intro_left ⟨hdst, hlen⟩ (hr dst hdst)⟩ Entails.rfl

theorem relocAny_speAnyOwn (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    RelocAny (fun p => SignalProtocolErrorAnyOwn block p dq) dq 48 :=
  relocAny_exists (relocAny_speValOwn block dq)

theorem split_ptsTo_48_p32 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE (bs.drop 16) 0)) ∗
        ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0)) := by
  rw [split_ptsTo_word128 p (n := 32) h,
      split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [h]),
      split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [h])]
  have hnil : List.drop 16 (List.drop 16 (List.drop 16 bs)) = [] := by simp [h]
  rw [hnil, ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  rw [← sepConj_assoc, ptsToU128_pair_eq]

theorem uninit_split_2 (p : BitVec 64) (a b : Nat) (hab : a + b ≤ 2 ^ 64) :
    ptsToUninit p (a + b) = (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b) :=
  ptsToUninit_add hab

theorem uninit_split_3 (p : BitVec 64) (a b c : Nat)
    (habc : a + b + c < 2 ^ 64) :
    ptsToUninit p (a + b + c) =
      (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b ∗
        ptsToUninit (p + BitVec.ofNat 64 (a + b)) c) := by
  have h1 := ptsToUninit_add (addr := p) (m := a) (n := b + c) (by omega)
  have h2 := ptsToUninit_add (addr := p + BitVec.ofNat 64 a) (m := b) (n := c) (by omega)
  have ha_eq : (p + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a + b < 2 ^ 64)]
  rw [show a + b + c = a + (b + c) by omega, h1, h2, ha_eq, ← sepConj_assoc]

theorem zero128_split (p : BitVec 64) :
    ptsToU128 p .full 0#128 = (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64) := by
  dsimp only [ptsToU128, ptsToU64]
  have h128 : leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 := by decide
  rw [h128, ptsTo_append (by decide), show (leBytes64 0#64).length = 8 by decide]

theorem zero64_split_u32 (p : BitVec 64) :
    ptsToU64 p .full 0#64 = (ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  dsimp only [ptsToU64, ptsToU32]
  have h64 : leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 := by decide
  rw [h64, ptsTo_append (by decide), show (leBytes32 0#32).length = 4 by decide]

/-- Uninitialized 20-chunk layout of `spF + 0x940..0xa98` (`344` bytes) matching the exact disjoint
stores of `mdpPrev1e38Atom` (`+0x1ee8..+0x1f38`). -/
@[expose] def EmptySessionUninitOwn (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 0x940#64) 8 ∗ ptsToUninit (spF + 0x948#64) 8 ∗
  ptsToUninit (spF + 0x950#64) 16 ∗ ptsToUninit (spF + 0x960#64) 8 ∗
  ptsToUninit (spF + 0x968#64) 16 ∗ ptsToUninit (spF + 0x978#64) 8 ∗
  ptsToUninit (spF + 0x980#64) 16 ∗ ptsToUninit (spF + 0x990#64) 8 ∗
  ptsToUninit (spF + 0x998#64) 16 ∗ ptsToUninit (spF + 0x9a8#64) 8 ∗
  ptsToUninit (spF + 0x9b0#64) 16 ∗ ptsToUninit (spF + 0x9c0#64) 8 ∗
  ptsToUninit (spF + 0x9c8#64) 16 ∗ ptsToUninit (spF + 0x9d8#64) 96 ∗
  ptsToUninit (spF + 0xa38#64) 8 ∗ ptsToUninit (spF + 0xa40#64) 40 ∗
  ptsToUninit (spF + 0xa68#64) 8 ∗ ptsToUninit (spF + 0xa70#64) 24 ∗
  ptsToUninit (spF + 0xa88#64) 8 ∗ ptsToUninit (spF + 0xa90#64) 8

theorem split_emptySession_344 (spF : BitVec 64) :
    ptsToUninit (spF + 0x940#64) 344 = EmptySessionUninitOwn spF := by
  dsimp only [EmptySessionUninitOwn]
  have h24 : ∀ (off : BitVec 64),
      ptsToUninit (spF + off) 24 =
        (ptsToUninit (spF + off) 8 ∗ ptsToUninit ((spF + off) + 8#64) 16) :=
    fun off => uninit_split_2 (spF + off) 8 16 (by decide)
  rw [show (344 : Nat) = 8 + 144 + 192 from rfl,
      uninit_split_3 (spF + 0x940#64) 8 144 192 (by decide),
      show (144 : Nat) = 24 + 24 + 96 from rfl,
      uninit_split_3 ((spF + 0x940#64) + BitVec.ofNat 64 8) 24 24 96 (by decide),
      show (96 : Nat) = 24 + 24 + 48 from rfl,
      uninit_split_3 (((spF + 0x940#64) + BitVec.ofNat 64 8) + BitVec.ofNat 64 48) 24 24 48 (by decide),
      show (48 : Nat) = 24 + 24 from rfl,
      uninit_split_2 ((((spF + 0x940#64) + BitVec.ofNat 64 8) + BitVec.ofNat 64 48) + BitVec.ofNat 64 48)
        24 24 (by decide),
      show (192 : Nat) = 96 + 48 + 48 from rfl,
      uninit_split_3 ((spF + 0x940#64) + BitVec.ofNat 64 152) 96 48 48 (by decide),
      show (48 : Nat) = 8 + 40 from rfl,
      uninit_split_2 (((spF + 0x940#64) + BitVec.ofNat 64 152) + BitVec.ofNat 64 96) 8 40 (by decide),
      show (8 + 40 : Nat) = 8 + 24 + 16 from rfl,
      uninit_split_3 (((spF + 0x940#64) + BitVec.ofNat 64 152) + BitVec.ofNat 64 144) 8 24 16 (by decide)]
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  rw [h24 0x948#64, h24 0x960#64, h24 0x978#64, h24 0x990#64, h24 0x9a8#64, h24 0x9c0#64,
      show (16 : Nat) = 8 + 8 from rfl,
      uninit_split_2 (spF + 0xa88#64) 8 8 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem merge_prev_scratch_3f8 (spF : BitVec 64) :
    (ptsToUninit (spF + 0x3f8#64) 376 ∗
      ptsToUninit (spF + 0x570#64) 320 ∗
      ptsToUninit (spF + 0x6b0#64) 320 ∗
      ptsToUninit (spF + 0x7f0#64) 320 ∗
      ptsToUninit (spF + 0x930#64) 16 ∗
      ptsToUninit (spF + 0x940#64) 344 ∗
      ptsToUninit (spF + 0xa98#64) 8 ∗
      ptsToUninit (spF + 0xaa0#64) 104 ∗
      ptsToUninit (spF + 0xb08#64) 240 ∗
      ptsToUninit (spF + 0xbf8#64) 8 ∗
      ptsToUninit (spF + 0xc00#64) 104 ∗
      ptsToUninit (spF + 0xc68#64) 24) =
    ptsToUninit (spF + 0x3f8#64) 0x888 := by
  symm
  rw [show (0x888 : Nat) = 376 + 960 + 848 from rfl,
      uninit_split_3 (spF + 0x3f8#64) 376 960 848 (by decide),
      show (960 : Nat) = 320 + 320 + 320 from rfl,
      uninit_split_3 ((spF + 0x3f8#64) + BitVec.ofNat 64 376) 320 320 320 (by decide),
      show (848 : Nat) = 16 + 344 + 488 from rfl,
      uninit_split_3 ((spF + 0x3f8#64) + BitVec.ofNat 64 1336) 16 344 488 (by decide),
      show (488 : Nat) = 8 + 104 + 376 from rfl,
      uninit_split_3 (((spF + 0x3f8#64) + BitVec.ofNat 64 1336) + BitVec.ofNat 64 360) 8 104 376 (by decide),
      show (376 : Nat) = 240 + 8 + 128 from rfl,
      uninit_split_3 ((((spF + 0x3f8#64) + BitVec.ofNat 64 1336) + BitVec.ofNat 64 360) + BitVec.ofNat 64 112)
        240 8 128 (by decide),
      show (128 : Nat) = 104 + 24 from rfl,
      uninit_split_2 (((((spF + 0x3f8#64) + BitVec.ofNat 64 1336) + BitVec.ofNat 64 360) +
        BitVec.ofNat 64 112) + BitVec.ofNat 64 248) 104 24 (by decide)]
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem split_prev_scratch_3f8 (spF : BitVec 64) :
    ptsToUninit (spF + 0x3f8#64) 0x888 =
      (ptsToUninit (spF + 0x3f8#64) 376 ∗
        ptsToUninit (spF + 0x570#64) 320 ∗
        ptsToUninit (spF + 0x6b0#64) 320 ∗
        ptsToUninit (spF + 0x7f0#64) 320 ∗
        ptsToUninit (spF + 0x930#64) 8 ∗
        ptsToUninit (spF + 0x938#64) 8 ∗
        EmptySessionUninitOwn spF ∗
        ptsToUninit (spF + 0xa98#64) 8 ∗
        ptsToUninit (spF + 0xaa0#64) 104 ∗
        ptsToUninit (spF + 0xb08#64) 240 ∗
        ptsToUninit (spF + 0xbf8#64) 8 ∗
        ptsToUninit (spF + 0xc00#64) 104 ∗
        ptsToUninit (spF + 0xc68#64) 24) := by
  rw [← merge_prev_scratch_3f8 spF,
      show (16 : Nat) = 8 + 8 from rfl, uninit_split_2 (spF + 0x930#64) 8 8 (by decide),
      split_emptySession_344 spF]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-! ## 2. `+0x2070 -> +0x2cd4 -> +0x3054` SPE Push, Drop, & Error-Exit Entry -/

set_option maxHeartbeats 400000 in
/-- Shared tail `+0x20b8..+0x20f8 -> +0x2cd4` of `mdpPrev2070Atom` once `2 ≤ errCap'` holds. -/
private theorem mdp_prev_20b8_to_2cd4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs) (old_sd : ProtoSessionData)
    (msgVer32 : BitVec 32) (pad36 : List (BitVec 8))
    (prevBuf errBuf' : BitVec 64) (errCap' rem pa sa : Nat)
    (rb0 r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 128 + m.freeStackNeed ≤ rem)
    (hl36 : pad36.length = 36)
    (hecap2 : 2 ≤ errCap') (hecap48 : 48 * errCap' < 2 ^ 63)
    (hebuf_nz : errBuf' ≠ 0#64) (hebuf_al : errBuf'.toNat % 8 = 0)
    (hebuf_bd : errBuf'.toNat + 48 * errCap' ≤ 2 ^ 64)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp : r.sp = rb0.sp - 0xcf0#64)
    (hx19 : r.x19 = a.futPtr) (hx20 : r.x20 = a.pollSretPtr)
    (hx22 : r.x22 = 1#64) (hx23 : r.x23 = (rb0.sp - 0xcf0#64) + 0xaa0#64)
    (hx25 : r.x25 = 0#64) (hx26 : r.x26 = prevBuf)
    (hsimd : SimdV10To15Eq rb0 r)
    (hk : ∀ rOut : MachineRegs,
      rOut.sp = rb0.sp - 0xcf0#64 →
      rOut.x19 = a.futPtr → rOut.x20 = a.pollSretPtr →
      SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2cd4#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
          ptsToU64 ((rb0.sp - 0xcf0#64) + 0xc8#64) .full (prevBuf + 24#64) ∗
          ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3d8#64) .full (BitVec.ofNat 64 errCap') ∗
          ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3e0#64) .full errBuf' ∗
          ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3e8#64) .full 2#64 ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0x940#64) 344 ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0xaa0#64) 104 ∗
          PrevSpeSliceOwn m.Block errBuf' 2 ∗
          ptsToUninit (errBuf' + 96#64) (48 * (errCap' - 2)) ∗
          m.Block errBuf' (48 * errCap') ∗
          m.Heap pa sa ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x20b8#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU64 (spF + 0xc8#64) .full (prevBuf + 24#64) ∗
        ptsToU64 (spF + 0x3d8#64) .full (BitVec.ofNat 64 errCap') ∗
        ptsToU64 (spF + 0x3e0#64) .full errBuf' ∗
        ptsToU64 (spF + 0x3e8#64) .full 1#64 ∗
        SessionStructureOwn m.Block (spF + 0x940#64) .full old_sd ∗
        ptsToU64 (spF + 0xaa0#64) .full 0x8000000000000006#64 ∗
        ptsToU32 (spF + 0xaa8#64) .full msgVer32 ∗
        ptsTo (spF + 0xaac#64) .full pad36 ∗
        ptsToUninit (spF + 0xad0#64) 56 ∗
        SignalProtocolErrorAnyOwn m.Block errBuf' .full ∗
        ptsToUninit (errBuf' + 48#64) (48 * (errCap' - 1)) ∗
        m.Block errBuf' (48 * errCap') ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h940_al : (spF + 0x940#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h940_nz : spF + 0x940#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; have _ := h940_al; have _ := h940_nz; have _ := hecap48; have _ := hebuf_nz; have _ := hebuf_al
  have hl8_6 : (leBytes64 0x8000000000000006#64).length = 8 := rfl
  have hl4_v : (leBytes32 msgVer32).length = 4 := rfl
  let spe6Bs := leBytes64 0x8000000000000006#64 ++ (leBytes32 msgVer32 ++ pad36)
  have hspe6_len : spe6Bs.length = 48 := by simp [spe6Bs, hl8_6, hl4_v, hl36]
  have hpack_src :
      (ptsToU64 (spF + 0xaa0#64) .full 0x8000000000000006#64 ∗
        ptsToU32 (spF + 0xaa8#64) .full msgVer32 ∗
        ptsTo (spF + 0xaac#64) .full pad36) =
      ptsTo (spF + 0xaa0#64) .full spe6Bs := by
    dsimp only [spe6Bs, ptsToU64, ptsToU32, spF]
    rw [ptsTo_append (addr := (rb0.sp - 0xcf0#64) + 0xaa0#64) (by simp [hl8_6, hl4_v, hl36]),
        hl8_6,
        show ((rb0.sp - 0xcf0#64) + 0xaa0#64) + BitVec.ofNat 64 8 = (rb0.sp - 0xcf0#64) + 0xaa8#64 by bv_omega,
        ptsTo_append (addr := (rb0.sp - 0xcf0#64) + 0xaa8#64) (by simp [hl4_v, hl36]),
        hl4_v,
        show ((rb0.sp - 0xcf0#64) + 0xaa8#64) + BitVec.ofNat 64 4 = (rb0.sp - 0xcf0#64) + 0xaac#64 by bv_omega]
  have hsplit_eb : ptsToUninit (errBuf' + 48#64) (48 * (errCap' - 1)) =
      (ptsToUninit (errBuf' + 48#64) 32 ∗ ptsToUninit (errBuf' + 80#64) 16 ∗
        ptsToUninit (errBuf' + 96#64) (48 * (errCap' - 2))) := by
    rw [show 48 * (errCap' - 1) = 32 + 16 + 48 * (errCap' - 2) by omega,
        uninit_split_3 (errBuf' + 48#64) 32 16 (48 * (errCap' - 2)) (by omega)]
    simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hpack_src]
  sep_rw [Entails.of_eq (split_ptsTo_48_p32 ((rb0.sp - 0xcf0#64) + 0xaa0#64) hspe6_len)]
  sep_rw [Entails.of_eq hsplit_eb]
  refine reaches_with_mdpSub mdpPrev2070Atom 0x2070 0x48 hpl hctx mdpPrev2070Atom_ok
    (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hsub; have _ := hven mdpPrev2070Atom.id 0x70
  have hr : r = { r with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
                         x22 := 1#64, x23 := spF + 0xaa0#64, x25 := 0#64, x26 := prevBuf } := by
    revert r; intro r0 hsp hx19 hx20 hx22 hx23 hx25 hx26 _
    cases r0; dsimp only [spF] at hsp hx19 hx20 hx22 hx23 hx25 hx26 ⊢
    rw [hsp, hx19, hx20, hx22, hx23, hx25, hx26]
  rw [hr]; dsimp only [spF]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 7
  rw [show errBuf' + 1#64 * BitVec.zeroExtend 64 (BitVec.truncate 32 48#64) = errBuf' + 48#64 by bv_omega]
  sym_steps 3
  sym_call (liftMdpAtomOk mdpPrev2070Atom 0x2070
    (handshake_drop_glue_session_structure_hrm_ok m ((rb0.sp - 0xcf0#64) + 0x940#64)
      old_sd pa sa hpl hctx hrt_ctx hm))
  have hcsD : CalleeSavedPreserved _ _ := ‹_›
  sym_steps 4
  sym_branch hbne_loop
  · sym_steps 1; sym_bind_regs rOut
    refine reaches_exit_sub pl ctx 0x2cd4#64 ?_
    have hsrc_full :
        (ptsTo ((rb0.sp - 0xcf0#64) + 0xaa0#64) .full
            (leBytes128 (word128OfBytesLE spe6Bs 0) ++ leBytes128 (word128OfBytesLE (spe6Bs.drop 16) 0)) ∗
          ptsToU128 ((rb0.sp - 0xcf0#64) + 0xac0#64) .full (word128OfBytesLE (spe6Bs.drop 32) 0)) =
        ptsTo ((rb0.sp - 0xcf0#64) + 0xaa0#64) .full spe6Bs := by
      have hq := split_ptsTo_48_p32 ((rb0.sp - 0xcf0#64) + 0xaa0#64) hspe6_len
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq
      exact hq.symm
    have hdst_spe2 :
        (ptsTo (errBuf' + 48#64) .full
            (leBytes128 (word128OfBytesLE spe6Bs 0) ++ leBytes128 (word128OfBytesLE (spe6Bs.drop 16) 0)) ∗
          ptsToU128 (errBuf' + 80#64) .full (word128OfBytesLE (spe6Bs.drop 32) 0)) ⊢
        SignalProtocolErrorAnyOwn m.Block (errBuf' + 48#64) .full := by
      have hq := split_ptsTo_48_p32 (errBuf' + 48#64) hspe6_len
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq
      rw [← hq]; dsimp only [spe6Bs]
      rw [ptsTo_append (addr := errBuf' + 48#64) (by simp [hl8_6, hl4_v, hl36]),
          hl8_6, show (errBuf' + 48#64) + BitVec.ofNat 64 8 = (errBuf' + 48#64) + 8#64 from rfl]
      exact spe_copy_tag_own m.Block (errBuf' + 48#64) 6
        (bs := leBytes32 msgVer32 ++ pad36) (by bv_omega) rfl (by simp [hl4_v, hl36])
    sep_rw [Entails.of_eq hsrc_full]
    refine reaches_forget_ptsTo ((rb0.sp - 0xcf0#64) + 0xaa0#64) 48
      (by sep_frame; exact Entails.rfl) hspe6_len ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcf0#64) + 0xaa0#64) 48 56 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hdst_spe2 (by sep_frame; exact Entails.rfl) ?_
    have hsimd_o : SimdV10To15Eq rb0 rOut := simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsD)
    refine Reaches.mono_pre ?_ (hk rOut rfl rfl rfl hsimd_o)
    dsimp only [PrevSpeSliceOwn]; rw [sepConj_emp]; sep_frame

private theorem simdV10To15Eq_call2 {r0 r1 r2 r3 r4 : MachineRegs}
    (h01 : SimdV10To15Eq r0 r1) (h23 : CalleeSavedPreserved r2 r3)
    (h12 : SimdV10To15Eq r1 r2 := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (h34 : SimdV10To15Eq r3 r4 := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    SimdV10To15Eq r0 r4 := by
  have h02 : SimdV10To15Eq r0 r2 :=
    ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, h12.2.2.1.trans h01.2.2.1,
     h12.2.2.2.1.trans h01.2.2.2.1, h12.2.2.2.2.1.trans h01.2.2.2.2.1,
     h12.2.2.2.2.2.trans h01.2.2.2.2.2⟩
  have h03 := simdV10To15Eq_step h02 h23
  exact ⟨h34.1.trans h03.1, h34.2.1.trans h03.2.1, h34.2.2.1.trans h03.2.2.1,
         h34.2.2.2.1.trans h03.2.2.2.1, h34.2.2.2.2.1.trans h03.2.2.2.2.1,
         h34.2.2.2.2.2.trans h03.2.2.2.2.2⟩

set_option maxHeartbeats 400000 in
/-- Steps `+0x2070..+0x20f8 -> +0x2cd4` across `try_decrypt_from_record_closure`, optional
`grow_one_spe`, 48-byte SPE push, and `drop_glue<SessionStructure>`. -/
theorem mdp_prev_2070_to_2cd4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (a : MdpArgs)
    (old_sd : ProtoSessionData) (msgVer32 : BitVec 32)
    (prevBuf errBuf : BitVec 64) (errCap rem pa sa : Nat)
    (rb0 r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : max 432 (max pops.callStack (128 + m.freeStackNeed)) ≤ rem)
    (hecap_pos : 0 < errCap) (hecap48 : 48 * errCap < 2 ^ 63)
    (hebuf_nz : errBuf ≠ 0#64) (hebuf_al : errBuf.toNat % 8 = 0)
    (hebuf_bd : errBuf.toNat + 48 * errCap ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    {abortPre : SepProp} (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hsp : r.sp = rb0.sp - 0xcf0#64)
    (hx9 : r.x9 = msgVer32.zeroExtend 64)
    (hx19 : r.x19 = a.futPtr) (hx20 : r.x20 = a.pollSretPtr)
    (hx25 : r.x25 = 0#64) (hx26 : r.x26 = prevBuf)
    (hsimd : SimdV10To15Eq rb0 r)
    (hk : ∀ (rOut : MachineRegs) (errCap' pa' sa' : Nat) (errBuf' : BitVec 64),
      2 ≤ errCap' → 48 * errCap' < 2 ^ 63 →
      errBuf' ≠ 0#64 → errBuf'.toNat % 8 = 0 →
      errBuf'.toNat + 48 * errCap' ≤ 2 ^ 64 →
      pa - pops.callPhys ≤ pa' → sa - pops.callSlots ≤ sa' →
      rOut.sp = rb0.sp - 0xcf0#64 →
      rOut.x19 = a.futPtr → rOut.x20 = a.pollSretPtr →
      SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2cd4#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
          ptsToU64 ((rb0.sp - 0xcf0#64) + 0xc8#64) .full (prevBuf + 24#64) ∗
          ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3d8#64) .full (BitVec.ofNat 64 errCap') ∗
          ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3e0#64) .full errBuf' ∗
          ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3e8#64) .full 2#64 ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0x940#64) 344 ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0xaa0#64) 104 ∗
          PrevSpeSliceOwn m.Block errBuf' 2 ∗
          ptsToUninit (errBuf' + 96#64) (48 * (errCap' - 2)) ∗
          m.Block errBuf' (48 * errCap') ∗
          m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2070#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU64 (spF + 0xc8#64) .full (prevBuf + 24#64) ∗
        ptsToU64 (spF + 0x3d8#64) .full (BitVec.ofNat 64 errCap) ∗
        ptsToU64 (spF + 0x3e0#64) .full errBuf ∗
        ptsToU64 (spF + 0x3e8#64) .full 1#64 ∗
        SessionStructureOwn m.Block (spF + 0x940#64) .full old_sd ∗
        ptsToUninit (spF + 0xaa0#64) 104 ∗
        PrevSpeSliceOwn m.Block errBuf 1 ∗
        ptsToUninit (errBuf + 48#64) (48 * (errCap - 1)) ∗
        m.Block errBuf (48 * errCap) ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have huaa0 : ptsToUninit (spF + 0xaa0#64) 104 =
      (ptsToUninit (spF + 0xaa0#64) 8 ∗ ptsToUninit (spF + 0xaa8#64) 4 ∗
        ptsToUninit (spF + 0xaac#64) 36 ∗ ptsToUninit (spF + 0xad0#64) 56) := by
    rw [show (104 : Nat) = 8 + 4 + 92 from rfl,
        uninit_split_3 (spF + 0xaa0#64) 8 4 92 (by decide),
        show (92 : Nat) = 36 + 56 from rfl,
        uninit_split_2 ((spF + 0xaa0#64) + BitVec.ofNat 64 12) 36 56 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [huaa0]
  dsimp only [PrevSpeSliceOwn]; rw [sepConj_emp]
  refine reaches_pers_extract (hrm_ctx_cst8_50_bytes hctx) ?_
  refine reaches_mat_uninit (spF + 0xaac#64) 36 (by sep_frame; exact Entails.rfl) fun pad36 hl36 => ?_
  refine reaches_with_mdpSub mdpPrev2070Atom 0x2070 0 hpl hctx mdpPrev2070Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hsub
  have _ := hven mdpPrev2070Atom.id 0x28
  have _ := hven mdpPrev2070Atom.id 0x44
  have hr : r = { r with sp := spF, x9 := msgVer32.zeroExtend 64,
                         x19 := a.futPtr, x20 := a.pollSretPtr, x25 := 0#64, x26 := prevBuf } := by
    cases r; dsimp only [spF] at hsp hx9 hx19 hx20 hx25 hx26 ⊢
    rw [hsp, hx9, hx19, hx20, hx25, hx26]
  rw [hr]; dsimp only [spF, ptsToU32]
  have hrem_432 : 432 ≤ rem := by omega
  have hrem_grow : pops.callStack ≤ rem := by omega
  have hrem_drop : 128 + m.freeStackNeed ≤ rem := by omega
  have _ := hspF_al; have _ := hrem_432; have _ := hrem_grow
  sym_steps 10
  sym_call (liftMdpAtomOk mdpPrev2070Atom 0x2070 (try_decrypt_from_record_closure_ok hctx hlog))
  have hcs1 : CalleeSavedPreserved _ _ := ‹_›
  sym_steps 4; sym_branch hbne_ecap
  · have hecap2 : 2 ≤ errCap := by
      by_contra hlt2
      have heq1 : errCap = 1 := by omega
      rw [heq1] at hbne_ecap
      exact absurd hbne_ecap (by decide)
    sym_bind_regs r20b8
    refine reaches_exit_sub pl ctx 0x20b8#64 ?_
    refine Reaches.mono_pre (by dsimp only [ptsToU32]; sep_frame) <|
      mdp_prev_20b8_to_2cd4 m a old_sd msgVer32 pad36 prevBuf errBuf errCap rem pa sa
        rb0 r20b8 Frame post hsp0 hf_le hrem_drop hl36 hecap2 hecap48 hebuf_nz hebuf_al hebuf_bd
        hpl hctx hrt_ctx hm rfl rfl rfl rfl rfl rfl rfl
        (simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcs1))
        fun rOut hsp_o hx19_o hx20_o hsimd_o =>
          Reaches.mono_pre (by sep_frame)
            (hk rOut errCap pa sa errBuf hecap2 hecap48 hebuf_nz hebuf_al hebuf_bd
              (by omega) (by omega) hsp_o hx19_o hx20_o hsimd_o)
  · have hecap1 : errCap = 1 := by
      simp only [bne_eq_false_iff_eq] at hbne_ecap
      have ht := congrArg BitVec.toNat hbne_ecap
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : errCap < 2 ^ 64)] at ht
      omega
    subst hecap1
    have hrel_spe := relocAny_speAnyOwn m.Block .full errBuf
    sep_rw [hrel_spe]
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun raw0 => ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun Hspe => ?_
    refine reaches_sep_pure_left fun ⟨hraw48, hrec_spe⟩ => ?_
    sym_steps 1
    have h3d8_al : ((rb0.sp - 0xcf0#64) + 0x3d8#64).toNat % 8 = 0 := by bv_omega
    have h3d8_16 : ((rb0.sp - 0xcf0#64) + 0x3d8#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
    have hmax62 : 48 * max 4 (2 * 1) < 2 ^ 62 := by decide
    have hraw_le : raw0.length ≤ 48 * 1 := by omega
    have _ := h3d8_al; have _ := h3d8_16; have _ := hmax62; have _ := hraw_le
    rw [show 48 * (1 - 1) = 48 * 1 - raw0.length by omega,
        show errBuf + 48#64 = errBuf + BitVec.ofNat 64 raw0.length by rw [hraw48]]
    sym_call (liftMdpSymOk mdpPrev2070Atom 0x2070
      (hp.grow_one_spe_ok ((rb0.sp - 0xcf0#64) + 0x3d8#64) errBuf 1 raw0 pa sa (by decide)))
    have hcs2 : CalleeSavedPreserved _ _ := ‹_›
    sym_open_inv as ⟨errCap', errBuf', pa', sa', hgt1, _, hecap48', hebuf_nz', hebuf_al', hebuf_bd', hpa', hsa'⟩
    rw [hraw48, show 48 * errCap' - 48 = 48 * (errCap' - 1) by omega]
    sep_rw [hrec_spe errBuf' (by omega)]
    sym_bind_regs r20b8
    refine reaches_exit_sub pl ctx 0x20b8#64 ?_
    refine Reaches.mono_pre (by dsimp only [ptsToU32]; sep_frame) <|
      mdp_prev_20b8_to_2cd4 m a old_sd msgVer32 pad36 prevBuf errBuf' errCap' rem pa' sa'
        rb0 r20b8 Frame post hsp0 hf_le hrem_drop hl36 (by omega) hecap48' hebuf_nz' hebuf_al' hebuf_bd'
        hpl hctx hrt_ctx hm rfl rfl rfl rfl rfl rfl rfl
        (simdV10To15Eq_call2 (simdV10To15Eq_step hsimd hcs1) hcs2)
        fun rOut hsp_o hx19_o hx20_o hsimd_o =>
          Reaches.mono_pre (by sep_frame)
            (hk rOut errCap' pa' sa' errBuf' (by omega) hecap48' hebuf_nz' hebuf_al' hebuf_bd'
              hpa' hsa' hsp_o hx19_o hx20_o hsimd_o)

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e
