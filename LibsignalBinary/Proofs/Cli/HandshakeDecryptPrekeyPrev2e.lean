/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` `b317 -> b505` SPE Push & Loop Exit (`Cli.HandshakeDecryptPrekeyPrev2e`)

Proves `PrevSpeSliceOwn`, `relocAny_speAnyOwn`, spatial split helpers, and `mdp_prev_b317_to_b505`
for the archived-session version-mismatch path of `message_decrypt_prekey` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e

open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64 (leBytes32 leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (cliHsMsgDecryptPrekey_hints)
open AtomSep (
  SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsToUninit_add
  sepConj_assoc sepConj_emp sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_nil ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own vecNoneNicheWord speTagBaseWord SpeRuntimeVal
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (rawVecGrowOneSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  tryDecryptFromRecordClosureSpec try_decrypt_from_record_closure_ok
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (spe_copy_tag_own)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  ptsToU128_pair_eq readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpEnv MdpHab mdpMcs mdpSymAddr mdpWpBlock mdpWpOps mdpRegsOfGprs
  ab0_bound ab0_mod8 mdp_envs_rhs mdp_wp_abi_1
  mdp_wpBlock_elimBupd_of_pures_load mdp_reclaim_ptsTo_post
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c (
  mdp_materialize_post mdp_wpBlock_elimUninit_of_pures_load
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  RelocAny relocAny_ptsTo relocAny_exists relocAny_congr relocAny_pair relocAny_vecU8
)

attribute [local simp]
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

/-- Uninitialized 20-chunk layout of `ab 0 + 0x940..0xa98` (`344` bytes) matching the exact disjoint
stores of `b309` (`+0x1ee8..+0x1f38`). -/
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

/-! ## 2. `b317 -> b318 -> b319 -> b320 -> b321 -> b505` SPE Push, Drop, & Error-Exit Entry -/

local instance instMdpElimUninitBlk319 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimUninit (mdpWpBlock pl ctx m pops sops ab retPost tailPost 319 args) :=
  mdp_wpBlock_elimUninit_of_pures_load [] .w128 3 _ (by rfl) (by rfl)

local instance instMdpElimUninitBlk505 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimUninit (mdpWpBlock pl ctx m pops sops ab retPost tailPost 505 args) :=
  mdp_wpBlock_elimUninit_of_pures_load [(.allocaAddr 0 192, [])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk505 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 505 args) :=
  mdp_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 192, [])] .w64 0 _ (by rfl) (by rfl)

private abbrev mdpB319Args (ab : AllocaId → BitVec 64) (a : MdpArgs)
    (prevBuf : BitVec 64) (v8 v9 : BitVec 128) : List Val :=
  [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 prevBuf, .int .w64 1#64,
   .int .w64 (ab 0 + 0xc90#64), .int .w64 (ab 0 + 0x940#64), .int .w64 (ab 0 + 0xa88#64),
   .int .w64 1#64, .int .w64 (ab 0 + 0xaa0#64), .int .w64 0#64, .v128 v8, .v128 v9]

set_option maxHeartbeats 400000 in
/-- Shared tail `b319 -> b320 -> b321 -> b505` once `2 ≤ errCap'` holds. -/
private theorem mdp_prev_b319_to_b505 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (_hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    (old_sd : ProtoSessionData) (msgVer32 : BitVec 32)
    (prevBuf errBuf' : BitVec 64) (errCap' pa sa : Nat) (v8 v9 : BitVec 128)
    (hecap2 : 2 ≤ errCap') (hebuf_bd : errBuf'.toNat + 48 * errCap' ≤ 2 ^ 64) :
    (ctx ∗
     ptsToU64 (ab 0 + 0xc8#64) .full (prevBuf + 24#64) ∗
     ptsToU64 (ab 0 + 0x3d8#64) .full (BitVec.ofNat 64 errCap') ∗
     ptsToU64 (ab 0 + 0x3e0#64) .full errBuf' ∗
     ptsToU64 (ab 0 + 0x3e8#64) .full 1#64 ∗
     SessionStructureOwn m.Block (ab 0 + 0x940#64) .full old_sd ∗
     ptsToU64 (ab 0 + 0xaa0#64) .full 0x8000000000000006#64 ∗
     ptsToU32 (ab 0 + 0xaa8#64) .full msgVer32 ∗
     ptsToUninit (ab 0 + 0xaac#64) 36 ∗
     ptsToUninit (ab 0 + 0xad0#64) 56 ∗
     SignalProtocolErrorAnyOwn m.Block errBuf' .full ∗
     ptsToUninit (errBuf' + 48#64) (48 * (errCap' - 1)) ∗
     m.Block errBuf' (48 * errCap') ∗
     m.Heap pa sa ∗
     ((ctx ∗
       ptsToU64 (ab 0 + 0xc8#64) .full (prevBuf + 24#64) ∗
       ptsToU64 (ab 0 + 0x3d8#64) .full (BitVec.ofNat 64 errCap') ∗
       ptsToU64 (ab 0 + 0x3e0#64) .full errBuf' ∗
       ptsToU64 (ab 0 + 0x3e8#64) .full 2#64 ∗
       ptsToUninit (ab 0 + 0x940#64) 344 ∗
       ptsToUninit (ab 0 + 0xaa0#64) 104 ∗
       PrevSpeSliceOwn m.Block errBuf' 2 ∗
       ptsToUninit (errBuf' + 96#64) (48 * (errCap' - 2)) ∗
       m.Block errBuf' (48 * errCap') ∗
       m.Heap pa sa) -∗
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 505
        [.int .w64 a.futPtr, .int .w64 a.pollSretPtr,
         .int .w64 (ab 0 + 0xc90#64), .int .w64 1#64])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 319
      (mdpB319Args ab a prevBuf v8 v9) := by
  ipm enter as [hctx, hc8, h3d8, h3e0, h3e8, hss, haa0, haa8, hupad, hu56, hspe0, hueb, hblk, hheap, hk]
  ipm goal apply by mdp_materialize_post (ab 0 + 0xaac#64) 36
  ipm goal split left [hupad]; · ipm goal exact hupad
  ipm intro pure pad36; ipm intro pure hl36; ipm intro hpad36
  have hl8_6 : (leBytes64 0x8000000000000006#64).length = 8 := rfl
  have hl4_v : (leBytes32 msgVer32).length = 4 := rfl
  let spe6Bs := leBytes64 0x8000000000000006#64 ++ (leBytes32 msgVer32 ++ pad36)
  have hspe6_len : spe6Bs.length = 48 := by simp [spe6Bs, hl8_6, hl4_v, hl36]
  have hpack_src :
      (ptsToU64 (ab 0 + 0xaa0#64) .full 0x8000000000000006#64 ∗
       ptsToU32 (ab 0 + 0xaa8#64) .full msgVer32 ∗
       ptsTo (ab 0 + 0xaac#64) .full pad36) =
      ptsTo (ab 0 + 0xaa0#64) .full spe6Bs := by
    dsimp only [spe6Bs, ptsToU64, ptsToU32]
    rw [ptsTo_append (addr := ab 0 + 0xaa0#64) (by simp [hl8_6, hl4_v, hl36]),
        hl8_6, show (ab 0 + 0xaa0#64) + BitVec.ofNat 64 8 = ab 0 + 0xaa8#64 by bv_solve,
        ptsTo_append (addr := ab 0 + 0xaa8#64) (by simp [hl4_v, hl36]),
        hl4_v, show (ab 0 + 0xaa8#64) + BitVec.ofNat 64 4 = ab 0 + 0xaac#64 by bv_solve]
  have hsplit_src :
      ptsTo (ab 0 + 0xaa0#64) .full spe6Bs =
      (ptsToU128 (ab 0 + 0xaa0#64) .full (word128OfBytesLE spe6Bs 0) ∗
       ptsToU128 (ab 0 + 0xab0#64) .full (word128OfBytesLE (spe6Bs.drop 16) 0) ∗
       ptsToU128 (ab 0 + 0xac0#64) .full (word128OfBytesLE (spe6Bs.drop 32) 0)) := by
    have hq := split_ptsTo_48_p32 (ab 0 + 0xaa0#64) hspe6_len
    rw [← ptsToU128_pair_eq] at hq
    simpa only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using hq
  have hsplit_eb : ptsToUninit (errBuf' + 48#64) (48 * (errCap' - 1)) =
      (ptsToUninit (errBuf' + 48#64) 16 ∗ ptsToUninit (errBuf' + 64#64) 16 ∗
       ptsToUninit (errBuf' + 80#64) 16 ∗ ptsToUninit (errBuf' + 96#64) (48 * (errCap' - 2))) := by
    rw [show 48 * (errCap' - 1) = 16 + 16 + (16 + 48 * (errCap' - 2)) by omega,
        uninit_split_3 (errBuf' + 48#64) 16 16 (16 + 48 * (errCap' - 2)) (by omega),
        uninit_split_2 ((errBuf' + 48#64) + BitVec.ofNat 64 (16 + 16)) 16 (48 * (errCap' - 2)) (by omega)]
    simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  ipm have hsrc_raw consuming [haa0, haa8, hpad36] by Entails.of_eq hpack_src
  ipm have [hsrc0, hsrc1, hsrc2] consuming [hsrc_raw] by Entails.of_eq hsplit_src
  ipm have [heb0, heb1, heb2, heb_rem] consuming [hueb] by Entails.of_eq hsplit_eb
  v5_ipm_do (prog_steps_block; prog_enter; prog_steps)
  mdp_exec 2, 9, 1, 1, (E.dropGlueSSOk (ab 0 + 0x940#64) old_sd pa sa),
    dropGlueSessionStructureSpec, [hss, hheap] by
    ipm goal split left []
    · ipm goal pure; rfl
    · ipm frame
  ipm intro pure _r0; ipm intro hdrop
  ipm have [hu940, hheap2] from hyp hdrop
  mdp_step_ops
  simp only [BitVec.sub_self, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  v5_ipm_do prog_steps_block
  have hdst_spe2 :
      (ptsToU128 (errBuf' + 48#64) .full (word128OfBytesLE spe6Bs 0) ∗
       ptsToU128 (errBuf' + 64#64) .full (word128OfBytesLE (spe6Bs.drop 16) 0) ∗
       ptsToU128 (errBuf' + 80#64) .full (word128OfBytesLE (spe6Bs.drop 32) 0)) ⊢
      SignalProtocolErrorAnyOwn m.Block (errBuf' + 48#64) .full := by
    have hq := split_ptsTo_48_p32 (errBuf' + 48#64) hspe6_len
    rw [← ptsToU128_pair_eq] at hq
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] at hq
    rw [← hq]; dsimp only [spe6Bs]
    rw [ptsTo_append (addr := errBuf' + 48#64) (by simp [hl8_6, hl4_v, hl36]),
        hl8_6, show (errBuf' + 48#64) + BitVec.ofNat 64 8 = (errBuf' + 48#64) + 8#64 from rfl]
    exact spe_copy_tag_own m.Block (errBuf' + 48#64) 6
      (bs := leBytes32 msgVer32 ++ pad36) (by bv_omega) rfl (by simp [hl4_v, hl36])
  ipm have hspe1 consuming [H111, H11, H1] by hdst_spe2
  ipm have hsrc_raw2 consuming [hsrc0, hsrc1, hsrc2] by Entails.of_eq hsplit_src.symm
  ipm goal apply by mdp_reclaim_ptsTo_post (p := ab 0 + 0xaa0#64) hspe6_len
  ipm goal split left [hsrc_raw2]; · ipm goal exact hsrc_raw2
  ipm intro hu48
  have hmerge104 : (ptsToUninit (ab 0 + 0xaa0#64) 48 ∗ ptsToUninit (ab 0 + 0xad0#64) 56) =
      ptsToUninit (ab 0 + 0xaa0#64) 104 := by
    have h := (uninit_split_2 (ab 0 + 0xaa0#64) 48 56 (by decide)).symm
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  ipm have huaa0_104 consuming [hu48, hu56] by Entails.of_eq hmerge104
  ipm goal apply hyp hk
  dsimp only [PrevSpeSliceOwn]; rw [sepConj_emp]
  ipm frame

set_option maxHeartbeats 400000 in
/-- Steps `b317 -> (b318) -> b319 -> b320 -> b321 -> b505` across `try_decrypt_from_record_closure`,
optional `grow_one_spe`, `48`-byte SPE push, and `drop_glue<SessionStructure>`. -/
theorem mdp_prev_b317_to_b505 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    (old_sd : ProtoSessionData) (msgVer32 : BitVec 32)
    (prevBuf errBuf : BitVec 64) (errCap pa sa : Nat) (v8 v9 : BitVec 128)
    (hecap_pos : 0 < errCap) (hecap48 : 48 * errCap < 2 ^ 63)
    (hebuf_nz : errBuf ≠ 0#64) (hebuf_al : errBuf.toNat % 8 = 0)
    (hebuf_bd : errBuf.toNat + 48 * errCap ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa) :
    (ctx ∗
     ptsToU64 (ab 0 + 0xc8#64) .full (prevBuf + 24#64) ∗
     ptsToU64 (ab 0 + 0x3d8#64) .full (BitVec.ofNat 64 errCap) ∗
     ptsToU64 (ab 0 + 0x3e0#64) .full errBuf ∗
     ptsToU64 (ab 0 + 0x3e8#64) .full 1#64 ∗
     SessionStructureOwn m.Block (ab 0 + 0x940#64) .full old_sd ∗
     ptsToUninit (ab 0 + 0xaa0#64) 104 ∗
     PrevSpeSliceOwn m.Block errBuf 1 ∗
     ptsToUninit (errBuf + 48#64) (48 * (errCap - 1)) ∗
     m.Block errBuf (48 * errCap) ∗
     m.Heap pa sa ∗
     (∀ₛ (errCap' pa' sa' : Nat) (errBuf' : BitVec 64),
       (⌜2 ≤ errCap' ∧ 48 * errCap' < 2 ^ 63 ∧
         errBuf' ≠ 0#64 ∧ errBuf'.toNat % 8 = 0 ∧
         errBuf'.toNat + 48 * errCap' ≤ 2 ^ 64 ∧
         pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ ∗
        ctx ∗
        ptsToU64 (ab 0 + 0xc8#64) .full (prevBuf + 24#64) ∗
        ptsToU64 (ab 0 + 0x3d8#64) .full (BitVec.ofNat 64 errCap') ∗
        ptsToU64 (ab 0 + 0x3e0#64) .full errBuf' ∗
        ptsToU64 (ab 0 + 0x3e8#64) .full 2#64 ∗
        ptsToUninit (ab 0 + 0x940#64) 344 ∗
        ptsToUninit (ab 0 + 0xaa0#64) 104 ∗
        PrevSpeSliceOwn m.Block errBuf' 2 ∗
        ptsToUninit (errBuf' + 96#64) (48 * (errCap' - 2)) ∗
        m.Block errBuf' (48 * errCap') ∗
        m.Heap pa' sa') -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 505
         [.int .w64 a.futPtr, .int .w64 a.pollSretPtr,
          .int .w64 (ab 0 + 0xc90#64), .int .w64 1#64])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 317
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 prevBuf, .int .w64 1#64,
       .int .w64 (ab 0 + 0xc90#64), .int .w64 (ab 0 + 0x940#64), .int .w64 (ab 0 + 0xa88#64),
       .int .w64 0#64, .int .w64 (msgVer32.zeroExtend 64), .v128 v8, .v128 v9] := by
  have huaa0 : ptsToUninit (ab 0 + 0xaa0#64) 104 =
      (ptsToUninit (ab 0 + 0xaa0#64) 8 ∗ ptsToUninit (ab 0 + 0xaa8#64) 4 ∗
       ptsToUninit (ab 0 + 0xaac#64) 36 ∗ ptsToUninit (ab 0 + 0xad0#64) 56) := by
    rw [show (104 : Nat) = 8 + 4 + 92 from rfl,
        uninit_split_3 (ab 0 + 0xaa0#64) 8 4 92 (by decide),
        show (92 : Nat) = 36 + 56 from rfl,
        uninit_split_2 ((ab 0 + 0xaa0#64) + BitVec.ofNat 64 12) 36 56 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ipm enter as [hctx, hc8, h3d8, h3e0, h3e8, hss, huaa0_h, hspe_sl, hueb, hblk, hheap, hk]
  ipm have [hu8, hu4, hupad, hu56] consuming [huaa0_h] by Entails.of_eq huaa0
  ipm have hspe0 consuming [hspe_sl] by
    Entails.of_eq (by dsimp only [PrevSpeSliceOwn]; rw [sepConj_emp] :
      PrevSpeSliceOwn m.Block errBuf 1 = SignalProtocolErrorAnyOwn m.Block errBuf .full)
  v5_ipm_do (prog_enter; prog_steps)
  mdp_exec 49, 22, 5, 1,
    try_decrypt_from_record_closure_ok E.hctx E.hproto.maxLogOff,
    tryDecryptFromRecordClosureSpec, [] by ipm frame
  ipm intro pure _r0; ipm intro _hcl
  mdp_step_ops
  rename_i v8_1 _hv8 v9_1 _hv9
  have h3d8_al : (ab 0 + 0x3d8#64).toNat % 8 = 0 := ab0_mod8 hab (off := 0x3d8) (by decide) (by decide)
  have h3d8_16 : (ab 0 + 0x3d8#64).toNat + 16 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3d8) (len := 16) (by decide)
  by_cases hecap2 : 2 ≤ errCap
  · have hne_bv : (1#64 - BitVec.ofNat 64 errCap == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have h1 : (1#64 : BitVec 64) = BitVec.ofNat 64 errCap := by bv_omega
      have ht := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : errCap < 2 ^ 64)] at ht
      omega
    simp only [hne_bv, Bool.not_false, ↓reduceIte]
    ipm goal apply by mdp_prev_b319_to_b505 E hab retPost tailPost a old_sd msgVer32
      prevBuf errBuf errCap pa sa v8_1 v9_1 hecap2 hebuf_bd
    ipm goal split left [hctx]; · ipm goal exact hctx
    ipm goal split left [hc8]; · ipm goal exact hc8
    ipm goal split left [h3d8]; · ipm goal exact h3d8
    ipm goal split left [h3e0]; · ipm goal exact h3e0
    ipm goal split left [h3e8]; · ipm goal exact h3e8
    ipm goal split left [hss]; · ipm goal exact hss
    ipm goal split left [H]; · ipm goal exact H
    ipm goal split left [H1]; · ipm goal exact H1
    ipm goal split left [hupad]; · ipm goal exact hupad
    ipm goal split left [hu56]; · ipm goal exact hu56
    ipm goal split left [hspe0]; · ipm goal exact hspe0
    ipm goal split left [hueb]; · ipm goal exact hueb
    ipm goal split left [hblk]; · ipm goal exact hblk
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm intro htail
    ipm have [hctx2, hc8', h3d8', h3e0', h3e8', hu940', huaa0', hspe2', hueb2', hblk2', hheap2'] from hyp htail
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ errCap
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ pa
    ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ sa
    ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ errBuf
    ipm goal apply hyp hk4
    ipm goal split left []
    · ipm goal pure; exact ⟨hecap2, hecap48, hebuf_nz, hebuf_al, hebuf_bd, by omega, by omega⟩
    · ipm frame
  · have hecap1 : errCap = 1 := by omega
    subst hecap1
    simp only [BitVec.sub_self, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    ipm have ⟨pure raw0, pure Hspe, pure hrel_p, hraw0, hHspe⟩ consuming [hspe0] by
      relocAny_speAnyOwn m.Block .full errBuf
    rcases hrel_p with ⟨hraw48, hrec_spe⟩
    have hueb_eq : ptsToUninit (errBuf + 48#64) (48 * (1 - 1)) =
        ptsToUninit (errBuf + BitVec.ofNat 64 raw0.length) (48 * 1 - raw0.length) := by
      rw [hraw48]
    ipm have hueb consuming [hueb] by Entails.of_eq hueb_eq
    mdp_exec 50, 9, 1, 1,
      (E.hproto.grow_one_spe_ok (ab 0 + 0x3d8#64) errBuf 1 raw0 pa sa (by decide)),
      rawVecGrowOneSpec, [h3d8, h3e0, hraw0, hueb, hblk, hheap] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, h3d8_al, h3d8_16, by decide, by omega, by decide, hpa, hsa⟩
      · simp only [Nat.one_ne_zero, ↓reduceIte]; ipm frame
    ipm intro pure _r0G; ipm intro hpostG
    ipm have ⟨pure errCap', pure errBuf', pure pa', pure sa', pure hresG,
      h3d8G, h3e0G, hrawG, huebG, hblkG, hheapG⟩ from hyp hpostG
    rcases hresG with ⟨hgt1, _, hecap48', hebuf_nz', hebuf_al', hebuf_bd', hpa', hsa'⟩
    mdp_step_ops
    rename_i v8_2 _hv8' v9_2 _hv9'
    ipm have hspeG consuming [hrawG, hHspe] by hrec_spe errBuf' (by omega)
    ipm have huebG consuming [huebG] by
      Entails.of_eq (by rw [hraw48, show 48 * errCap' - 48 = 48 * (errCap' - 1) by omega] :
        ptsToUninit (errBuf' + BitVec.ofNat 64 raw0.length) (48 * errCap' - raw0.length) =
        ptsToUninit (errBuf' + 48#64) (48 * (errCap' - 1)))
    ipm have h3e0G consuming [h3e0G] by
      Entails.of_eq (by rw [BitVec.add_assoc]; rfl :
        ptsToU64 ((ab 0 + 0x3d8#64) + 8#64) .full errBuf' = ptsToU64 (ab 0 + 0x3e0#64) .full errBuf')
    ipm goal apply by mdp_prev_b319_to_b505 E hab retPost tailPost a old_sd msgVer32
      prevBuf errBuf' errCap' pa' sa' v8_2 v9_2 (by omega) hebuf_bd'
    ipm goal split left [hctx]; · ipm goal exact hctx
    ipm goal split left [hc8]; · ipm goal exact hc8
    ipm goal split left [h3d8G]; · ipm goal exact h3d8G
    ipm goal split left [h3e0G]; · ipm goal exact h3e0G
    ipm goal split left [h3e8]; · ipm goal exact h3e8
    ipm goal split left [hss]; · ipm goal exact hss
    ipm goal split left [H]; · ipm goal exact H
    ipm goal split left [H1]; · ipm goal exact H1
    ipm goal split left [hupad]; · ipm goal exact hupad
    ipm goal split left [hu56]; · ipm goal exact hu56
    ipm goal split left [hspeG]; · ipm goal exact hspeG
    ipm goal split left [huebG]; · ipm goal exact huebG
    ipm goal split left [hblkG]; · ipm goal exact hblkG
    ipm goal split left [hheapG]; · ipm goal exact hheapG
    ipm intro htail
    ipm have [hctx2, hc8', h3d8', h3e0', h3e8', hu940', huaa0', hspe2', hueb2', hblk2', hheap2'] from hyp htail
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ errCap'
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ pa'
    ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ sa'
    ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ errBuf'
    ipm goal apply hyp hk4
    ipm goal split left []
    · ipm goal pure; exact ⟨by omega, hecap48', hebuf_nz', hebuf_al', hebuf_bd', hpa', hsa'⟩
    · ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e
