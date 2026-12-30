/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.StoresSpecs
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import LibsignalBinary.Proofs.Cli.StoresIdentity1
import GeneratedLean.CliAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5StoresIsTrustedPollDecomp

/-!
# Shared Peer-Identity Helpers & `IdentityFiles::is_trusted_identity::{closure#0}` (`Cli.StoresIdentity3`)

Proves shared peer-identity helpers and `poll_is_trusted_identity_ok` (`128i`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresIdentity3

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent Entails Reaches ReachesAt
  regsOwn StackBelow emp emp_sepConj fdCredit fsTreeOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_nil ptsTo_append
  ptsToUninit_add sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc sepConj_mono_left sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.Pure (readSlice writeSlice readSlice_length writeSlice_length readSlice_writeSlice_same readSlice_writeSlice_disjoint readSlice_append_left readSlice_append_right)
open CryptoGames.LibsignalSession (IdentityKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word SignalProtocolErrorAnyOwn ResultNeg2Own ResultNeg2AnyErrOwn RustVecU8Own PublicKeyAt IdentityKeyAt ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressRef)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn CliStoresDropPlacement freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_ptsTo reaches_forget_vec_data ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (isTrustedIdentityPollAtom evalPeerIdentity PollReadyBoolResultOwn BoxedFuture32TrustOwn)
open LibsignalBinary.Proofs.Cli.StoresDefs (DIR_GET_PHYS DIR_GET_SLOTS identitiesDirBytes decodeIdentityKey DirValidRead dirGetOpt dirGetSpec_frameX16 dirGetSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresSpecs (identityKeyDecodeSpec_frameX16 identityKeyDecodeSpec_frameX30 publicKeyEqSpec_frameX16
  publicKeyEqSpec_frameX30 CliStoresPlacement CliStoresCodeCtxPart3 CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (dirGetOpt_length_le_file_cap reaches_materialize_uninit leBytes64_word64_exact leBytes128_word128_exact ptsToU64_pair_eq headRelocatable_speAnyOwn)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (speOwn_to_any cmn_neg2_ne)
open LibsignalBinary.Proofs.Cli.StoresIdentity1 (identitiesDirAtom rodata_identities_dir_ptsTo dirGetOpt_eq dirValidRead_iff)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5StoresIsTrustedPollDecomp (cliStoresIsTrustedPoll_cc cliStoresIsTrustedPoll_ccTable cliStoresIsTrustedPoll_hints cliStoresIsTrustedPoll_l2 cliStoresIsTrustedPoll_lowerSoundWith)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dirGetSpec_frameX16 dirGetSpec_frameX30
  identityKeyDecodeSpec_frameX16 identityKeyDecodeSpec_frameX30 publicKeyEqSpec_frameX16 publicKeyEqSpec_frameX30

/-! ## 1. Shared Peer-Identity, `CliAddressRef`, & Chunked `writeSlice` Helpers -/

@[expose] def CsAboveX27 (rb0 r : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with
      x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22, x23 := r.x23,
      x24 := r.x24, x25 := r.x25, x26 := r.x26, x27 := r.x27, x29 := r.x29, sp := r.sp } r

theorem csAboveX27_refl (r : MachineRegs) : CsAboveX27 r r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem csAboveX27_call {rb0 rS r2 r3 : MachineRegs} (hc : CalleeSavedPreserved r2 r3) (hs : CsAboveX27 rb0 rS) (hx28 : r2.x28 = rb0.x28 := by rfl)
    (hd8 : BitVec.truncate 64 r2.simd.v8 = BitVec.truncate 64 rS.simd.v8 := by rfl) (hd9 : BitVec.truncate 64 r2.simd.v9 = BitVec.truncate 64 rS.simd.v9 := by rfl)
    (hd10 : BitVec.truncate 64 r2.simd.v10 = BitVec.truncate 64 rS.simd.v10 := by rfl) (hd11 : BitVec.truncate 64 r2.simd.v11 = BitVec.truncate 64 rS.simd.v11 := by rfl)
    (hd12 : BitVec.truncate 64 r2.simd.v12 = BitVec.truncate 64 rS.simd.v12 := by rfl) (hd13 : BitVec.truncate 64 r2.simd.v13 = BitVec.truncate 64 rS.simd.v13 := by rfl)
    (hd14 : BitVec.truncate 64 r2.simd.v14 = BitVec.truncate 64 rS.simd.v14 := by rfl) (hd15 : BitVec.truncate 64 r2.simd.v15 = BitVec.truncate 64 rS.simd.v15 := by rfl) :
    CsAboveX27 rb0 r3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc.10.trans hx28, rfl, rfl, hc.13.trans (hd8.trans hs.13), hc.14.trans (hd9.trans hs.14),
   hc.15.trans (hd10.trans hs.15), hc.16.trans (hd11.trans hs.16), hc.17.trans (hd12.trans hs.17), hc.18.trans (hd13.trans hs.18), hc.19.trans (hd14.trans hs.19), hc.20.trans (hd15.trans hs.20)⟩

theorem csAboveX27_regs {rb0 rS : MachineRegs} (r2 : MachineRegs) (hs : CsAboveX27 rb0 rS) (hx28 : r2.x28 = rb0.x28 := by rfl)
    (hd8 : BitVec.truncate 64 r2.simd.v8 = BitVec.truncate 64 rS.simd.v8 := by rfl) (hd9 : BitVec.truncate 64 r2.simd.v9 = BitVec.truncate 64 rS.simd.v9 := by rfl)
    (hd10 : BitVec.truncate 64 r2.simd.v10 = BitVec.truncate 64 rS.simd.v10 := by rfl) (hd11 : BitVec.truncate 64 r2.simd.v11 = BitVec.truncate 64 rS.simd.v11 := by rfl)
    (hd12 : BitVec.truncate 64 r2.simd.v12 = BitVec.truncate 64 rS.simd.v12 := by rfl) (hd13 : BitVec.truncate 64 r2.simd.v13 = BitVec.truncate 64 rS.simd.v13 := by rfl)
    (hd14 : BitVec.truncate 64 r2.simd.v14 = BitVec.truncate 64 rS.simd.v14 := by rfl) (hd15 : BitVec.truncate 64 r2.simd.v15 = BitVec.truncate 64 rS.simd.v15 := by rfl) :
    CsAboveX27 rb0 r2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx28, rfl, rfl,
   hd8.trans hs.13, hd9.trans hs.14, hd10.trans hs.15, hd11.trans hs.16, hd12.trans hs.17, hd13.trans hs.18, hd14.trans hs.19, hd15.trans hs.20⟩

theorem reaches_sep_apply {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {Src P Q R : SepProp} {post : BitVec 64 → SepProp}
    (h : P ⊢ Q) (hperm : Src ⊢ P ∗ R) (hk : Reaches onExit pc (Q ∗ R) post) : Reaches onExit pc Src post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left _ h)) hk

theorem ws_len {s patch : List (BitVec 8)} {off n : Nat} (hs : s.length = n)
    (hb : off + patch.length ≤ n := by simp only [List.length_append, List.length_cons, List.length_nil,
      AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length]; omega) :
    (writeSlice s off patch).length = n := (writeSlice_length (hs ▸ hb)).trans hs

theorem step_ws {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (addr : BitVec 64) (len : Nat)
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp} (_hperm : P ⊢ ptsTo addr .full bs ∗ R) (hl : bs.length = len)
    (hk : bs.length = len → Reaches onExit pc P post) : Reaches onExit pc P post := hk hl

theorem ptsToU64_pair_dq (p : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    ptsTo p dq (leBytes64 a ++ leBytes64 b) = (ptsToU64 p dq a ∗ ptsToU64 (p + 8#64) dq b) := by
  have ha : (leBytes64 a).length = 8 := rfl; have hb : (leBytes64 b).length = 8 := rfl
  unfold ptsToU64; rw [ptsTo_append (by omega), ha]

theorem cliAddressRef_open (block : BitVec 64 → Nat → SepProp) (addrPtr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (devId : BitVec 8) :
    CliAddressRef block addrPtr dq nameBytes devId ⊢ ∃ₛ namePtr : BitVec 64, ∃ₛ Hrest : SepProp,
      ⌜addrPtr.toNat + 32 ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
        ((ptsTo (addrPtr + 8#64) dq (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
          ptsTo namePtr dq nameBytes ∗ Hrest) ⊢ CliAddressRef block addrPtr dq nameBytes devId)⌝ ∗
      ptsTo (addrPtr + 8#64) dq (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗ ptsTo namePtr dq nameBytes ∗ Hrest := by
  change (⌜addrPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block addrPtr dq nameBytes ∗ ptsToU8 (addrPtr + 24#64) dq devId) ⊢ _
  unfold RustVecU8Own; apply pure_sepConj_elim_left; intro haddr; rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr; rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hhdr, hle, hc63, hne, hbuf⟩
  let tail : SepProp := if cap = 0 then emp else if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 nameBytes.length) (cap - nameBytes.length) ∗ block bufPtr cap else emp
  let Hrest : SepProp := ptsToU64 addrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU8 (addrPtr + 24#64) dq devId ∗ tail
  have hclose : (ptsTo (addrPtr + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗ ptsTo bufPtr dq nameBytes ∗ Hrest) ⊢ CliAddressRef block addrPtr dq nameBytes devId := by
    unfold CliAddressRef RustVecU8Own; rw [ptsToU64_pair_dq, show (addrPtr + 8#64) + 8#64 = addrPtr + 16#64 by bv_omega]
    refine pure_sepConj_intro_left haddr (Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap)))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hhdr, hle, hc63, hne, hbuf⟩ Entails.rfl))
    dsimp only [Hrest, tail]; by_cases hc : cap = 0
    · subst hc; have hnil := List.eq_nil_of_length_eq_zero (by omega : nameBytes.length = 0); subst hnil; simp [ptsTo_nil]; sep_cancel
    · simp only [hc, ↓reduceIte]; sep_perm
  refine Entails.trans ?_ (sepExists_intro _ bufPtr); refine Entails.trans ?_ (sepExists_intro _ Hrest); refine pure_sepConj_intro_left ⟨haddr, by omega, hclose⟩ ?_
  rw [ptsToU64_pair_dq, show (addrPtr + 8#64) + 8#64 = addrPtr + 16#64 by bv_omega]; dsimp only [Hrest, tail]; by_cases hc : cap = 0
  · subst hc; have hnil := List.eq_nil_of_length_eq_zero (by omega : nameBytes.length = 0); subst hnil; simp [ptsTo_nil]; sep_cancel
  · simp only [hc, ↓reduceIte]; sep_perm

theorem dirEntrySliceOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac) (ch : List (List (BitVec 8) × List (BitVec 8))) :
    ExtDepsTypes.DirEntrySliceOwn block p dq ch = StoresDrop1.DirEntrySliceOwn block p dq ch := by
  induction ch generalizing p with | nil => rfl | cons kv _ ih => rcases kv with ⟨_, _⟩; simp only [ExtDepsTypes.DirEntrySliceOwn, StoresDrop1.DirEntrySliceOwn, ih]

theorem dirOwn_eq (block : BitVec 64 → Nat → SepProp) (ptr pathPtr : BitVec 64) (pathLen : Nat) (dq : Dfrac) (ch : List (List (BitVec 8) × List (BitVec 8))) :
    ExtDepsTypes.DirOwn block ptr pathPtr pathLen dq ch = StoresDrop1.DirOwn block ptr pathPtr pathLen dq ch := by
  unfold ExtDepsTypes.DirOwn StoresDrop1.DirOwn; simp only [dirEntrySliceOwn_eq]

theorem evalPeerIdentity_eq (entries : FsPath → Option FsEntry) (chPeers : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) :
    evalPeerIdentity entries chPeers nameBytes =
      match dirGetOpt entries identitiesDirBytes chPeers nameBytes with | none => none | some [] => some none | some bs => (decodeIdentityKey bs).toOption.map some := by
  unfold evalPeerIdentity; rw [dirGetOpt_eq]; rfl

theorem identityKey_beq_eq (a b : IdentityKey) : (a == b) = (a.publicKey == b.publicKey) := by
  rcases a with ⟨pa⟩; rcases b with ⟨pb⟩; simp [BEq.beq]

theorem truncate32_zeroExtend64 (x : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  ext i hi; simp only [BitVec.truncate, BitVec.zeroExtend, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]

theorem truncate8_zeroExtend64 (x : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 x) = x := by
  ext i hi; simp only [BitVec.truncate, BitVec.zeroExtend, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]

theorem truncate8_mov32 (w : BitVec 64) : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 w)) = BitVec.truncate 8 w := by
  ext i hi; simp only [BitVec.truncate, BitVec.zeroExtend, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, hi, show i < 64 by omega, show i < 32 by omega, decide_true, Bool.true_and]

theorem orr_u16_b6_32 (u16 : BitVec 16) (b6 : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 u16 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b6 <<< 16)) = BitVec.zeroExtend 32 u16 ||| BitVec.zeroExtend 32 b6 <<< 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, hi, show i < 64 by omega, decide_true, Bool.true_and]

theorem uninit_split (p : BitVec 64) (m n k : Nat) (p2 : BitVec 64)
    (hk : m + n = k := by rfl) (hp : p + BitVec.ofNat 64 m = p2 := by bv_omega) (hm : m + n ≤ 2 ^ 64 := by decide) :
    ptsToUninit p k = (ptsToUninit p m ∗ ptsToUninit p2 n) := by subst hk hp; exact ptsToUninit_add hm

theorem bfm_if_false {α : Type} (a b : α) : (if (BitfieldOp.BFM == BitfieldOp.UBFM) = true then a else b) = b := rfl

theorem leBytes32_word32_exact {xs : List (BitVec 8)} (h : xs.length = 4) :
    leBytes32 (word32OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem split_len4 {v : List (BitVec 8)} (hv : v.length = 4) : v = readSlice v 0 3 ++ [v.getD 3 0#8] := by
  rcases v with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> simp_all [readSlice]

theorem take_drop_step {xs : List (BitVec 8)} (a b : Nat) :
    xs.drop a = readSlice xs a b ++ xs.drop (a + b) := by unfold readSlice; simp

theorem readSlice16_0 (bs : List (BitVec 8)) (off : Nat) :
    word64OfBytesLE (readSlice bs off 16) 0 = word64OfBytesLE (readSlice bs off 8) 0 := by
  have h : ∀ i, i < 8 → (readSlice bs off 16).getD i 0#8 = (readSlice bs off 8).getD i 0#8 := fun i hi => by
    simp [readSlice, List.getD, hi, show i < 16 by omega]
  unfold word64OfBytesLE word32OfBytesLE; rw [h 7 (by decide), h 6 (by decide), h 5 (by decide), h 4 (by decide),
    h 3 (by decide), h 2 (by decide), h 1 (by decide), h 0 (by decide)]

theorem readSlice16_8 (bs : List (BitVec 8)) (off : Nat) :
    word64OfBytesLE (readSlice bs off 16) 8 = word64OfBytesLE (readSlice bs (off + 8) 8) 0 := by
  have h : ∀ i, i < 8 → (readSlice bs off 16).getD (8 + i) 0#8 = (readSlice bs (off + 8) 8).getD i 0#8 := fun i hi => by
    simp [readSlice, List.getD, List.getElem?_drop, hi, show 8 + i < 16 by omega, Nat.add_assoc]
  unfold word64OfBytesLE word32OfBytesLE; rw [h 7 (by decide), h 6 (by decide), h 5 (by decide), h 4 (by decide),
    h 3 (by decide), h 2 (by decide), h 1 (by decide), h 0 (by decide)]

theorem writeSlice_zero_prefix {u patch : List (BitVec 8)} :
    writeSlice u 0 patch = patch ++ u.drop patch.length := by simp [writeSlice]

theorem writeSlice_at_off (next : Nat) {pref u patch : List (BitVec 8)} {off : Nat}
    (ho : pref.length = off) (hn : off + patch.length = next) :
    writeSlice (pref ++ u.drop off) off patch = (pref ++ patch) ++ u.drop next := by
  subst ho hn; rw [AtomSep.Pure.writeSlice_append_right (Nat.le_refl _), Nat.sub_self,
    writeSlice_zero_prefix, List.drop_drop, List.append_assoc]

theorem writeSlice_mid_exact {pref mid tail patch : List (BitVec 8)} {off : Nat}
    (ho : pref.length = off) (hm : mid.length = patch.length) :
    writeSlice (pref ++ (mid ++ tail)) off patch = (pref ++ patch) ++ tail := by
  subst ho; rw [AtomSep.Pure.writeSlice_append_right (Nat.le_refl _), Nat.sub_self,
    writeSlice_zero_prefix, ← hm, List.drop_append_length, List.append_assoc]

theorem writeSlice_end_exact {pref rest patch : List (BitVec 8)} {off : Nat}
    (ho : pref.length = off) (hm : rest.length = patch.length) :
    writeSlice (pref ++ rest) off patch = pref ++ patch := by
  simpa using writeSlice_mid_exact (tail := []) (by simpa using ho) (by simpa using hm)

theorem unpack_x26_bits (u32 : BitVec 32) (u16 : BitVec 16) (b6 : BitVec 8) :
    let x26 := BitVec.zeroExtend 64 u32 |||
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 u16 ||| (BitVec.zeroExtend 32 b6 <<< 16)) <<< 32)
    BitVec.truncate 32 x26 = u32 ∧ BitVec.truncate 16 (x26 >>> 32) = u16 ∧ BitVec.truncate 8 (x26 >>> 48) = b6 := by
  intro x26; refine ⟨?_, ?_, ?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
  · simp only [x26, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, hi, show i < 64 by omega, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, Bool.true_and]
  · simp only [x26, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    rw [BitVec.getLsbD_of_ge u32 _ (by omega), Nat.add_sub_cancel_left]
    simp only [Bool.and_false, Bool.false_or, hi, show 32 + i < 64 by omega, show ¬(32 + i < 32) by omega, show i < 64 by omega,
      show i < 32 by omega, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_and, Bool.or_false, Bool.true_and]
  · simp only [x26, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    rw [BitVec.getLsbD_of_ge u32 _ (by omega), show 48 + i - 32 = 16 + i by omega, BitVec.getLsbD_of_ge u16 _ (by omega), Nat.add_sub_cancel_left]
    simp only [Bool.and_false, Bool.false_or, hi, show 48 + i < 64 by omega, show ¬(48 + i < 32) by omega, show 16 + i < 64 by omega,
      show 16 + i < 32 by omega, show ¬(16 + i < 16) by omega, show i < 32 by omega, decide_true, decide_false, Bool.not_false, Bool.true_and]

theorem reconstruct_pk32 {u32 pkBs : List (BitVec 8)} (hu : u32.length = 32) (hpk : pkBs.length = 32) :
    let w10 := BitVec.zeroExtend 64 (word32OfBytesLE (readSlice pkBs 0 4) 0)
    let w9 := BitVec.zeroExtend 32 (word16OfBytesLE (readSlice pkBs 4 2) 0)
    let w8 := BitVec.zeroExtend 32 ((readSlice pkBs 6 1).getD 0 0#8)
    let x26 := w10 ||| (BitVec.zeroExtend 64 (w9 ||| (w8 <<< 16)) <<< 32)
    let s1 := writeSlice u32 0 (leBytes32 (BitVec.truncate 32 x26)); let s2 := writeSlice s1 6 [BitVec.truncate 8 (x26 >>> 48)]
    let s3 := writeSlice s2 4 (leBytes16 (BitVec.truncate 16 (x26 >>> 32)))
    let s4 := writeSlice s3 7 (leBytes64 (word64OfBytesLE (readSlice pkBs 7 8) 0))
    let s5 := writeSlice s4 15 (leBytes64 (word64OfBytesLE (readSlice pkBs 15 8) 0))
    let s6 := writeSlice s5 23 (leBytes64 (word64OfBytesLE (readSlice pkBs 23 8) 0))
    writeSlice s6 31 [(readSlice pkBs 31 1).getD 0 0#8] = pkBs := by
  intro w10 w9 w8 x26 s1 s2 s3 s4 s5 s6
  have l04 : (readSlice pkBs 0 4).length = 4 := readSlice_length (by omega); have l42 : (readSlice pkBs 4 2).length = 2 := readSlice_length (by omega)
  have l61 : (readSlice pkBs 6 1).length = 1 := readSlice_length (by omega); have l78 : (readSlice pkBs 7 8).length = 8 := readSlice_length (by omega)
  have l15 : (readSlice pkBs 15 8).length = 8 := readSlice_length (by omega); have l23 : (readSlice pkBs 23 8).length = 8 := readSlice_length (by omega)
  have l31 : (readSlice pkBs 31 1).length = 1 := readSlice_length (by omega)
  have hx26 : leBytes32 (BitVec.truncate 32 x26) = readSlice pkBs 0 4 ∧
      leBytes16 (BitVec.truncate 16 (x26 >>> 32)) = readSlice pkBs 4 2 ∧
      [BitVec.truncate 8 (x26 >>> 48)] = readSlice pkBs 6 1 := by
    dsimp only [x26, w10, w9, w8]
    rcases unpack_x26_bits (word32OfBytesLE (readSlice pkBs 0 4) 0) (word16OfBytesLE (readSlice pkBs 4 2) 0)
      ((readSlice pkBs 6 1).getD 0 0#8) with ⟨e0, e4, e6⟩
    refine ⟨by rw [e0, leBytes32_word32_exact l04],
      by rw [e4, AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)],
      by rw [e6]; rcases hr : readSlice pkBs 6 1 with _ | ⟨_, _ | _⟩ <;> simp_all⟩
  have hb31 : [(readSlice pkBs 31 1).getD 0 0#8] = readSlice pkBs 31 1 := by
    rcases hr : readSlice pkBs 31 1 with _ | ⟨_, _ | _⟩ <;> simp_all
  have hs3 : s3 = (readSlice pkBs 0 4 ++ readSlice pkBs 4 2 ++ readSlice pkBs 6 1) ++ u32.drop 7 := by
    have hs1 : s1 = readSlice pkBs 0 4 ++ u32.drop 4 := by dsimp only [s1]; rw [hx26.1, writeSlice_zero_prefix, l04]
    have hs2 : s2 = readSlice pkBs 0 4 ++ ((u32.drop 4).take 2 ++ (readSlice pkBs 6 1 ++ u32.drop 7)) := by
      dsimp only [s2]; rw [hs1, hx26.2.2, AtomSep.Pure.writeSlice_append_right (by omega), l04]
      unfold writeSlice; simp [l61, List.drop_drop, List.append_assoc]
    dsimp only [s3]; rw [hs2, hx26.2.1, writeSlice_mid_exact l04 (by simp [hu, l42])]; simp [List.append_assoc]
  have hs6 : s6 = (readSlice pkBs 0 4 ++ readSlice pkBs 4 2 ++ readSlice pkBs 6 1 ++ readSlice pkBs 7 8 ++
      readSlice pkBs 15 8 ++ readSlice pkBs 23 8) ++ u32.drop 31 := by
    dsimp only [s6, s5, s4]
    rw [hs3, leBytes64_word64_exact l78, writeSlice_at_off 15 (by simp [l04, l42, l61]) (by simp [l78]),
        leBytes64_word64_exact l15, writeSlice_at_off 23 (by simp [l04, l42, l61, l78]) (by simp [l15]),
        leBytes64_word64_exact l23, writeSlice_at_off 31 (by simp [l04, l42, l61, l78, l15]) (by simp [l23])]
  rw [hs6, hb31, writeSlice_at_off 32 (by simp [l04, l42, l61, l78, l15, l23]) (by simp [l31]),
      List.drop_eq_nil_of_le (by omega : u32.length ≤ 32), List.append_nil]
  change _ = pkBs.drop 0
  conv_rhs => rw [take_drop_step 0 4, take_drop_step 4 2, take_drop_step 6 1, take_drop_step 7 8,
    take_drop_step 15 8, take_drop_step 23 8, take_drop_step 31 1, List.drop_eq_nil_of_le (by omega : pkBs.length ≤ 32)]
  simp only [List.append_nil, List.append_assoc]

theorem ok_prefix9_init {u : List (BitVec 8)} (w : BitVec 64) (b : BitVec 8) (hu : u.length = 48) :
    let s := writeSlice (writeSlice u 0 (leBytes64 w)) 8 [b]
    s.length = 48 ∧ s.take 9 = leBytes64 w ++ [b] := by
  dsimp only; have hs : writeSlice (writeSlice u 0 (leBytes64 w)) 8 [b] = (leBytes64 w ++ [b]) ++ u.drop 9 := by
    rw [writeSlice_zero_prefix, show (leBytes64 w).length = 8 from rfl, writeSlice_at_off 9 (by rfl) (by rfl)]
  rw [hs]; refine ⟨by simp [hu], ?_⟩; have hl9 : (leBytes64 w ++ [b]).length = 9 := rfl; rw [← hl9, List.take_append_length]

theorem ok_prefix9_step {s patch : List (BitVec 8)} {off : Nat} {w : BitVec 64} {b : BitVec 8}
    (hs : s.length = 48 ∧ s.take 9 = leBytes64 w ++ [b]) (hoff : 9 ≤ off) (hbnd : off + patch.length ≤ 48) :
    (writeSlice s off patch).length = 48 ∧ (writeSlice s off patch).take 9 = leBytes64 w ++ [b] := by
  refine ⟨by rw [writeSlice_length (by omega)]; exact hs.1, ?_⟩; unfold writeSlice
  rw [List.append_assoc, List.take_append_of_le_length (by simp [hs.1]; omega), List.take_take, show min 9 off = 9 by omega, hs.2]

theorem pack_bool_ok_of_prefix9 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (b : Bool)
    {s : List (BitVec 8)} (hp : p.toNat + 48 ≤ 2 ^ 64) (hs : s.length = 48 ∧ s.take 9 = leBytes64 resultOkNeg2Word ++ [if b then 1#8 else 0#8]) :
    ptsTo p .full s ⊢ PollReadyBoolResultOwn block p (some b) := by
  have hcat : s = leBytes64 resultOkNeg2Word ++ [if b then 1#8 else 0#8] ++ s.drop 9 := by rw [← hs.2, List.take_append_drop]
  unfold PollReadyBoolResultOwn ptsToU64 ptsToU8
  refine Entails.trans ?_ (sepExists_intro _ (s.drop 9)); refine pure_sepConj_intro_left ⟨hp, by simp [hs.1]⟩ ?_; conv_lhs => rw [hcat]
  rw [List.append_assoc, ptsTo_append (by simp [hs.1]), show (leBytes64 resultOkNeg2Word).length = 8 from rfl,
      ptsTo_append (addr := p + 8#64) (bs1 := [if b then 1#8 else 0#8]) (bs2 := s.drop 9) (by simp [hs.1]),
      List.length_singleton, show (p + 8#64) + BitVec.ofNat 64 1 = p + 9#64 by bv_omega]; exact Entails.rfl

theorem u48_copy_tail9 {u : List (BitVec 8)} {n : Nat} {w8 : BitVec 64} {b : BitVec 8}
    (o1 o2 : Nat) (h1 : o1 + 9 ≤ n) (h2 : o2 + 9 ≤ o1) (hu : u.length = n) :
    let u1 := writeSlice (writeSlice u (o1 + 8) [b]) o1 (leBytes64 w8)
    let u2 := writeSlice (writeSlice u1 o2 (leBytes64 (word64OfBytesLE (readSlice u1 o1 8) 0))) (o2 + 8) [(readSlice u1 (o1 + 8) 1).getD 0 0#8]
    word64OfBytesLE (readSlice u2 o2 8) 0 = w8 ∧ (readSlice u2 (o2 + 8) 1).getD 0 0#8 = b := by
  intro u1 u2; have hwlen : (leBytes64 w8).length = 8 := rfl
  have hl0 : (writeSlice u (o1 + 8) [b]).length = n := by rw [writeSlice_length (by simp [hu]; omega)]; exact hu
  have hl1 : u1.length = n := by dsimp only [u1]; rw [writeSlice_length (by simp [hl0, hwlen]; omega)]; exact hl0
  have hr1 : readSlice u1 o1 8 = leBytes64 w8 := readSlice_writeSlice_same (by simp [hl0, hwlen]; omega)
  have hr2 : (readSlice u1 (o1 + 8) 1).getD 0 0#8 = b := by
    have ha : readSlice u1 (o1 + 8) 1 = readSlice (writeSlice u (o1 + 8) [b]) (o1 + 8) 1 :=
      readSlice_writeSlice_disjoint (bs := writeSlice u (o1 + 8) [b]) (by simp [hl0, hwlen]; omega) (by omega)
    have hb : readSlice (writeSlice u (o1 + 8) [b]) (o1 + 8) 1 = [b] := readSlice_writeSlice_same (by simp [hu]; omega)
    rw [ha, hb]; rfl
  dsimp only [u2]; rw [hr1, AtomSep.Pure.word64OfBytesLE_leBytes64, hr2]; set v := writeSlice u1 o2 (leBytes64 w8)
  have hlv : v.length = n := by dsimp only [v]; rw [writeSlice_length (by simp [hl1, hwlen]; omega)]; exact hl1
  have hv1 : readSlice v o2 8 = leBytes64 w8 := readSlice_writeSlice_same (by simp [hl1, hwlen]; omega)
  have hv2 : readSlice (writeSlice v (o2 + 8) [b]) (o2 + 8) 1 = [b] := readSlice_writeSlice_same (by simp [hlv]; omega)
  refine ⟨?_, by rw [hv2]; rfl⟩; rw [readSlice_writeSlice_disjoint (bs := v) (by simp [hlv]; omega) (by omega), hv1, AtomSep.Pure.word64OfBytesLE_leBytes64]

theorem spill7_roundtrip {uSpill q16 : List (BitVec 8)} (off : Nat) (hsp : off + 7 ≤ uSpill.length) (hq : q16.length = 16) :
    let sp1 := writeSlice (writeSlice uSpill off (leBytes32 (word32OfBytesLE (readSlice q16 9 4) 0))) (off + 3)
      (leBytes32 (word32OfBytesLE (readSlice q16 12 4) 0))
    readSlice (leBytes32 (word32OfBytesLE (readSlice sp1 off 4) 0)) 0 3 = readSlice q16 9 3 ∧
    leBytes32 (word32OfBytesLE (readSlice sp1 (off + 3) 4) 0) = readSlice q16 12 4 := by
  dsimp only; set w9 := leBytes32 (word32OfBytesLE (readSlice q16 9 4) 0)
  set w12 := leBytes32 (word32OfBytesLE (readSlice q16 12 4) 0); set u0 := writeSlice uSpill off w9; set sp1 := writeSlice u0 (off + 3) w12
  have hl0 : u0.length = uSpill.length := writeSlice_length (by change off + 4 ≤ _; omega)
  have hl1 : sp1.length = uSpill.length := (writeSlice_length (by change (off + 3) + 4 ≤ u0.length; omega)).trans hl0
  have h12 : leBytes32 (word32OfBytesLE (readSlice sp1 (off + 3) 4) 0) = readSlice q16 12 4 := by
    have hr : readSlice sp1 (off + 3) 4 = w12 := readSlice_writeSlice_same (by change (off + 3) + 4 ≤ u0.length; omega)
    rw [hr]; dsimp only [w12]; rw [AtomSep.Pure.word32OfBytesLE_leBytes32, leBytes32_word32_exact (readSlice_length (by omega))]
  have h03 : readSlice (leBytes32 (word32OfBytesLE (readSlice sp1 off 4) 0)) 0 3 = readSlice q16 9 3 := by
    rw [leBytes32_word32_exact (readSlice_length (by omega))]
    have hs : readSlice (readSlice sp1 off 4) 0 3 = readSlice sp1 off 3 := by unfold readSlice; simp [List.take_take]
    have hd : readSlice sp1 off 3 = readSlice u0 off 3 := readSlice_writeSlice_disjoint (bs := u0) (by change (off + 3) + 4 ≤ u0.length; omega) (by omega)
    have hs4 : readSlice u0 off 4 = readSlice q16 9 4 :=
      (readSlice_writeSlice_same (bs := uSpill) (off := off) (patch := w9) (by change off + 4 ≤ _; omega)).trans (leBytes32_word32_exact (readSlice_length (by omega)))
    have hs3 : readSlice u0 off 3 = readSlice (readSlice u0 off 4) 0 3 := by unfold readSlice; simp [List.take_take]
    rw [hs, hd, hs3, hs4]; unfold readSlice; simp [List.take_take]
  exact ⟨h03, h12⟩

/-! ## 2. `IdentityFiles::is_trusted_identity::{closure#0}` (`128i`) -/

private theorem pack_trust_bool_ok (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (b : Bool)
    {uSret : List (BitVec 8)} {b15 b40 : BitVec 8} {h13 : BitVec 16} {w41 w9 w44 : BitVec 32} {x32 x21 x22 : BitVec 64}
    (hp : p.toNat + 48 ≤ 2 ^ 64) (hu : uSret.length = 48) :
    ptsTo p .full
      (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice
        (writeSlice (writeSlice uSret 0 (leBytes64 resultOkNeg2Word)) 8 [if b then 1#8 else 0#8])
        15 [b15]) 13 (leBytes16 h13)) 32 (leBytes64 x32)) 40 [b40]) 41 (leBytes32 w41))
        9 (leBytes32 w9)) 16 (leBytes64 x21 ++ leBytes64 x22)) 44 (leBytes32 w44)) ⊢
      PollReadyBoolResultOwn block p (some b) := by
  have h := ok_prefix9_init resultOkNeg2Word (if b then 1#8 else 0#8) hu
  replace h := ok_prefix9_step (ok_prefix9_step (ok_prefix9_step h (off := 15) (patch := [b15]) (by decide) (by simp))
    (off := 13) (patch := leBytes16 h13) (by decide) (by simp)) (off := 32) (patch := leBytes64 x32) (by decide) (by simp)
  replace h := ok_prefix9_step (ok_prefix9_step (ok_prefix9_step h (off := 40) (patch := [b40]) (by decide) (by simp))
    (off := 41) (patch := leBytes32 w41) (by decide) (by simp)) (off := 9) (patch := leBytes32 w9) (by decide) (by simp)
  replace h := ok_prefix9_step (ok_prefix9_step h (off := 16) (patch := leBytes64 x21 ++ leBytes64 x22) (by decide) (by simp))
    (off := 44) (patch := leBytes32 w44) (by decide) (by simp)
  exact pack_bool_ok_of_prefix9 block p b hp h

theorem unpack_lsr8_word (w : BitVec 64) :
    [BitVec.truncate 8 w] ++ leBytes32 (BitVec.truncate 32 (w >>> 8)) ++
      leBytes16 (BitVec.truncate 16 ((w >>> 8) >>> 32)) ++ [BitVec.truncate 8 ((w >>> 8) >>> 48)] =
    leBytes64 w := by
  unfold leBytes64 leBytes32 leBytes16; dsimp only [BitVec.truncate, List.cons_append, List.nil_append]
  simp only [List.cons.injEq, and_true]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)


private def isTrustedPollSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id
  | 1 => pl.symAddr "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey6decode"
  | 2 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 3 => pl.symAddr "_RNvXs6_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyNtNtCs2kXltWtc1W_4core3cmp9PartialEq2eq"
  | 4 => pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_16AtomId
  | 5 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const28panic_const_async_fn_resumed"
  | 10 => pl.atomAddr isTrustedIdentityPollAtom.id
  | _ => 0#64

private def isTrustedPollStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  | 1 => 96
  | 2 => m.freeStackNeed
  | 3 => 80
  | 10 => 8800 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  | _ => 0

private theorem sepConj_bupd_pair {A B C D : SepProp}
    (h1 : A ⊢ |==> C) (h2 : B ⊢ |==> D) : (A ∗ B) ⊢ |==> (C ∗ D) :=
  Entails.trans (sepConj_mono_left _ h1)
    (Entails.trans (sepConj_mono_right _ h2) (AtomSep.bupd_sepConj _ _))

private theorem uninit_split48_b18 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 4 ∗
      ptsToUninit (p + 13#64) 2 ∗ ptsToUninit (p + 15#64) 1 ∗ ptsToUninit (p + 16#64) 8 ∗
      ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 1 ∗
      ptsToUninit (p + 41#64) 7) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 1) (n := 39) (by decide)
  have h3 := ptsToUninit_add (addr := p + 9#64) (m := 4) (n := 35) (by decide)
  have h4 := ptsToUninit_add (addr := p + 13#64) (m := 2) (n := 33) (by decide)
  have h5 := ptsToUninit_add (addr := p + 15#64) (m := 1) (n := 32) (by decide)
  have h6 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide)
  have h7 := ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 16) (by decide)
  have h8 := ptsToUninit_add (addr := p + 32#64) (m := 8) (n := 8) (by decide)
  have h9 := ptsToUninit_add (addr := p + 40#64) (m := 1) (n := 7) (by decide)
  rw [show (p + 8#64) + BitVec.ofNat 64 1 = p + 9#64 from BitVec.add_assoc p 8#64 1#64] at h2
  rw [show (p + 9#64) + BitVec.ofNat 64 4 = p + 13#64 from BitVec.add_assoc p 9#64 4#64] at h3
  rw [show (p + 13#64) + BitVec.ofNat 64 2 = p + 15#64 from BitVec.add_assoc p 13#64 2#64] at h4
  rw [show (p + 15#64) + BitVec.ofNat 64 1 = p + 16#64 from BitVec.add_assoc p 15#64 1#64] at h5
  rw [show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64] at h6
  rw [show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 from BitVec.add_assoc p 24#64 8#64] at h7
  rw [show (p + 32#64) + BitVec.ofNat 64 8 = p + 40#64 from BitVec.add_assoc p 32#64 8#64] at h8
  rw [show (p + 40#64) + BitVec.ofNat 64 1 = p + 41#64 from BitVec.add_assoc p 40#64 1#64] at h9
  change ptsToUninit p (8 + 40) = _
  rw [h1]; change _ ∗ ptsToUninit (p + 8#64) (1 + 39) = _
  rw [h2]; change _ ∗ _ ∗ ptsToUninit (p + 9#64) (4 + 35) = _
  rw [h3]; change _ ∗ _ ∗ _ ∗ ptsToUninit (p + 13#64) (2 + 33) = _
  rw [h4]; change _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (p + 15#64) (1 + 32) = _
  rw [h5]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (p + 16#64) (8 + 24) = _
  rw [h6]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (p + 24#64) (8 + 16) = _
  rw [h7]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (p + 32#64) (8 + 8) = _
  rw [h8]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (p + 40#64) (1 + 7) = _
  rw [h9]

private theorem ptsTo_join39 (p : BitVec 64) {b9 b13 b15 b16 b24 b32 b40 b41 : List (BitVec 8)}
    (h9 : b9.length = 4) (h13 : b13.length = 2) (h15 : b15.length = 1) (h16 : b16.length = 8)
    (h24 : b24.length = 8) (h32 : b32.length = 8) (h40 : b40.length = 1) (h41 : b41.length = 7) :
    (ptsTo (p + 9#64) .full b9 ∗ ptsTo (p + 13#64) .full b13 ∗ ptsTo (p + 15#64) .full b15 ∗
      ptsTo (p + 16#64) .full b16 ∗ ptsTo (p + 24#64) .full b24 ∗ ptsTo (p + 32#64) .full b32 ∗
      ptsTo (p + 40#64) .full b40 ∗ ptsTo (p + 41#64) .full b41) ⊢
    ptsTo (p + 9#64) .full (b9 ++ b13 ++ b15 ++ b16 ++ b24 ++ b32 ++ b40 ++ b41) := by
  have c7 : ptsTo (p + 40#64) .full b40 ∗ ptsTo (p + 41#64) .full b41 = ptsTo (p + 40#64) .full (b40 ++ b41) := by
    rw [ptsTo_append (bs1 := b40) (bs2 := b41) (by omega), h40, show (p + 40#64) + BitVec.ofNat 64 1 = p + 41#64 from BitVec.add_assoc p 40#64 1#64]
  have c6 : ptsTo (p + 32#64) .full b32 ∗ ptsTo (p + 40#64) .full (b40 ++ b41) = ptsTo (p + 32#64) .full (b32 ++ (b40 ++ b41)) := by
    rw [ptsTo_append (bs1 := b32) (bs2 := b40 ++ b41) (by simp [h32, h40, h41]), h32, show (p + 32#64) + BitVec.ofNat 64 8 = p + 40#64 from BitVec.add_assoc p 32#64 8#64]
  have c5 : ptsTo (p + 24#64) .full b24 ∗ ptsTo (p + 32#64) .full (b32 ++ (b40 ++ b41)) = ptsTo (p + 24#64) .full (b24 ++ (b32 ++ (b40 ++ b41))) := by
    rw [ptsTo_append (bs1 := b24) (bs2 := b32 ++ (b40 ++ b41)) (by simp [h24, h32, h40, h41]), h24, show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 from BitVec.add_assoc p 24#64 8#64]
  have c4 : ptsTo (p + 16#64) .full b16 ∗ ptsTo (p + 24#64) .full (b24 ++ (b32 ++ (b40 ++ b41))) = ptsTo (p + 16#64) .full (b16 ++ (b24 ++ (b32 ++ (b40 ++ b41)))) := by
    rw [ptsTo_append (bs1 := b16) (bs2 := b24 ++ (b32 ++ (b40 ++ b41))) (by simp [h16, h24, h32, h40, h41]), h16, show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64]
  have c3 : ptsTo (p + 15#64) .full b15 ∗ ptsTo (p + 16#64) .full (b16 ++ (b24 ++ (b32 ++ (b40 ++ b41)))) = ptsTo (p + 15#64) .full (b15 ++ (b16 ++ (b24 ++ (b32 ++ (b40 ++ b41))))) := by
    rw [ptsTo_append (bs1 := b15) (bs2 := b16 ++ (b24 ++ (b32 ++ (b40 ++ b41)))) (by simp [h15, h16, h24, h32, h40, h41]), h15, show (p + 15#64) + BitVec.ofNat 64 1 = p + 16#64 from BitVec.add_assoc p 15#64 1#64]
  have c2 : ptsTo (p + 13#64) .full b13 ∗ ptsTo (p + 15#64) .full (b15 ++ (b16 ++ (b24 ++ (b32 ++ (b40 ++ b41))))) = ptsTo (p + 13#64) .full (b13 ++ (b15 ++ (b16 ++ (b24 ++ (b32 ++ (b40 ++ b41)))))) := by
    rw [ptsTo_append (bs1 := b13) (bs2 := b15 ++ (b16 ++ (b24 ++ (b32 ++ (b40 ++ b41))))) (by simp [h13, h15, h16, h24, h32, h40, h41]), h13, show (p + 13#64) + BitVec.ofNat 64 2 = p + 15#64 from BitVec.add_assoc p 13#64 2#64]
  have c1 : ptsTo (p + 9#64) .full b9 ∗ ptsTo (p + 13#64) .full (b13 ++ (b15 ++ (b16 ++ (b24 ++ (b32 ++ (b40 ++ b41)))))) = ptsTo (p + 9#64) .full (b9 ++ (b13 ++ (b15 ++ (b16 ++ (b24 ++ (b32 ++ (b40 ++ b41))))))) := by
    rw [ptsTo_append (bs1 := b9) (bs2 := b13 ++ (b15 ++ (b16 ++ (b24 ++ (b32 ++ (b40 ++ b41)))))) (by simp [h9, h13, h15, h16, h24, h32, h40, h41]), h9, show (p + 9#64) + BitVec.ofNat 64 4 = p + 13#64 from BitVec.add_assoc p 9#64 4#64]
  simp only [c7, c6, c5, c4, c3, c2, c1, List.append_assoc]
  exact Entails.rfl

private theorem ptsTo_split_3_1_3 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 7) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 3) ∗ ptsTo (p + 3#64) .full [bs.getD 3 0#8] ∗ ptsTo (p + 4#64) .full (bs.drop 4)) := by
  have hcat : bs = bs.take 3 ++ ([bs.getD 3 0#8] ++ bs.drop 4) := by
    rcases bs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp_all
  conv_lhs => rw [hcat]
  rw [ptsTo_append (by simp [h]), show (bs.take 3).length = 3 by simp [h],
      ptsTo_append (addr := p + BitVec.ofNat 64 3) (bs1 := [bs.getD 3 0#8]) (bs2 := bs.drop 4) (by simp [h]),
      List.length_singleton, show (p + BitVec.ofNat 64 3) + BitVec.ofNat 64 1 = p + 4#64 from BitVec.add_assoc p 3#64 1#64]

private theorem ptsTo_split4_3_1 (p : BitVec 64) (w : BitVec 32) :
    ptsTo p .full (leBytes32 w) = (ptsTo p .full ((leBytes32 w).take 3) ∗ ptsTo (p + 3#64) .full [(leBytes32 w).getD 3 0#8]) := by
  have hcat : leBytes32 w = (leBytes32 w).take 3 ++ [(leBytes32 w).getD 3 0#8] := by
    unfold leBytes32; rfl
  conv_lhs => rw [hcat]
  rw [ptsTo_append (by simp [leBytes32]), show ((leBytes32 w).take 3).length = 3 by simp [leBytes32]]

private theorem ptsTo_merge_3_1 (p : BitVec 64) {b3 b1 : List (BitVec 8)} (h3 : b3.length = 3) (h1 : b1.length = 1) :
    (ptsTo p .full b3 ∗ ptsTo (p + 3#64) .full b1) = ptsTo p .full (b3 ++ b1) := by
  rw [ptsTo_append (by omega), h3]

private theorem ptsTo_merge_1_3 (p : BitVec 64) {b1 b3 : List (BitVec 8)} (h1 : b1.length = 1) (h3 : b3.length = 3) :
    (ptsTo p .full b1 ∗ ptsTo (p + 1#64) .full b3) = ptsTo p .full (b1 ++ b3) := by
  rw [ptsTo_append (by omega), h1]

private theorem isTrusted_b18_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (prog : MidProg) (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (x0 x8 : BitVec 64) (b : Bool) (x21 x22 x26 : BitVec 64)
    (u48_0 : BitVec 64) (u48_8 : BitVec 8) (F48_tail F48_hi Frest : SepProp)
    (uSpill7 : List (BitVec 8)) (uSpill_hi : BitVec 8) (uSret3 : List (BitVec 8)) (post : SepProp)
    (hab1_eq : (ab 0 + 96#64) + 24#64 = ab 1)
    (hab0_bnd : (ab 0).toNat + 96 ≤ 2 ^ 64) (hab1_bnd : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hsret : x8.toNat + 48 ≤ 2 ^ 64)
    (huSp7 : uSpill7.length = 7) (huSret3 : uSret3.length = 3)
    (hF48 : (ptsToU64 (ab 0) .full u48_0 ∗ ptsToU8 (ab 0 + 8#64) .full u48_8 ∗ F48_tail ∗ F48_hi) ⊢ |==> ptsToUninit (ab 0) 96)
    (hPost : (PollReadyBoolResultOwn m.Block x8 (some b) ∗ ptsTo (x0 + 24#64) .full [1#8] ∗ Frest) ⊢ post) :
    (ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 1 ∗ ptsToUninit (x8 + 9#64) 4 ∗
      ptsToUninit (x8 + 13#64) 2 ∗ ptsToUninit (x8 + 15#64) 1 ∗ ptsToUninit (x8 + 16#64) 8 ∗
      ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
      ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
      ptsToU64 (ab 0) .full u48_0 ∗ ptsToU8 (ab 0 + 8#64) .full u48_8 ∗ F48_tail ∗ F48_hi ∗
      ptsTo (ab 1) .full uSpill7 ∗ ptsToU8 (ab 1 + 7#64) .full uSpill_hi ∗
      ptsToU8 (x0 + 24#64) .full 0#8 ∗ Frest) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)) .erased ext {}
      cliStoresIsTrustedPoll_l2 ab
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresIsTrustedPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresIsTrustedPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun o _ => onExit o) 18
      [Val.int .w64 (ab 0 + 96#64), Val.int .w64 x0, Val.int .w64 x8,
       Val.int .w64 x21, Val.int .w64 x22, Val.int .w64 resultOkNeg2Word,
       Val.int .w64 (if b then 1#64 else 0#64), Val.int .w64 x26] := by
  have hsp3 : (ab 0 + 96#64) + 27#64 = ab 1 + 3#64 := by rw [← hab1_eq]; bv_omega
  have hsp_split1 : ptsTo (ab 1) .full uSpill7 =
      (ptsToU32 ((ab 0 + 96#64) + 24#64) .full (word32OfBytesLE (uSpill7.take 3 ++ [uSpill7.getD 3 0#8]) 0) ∗
       ptsTo (ab 1 + 4#64) .full (uSpill7.drop 4)) := by
    unfold ptsToU32
    rw [leBytes32_word32_exact (by simp [huSp7]), ptsTo_split_3_1_3 (ab 1) huSp7, ← sepConj_assoc,
        ptsTo_merge_3_1 (ab 1) (by simp [huSp7]) rfl, hab1_eq]
  have hsp_split2 : (ptsToU32 ((ab 0 + 96#64) + 24#64) .full (word32OfBytesLE (uSpill7.take 3 ++ [uSpill7.getD 3 0#8]) 0) ∗
      ptsTo (ab 1 + 4#64) .full (uSpill7.drop 4)) =
      (ptsTo (ab 1) .full (uSpill7.take 3) ∗
       ptsToU32 ((ab 0 + 96#64) + 27#64) .full (word32OfBytesLE ([uSpill7.getD 3 0#8] ++ uSpill7.drop 4) 0)) := by
    unfold ptsToU32
    rw [leBytes32_word32_exact (by simp [huSp7]), leBytes32_word32_exact (by simp [huSp7]),
        hab1_eq, ← ptsTo_merge_3_1 (ab 1) (by simp [huSp7]) rfl, sepConj_assoc,
        show ab 1 + 4#64 = (ab 1 + 3#64) + 1#64 from (BitVec.add_assoc (ab 1) 3#64 1#64).symm,
        ptsTo_merge_1_3 (ab 1 + 3#64) rfl (by simp [huSp7]), hsp3]
  rw [hsp_split1]
  prog_steps_block
  sep_rw [Entails.of_eq hsp_split2]
  prog_steps_block
  have hsret_merge : ∀ w : BitVec 32,
      (ptsTo (x8 + 41#64) .full (leBytes32 w) ∗ ptsTo (x8 + 45#64) .full uSret3) =
      (ptsTo (x8 + 41#64) .full ((leBytes32 w).take 3) ∗
       ptsToU32 (x8 + 44#64) .full (word32OfBytesLE ([(leBytes32 w).getD 3 0#8] ++ uSret3) 0)) := by
    intro w; unfold ptsToU32
    rw [leBytes32_word32_exact (by simp [huSret3]), ptsTo_split4_3_1 (x8 + 41#64) w, sepConj_assoc,
        show (x8 + 41#64) + 3#64 = x8 + 44#64 from BitVec.add_assoc x8 41#64 3#64,
        show x8 + 45#64 = (x8 + 44#64) + 1#64 from (BitVec.add_assoc x8 44#64 1#64).symm,
        ptsTo_merge_1_3 (x8 + 44#64) rfl huSret3]
  dsimp only [Val.encodeLE, Val.asInt, Val.as64]
  simp only [↓reduceDIte]
  sep_rw [Entails.of_eq (hsret_merge (word32OfBytesLE (uSpill7.take 3 ++ [uSpill7.getD 3 0#8]) 0))]
  prog_steps_block
  dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64]
  simp only [↓reduceDIte]
  have hb8 : BitVec.truncate 8 (if b = true then 1#64 else 0#64) = if b then 1#8 else 0#8 := by
    cases b <;> decide
  rw [hb8]
  rw [hsp3]
  have h7sret : (ptsTo (x8 + 41#64) .full ((leBytes32 (word32OfBytesLE (uSpill7.take 3 ++ [uSpill7.getD 3 0#8]) 0)).take 3) ∗
      ptsTo (x8 + 44#64) .full (leBytes32 (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0))) ⊢
      ptsTo (x8 + 41#64) .full (((leBytes32 (word32OfBytesLE (uSpill7.take 3 ++ [uSpill7.getD 3 0#8]) 0)).take 3) ++
        leBytes32 (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0)) := by
    rw [ptsTo_append (by simp [leBytes32]), show ((leBytes32 _).take 3).length = 3 by simp [leBytes32],
        show (x8 + 41#64) + BitVec.ofNat 64 3 = x8 + 44#64 from BitVec.add_assoc x8 41#64 3#64]
    exact Entails.rfl
  have h39 := ptsTo_join39 x8
    (b9 := leBytes32 (BitVec.truncate 32 x26))
    (b13 := leBytes16 (BitVec.truncate 16 (x26 >>> 32)))
    (b15 := [BitVec.truncate 8 (x26 >>> 48)])
    (b16 := leBytes64 x21) (b24 := leBytes64 x22)
    (b32 := leBytes64 u48_0) (b40 := [u48_8])
    (b41 := ((leBytes32 (word32OfBytesLE (uSpill7.take 3 ++ [uSpill7.getD 3 0#8]) 0)).take 3) ++
        leBytes32 (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0))
    rfl rfl rfl rfl rfl rfl rfl (by simp [leBytes32])
  have hpr : (ptsTo x8 .full (leBytes64 resultOkNeg2Word) ∗
      ptsTo (x8 + 8#64) .full [if b then 1#8 else 0#8] ∗
      ptsTo (x8 + 9#64) .full (leBytes32 (BitVec.truncate 32 x26)) ∗
      ptsTo (x8 + 13#64) .full (leBytes16 (BitVec.truncate 16 (x26 >>> 32))) ∗
      ptsTo (x8 + 15#64) .full [BitVec.truncate 8 (x26 >>> 48)] ∗
      ptsTo (x8 + 16#64) .full (leBytes64 x21) ∗
      ptsTo (x8 + 24#64) .full (leBytes64 x22) ∗
      ptsTo (x8 + 32#64) .full (leBytes64 u48_0) ∗
      ptsTo (x8 + 40#64) .full [u48_8] ∗
      ptsTo (x8 + 41#64) .full ((leBytes32 (word32OfBytesLE (uSpill7.take 3 ++ [uSpill7.getD 3 0#8]) 0)).take 3) ∗
      ptsTo (x8 + 44#64) .full (leBytes32 (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0))) ⊢
      PollReadyBoolResultOwn m.Block x8 (some b) := by
    unfold PollReadyBoolResultOwn ptsToU64 ptsToU8
    dsimp only
    sep_rw [h7sret]
    sep_rw [h39]
    let tail39 := leBytes32 (BitVec.truncate 32 x26) ++ leBytes16 (BitVec.truncate 16 (x26 >>> 32)) ++
      [BitVec.truncate 8 (x26 >>> 48)] ++ leBytes64 x21 ++ leBytes64 x22 ++ leBytes64 u48_0 ++ [u48_8] ++
      ((leBytes32 (word32OfBytesLE (uSpill7.take 3 ++ [uSpill7.getD 3 0#8]) 0)).take 3 ++
        leBytes32 (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0))
    refine Entails.trans ?_ (sepExists_intro _ tail39)
    refine pure_sepConj_intro_left ⟨hsret, by simp [tail39, leBytes32]⟩ ?_
    sep_cancel
  have hsp_rec : (ptsTo (ab 1) .full (uSpill7.take 3) ∗
      ptsToU32 (ab 1 + 3#64) .full (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0) ∗
      ptsToU8 (ab 1 + 7#64) .full uSpill_hi) ⊢ |==> ptsToUninit (ab 1) 8 := by
    have h1 := @AtomSep.IPM.ptsTo_to_uninit SepProp _ (ab 1) (uSpill7.take 3)
    have h2 : ptsToU32 (ab 1 + 3#64) .full (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0) ⊢ |==> ptsToUninit (ab 1 + 3#64) 4 :=
      @AtomSep.IPM.ptsToU32_to_uninit SepProp _ (ab 1 + 3#64) _
    have h3 : ptsToU8 (ab 1 + 7#64) .full uSpill_hi ⊢ |==> ptsToUninit (ab 1 + 7#64) 1 :=
      @AtomSep.IPM.ptsToU8_to_uninit SepProp _ (ab 1 + 7#64) uSpill_hi
    rw [show (uSpill7.take 3).length = 3 by simp [huSp7]] at h1
    refine Entails.trans (sepConj_bupd_pair h1 (sepConj_bupd_pair h2 h3)) (AtomSep.bupd_mono ?_)
    change (ptsToUninit (ab 1) 3 ∗ ptsToUninit (ab 1 + 3#64) 4 ∗ ptsToUninit (ab 1 + 7#64) 1) ⊢ ptsToUninit (ab 1) 8
    have ha41 := ptsToUninit_add (addr := ab 1 + 3#64) (m := 4) (n := 1) (by decide)
    rw [show (ab 1 + 3#64) + BitVec.ofNat 64 4 = ab 1 + 7#64 from BitVec.add_assoc (ab 1) 3#64 4#64] at ha41
    have ha35 := ptsToUninit_add (addr := ab 1) (m := 3) (n := 5) (by decide)
    rw [← ha41, ← ha35]; exact Entails.rfl
  have hAllocs : cliStoresIsTrustedPoll_l2.allocas = [{ size := 96, align := 16 }, { size := 8, align := 8 }] := rfl
  rw [hAllocs]; dsimp only [midAllocaRes, midAllocaResAux]
  refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_right _ hPost))
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU64 (ab 0) .full u48_0 ∗ ptsToU8 (ab 0 + 8#64) .full u48_8 ∗ F48_tail ∗ F48_hi) ∗
      (ptsTo (ab 1) .full (uSpill7.take 3) ∗ ptsToU32 (ab 1 + 3#64) .full (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0) ∗ ptsToU8 (ab 1 + 7#64) .full uSpill_hi)) ∗
    ((ptsTo x8 .full (leBytes64 resultOkNeg2Word) ∗
      ptsTo (x8 + 8#64) .full [if b then 1#8 else 0#8] ∗
      ptsTo (x8 + 9#64) .full (leBytes32 (BitVec.truncate 32 x26)) ∗
      ptsTo (x8 + 13#64) .full (leBytes16 (BitVec.truncate 16 (x26 >>> 32))) ∗
      ptsTo (x8 + 15#64) .full [BitVec.truncate 8 (x26 >>> 48)] ∗
      ptsTo (x8 + 16#64) .full (leBytes64 x21) ∗
      ptsTo (x8 + 24#64) .full (leBytes64 x22) ∗
      ptsTo (x8 + 32#64) .full (leBytes64 u48_0) ∗
      ptsTo (x8 + 40#64) .full [u48_8] ∗
      ptsTo (x8 + 41#64) .full ((leBytes32 (word32OfBytesLE (uSpill7.take 3 ++ [uSpill7.getD 3 0#8]) 0)).take 3) ∗
      ptsTo (x8 + 44#64) .full (leBytes32 (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0))) ∗
      ptsTo (x0 + 24#64) .full [1#8] ∗ Frest)) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_bupd_pair hF48 hsp_rec)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hpr)) ?_
  change ((ptsToUninit (ab 0) 96 ∗ ptsToUninit (ab 1) 8) ∗ _) ⊢
    ((⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96 ∗ ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 1) 8 ∗ emp) ∗ _)
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab0_bnd
    (sepConj_mono_right _ (pure_sepConj_intro_left hab1_bnd (show ptsToUninit (ab 1) 8 ⊢ ptsToUninit (ab 1) 8 ∗ emp by sep_cancel)))))
  sep_cancel

private theorem ptsTo_split16_8_1_7 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 16) :
    ptsTo p .full bs = (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
      ptsToU8 (p + 8#64) .full (bs.getD 8 0#8) ∗ ptsTo (p + 9#64) .full (bs.drop 9)) := by
  have h1 : bs = bs.take 8 ++ ([bs.getD 8 0#8] ++ bs.drop 9) := by
    have ht : bs.drop 8 = [bs.getD 8 0#8] ++ bs.drop 9 := by
      have : (bs.drop 8).length = 8 := by simp [h]
      rcases hd : bs.drop 8 with _ | ⟨a, rest⟩
      · simp [hd] at this
      · have ha : bs.getD 8 0#8 = a := by
          have := congrArg List.head? hd
          simp [List.getD, List.head?_drop] at this ⊢; rw [this]; rfl
        have hdrop : bs.drop 9 = rest := by
          rw [show (9 : Nat) = 8 + 1 from rfl, ← List.drop_drop, hd]; rfl
        rw [ha, hdrop]; rfl
    rw [← ht, List.take_append_drop]
  have hw8 : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  unfold ptsToU64 ptsToU8
  rw [hw8]; conv_lhs => rw [h1]
  rw [ptsTo_append (by simp [h]), show (bs.take 8).length = 8 by simp [h],
      ptsTo_append (addr := p + BitVec.ofNat 64 8) (bs1 := [bs.getD 8 0#8]) (bs2 := bs.drop 9) (by simp [h]),
      List.length_singleton, show (p + BitVec.ofNat 64 8) + BitVec.ofNat 64 1 = p + 9#64 from BitVec.add_assoc p 8#64 1#64]

private theorem leBytes32_3_4_join {bs : List (BitVec 8)} (h : bs.length = 7) :
    (leBytes32 (word32OfBytesLE (bs.take 3 ++ [bs.getD 3 0#8]) 0)).take 3 ++
      leBytes32 (word32OfBytesLE (bs.getD 3 0#8 :: bs.drop 4) 0) = bs := by
  have h1 : leBytes32 (word32OfBytesLE (bs.take 3 ++ [bs.getD 3 0#8]) 0) = bs.take 3 ++ [bs.getD 3 0#8] :=
    leBytes32_word32_exact (by simp [h])
  have h2 : leBytes32 (word32OfBytesLE (bs.getD 3 0#8 :: bs.drop 4) 0) = bs.getD 3 0#8 :: bs.drop 4 :=
    leBytes32_word32_exact (by simp [h])
  rw [h1, h2, List.take_left' (by simp [h])]
  rcases bs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp_all

private theorem bsTail40_reassemble {bsTail : List (BitVec 8)} (ht : bsTail.length = 40) :
    [BitVec.truncate 8 (word64OfBytesLE bsTail 0)] ++
      leBytes32 (BitVec.truncate 32 (word64OfBytesLE bsTail 0 >>> 8)) ++
      leBytes16 (BitVec.truncate 16 ((word64OfBytesLE bsTail 0 >>> 8) >>> 32)) ++
      [BitVec.truncate 8 ((word64OfBytesLE bsTail 0 >>> 8) >>> 48)] ++
      leBytes64 (word64OfBytesLE (bsTail.drop 8) 0) ++
      leBytes64 (word64OfBytesLE (bsTail.drop 16) 0) ++
      leBytes64 (word64OfBytesLE (bsTail.drop 24) 0) ++
      [(bsTail.drop 24).getD 8 0#8] ++
      (bsTail.drop 24).drop 9 = bsTail := by
  rw [unpack_lsr8_word (word64OfBytesLE bsTail 0)]
  have h0 : leBytes64 (word64OfBytesLE bsTail 0) = readSlice bsTail 0 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; rfl
  have h8 : leBytes64 (word64OfBytesLE (bsTail.drop 8) 0) = readSlice bsTail 8 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [ht])]; rfl
  have h16 : leBytes64 (word64OfBytesLE (bsTail.drop 16) 0) = readSlice bsTail 16 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [ht])]; rfl
  have h24 : leBytes64 (word64OfBytesLE (bsTail.drop 24) 0) = readSlice bsTail 24 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [ht])]; rfl
  have h32 : [(bsTail.drop 24).getD 8 0#8] ++ (bsTail.drop 24).drop 9 = bsTail.drop 32 := by
    rw [List.drop_drop, show (24 : Nat) + 9 = 33 from rfl]
    have hlen : (bsTail.drop 32).length = 8 := by simp [ht]
    rcases hd : bsTail.drop 32 with _ | ⟨a, rest⟩
    · simp [hd] at hlen
    · have ha : (bsTail.drop 24).getD 8 0#8 = a := by
        have := congrArg List.head? hd
        simp [List.getD, List.head?_drop, List.getElem?_drop] at this ⊢; rw [this]; rfl
      have hdrop : bsTail.drop 33 = rest := by
        rw [show (33 : Nat) = 32 + 1 from rfl, ← List.drop_drop, hd]; rfl
      rw [ha, hdrop]; rfl
  rw [h0, h8, h16, h24]
  simp only [List.append_assoc]
  rw [h32]
  change _ = bsTail.drop 0
  conv_rhs => rw [take_drop_step 0 8, take_drop_step 8 8, take_drop_step 16 8, take_drop_step 24 8]

private theorem isTrusted_b13_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (prog : MidProg) (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (x0 x8 w0 w_b : BitVec 64) (bsTail : List (BitVec 8)) (Hspe : SepProp)
    (u48_0 : BitVec 64) (u48_8 : BitVec 8) (F48_9_7 F48_16_9 F48_25_7 F48_hi Frest : SepProp)
    (uSpill7 : List (BitVec 8)) (uSpill_hi : BitVec 8) (uSret3 : List (BitVec 8)) (post : SepProp)
    (hab1_eq : (ab 0 + 96#64) + 24#64 = ab 1)
    (hab0_bnd : (ab 0).toNat + 96 ≤ 2 ^ 64) (hab1_bnd : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hsret : x8.toNat + 48 ≤ 2 ^ 64)
    (htail : bsTail.length = 40) (hwb : BitVec.truncate 8 w_b = BitVec.truncate 8 (word64OfBytesLE bsTail 0))
    (huSp7 : uSpill7.length = 7) (huSret3 : uSret3.length = 3)
    (hrec_spe : ∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 →
      ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hspe ⊢ SignalProtocolErrorAnyOwn m.Block dst .full)
    (hF48_hi : F48_hi ⊢ |==> ptsToUninit (ab 0 + 48#64) 48)
    (hF48_9_7 : F48_9_7 = ptsToUninit (ab 0 + 9#64) 7)
    (hF48_16_9 : F48_16_9 = (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 1))
    (hF48_25_7 : F48_25_7 = ptsToUninit (ab 0 + 25#64) 7)
    (hPost : (PollReadyBoolResultOwn m.Block x8 none ∗ ptsTo (x0 + 24#64) .full [1#8] ∗ Frest) ⊢ post) :
    (ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 1 ∗ ptsToUninit (x8 + 9#64) 4 ∗
      ptsToUninit (x8 + 13#64) 2 ∗ ptsToUninit (x8 + 15#64) 1 ∗ ptsToUninit (x8 + 16#64) 8 ∗
      ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
      ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
      ptsToU64 (ab 0) .full u48_0 ∗ ptsToU8 (ab 0 + 8#64) .full u48_8 ∗ F48_9_7 ∗
      F48_16_9 ∗ F48_25_7 ∗ ptsTo (ab 0 + 32#64) .full (bsTail.drop 24) ∗ F48_hi ∗
      ptsTo (ab 1) .full uSpill7 ∗ ptsToU8 (ab 1 + 7#64) .full uSpill_hi ∗
      Hspe ∗ ptsToU8 (x0 + 24#64) .full 0#8 ∗ Frest) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)) .erased ext {}
      cliStoresIsTrustedPoll_l2 ab
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresIsTrustedPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresIsTrustedPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun o _ => onExit o) 13
      [Val.int .w64 (ab 0 + 96#64), Val.int .w64 x0, Val.int .w64 x8,
       Val.int .w64 (word64OfBytesLE (bsTail.drop 8) 0),
       Val.int .w64 (word64OfBytesLE (bsTail.drop 16) 0),
       Val.int .w64 w0, Val.int .w64 w_b, Val.int .w64 (word64OfBytesLE bsTail 0 >>> 8)] := by
  have hsp3 : (ab 0 + 96#64) + 27#64 = ab 1 + 3#64 := by rw [← hab1_eq]; bv_omega
  have h16_len : (bsTail.drop 24).length = 16 := by simp [htail]
  have h7_len : ((bsTail.drop 24).drop 9).length = 7 := by simp [htail]
  set bs7 := (bsTail.drop 24).drop 9 with hbs7_def
  have hsrc_split1 : ptsTo (ab 0 + 41#64) .full bs7 =
      (ptsToU32 (ab 0 + 41#64) .full (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0) ∗
       ptsTo (ab 0 + 45#64) .full (bs7.drop 4)) := by
    unfold ptsToU32
    rw [leBytes32_word32_exact (by simp [h7_len]), ptsTo_split_3_1_3 (ab 0 + 41#64) h7_len,
        ← sepConj_assoc, ptsTo_merge_3_1 (ab 0 + 41#64) (by simp [h7_len]) rfl,
        show (ab 0 + 41#64) + 4#64 = ab 0 + 45#64 from BitVec.add_assoc (ab 0) 41#64 4#64]
  have hsrc_split2 : (ptsToU32 (ab 0 + 41#64) .full (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0) ∗
      ptsTo (ab 0 + 45#64) .full (bs7.drop 4)) =
      (ptsTo (ab 0 + 41#64) .full (bs7.take 3) ∗
       ptsToU32 (ab 0 + 44#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0)) := by
    unfold ptsToU32
    rw [leBytes32_word32_exact (by simp [h7_len]), leBytes32_word32_exact (by simp [h7_len]),
        ← ptsTo_merge_3_1 (ab 0 + 41#64) (by simp [h7_len]) rfl, sepConj_assoc,
        show (ab 0 + 41#64) + 3#64 = ab 0 + 44#64 from BitVec.add_assoc (ab 0) 41#64 3#64,
        show ab 0 + 45#64 = (ab 0 + 44#64) + 1#64 from (BitVec.add_assoc (ab 0) 44#64 1#64).symm,
        ptsTo_merge_1_3 (ab 0 + 44#64) rfl (by simp [h7_len])]; rfl
  have hd_sp1 : ptsTo (ab 1) .full uSpill7 =
      (ptsToU32 ((ab 0 + 96#64) + 24#64) .full (word32OfBytesLE (uSpill7.take 3 ++ [uSpill7.getD 3 0#8]) 0) ∗
       ptsTo (ab 1 + 4#64) .full (uSpill7.drop 4)) := by
    unfold ptsToU32
    rw [leBytes32_word32_exact (by simp [huSp7]), ptsTo_split_3_1_3 (ab 1) huSp7, ← sepConj_assoc,
        ptsTo_merge_3_1 (ab 1) (by simp [huSp7]) rfl, hab1_eq]
  have hd_sp2 : ∀ w : BitVec 32,
      (ptsTo ((ab 0 + 96#64) + 24#64) .full (leBytes32 w) ∗ ptsTo (ab 1 + 4#64) .full (uSpill7.drop 4)) =
      (ptsTo (ab 1) .full ((leBytes32 w).take 3) ∗
       ptsToU32 ((ab 0 + 96#64) + 27#64) .full (word32OfBytesLE ([(leBytes32 w).getD 3 0#8] ++ uSpill7.drop 4) 0)) := by
    intro w; unfold ptsToU32
    rw [leBytes32_word32_exact (by simp [huSp7]), hab1_eq, ptsTo_split4_3_1 (ab 1) w, sepConj_assoc,
        show ab 1 + 4#64 = (ab 1 + 3#64) + 1#64 from (BitVec.add_assoc (ab 1) 3#64 1#64).symm,
        ptsTo_merge_1_3 (ab 1 + 3#64) rfl (by simp [huSp7]), hsp3]
  rw [hF48_16_9, ptsTo_split16_8_1_7 (ab 0 + 32#64) h16_len,
      show (ab 0 + 32#64) + 8#64 = ab 0 + 40#64 from BitVec.add_assoc (ab 0) 32#64 8#64,
      show (ab 0 + 32#64) + 9#64 = ab 0 + 41#64 from BitVec.add_assoc (ab 0) 32#64 9#64,
      hsrc_split1, hd_sp1]
  prog_steps_block
  sep_rw [Entails.of_eq hsrc_split2]
  prog_steps_block
  sep_rw [Entails.of_eq (hd_sp2 (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0))]
  prog_steps_block
  -- Now at B18! Rejoin ab 1 to load at +24 (w32), then split for +27 (w32), then merge x8+41/+45!
  dsimp only [Val.encodeLE, Val.asInt, Val.as64]
  simp only [↓reduceDIte]
  have hsp_b18_1 : (ptsTo (ab 1) .full ((leBytes32 (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0)).take 3) ∗
      ptsTo ((ab 0 + 96#64) + 27#64) .full (leBytes32 (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0))) =
      (ptsToU32 ((ab 0 + 96#64) + 24#64) .full (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0) ∗
       ptsTo (ab 1 + 4#64) .full (bs7.drop 4)) := by
    have heq1 : (leBytes32 (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0)).take 3 = bs7.take 3 := by
      rw [leBytes32_word32_exact (by simp [h7_len]), List.take_left' (by simp [h7_len])]
    have heq2 : leBytes32 (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0) = [bs7.getD 3 0#8] ++ bs7.drop 4 :=
      leBytes32_word32_exact (by simp [h7_len])
    unfold ptsToU32
    rw [heq1, heq2, hsp3, ← ptsTo_merge_1_3 (ab 1 + 3#64) rfl (by simp [h7_len]),
        show (ab 1 + 3#64) + 1#64 = ab 1 + 4#64 from BitVec.add_assoc (ab 1) 3#64 1#64,
        ← sepConj_assoc, ptsTo_merge_3_1 (ab 1) (by simp [h7_len]) rfl,
        leBytes32_word32_exact (by simp [h7_len]), hab1_eq]
  have hsp_b18_2 : (ptsToU32 ((ab 0 + 96#64) + 24#64) .full (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0) ∗
      ptsTo (ab 1 + 4#64) .full (bs7.drop 4)) =
      (ptsTo (ab 1) .full (bs7.take 3) ∗
       ptsToU32 ((ab 0 + 96#64) + 27#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0)) := by
    unfold ptsToU32
    rw [leBytes32_word32_exact (by simp [h7_len]), leBytes32_word32_exact (by simp [h7_len]),
        hab1_eq, ← ptsTo_merge_3_1 (ab 1) (by simp [h7_len]) rfl, sepConj_assoc,
        show ab 1 + 4#64 = (ab 1 + 3#64) + 1#64 from (BitVec.add_assoc (ab 1) 3#64 1#64).symm,
        ptsTo_merge_1_3 (ab 1 + 3#64) rfl (by simp [h7_len]), hsp3]; rfl
  sep_rw [Entails.of_eq hsp_b18_1]
  prog_steps_block
  sep_rw [Entails.of_eq hsp_b18_2]
  prog_steps_block
  have hsret_merge : ∀ w : BitVec 32,
      (ptsTo (x8 + 41#64) .full (leBytes32 w) ∗ ptsTo (x8 + 45#64) .full uSret3) =
      (ptsTo (x8 + 41#64) .full ((leBytes32 w).take 3) ∗
       ptsToU32 (x8 + 44#64) .full (word32OfBytesLE ([(leBytes32 w).getD 3 0#8] ++ uSret3) 0)) := by
    intro w; unfold ptsToU32
    rw [leBytes32_word32_exact (by simp [huSret3]), ptsTo_split4_3_1 (x8 + 41#64) w, sepConj_assoc,
        show (x8 + 41#64) + 3#64 = x8 + 44#64 from BitVec.add_assoc x8 41#64 3#64,
        show x8 + 45#64 = (x8 + 44#64) + 1#64 from (BitVec.add_assoc x8 44#64 1#64).symm,
        ptsTo_merge_1_3 (x8 + 44#64) rfl huSret3]
  dsimp only [Val.encodeLE, Val.asInt, Val.as64]
  simp only [↓reduceDIte]
  sep_rw [Entails.of_eq (hsret_merge (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0))]
  prog_steps_block
  dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64]
  simp only [↓reduceDIte]
  rw [hwb, hsp3]
  have h7_bs7 : (ptsTo (x8 + 41#64) .full ((leBytes32 (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0)).take 3) ∗
      ptsTo (x8 + 44#64) .full (leBytes32 (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0))) ⊢
      ptsTo (x8 + 41#64) .full bs7 := by
    conv_rhs => rw [← leBytes32_3_4_join h7_len]
    rw [ptsTo_append (by simp), show ((leBytes32 _).take 3).length = 3 by simp [leBytes32],
        show (x8 + 41#64) + BitVec.ofNat 64 3 = x8 + 44#64 from BitVec.add_assoc x8 41#64 3#64]
    exact Entails.rfl
  have h39 := ptsTo_join39 x8
    (b9 := leBytes32 (BitVec.truncate 32 (word64OfBytesLE bsTail 0 >>> 8)))
    (b13 := leBytes16 (BitVec.truncate 16 ((word64OfBytesLE bsTail 0 >>> 8) >>> 32)))
    (b15 := [BitVec.truncate 8 ((word64OfBytesLE bsTail 0 >>> 8) >>> 48)])
    (b16 := leBytes64 (word64OfBytesLE (bsTail.drop 8) 0))
    (b24 := leBytes64 (word64OfBytesLE (bsTail.drop 16) 0))
    (b32 := leBytes64 (word64OfBytesLE (bsTail.drop 24) 0))
    (b40 := [(bsTail.drop 24).getD 8 0#8])
    (b41 := bs7) rfl rfl rfl rfl rfl rfl rfl h7_len
  have h40_x8 : (ptsTo (x8 + 8#64) .full [BitVec.truncate 8 (word64OfBytesLE bsTail 0)] ∗
      ptsTo (x8 + 9#64) .full (leBytes32 (BitVec.truncate 32 (word64OfBytesLE bsTail 0 >>> 8))) ∗
      ptsTo (x8 + 13#64) .full (leBytes16 (BitVec.truncate 16 ((word64OfBytesLE bsTail 0 >>> 8) >>> 32))) ∗
      ptsTo (x8 + 15#64) .full [BitVec.truncate 8 ((word64OfBytesLE bsTail 0 >>> 8) >>> 48)] ∗
      ptsTo (x8 + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 8) 0)) ∗
      ptsTo (x8 + 24#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 16) 0)) ∗
      ptsTo (x8 + 32#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (x8 + 40#64) .full [(bsTail.drop 24).getD 8 0#8] ∗
      ptsTo (x8 + 41#64) .full ((leBytes32 (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0)).take 3) ∗
      ptsTo (x8 + 44#64) .full (leBytes32 (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0))) ⊢
      ptsTo (x8 + 8#64) .full bsTail := by
    sep_rw [h7_bs7]; sep_rw [h39]
    have h1 := ptsTo_append (addr := x8 + 8#64) (dq := .full)
      (bs1 := [BitVec.truncate 8 (word64OfBytesLE bsTail 0)])
      (bs2 := leBytes32 (BitVec.truncate 32 (word64OfBytesLE bsTail 0 >>> 8)) ++
        leBytes16 (BitVec.truncate 16 ((word64OfBytesLE bsTail 0 >>> 8) >>> 32)) ++
        [BitVec.truncate 8 ((word64OfBytesLE bsTail 0 >>> 8) >>> 48)] ++
        leBytes64 (word64OfBytesLE (bsTail.drop 8) 0) ++
        leBytes64 (word64OfBytesLE (bsTail.drop 16) 0) ++
        leBytes64 (word64OfBytesLE (bsTail.drop 24) 0) ++
        [(bsTail.drop 24).getD 8 0#8] ++ bs7) (by simp [h7_len])
    rw [List.length_singleton,
        show (x8 + 8#64) + BitVec.ofNat 64 1 = x8 + 9#64 from BitVec.add_assoc x8 8#64 1#64] at h1
    have hcat := bsTail40_reassemble htail
    simp only [List.append_assoc] at hcat h1 ⊢
    rw [hbs7_def, hcat] at h1
    rw [h1]; sep_cancel
  have hpr : (ptsTo x8 .full (leBytes64 w0) ∗
      ptsTo (x8 + 8#64) .full [BitVec.truncate 8 (word64OfBytesLE bsTail 0)] ∗
      ptsTo (x8 + 9#64) .full (leBytes32 (BitVec.truncate 32 (word64OfBytesLE bsTail 0 >>> 8))) ∗
      ptsTo (x8 + 13#64) .full (leBytes16 (BitVec.truncate 16 ((word64OfBytesLE bsTail 0 >>> 8) >>> 32))) ∗
      ptsTo (x8 + 15#64) .full [BitVec.truncate 8 ((word64OfBytesLE bsTail 0 >>> 8) >>> 48)] ∗
      ptsTo (x8 + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 8) 0)) ∗
      ptsTo (x8 + 24#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 16) 0)) ∗
      ptsTo (x8 + 32#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (x8 + 40#64) .full [(bsTail.drop 24).getD 8 0#8] ∗
      ptsTo (x8 + 41#64) .full ((leBytes32 (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0)).take 3) ∗
      ptsTo (x8 + 44#64) .full (leBytes32 (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0)) ∗ Hspe) ⊢
      PollReadyBoolResultOwn m.Block x8 none := by
    unfold PollReadyBoolResultOwn; dsimp only
    sep_rw [h40_x8]
    refine Entails.trans ?_ (hrec_spe x8 hsret)
    unfold ptsToU64; sep_cancel
  have hab0_rec : (ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (ab 0 + 8#64) .full [(bsTail.drop 24).getD 8 0#8] ∗ F48_9_7 ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (ab 0 + 24#64) .full [(bsTail.drop 24).getD 8 0#8] ∗ F48_25_7 ∗
      ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ∗
      ptsToU8 (ab 0 + 40#64) .full ((bsTail.drop 24).getD 8 0#8) ∗
      ptsTo (ab 0 + 41#64) .full (bs7.take 3) ∗
      ptsToU32 (ab 0 + 44#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0) ∗
      F48_hi) ⊢ |==> ptsToUninit (ab 0) 96 := by
    have h0u : ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ⊢ |==> ptsToUninit (ab 0) 8 :=
      @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (ab 0) _
    have h8u : ptsTo (ab 0 + 8#64) .full [(bsTail.drop 24).getD 8 0#8] ⊢ |==> ptsToUninit (ab 0 + 8#64) 1 :=
      @AtomSep.IPM.ptsToU8_to_uninit SepProp _ (ab 0 + 8#64) _
    have h16u : ptsTo (ab 0 + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ⊢ |==> ptsToUninit (ab 0 + 16#64) 8 :=
      @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (ab 0 + 16#64) _
    have h24u : ptsTo (ab 0 + 24#64) .full [(bsTail.drop 24).getD 8 0#8] ⊢ |==> ptsToUninit (ab 0 + 24#64) 1 :=
      @AtomSep.IPM.ptsToU8_to_uninit SepProp _ (ab 0 + 24#64) _
    have h32u : (ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ∗
        ptsToU8 (ab 0 + 40#64) .full ((bsTail.drop 24).getD 8 0#8) ∗
        ptsTo (ab 0 + 41#64) .full (bs7.take 3) ∗
        ptsToU32 (ab 0 + 44#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0)) ⊢
        |==> ptsToUninit (ab 0 + 32#64) 16 := by
      have ha : ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ⊢ |==> ptsToUninit (ab 0 + 32#64) 8 :=
        @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (ab 0 + 32#64) _
      have hb : ptsToU8 (ab 0 + 40#64) .full ((bsTail.drop 24).getD 8 0#8) ⊢ |==> ptsToUninit (ab 0 + 40#64) 1 :=
        @AtomSep.IPM.ptsToU8_to_uninit SepProp _ (ab 0 + 40#64) _
      have hc := @AtomSep.IPM.ptsTo_to_uninit SepProp _ (ab 0 + 41#64) (bs7.take 3)
      rw [show (bs7.take 3).length = 3 by simp [h7_len]] at hc
      have hd : ptsToU32 (ab 0 + 44#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0) ⊢ |==> ptsToUninit (ab 0 + 44#64) 4 :=
        @AtomSep.IPM.ptsToU32_to_uninit SepProp _ (ab 0 + 44#64) _
      refine Entails.trans (sepConj_bupd_pair ha (sepConj_bupd_pair hb (sepConj_bupd_pair hc hd))) (AtomSep.bupd_mono ?_)
      change (ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 1 ∗ ptsToUninit (ab 0 + 41#64) 3 ∗ ptsToUninit (ab 0 + 44#64) 4) ⊢ _
      have e1 := ptsToUninit_add (addr := ab 0 + 41#64) (m := 3) (n := 4) (by decide)
      rw [show (ab 0 + 41#64) + BitVec.ofNat 64 3 = ab 0 + 44#64 from BitVec.add_assoc (ab 0) 41#64 3#64] at e1
      have e2 := ptsToUninit_add (addr := ab 0 + 40#64) (m := 1) (n := 7) (by decide)
      rw [show (ab 0 + 40#64) + BitVec.ofNat 64 1 = ab 0 + 41#64 from BitVec.add_assoc (ab 0) 40#64 1#64] at e2
      have e3 := ptsToUninit_add (addr := ab 0 + 32#64) (m := 8) (n := 8) (by decide)
      rw [show (ab 0 + 32#64) + BitVec.ofNat 64 8 = ab 0 + 40#64 from BitVec.add_assoc (ab 0) 32#64 8#64] at e3
      rw [← e1, ← e2, ← e3]; exact Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (ab 0 + 8#64) .full [(bsTail.drop 24).getD 8 0#8] ∗ F48_9_7 ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (ab 0 + 24#64) .full [(bsTail.drop 24).getD 8 0#8] ∗ F48_25_7 ∗
      (ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ∗
        ptsToU8 (ab 0 + 40#64) .full ((bsTail.drop 24).getD 8 0#8) ∗
        ptsTo (ab 0 + 41#64) .full (bs7.take 3) ∗
        ptsToU32 (ab 0 + 44#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0)) ∗
      F48_hi) ?_
    refine Entails.trans (sepConj_bupd_pair h0u (sepConj_bupd_pair h8u (sepConj_bupd_pair (AtomSep.bupd_intro F48_9_7)
      (sepConj_bupd_pair h16u (sepConj_bupd_pair h24u (sepConj_bupd_pair (AtomSep.bupd_intro F48_25_7)
      (sepConj_bupd_pair h32u hF48_hi))))))) (AtomSep.bupd_mono ?_)
    rw [hF48_9_7, hF48_25_7]
    have e1 := ptsToUninit_add (addr := ab 0 + 32#64) (m := 16) (n := 48) (by decide)
    rw [show (ab 0 + 32#64) + BitVec.ofNat 64 16 = ab 0 + 48#64 from BitVec.add_assoc (ab 0) 32#64 16#64] at e1
    have e2 := ptsToUninit_add (addr := ab 0 + 25#64) (m := 7) (n := 64) (by decide)
    rw [show (ab 0 + 25#64) + BitVec.ofNat 64 7 = ab 0 + 32#64 from BitVec.add_assoc (ab 0) 25#64 7#64] at e2
    have e3 := ptsToUninit_add (addr := ab 0 + 24#64) (m := 1) (n := 71) (by decide)
    rw [show (ab 0 + 24#64) + BitVec.ofNat 64 1 = ab 0 + 25#64 from BitVec.add_assoc (ab 0) 24#64 1#64] at e3
    have e4 := ptsToUninit_add (addr := ab 0 + 16#64) (m := 8) (n := 72) (by decide)
    rw [show (ab 0 + 16#64) + BitVec.ofNat 64 8 = ab 0 + 24#64 from BitVec.add_assoc (ab 0) 16#64 8#64] at e4
    have e5 := ptsToUninit_add (addr := ab 0 + 9#64) (m := 7) (n := 80) (by decide)
    rw [show (ab 0 + 9#64) + BitVec.ofNat 64 7 = ab 0 + 16#64 from BitVec.add_assoc (ab 0) 9#64 7#64] at e5
    have e6 := ptsToUninit_add (addr := ab 0 + 8#64) (m := 1) (n := 87) (by decide)
    rw [show (ab 0 + 8#64) + BitVec.ofNat 64 1 = ab 0 + 9#64 from BitVec.add_assoc (ab 0) 8#64 1#64] at e6
    have e7 := ptsToUninit_add (addr := ab 0) (m := 8) (n := 88) (by decide)
    rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]; exact Entails.rfl
  have hsp_rec : (ptsTo (ab 1) .full (bs7.take 3) ∗
      ptsToU32 (ab 1 + 3#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0) ∗
      ptsToU8 (ab 1 + 7#64) .full uSpill_hi) ⊢ |==> ptsToUninit (ab 1) 8 := by
    have h1 := @AtomSep.IPM.ptsTo_to_uninit SepProp _ (ab 1) (bs7.take 3)
    have h2 : ptsToU32 (ab 1 + 3#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0) ⊢ |==> ptsToUninit (ab 1 + 3#64) 4 :=
      @AtomSep.IPM.ptsToU32_to_uninit SepProp _ (ab 1 + 3#64) _
    have h3 : ptsToU8 (ab 1 + 7#64) .full uSpill_hi ⊢ |==> ptsToUninit (ab 1 + 7#64) 1 :=
      @AtomSep.IPM.ptsToU8_to_uninit SepProp _ (ab 1 + 7#64) uSpill_hi
    rw [show (bs7.take 3).length = 3 by simp [h7_len]] at h1
    refine Entails.trans (sepConj_bupd_pair h1 (sepConj_bupd_pair h2 h3)) (AtomSep.bupd_mono ?_)
    change (ptsToUninit (ab 1) 3 ∗ ptsToUninit (ab 1 + 3#64) 4 ∗ ptsToUninit (ab 1 + 7#64) 1) ⊢ ptsToUninit (ab 1) 8
    have ha41 := ptsToUninit_add (addr := ab 1 + 3#64) (m := 4) (n := 1) (by decide)
    rw [show (ab 1 + 3#64) + BitVec.ofNat 64 4 = ab 1 + 7#64 from BitVec.add_assoc (ab 1) 3#64 4#64] at ha41
    have ha35 := ptsToUninit_add (addr := ab 1) (m := 3) (n := 5) (by decide)
    rw [← ha41, ← ha35]; exact Entails.rfl
  have hAllocs : cliStoresIsTrustedPoll_l2.allocas = [{ size := 96, align := 16 }, { size := 8, align := 8 }] := rfl
  rw [hAllocs]; dsimp only [midAllocaRes, midAllocaResAux]
  refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_right _ hPost))
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (ab 0 + 8#64) .full [(bsTail.drop 24).getD 8 0#8] ∗ F48_9_7 ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (ab 0 + 24#64) .full [(bsTail.drop 24).getD 8 0#8] ∗ F48_25_7 ∗
      ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ∗
      ptsToU8 (ab 0 + 40#64) .full ((bsTail.drop 24).getD 8 0#8) ∗
      ptsTo (ab 0 + 41#64) .full (bs7.take 3) ∗
      ptsToU32 (ab 0 + 44#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0) ∗ F48_hi) ∗
     (ptsTo (ab 1) .full (bs7.take 3) ∗
      ptsToU32 (ab 1 + 3#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0) ∗
      ptsToU8 (ab 1 + 7#64) .full uSpill_hi)) ∗
    ((ptsTo x8 .full (leBytes64 w0) ∗
      ptsTo (x8 + 8#64) .full [BitVec.truncate 8 (word64OfBytesLE bsTail 0)] ∗
      ptsTo (x8 + 9#64) .full (leBytes32 (BitVec.truncate 32 (word64OfBytesLE bsTail 0 >>> 8))) ∗
      ptsTo (x8 + 13#64) .full (leBytes16 (BitVec.truncate 16 ((word64OfBytesLE bsTail 0 >>> 8) >>> 32))) ∗
      ptsTo (x8 + 15#64) .full [BitVec.truncate 8 ((word64OfBytesLE bsTail 0 >>> 8) >>> 48)] ∗
      ptsTo (x8 + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 8) 0)) ∗
      ptsTo (x8 + 24#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 16) 0)) ∗
      ptsTo (x8 + 32#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (x8 + 40#64) .full [(bsTail.drop 24).getD 8 0#8] ∗
      ptsTo (x8 + 41#64) .full ((leBytes32 (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0)).take 3) ∗
      ptsTo (x8 + 44#64) .full (leBytes32 (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0)) ∗ Hspe) ∗
      ptsTo (x0 + 24#64) .full [1#8] ∗ Frest)) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_bupd_pair hab0_rec hsp_rec)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hpr)) ?_
  change ((ptsToUninit (ab 0) 96 ∗ ptsToUninit (ab 1) 8) ∗ _) ⊢
    ((⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96 ∗ ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 1) 8 ∗ emp) ∗ _)
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab0_bnd
    (sepConj_mono_right _ (pure_sepConj_intro_left hab1_bnd (show ptsToUninit (ab 1) 8 ⊢ ptsToUninit (ab 1) 8 ∗ emp by sep_cancel)))))
  sep_cancel

private theorem ptsTo_split32_pk (p : BitVec 64) {pkBs : List (BitVec 8)} (h : pkBs.length = 32) :
    ptsTo p .full pkBs =
      (ptsToU32 p .full (word32OfBytesLE (readSlice pkBs 0 4) 0) ∗
       ptsToU16 (p + 4#64) .full (word16OfBytesLE (readSlice pkBs 4 2) 0) ∗
       ptsToU8 (p + 6#64) .full ((readSlice pkBs 6 1).getD 0 0#8) ∗
       ptsToU64 (p + 7#64) .full (word64OfBytesLE (readSlice pkBs 7 8) 0) ∗
       ptsToU64 (p + 15#64) .full (word64OfBytesLE (readSlice pkBs 15 8) 0) ∗
       ptsToU64 (p + 23#64) .full (word64OfBytesLE (readSlice pkBs 23 8) 0) ∗
       ptsToU8 (p + 31#64) .full ((readSlice pkBs 31 1).getD 0 0#8)) := by
  have l04 : (readSlice pkBs 0 4).length = 4 := readSlice_length (by omega)
  have l42 : (readSlice pkBs 4 2).length = 2 := readSlice_length (by omega)
  have l61 : (readSlice pkBs 6 1).length = 1 := readSlice_length (by omega)
  have l78 : (readSlice pkBs 7 8).length = 8 := readSlice_length (by omega)
  have l15 : (readSlice pkBs 15 8).length = 8 := readSlice_length (by omega)
  have l23 : (readSlice pkBs 23 8).length = 8 := readSlice_length (by omega)
  have l31 : (readSlice pkBs 31 1).length = 1 := readSlice_length (by omega)
  have e04 : leBytes32 (word32OfBytesLE (readSlice pkBs 0 4) 0) = readSlice pkBs 0 4 := leBytes32_word32_exact l04
  have e42 : leBytes16 (word16OfBytesLE (readSlice pkBs 4 2) 0) = readSlice pkBs 4 2 := by
    rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have e61 : [(readSlice pkBs 6 1).getD 0 0#8] = readSlice pkBs 6 1 := by
    rcases hr : readSlice pkBs 6 1 with _ | ⟨_, _ | _⟩ <;> simp_all
  have e78 : leBytes64 (word64OfBytesLE (readSlice pkBs 7 8) 0) = readSlice pkBs 7 8 := leBytes64_word64_exact l78
  have e15 : leBytes64 (word64OfBytesLE (readSlice pkBs 15 8) 0) = readSlice pkBs 15 8 := leBytes64_word64_exact l15
  have e23 : leBytes64 (word64OfBytesLE (readSlice pkBs 23 8) 0) = readSlice pkBs 23 8 := leBytes64_word64_exact l23
  have e31 : [(readSlice pkBs 31 1).getD 0 0#8] = readSlice pkBs 31 1 := by
    rcases hr : readSlice pkBs 31 1 with _ | ⟨_, _ | _⟩ <;> simp_all
  have hcat : pkBs = readSlice pkBs 0 4 ++ (readSlice pkBs 4 2 ++ (readSlice pkBs 6 1 ++
      (readSlice pkBs 7 8 ++ (readSlice pkBs 15 8 ++ (readSlice pkBs 23 8 ++ readSlice pkBs 31 1))))) := by
    change pkBs.drop 0 = _
    conv_lhs => rw [take_drop_step 0 4, take_drop_step 4 2, take_drop_step 6 1, take_drop_step 7 8,
      take_drop_step 15 8, take_drop_step 23 8, take_drop_step 31 1, List.drop_eq_nil_of_le (by omega : pkBs.length ≤ 32)]
    simp only [List.append_nil]
  unfold ptsToU32 ptsToU16 ptsToU8 ptsToU64
  rw [e04, e42, e61, e78, e15, e23, e31]
  conv_lhs => rw [hcat]
  rw [ptsTo_append (bs1 := readSlice pkBs 0 4) (by simp [l04, l42, l61, l78, l15, l23, l31]), l04,
      ptsTo_append (bs1 := readSlice pkBs 4 2) (by simp [l42, l61, l78, l15, l23, l31]), l42,
      show (p + BitVec.ofNat 64 4) + BitVec.ofNat 64 2 = p + 6#64 from BitVec.add_assoc p 4#64 2#64,
      ptsTo_append (bs1 := readSlice pkBs 6 1) (by simp [l61, l78, l15, l23, l31]), l61,
      show (p + 6#64) + BitVec.ofNat 64 1 = p + 7#64 from BitVec.add_assoc p 6#64 1#64,
      ptsTo_append (bs1 := readSlice pkBs 7 8) (by simp [l78, l15, l23, l31]), l78,
      show (p + 7#64) + BitVec.ofNat 64 8 = p + 15#64 from BitVec.add_assoc p 7#64 8#64,
      ptsTo_append (bs1 := readSlice pkBs 15 8) (by simp [l15, l23, l31]), l15,
      show (p + 15#64) + BitVec.ofNat 64 8 = p + 23#64 from BitVec.add_assoc p 15#64 8#64,
      ptsTo_append (bs1 := readSlice pkBs 23 8) (by simp [l23, l31]), l23,
      show (p + 23#64) + BitVec.ofNat 64 8 = p + 31#64 from BitVec.add_assoc p 23#64 8#64]

private theorem ptsTo_split48_b11 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE (readSlice (bs.take 32) 0 4) 0) ∗
       ptsToU16 (p + 4#64) .full (word16OfBytesLE (readSlice (bs.take 32) 4 2) 0) ∗
       ptsToU8 (p + 6#64) .full ((readSlice (bs.take 32) 6 1).getD 0 0#8) ∗
       ptsToU64 (p + 7#64) .full (word64OfBytesLE (readSlice (bs.take 32) 7 8) 0) ∗
       ptsToU64 (p + 15#64) .full (word64OfBytesLE (readSlice (bs.take 32) 15 8) 0) ∗
       ptsToU64 (p + 23#64) .full (word64OfBytesLE (readSlice (bs.take 32) 23 8) 0) ∗
       ptsToU8 (p + 31#64) .full ((readSlice (bs.take 32) 31 1).getD 0 0#8) ∗
       ptsTo (p + 32#64) .full (bs.drop 32)) := by
  have h32 : (bs.take 32).length = 32 := by simp [h]
  conv_lhs => rw [← List.take_append_drop 32 bs]
  rw [ptsTo_append (bs1 := bs.take 32) (bs2 := bs.drop 32) (by simp [h]), h32,
      ptsTo_split32_pk p h32]
  simp only [sepConj_assoc]

private theorem bupd_reclaim_ab0_96 (p : BitVec 64)
    (u0 : BitVec 64) (u8 : BitVec 8) (u16 : BitVec 64) (u24 : BitVec 8)
    (u32 : BitVec 64) (u40 : BitVec 8) (u41 : List (BitVec 8)) (hu41 : u41.length = 7)
    (F48_hi : SepProp) (hhi : F48_hi ⊢ |==> ptsToUninit (p + 48#64) 48) :
    (ptsToU64 p .full u0 ∗ ptsToU8 (p + 8#64) .full u8 ∗ ptsToUninit (p + 9#64) 7 ∗
      ptsTo (p + 16#64) .full (leBytes64 u16) ∗ ptsTo (p + 24#64) .full [u24] ∗ ptsToUninit (p + 25#64) 7 ∗
      ptsToU64 (p + 32#64) .full u32 ∗ ptsToU8 (p + 40#64) .full u40 ∗ ptsTo (p + 41#64) .full u41 ∗
      F48_hi) ⊢ |==> ptsToUninit p 96 := by
  have h0 : ptsToU64 p .full u0 ⊢ |==> ptsToUninit p 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ p u0
  have h8 : ptsToU8 (p + 8#64) .full u8 ⊢ |==> ptsToUninit (p + 8#64) 1 := @AtomSep.IPM.ptsToU8_to_uninit SepProp _ (p + 8#64) u8
  have h16 : ptsTo (p + 16#64) .full (leBytes64 u16) ⊢ |==> ptsToUninit (p + 16#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 16#64) u16
  have h24 : ptsTo (p + 24#64) .full [u24] ⊢ |==> ptsToUninit (p + 24#64) 1 := @AtomSep.IPM.ptsToU8_to_uninit SepProp _ (p + 24#64) u24
  have h32 : ptsToU64 (p + 32#64) .full u32 ⊢ |==> ptsToUninit (p + 32#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 32#64) u32
  have h40 : ptsToU8 (p + 40#64) .full u40 ⊢ |==> ptsToUninit (p + 40#64) 1 := @AtomSep.IPM.ptsToU8_to_uninit SepProp _ (p + 40#64) u40
  have h41 : ptsTo (p + 41#64) .full u41 ⊢ |==> ptsToUninit (p + 41#64) 7 := by
    simpa [hu41] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (p + 41#64) u41)
  refine Entails.trans (sepConj_bupd_pair h0 (sepConj_bupd_pair h8 (sepConj_bupd_pair (AtomSep.bupd_intro _)
    (sepConj_bupd_pair h16 (sepConj_bupd_pair h24 (sepConj_bupd_pair (AtomSep.bupd_intro _)
    (sepConj_bupd_pair h32 (sepConj_bupd_pair h40 (sepConj_bupd_pair h41 hhi))))))))) (AtomSep.bupd_mono ?_)
  have e1 := ptsToUninit_add (addr := p + 41#64) (m := 7) (n := 48) (by decide)
  rw [show (p + 41#64) + BitVec.ofNat 64 7 = p + 48#64 from BitVec.add_assoc p 41#64 7#64] at e1
  have e2 := ptsToUninit_add (addr := p + 40#64) (m := 1) (n := 55) (by decide)
  rw [show (p + 40#64) + BitVec.ofNat 64 1 = p + 41#64 from BitVec.add_assoc p 40#64 1#64] at e2
  have e3 := ptsToUninit_add (addr := p + 32#64) (m := 8) (n := 56) (by decide)
  rw [show (p + 32#64) + BitVec.ofNat 64 8 = p + 40#64 from BitVec.add_assoc p 32#64 8#64] at e3
  have e4 := ptsToUninit_add (addr := p + 25#64) (m := 7) (n := 64) (by decide)
  rw [show (p + 25#64) + BitVec.ofNat 64 7 = p + 32#64 from BitVec.add_assoc p 25#64 7#64] at e4
  have e5 := ptsToUninit_add (addr := p + 24#64) (m := 1) (n := 71) (by decide)
  rw [show (p + 24#64) + BitVec.ofNat 64 1 = p + 25#64 from BitVec.add_assoc p 24#64 1#64] at e5
  have e6 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 72) (by decide)
  rw [show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64] at e6
  have e7 := ptsToUninit_add (addr := p + 9#64) (m := 7) (n := 80) (by decide)
  rw [show (p + 9#64) + BitVec.ofNat 64 7 = p + 16#64 from BitVec.add_assoc p 9#64 7#64] at e7
  have e8 := ptsToUninit_add (addr := p + 8#64) (m := 1) (n := 87) (by decide)
  rw [show (p + 8#64) + BitVec.ofNat 64 1 = p + 9#64 from BitVec.add_assoc p 8#64 1#64] at e8
  have e9 := ptsToUninit_add (addr := p) (m := 8) (n := 88) (by decide)
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9]; exact Entails.rfl

private theorem bupd_reclaim_ab0_96_uninit (p : BitVec 64)
    (F48_hi : SepProp) (hhi : F48_hi ⊢ |==> ptsToUninit (p + 48#64) 48) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 7 ∗
      ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 1 ∗ ptsToUninit (p + 25#64) 7 ∗
      ptsToUninit (p + 32#64) 16 ∗ F48_hi) ⊢ |==> ptsToUninit p 96 := by
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hhi))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _)))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (AtomSep.bupd_frame_l _ _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _)) ?_
  refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
  have e1 := ptsToUninit_add (addr := p + 32#64) (m := 16) (n := 48) (by decide)
  rw [show (p + 32#64) + BitVec.ofNat 64 16 = p + 48#64 from BitVec.add_assoc p 32#64 16#64] at e1
  have e2 := ptsToUninit_add (addr := p + 25#64) (m := 7) (n := 64) (by decide)
  rw [show (p + 25#64) + BitVec.ofNat 64 7 = p + 32#64 from BitVec.add_assoc p 25#64 7#64] at e2
  have e3 := ptsToUninit_add (addr := p + 24#64) (m := 1) (n := 71) (by decide)
  rw [show (p + 24#64) + BitVec.ofNat 64 1 = p + 25#64 from BitVec.add_assoc p 24#64 1#64] at e3
  have e4 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 72) (by decide)
  rw [show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64] at e4
  have e5 := ptsToUninit_add (addr := p + 9#64) (m := 7) (n := 80) (by decide)
  rw [show (p + 9#64) + BitVec.ofNat 64 7 = p + 16#64 from BitVec.add_assoc p 9#64 7#64] at e5
  have e6 := ptsToUninit_add (addr := p + 8#64) (m := 1) (n := 87) (by decide)
  rw [show (p + 8#64) + BitVec.ofNat 64 1 = p + 9#64 from BitVec.add_assoc p 8#64 1#64] at e6
  have e7 := ptsToUninit_add (addr := p) (m := 8) (n := 88) (by decide)
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]; exact Entails.rfl

private theorem bupd_reclaim_vec_buf (buf : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (h63 : cap < 2 ^ 63) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
    |==> ptsToUninit buf cap := by
  have hbu : ptsTo buf .full bs ⊢ |==> ptsToUninit buf bs.length := @AtomSep.IPM.ptsTo_to_uninit SepProp _ buf bs
  refine Entails.trans (sepConj_mono_left _ hbu) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  rw [← ptsToUninit_add (addr := buf) (m := bs.length) (n := cap - bs.length) (by omega),
      Nat.add_sub_of_le hle]
  exact Entails.rfl

private theorem bupd_reclaim_u64x4_pad16 (p : BitVec 64) (w0 w1 w2 w3 : BitVec 64)
    (pad16 : List (BitVec 8)) (hpad : pad16.length = 16) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗ ptsTo (p + 32#64) .full pad16) ⊢
    |==> ptsToUninit p 48 := by
  have h1 : ptsToU64 p .full w0 ⊢ |==> ptsToUninit p 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ p w0
  have h2 : ptsToU64 (p + 8#64) .full w1 ⊢ |==> ptsToUninit (p + 8#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 8#64) w1
  have h3 : ptsToU64 (p + 16#64) .full w2 ⊢ |==> ptsToUninit (p + 16#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 16#64) w2
  have h4 : ptsToU64 (p + 24#64) .full w3 ⊢ |==> ptsToUninit (p + 24#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 24#64) w3
  have h5 : ptsTo (p + 32#64) .full pad16 ⊢ |==> ptsToUninit (p + 32#64) 16 := by
    simpa [hpad] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (p + 32#64) pad16)
  refine Entails.trans (sepConj_bupd_pair h1 (sepConj_bupd_pair h2 (sepConj_bupd_pair h3 (sepConj_bupd_pair h4 h5)))) (AtomSep.bupd_mono ?_)
  have e1 := ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 16) (by decide)
  rw [show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 from BitVec.add_assoc p 24#64 8#64] at e1
  have e2 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide)
  rw [show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64] at e2
  have e3 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 32) (by decide)
  rw [show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 from BitVec.add_assoc p 8#64 8#64] at e3
  have e4 := ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)
  rw [← e1, ← e2, ← e3, ← e4]; exact Entails.rfl

private theorem bupd_reclaim_u64_tail40 (p : BitVec 64) (w0 : BitVec 64) (bsTail : List (BitVec 8))
    (ht : bsTail.length = 40) :
    (ptsToU64 p .full w0 ∗
      ptsToU64 (p + 8#64) .full (word64OfBytesLE bsTail 0) ∗
      ptsToU64 (p + 16#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
      ptsToU64 (p + 24#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
      ptsToU128 (p + 32#64) .full (word128OfBytesLE (bsTail.drop 24) 0)) ⊢
    |==> ptsToUninit p 48 := by
  have h40 := (StoresSessionPreKey2.ptsTo_split40 (p + 8#64) ht).symm
  rw [show (p + 8#64) + 8#64 = p + 16#64 from BitVec.add_assoc p 8#64 8#64,
      show (p + 8#64) + 16#64 = p + 24#64 from BitVec.add_assoc p 8#64 16#64,
      show (p + 8#64) + 24#64 = p + 32#64 from BitVec.add_assoc p 8#64 24#64] at h40
  rw [h40]
  have h8u : ptsToU64 p .full w0 ⊢ |==> ptsToUninit p 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ p w0
  have h40u : ptsTo (p + 8#64) .full bsTail ⊢ |==> ptsToUninit (p + 8#64) 40 := by
    simpa [ht] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (p + 8#64) bsTail)
  refine Entails.trans (sepConj_bupd_pair h8u h40u) (AtomSep.bupd_mono ?_)
  rw [← ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)]; exact Entails.rfl

private theorem isTrusted_b9_none {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (prog : MidProg) (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (x0 x8 p3 p4 p7 p8 : BitVec 64)
    (u48_0 : BitVec 64) (u48_8 : BitVec 8) (u32_16 : List (BitVec 8))
    (F48_hi Frest : SepProp) (uSpill7 : List (BitVec 8)) (uSpill_hi : BitVec 8)
    (uSret3 : List (BitVec 8)) (post : SepProp)
    (hab1_eq : (ab 0 + 96#64) + 24#64 = ab 1)
    (hab0_bnd : (ab 0).toNat + 96 ≤ 2 ^ 64) (hab1_bnd : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hsret : x8.toNat + 48 ≤ 2 ^ 64)
    (hu32_16 : u32_16.length = 16) (huSp7 : uSpill7.length = 7) (huSret3 : uSret3.length = 3)
    (hF48_hi : F48_hi ⊢ |==> ptsToUninit (ab 0 + 48#64) 48)
    (hPost : (PollReadyBoolResultOwn m.Block x8 (some true) ∗ ptsTo (x0 + 24#64) .full [1#8] ∗ Frest) ⊢ post) :
    (ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 1 ∗ ptsToUninit (x8 + 9#64) 4 ∗
      ptsToUninit (x8 + 13#64) 2 ∗ ptsToUninit (x8 + 15#64) 1 ∗ ptsToUninit (x8 + 16#64) 8 ∗
      ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
      ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
      ptsToU64 (ab 0) .full u48_0 ∗ ptsToU8 (ab 0 + 8#64) .full u48_8 ∗ ptsToUninit (ab 0 + 9#64) 7 ∗
      ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 1 ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
      ptsTo (ab 0 + 32#64) .full u32_16 ∗ F48_hi ∗
      ptsTo (ab 1) .full uSpill7 ∗ ptsToU8 (ab 1 + 7#64) .full uSpill_hi ∗
      ptsToU8 (x0 + 24#64) .full 0#8 ∗ Frest) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)) .erased ext {}
      cliStoresIsTrustedPoll_l2 ab
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresIsTrustedPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresIsTrustedPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun o _ => onExit o) 9
      [Val.int .w64 (ab 0 + 96#64), Val.int .w64 x0, Val.int .w64 x8,
       Val.int .w64 p3, Val.int .w64 p4, Val.int .w64 resultOkNeg2Word,
       Val.int .w64 0#64, Val.int .w64 p7, Val.int .w64 p8] := by
  rw [ptsTo_split16_8_1_7 (ab 0 + 32#64) hu32_16,
      show (ab 0 + 32#64) + 8#64 = ab 0 + 40#64 from BitVec.add_assoc (ab 0) 32#64 8#64,
      show (ab 0 + 32#64) + 9#64 = ab 0 + 41#64 from BitVec.add_assoc (ab 0) 32#64 9#64]
  dsimp only [resultOkNeg2Word]
  prog_steps_block
  simp only [show (18446744073709551614#64 + 2#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  prog_steps_block
  prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt, Val.as64]
  simp only [↓reduceDIte]
  have hrecl := bupd_reclaim_ab0_96 (ab 0) u48_0 u48_8
    (word64OfBytesLE u32_16 0) (u32_16.getD 8 0#8)
    (word64OfBytesLE u32_16 0) (u32_16.getD 8 0#8) (u32_16.drop 9) (by simp [hu32_16]) F48_hi hF48_hi
  refine Entails.trans ?_ (isTrusted_b18_ok (ctx := ctx) (m := m) prog ext ab x0 x8 true
    p3 p4 p7 u48_0 u48_8
    (ptsToUninit (ab 0 + 9#64) 7 ∗ ptsTo (ab 0 + 16#64) .full (leBytes64 (word64OfBytesLE u32_16 0)) ∗
      ptsTo (ab 0 + 24#64) .full [u32_16.getD 8 0#8] ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
      ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE u32_16 0) ∗ ptsToU8 (ab 0 + 40#64) .full (u32_16.getD 8 0#8) ∗
      ptsTo (ab 0 + 41#64) .full (u32_16.drop 9))
    F48_hi Frest uSpill7 uSpill_hi uSret3 post hab1_eq hab0_bnd hab1_bnd hsret huSp7 huSret3
    (Entails.trans (by sep_perm) hrecl) hPost)
  sep_cancel

private theorem isTrusted_b9_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (prog : MidProg) (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (x0 x8 p3 w0 w_b : BitVec 64) (bsTail : List (BitVec 8)) (Hspe : SepProp)
    (u48_0 : BitVec 64) (u48_8 : BitVec 8)
    (F48_hi Frest : SepProp) (uSpill7 : List (BitVec 8)) (uSpill_hi : BitVec 8)
    (uSret3 : List (BitVec 8)) (post : SepProp)
    (hab1_eq : (ab 0 + 96#64) + 24#64 = ab 1)
    (hab0_bnd : (ab 0).toNat + 96 ≤ 2 ^ 64) (hab1_bnd : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hsret : x8.toNat + 48 ≤ 2 ^ 64)
    (hw0_ne : w0 ≠ resultOkNeg2Word)
    (htail : bsTail.length = 40) (hwb : BitVec.truncate 8 w_b = BitVec.truncate 8 (word64OfBytesLE bsTail 0))
    (huSp7 : uSpill7.length = 7) (huSret3 : uSret3.length = 3)
    (hrec_spe : ∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 →
      ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hspe ⊢ SignalProtocolErrorAnyOwn m.Block dst .full)
    (hF48_hi : F48_hi ⊢ |==> ptsToUninit (ab 0 + 48#64) 48)
    (hPost : (PollReadyBoolResultOwn m.Block x8 none ∗ ptsTo (x0 + 24#64) .full [1#8] ∗ Frest) ⊢ post) :
    (ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 1 ∗ ptsToUninit (x8 + 9#64) 4 ∗
      ptsToUninit (x8 + 13#64) 2 ∗ ptsToUninit (x8 + 15#64) 1 ∗ ptsToUninit (x8 + 16#64) 8 ∗
      ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
      ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
      ptsToU64 (ab 0) .full u48_0 ∗ ptsToU8 (ab 0 + 8#64) .full u48_8 ∗ ptsToUninit (ab 0 + 9#64) 7 ∗
      ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 1 ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
      ptsTo (ab 0 + 32#64) .full (bsTail.drop 24) ∗ F48_hi ∗
      ptsTo (ab 1) .full uSpill7 ∗ ptsToU8 (ab 1 + 7#64) .full uSpill_hi ∗
      Hspe ∗ ptsToU8 (x0 + 24#64) .full 0#8 ∗ Frest) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)) .erased ext {}
      cliStoresIsTrustedPoll_l2 ab
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresIsTrustedPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresIsTrustedPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun o _ => onExit o) 9
      [Val.int .w64 (ab 0 + 96#64), Val.int .w64 x0, Val.int .w64 x8,
       Val.int .w64 p3, Val.int .w64 (word64OfBytesLE (bsTail.drop 16) 0),
       Val.int .w64 w0, Val.int .w64 w_b, Val.int .w64 (word64OfBytesLE bsTail 0 >>> 8),
       Val.int .w64 (word64OfBytesLE (bsTail.drop 8) 0)] := by
  prog_steps_block
  prog_branch
  · prog_steps_block
    exact Entails.trans (by sep_perm) (isTrusted_b13_err (ctx := ctx) (m := m) prog ext ab x0 x8 w0 w_b bsTail Hspe
      u48_0 u48_8 (ptsToUninit (ab 0 + 9#64) 7) (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 1)
      (ptsToUninit (ab 0 + 25#64) 7) F48_hi Frest uSpill7 uSpill_hi uSret3 post
      hab1_eq hab0_bnd hab1_bnd hsret htail hwb huSp7 huSret3 hrec_spe
      hF48_hi rfl rfl rfl hPost)
  · exfalso; exact cmn_neg2_ne hw0_ne (by simpa using ‹¬(w0 + 2#64 != 0#64) = true›)

private theorem isTrusted_b9_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (prog : MidProg) (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (x0 x8 keyPtr p3 : BitVec 64) (dqKey : Dfrac) (known ik : IdentityKey)
    (eqPre : (BitVec 64 × CryptoGames.LibsignalSession.PublicKey) → List (BitVec 64) → SepProp)
    (eqPost : (BitVec 64 × CryptoGames.LibsignalSession.PublicKey) → List (BitVec 64) → List (BitVec 64) → SepProp)
    (hProgNone : prog.fns 3 = none)
    (hExtEq : ext.calls 3 4 (mkV4GprSpec 4 2 1 (eqPre (ab 0 + 48#64, known.publicKey)) (eqPost (ab 0 + 48#64, known.publicKey))))
    (hEqPre : eqPre (ab 0 + 48#64, known.publicKey) [ab 0 + 48#64, keyPtr] =
      (⌜ab 0 + 48#64 = ab 0 + 48#64 ∧ keyPtr = keyPtr⌝ ∗ PublicKeyAt (ab 0 + 48#64) .full known.publicKey ∗ PublicKeyAt keyPtr dqKey ik.publicKey))
    (hEqPost : ∀ r0, eqPost (ab 0 + 48#64, known.publicKey) [ab 0 + 48#64, keyPtr] [r0] =
      (⌜r0 = if known.publicKey == ik.publicKey then 1#64 else 0#64⌝ ∗ PublicKeyAt (ab 0 + 48#64) .full known.publicKey ∗ PublicKeyAt keyPtr dqKey ik.publicKey))
    (u48_0 : BitVec 64) (u48_8 : BitVec 8) (u41 : List (BitVec 8)) (old48 : List (BitVec 8))
    (Frest : SepProp) (uSpill7 : List (BitVec 8)) (uSpill_hi : BitVec 8)
    (uSret3 : List (BitVec 8)) (post : SepProp)
    (hab1_eq : (ab 0 + 96#64) + 24#64 = ab 1)
    (hab0_bnd : (ab 0).toNat + 96 ≤ 2 ^ 64) (hab1_bnd : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hab48_32 : (ab 0 + 48#64).toNat + 32 ≤ 2 ^ 64)
    (hsret : x8.toNat + 48 ≤ 2 ^ 64)
    (hu41 : u41.length = 7) (hold48 : old48.length = 48)
    (huSp7 : uSpill7.length = 7) (huSret3 : uSret3.length = 3)
    (hPost : (PollReadyBoolResultOwn m.Block x8 (some (known == ik)) ∗ ptsTo (x0 + 24#64) .full [1#8] ∗
      ptsToU64 (x0 + 16#64) .full keyPtr ∗ IdentityKeyAt keyPtr dqKey ik ∗ Frest) ⊢ post) :
    let pkBs := known.publicKey.bytes.toList
    let w10 := BitVec.zeroExtend 64 (word32OfBytesLE (readSlice pkBs 0 4) 0)
    let w9 := BitVec.zeroExtend 32 (word16OfBytesLE (readSlice pkBs 4 2) 0)
    let w8 := BitVec.zeroExtend 32 ((readSlice pkBs 6 1).getD 0 0#8)
    let x26 := w10 ||| (BitVec.zeroExtend 64 (w9 ||| (w8 <<< 16)) <<< 32)
    (ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 1 ∗ ptsToUninit (x8 + 9#64) 4 ∗
      ptsToUninit (x8 + 13#64) 2 ∗ ptsToUninit (x8 + 15#64) 1 ∗ ptsToUninit (x8 + 16#64) 8 ∗
      ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
      ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
      ptsToU64 (ab 0) .full u48_0 ∗ ptsToU8 (ab 0 + 8#64) .full u48_8 ∗ ptsToUninit (ab 0 + 9#64) 7 ∗
      ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 1 ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
      ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE (readSlice pkBs 23 8) 0) ∗
      ptsToU8 (ab 0 + 40#64) .full ((readSlice pkBs 31 1).getD 0 0#8) ∗
      ptsTo (ab 0 + 41#64) .full u41 ∗
      ptsTo (ab 0 + 48#64) .full old48 ∗
      ptsTo (ab 1) .full uSpill7 ∗ ptsToU8 (ab 1 + 7#64) .full uSpill_hi ∗
      ptsToU64 (x0 + 16#64) .full keyPtr ∗ ptsToU8 (x0 + 24#64) .full 0#8 ∗
      IdentityKeyAt keyPtr dqKey ik ∗ Frest) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)) .erased ext {}
      cliStoresIsTrustedPoll_l2 ab
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresIsTrustedPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresIsTrustedPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun o _ => onExit o) 9
      [Val.int .w64 (ab 0 + 96#64), Val.int .w64 x0, Val.int .w64 x8,
       Val.int .w64 p3, Val.int .w64 (word64OfBytesLE (readSlice pkBs 15 8) 0),
       Val.int .w64 resultOkNeg2Word,
       Val.int .w64 1#64, Val.int .w64 x26,
       Val.int .w64 (word64OfBytesLE (readSlice pkBs 7 8) 0)] := by
  intro pkBs w10 w9 w8 x26
  have hpk_len : pkBs.length = 32 := by simp [pkBs]
  rw [ptsTo_split48_b11 (ab 0 + 48#64) hold48,
      show (ab 0 + 48#64) + 4#64 = ab 0 + 52#64 from BitVec.add_assoc (ab 0) 48#64 4#64,
      show (ab 0 + 48#64) + 6#64 = ab 0 + 54#64 from BitVec.add_assoc (ab 0) 48#64 6#64,
      show (ab 0 + 48#64) + 7#64 = ab 0 + 55#64 from BitVec.add_assoc (ab 0) 48#64 7#64,
      show (ab 0 + 48#64) + 15#64 = ab 0 + 63#64 from BitVec.add_assoc (ab 0) 48#64 15#64,
      show (ab 0 + 48#64) + 23#64 = ab 0 + 71#64 from BitVec.add_assoc (ab 0) 48#64 23#64,
      show (ab 0 + 48#64) + 31#64 = ab 0 + 79#64 from BitVec.add_assoc (ab 0) 48#64 31#64,
      show (ab 0 + 48#64) + 32#64 = ab 0 + 80#64 from BitVec.add_assoc (ab 0) 48#64 32#64]
  dsimp only [resultOkNeg2Word]
  prog_steps_block
  simp only [show (18446744073709551614#64 + 2#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt, Val.as64]
  simp only [↓reduceDIte]
  rcases unpack_x26_bits (word32OfBytesLE (readSlice pkBs 0 4) 0)
    (word16OfBytesLE (readSlice pkBs 4 2) 0) ((readSlice pkBs 6 1).getD 0 0#8) with ⟨hx0, hx4, hx6⟩
  have hpk_re : (ptsTo (ab 0 + 48#64) .full (leBytes32 (BitVec.truncate 32 x26)) ∗
      ptsTo (ab 0 + 52#64) .full (leBytes16 (BitVec.truncate 16 (x26 >>> 32))) ∗
      ptsTo (ab 0 + 54#64) .full [BitVec.truncate 8 (x26 >>> 48)] ∗
      ptsTo (ab 0 + 55#64) .full (leBytes64 (word64OfBytesLE (readSlice pkBs 7 8) 0)) ∗
      ptsTo (ab 0 + 63#64) .full (leBytes64 (word64OfBytesLE (readSlice pkBs 15 8) 0)) ∗
      ptsTo (ab 0 + 71#64) .full (leBytes64 (word64OfBytesLE (readSlice pkBs 23 8) 0)) ∗
      ptsTo (ab 0 + 79#64) .full [(readSlice pkBs 31 1).getD 0 0#8]) ⊢
      PublicKeyAt (ab 0 + 48#64) .full known.publicKey := by
    unfold PublicKeyAt
    refine pure_sepConj_intro_left hab48_32 ?_
    change _ ⊢ ptsTo (ab 0 + 48#64) .full pkBs
    rw [ptsTo_split32_pk (ab 0 + 48#64) hpk_len,
        show (ab 0 + 48#64) + 4#64 = ab 0 + 52#64 from BitVec.add_assoc (ab 0) 48#64 4#64,
        show (ab 0 + 48#64) + 6#64 = ab 0 + 54#64 from BitVec.add_assoc (ab 0) 48#64 6#64,
        show (ab 0 + 48#64) + 7#64 = ab 0 + 55#64 from BitVec.add_assoc (ab 0) 48#64 7#64,
        show (ab 0 + 48#64) + 15#64 = ab 0 + 63#64 from BitVec.add_assoc (ab 0) 48#64 15#64,
        show (ab 0 + 48#64) + 23#64 = ab 0 + 71#64 from BitVec.add_assoc (ab 0) 48#64 23#64,
        show (ab 0 + 48#64) + 31#64 = ab 0 + 79#64 from BitVec.add_assoc (ab 0) 48#64 31#64]
    unfold ptsToU32 ptsToU16 ptsToU8 ptsToU64
    dsimp only [x26, w10, w9, w8] at hx0 hx4 hx6 ⊢
    rw [hx0, hx4, hx6]; exact Entails.rfl
  let Feq : SepProp :=
    ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 1 ∗ ptsToUninit (x8 + 9#64) 4 ∗
    ptsToUninit (x8 + 13#64) 2 ∗ ptsToUninit (x8 + 15#64) 1 ∗ ptsToUninit (x8 + 16#64) 8 ∗
    ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
    ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
    ptsToU64 (ab 0) .full u48_0 ∗ ptsToU8 (ab 0 + 8#64) .full u48_8 ∗ ptsToUninit (ab 0 + 9#64) 7 ∗
    ptsTo (ab 0 + 16#64) .full (leBytes64 (word64OfBytesLE (readSlice pkBs 23 8) 0)) ∗
    ptsTo (ab 0 + 24#64) .full [(readSlice pkBs 31 1).getD 0 0#8] ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
    ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE (readSlice pkBs 23 8) 0) ∗
    ptsToU8 (ab 0 + 40#64) .full ((readSlice pkBs 31 1).getD 0 0#8) ∗
    ptsTo (ab 0 + 41#64) .full u41 ∗ ptsTo (ab 0 + 80#64) .full (old48.drop 32) ∗
    ptsTo (ab 1) .full uSpill7 ∗ ptsToU8 (ab 1 + 7#64) .full uSpill_hi ∗
    ptsToU64 (x0 + 16#64) .full keyPtr ∗ ptsToU8 (x0 + 24#64) .full 0#8 ∗ Frest
  refine wpProgOps_call_ext_gpr1 (P := prog) (ext := ext) (nArgs := 2)
    (preFn := eqPre (ab 0 + 48#64, known.publicKey))
    (postFn := eqPost (ab 0 + 48#64, known.publicKey))
    (xs := [ab 0 + 48#64, keyPtr]) (F := Feq)
    hProgNone hExtEq rfl rfl ?_ fun r0 => ?_
  · rw [hEqPre]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl))
    sep_rw [hpk_re]
    dsimp only [Feq, IdentityKeyAt]; sep_cancel
  · rw [hEqPost r0, sepConj_assoc]
    refine pure_sepConj_elim_left fun hr0 => ?_
    subst hr0
    dsimp only [Feq]
    prog_steps_block
    prog_steps_block
    have hb_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 (if (known.publicKey == ik.publicKey) = true then 1#64 else 0#64)) =
        if (known == ik) = true then 1#64 else 0#64 := by
      rw [identityKey_beq_eq]; cases known.publicKey == ik.publicKey <;> decide
    rw [hb_eq]
    have hhi_recl : (PublicKeyAt (ab 0 + 48#64) .full known.publicKey ∗ ptsTo (ab 0 + 80#64) .full (old48.drop 32)) ⊢
        |==> ptsToUninit (ab 0 + 48#64) 48 := by
      unfold PublicKeyAt
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun _ => ?_
      have h1 : ptsTo (ab 0 + 48#64) .full known.publicKey.bytes.toList ⊢ |==> ptsToUninit (ab 0 + 48#64) 32 := by
        simpa [hpk_len] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (ab 0 + 48#64) known.publicKey.bytes.toList)
      have h2 : ptsTo (ab 0 + 80#64) .full (old48.drop 32) ⊢ |==> ptsToUninit (ab 0 + 80#64) 16 := by
        simpa [hold48] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (ab 0 + 80#64) (old48.drop 32))
      refine Entails.trans (sepConj_bupd_pair h1 h2) (AtomSep.bupd_mono ?_)
      have ea := ptsToUninit_add (addr := ab 0 + 48#64) (m := 32) (n := 16) (by decide)
      rw [show (ab 0 + 48#64) + BitVec.ofNat 64 32 = ab 0 + 80#64 from BitVec.add_assoc (ab 0) 48#64 32#64] at ea
      rw [← ea]; exact Entails.rfl
    have hrecl := bupd_reclaim_ab0_96 (ab 0) u48_0 u48_8
      (word64OfBytesLE (readSlice pkBs 23 8) 0) ((readSlice pkBs 31 1).getD 0 0#8)
      (word64OfBytesLE (readSlice pkBs 23 8) 0) ((readSlice pkBs 31 1).getD 0 0#8) u41 hu41
      (PublicKeyAt (ab 0 + 48#64) .full known.publicKey ∗ ptsTo (ab 0 + 80#64) .full (old48.drop 32)) hhi_recl
    refine Entails.trans ?_ (isTrusted_b18_ok (ctx := ctx) (m := m) prog ext ab x0 x8 (known == ik)
      p3 (word64OfBytesLE (readSlice pkBs 15 8) 0) x26
      u48_0 u48_8
      (ptsToUninit (ab 0 + 9#64) 7 ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 (word64OfBytesLE (readSlice pkBs 23 8) 0)) ∗
        ptsTo (ab 0 + 24#64) .full [(readSlice pkBs 31 1).getD 0 0#8] ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
        ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE (readSlice pkBs 23 8) 0) ∗
        ptsToU8 (ab 0 + 40#64) .full ((readSlice pkBs 31 1).getD 0 0#8) ∗
        ptsTo (ab 0 + 41#64) .full u41)
      (PublicKeyAt (ab 0 + 48#64) .full known.publicKey ∗ ptsTo (ab 0 + 80#64) .full (old48.drop 32))
      (ptsToU64 (x0 + 16#64) .full keyPtr ∗ IdentityKeyAt keyPtr dqKey ik ∗ Frest)
      uSpill7 uSpill_hi uSret3 post hab1_eq hab0_bnd hab1_bnd hsret huSp7 huSret3
      (Entails.trans (by sep_perm) hrecl) hPost)
    unfold IdentityKeyAt; sep_cancel

private theorem entails_pure_2 {A B Q : SepProp} {φ : Prop} (h : φ → A ∗ B ⊢ Q) :
    A ∗ ⌜φ⌝ ∗ B ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ ⌜φ⌝ ∗ B) ⊢ ⌜φ⌝ ∗ (A ∗ B)) (pure_sepConj_elim_left h)

private theorem uninit_split48_b18_4_3 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 4 ∗
      ptsToUninit (p + 13#64) 2 ∗ ptsToUninit (p + 15#64) 1 ∗ ptsToUninit (p + 16#64) 8 ∗
      ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 1 ∗
      ptsToUninit (p + 41#64) 4 ∗ ptsToUninit (p + 45#64) 3) := by
  rw [uninit_split48_b18 p]
  have h43 := ptsToUninit_add (addr := p + 41#64) (m := 4) (n := 3) (by decide)
  rw [show (p + 41#64) + BitVec.ofNat 64 4 = p + 45#64 from BitVec.add_assoc p 41#64 4#64] at h43
  change _ = _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ (ptsToUninit (p + 41#64) 4 ∗ ptsToUninit (p + 45#64) 3)
  rw [← h43]

private theorem uninit_split48_ab0 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 7 ∗
      ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 1 ∗ ptsToUninit (p + 25#64) 7 ∗
      ptsToUninit (p + 32#64) 16) := by
  have e1 := ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)
  have e2 := ptsToUninit_add (addr := p + 8#64) (m := 1) (n := 39) (by decide)
  have e3 := ptsToUninit_add (addr := p + 9#64) (m := 7) (n := 32) (by decide)
  have e4 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide)
  have e5 := ptsToUninit_add (addr := p + 24#64) (m := 1) (n := 23) (by decide)
  have e6 := ptsToUninit_add (addr := p + 25#64) (m := 7) (n := 16) (by decide)
  rw [show (p + 8#64) + BitVec.ofNat 64 1 = p + 9#64 from BitVec.add_assoc p 8#64 1#64] at e2
  rw [show (p + 9#64) + BitVec.ofNat 64 7 = p + 16#64 from BitVec.add_assoc p 9#64 7#64] at e3
  rw [show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64] at e4
  rw [show (p + 24#64) + BitVec.ofNat 64 1 = p + 25#64 from BitVec.add_assoc p 24#64 1#64] at e5
  rw [show (p + 25#64) + BitVec.ofNat 64 7 = p + 32#64 from BitVec.add_assoc p 25#64 7#64] at e6
  change ptsToUninit p (8 + 40) = _
  rw [e1]; change _ ∗ ptsToUninit (p + 8#64) (1 + 39) = _
  rw [e2]; change _ ∗ _ ∗ ptsToUninit (p + 9#64) (7 + 32) = _
  rw [e3]; change _ ∗ _ ∗ _ ∗ ptsToUninit (p + 16#64) (8 + 24) = _
  rw [e4]; change _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (p + 24#64) (1 + 23) = _
  rw [e5]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (p + 25#64) (7 + 16) = _
  rw [e6]

private theorem uninit_split8_7_1 (p : BitVec 64) :
    ptsToUninit p 8 = (ptsToUninit p 7 ∗ ptsToUninit (p + 7#64) 1) :=
  ptsToUninit_add (addr := p) (m := 7) (n := 1) (by decide)

set_option maxHeartbeats 400000 in
theorem poll_is_trusted_identity_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr futPtr selfPtr addrPtr keyPtr : BitVec 64) (dir : BitVec 8) (dqPeers dqAddr dqKey dqFs : Dfrac)
    (tree : FsTree) (chPeers : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (ik : IdentityKey) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : 8800 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ stackNeed)
    (hphys : DIR_GET_PHYS ≤ physNeed) (hslots : DIR_GET_SLOTS ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr isTrustedIdentityPollAtom.id) ctx
      (ExtDepsStoresSpecs.isTrustedIdentityPollSpec m sretPtr futPtr selfPtr addrPtr keyPtr dir
        dqPeers dqAddr dqKey dqFs tree chPeers nameBytes devId ik physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded isTrustedIdentityPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded isTrustedIdentityPollAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers isTrustedIdentityPollAtom.id))
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  let maxSt := Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  let dirGetPre : (BitVec 64 × BitVec 64) → List (BitVec 64) → SepProp := fun ⟨dSret, namePtr⟩ xs =>
    match xs with
    | [x0, x1, x2, x3] =>
        ⌜x0 = dSret ∧ x1 = selfPtr + 40#64 ∧ x2 = namePtr ∧ x3 = BitVec.ofNat 64 nameBytes.length ∧
          dSret.toNat + 48 ≤ 2 ^ 64 ∧
          (pl.atomAddr identitiesDirAtom.id).toNat + identitiesDirBytes.length ≤ 2 ^ 64 ∧
          namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
          DirValidRead tree identitiesDirBytes chPeers nameBytes ∧
          DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail⌝ ∗
        ptsToUninit dSret 48 ∗
        DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 dqPeers chPeers ∗
        ptsTo (pl.atomAddr identitiesDirAtom.id) .discarded identitiesDirBytes ∗
        ptsTo namePtr dqAddr nameBytes ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let dirGetPost : (BitVec 64 × BitVec 64) → List (BitVec 64) → List (BitVec 64) → SepProp := fun ⟨dSret, namePtr⟩ _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) dSret .full (dirGetOpt tree.entries identitiesDirBytes chPeers nameBytes) ∗
    DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 dqPeers chPeers ∗
    ptsTo (pl.atomAddr identitiesDirAtom.id) .discarded identitiesDirBytes ∗
    ptsTo namePtr dqAddr nameBytes ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS)
  let decodePre : (BitVec 64 × BitVec 64 × List (BitVec 8)) → BitVec 64 → List (BitVec 64) → SepProp :=
    fun ⟨dSret, slicePtr, bs⟩ x8 xs =>
      match xs with
      | [x0, x1] =>
          ⌜x8 = dSret ∧ x0 = slicePtr ∧ x1 = BitVec.ofNat 64 bs.length ∧
            bs.length < 2 ^ 63 ∧ dSret.toNat + 48 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          ptsToUninit dSret 48 ∗ ptsTo slicePtr .full bs
      | _ => ⌜False⌝
  let decodePost : (BitVec 64 × BitVec 64 × List (BitVec 8)) → BitVec 64 → List (BitVec 64) → SepProp :=
    fun ⟨dSret, slicePtr, bs⟩ _ _ =>
      ptsTo slicePtr .full bs ∗ ResultNeg2Own m.Block 32 IdentityKeyAt dSret .full (decodeIdentityKey bs)
  let deallocPre : (BitVec 64 × Nat × Nat × Nat) → List (BitVec 64) → SepProp :=
    fun ⟨ptr, req, pa, sa⟩ xs =>
      match xs with
      | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa
      | _ => ⌜False⌝
  let deallocPost : (BitVec 64 × Nat × Nat × Nat) → List (BitVec 64) → List (BitVec 64) → SepProp :=
    fun ⟨_, _, pa, sa⟩ _ _ => m.Heap pa sa
  let eqPre : (BitVec 64 × CryptoGames.LibsignalSession.PublicKey) → List (BitVec 64) → SepProp :=
    fun ⟨ptrA, pkA⟩ xs =>
      match xs with
      | [x0, x1] => ⌜x0 = ptrA ∧ x1 = keyPtr⌝ ∗ PublicKeyAt ptrA .full pkA ∗ PublicKeyAt keyPtr dqKey ik.publicKey
      | _ => ⌜False⌝
  let eqPost : (BitVec 64 × CryptoGames.LibsignalSession.PublicKey) → List (BitVec 64) → List (BitVec 64) → SepProp :=
    fun ⟨ptrA, pkA⟩ _ rs =>
      match rs with
      | [r0] => ⌜r0 = if pkA == ik.publicKey then 1#64 else 0#64⌝ ∗ PublicKeyAt ptrA .full pkA ∗ PublicKeyAt keyPtr dqKey ik.publicKey
      | _ => ⌜False⌝
  let ext0 := Arm64EnvCtx.empty (isTrustedPollSymAddr pl) cliStoresIsTrustedPoll_ccTable
  let ext1 := ext0.withCallFam 0 1 (fun p => mkV4GprSpec 1 4 0 (dirGetPre p) (dirGetPost p))
  let ext2 := ext1.withCallFam 1 2 (fun p => mkV4SretSpec 2 2 (decodePre p) (decodePost p))
  let ext3 := ext2.withCallFam 2 3 (fun p => mkV4GprSpec 3 3 0 (deallocPre p) (deallocPost p))
  let ext := ext3.withCallFam 3 4 (fun p => mkV4GprSpec 4 2 1 (eqPre p) (eqPost p))
  have hExt0 : Arm64ExtSound onExit ctx ext0 (isTrustedPollStackOf m) .sysv :=
    arm64ExtSound_empty (isTrustedPollSymAddr pl) cliStoresIsTrustedPoll_ccTable (isTrustedPollStackOf m)
  have hExt1 : Arm64ExtSound onExit ctx ext1 (isTrustedPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun ⟨dSret, namePtr⟩ => StoresDefs.dirGetSpec m dSret (selfPtr + 40#64)
        (pl.atomAddr identitiesDirAtom.id) namePtr dqPeers .discarded dqAddr dqFs tree identitiesDirBytes chPeers nameBytes physAvail slotsAvail)
      hExt0 (by dsimp [ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [StoresDefs.dirGetSpec, isTrustedPollStackOf])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨dSret, namePtr⟩ => by
        simpa [ext0, Arm64EnvCtx.empty, isTrustedPollSymAddr] using
          hintra.dir_get_ok dSret (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) namePtr
            dqPeers .discarded dqAddr dqFs tree identitiesDirBytes chPeers nameBytes physAvail slotsAvail)
  have hExt2 : Arm64ExtSound onExit ctx ext2 (isTrustedPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_sret
      (abiSpec := fun ⟨dSret, slicePtr, bs⟩ => StoresSpecs.identityKeyDecodeSpec m.Block dSret slicePtr .full bs)
      hExt1 (by dsimp [ext1, ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [StoresSpecs.identityKeyDecodeSpec, isTrustedPollStackOf])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨dSret, slicePtr, bs⟩ => by
        simpa [ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, isTrustedPollSymAddr,
          StoresSpecs.identityKeyDecodeSym] using
          hext.identity_key_decode_ok dSret slicePtr .full bs)
  have hExt3 : Arm64ExtSound onExit ctx ext3 (isTrustedPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun ⟨ptr, req, pa, sa⟩ => StoresDrop1.freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
      hExt2 (by dsimp [ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [StoresDrop1.freeBlockNoRefundSpec, isTrustedPollStackOf])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨ptr, req, pa, sa⟩ => by
        simpa [ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, isTrustedPollSymAddr] using
          dealloc_no_refund_in_runtime_ctx m ptr req pa sa hdropPl hext.runtimeCtx hext.mallocCtx)
  have hExt : Arm64ExtSound onExit ctx ext (isTrustedPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun ⟨ptrA, pkA⟩ => StoresSpecs.publicKeyEqSpec ptrA keyPtr .full dqKey pkA ik.publicKey)
      hExt3 (by dsimp [ext3, ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [StoresSpecs.publicKeyEqSpec, isTrustedPollStackOf])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨ptrA, pkA⟩ => by
        simpa [ext3, ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, isTrustedPollSymAddr,
          StoresSpecs.publicKeyEqSym] using
          hext.public_key_eq_ok ptrA keyPtr .full dqKey pkA ik.publicKey)
  let abPred := FrameChunksAbLayout cliStoresIsTrustedPoll_hints.frameSize cliStoresIsTrustedPoll_hints.chunks
  let prog := MidProg.add MidProg.empty 10 { fn := cliStoresIsTrustedPoll_l2, cc := 0, abPred := abPred }
  have hLinked : Arm64ProgLinked onExit ctx prog ext (isTrustedPollStackOf m) .sysv := by
    refine (arm64ProgLinked_empty hExt).add (cc := cliStoresIsTrustedPoll_cc)
      (by dsimp [ext, ext3, ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
      fun envCtx hSa _ _ hEnvCalls => ?_
    have hStackEq : cliStoresIsTrustedPoll_hints.frameSize + (8608 + maxSt) = isTrustedPollStackOf m 10 := by
      change 192 + (8608 + maxSt) = 8800 + maxSt; omega
    rw [← hStackEq]
    exact cliStoresIsTrustedPoll_lowerSoundWith onExit pl ctx envCtx (8608 + maxSt)
      (fun d => isTrustedPollStackOf m d.sym) hcode hven
      (by intro d hd; simp [cliStoresIsTrustedPoll_hints] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl
          · change 8608 + maxSt ≤ 8608 + maxSt; omega
          · change 96 ≤ 8608 + maxSt; omega
          · change m.freeStackNeed ≤ 8608 + maxSt
            exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right 64 _) (Nat.le_add_left _ 8608)))
          · change 80 ≤ 8608 + maxSt; omega
          · change 0 ≤ 8608 + maxSt; omega)
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
        simp [cliStoresIsTrustedPoll_hints] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, isTrustedPollSymAddr,
              LinkPlacement.resolveTarget_atom_zero]
            rfl⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, isTrustedPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, isTrustedPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, isTrustedPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, isTrustedPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩)
      (by intro sd hsd; simp [cliStoresIsTrustedPoll_hints] at hsd; rcases hsd with rfl
          rw [hSa]; dsimp only [ext, ext3, ext2, ext1, ext0]
          simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, isTrustedPollSymAddr,
            LinkPlacement.resolveTarget_atom_zero])
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun x8 xs =>
    match xs with
    | [x0] =>
        ⌜x8 = sretPtr ∧ x0 = futPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
          selfPtr.toNat + 80 ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧
          DirValidRead tree identitiesDirBytes chPeers nameBytes ∧
          physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 48 ∗
        BoxedFuture32TrustOwn m.Block futPtr selfPtr addrPtr keyPtr dir 0#8 ∗
        DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 dqPeers chPeers ∗
        CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
        IdentityKeyAt keyPtr dqKey ik ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PollReadyBoolResultOwn m.Block sretPtr
        ((evalPeerIdentity tree.entries chPeers nameBytes).map fun peerOpt =>
          match peerOpt with | none => true | some known => known == ik) ∗
      BoxedFuture32TrustOwn m.Block futPtr selfPtr addrPtr keyPtr dir 1#8 ∗
      DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 dqPeers chPeers ∗
      CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
      IdentityKeyAt keyPtr dqKey ik ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa
  have hRes := abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 10) (ccId := 0) (cc := cliStoresIsTrustedPoll_cc)
    (nArgs := 1)
    (abiSpec := ExtDepsStoresSpecs.isTrustedIdentityPollSpec m sretPtr futPtr selfPtr addrPtr keyPtr dir
      dqPeers dqAddr dqKey dqFs tree chPeers nameBytes devId ik physAvail slotsAvail physNeed slotsNeed stackNeed)
    hLinked (by dsimp [ext, ext3, ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
    (by simp [isTrustedPollStackOf, ExtDepsStoresSpecs.isTrustedIdentityPollSpec]; exact hstack)
    preFn postFn
    (fun rb => by dsimp only [ExtDepsStoresSpecs.isTrustedIdentityPollSpec, preFn, identitiesDirAtom]; rw [dirOwn_eq, dirValidRead_iff]; exact Entails.rfl)
    (fun _ _ => by dsimp only [ExtDepsStoresSpecs.isTrustedIdentityPollSpec, postFn, identitiesDirAtom]; rw [dirOwn_eq]; exact Entails.rfl)
    fun x8 xs hLen => by
      match xs, hLen with
      | [x0], _ =>
      dsimp only [preFn]
      refine entails_pure_2 fun ⟨h8, h0, _, hsret, hself, _hnm_le, hvread, hp_av, hs_av⟩ => ?_
      subst h8 h0
      sep_rw [cliAddressRef_open m.Block addrPtr dqAddr nameBytes devId]
      simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
      refine sepExists_elim fun namePtr => sepExists_elim fun Hrest => ?_
      refine pure_sepConj_elim_left fun ⟨haddr, hnm_bnd, hclose⟩ => ?_
      have hro := hctx.trans (rodata_identities_dir_ptsTo pl)
      sep_rw [StoresSessionPreKey1.pers_pair Entails.rfl hro]
      refine entails_pure_2 fun hiddir_bnd => ?_
      unfold BoxedFuture32TrustOwn
      refine Entails.trans (by sep_cancel : _ ⊢
        ⌜x0 ≠ 0#64 ∧ x0.toNat % 8 = 0 ∧ x0.toNat + 32 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ ptsTo (pl.atomAddr identitiesDirAtom.id) .discarded identitiesDirBytes ∗
         ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
         ptsTo namePtr dqAddr nameBytes ∗ Hrest ∗ ptsToUninit x8 48 ∗
         ptsToU64 x0 .full selfPtr ∗ ptsToU64 (x0 + 8#64) .full addrPtr ∗
         ptsToU64 (x0 + 16#64) .full keyPtr ∗ ptsToU8 (x0 + 24#64) .full 0#8 ∗
         ptsToU8 (x0 + 25#64) .full dir ∗ ptsToUninit (x0 + 26#64) 6 ∗ m.Block x0 32 ∗
         DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 dqPeers chPeers ∗
         IdentityKeyAt keyPtr dqKey ik ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail))
        (pure_sepConj_elim_left fun ⟨hfut_ne, hfut_al, hfut_bnd⟩ => ?_)
      rw [ptsToU64_pair_dq (addrPtr + 8#64) dqAddr namePtr (BitVec.ofNat 64 nameBytes.length),
          show (addrPtr + 8#64) + 8#64 = addrPtr + 16#64 from BitVec.add_assoc addrPtr 8#64 8#64]
      prog_inline; intro ab hAb
      have hProg0 : prog.fns 0 = none := rfl
      have hProg1 : prog.fns 1 = none := rfl
      have hProg2 : prog.fns 2 = none := rfl
      have hProg3 : prog.fns 3 = none := rfl
      have hExtDir : ext.calls 0 1 (mkV4GprSpec 1 4 0 (dirGetPre (ab 0 + 48#64, namePtr)) (dirGetPost (ab 0 + 48#64, namePtr))) :=
        Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext0 0 1 _ (ab 0 + 48#64, namePtr))))
      have hExtDec : ∀ bufB bs1, ext.calls 1 2 (mkV4SretSpec 2 2 (decodePre (ab 0 + 48#64, bufB, bs1)) (decodePost (ab 0 + 48#64, bufB, bs1))) :=
        fun bufB bs1 => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext1 1 2 _ (ab 0 + 48#64, bufB, bs1)))
      have hExtFree : ∀ bufB capB, ext.calls 2 3 (mkV4GprSpec 3 3 0 (deallocPre (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS)) (deallocPost (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))) :=
        fun bufB capB => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext2 2 3 _ (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
      have hExtEq : ∀ pk, ext.calls 3 4 (mkV4GprSpec 4 2 1 (eqPre (ab 0 + 48#64, pk)) (eqPost (ab 0 + 48#64, pk))) :=
        fun pk => Arm64EnvCtx.withCallFam_self ext3 3 4 _ (ab 0 + 48#64, pk)
      revert hProg0 hProg1 hProg2 hProg3 hExtDir hExtDec hExtFree hExtEq
      generalize prog = progOp
      generalize ext = extOp
      intro hProg0 hProg1 hProg2 hProg3 hExtDir hExtDec hExtFree hExtEq
      clear hLinked prog ext hExt hExt3 hExt2 hExt1 hExt0 ext3 ext2 ext1 ext0 hcode hven hdropPl hro hctx hpl hext hintra
      have hab1_eq : (ab 0 + 96#64) + 24#64 = ab 1 := by
        rcases hAb with ⟨sp0, _, hab_eq⟩
        subst hab_eq
        change (sp0 + ProofLib.V4.L1.intToBv64 (-192) + 96#64) + 24#64 = sp0 + ProofLib.V4.L1.intToBv64 (-72)
        rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
      prog_alloca_split (ab 0) into [48, 48]
      refine entails_pure_2 fun hab0_bnd => ?_
      change (ab 0).toNat + 96 ≤ 2 ^ 64 at hab0_bnd
      rw [← sepConj_assoc]
      refine entails_pure_2 fun hab1_bnd => ?_
      change (ab 1).toNat + 8 ≤ 2 ^ 64 at hab1_bnd
      have hab48_48 : (ab 0 + 48#64).toNat + 48 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      have hab48_32 : (ab 0 + 48#64).toNat + 32 ≤ 2 ^ 64 := by omega
      rw [uninit_split48_b18_4_3 x8, uninit_split48_ab0 (ab 0), uninit_split8_7_1 (ab 1)]
      prog_steps_block
      prog_steps_block
      prog_materialize (x8 + 45#64); intro uSret3 huSret3
      prog_materialize (ab 0); intro u0_l hu0_l
      prog_materialize (ab 0 + 8#64); intro u8_l hu8_l
      prog_materialize (ab 0 + 32#64); intro u32_16 hu32_16
      prog_materialize (ab 1); intro uSpill7 huSp7
      prog_materialize (ab 1 + 7#64); intro uSpHi_l huSpHi_l
      have hu0_eq : ptsTo (ab 0) .full u0_l = ptsToU64 (ab 0) .full (word64OfBytesLE u0_l 0) := by
        unfold ptsToU64; rw [leBytes64_word64_exact hu0_l]
      have hu8_eq : ptsTo (ab 0 + 8#64) .full u8_l = ptsToU8 (ab 0 + 8#64) .full (u8_l.getD 0 0#8) := by
        unfold ptsToU8; rcases u8_l with _ | ⟨_, _ | _⟩ <;> simp_all
      have huSpHi_eq : ptsTo (ab 1 + 7#64) .full uSpHi_l = ptsToU8 (ab 1 + 7#64) .full (uSpHi_l.getD 0 0#8) := by
        unfold ptsToU8; rcases uSpHi_l with _ | ⟨_, _ | _⟩ <;> simp_all
      rw [hu0_eq, hu8_eq, huSpHi_eq]
      let u48_0 := word64OfBytesLE u0_l 0
      let u48_8 := u8_l.getD 0 0#8
      let uSpill_hi := uSpHi_l.getD 0 0#8
      let Fx8_def : SepProp :=
        ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 1 ∗ ptsToUninit (x8 + 9#64) 4 ∗
        ptsToUninit (x8 + 13#64) 2 ∗ ptsToUninit (x8 + 15#64) 1 ∗ ptsToUninit (x8 + 16#64) 8 ∗
        ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
        ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3
      let Fab0lo_def : SepProp :=
        ptsToU64 (ab 0) .full u48_0 ∗ ptsToU8 (ab 0 + 8#64) .full u48_8 ∗ ptsToUninit (ab 0 + 9#64) 7 ∗
        ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 1 ∗ ptsToUninit (ab 0 + 25#64) 7
      let Fab1_def : SepProp :=
        ptsTo (ab 1) .full uSpill7 ∗ ptsToU8 (ab 1 + 7#64) .full uSpill_hi
      let Fdir : SepProp :=
        ctx ∗ Hrest ∗ ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr) ∗
        ptsTo (addrPtr + 16#64) dqAddr (leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
        IdentityKeyAt keyPtr dqKey ik ∗
        Fx8_def ∗
        ptsToU64 x0 .full selfPtr ∗ ptsToU64 (x0 + 8#64) .full addrPtr ∗
        ptsToU64 (x0 + 16#64) .full keyPtr ∗ ptsToU8 (x0 + 24#64) .full 0#8 ∗
        ptsToU8 (x0 + 25#64) .full dir ∗ ptsToUninit (x0 + 26#64) 6 ∗ m.Block x0 32 ∗
        Fab0lo_def ∗ ptsTo (ab 0 + 32#64) .full u32_16 ∗ Fab1_def
      refine wpProgOps_call_ext_gpr0 (P := progOp) (ext := extOp) (nArgs := 4)
        (preFn := dirGetPre (ab 0 + 48#64, namePtr))
        (postFn := dirGetPost (ab 0 + 48#64, namePtr))
        (xs := [ab 0 + 48#64, selfPtr + 40#64, namePtr, BitVec.ofNat 64 nameBytes.length]) (F := Fdir)
        hProg0 hExtDir rfl rfl ?_ ?_
      · dsimp only [dirGetPre, Fdir, Fx8_def, Fab0lo_def, Fab1_def]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨rfl, rfl, rfl, rfl, hab48_48, hiddir_bnd, hnm_bnd, hvread, by omega, by omega⟩ Entails.rfl))
        have h1 : ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr) = ptsToU64 (addrPtr + 8#64) dqAddr namePtr := rfl
        have h2 : ptsTo (addrPtr + 16#64) dqAddr (leBytes64 (BitVec.ofNat 64 nameBytes.length)) = ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) := rfl
        rw [h1, h2]; sep_cancel
      · dsimp only [dirGetPost, Fdir]
        let Fbase_def : SepProp :=
          ctx ∗ Hrest ∗
          ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr) ∗
          ptsTo (addrPtr + 16#64) dqAddr (leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
          ptsTo namePtr dqAddr nameBytes ∗
          ptsToU64 x0 .full selfPtr ∗ ptsToU64 (x0 + 8#64) .full addrPtr ∗
          ptsToU8 (x0 + 25#64) .full dir ∗ ptsToUninit (x0 + 26#64) 6 ∗ m.Block x0 32 ∗
          DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 dqPeers chPeers ∗
          ptsTo (pl.atomAddr identitiesDirAtom.id) .discarded identitiesDirBytes ∗
          openatCap ∗ fsTreeOwn dqFs tree
        have hPostClose : ∀ res : Option Bool,
            res = (evalPeerIdentity tree.entries chPeers nameBytes).map (fun peerOpt => match peerOpt with | none => true | some known => known == ik) →
            (PollReadyBoolResultOwn m.Block x8 res ∗ ptsTo (x0 + 24#64) .full [1#8] ∗
              ptsToU64 (x0 + 16#64) .full keyPtr ∗ IdentityKeyAt keyPtr dqKey ik ∗
              m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗ Fbase_def) ⊢ postFn x8 [x0] := by
          intro res hres
          dsimp only [postFn, BoxedFuture32TrustOwn, Fbase_def, ptsToU8]
          rw [← hres]
          refine Entails.trans ?_ (sepExists_intro _ (physAvail - DIR_GET_PHYS))
          refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - DIR_GET_SLOTS))
          refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
          have haddr_c : (ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr) ∗
              ptsTo (addrPtr + 16#64) dqAddr (leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
              ptsTo namePtr dqAddr nameBytes ∗ Hrest) ⊢ CliAddressRef m.Block addrPtr dqAddr nameBytes devId := by
            refine Entails.trans ?_ hclose
            rw [ptsToU64_pair_dq (addrPtr + 8#64) dqAddr namePtr (BitVec.ofNat 64 nameBytes.length),
                show (addrPtr + 8#64) + 8#64 = addrPtr + 16#64 from BitVec.add_assoc addrPtr 8#64 8#64]
            have h1 : ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr) = ptsToU64 (addrPtr + 8#64) dqAddr namePtr := rfl
            have h2 : ptsTo (addrPtr + 16#64) dqAddr (leBytes64 (BitVec.ofNat 64 nameBytes.length)) = ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) := rfl
            rw [h1, h2]; sep_cancel
          sep_rw [haddr_c]
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl)))
          sep_cancel
        let Ftail_def : SepProp :=
          Fx8_def ∗ Fab0lo_def ∗ Fab1_def ∗
          ptsToU64 (x0 + 16#64) .full keyPtr ∗ ptsToU8 (x0 + 24#64) .full 0#8 ∗
          IdentityKeyAt keyPtr dqKey ik ∗ Fbase_def
        refine Entails.trans (by dsimp only [Ftail_def, Fbase_def]; sep_perm :
          _ ⊢ ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (ab 0 + 48#64) .full
                (dirGetOpt tree.entries identitiesDirBytes chPeers nameBytes) ∗
              ptsTo (ab 0 + 32#64) .full u32_16 ∗
              m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗ Ftail_def) ?_
        generalize hFtail_eq : Ftail_def = Ftail
        have hFtail_unpack : Ftail = (Fx8_def ∗ Fab0lo_def ∗ Fab1_def ∗
            ptsToU64 (x0 + 16#64) .full keyPtr ∗ ptsToU8 (x0 + 24#64) .full 0#8 ∗
            IdentityKeyAt keyPtr dqKey ik ∗ Fbase_def) := hFtail_eq.symm
        cases hget : dirGetOpt tree.entries identitiesDirBytes chPeers nameBytes with
        | none =>
          have heval : (evalPeerIdentity tree.entries chPeers nameBytes).map (fun peerOpt => match peerOpt with | none => true | some known => known == ik) = none := by
            rw [evalPeerIdentity_eq, hget]; rfl
          dsimp only [ResultNeg2AnyErrOwn]
          sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 48#64) hab48_48]
          simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
          refine sepExists_elim fun w0 => sepExists_elim fun bsTail => sepExists_elim fun Hspe => ?_
          refine pure_sepConj_elim_left fun ⟨hw0_ne, htail_len, hrec_spe⟩ => ?_
          rw [show (ab 0 + 48#64) + 8#64 = ab 0 + 56#64 from BitVec.add_assoc (ab 0) 48#64 8#64,
              StoresSessionPreKey2.ptsTo_split40 (ab 0 + 56#64) htail_len,
              show (ab 0 + 56#64) + 8#64 = ab 0 + 64#64 from BitVec.add_assoc (ab 0) 56#64 8#64,
              show (ab 0 + 56#64) + 16#64 = ab 0 + 72#64 from BitVec.add_assoc (ab 0) 56#64 16#64,
              show (ab 0 + 56#64) + 24#64 = ab 0 + 80#64 from BitVec.add_assoc (ab 0) 56#64 24#64]
          prog_steps_block
          have hw0_br : (w0 + 2#64 != 0#64) = true := by
            by_contra h; exact cmn_neg2_ne hw0_ne (by simpa [bne] using h)
          rw [hw0_br]; simp only [↓reduceIte]
          prog_steps_block
          dsimp only [Val.encodeLE, Val.asInt]
          have h128_eq : leBytes128 (word128OfBytesLE (bsTail.drop 24) 0) = bsTail.drop 24 :=
            leBytes128_word128_exact (by simp [htail_len])
          rw [h128_eq]
          have hhi : (ptsToU64 (ab 0 + 48#64) .full w0 ∗
              ptsToU64 (ab 0 + 56#64) .full (word64OfBytesLE bsTail 0) ∗
              ptsToU64 (ab 0 + 64#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
              ptsToU64 (ab 0 + 72#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
              ptsToU128 (ab 0 + 80#64) .full (word128OfBytesLE (bsTail.drop 24) 0)) ⊢
              |==> ptsToUninit (ab 0 + 48#64) 48 := by
            have h := bupd_reclaim_u64_tail40 (ab 0 + 48#64) w0 bsTail htail_len
            rw [show (ab 0 + 48#64) + 8#64 = ab 0 + 56#64 from BitVec.add_assoc (ab 0) 48#64 8#64,
                show (ab 0 + 48#64) + 16#64 = ab 0 + 64#64 from BitVec.add_assoc (ab 0) 48#64 16#64,
                show (ab 0 + 48#64) + 24#64 = ab 0 + 72#64 from BitVec.add_assoc (ab 0) 48#64 24#64,
                show (ab 0 + 48#64) + 32#64 = ab 0 + 80#64 from BitVec.add_assoc (ab 0) 48#64 32#64] at h
            exact h
          rw [hFtail_unpack]; dsimp only [Fx8_def, Fab0lo_def, Fab1_def]
          refine Entails.trans ?_ (isTrusted_b13_err (ctx := ctx) (m := m) progOp extOp ab x0 x8 w0
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (word64OfBytesLE bsTail 0))) bsTail Hspe
            u48_0 u48_8 (ptsToUninit (ab 0 + 9#64) 7) (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 1)
            (ptsToUninit (ab 0 + 25#64) 7) _ _ uSpill7 uSpill_hi uSret3 (postFn x8 [x0])
            hab1_eq hab0_bnd hab1_bnd hsret htail_len (truncate8_mov32 _) huSp7 huSret3 hrec_spe
            hhi rfl rfl rfl (hPostClose none heval.symm))
          sep_cancel
        | some bs =>
          dsimp only [ResultNeg2AnyErrOwn]
          have hlen_fc : bs.length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
          simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
          refine sepExists_elim fun pad16 => pure_sepConj_elim_left fun ⟨_, _, hpad16⟩ => ?_
          rw [show (ab 0 + 48#64) + BitVec.ofNat 64 (8 + 24) = ab 0 + 80#64 from BitVec.add_assoc (ab 0) 48#64 32#64,
              show (ab 0 + 48#64) + 8#64 = ab 0 + 56#64 from BitVec.add_assoc (ab 0) 48#64 8#64]
          unfold RustVecU8Own
          simp only [sepConj_assoc, AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_left]
          refine sepExists_elim fun capB => sepExists_elim fun bufB => ?_
          refine entails_pure_2 fun ⟨_, hleB, h63B, hneB, hbufB⟩ => ?_
          rw [show (ab 0 + 56#64) + 8#64 = ab 0 + 64#64 from BitVec.add_assoc (ab 0) 56#64 8#64,
              show (ab 0 + 56#64) + 16#64 = ab 0 + 72#64 from BitVec.add_assoc (ab 0) 56#64 16#64]
          have hhi_vec : (ptsToU64 (ab 0 + 48#64) .full resultOkNeg2Word ∗
              ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 capB) ∗
              ptsToU64 (ab 0 + 64#64) .full bufB ∗
              ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsTo (ab 0 + 80#64) .full pad16) ⊢ |==> ptsToUninit (ab 0 + 48#64) 48 := by
            have h := bupd_reclaim_u64x4_pad16 (ab 0 + 48#64) resultOkNeg2Word (BitVec.ofNat 64 capB)
              bufB (BitVec.ofNat 64 bs.length) pad16 hpad16
            rw [show (ab 0 + 48#64) + 8#64 = ab 0 + 56#64 from BitVec.add_assoc (ab 0) 48#64 8#64,
                show (ab 0 + 48#64) + 16#64 = ab 0 + 64#64 from BitVec.add_assoc (ab 0) 48#64 16#64,
                show (ab 0 + 48#64) + 24#64 = ab 0 + 72#64 from BitVec.add_assoc (ab 0) 48#64 24#64,
                show (ab 0 + 48#64) + 32#64 = ab 0 + 80#64 from BitVec.add_assoc (ab 0) 48#64 32#64] at h
            exact h
          dsimp only [resultOkNeg2Word] at hhi_vec ⊢
          prog_steps_block
          simp only [show (18446744073709551614#64 + 2#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          cases bs with
          | nil =>
            have heval : (evalPeerIdentity tree.entries chPeers nameBytes).map (fun peerOpt => match peerOpt with | none => true | some known => known == ik) = some true := by
              rw [evalPeerIdentity_eq, hget]; rfl
            simp only [List.length_nil] at hleB hlen_fc hbufB hhi_vec ⊢
            simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
            prog_steps_block
            rename_i v1 hv1 v2 hv2
            cases v1 with
            | int w1 p7 =>
              cases hv1
              cases v2 with
              | int w2 p8 =>
                cases hv2
                by_cases hc0 : capB = 0
                · subst hc0
                  simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
                  rw [hFtail_unpack]; dsimp only [Fx8_def, Fab0lo_def, Fab1_def]
                  refine Entails.trans ?_ (isTrusted_b9_none (ctx := ctx) (m := m) progOp extOp ab x0 x8 bufB 0#64 p7 p8
                    u48_0 u48_8 u32_16 _ _ uSpill7 uSpill_hi uSret3 (postFn x8 [x0])
                    hab1_eq hab0_bnd hab1_bnd hsret hu32_16 huSp7 huSret3 hhi_vec (hPostClose (some true) heval.symm))
                  sep_cancel
                · simp only [hc0, ↓reduceIte]
                  have hcap_ne : (BitVec.ofNat 64 capB == 0#64) = false :=
                    Bool.eq_false_iff.mpr fun h => hc0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp h)
                  rw [hcap_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
                  prog_steps_block
                  have hbuf_uninit := bupd_reclaim_vec_buf bufB [] capB hleB h63B
                  refine wpProgOps_call_ext_gpr0_bupd (P := progOp) (ext := extOp) (nArgs := 3)
                    (preFn := deallocPre (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
                    (postFn := deallocPost (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
                    (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
                    (F := ptsToU64 (ab 0 + 48#64) .full 18446744073709551614#64 ∗
                      ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 capB) ∗
                      ptsToU64 (ab 0 + 64#64) .full bufB ∗ ptsToU64 (ab 0 + 72#64) .full 0#64 ∗
                      ptsTo (ab 0 + 80#64) .full pad16 ∗ ptsTo (ab 0 + 32#64) .full u32_16 ∗ Ftail)
                    hProg2 (hExtFree bufB capB)
                    rfl rfl ?_ ?_
                  · dsimp only [deallocPre]
                    refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl)))
                    refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufB .full [] ∗ ptsToUninit (bufB + BitVec.ofNat 64 0) (capB - 0)) ∗ _) ?_
                    refine Entails.trans (sepConj_mono_left _ hbuf_uninit) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_cancel)))
                  · dsimp only [deallocPost, wpOps, wpTerm, envGetList, envGet]
                    rw [hFtail_unpack]; dsimp only [Fx8_def, Fab0lo_def, Fab1_def]
                    refine Entails.trans ?_ (isTrusted_b9_none (ctx := ctx) (m := m) progOp extOp ab x0 x8 bufB 0#64 p7 p8
                      u48_0 u48_8 u32_16 _ _ uSpill7 uSpill_hi uSret3 (postFn x8 [x0])
                      hab1_eq hab0_bnd hab1_bnd hsret hu32_16 huSp7 huSret3 hhi_vec (hPostClose (some true) heval.symm))
                    sep_cancel
              | _ => cases hv2
            | _ => cases hv1
          | cons b0 bs' =>
            set bs1 := b0 :: bs' with hbs1_def
            have hbs1_ne : bs1.length ≠ 0 := by simp [bs1]
            have hcap_ne0 : capB ≠ 0 := by omega
            simp only [hcap_ne0, ↓reduceIte]
            have hlen_ne : (BitVec.ofNat 64 bs1.length == 0#64) = false :=
              Bool.eq_false_iff.mpr fun h => hbs1_ne ((ofNat64_eq_zero_iff (n := bs1.length) (by omega)).mp h)
            rw [hlen_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            let Fdec : SepProp :=
              ptsToUninit (bufB + BitVec.ofNat 64 bs1.length) (capB - bs1.length) ∗ m.Block bufB capB ∗
              ptsTo (ab 0 + 32#64) .full u32_16 ∗
              m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗ Ftail
            refine wpProgOps_call_ext_sret_bupd (P := progOp) (ext := extOp) (nArgs := 2)
              (preFn := decodePre (ab 0 + 48#64, bufB, bs1))
              (postFn := decodePost (ab 0 + 48#64, bufB, bs1))
              (sretPtr := ab 0 + 48#64) (xs := [bufB, BitVec.ofNat 64 bs1.length]) (F := Fdec)
              hProg1 (hExtDec bufB bs1)
              rfl rfl ?_ ?_
            · dsimp only [decodePre, Fdec]
              refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, by omega, hab48_48, by omega⟩ Entails.rfl)))
              refine Entails.trans (by dsimp only [Fdec]; sep_perm : _ ⊢ (ptsToU64 (ab 0 + 48#64) .full 18446744073709551614#64 ∗
                ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 (ab 0 + 64#64) .full bufB ∗
                ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 bs1.length) ∗ ptsTo (ab 0 + 80#64) .full pad16) ∗
                (ptsTo bufB .full bs1 ∗ Fdec)) ?_
              refine Entails.trans (sepConj_mono_left _ hhi_vec) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by dsimp only [Fdec]; sep_cancel)))
            · dsimp only [decodePost, Fdec]
              have hcap_ne : (BitVec.ofNat 64 capB == 0#64) = false :=
                Bool.eq_false_iff.mpr fun h => hcap_ne0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp h)
              have hbuf_uninit := bupd_reclaim_vec_buf bufB bs1 capB hleB h63B
              cases hdec : decodeIdentityKey bs1 with
              | error e =>
                have heval : (evalPeerIdentity tree.entries chPeers nameBytes).map (fun peerOpt => match peerOpt with | none => true | some known => known == ik) = none := by
                  rw [evalPeerIdentity_eq, hget]
                  change Option.map _ ((decodeIdentityKey (b0 :: bs')).toOption.map some) = none
                  rw [hbs1_def] at hdec; rw [hdec]; rfl
                dsimp only [ResultNeg2Own]
                sep_rw [speOwn_to_any (block := m.Block) (err := e)]
                sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 48#64) hab48_48]
                rw [AtomSep.sepConj_comm (ptsTo bufB .full bs1)]
                simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
                refine sepExists_elim fun w0 => sepExists_elim fun bsTail => sepExists_elim fun Hspe => ?_
                refine pure_sepConj_elim_left fun ⟨hw0_ne, htail_len, hrec_spe⟩ => ?_
                rw [show (ab 0 + 48#64) + 8#64 = ab 0 + 56#64 from BitVec.add_assoc (ab 0) 48#64 8#64,
                    StoresSessionPreKey2.ptsTo_split40 (ab 0 + 56#64) htail_len,
                    show (ab 0 + 56#64) + 8#64 = ab 0 + 64#64 from BitVec.add_assoc (ab 0) 56#64 8#64,
                    show (ab 0 + 56#64) + 16#64 = ab 0 + 72#64 from BitVec.add_assoc (ab 0) 56#64 16#64,
                    show (ab 0 + 56#64) + 24#64 = ab 0 + 80#64 from BitVec.add_assoc (ab 0) 56#64 24#64]
                prog_steps_block
                have hw0_br : (w0 + 2#64 != 0#64) = true := by
                  by_contra h; exact cmn_neg2_ne hw0_ne (by simpa [bne] using h)
                rw [hw0_br]; simp only [↓reduceIte]
                prog_steps_block
                dsimp only [Val.encodeLE, Val.asInt]
                have h128_eq : leBytes128 (word128OfBytesLE (bsTail.drop 24) 0) = bsTail.drop 24 :=
                  leBytes128_word128_exact (by simp [htail_len])
                rw [h128_eq]
                have hcap_ne' : (BitVec.ofNat 64 capB != 0#64) = true := by
                  simp [bne, hcap_ne]
                rw [hcap_ne']; simp only [↓reduceIte]
                prog_steps_block
                have hhi_err : (ptsToU64 (ab 0 + 48#64) .full w0 ∗
                    ptsToU64 (ab 0 + 56#64) .full (word64OfBytesLE bsTail 0) ∗
                    ptsToU64 (ab 0 + 64#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
                    ptsToU64 (ab 0 + 72#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
                    ptsToU128 (ab 0 + 80#64) .full (word128OfBytesLE (bsTail.drop 24) 0)) ⊢
                    |==> ptsToUninit (ab 0 + 48#64) 48 := by
                  have h := bupd_reclaim_u64_tail40 (ab 0 + 48#64) w0 bsTail htail_len
                  rw [show (ab 0 + 48#64) + 8#64 = ab 0 + 56#64 from BitVec.add_assoc (ab 0) 48#64 8#64,
                      show (ab 0 + 48#64) + 16#64 = ab 0 + 64#64 from BitVec.add_assoc (ab 0) 48#64 16#64,
                      show (ab 0 + 48#64) + 24#64 = ab 0 + 72#64 from BitVec.add_assoc (ab 0) 48#64 24#64,
                      show (ab 0 + 48#64) + 32#64 = ab 0 + 80#64 from BitVec.add_assoc (ab 0) 48#64 32#64] at h
                  exact h
                refine wpProgOps_call_ext_gpr0_bupd (P := progOp) (ext := extOp) (nArgs := 3)
                  (preFn := deallocPre (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
                  (postFn := deallocPost (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
                  (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
                  (F := Hspe ∗ ptsTo (ab 0 + 32#64) .full (bsTail.drop 24) ∗
                    ptsToU64 (ab 0 + 48#64) .full w0 ∗
                    ptsToU64 (ab 0 + 56#64) .full (word64OfBytesLE bsTail 0) ∗
                    ptsToU64 (ab 0 + 64#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
                    ptsToU64 (ab 0 + 72#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
                    ptsToU128 (ab 0 + 80#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗ Ftail)
                  hProg2 (hExtFree bufB capB)
                  rfl rfl ?_ ?_
                · dsimp only [deallocPre]
                  refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl)))
                  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufB .full bs1 ∗ ptsToUninit (bufB + BitVec.ofNat 64 bs1.length) (capB - bs1.length)) ∗ _) ?_
                  refine Entails.trans (sepConj_mono_left _ hbuf_uninit) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_cancel)))
                · dsimp only [deallocPost, wpOps, wpTerm, envGetList, envGet]
                  rw [hFtail_unpack]; dsimp only [Fx8_def, Fab0lo_def, Fab1_def]
                  refine Entails.trans ?_ (isTrusted_b9_err (ctx := ctx) (m := m) progOp extOp ab x0 x8 bufB w0
                    (word64OfBytesLE bsTail 0) bsTail Hspe u48_0 u48_8 _ _ uSpill7 uSpill_hi uSret3 (postFn x8 [x0])
                    hab1_eq hab0_bnd hab1_bnd hsret hw0_ne htail_len rfl huSp7 huSret3 hrec_spe hhi_err (hPostClose none heval.symm))
                  sep_cancel
              | ok known =>
                have heval : (evalPeerIdentity tree.entries chPeers nameBytes).map (fun peerOpt => match peerOpt with | none => true | some known => known == ik) = some (known == ik) := by
                  rw [evalPeerIdentity_eq, hget]
                  change Option.map _ ((decodeIdentityKey (b0 :: bs')).toOption.map some) = some (known == ik)
                  rw [hbs1_def] at hdec; rw [hdec]; rfl
                dsimp only [ResultNeg2Own]
                rw [AtomSep.sepConj_comm (ptsTo bufB .full bs1)]
                simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
                refine sepExists_elim fun pad8 => pure_sepConj_elim_left fun ⟨_, _, hpad8⟩ => ?_
                rw [show (ab 0 + 48#64) + BitVec.ofNat 64 (8 + 32) = ab 0 + 88#64 from BitVec.add_assoc (ab 0) 48#64 40#64,
                    show (ab 0 + 48#64) + 8#64 = ab 0 + 56#64 from BitVec.add_assoc (ab 0) 48#64 8#64]
                unfold IdentityKeyAt PublicKeyAt
                simp only [sepConj_assoc]
                refine entails_pure_2 fun _ => ?_
                set pkBs := known.publicKey.bytes.toList with hpk_def
                have hpk_len : pkBs.length = 32 := by simp [pkBs]
                rw [ptsTo_split32_pk (ab 0 + 56#64) hpk_len,
                    show (ab 0 + 56#64) + 4#64 = ab 0 + 60#64 from BitVec.add_assoc (ab 0) 56#64 4#64,
                    show (ab 0 + 56#64) + 6#64 = ab 0 + 62#64 from BitVec.add_assoc (ab 0) 56#64 6#64,
                    show (ab 0 + 56#64) + 7#64 = ab 0 + 63#64 from BitVec.add_assoc (ab 0) 56#64 7#64,
                    show (ab 0 + 56#64) + 15#64 = ab 0 + 71#64 from BitVec.add_assoc (ab 0) 56#64 15#64,
                    show (ab 0 + 56#64) + 23#64 = ab 0 + 79#64 from BitVec.add_assoc (ab 0) 56#64 23#64,
                    show (ab 0 + 56#64) + 31#64 = ab 0 + 87#64 from BitVec.add_assoc (ab 0) 56#64 31#64,
                    ptsTo_split16_8_1_7 (ab 0 + 32#64) hu32_16,
                    show (ab 0 + 32#64) + 8#64 = ab 0 + 40#64 from BitVec.add_assoc (ab 0) 32#64 8#64,
                    show (ab 0 + 32#64) + 9#64 = ab 0 + 41#64 from BitVec.add_assoc (ab 0) 32#64 9#64]
                dsimp only [resultOkNeg2Word]
                prog_steps_block
                simp only [show (18446744073709551614#64 + 2#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
                prog_steps_block
                dsimp only [Val.encodeLE, Val.asInt]
                simp only [↓reduceDIte]
                have hcap_ne' : (BitVec.ofNat 64 capB != 0#64) = true := by
                  simp [bne, hcap_ne]
                rw [hcap_ne']; simp only [↓reduceIte]
                prog_steps_block
                have hold48_join : (ptsToU64 (ab 0 + 48#64) .full resultOkNeg2Word ∗
                    ptsToU32 (ab 0 + 56#64) .full (word32OfBytesLE (readSlice pkBs 0 4) 0) ∗
                    ptsToU16 (ab 0 + 60#64) .full (word16OfBytesLE (readSlice pkBs 4 2) 0) ∗
                    ptsToU8 (ab 0 + 62#64) .full ((readSlice pkBs 6 1).getD 0 0#8) ∗
                    ptsToU64 (ab 0 + 63#64) .full (word64OfBytesLE (readSlice pkBs 7 8) 0) ∗
                    ptsToU64 (ab 0 + 71#64) .full (word64OfBytesLE (readSlice pkBs 15 8) 0) ∗
                    ptsToU64 (ab 0 + 79#64) .full (word64OfBytesLE (readSlice pkBs 23 8) 0) ∗
                    ptsToU8 (ab 0 + 87#64) .full ((readSlice pkBs 31 1).getD 0 0#8) ∗
                    ptsTo (ab 0 + 88#64) .full pad8) ⊢
                    ptsTo (ab 0 + 48#64) .full (leBytes64 resultOkNeg2Word ++ pkBs ++ pad8) := by
                  have hpk_re := (ptsTo_split32_pk (ab 0 + 56#64) hpk_len).symm
                  rw [show (ab 0 + 56#64) + 4#64 = ab 0 + 60#64 from BitVec.add_assoc (ab 0) 56#64 4#64,
                      show (ab 0 + 56#64) + 6#64 = ab 0 + 62#64 from BitVec.add_assoc (ab 0) 56#64 6#64,
                      show (ab 0 + 56#64) + 7#64 = ab 0 + 63#64 from BitVec.add_assoc (ab 0) 56#64 7#64,
                      show (ab 0 + 56#64) + 15#64 = ab 0 + 71#64 from BitVec.add_assoc (ab 0) 56#64 15#64,
                      show (ab 0 + 56#64) + 23#64 = ab 0 + 79#64 from BitVec.add_assoc (ab 0) 56#64 23#64,
                      show (ab 0 + 56#64) + 31#64 = ab 0 + 87#64 from BitVec.add_assoc (ab 0) 56#64 31#64] at hpk_re
                  have h40 := ptsTo_append (addr := ab 0 + 56#64) (dq := .full) (bs1 := pkBs) (bs2 := pad8) (by omega)
                  rw [hpk_len, show (ab 0 + 56#64) + BitVec.ofNat 64 32 = ab 0 + 88#64 from BitVec.add_assoc (ab 0) 56#64 32#64] at h40
                  have h48 := ptsTo_append (addr := ab 0 + 48#64) (dq := .full) (bs1 := leBytes64 resultOkNeg2Word) (bs2 := pkBs ++ pad8) (by simp [hpk_len, hpad8])
                  rw [show (leBytes64 resultOkNeg2Word).length = 8 from rfl,
                      show (ab 0 + 48#64) + BitVec.ofNat 64 8 = ab 0 + 56#64 from BitVec.add_assoc (ab 0) 48#64 8#64] at h48
                  rw [List.append_assoc, h48, h40, ← hpk_re]; unfold ptsToU64; sep_cancel
                let old48 := leBytes64 18446744073709551614#64 ++ pkBs ++ pad8
                have hold48_len : old48.length = 48 := by simp [old48, hpk_len, hpad8]
                dsimp only [resultOkNeg2Word] at hold48_join
                sep_rw [hold48_join]
                refine wpProgOps_call_ext_gpr0_bupd (P := progOp) (ext := extOp) (nArgs := 3)
                  (preFn := deallocPre (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
                  (postFn := deallocPost (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
                  (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
                  (F := ptsTo (ab 0 + 48#64) .full old48 ∗
                    ptsTo (ab 0 + 32#64) .full (leBytes64 (word64OfBytesLE (readSlice pkBs 23 8) 0)) ∗
                    ptsTo (ab 0 + 40#64) .full [(readSlice pkBs 31 1).getD 0 0#8] ∗
                    ptsTo (ab 0 + 41#64) .full (u32_16.drop 9) ∗ Ftail)
                  hProg2 (hExtFree bufB capB)
                  rfl rfl ?_ ?_
                · dsimp only [deallocPre]
                  refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl)))
                  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufB .full bs1 ∗ ptsToUninit (bufB + BitVec.ofNat 64 bs1.length) (capB - bs1.length)) ∗ _) ?_
                  refine Entails.trans (sepConj_mono_left _ hbuf_uninit) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_cancel)))
                · dsimp only [deallocPost, wpOps, wpTerm, envGetList, envGet]
                  rw [hFtail_unpack]; dsimp only [Fx8_def, Fab0lo_def, Fab1_def]
                  have h32u : ptsTo (ab 0 + 32#64) .full (leBytes64 (word64OfBytesLE (readSlice pkBs 23 8) 0)) =
                      ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE (readSlice pkBs 23 8) 0) := rfl
                  have h40u : ptsTo (ab 0 + 40#64) .full [(readSlice pkBs 31 1).getD 0 0#8] =
                      ptsToU8 (ab 0 + 40#64) .full ((readSlice pkBs 31 1).getD 0 0#8) := rfl
                  rw [h32u, h40u]
                  refine Entails.trans ?_ (isTrusted_b9_some (ctx := ctx) (m := m) progOp extOp ab x0 x8 keyPtr bufB dqKey known ik
                    eqPre eqPost hProg3 (hExtEq known.publicKey)
                    rfl (fun _ => rfl) u48_0 u48_8 (u32_16.drop 9) old48
                    (m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗ Fbase_def)
                    uSpill7 uSpill_hi uSret3 (postFn x8 [x0])
                    hab1_eq hab0_bnd hab1_bnd hab48_32 hsret (by simp [hu32_16]) hold48_len huSp7 huSret3
                    (hPostClose (some (known == ik)) heval.symm))
                  sep_cancel
  exact hRes

end LibsignalBinary.Proofs.Cli.StoresIdentity3
