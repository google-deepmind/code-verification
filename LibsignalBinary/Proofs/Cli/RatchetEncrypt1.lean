/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout

/-!
# Ratchet Shared `RelocHead` & `blr` Call Helpers (`Cli.RatchetEncrypt1`)

Shared head-word-preserving byte relocation (`RelocHead` / `RelocAt`) and indirect `blr`
`AbiCallOk` framing helpers for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

open AtomSep (AbiCallOk AbiSpec CalleeSavedPreserved Dfrac Entails MachineRegs Reaches Reaches_ptsTo_va_bound SepPersistent SepProp StackBelow emp emp_sepConj pers_dup ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsTo_append pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepExists_mono sepExists_sepConj_left sepExists_sepConj_right sepImp sepImp_intro sepImp_mp)

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt1

open Arm64
open Arm64.Process (ProcessOutcome)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  PublicKey PrivateKey KeyPair IdentityKey ChainKey SignalMessage OutgoingTripleRatchet
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage KyberPayload)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord isSpeCopyTag isSpeStringTag
  SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  RustBoxSliceOwn OptBoxSliceOwn RustVecU8Own
  PublicKeyAt PrivateKeyAt IdentityKeyAt KeyPairAt ChainKeyAt
  ProtoSessionData SessionStructureOwn SignalMessageOwn OutgoingTripleRatchetOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  OptPreKeyIdAt OptKyberPayloadOwn PreKeySignalMessageOwn
  CiphertextMessageVal CiphertextMessageOwn
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  RelocAt pure_eq_emp ofNat64_toNat
  reloc_ptsTo reloc_pure reloc_frame_r reloc_exists reloc_pair reloc_congr
  reloc_vecU8
)

/-! ## 1. Byte/Word Splitting, `USER_VA_LIMIT`, `SavedRegs96`, & `blr` Call Framing -/

theorem leBytes64_word64_exact {xs : List (BitVec 8)} (h : xs.length = 8) :
    leBytes64 (word64OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem leBytes128_word128_exact {xs : List (BitVec 8)} (h : xs.length = 16) :
    leBytes128 (word128OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem split_ptsTo_word64 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 8 + n) (hbnd : 8 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsTo (p + 8#64) .full (bs.drop 8)) := by
  have hbs : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
  have hw : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 8) (bs2 := bs.drop 8)
    (by simp [hlen]; omega)
  unfold ptsToU64; rw [← hbs, show (bs.take 8).length = 8 by simp [hlen], ← hw] at happ
  exact happ

theorem split_ptsTo_word128 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 16 + n) (hbnd : 16 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) := by
  have hbs : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
  have hw : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 16) (bs2 := bs.drop 16)
    (by simp [hlen]; omega)
  unfold ptsToU128; rw [← hbs, show (bs.take 16).length = 16 by simp [hlen], ← hw] at happ
  exact happ

theorem reaches_materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = len → Reaches onExit pc (ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc P post :=
  AtomSep.Reaches.mono_pre hperm (AtomSep.Reaches.materialize_uninit addr len hk)

theorem reaches_ptsTo_lt_pow64 {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo ptr dq bs ∗ R)
    (hk : ptr.toNat + bs.length < 2 ^ 64 → Reaches onExit pc (ptsTo ptr dq bs ∗ R) post) :
    Reaches onExit pc P post := by
  by_cases hnil : bs = []
  · exact AtomSep.Reaches.mono_pre hperm (hk (by subst hnil; simp only [List.length_nil, Nat.add_zero]; exact ptr.isLt))
  · exact AtomSep.Reaches.mono_pre hperm (Reaches_ptsTo_va_bound hnil fun hva =>
      hk (by change ptr.toNat + bs.length ≤ 2 ^ 48 at hva; omega))

/-- Saved `x19..x30` callee-saved register area (`96 = 0x60` B) at `fpBase` (`= rb0.sp - 0x60`). -/
@[expose] def SavedRegs96 (fpBase : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo fpBase .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (fpBase + 0x10#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (fpBase + 0x20#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (fpBase + 0x30#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (fpBase + 0x40#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (fpBase + 0x50#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

theorem reaches_of_abiCallOk_frame {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx F P : SepProp} {spec : AbiSpec} {rb0 rb : MachineRegs} {cap : Nat}
    {Q : MachineRegs → SepProp}
    (hok : AbiCallOk onExit entry ctx spec)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_eq : rb.sp = rb0.sp) (hx30_eq : rb.x30 = rb0.x30)
    (hcs0 : CalleeSavedPreserved rb0 rb)
    (hneed : spec.stackNeed ≤ cap)
    (hpre : P ⊢ spec.pre rb ∗ F)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' → spec.post rb rb' ∗ F ⊢ Q rb') :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗ P)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ Q rb') := by
  have hf := (AtomSep.AbiCallOk.frame F hok) rb cap hsp hneed
  dsimp only [AtomSep.AbiSpec.frame] at hf
  rw [hsp_eq, hx30_eq] at hf
  refine AtomSep.Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre))) ?_
  refine AtomSep.Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' => ?_)) hf
  refine pure_sepConj_elim_left fun hcs =>
    pure_sepConj_intro_left (AtomSep.CalleeSavedPreserved.trans hcs0 hcs) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (hpost rb' hcs))

/-- Sequence an indirect `blr` call whose target PC is already `entry` and return address `rb.x30 = nextPc`. -/
theorem reaches_blr_call {onExit : ProcessOutcome → Prop} {entry nextPc : BitVec 64}
    {ctx P Frame : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    {rb : MachineRegs} {cap : Nat} {post : BitVec 64 → SepProp}
    (hok : AbiCallOk onExit entry ctx spec)
    (hsp : rb.sp.toNat % 16 = 0) (hx30 : rb.x30 = nextPc) (hneed : spec.stackNeed ≤ cap)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ Frame) post) :
    Reaches onExit entry P post := by
  have hf := (AtomSep.AbiCallOk.frame Frame hok) rb cap hsp hneed
  dsimp only [AtomSep.AbiSpec.frame] at hf; rw [hx30] at hf
  have hdup : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ Frame) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (spec.pre rb ∗ Frame)) ∗ ctx := by
    refine AtomSep.Entails.trans (sepConj_mono_left _ (AtomSep.Entails.of_eq (pers_dup ctx))) ?_; sep_perm
  refine AtomSep.Reaches.mono_pre (AtomSep.Entails.trans hpre hdup) (AtomSep.Reaches.bind (AtomSep.Reaches.frame ctx hf) fun pc' => ?_)
  have hp : ((⌜pc' = nextPc⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp cap ∗ (spec.post rb rb' ∗ Frame)) ∗ ctx) ⊢
      ⌜pc' = nextPc⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ Frame) := by
    rw [sepConj_assoc, sepExists_sepConj_left]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_); sep_perm
  refine AtomSep.Reaches.mono_pre hp ?_
  refine AtomSep.Reaches.pure_left fun hpc => ?_; subst hpc
  exact AtomSep.Reaches.exists_left fun rb' => AtomSep.Reaches.pure_left fun hcs => hcont rb' hcs

/-! ## 2. `RelocAt` & `RelocHead` Instances for `Ratchet` Envelopes -/

theorem reloc_ptsTo_len (dq : Dfrac) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    RelocAt (fun p => ptsTo p dq bs) dq n :=
  h ▸ reloc_ptsTo dq bs

theorem reloc_u8 (dq : Dfrac) (v : BitVec 8) : RelocAt (fun p => ptsToU8 p dq v) dq 1 :=
  reloc_ptsTo dq [v]

theorem reloc_u32 (dq : Dfrac) (v : BitVec 32) : RelocAt (fun p => ptsToU32 p dq v) dq 4 :=
  reloc_ptsTo dq (leBytes32 v)

theorem reloc_u64 (dq : Dfrac) (v : BitVec 64) : RelocAt (fun p => ptsToU64 p dq v) dq 8 :=
  reloc_ptsTo dq (leBytes64 v)

theorem reloc_boxSlice (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs : List (BitVec 8)) :
    RelocAt (fun p => RustBoxSliceOwn block p dq bs) dq 16 := by
  dsimp only [RustBoxSliceOwn]; refine reloc_exists fun bufPtr => ?_
  let Rest : SepProp :=
    ⌜bs.length < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      if bs.length = 0 then emp else ptsTo bufPtr dq bs ∗ if dq = .full then block bufPtr bs.length else emp
  have heq : ∀ p : BitVec 64,
      (⌜p.toNat + 16 ≤ 2 ^ 64⌝ ∗ ((ptsToU64 p dq bufPtr ∗ ptsToU64 (p + 8#64) dq (BitVec.ofNat 64 bs.length)) ∗ Rest)) =
      (⌜p.toNat + 16 ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 p dq bufPtr ∗ ptsToU64 (p + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
        if bs.length = 0 then emp else ptsTo bufPtr dq bs ∗ if dq = .full then block bufPtr bs.length else emp) := by
    intro p; dsimp only [Rest]; apply AtomSep.Entails.antisymm
    · refine pure_sepConj_elim_left fun h1 => ?_
      have hp : ((ptsToU64 p dq bufPtr ∗ ptsToU64 (p + 8#64) dq (BitVec.ofNat 64 bs.length)) ∗
          (⌜bs.length < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
            if bs.length = 0 then emp else ptsTo bufPtr dq bs ∗ if dq = .full then block bufPtr bs.length else emp)) =
          (⌜bs.length < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
            ptsToU64 p dq bufPtr ∗ ptsToU64 (p + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
            if bs.length = 0 then emp else ptsTo bufPtr dq bs ∗ if dq = .full then block bufPtr bs.length else emp) := by sep_perm
      rw [hp]; refine pure_sepConj_elim_left fun ⟨h2, h3, h4⟩ => ?_
      rw [pure_eq_emp ⟨h1, h2, h3, h4⟩, emp_sepConj]; exact AtomSep.Entails.rfl
    · refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => ?_
      rw [pure_eq_emp h1, pure_eq_emp ⟨h2, h3, h4⟩]; sep_perm
  exact reloc_congr heq (reloc_pure (reloc_frame_r Rest (reloc_pair (reloc_u64 dq bufPtr) (reloc_u64 dq _))))

theorem reloc_optBoxSlice (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (opt : Option (List (BitVec 8))) : RelocAt (fun p => OptBoxSliceOwn block p dq opt) dq 16 := by
  cases opt with
  | none =>
    dsimp only [OptBoxSliceOwn]; refine reloc_exists fun tail8 => ?_
    intro src dst hdst; dsimp only
    refine pure_sepConj_elim_left fun ⟨_, hl8⟩ => ?_
    have hp := reloc_pair (reloc_u64 dq 0#64) (reloc_ptsTo_len dq tail8 8 hl8) src dst hdst
    refine AtomSep.Entails.trans hp (sepExists_mono fun bs => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    rw [pure_eq_emp ⟨hdst, hl8⟩, emp_sepConj]; exact sepImp_mp _ _
  | some bs => exact reloc_boxSlice block dq bs

theorem reloc_pubKey (dq : Dfrac) (pk : PublicKey) : RelocAt (fun p => PublicKeyAt p dq pk) dq 32 := by
  dsimp only [PublicKeyAt]
  exact reloc_pure (reloc_ptsTo_len dq pk.bytes.toList 32 (by simp))

theorem reloc_privKey (dq : Dfrac) (sk : PrivateKey) : RelocAt (fun p => PrivateKeyAt p dq sk) dq 32 := by
  dsimp only [PrivateKeyAt]
  exact reloc_pure (reloc_ptsTo_len dq sk.bytes.toList 32 (by simp))

theorem reloc_idKey (dq : Dfrac) (ik : IdentityKey) : RelocAt (fun p => IdentityKeyAt p dq ik) dq 32 :=
  reloc_pubKey dq ik.publicKey

theorem reloc_keyPair (dq : Dfrac) (kp : KeyPair) : RelocAt (fun p => KeyPairAt p dq kp) dq 64 := by
  dsimp only [KeyPairAt]
  exact reloc_pure (reloc_pair (reloc_pubKey dq kp.publicKey) (reloc_privKey dq kp.privateKey))

theorem reloc_chainKey (dq : Dfrac) (ck : ChainKey) : RelocAt (fun p => ChainKeyAt p dq ck) dq 36 := by
  dsimp only [ChainKeyAt]
  exact reloc_pure (reloc_pair (reloc_ptsTo_len dq (keyToBytes32 ck.key) 32 (by simp [keyToBytes32]))
    (reloc_u32 dq ck.index))

theorem reloc_optPreKeyId (dq : Dfrac) (opt : Option (BitVec 32)) :
    RelocAt (fun p => OptPreKeyIdAt p dq opt) dq 8 := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt]; refine reloc_exists fun tail4 => ?_
    intro src dst hdst; dsimp only
    refine pure_sepConj_elim_left fun ⟨_, hl4⟩ => ?_
    have hp := reloc_pair (reloc_u32 dq 0#32) (reloc_ptsTo_len dq tail4 4 hl4) src dst hdst
    refine AtomSep.Entails.trans hp (sepExists_mono fun bs => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    rw [pure_eq_emp ⟨hdst, hl4⟩, emp_sepConj]; exact sepImp_mp _ _
  | some id =>
    dsimp only [OptPreKeyIdAt]
    exact reloc_pure (reloc_pair (reloc_u32 dq 1#32) (reloc_u32 dq id))

theorem reloc_optKyberPayload (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (opt : Option KyberPayload) : RelocAt (fun p => OptKyberPayloadOwn block p dq opt) dq 24 := by
  cases opt with
  | none =>
    dsimp only [OptKyberPayloadOwn]; refine reloc_exists fun tail16 => ?_
    intro src dst hdst; dsimp only
    refine pure_sepConj_elim_left fun ⟨_, hl16⟩ => ?_
    have hp := reloc_pair (reloc_u64 dq 0#64) (reloc_ptsTo_len dq tail16 16 hl16) src dst hdst
    refine AtomSep.Entails.trans hp (sepExists_mono fun bs => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    rw [pure_eq_emp ⟨hdst, hl16⟩, emp_sepConj]; exact sepImp_mp _ _
  | some kp =>
    dsimp only [OptKyberPayloadOwn]; refine reloc_exists fun pad4 => ?_
    intro src dst hdst; dsimp only
    refine pure_sepConj_elim_left fun ⟨_, hl4⟩ => ?_
    have hp := reloc_pair (reloc_pair (reloc_boxSlice block dq kp.ciphertext) (reloc_u32 dq kp.preKeyId))
      (reloc_ptsTo_len dq pad4 4 hl4) src dst hdst
    dsimp only at hp; simp only [sepConj_assoc] at hp
    refine AtomSep.Entails.trans hp (sepExists_mono fun bs => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    rw [pure_eq_emp ⟨hdst, hl4⟩, emp_sepConj]; exact sepImp_mp _ _

/-- Relocatable `(8 + nTail)`-byte `.full` struct exposing its initial `8`-byte word `w0` with `pred w0`. -/
@[expose] def RelocHead (P : BitVec 64 → SepProp) (nTail : Nat) (pred : BitVec 64 → Prop) : Prop :=
  ∀ (src dst : BitVec 64), dst.toNat + (8 + nTail) ≤ 2 ^ 64 →
    P src ⊢ ∃ₛ (w0 : BitVec 64) (bsTail : List (BitVec 8)),
      ⌜pred w0 ∧ bsTail.length = nTail⌝ ∗
      ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full bsTail ∗
      ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail) -∗ P dst)

theorem relocHead_of_word_tail {w0 : BitVec 64} {nTail : Nat} {pred : BitVec 64 → Prop}
    {Q : BitVec 64 → SepProp} (hw0 : pred w0) (hQ : RelocAt Q .full nTail)
    (hbnd : 8 + nTail ≤ 2 ^ 64 := by decide) :
    RelocHead (fun p => ptsToU64 p .full w0 ∗ Q (p + 8#64)) nTail pred := by
  intro src dst hdst; dsimp only
  have hdstQ : (dst + 8#64).toNat + nTail ≤ 2 ^ 64 := by
    by_cases hn0 : nTail = 0
    · subst hn0; simp only [Nat.add_zero]; exact Nat.le_of_lt (dst + 8#64).isLt
    · rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  refine AtomSep.Entails.trans (sepConj_mono_right _ (hQ (src + 8#64) (dst + 8#64) hdstQ)) ?_
  rw [sepExists_sepConj_right]; refine AtomSep.Entails.trans ?_ (sepExists_intro _ w0)
  refine sepExists_mono fun bsTail => ?_
  have hp : (ptsToU64 src .full w0 ∗ (⌜bsTail.length = nTail⌝ ∗ ptsTo (src + 8#64) .full bsTail ∗
      (ptsTo (dst + 8#64) .full bsTail -∗ Q (dst + 8#64)))) =
      (⌜bsTail.length = nTail⌝ ∗ ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full bsTail ∗
      (ptsTo (dst + 8#64) .full bsTail -∗ Q (dst + 8#64))) := by sep_perm
  rw [hp]; refine pure_sepConj_elim_left fun hl => ?_
  rw [pure_eq_emp ⟨hw0, hl⟩, emp_sepConj]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  have hp2 : ((ptsTo (dst + 8#64) .full bsTail -∗ Q (dst + 8#64)) ∗
      (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail)) =
      (ptsToU64 dst .full w0 ∗ ((ptsTo (dst + 8#64) .full bsTail -∗ Q (dst + 8#64)) ∗
        ptsTo (dst + 8#64) .full bsTail)) := by sep_perm
  rw [hp2]; exact sepConj_mono_right _ (sepImp_mp _ _)

theorem relocHead_exists {α : Sort _} {F : α → BitVec 64 → SepProp} {nTail : Nat} {pred : BitVec 64 → Prop}
    (h : ∀ x, RelocHead (F x) nTail pred) :
    RelocHead (fun p => ∃ₛ x, F x p) nTail pred := by
  intro src dst hdst; dsimp only
  refine sepExists_elim fun x => AtomSep.Entails.trans (h x src dst hdst) ?_
  refine sepExists_mono fun w0 => sepExists_mono fun bsTail => ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  exact AtomSep.Entails.trans (sepImp_mp _ _) (sepExists_intro (fun y => F y dst) x)

theorem relocHead_frame_r {P : BitVec 64 → SepProp} {nTail : Nat} {pred : BitVec 64 → Prop}
    (H : SepProp) (h : RelocHead P nTail pred) :
    RelocHead (fun p => P p ∗ H) nTail pred := by
  intro src dst hdst; dsimp only
  refine AtomSep.Entails.trans (sepConj_mono_left H (h src dst hdst)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_mono fun w0 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_mono fun bsTail => ?_
  have hp1 : ((⌜pred w0 ∧ bsTail.length = nTail⌝ ∗ ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full bsTail ∗
      ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail) -∗ P dst)) ∗ H) =
      (⌜pred w0 ∧ bsTail.length = nTail⌝ ∗ ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full bsTail ∗
      (((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail) -∗ P dst) ∗ H)) := by sep_perm
  rw [hp1]; refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  have hp2 : ((((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail) -∗ P dst) ∗ H) ∗
      (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail)) =
      ((((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail) -∗ P dst) ∗
        (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail)) ∗ H) := by sep_perm
  rw [hp2]; exact sepConj_mono_left H (sepImp_mp _ _)

theorem relocHead_pair {P1 P2 : BitVec 64 → SepProp} {n1 n2 : Nat} {pred : BitVec 64 → Prop}
    (h1 : RelocHead P1 n1 pred) (h2 : RelocAt P2 .full n2)
    (hbnd : 8 + n1 + n2 ≤ 2 ^ 64 := by decide) :
    RelocHead (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 (8 + n1))) (n1 + n2) pred := by
  intro src dst hdst; dsimp only
  have hdst1 : dst.toNat + (8 + n1) ≤ 2 ^ 64 := by omega
  have hdst2 : (dst + BitVec.ofNat 64 (8 + n1)).toNat + n2 ≤ 2 ^ 64 := by
    by_cases hn2 : n2 = 0
    · subst hn2; simp only [Nat.add_zero]; exact Nat.le_of_lt (dst + BitVec.ofNat 64 (8 + n1)).isLt
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine AtomSep.Entails.trans (sepConj_mono_left _ (h1 src dst hdst1))
    (AtomSep.Entails.trans (sepConj_mono_right _ (h2 (src + BitVec.ofNat 64 (8 + n1)) (dst + BitVec.ofNat 64 (8 + n1)) hdst2)) ?_)
  rw [sepExists_sepConj_left]; refine sepExists_elim fun w0 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bs1 => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun bs2 => ?_
  have hp0 : ((⌜pred w0 ∧ bs1.length = n1⌝ ∗ ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full bs1 ∗
      ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bs1) -∗ P1 dst)) ∗
      (⌜bs2.length = n2⌝ ∗ ptsTo (src + BitVec.ofNat 64 (8 + n1)) .full bs2 ∗
        (ptsTo (dst + BitVec.ofNat 64 (8 + n1)) .full bs2 -∗ P2 (dst + BitVec.ofNat 64 (8 + n1))))) =
      (⌜pred w0 ∧ bs1.length = n1⌝ ∗ ⌜bs2.length = n2⌝ ∗ ptsToU64 src .full w0 ∗
      (ptsTo (src + 8#64) .full bs1 ∗ ptsTo (src + BitVec.ofNat 64 (8 + n1)) .full bs2) ∗
      (((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bs1) -∗ P1 dst) ∗
        (ptsTo (dst + BitVec.ofNat 64 (8 + n1)) .full bs2 -∗ P2 (dst + BitVec.ofNat 64 (8 + n1))))) := by sep_perm
  rw [hp0]; refine pure_sepConj_elim_left fun ⟨hw0, hl1⟩ => pure_sepConj_elim_left fun hl2 => ?_
  have hsum : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  have happ_s := (ptsTo_append (addr := src + 8#64) (dq := .full) (bs1 := bs1) (bs2 := bs2) hsum).symm
  have happ_d := ptsTo_append (addr := dst + 8#64) (dq := .full) (bs1 := bs1) (bs2 := bs2) hsum
  rw [hl1, show (src + 8#64) + BitVec.ofNat 64 n1 = src + BitVec.ofNat 64 (8 + n1) by bv_omega] at happ_s
  rw [hl1, show (dst + 8#64) + BitVec.ofNat 64 n1 = dst + BitVec.ofNat 64 (8 + n1) by bv_omega] at happ_d
  refine AtomSep.Entails.trans ?_ (sepExists_intro _ w0)
  refine AtomSep.Entails.trans ?_ (sepExists_intro _ (bs1 ++ bs2))
  rw [pure_eq_emp ⟨hw0, by simp [hl1, hl2]⟩, emp_sepConj, happ_s]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  rw [happ_d]
  have hp1 : ((((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bs1) -∗ P1 dst) ∗
      (ptsTo (dst + BitVec.ofNat 64 (8 + n1)) .full bs2 -∗ P2 (dst + BitVec.ofNat 64 (8 + n1)))) ∗
      (ptsToU64 dst .full w0 ∗ (ptsTo (dst + 8#64) .full bs1 ∗ ptsTo (dst + BitVec.ofNat 64 (8 + n1)) .full bs2))) =
      ((((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bs1) -∗ P1 dst) ∗
        (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bs1)) ∗
      ((ptsTo (dst + BitVec.ofNat 64 (8 + n1)) .full bs2 -∗ P2 (dst + BitVec.ofNat 64 (8 + n1))) ∗
        ptsTo (dst + BitVec.ofNat 64 (8 + n1)) .full bs2)) := by sep_perm
  rw [hp1]; exact sepConj_mono (sepImp_mp _ _) (sepImp_mp _ _)

theorem relocAt_of_relocHead {P : BitVec 64 → SepProp} {nTail : Nat} {pred : BitVec 64 → Prop}
    (h : RelocHead P nTail pred) (hbnd : 8 + nTail ≤ 2 ^ 64 := by decide) :
    RelocAt P .full (8 + nTail) := by
  intro src dst hdst
  refine AtomSep.Entails.trans (h src dst hdst) (sepExists_elim fun w0 => sepExists_elim fun bsTail => ?_)
  refine pure_sepConj_elim_left fun ⟨_, hl⟩ => ?_
  have happ_s := (ptsTo_append (addr := src) (dq := .full) (bs1 := leBytes64 w0) (bs2 := bsTail) (by simp [hl]; omega)).symm
  have happ_d := ptsTo_append (addr := dst) (dq := .full) (bs1 := leBytes64 w0) (bs2 := bsTail) (by simp [hl]; omega)
  unfold ptsToU64 at *
  rw [show (leBytes64 w0).length = 8 from rfl] at happ_s happ_d
  refine AtomSep.Entails.trans ?_ (sepExists_intro _ (leBytes64 w0 ++ bsTail))
  rw [pure_eq_emp (by simp [hl]), emp_sepConj, ← sepConj_assoc, happ_s]
  refine sepConj_mono_right _ (sepImp_intro ?_); rw [happ_d]; exact sepImp_mp _ _

@[expose] def IsVecCapWord (w : BitVec 64) : Prop :=
  w ≠ vecNoneNicheWord ∧ w ≠ resultOkNeg2Word ∧ w ≠ (-3#64 : BitVec 64)

@[expose] def IsNonReadyPollWord (w : BitVec 64) : Prop :=
  w ≠ resultOkNeg2Word ∧ w ≠ (-3#64 : BitVec 64)

private theorem isVecCapWord_of_lt {cap : Nat} (h63 : cap < 2 ^ 63) :
    IsVecCapWord (BitVec.ofNat 64 cap) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> have h := congrArg BitVec.toNat heq <;>
    rw [ofNat64_toNat (by omega)] at h
  · rw [show vecNoneNicheWord.toNat = 2 ^ 64 - 1 by decide] at h; omega
  · rw [show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at h; omega
  · rw [show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at h; omega

private theorem speTag_nonReady {tag : Nat} (hle : tag ≤ 34) :
    IsNonReadyPollWord (speTagBaseWord + BitVec.ofNat 64 tag) := by
  have ht : (speTagBaseWord + BitVec.ofNat 64 tag).toNat = 2 ^ 63 + tag := by
    rw [BitVec.toNat_add, show speTagBaseWord.toNat = 2 ^ 63 by decide,
      ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩ <;> intro heq <;> have h := congrArg BitVec.toNat heq <;> rw [ht] at h
  · rw [show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at h; omega
  · rw [show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at h; omega

theorem relocHead_vecU8 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    RelocHead (fun p => RustVecU8Own block p .full bs) 16 IsVecCapWord := by
  dsimp only [RustVecU8Own]; refine relocHead_exists fun cap => relocHead_exists fun bufPtr => ?_
  intro src dst hdst; dsimp only
  refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, hbnd⟩ => ?_
  have hwt : RelocHead _ 16 IsVecCapWord :=
    relocHead_of_word_tail (isVecCapWord_of_lt hc63)
      (reloc_congr (fun q => by rw [show (q + 8#64 : BitVec 64) = q + BitVec.ofNat 64 8 from rfl])
        (reloc_pair (reloc_u64 .full bufPtr) (reloc_u64 .full (BitVec.ofNat 64 bs.length))))
  have hsub := relocHead_frame_r
    (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
      if AtomSep.Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)
    hwt src dst hdst
  dsimp only at hsub
  rw [show (src + 8#64) + 8#64 = src + 16#64 by bv_omega,
    show (dst + 8#64) + 8#64 = dst + 16#64 by bv_omega] at hsub
  have hp_in : (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bufPtr ∗
      ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      if cap = 0 then emp else ptsTo bufPtr .full bs ∗
        if AtomSep.Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) =
      ((ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ (ptsToU64 (src + 8#64) .full bufPtr ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 bs.length))) ∗
      if cap = 0 then emp else ptsTo bufPtr .full bs ∗
        if AtomSep.Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) := by sep_perm
  rw [hp_in]; refine AtomSep.Entails.trans hsub (sepExists_mono fun w0 => sepExists_mono fun bsTail => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp ⟨hdst, hle, hc63, hne, hbnd⟩, emp_sepConj]
  exact AtomSep.Entails.trans (sepImp_mp _ _) (by sep_perm)

theorem relocHead_speVal (block : BitVec 64 → Nat → SepProp) (rv : SpeRuntimeVal) :
    RelocHead (fun p => SignalProtocolErrorValOwn block p .full rv) 40 IsNonReadyPollWord := by
  cases rv with
  | copy tag payload40 =>
    dsimp only [SignalProtocolErrorValOwn]; intro src dst hdst
    refine pure_sepConj_elim_left fun ⟨_, htag, hl40⟩ => ?_
    have hle34 : tag ≤ 34 := by
      dsimp only [isSpeCopyTag] at htag; simp only [Bool.and_eq_true, decide_eq_true_eq] at htag; exact htag.1.1.1
    have hwt : RelocHead _ 40 IsNonReadyPollWord :=
      relocHead_of_word_tail (speTag_nonReady hle34) (reloc_ptsTo_len .full payload40 40 hl40)
    have hp := hwt src dst hdst
    refine AtomSep.Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bsTail => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    dsimp only; rw [pure_eq_emp ⟨hdst, htag, hl40⟩, emp_sepConj]; exact sepImp_mp _ _
  | withString tag strBytes tail16 =>
    dsimp only [SignalProtocolErrorValOwn]; intro src dst hdst
    refine pure_sepConj_elim_left fun ⟨_, htag, hl16⟩ => ?_
    have hle34 : tag ≤ 34 := by
      dsimp only [isSpeStringTag] at htag
      simp only [Bool.or_eq_true, beq_iff_eq] at htag; omega
    have htail : RelocAt (fun q => RustVecU8Own block q .full strBytes ∗ ptsTo (q + 24#64) .full tail16) .full 40 :=
      reloc_pair (reloc_vecU8 block .full strBytes) (reloc_ptsTo_len .full tail16 16 hl16)
    have hwt : RelocHead _ 40 IsNonReadyPollWord := relocHead_of_word_tail (speTag_nonReady hle34) htail
    have hp := hwt src dst hdst; dsimp only at hp
    rw [show (src + 8#64) + 24#64 = src + 32#64 by bv_omega,
      show (dst + 8#64) + 24#64 = dst + 32#64 by bv_omega] at hp
    refine AtomSep.Entails.trans (by sep_perm) (AtomSep.Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bsTail => ?_))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    dsimp only; rw [pure_eq_emp ⟨hdst, htag, hl16⟩, emp_sepConj]
    exact AtomSep.Entails.trans (sepImp_mp _ _) (by sep_perm)
  | sessionNotFound addrOpt tail =>
    cases addrOpt with
    | none =>
      dsimp only [SignalProtocolErrorValOwn]; intro src dst hdst
      refine pure_sepConj_elim_left fun ⟨_, hl40⟩ => ?_
      have hnw : IsNonReadyPollWord vecNoneNicheWord := ⟨by decide, by decide⟩
      have hwt : RelocHead _ 40 IsNonReadyPollWord :=
        relocHead_of_word_tail hnw (reloc_ptsTo_len .full tail 40 hl40)
      have hp := hwt src dst hdst
      refine AtomSep.Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bsTail => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
      dsimp only; rw [pure_eq_emp ⟨hdst, hl40⟩, emp_sepConj]; exact sepImp_mp _ _
    | some nameBytes =>
      dsimp only [SignalProtocolErrorValOwn]; intro src dst hdst
      refine pure_sepConj_elim_left fun ⟨_, hl24⟩ => ?_
      have hv : RelocHead (fun p => RustVecU8Own block p .full nameBytes) 16 IsNonReadyPollWord := by
        intro s d hd; refine AtomSep.Entails.trans (relocHead_vecU8 block nameBytes s d hd) ?_
        refine sepExists_mono fun w0 => sepExists_mono fun bs => ?_
        refine pure_sepConj_elim_left fun ⟨hc, hl⟩ => ?_
        rw [pure_eq_emp ⟨⟨hc.2.1, hc.2.2⟩, hl⟩, emp_sepConj]; exact AtomSep.Entails.rfl
      have hwt : RelocHead _ 40 IsNonReadyPollWord :=
        relocHead_pair hv (reloc_ptsTo_len .full tail 24 hl24)
      have hp := hwt src dst hdst; dsimp only at hp
      refine AtomSep.Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bsTail => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
      dsimp only; rw [pure_eq_emp ⟨hdst, hl24⟩, emp_sepConj]; exact sepImp_mp _ _

theorem relocHead_speAny (block : BitVec 64 → Nat → SepProp) :
    RelocHead (fun p => SignalProtocolErrorAnyOwn block p .full) 40 IsNonReadyPollWord :=
  relocHead_exists (relocHead_speVal block)

theorem relocHead_otr (block : BitVec 64 → Nat → SepProp)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) :
    RelocHead (fun p => OutgoingTripleRatchetOwn block p .full otr) 192 IsVecCapWord := by
  dsimp only [OutgoingTripleRatchetOwn]; refine relocHead_exists fun pad => ?_
  intro src dst hdst; dsimp only
  refine pure_sepConj_elim_left fun ⟨_, hl7⟩ => ?_
  have htail : RelocAt (fun q =>
      KeyPairAt q .full otr.senderRatchetKey ∗
      IdentityKeyAt (q + 0x40#64) .full otr.localIdentityKey ∗
      IdentityKeyAt (q + 0x60#64) .full otr.remoteIdentityKey ∗
      ChainKeyAt (q + 0x80#64) .full otr.senderChainKey ∗
      ptsToU32 (q + 0xa4#64) .full otr.previousCounter ∗
      ptsToU8 (q + 0xa8#64) .full otr.sessionVersion ∗
      ptsTo (q + 0xa9#64) .full pad) .full 176 := by
    have t1 := reloc_pair (reloc_keyPair .full otr.senderRatchetKey) (reloc_idKey .full otr.localIdentityKey)
    have t2 := reloc_pair t1 (reloc_idKey .full otr.remoteIdentityKey)
    have t3 := reloc_pair t2 (reloc_chainKey .full otr.senderChainKey)
    have t4 := reloc_pair t3 (reloc_u32 .full otr.previousCounter)
    have t5 := reloc_pair t4 (reloc_u8 .full otr.sessionVersion)
    have t6 := reloc_pair t5 (reloc_ptsTo_len .full pad 7 hl7)
    refine reloc_congr (fun q => ?_) t6
    simp only [sepConj_assoc]
  have hwt : RelocHead _ 192 IsVecCapWord := relocHead_pair (relocHead_vecU8 block otr.pqrState) htail
  have hp := hwt src dst hdst; dsimp only at hp
  simp only [show BitVec.ofNat 64 (8 + 16) = 0x18#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd] at hp
  refine AtomSep.Entails.trans (by sep_perm) (AtomSep.Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bsTail => ?_))
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp ⟨hdst, hl7⟩, emp_sepConj]
  exact AtomSep.Entails.trans (sepImp_mp _ _) (by sep_perm)

theorem relocHead_signalMessage (block : BitVec 64 → Nat → SepProp)
    (sm : SignalMessage) (addrs : Option (List (BitVec 8))) :
    RelocHead (fun p => SignalMessageOwn block p .full sm addrs) 112 IsVecCapWord := by
  dsimp only [SignalMessageOwn]; refine relocHead_exists fun pad => ?_
  intro src dst hdst; dsimp only
  refine pure_sepConj_elim_left fun ⟨_, hl7⟩ => ?_
  have htail : RelocAt (fun q =>
      RustBoxSliceOwn block q .full sm.ciphertext ∗
      RustBoxSliceOwn block (q + 0x10#64) .full sm.serialized ∗
      PublicKeyAt (q + 0x20#64) .full sm.senderRatchetKey ∗
      OptBoxSliceOwn block (q + 0x40#64) .full addrs ∗
      ptsToU32 (q + 0x50#64) .full sm.counter ∗
      ptsToU32 (q + 0x54#64) .full sm.previousCounter ∗
      ptsToU8 (q + 0x58#64) .full sm.messageVersion ∗
      ptsTo (q + 0x59#64) .full pad) .full 96 := by
    have t1 := reloc_pair (reloc_boxSlice block .full sm.ciphertext) (reloc_boxSlice block .full sm.serialized)
    have t2 := reloc_pair t1 (reloc_pubKey .full sm.senderRatchetKey)
    have t3 := reloc_pair t2 (reloc_optBoxSlice block .full addrs)
    have t4 := reloc_pair t3 (reloc_u32 .full sm.counter)
    have t5 := reloc_pair t4 (reloc_u32 .full sm.previousCounter)
    have t6 := reloc_pair t5 (reloc_u8 .full sm.messageVersion)
    have t7 := reloc_pair t6 (reloc_ptsTo_len .full pad 7 hl7)
    refine reloc_congr (fun q => ?_) t7
    simp only [sepConj_assoc]
  have hwt : RelocHead _ 112 IsVecCapWord := relocHead_pair (relocHead_vecU8 block sm.pqRatchet) htail
  have hp := hwt src dst hdst; dsimp only at hp
  simp only [show BitVec.ofNat 64 (8 + 16) = 0x18#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd] at hp
  refine AtomSep.Entails.trans (by sep_perm) (AtomSep.Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bsTail => ?_))
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp ⟨hdst, hl7⟩, emp_sepConj]
  exact AtomSep.Entails.trans (sepImp_mp _ _) (by sep_perm)

theorem relocHead_pksm (block : BitVec 64 → Nat → SepProp)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8))) :
    RelocHead (fun p => PreKeySignalMessageOwn block p .full pm innerAddrs) 240 IsVecCapWord := by
  dsimp only [PreKeySignalMessageOwn]; refine relocHead_exists fun pad7 => ?_
  intro src dst hdst; dsimp only
  refine pure_sepConj_elim_left fun ⟨_, hl7⟩ => ?_
  have htail : RelocAt (fun q =>
      OptPreKeyIdAt q .full pm.preKeyId ∗
      RustBoxSliceOwn block (q + 0x08#64) .full pm.serialized ∗
      OptKyberPayloadOwn block (q + 0x18#64) .full pm.kyberPayload ∗
      PublicKeyAt (q + 0x30#64) .full pm.baseKey ∗
      IdentityKeyAt (q + 0x50#64) .full pm.identityKey ∗
      ptsToU32 (q + 0x70#64) .full pm.registrationId ∗
      ptsToU32 (q + 0x74#64) .full pm.signedPreKeyId ∗
      ptsToU8 (q + 0x78#64) .full pm.messageVersion ∗
      ptsTo (q + 0x79#64) .full pad7) .full 128 := by
    have t1 := reloc_pair (reloc_optPreKeyId .full pm.preKeyId) (reloc_boxSlice block .full pm.serialized)
    have t2 := reloc_pair t1 (reloc_optKyberPayload block .full pm.kyberPayload)
    have t3 := reloc_pair t2 (reloc_pubKey .full pm.baseKey)
    have t4 := reloc_pair t3 (reloc_idKey .full pm.identityKey)
    have t5 := reloc_pair t4 (reloc_u32 .full pm.registrationId)
    have t6 := reloc_pair t5 (reloc_u32 .full pm.signedPreKeyId)
    have t7 := reloc_pair t6 (reloc_u8 .full pm.messageVersion)
    have t8 := reloc_pair t7 (reloc_ptsTo_len .full pad7 7 hl7)
    refine reloc_congr (fun q => ?_) t8
    simp only [sepConj_assoc]
  have hwt : RelocHead _ 240 IsVecCapWord :=
    relocHead_pair (relocHead_signalMessage block pm.message innerAddrs) htail
  have hp := hwt src dst hdst; dsimp only at hp
  simp only [show BitVec.ofNat 64 (8 + 112) = 0x78#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd] at hp
  refine AtomSep.Entails.trans (by sep_perm) (AtomSep.Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bsTail => ?_))
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp ⟨hdst, hl7⟩, emp_sepConj]
  exact AtomSep.Entails.trans (sepImp_mp _ _) (by sep_perm)

theorem relocHead_ciphertextMessage (block : BitVec 64 → Nat → SepProp) (cm : CiphertextMessageVal) :
    RelocHead (fun p => CiphertextMessageOwn block p .full cm) 240 IsNonReadyPollWord := by
  cases cm with
  | signal sm addrs =>
    dsimp only [CiphertextMessageOwn]; refine relocHead_exists fun tail120 => ?_
    intro src dst hdst; dsimp only
    refine pure_sepConj_elim_left fun ⟨_, hl120⟩ => ?_
    have hsmAt : RelocAt _ .full 120 := relocAt_of_relocHead (relocHead_signalMessage block sm addrs)
    have htail : RelocAt (fun q => SignalMessageOwn block q .full sm addrs ∗ ptsTo (q + 0x78#64) .full tail120) .full 240 :=
      reloc_pair hsmAt (reloc_ptsTo_len .full tail120 120 hl120)
    have htag : IsNonReadyPollWord speTagBaseWord := ⟨by decide, by decide⟩
    have hwt : RelocHead _ 240 IsNonReadyPollWord := relocHead_of_word_tail htag htail
    have hp := hwt src dst hdst; dsimp only at hp
    rw [show (src + 8#64) + 0x78#64 = src + 0x80#64 by bv_omega,
      show (dst + 8#64) + 0x78#64 = dst + 0x80#64 by bv_omega] at hp
    refine AtomSep.Entails.trans (by sep_perm) (AtomSep.Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bsTail => ?_))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [pure_eq_emp ⟨hdst, hl120⟩, emp_sepConj]
    exact AtomSep.Entails.trans (sepImp_mp _ _) (by sep_perm)
  | preKey pm innerAddrs =>
    intro src dst hdst
    refine AtomSep.Entails.trans (relocHead_pksm block pm innerAddrs src dst hdst) ?_
    refine sepExists_mono fun w0 => sepExists_mono fun bsTail => ?_
    refine pure_sepConj_elim_left fun ⟨hc, hl⟩ => ?_
    rw [pure_eq_emp ⟨⟨hc.2.1, hc.2.2⟩, hl⟩, emp_sepConj]; exact AtomSep.Entails.rfl

theorem relocHead_sessionStructure (block : BitVec 64 → Nat → SepProp) (sd : ProtoSessionData) :
    RelocHead (fun p => SessionStructureOwn block p .full sd) 336 IsVecCapWord := by
  intro src dst hdst; dsimp only [SessionStructureOwn]
  refine pure_sepConj_elim_left fun _ => ?_
  let Tail : BitVec 64 → SepProp := fun q =>
    RustVecU8Own block q .full sd.remoteIdentityPublic ∗
    RustVecU8Own block (q + 0x18#64) .full sd.rootKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.VecProtoChainOwn block (q + 0x30#64) .full sd.receiverChains ∗
    RustVecU8Own block (q + 0x48#64) .full sd.aliceBaseKey ∗
    RustVecU8Own block (q + 0x60#64) .full sd.pqRatchetState ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptProtoChainOwn block (q + 0x78#64) .full sd.senderChain ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptPendingPreKeyOwn block (q + 0xe0#64) .full sd.pendingPreKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptPendingKyberOwn block (q + 0x110#64) .full sd.pendingKyberPreKey ∗
    ptsToU32 (q + 0x130#64) .full sd.sessionVersion ∗
    ptsToU32 (q + 0x134#64) .full sd.previousCounter ∗
    ptsToU32 (q + 0x138#64) .full sd.remoteRegistrationId ∗
    ptsToU32 (q + 0x13c#64) .full sd.localRegistrationId
  have hTail : RelocAt Tail .full 320 := by
    have t1 := reloc_pair (reloc_vecU8 block .full sd.remoteIdentityPublic) (reloc_vecU8 block .full sd.rootKey)
    have t2 := reloc_pair t1 (RatchetClone0.reloc_vecChain block .full sd.receiverChains)
    have t3 := reloc_pair t2 (reloc_vecU8 block .full sd.aliceBaseKey)
    have t4 := reloc_pair t3 (reloc_vecU8 block .full sd.pqRatchetState)
    have t5 := reloc_pair t4 (RatchetClone0.reloc_optChain block .full sd.senderChain)
    have t6 := reloc_pair t5 (RatchetClone0.reloc_optPendingPreKey block .full sd.pendingPreKey)
    have t7 := reloc_pair t6 (RatchetClone0.reloc_optPendingKyber block .full sd.pendingKyberPreKey)
    have t8 := reloc_pair t7 (reloc_u32 .full sd.sessionVersion)
    have t9 := reloc_pair t8 (reloc_u32 .full sd.previousCounter)
    have t10 := reloc_pair t9 (reloc_u32 .full sd.remoteRegistrationId)
    have t11 := reloc_pair t10 (reloc_u32 .full sd.localRegistrationId)
    refine reloc_congr (fun q => ?_) t11
    dsimp only [Tail]; simp only [sepConj_assoc]
  have hwt : RelocHead _ 336 IsVecCapWord := relocHead_pair (relocHead_vecU8 block sd.localIdentityPublic) hTail
  have hp := hwt src dst hdst; dsimp only [Tail] at hp
  simp only [show BitVec.ofNat 64 (8 + 16) = 0x18#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd] at hp
  refine AtomSep.Entails.trans (by sep_perm) (AtomSep.Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bsTail => ?_))
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp hdst, emp_sepConj]
  exact AtomSep.Entails.trans (sepImp_mp _ _) (by sep_perm)

end LibsignalBinary.Proofs.Cli.RatchetEncrypt1
