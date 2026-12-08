/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.IR.Tactics
public import ProofLib.VDec.IR.Ergonomics
public import ProofLib.VDec.Lift.AbiBridge
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.AllocGrow
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a
public import LibsignalBinary.Proofs.Protocol.Pqxdh2
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a
public import GeneratedLean.ProtocolAtoms
public import GeneratedLean.VDec.PqxdhAcceptDecomp
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
public import LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# Reusable `<Pqxdh as Handshake>::accept` Tail & Error Blocks (`PqxdhAcceptTail`)

Context-minimal (zero `ProtocolPlacementCore` / `Protocol*Ctx`) callee
environment, shared `PqxdhMutEnv` parameterized by an arbitrary `acceptRes`,
error/dealloc/CT-header blocks (`B6`, `B15`, `B32`, `B37..B40`, `B57..B60`),
and the post-decapsulation HKDF tail (`B41..B46 → B59 → B60`) over
`pqxdhAcceptIR`, ready to be transferred onto single-block mutant IRs
(`Natural/Bug03`, `Natural/Bug31`) via `VDecPatch.irReachesExit_map_fn`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails SepPersistent SepProp bupd_frame_r bupd_mono
  emp emp_sepConj pers_dup ptsTo ptsToU32 ptsToU64 ptsToU8 ptsToUninit
  ptsToUninit_add ptsToUninit_zero ptsTo_append ptsTo_uninit_of_full
  pure_sepConj_elim_left
  pure_sepConj_intro_left sepConj_assoc sepConj_emp sepConj_mono
  sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro
)
open AtomSep.ObjLink (
  CodeAtom LinkPlacement RODataAtomLoaded RelocSite TargetRef
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open CryptoGames.HKDF (hkdf hkdfExpand hkdfExtract)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey ShaCompress
  SignalProtocolError
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.RFC7748 (x25519Ref)
open GeneratedLean.VDec.PqxdhAcceptDecomp (
  pqxdhAcceptHints pqxdhAcceptIR pqxdhAcceptMachCFG
)
open LibsignalBinary.Generated.Protocol (
  cst16_off4d0Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  RustVecU8CapOwn vecAppendElementsAtom vecAppendElementsSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  privateKeyCalculateAgreementSpec privateKeyCalculateAgreementSym
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  HkdfSaltMem hkdfExtractAtom hkdfExtractRawBytes hkdfExtractRawBytes_length
  hkdfExtractSpec
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  HmacSha256At HmacSha256Own hmacSha256Bytes hmacSha256Bytes_length
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (bytes144_chunks9)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt IdentityKeyAt IdentityKeyPairAt KemKeyPairOwn KeyPairAt
  PrivateKeyAt PublicKeyAt RustBoxSliceOwn RustVecU8Own SignalProtocolErrorOwn
  SignalProtocolErrorValOwn SpeMatchesModel SpeRuntimeVal isSpeCopyTag
  speTagBaseWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec kyberDecapsTermCallSpec
  publicKeyIsCanonicalAtom publicKeyIsCanonicalPure publicKeyIsCanonicalSpec
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  HandshakeKeysAt OptKeyPairAt RecipientParamsOwn hkdfExpand_96_length
  pqxdhDeriveKeys pqxdhInfoBytes publicKeyIsCanonicalSym
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  PqxdhAcceptResultOwn leBytes128_pair_of_len32 split_bytes96
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase (
  forget_ptsTo forget_u64 malloc28_le_pqxdhAcceptNeed orr_one_of_align16
  pack_pqxdh_copy_err pqxdhAcceptCallees pqxdhAcceptCallees_symAddr_11
  pqxdhAcceptCallees_symAddr_12 pqxdhAcceptCallees_symAddr_13
  split_sret104_copy_err split_sret104_ct_err split_sret104_not_can
  trunc32_and_ff_of_head3 uninit_merge uninit_merge_off uninit_split
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)
open VDec.IR (AllocaId CalleeEnv IRCallSpec IRReachesExit Val)
open VDec.Lift (
  CalleeAbiEnv CalleeEntryOk abiCallSpec abiCallSpecSret calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret
  calleeEntryOk_data
)
open VerifiedLibraries.Common (edSmul fpInv recoverXEven)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. Parameterized Pre-Decaps & Eval for `Bug03` / `Bug31` -/

/-- Pre-decapsulation predicate parameterized by `checkIk` (`Bug03`: checks
`theirIk` instead of `theirEk`) and `dh4Ik` (`Bug31`: uses `theirIk` instead
of `theirEk` in DH4). -/
def pqxdhPatchPreDecapsOk (checkIk dh4Ik : Bool)
    (_ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) : Bool :=
  let canPk := if checkIk then theirIk.publicKey else theirEk
  let dh4Pk := if dh4Ik then theirIk.publicKey else theirEk
  let dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
  let dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
  let dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
  let z32 := List.replicate 32 0#8
  let dh4Ok := match ourOpkKp with
    | none => true
    | some opk => (x25519Ref opk.privateKey.bytes dh4Pk.bytes).toList != z32
  publicKeyIsCanonicalPure canPk &&
  (dh1 != z32) && (dh2 != z32) && (dh3 != z32) && dh4Ok &&
  (ctBs.head? == some 8#8) && (ctBs.length == 1569)

/-- Pure `<Pqxdh as Handshake>::accept` evaluator parameterized by `checkIk`
(`Bug03`) and `dh4Ik` (`Bug31`). -/
def pqxdhPatchAcceptEval (checkIk dh4Ik : Bool) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  let canPk := if checkIk then theirIk.publicKey else theirEk
  let dh4Pk := if dh4Ik then theirIk.publicKey else theirEk
  if !publicKeyIsCanonicalPure canPk then
    .error (.invalidMessage .preKey .decryptionFailed)
  else
    let z32 := List.replicate 32 0#8
    let dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
    if dh1 == z32 then .error .invalidKeyAgreement
    else
      let dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
      if dh2 == z32 then .error .invalidKeyAgreement
      else
        let dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
        if dh3 == z32 then .error .invalidKeyAgreement
        else
          let base := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
          let secPre? : Option (List (BitVec 8)) := match ourOpkKp with
            | none => some base
            | some opk =>
              let dh4 := (x25519Ref opk.privateKey.bytes dh4Pk.bytes).toList
              if dh4 == z32 then none else some (base ++ dh4)
          match secPre? with
          | none => .error .invalidKeyAgreement
          | some secPre =>
            match ctBs with
            | [] => .error .noKeyTypeIdentifier
            | b0 :: ctRest =>
              if b0 != 8#8 then .error (.badKeyType b0)
              else if ctBs.length != 1569 then .error (.badKeyLength ctBs.length)
              else .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps kpkSec ctRest))

/-! ## 2. Context-Minimal Callee Discharge & `.rodata` Helpers -/

/-- Decapsulation callee predicate (`symId = 5`). -/
abbrev pqxdhMutDp
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)) :
    IRCallSpec → Prop :=
  fun s => ∃ (skPtr ctPtr outPtr : BitVec 64) (dqSk dqCt : Dfrac)
      (sk ct : List (BitVec 8)),
    s = abiCallSpecSret 2 0 (kyberDecapsTermCallSpec kyberDecaps 65536
      skPtr ctPtr outPtr dqSk dqCt sk ct)

/-- HKDF `expand_multi_info` callee predicate (`symId = 8`). -/
abbrev pqxdhMutEp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : IRCallSpec → Prop :=
  fun s => ∃ (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64)
      (dqHkdf dqCell dqInfo : Dfrac) (prk info : List (BitVec 8))
      (okmLen pa sa : Nat),
    s = abiCallSpec 4 1 (hkdfExpandMultiInfoSpec F (m.Heap pa sa)
      hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen)

/-- HKDF `extract` callee predicate (`symId = 9`). -/
abbrev pqxdhMutXp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : IRCallSpec → Prop :=
  fun s => ∃ (outPtr saltPtr ikmPtr : BitVec 64) (dqSalt dqIkm : Dfrac)
      (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8)) (pa sa : Nat),
    s = abiCallSpec 5 1 (hkdfExtractSpec F (m.Heap pa sa)
      outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm)

/-- Context-minimal `CalleeAbiEnv` proof for ANY `CodeAtom` whose reloc table
matches `pqxdhAcceptMachCFG.symSigs`, taking only explicit callee `AbiCallOk`
hypotheses (zero `ProtocolPlacementCore` / `Protocol*Ctx` deps). -/
theorem pqxdhPatchCallees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : MallocngIface onExit pl)
    (dp ep xp : IRCallSpec → Prop)
    (hnv : ∀ {sym : TargetRef} (r : RelocSite),
      r ∈ atom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt atom.id r.offset = none)
    (halloc : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr req pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))
    (hnoAlloc :
      AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hagree : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk
          sk pk pa sa))
    (hmemcpy : ∀ dq src,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src))
    (happend : ∀ selfPtr otherPtr dq cap bs other pa sa,
      AbiCallOk onExit (pl.atomAddr vecAppendElementsAtom.id) ctx
        (vecAppendElementsSpec m.Heap m.Block selfPtr otherPtr dq cap bs other
          pa sa (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))))
    (hdp : CalleeEntryOk onExit atom pl ctx (pqxdhAcceptSubStack m)
      pqxdhAcceptMachCFG.symSigs 5 dp pqxdhAcceptMachCFG.sretSyms)
    (hep : CalleeEntryOk onExit atom pl ctx (pqxdhAcceptSubStack m)
      pqxdhAcceptMachCFG.symSigs 8 ep pqxdhAcceptMachCFG.sretSyms)
    (hxp : CalleeEntryOk onExit atom pl ctx (pqxdhAcceptSubStack m)
      pqxdhAcceptMachCFG.symSigs 9 xp pqxdhAcceptMachCFG.sretSyms) :
    CalleeAbiEnv onExit atom pl ctx (pqxdhAcceptSubStack m)
      pqxdhAcceptMachCFG.symSigs (pqxdhAcceptCallees pl m dp ep xp)
      pqxdhAcceptMachCFG.sretSyms := by
  refine calleeAbiEnv_ofList fun i P hget => ?_
  match i with
  | 0 =>
    cases hget
    exact calleeEntryOk_abi (symId := 0) (symName := rustAllocSym) rfl hnv
      fun _ ⟨pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [rdlAllocSpec, pqxdhAcceptSubStack]; omega,
          halloc pa sa⟩
  | 1 =>
    cases hget
    exact calleeEntryOk_abi (symId := 1) (symName := rustDeallocSym) rfl hnv
      fun _ ⟨ptr, req, pa, sa, hs⟩ =>
        ⟨_, hs, {},
          by dsimp only [freeBlockNoRefundSpec, pqxdhAcceptSubStack]; omega,
          hdealloc ptr req pa sa⟩
  | 2 =>
    cases hget
    exact calleeEntryOk_abi (symId := 2) (symName := rustNoAllocShimSym) rfl hnv
      fun _ hs =>
        ⟨_, hs, {},
          by dsimp only [rustNoAllocShimSpec, pqxdhAcceptSubStack]; omega,
          hnoAlloc⟩
  | 3 =>
    cases hget
    exact calleeEntryOk_abi (symId := 3)
      (symName := publicKeyIsCanonicalSym) rfl hnv
      fun _ ⟨pkPtr, dq, pk, hs⟩ =>
        ⟨_, hs, {},
          by dsimp only [publicKeyIsCanonicalSpec, pqxdhAcceptSubStack]; omega,
          hcanon pkPtr dq pk⟩
  | 4 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 4)
      (symName := privateKeyCalculateAgreementSym) rfl hnv
      fun _ ⟨sretPtr, skPtr, pkPtr, dqSk, dqPk, sk, pk, pa, sa, hs⟩ =>
        ⟨_, hs, {},
          by dsimp only [privateKeyCalculateAgreementSpec, pqxdhAcceptSubStack]
             omega,
          hagree sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa⟩
  | 5 => cases hget; exact hdp
  | 6 =>
    cases hget
    exact calleeEntryOk_abi (symId := 6) (symName := "memcpy") rfl hnv
      fun _ ⟨dq, src, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [memcpyUninitSpec, pqxdhAcceptSubStack]; omega,
          hmemcpy dq src⟩
  | 7 => cases hget; exact calleeEntryOk_data
  | 8 => cases hget; exact hep
  | 9 => cases hget; exact hxp
  | 10 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 10)
      (calleeId := vecAppendElementsAtom.id) rfl hnv
      fun _ ⟨selfPtr, otherPtr, dq, cap, bs, other, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by
            dsimp only [vecAppendElementsSpec, pqxdhAcceptSubStack]
            change 48 + (112 + max m.mallocStackNeed
              (max 64 m.reallocStackNeed)) ≤ _
            omega,
          happend selfPtr otherPtr dq cap bs other pa sa⟩
  | 11 => cases hget; exact calleeEntryOk_data
  | 12 => cases hget; exact calleeEntryOk_data
  | 13 => cases hget; exact calleeEntryOk_data

private theorem intro_ro_invalidBaseKey_atoms {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hro400 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom pl)
    (hro4d0 : ctx ⊢ RODataAtomLoaded cst16_off4d0Atom pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id).toNat + 28 ≤ 2 ^ 64 ∧
        (pl.atomAddr cst16_off4d0Atom.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id)
          .discarded lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
        ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
          cst16_off4d0Atom.bytes) := by
  let a1 := lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
  let a2 := cst16_off4d0Atom
  have hb1 : RODataAtomLoaded a1 pl ⊢
      ⌜(pl.atomAddr a1.id).toNat + 28 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr a1.id) .discarded a1.bytes := by
    have hp1 : RODataAtomLoaded a1 pl ⊢
        ⌜(pl.atomAddr a1.id).toNat + 28 ≤ 2 ^ 64⌝ :=
      Entails.trans (roDataAtomLoaded_bounds a1 pl) (by
        rw [← sepConj_emp ⌜_⌝]
        exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by
          rw [pure_eq_emp (by have : a1.size = 28 := rfl; omega)]
          exact Entails.rfl)
    exact Entails.trans (AtomSep.assert_pure_left hp1)
      (sepConj_mono_right _
        (roDataAtomLoaded_noRelocs (atom := a1) (pl := pl) rfl rfl))
  have hb2 : RODataAtomLoaded a2 pl ⊢
      ⌜(pl.atomAddr a2.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr a2.id) .discarded a2.bytes := by
    have hp2 : RODataAtomLoaded a2 pl ⊢
        ⌜(pl.atomAddr a2.id).toNat + 16 ≤ 2 ^ 64⌝ :=
      Entails.trans (roDataAtomLoaded_bounds a2 pl) (by
        rw [← sepConj_emp ⌜_⌝]
        exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by
          rw [pure_eq_emp (by have : a2.size = 16 := rfl; omega)]
          exact Entails.rfl)
    exact Entails.trans (AtomSep.assert_pure_left hp2)
      (sepConj_mono_right _
        (roDataAtomLoaded_noRelocs (atom := a2) (pl := pl) rfl rfl))
  have h12 := Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono (Entails.trans hro400 hb1) (Entails.trans hro4d0 hb2))
  refine Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans h12 ?_))
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜(pl.atomAddr a1.id).toNat + 28 ≤ 2 ^ 64⌝ ∗
      ⌜(pl.atomAddr a2.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr a1.id) .discarded a1.bytes ∗
      ptsTo (pl.atomAddr a2.id) .discarded a2.bytes) ?_
  refine pure_sepConj_elim_left fun hp1 => pure_sepConj_elim_left fun hp2 => ?_
  exact pure_sepConj_intro_left ⟨hp1, hp2⟩ Entails.rfl

private theorem intro_ro_pqxdhInfo_atom {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hro362 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
          .discarded pqxdhInfoBytes) := by
  let a := lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  have hbytes : a.bytes = pqxdhInfoBytes := by decide
  have hb : RODataAtomLoaded a pl ⊢
      ⌜(pl.atomAddr a.id).toNat + 46 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr a.id) .discarded pqxdhInfoBytes := by
    have hp : RODataAtomLoaded a pl ⊢ ⌜(pl.atomAddr a.id).toNat + 46 ≤ 2 ^ 64⌝ :=
      Entails.trans (roDataAtomLoaded_bounds a pl) (by
        rw [← sepConj_emp ⌜_⌝]
        exact pure_sepConj_elim_left fun ⟨_, h⟩ => by
          rw [pure_eq_emp (by have : a.size = 46 := rfl; omega)]
          exact Entails.rfl)
    refine Entails.trans (AtomSep.assert_pure_left hp) (sepConj_mono_right _ ?_)
    rw [← hbytes]
    exact roDataAtomLoaded_noRelocs (atom := a) (pl := pl) rfl rfl
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro362 hb))

/-! ## 3. Shared Context-Minimal Environment (`PqxdhMutEnv`) -/

/-- Parameterized VDec environment for `<Pqxdh as Handshake>::accept` mutants
requiring only the three `.rodata` atoms and an arbitrary `acceptRes`. -/
structure PqxdhMutEnv
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (acceptRes :
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (dp ep xp : IRCallSpec → Prop)
    (post tailPost : List Val → SepProp)
    (exitHook : Nat → List Val → SepProp → Prop) where
  ab : AllocaId → BitVec 64
  hab_bnd : (ab 0).toNat + 4856 ≤ Arm64.USER_VA_LIMIT
  hab_mod16 : (ab 0).toNat % 16 = 8
  sretPtr : BitVec 64
  paramsPtr : BitVec 64
  ctBoxPtr : BitVec 64
  dqP : Dfrac
  dqCt : Dfrac
  ourIk : IdentityKey
  ourIdSk : PrivateKey
  ourSpkKp : KeyPair
  theirIk : IdentityKey
  theirEk : PublicKey
  kpkPub : List (BitVec 8)
  kpkSec : List (BitVec 8)
  ctBs : List (BitVec 8)
  ourOpkKp : Option KeyPair
  selfSess : Bool
  physAvail : Nat
  slotsAvail : Nat
  hsretAl : sretPtr.toNat % 8 = 0
  hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64
  hpa0 : pqxdhAcceptPhysNeed ≤ physAvail
  hsa0 : pqxdhAcceptSlotsNeed ≤ slotsAvail
  hro400 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom pl
  hro4d0 : ctx ⊢ RODataAtomLoaded cst16_off4d0Atom pl
  hro362 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl
  hret_err : ∀ (err : SignalProtocolError) (pa sa : Nat),
    acceptRes = .error err →
    physAvail - pqxdhAcceptPhysNeed ≤ pa →
    slotsAvail - pqxdhAcceptSlotsNeed ≤ sa →
    (ctx ∗ PqxdhAcceptResultOwn m.Block sretPtr .full (.error err) ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      m.Heap pa sa) ⊢ tailPost []
  hpost_of_tail : (tailPost [] ∗ ptsToUninit (ab 0) 4856) ⊢ post []
  secCap : Nat := 192
  hsecCap : secCap = 192 ∨ secCap = 160 := by omega

section TailBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl}
  {acceptRes :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
  {dp ep xp : IRCallSpec → Prop}
  {post tailPost : List Val → SepProp}
  {exitHook : Nat → List Val → SepProp → Prop}

theorem PqxdhMutEnv.ab0_bnd
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (off len : Nat) (h : off + len ≤ 4856) :
    (e.ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1 := e.hab_bnd
  have h2 : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  bv_omega

/-- Shorthand `IRReachesExit` over `pqxdhAcceptIR` and `pqxdhAcceptCallees`. -/
abbrev PqxdhMutReaches
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (bid : Nat) (args : List Val) (P : SepProp) : Prop :=
  IRReachesExit pqxdhAcceptIR (pqxdhAcceptCallees pl m dp ep xp) e.ab
    post tailPost exitHook bid args P

/-- `B59 [secBuf, e.secCap] → B60`: deallocate secret buffer and return. -/
theorem pqxdh_mut_b59_dealloc_ret
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {secBuf : BitVec 64} {pa sa : Nat} {R : SepProp}
    (hsecNe : secBuf ≠ 0#64) (hret : (R ∗ m.Heap pa sa) ⊢ tailPost []) :
    PqxdhMutReaches e 59 [.i64 secBuf, .i64 (BitVec.ofNat 64 e.secCap)]
      (ptsToUninit (e.ab 0) 4856 ∗ ptsToUninit secBuf e.secCap ∗
        m.Block secBuf e.secCap ∗ m.Heap pa sa ∗ R) := by
  ir_enter
  ir_call (freeBlockNoRefundSpec m.Heap m.Block secBuf e.secCap pa sa m.freeStackNeed)
  · ir_steps; ir_enter; ir_ret
    · sep_rw [hret]; exact Entails.trans (by sep_perm) e.hpost_of_tail

/-- `B58 [e.secCap] → B59 → B60`: load `secBuf`, reclaim `ab 0`, dealloc `secCap` B. -/
theorem pqxdh_mut_b58_dealloc_ret
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {secBuf : BitVec 64} {pa sa : Nat} {R : SepProp}
    (hsecNe : secBuf ≠ 0#64) (hret : (R ∗ m.Heap pa sa) ⊢ tailPost []) :
    PqxdhMutReaches e 58 [.i64 (BitVec.ofNat 64 e.secCap)]
      (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToUninit (e.ab 0 + 16#64) 4840 ∗
        ptsToUninit secBuf e.secCap ∗ m.Block secBuf e.secCap ∗ m.Heap pa sa ∗ R) := by
  ir_enter; ir_steps
  ir_sep_apply (forget_u64 (e.ab 0 + 8#64) secBuf)
  ir_sep_apply (uninit_merge (e.ab 0) 8 8 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 16 4840 (by decide))
  exact IRReachesExit.conseq (by sep_frame)
    (pqxdh_mut_b59_dealloc_ret e hsecNe hret)

/-- `B15` (`dh1..3 == 0` error): `B15 → B19 → B24 → B58 → B59 → B60`. -/
theorem pqxdh_mut_b15_dh_err
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {secBuf w2 : BitVec 64} {pa sa : Nat} {p7 : List (BitVec 8)}
    (hp7 : p7.length = 7) (hsecNe : secBuf ≠ 0#64)
    (heval : acceptRes = .error .invalidKeyAgreement)
    (hpa : e.physAvail - pqxdhAcceptPhysNeed ≤ pa)
    (hsa : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa) :
    PqxdhMutReaches e 15
      [.i64 (word64OfBytesLE (3#8 :: p7) 0), .i64 e.sretPtr, .i64 w2]
      (ctx ∗ ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToUninit (e.ab 0 + 16#64) 4840 ∗
        ptsToUninit e.sretPtr 104 ∗ ptsToUninit secBuf e.secCap ∗
        m.Block secBuf e.secCap ∗
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
          e.ourOpkKp e.selfSess ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ m.Heap pa sa) := by
  ir_enter
  rw [trunc32_and_ff_of_head3 p7 hp7]
  ir_branch hgt
  · ir_enter
    ir_branch hne
    · ir_enter
      ir_sep_apply (split_sret104_copy_err e.sretPtr)
      ir_steps
      ir_branch hnz
      · ir_sep_apply (forget_u64 (e.ab 0) (BitVec.ofNat 64 e.secCap))
        ir_materialize_uninit (e.sretPtr + 4#64), pad4, hpad4
        ir_materialize_uninit (e.sretPtr + 24#64), mid32, hmid32
        ir_materialize_uninit (e.sretPtr + 56#64), tail48, htail48
        have hw0 :
            ((8 : BitVec 64) &&& 0xffffffffffff ||| 0x8000000000000000 ||| 2) =
            speTagBaseWord + 10#64 := by decide
        have hw1 : ((0 : BitVec 64) &&& 255) = 0#64 := by decide
        have haddr16 :
            (e.sretPtr + (8 : BitVec 64)) + (8 : BitVec 64) =
              e.sretPtr + 16#64 := by bv_omega
        rw [hw0, hw1, haddr16]
        have hpack := pack_pqxdh_copy_err m.Block e.sretPtr 10
          (speTagBaseWord + 10#64) 0#64 pad4 mid32 tail48 .invalidKeyAgreement
          e.hsret104 hpad4 hmid32 htail48 rfl (by decide) (fun _ h => h)
          (by decide)
        ir_sep_apply hpack
        exact IRReachesExit.conseq (by sep_frame)
          (pqxdh_mut_b58_dealloc_ret e
            (R := ctx ∗
              PqxdhAcceptResultOwn m.Block e.sretPtr .full
                (.error .invalidKeyAgreement) ∗
              RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
                e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub
                e.kpkSec e.ourOpkKp e.selfSess ∗
              RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs)
            hsecNe (Entails.trans (by sep_perm)
              (e.hret_err .invalidKeyAgreement pa sa heval hpa hsa)))
      · exfalso; rcases e.hsecCap with hc | hc <;> rw [hc] at hnz <;> revert hnz <;> decide
    · exfalso; revert hne; decide
  · exfalso; revert hgt; decide

/-- `B32` (`dh4 == 0` error): `B32 → B49 → B53 → B54 → B58 → B59 → B60`. -/
theorem pqxdh_mut_b32_dh4_err
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {secBuf w2 : BitVec 64} {pa sa : Nat} {p7 : List (BitVec 8)}
    (hp7 : p7.length = 7) (hsecNe : secBuf ≠ 0#64)
    (heval : acceptRes = .error .invalidKeyAgreement)
    (hpa : e.physAvail - pqxdhAcceptPhysNeed ≤ pa)
    (hsa : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa) :
    PqxdhMutReaches e 32
      [.i64 (word64OfBytesLE (3#8 :: p7) 0), .i64 w2, .i64 e.sretPtr]
      (ctx ∗ ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToUninit (e.ab 0 + 16#64) 4840 ∗
        ptsToUninit e.sretPtr 104 ∗ ptsToUninit secBuf e.secCap ∗
        m.Block secBuf e.secCap ∗
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
          e.ourOpkKp e.selfSess ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ m.Heap pa sa) := by
  ir_enter
  rw [trunc32_and_ff_of_head3 p7 hp7]
  ir_branch hgt
  · ir_enter
    ir_branch hne
    · ir_enter; ir_enter
      ir_sep_apply (split_sret104_copy_err e.sretPtr)
      ir_steps
      ir_branch hnz
      · ir_sep_apply (forget_u64 (e.ab 0) (BitVec.ofNat 64 e.secCap))
        ir_materialize_uninit (e.sretPtr + 4#64), pad4, hpad4
        ir_materialize_uninit (e.sretPtr + 24#64), mid32, hmid32
        ir_materialize_uninit (e.sretPtr + 56#64), tail48, htail48
        have hw0 :
            ((8 : BitVec 64) &&& 0xffffffffffff ||| 0x8000000000000000 ||| 2) =
            speTagBaseWord + 10#64 := by decide
        have hw1 : ((0 : BitVec 64) &&& 255) = 0#64 := by decide
        have haddr16 :
            (e.sretPtr + (8 : BitVec 64)) + (8 : BitVec 64) =
              e.sretPtr + 16#64 := by bv_omega
        rw [hw0, hw1, haddr16]
        have hpack := pack_pqxdh_copy_err m.Block e.sretPtr 10
          (speTagBaseWord + 10#64) 0#64 pad4 mid32 tail48 .invalidKeyAgreement
          e.hsret104 hpad4 hmid32 htail48 rfl (by decide) (fun _ h => h)
          (by decide)
        ir_sep_apply hpack
        exact IRReachesExit.conseq (by sep_frame)
          (pqxdh_mut_b58_dealloc_ret e
            (R := ctx ∗
              PqxdhAcceptResultOwn m.Block e.sretPtr .full
                (.error .invalidKeyAgreement) ∗
              RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
                e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub
                e.kpkSec e.ourOpkKp e.selfSess ∗
              RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs)
            hsecNe (Entails.trans (by sep_perm)
              (e.hret_err .invalidKeyAgreement pa sa heval hpa hsa)))
      · exfalso; rcases e.hsecCap with hc | hc <;> rw [hc] at hnz <;> revert hnz <;> decide
    · exfalso; revert hne; decide
  · exfalso; revert hgt; decide

/-- `B57` (ciphertext header error): writes `SignalProtocolError` and exits via
`B58 → B59 → B60`. -/
theorem pqxdh_mut_b57_ct_err
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {secBuf w1 : BitVec 64} {tag pa sa : Nat} {err : SignalProtocolError}
    (hsecNe : secBuf ≠ 0#64) (heval : acceptRes = .error err)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23)
    (hmatch : ∀ rv : SpeRuntimeVal,
      (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err)
    (hpa : e.physAvail - pqxdhAcceptPhysNeed ≤ pa)
    (hsa : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa) :
    PqxdhMutReaches e 57
      [.i64 e.sretPtr, .i64 (speTagBaseWord + BitVec.ofNat 64 tag), .i64 w1]
      (ctx ∗ ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToUninit (e.ab 0 + 16#64) 4840 ∗
        ptsToUninit e.sretPtr 104 ∗ ptsToUninit secBuf e.secCap ∗
        m.Block secBuf e.secCap ∗
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
          e.ourOpkKp e.selfSess ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ m.Heap pa sa) := by
  ir_enter
  ir_sep_apply (split_sret104_ct_err e.sretPtr)
  ir_steps
  ir_branch hze
  · exfalso; rcases e.hsecCap with hc | hc <;> rw [hc] at hze <;> revert hze <;> decide
  · ir_sep_apply (forget_u64 (e.ab 0) (BitVec.ofNat 64 e.secCap))
    ir_materialize_uninit (e.sretPtr + 4#64), pad4, hpad4
    ir_materialize_uninit (e.sretPtr + 32#64), mid24, hmid24
    ir_materialize_uninit (e.sretPtr + 56#64), tail48, htail48
    have haddr16 :
        (e.sretPtr + (8 : BitVec 64)) + (8 : BitVec 64) =
          e.sretPtr + 16#64 := by bv_omega
    have hmerge32 :
        (ptsToU64 (e.sretPtr + 24#64) .full 1568#64 ∗
          ptsTo (e.sretPtr + 32#64) .full mid24) =
        ptsTo (e.sretPtr + 24#64) .full (leBytes64 1568#64 ++ mid24) := by
      unfold ptsToU64
      rw [ptsTo_append (addr := e.sretPtr + 24#64) (bs1 := leBytes64 1568#64)
            (bs2 := mid24) (by simp [hmid24]),
          show (leBytes64 1568#64).length = 8 by simp,
          show (e.sretPtr + 24#64) + 8#64 = e.sretPtr + 32#64 by bv_omega]
    have hpack := pack_pqxdh_copy_err m.Block e.sretPtr tag
      (speTagBaseWord + BitVec.ofNat 64 tag) w1 pad4
      (leBytes64 1568#64 ++ mid24) tail48 err e.hsret104 hpad4
      (by simp [hmid24]) htail48 rfl hcopy hmatch hne23
    rw [haddr16]; ir_sep_rw [hmerge32]
    ir_sep_apply hpack
    exact IRReachesExit.conseq (by sep_frame)
      (pqxdh_mut_b58_dealloc_ret e
        (R := ctx ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full (.error err) ∗
          RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
            e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
            e.ourOpkKp e.selfSess ∗
          RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs)
        hsecNe (Entails.trans (by sep_perm) (e.hret_err err pa sa heval hpa hsa)))

/-- `B6 [sretPtr] → B7 → B60`: non-canonical key error
(`invalidMessage .preKey .decryptionFailed`). -/
theorem pqxdh_mut_b6_not_canonical
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (heval : acceptRes = .error (.invalidMessage .preKey .decryptionFailed)) :
    PqxdhMutReaches e 6 [.i64 e.sretPtr]
      (ctx ∗ ptsToUninit (e.ab 0) 4856 ∗ ptsToUninit e.sretPtr 104 ∗
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
          e.ourOpkKp e.selfSess ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗
        m.Heap e.physAvail e.slotsAvail) := by
  ir_enter
  ir_call rustNoAllocShimSpec
  ir_steps
  have h28_le := malloc28_le_pqxdhAcceptNeed
  ir_call (rdlAllocSpec m.Heap m.Block e.physAvail e.slotsAvail
    m.mallocStackNeed) with buf28
  · ir_pure_left ⟨hbufNe, _, _, hbufBnd⟩
    ir_steps
    ir_branch hoom
    · exfalso; simp [hbufNe] at hoom
    · ir_enter
      ir_sep_apply (intro_ro_invalidBaseKey_atoms e.hro400 e.hro4d0)
      ir_pure_left ⟨hro1Bnd, hro2Bnd⟩
      rw [pqxdhAcceptCallees_symAddr_11]
      ir_sep_apply (split_sret104_not_can e.sretPtr)
      have hro1_28 :
          lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.length = 28 := by
        decide
      have hro1_sp1 :
          ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id)
            .discarded lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ⊢
          ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id)
            .discarded
            (lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.take 16) ∗
          ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id +
            12#64) .discarded
            (lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.drop 12) := by
        let a400 := lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
        have hdup := pers_dup (ptsTo (pl.atomAddr a400.id) .discarded a400.bytes)
        have hs1 : ptsTo (pl.atomAddr a400.id) .discarded a400.bytes ⊢
            ptsTo (pl.atomAddr a400.id) .discarded (a400.bytes.take 16) := by
          conv_lhs => rw [← List.take_append_drop 16 a400.bytes]
          rw [ptsTo_append (by simp [a400, hro1_28])]
          exact AtomSep.sepConj_elim_left _ _
        have hs2 : ptsTo (pl.atomAddr a400.id) .discarded a400.bytes ⊢
            ptsTo (pl.atomAddr a400.id + 12#64) .discarded
              (a400.bytes.drop 12) := by
          conv_lhs => rw [← List.take_append_drop 12 a400.bytes]
          rw [ptsTo_append (by simp [a400, hro1_28]),
            show (a400.bytes.take 12).length = 12 by simp [a400, hro1_28]]
          exact AtomSep.sepConj_elim_right _ _
        exact Entails.trans (Entails.of_eq hdup) (sepConj_mono hs1 hs2)
      ir_sep_apply hro1_sp1
      ir_sep_apply (uninit_split buf28 16 12 (by decide))
      ir_steps
      rw [pqxdhAcceptCallees_symAddr_12]
      ir_steps
      set w0 := word128OfBytesLE
        (lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.take 16) 0
      set w1 := word128OfBytesLE
        (lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.drop 12) 0
      ir_materialize_uninit (e.sretPtr + 4#64), pad4, hpad4
      ir_materialize_uninit (e.sretPtr + 41#64), tail15, htail15
      ir_materialize_uninit (e.sretPtr + 56#64), tail48, htail48
      ir_enter; ir_ret
      · set strBs := (leBytes128 w0).take 12 ++ leBytes128 w1
        have hstr28 : strBs.length = 28 := by
          dsimp only [strBs]
          rw [List.length_append, List.length_take,
            AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes128_length]
          decide
        have hcst4d0 : leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0) =
            leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 28#64 := by decide
        have hmerge28 :
            ptsTo buf28 .full ((leBytes128 w0).take 12) ∗
            ptsTo (buf28 + 12#64) .full (leBytes128 w1) ⊢
              ptsTo buf28 .full strBs := by
          dsimp only [strBs]
          have hl12 : ((leBytes128 w0).take 12).length = 12 := by
            rw [List.length_take, AtomSep.Pure.leBytes128_length]; decide
          rw [ptsTo_append (addr := buf28) (bs1 := (leBytes128 w0).take 12)
                (bs2 := leBytes128 w1)
                (by rw [hl12, AtomSep.Pure.leBytes128_length]; decide), hl12]
          exact Entails.rfl
        have hpack :
            (ptsToU32 e.sretPtr .full 1#32 ∗
              ptsTo (e.sretPtr + 4#64) .full pad4 ∗
              ptsTo (e.sretPtr + 8#64) .full
                (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0)) ∗
              ptsToU64 (e.sretPtr + 24#64) .full buf28 ∗
              ptsToU64 (e.sretPtr + 32#64) .full 28#64 ∗
              ptsToU8 (e.sretPtr + 40#64) .full 3#8 ∗
              ptsTo (e.sretPtr + 41#64) .full tail15 ∗
              ptsTo (e.sretPtr + 56#64) .full tail48 ∗
              ptsTo buf28 .full strBs ∗ m.Block buf28 28) ⊢
            PqxdhAcceptResultOwn m.Block e.sretPtr .full
              (.error (.invalidMessage .preKey .decryptionFailed)) := by
          rw [hcst4d0]
          dsimp only [PqxdhAcceptResultOwn, SignalProtocolErrorOwn]
          refine Entails.trans ?_ (sepExists_intro _ pad4)
          refine Entails.trans ?_ (sepExists_intro _ tail48)
          rw [pure_eq_emp ⟨e.hsret104, hpad4, htail48⟩, emp_sepConj]
          have hspe :
              (ptsTo (e.sretPtr + 8#64) .full
                  (leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 28#64) ∗
                ptsToU64 (e.sretPtr + 24#64) .full buf28 ∗
                ptsToU64 (e.sretPtr + 32#64) .full 28#64 ∗
                ptsToU8 (e.sretPtr + 40#64) .full 3#8 ∗
                ptsTo (e.sretPtr + 41#64) .full tail15 ∗
                ptsTo buf28 .full strBs ∗ m.Block buf28 28) ⊢
              ∃ₛ rv : SpeRuntimeVal,
                ⌜SpeMatchesModel rv (.invalidMessage .preKey .decryptionFailed)⌝ ∗
                SignalProtocolErrorValOwn m.Block (e.sretPtr + 8#64) .full rv := by
            refine Entails.trans ?_
              (sepExists_intro _ (.withString 24 strBs (3#8 :: tail15)))
            dsimp only [SignalProtocolErrorValOwn, SpeMatchesModel]
            rw [pure_eq_emp (⟨strBs, tail15, htail15, rfl⟩ :
                  ∃ strBytes tail15_1, tail15_1.length = 15 ∧
                    SpeRuntimeVal.withString 24 strBs (3#8 :: tail15) =
                      SpeRuntimeVal.withString 24 strBytes
                        (LibsignalBinary.Proofs.Protocol.DefsLayout.messageTypeByte
                          .preKey :: tail15_1)),
                emp_sepConj,
                pure_eq_emp ⟨by have := e.hsret104; bv_omega,
                  by decide, by simp [htail15]⟩, emp_sepConj]
            have hvec :
                (ptsToU64 (e.sretPtr + 16#64) .full 28#64 ∗
                  ptsToU64 (e.sretPtr + 24#64) .full buf28 ∗
                  ptsToU64 (e.sretPtr + 32#64) .full 28#64 ∗
                  ptsTo buf28 .full strBs ∗ m.Block buf28 28) ⊢
                RustVecU8Own m.Block (e.sretPtr + 16#64) .full strBs := by
              dsimp only [RustVecU8Own]
              refine Entails.trans ?_ (sepExists_intro _ 28)
              refine Entails.trans ?_ (sepExists_intro _ buf28)
              simp only [hstr28, show ¬(28 = 0) by decide, ↓reduceIte,
                Nat.sub_self, ptsToUninit_zero, BitVec.add_assoc,
                BitVec.reduceAdd]
              rw [pure_eq_emp ⟨by have := e.hsret104; bv_omega, Nat.le_refl 28,
                by decide, hbufNe, hbufBnd⟩, emp_sepConj]
              sep_perm
            rw [ptsTo_append (addr := e.sretPtr + 8#64) (bs1 := leBytes64 _)
                  (bs2 := leBytes64 28#64) (by simp),
                show (leBytes64 (speTagBaseWord + 24#64)).length = 8 by simp,
                show (e.sretPtr + 8#64) + 8#64 = e.sretPtr + 16#64 by bv_omega,
                show (3#8 :: tail15) = [3#8] ++ tail15 from rfl,
                ptsTo_append (addr := (e.sretPtr + 8#64) + 32#64)
                  (bs1 := [3#8]) (bs2 := tail15) (by simp [htail15]),
                show ([3#8] : List (BitVec 8)).length = 1 from rfl,
                show (e.sretPtr + 8#64) + 32#64 = e.sretPtr + 40#64 by bv_omega,
                show (e.sretPtr + 40#64) + 1#64 = e.sretPtr + 41#64 by bv_omega]
            change (ptsToU64 (e.sretPtr + 8#64) .full (speTagBaseWord + 24#64) ∗
                ptsToU64 (e.sretPtr + 16#64) .full 28#64) ∗ _ ⊢ _
            sep_rw [hvec]; sep_frame
          rw [show e.sretPtr + 56#64 = e.sretPtr + 0x38#64 from rfl]
          sep_rw [hspe]; sep_frame
        sep_rw [hmerge28]; sep_rw [hpack]
        have hres := e.hret_err (.invalidMessage .preKey .decryptionFailed)
          (e.physAvail - mallocPhysCost 28) (e.slotsAvail - mallocSlotsCost 28)
          heval (by omega) (by omega)
        sep_rw [hres]
        refine Entails.trans (by sep_perm :
          _ ⊢ (tailPost [] ∗ ptsToUninit (e.ab 0) 4856) ∗ _)
          (Entails.trans (AtomSep.sepConj_elim_left _ _) e.hpost_of_tail)
  · exact ⟨by decide, by decide, by decide, by decide,
      Nat.le_trans h28_le.1 e.hpa0, Nat.le_trans h28_le.2 e.hsa0⟩

/-- `B37..B40`: ciphertext header validation (`b0 = 8#8`, `length = 1569`,
`kpkSec.length = 3168`) handing off to `hb41` at `B41` or returning via
`B57 → B58 → B59 → B60`. -/
theorem pqxdh_mut_b37_ct_stage
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {secBuf : BitVec 64} {secPre : List (BitVec 8)} {pa sa : Nat}
    (hsecNe : secBuf ≠ 0#64) (hsecPre_le : secPre.length ≤ e.secCap)
    (heval_nil : e.ctBs = [] → acceptRes = .error .noKeyTypeIdentifier)
    (heval_badType : ∀ b0 ctRest, e.ctBs = b0 :: ctRest → b0 ≠ 8#8 →
      acceptRes = .error (.badKeyType b0))
    (heval_badLen : ∀ ctRest, e.ctBs = 8#8 :: ctRest →
      (8#8 :: ctRest).length ≠ 1569 →
      acceptRes = .error (.badKeyLength e.ctBs.length))
    (hpa_end : e.physAvail - pqxdhAcceptPhysNeed ≤ pa - mallocPhysCost 32)
    (hsa_end : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa - mallocSlotsCost 32)
    (hb41 : ∀ (ctPtr : BitVec 64) (ctRest : List (BitVec 8)),
      e.ctBs = 8#8 :: ctRest → ctRest.length = 1568 →
      e.ctBoxPtr.toNat + 16 ≤ 2 ^ 64 →
      ctPtr ≠ 0#64 → ctPtr.toNat + 1569 ≤ 2 ^ 64 →
      PqxdhMutReaches e 41 [.i64 e.paramsPtr, .i64 ctPtr, .i64 e.sretPtr]
        (ctx ∗ ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 e.secCap) ∗
          ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
          ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 secPre.length) ∗
          ptsToUninit (e.ab 0 + 24#64) 4832 ∗
          ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf .full secPre ∗
          ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length)
            (e.secCap - secPre.length) ∗
          m.Block secBuf e.secCap ∗
          RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
            e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
            e.ourOpkKp e.selfSess ∗
          ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗
          ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
          ptsTo ctPtr e.dqCt (8#8 :: ctRest) ∗
          (if e.dqCt = .full then m.Block ctPtr 1569 else emp) ∗
          m.Heap pa sa)) :
    PqxdhMutReaches e 37 [.i64 e.paramsPtr, .i64 e.sretPtr]
      (ctx ∗ ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 secPre.length) ∗
        ptsToUninit (e.ab 0 + 24#64) 4832 ∗
        ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf .full secPre ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length)
          (e.secCap - secPre.length) ∗
        m.Block secBuf e.secCap ∗
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
          e.ourOpkKp e.selfSess ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗
        m.Heap pa sa) := by
  have hforget_sec :
      (ptsTo secBuf .full secPre ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length)
          (e.secCap - secPre.length)) ⊢ |==> ptsToUninit secBuf e.secCap := by
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full secBuf secPre)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    have hm := uninit_merge secBuf secPre.length (e.secCap - secPre.length)
      (by rcases e.hsecCap with hc | hc <;> omega)
    simpa [Nat.add_sub_of_le hsecPre_le] using hm
  ir_enter
  dsimp only [RecipientParamsOwn, RustBoxSliceOwn]
  ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
  ir_exists ctPtr; ir_pure_left ⟨hctBox16, hctLt63, hctNe, hctBnd⟩
  ir_steps
  have hrepackPar :
      (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
        KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
        IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
        PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
        KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
        ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
        OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
        ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
        ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ⊢
      RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
        e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
        e.ourOpkKp e.selfSess := by
    dsimp only [RecipientParamsOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad6)
    exact pure_sepConj_intro_left ⟨hpar304, hpad6⟩ Entails.rfl
  cases hct : e.ctBs with
  | nil =>
    ir_branch hlen0
    · ir_enter
      ir_sep_apply (forget_u64 (e.ab 0 + 16#64) (BitVec.ofNat 64 secPre.length))
      ir_sep_apply hforget_sec
      ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 4832 (by decide))
      ir_sep_apply hrepackPar
      ir_sep_apply (show (ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗
          ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 0#64) ⊢
          RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs by
        rw [hct]; dsimp only [RustBoxSliceOwn]
        refine Entails.trans ?_ (sepExists_intro _ ctPtr)
        simp only [List.length_nil, ↓reduceIte]
        exact pure_sepConj_intro_left
          ⟨hctBox16, by decide, hctNe, by rw [hct] at hctBnd; exact hctBnd⟩
          (by sep_frame))
      have htag7 : (9223372036854775815#64 : BitVec 64) =
          speTagBaseWord + 7#64 := by decide
      rw [htag7]
      exact IRReachesExit.conseq (by sep_frame)
        (pqxdh_mut_b57_ct_err e hsecNe (heval_nil hct) (by decide) (by decide)
          (fun _ h => h) (by omega) (by omega))
    · exfalso; simp at hlen0
  | cons b0 ctRest =>
    have hct_nz : (b0 :: ctRest).length ≠ 0 := by simp
    have hct_lt64 : (b0 :: ctRest).length < 2 ^ 64 := by
      rw [hct] at hctLt63; omega
    ir_branch hlen0
    · exfalso
      simp only [beq_iff_eq] at hlen0
      have ht := congrArg BitVec.toNat hlen0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hct_lt64] at ht; simp at ht
    · simp only [hct_nz, ↓reduceIte]
      have hsplit_b0 : ptsTo ctPtr e.dqCt (b0 :: ctRest) =
          (ptsToU8 ctPtr e.dqCt b0 ∗ ptsTo (ctPtr + 1#64) e.dqCt ctRest) := by
        have h := ptsTo_append (addr := ctPtr) (dq := e.dqCt) (bs1 := [b0])
          (bs2 := ctRest)
          (by rw [hct] at hctBnd
              simp only [List.length_cons, List.length_nil] at hctBnd ⊢; omega)
        simpa [ptsToU8] using h
      have hrepackCt :
          (ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗
            ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt
              (BitVec.ofNat 64 (b0 :: ctRest).length) ∗
            ptsTo ctPtr e.dqCt (b0 :: ctRest) ∗
            (if e.dqCt = .full then m.Block ctPtr (b0 :: ctRest).length
             else emp)) ⊢
          RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs := by
        rw [hct]; dsimp only [RustBoxSliceOwn]
        refine Entails.trans ?_ (sepExists_intro _ ctPtr)
        simp only [hct_nz, ↓reduceIte]
        exact pure_sepConj_intro_left
          ⟨hctBox16, by rw [hct] at hctLt63; exact hctLt63, hctNe,
           by rw [hct] at hctBnd; exact hctBnd⟩ (by sep_frame)
      ir_enter; ir_sep_rw [hsplit_b0]; ir_steps
      by_cases hb0 : b0 = 8#8
      · subst hb0
        ir_branch hne8
        · exfalso; revert hne8; decide
        · ir_enter
          by_cases hlen1569 : (8#8 :: ctRest).length = 1569
          · have hlen_bv : BitVec.ofNat 64 (8#8 :: ctRest).length = 0x621#64 := by
              rw [hlen1569]
            rw [hlen_bv]
            ir_branch hne1569
            · exfalso; revert hne1569; decide
            · ir_enter
              have hopen_kem :
                  KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP
                    e.kpkPub e.kpkSec ⊢
                  ⌜(e.paramsPtr + 0xc0#64).toNat + 32 ≤ 2 ^ 64 ∧
                    e.kpkPub.length = 1568 ∧ e.kpkSec.length = 3168⌝ ∗
                  RustBoxSliceOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP
                    e.kpkPub ∗
                  (∃ₛ kpkSecPtr : BitVec 64,
                    ⌜(e.paramsPtr + 208#64).toNat + 16 ≤ 2 ^ 64 ∧
                      e.kpkSec.length < 2 ^ 63 ∧ kpkSecPtr ≠ 0#64 ∧
                      kpkSecPtr.toNat + e.kpkSec.length ≤ 2 ^ 64⌝ ∗
                    ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecPtr ∗
                    ptsToU64 (e.paramsPtr + 216#64) e.dqP
                      (BitVec.ofNat 64 e.kpkSec.length) ∗
                    (if e.kpkSec.length = 0 then emp else
                      ptsTo kpkSecPtr e.dqP e.kpkSec ∗
                      if e.dqP = .full then m.Block kpkSecPtr e.kpkSec.length
                      else emp)) := by
                dsimp only [KemKeyPairOwn, RustBoxSliceOwn]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                exact Entails.rfl
              ir_sep_apply hopen_kem
              ir_pure_left ⟨hkem, hkpkPub, hkpkSec⟩
              ir_exists kpkSecPtr
              ir_pure_left ⟨hkSecBox, hkSecLt63, hkSecNe, hkSecBnd⟩
              simp only [hkpkSec]
              ir_steps
              ir_branch hne3168
              · exfalso; revert hne3168; decide
              · have hctRestLen : ctRest.length = 1568 := by
                  simp only [List.length_cons] at hlen1569; omega
                ir_sep_rw [← hsplit_b0]
                ir_sep_apply (show (ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecPtr ∗
                    ptsToU64 (e.paramsPtr + 216#64) e.dqP 3168#64 ∗
                    (if 3168 = 0 then emp else ptsTo kpkSecPtr e.dqP e.kpkSec ∗
                      if e.dqP = .full then m.Block kpkSecPtr 3168 else emp)) ⊢
                    RustBoxSliceOwn m.Block ((e.paramsPtr + 0xc0#64) + 16#64)
                      e.dqP e.kpkSec by
                  dsimp only [RustBoxSliceOwn]
                  refine Entails.trans ?_ (sepExists_intro _ kpkSecPtr)
                  simp only [BitVec.add_assoc, BitVec.reduceAdd, hkpkSec]
                  exact pure_sepConj_intro_left
                    ⟨hkSecBox, hkpkSec ▸ hkSecLt63, hkSecNe, hkpkSec ▸ hkSecBnd⟩
                    (by sep_frame))
                ir_sep_apply (show (RustBoxSliceOwn m.Block (e.paramsPtr + 0xc0#64)
                      e.dqP e.kpkPub ∗
                    RustBoxSliceOwn m.Block ((e.paramsPtr + 0xc0#64) + 16#64)
                      e.dqP e.kpkSec) ⊢
                    KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP
                      e.kpkPub e.kpkSec by
                  dsimp only [KemKeyPairOwn]
                  exact pure_sepConj_intro_left ⟨hkem, hkpkPub, hkpkSec⟩
                    Entails.rfl)
                ir_sep_apply hrepackPar
                rw [hlen1569]
                exact IRReachesExit.conseq (by sep_frame)
                  (hb41 ctPtr ctRest hct hctRestLen hctBox16 hctNe
                    (by rw [hct, hlen1569] at hctBnd; exact hctBnd))
          · have hne_bv : BitVec.ofNat 64 (8#8 :: ctRest).length ≠ 0x621#64 := by
              intro heq; have ht := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hct_lt64] at ht
              exact hlen1569 ht
            ir_branch_bv hne1569
            · ir_enter
              ir_sep_rw [← hsplit_b0]
              ir_sep_apply (forget_u64 (e.ab 0 + 16#64)
                (BitVec.ofNat 64 secPre.length))
              ir_sep_apply hforget_sec
              ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 4832 (by decide))
              ir_sep_apply hrepackPar; ir_sep_apply hrepackCt
              have htag34 :
                  ((8#64 &&& 281474976710655#64 |||
                    9223372036854775808#64) + 26#64 : BitVec 64) =
                    speTagBaseWord + 34#64 := by decide
              rw [htag34]
              exact IRReachesExit.conseq (by sep_frame)
                (pqxdh_mut_b57_ct_err e hsecNe (heval_badLen ctRest hct hlen1569)
                  (by decide) (by decide) (fun _ h => h) (by omega) (by omega))
            · exfalso; exact hne_bv (by simpa [bne] using hne1569)
      · have hne8_bv : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b0) ≠ 8#64 := by
          intro heq; apply hb0
          have ht := congrArg (BitVec.truncate 8) heq; simpa using ht
        ir_branch_bv hne8
        · ir_enter
          ir_sep_rw [← hsplit_b0]
          ir_sep_apply (forget_u64 (e.ab 0 + 16#64)
            (BitVec.ofNat 64 secPre.length))
          ir_sep_apply hforget_sec
          ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 4832 (by decide))
          ir_sep_apply hrepackPar; ir_sep_apply hrepackCt
          have htag31 : (9223372036854775839#64 : BitVec 64) =
              speTagBaseWord + 31#64 := by decide
          rw [htag31]
          exact IRReachesExit.conseq (by sep_frame)
            (pqxdh_mut_b57_ct_err e hsecNe (heval_badType b0 ctRest hct hb0)
              (by decide) (by decide) (fun _ h => h) (by omega) (by omega))
        · exfalso; exact hne8_bv (by simpa [bne] using hne8)

/-! ## 4. Post-Decapsulation HKDF Stage (`B41..B46 → B59 → B60`) -/

private theorem split_hmac144_9_single (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 144) :
    ptsTo addr .full bs =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
        ptsTo (addr + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
        ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
        ptsTo (addr + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
        ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
        ptsTo (addr + 96#64) .full (leBytes128 (word128OfBytesLE bs 96)) ∗
        ptsTo (addr + 112#64) .full (leBytes128 (word128OfBytesLE bs 112)) ∗
        ptsTo (addr + 128#64) .full (leBytes128 (word128OfBytesLE bs 128))) := by
  conv_lhs => rw [bytes144_chunks9 bs hlen]
  have hl16 : ∀ k, (leBytes128 k).length = 16 :=
    fun _ => AtomSep.Pure.leBytes128_length _
  simp only [List.append_assoc]
  rw [ptsTo_append (addr := addr) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64 + 16#64)
        (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64)
        (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64)
        (by simp [hl16]), hl16,
      ptsTo_append
        (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64)
        (by simp [hl16]), hl16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_uninit144_9 (addr : BitVec 64) :
    ptsToUninit addr 144 =
      (ptsToUninit addr 16 ∗ ptsToUninit (addr + 16#64) 16 ∗
        ptsToUninit (addr + 32#64) 16 ∗ ptsToUninit (addr + 48#64) 16 ∗
        ptsToUninit (addr + 64#64) 16 ∗ ptsToUninit (addr + 80#64) 16 ∗
        ptsToUninit (addr + 96#64) 16 ∗ ptsToUninit (addr + 112#64) 16 ∗
        ptsToUninit (addr + 128#64) 16) := by
  rw [ptsToUninit_add (addr := addr) (m := 16) (n := 128) (by decide),
      ptsToUninit_add (addr := addr + 16#64) (m := 16) (n := 112) (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64) (m := 16) (n := 96)
        (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64) (m := 16) (n := 80)
        (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64 + 16#64)
        (m := 16) (n := 64) (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64)
        (m := 16) (n := 48) (by decide),
      ptsToUninit_add
        (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64)
        (m := 16) (n := 32) (by decide),
      ptsToUninit_add
        (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64)
        (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_sret104 (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 104 =
      (ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 4#64) 16 ∗
        ptsToUninit (sretPtr + 20#64) 16 ∗ ptsToUninit (sretPtr + 36#64) 16 ∗
        ptsToUninit (sretPtr + 52#64) 16 ∗ ptsToUninit (sretPtr + 68#64) 16 ∗
        ptsToUninit (sretPtr + 84#64) 16 ∗ ptsToUninit (sretPtr + 100#64) 4) := by
  rw [ptsToUninit_add (addr := sretPtr) (m := 4) (n := 100) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64) (m := 16) (n := 84) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64) (m := 16) (n := 68)
        (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64) (m := 16)
        (n := 52) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64 + 16#64)
        (m := 16) (n := 36) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64 + 16#64 + 16#64)
        (m := 16) (n := 20) (by decide),
      ptsToUninit_add
        (addr := sretPtr + 4#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64)
        (m := 16) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_okm96 (addr : BitVec 64) (okm : List (BitVec 8))
    (hokm96 : okm.length = 96) :
    ptsTo addr .full okm =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (addr + 16#64) .full
          (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (addr + 32#64) .full
          (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (addr + 48#64) .full
          (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (addr + 64#64) .full
          (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (addr + 80#64) .full
          (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16))) := by
  have hrk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm96]; omega
  have hck32 : ((okm.drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  have hpqr32 : ((okm.drop 64).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  conv_lhs =>
    rw [split_bytes96 okm hokm96, List.append_assoc,
        ptsTo_append (bs1 := okm.take 32)
          (by rw [hrk32, List.length_append, hck32, hpqr32]; decide), hrk32,
        ptsTo_append (bs1 := (okm.drop 32).take 32)
          (by rw [hck32, hpqr32]; decide), hck32,
        ← leBytes128_pair_of_len32 hrk32, ← leBytes128_pair_of_len32 hck32,
        ← leBytes128_pair_of_len32 hpqr32,
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE (okm.take 32) 0))
          (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append
          (bs1 := leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0))
          (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append
          (bs1 := leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0))
          (by simp [AtomSep.Pure.leBytes128_length])]
    simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc,
      BitVec.reduceAdd, sepConj_assoc]

private theorem pack_sret_ok (mBlock : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (F : ShaCompress) (sec okm : List (BitVec 8))
    (hokm : okm = hkdfExpand F (hkdfExtract F none sec) pqxdhInfoBytes 96)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64) :
    (ptsToU32 sretPtr .full 0#32 ∗
      ptsTo (sretPtr + 4#64) .full
        (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
      ptsTo (sretPtr + 20#64) .full
        (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
      ptsTo (sretPtr + 36#64) .full
        (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
      ptsTo (sretPtr + 52#64) .full
        (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
      ptsTo (sretPtr + 68#64) .full
        (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
      ptsTo (sretPtr + 84#64) .full
        (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
      ptsToU32 (sretPtr + 100#64) .full 0#32) ⊢
    PqxdhAcceptResultOwn mBlock sretPtr .full (.ok (pqxdhDeriveKeys F sec)) := by
  have hokm96 : okm.length = 96 := by
    rw [hokm]; exact hkdfExpand_96_length F _ pqxdhInfoBytes
  have hrk32 : (okm.take 32).length = 32 := by
    rw [List.length_take, hokm96]; omega
  have hck32 : ((okm.drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  have hpqr32 : ((okm.drop 64).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  unfold pqxdhDeriveKeys; dsimp only
  rw [show hkdf F none sec pqxdhInfoBytes 96 = okm from hokm.symm]
  conv =>
    rhs
    dsimp only [PqxdhAcceptResultOwn, HandshakeKeysAt, ChainKeyAt]
    rw [pure_eq_emp hsret104, emp_sepConj,
        pure_eq_emp ⟨by bv_omega, hrk32, hpqr32⟩, emp_sepConj,
        pure_eq_emp (by bv_omega : ((sretPtr + 4#64) + 0x40#64).toNat + 36 ≤ 2 ^ 64),
        emp_sepConj,
        keyToBytes32_bytesToKey32 hck32,
        ← leBytes128_pair_of_len32 hrk32, ← leBytes128_pair_of_len32 hpqr32,
        ← leBytes128_pair_of_len32 hck32,
        ptsTo_append (addr := sretPtr + 4#64)
          (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (addr := (sretPtr + 4#64) + 0x20#64)
          (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (addr := (sretPtr + 4#64) + 0x40#64)
          (by simp [AtomSep.Pure.leBytes128_length])]
    simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc,
      BitVec.reduceAdd, sepConj_assoc]
  exact Entails.rfl

set_option maxHeartbeats 800000 in
/-- Post-decapsulation ML-KEM + HKDF-extract + HKDF-expand stage
(`B41..B46 → B59 → B60`) parameterized by any `acceptRes` satisfying
`acceptRes = .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps e.kpkSec ctRest))`
with `secPre.length = 128 ∨ secPre.length = 160`. -/
theorem pqxdh_mut_b41_to_ret
    {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (e : PqxdhMutEnv ctx m acceptRes (pqxdhMutDp kyberDecaps)
      (pqxdhMutEp F m) (pqxdhMutXp F m) post tailPost exitHook)
    (hdecapsLen : ∀ dk ct,
      dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    {secBuf ctPtr : BitVec 64} {pa sa : Nat} {secPre ctRest : List (BitVec 8)}
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + e.secCap ≤ 2 ^ 64)
    (hct : e.ctBs = 8#8 :: ctRest) (hct1568 : ctRest.length = 1568)
    (hctBox16 : e.ctBoxPtr.toNat + 16 ≤ 2 ^ 64)
    (hctNe : ctPtr ≠ 0#64) (hctBnd : ctPtr.toNat + 1569 ≤ 2 ^ 64)
    (hsecLen_or : secPre.length = e.secCap - 64 ∨ secPre.length = e.secCap - 32)
    (heval_ok : acceptRes =
      .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps e.kpkSec ctRest)))
    (hterm : Kyber1024DecapsTerminates e.kpkSec)
    (hp32 : mallocPhysCost 32 ≤ pa) (hs32 : mallocSlotsCost 32 ≤ sa)
    (hret_ok : (ctx ∗
      PqxdhAcceptResultOwn m.Block e.sretPtr .full acceptRes ∗
      RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
        e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
        e.ourOpkKp e.selfSess ∗
      RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗
      m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)) ⊢ tailPost []) :
    PqxdhMutReaches e 41 [.i64 e.paramsPtr, .i64 ctPtr, .i64 e.sretPtr]
      (ctx ∗ ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 secPre.length) ∗
        ptsToUninit (e.ab 0 + 24#64) 4832 ∗
        ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf .full secPre ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length)
          (e.secCap - secPre.length) ∗
        m.Block secBuf e.secCap ∗
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
          e.ourOpkKp e.selfSess ∗
        ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗
        ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
        ptsTo ctPtr e.dqCt (8#8 :: ctRest) ∗
        (if e.dqCt = .full then m.Block ctPtr 1569 else emp) ∗
        m.Heap pa sa) := by
  have hopen_rp : RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
      e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
      e.ourOpkKp e.selfSess ⊢
      ∃ₛ pad6 : List (BitVec 8),
      ⌜e.paramsPtr.toNat + 304 ≤ 2 ^ 64 ∧ pad6.length = 6⌝ ∗
      IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
      KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
      IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
      PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
      ⌜(e.paramsPtr + 0xc0#64).toNat + 32 ≤ 2 ^ 64 ∧
        e.kpkPub.length = 1568 ∧ e.kpkSec.length = 3168⌝ ∗
      RustBoxSliceOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub ∗
      (∃ₛ kpkSecPtr : BitVec 64,
        ⌜(e.paramsPtr + 0xd0#64).toNat + 16 ≤ 2 ^ 64 ∧
          e.kpkSec.length < 2 ^ 63 ∧ kpkSecPtr ≠ 0#64 ∧
          kpkSecPtr.toNat + e.kpkSec.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 (e.paramsPtr + 0xd0#64) e.dqP kpkSecPtr ∗
        ptsToU64 (e.paramsPtr + 0xd8#64) e.dqP
          (BitVec.ofNat 64 e.kpkSec.length) ∗
        (if e.kpkSec.length = 0 then emp else
          ptsTo kpkSecPtr e.dqP e.kpkSec ∗
          if e.dqP = .full then m.Block kpkSecPtr e.kpkSec.length else emp)) ∗
      ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
      OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
      ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
      ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 := by
    dsimp only [RecipientParamsOwn, KemKeyPairOwn, RustBoxSliceOwn]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact AtomSep.sepExists_mono fun _ => by sep_perm
  ir_enter
  ir_sep_apply hopen_rp
  ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
  ir_pure_left ⟨hkem, hkpkPub, hkpkSec⟩
  ir_exists kpkSecPtr; ir_pure_left ⟨hkSecBox, hkSecLt63, hkSecNe, hkSecBnd⟩
  have hkpk_ne0 : e.kpkSec.length ≠ 0 := by omega
  simp only [hkpk_ne0, ↓reduceIte]
  rcases hk_eq : e.kpkSec with _ | ⟨k0, kTail⟩
  · simp [hk_eq] at hkpkSec
  rcases hct_eq : ctRest with _ | ⟨c0, cTail⟩
  · simp [hct_eq] at hct1568
  have hkTail3167 : kTail.length = 3167 := by
    rw [hk_eq] at hkpkSec; simpa using hkpkSec
  have hcTail1567 : cTail.length = 1567 := by
    rw [hct_eq] at hct1568; simpa using hct1568
  have hsp_kpk : ptsTo kpkSecPtr e.dqP (k0 :: kTail) =
      (ptsToU8 kpkSecPtr e.dqP k0 ∗ ptsTo (kpkSecPtr + 1#64) e.dqP kTail) := by
    have h := ptsTo_append (addr := kpkSecPtr) (dq := e.dqP) (bs1 := [k0])
      (bs2 := kTail) (by simp [hkTail3167])
    simpa [ptsToU8] using h
  have hsp_ct : ptsTo ctPtr e.dqCt (8#8 :: c0 :: cTail) =
      (ptsToU8 ctPtr e.dqCt 8#8 ∗ ptsToU8 (ctPtr + 1#64) e.dqCt c0 ∗
        ptsTo (ctPtr + 2#64) e.dqCt cTail) := by
    have h1 := ptsTo_append (addr := ctPtr) (dq := e.dqCt) (bs1 := [8#8])
      (bs2 := c0 :: cTail) (by simp [hcTail1567])
    have h2 := ptsTo_append (addr := ctPtr + 1#64) (dq := e.dqCt) (bs1 := [c0])
      (bs2 := cTail) (by simp [hcTail1567])
    rw [show (8#8 :: c0 :: cTail) = [8#8] ++ (c0 :: cTail) from rfl, h1,
        show ([8#8] : List (BitVec 8)).length = 1 from rfl,
        show (c0 :: cTail) = [c0] ++ cTail from rfl, h2,
        show ([c0] : List (BitVec 8)).length = 1 from rfl,
        show (ctPtr + 1#64) + 1#64 = ctPtr + 2#64 by bv_omega]
    rfl
  have hsp_stk : ptsToUninit (e.ab 0 + 24#64) 4832 =
      (ptsToUninit (e.ab 0 + 24#64) 1 ∗ ptsToUninit (e.ab 0 + 25#64) 3167 ∗
        ptsToUninit (e.ab 0 + 3192#64) 1 ∗ ptsToUninit (e.ab 0 + 3193#64) 1567 ∗
        ptsToUninit (e.ab 0 + 4760#64) 32 ∗ ptsToUninit (e.ab 0 + 4792#64) 64) := by
    rw [ptsToUninit_add (addr := e.ab 0 + 24#64) (m := 1) (n := 4831) (by decide),
        ptsToUninit_add (addr := e.ab 0 + 24#64 + 1#64) (m := 3167) (n := 1664)
          (by decide),
        ptsToUninit_add (addr := e.ab 0 + 24#64 + 1#64 + 3167#64) (m := 1)
          (n := 1663) (by decide),
        ptsToUninit_add (addr := e.ab 0 + 24#64 + 1#64 + 3167#64 + 1#64)
          (m := 1567) (n := 96) (by decide),
        ptsToUninit_add
          (addr := e.ab 0 + 24#64 + 1#64 + 3167#64 + 1#64 + 1567#64)
          (m := 32) (n := 64) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [hsp_kpk]; ir_sep_rw [hsp_ct]; ir_sep_rw [hsp_stk]
  have hal24 : (e.ab 0 + 24#64).toNat % 16 = 0 := by
    have := e.hab_bnd; have := e.hab_mod16; bv_omega
  have hal3192 : (e.ab 0 + 3192#64).toNat % 16 = 0 := by
    have := e.hab_bnd; have := e.hab_mod16; bv_omega
  ir_steps
  rw [show (e.ab 0 + BitVec.ofInt 64 24) ||| 1#64 = e.ab 0 + 25#64 from by
    rw [show BitVec.ofInt 64 24 = 24#64 from rfl, orr_one_of_align16 _ hal24]
    bv_omega]
  ir_call (memcpyUninitSpec e.dqP kTail)
  · ir_pure_left _; ir_steps
    rw [show (e.ab 0 + BitVec.ofInt 64 3192) ||| 1#64 = e.ab 0 + 3193#64 from by
      rw [show BitVec.ofInt 64 3192 = 3192#64 from rfl,
          orr_one_of_align16 _ hal3192]
      bv_omega]
    ir_call (memcpyUninitSpec e.dqCt cTail)
    · ir_pure_left _; ir_steps
      rw [show BitVec.truncate 8 (BitVec.zeroExtend 32 k0) = k0 by bv_omega,
          show BitVec.truncate 8 (BitVec.zeroExtend 32 c0) = c0 by bv_omega]
      have hm_kpk_stk :
          (ptsToU8 (e.ab 0 + 24#64) .full k0 ∗
            ptsTo (e.ab 0 + 25#64) .full kTail) =
          ptsTo (e.ab 0 + 24#64) .full (k0 :: kTail) := by
        have h := ptsTo_append (addr := e.ab 0 + 24#64) (dq := .full)
          (bs1 := [k0]) (bs2 := kTail) (by simp [hkTail3167])
        simpa [ptsToU8, BitVec.add_assoc] using h.symm
      have hm_ct_stk :
          (ptsToU8 (e.ab 0 + 3192#64) .full c0 ∗
            ptsTo (e.ab 0 + 3193#64) .full cTail) =
          ptsTo (e.ab 0 + 3192#64) .full (c0 :: cTail) := by
        have h := ptsTo_append (addr := e.ab 0 + 3192#64) (dq := .full)
          (bs1 := [c0]) (bs2 := cTail) (by simp [hcTail1567])
        simpa [ptsToU8, BitVec.add_assoc] using h.symm
      ir_sep_rw [hm_kpk_stk]; ir_sep_rw [hm_ct_stk]
      ir_sep_rw [← hsp_kpk]; ir_sep_rw [← hsp_ct]
      ir_sep_apply (show (ptsToU64 (e.paramsPtr + 0xd0#64) e.dqP kpkSecPtr ∗
          ptsToU64 (e.paramsPtr + 0xd8#64) e.dqP
            (BitVec.ofNat 64 (k0 :: kTail).length) ∗
          ptsTo kpkSecPtr e.dqP (k0 :: kTail) ∗
          (if e.dqP = .full then m.Block kpkSecPtr (k0 :: kTail).length
           else emp)) ⊢
          RustBoxSliceOwn m.Block ((e.paramsPtr + 0xc0#64) + 16#64)
            e.dqP e.kpkSec by
        rw [hk_eq]; dsimp only [RustBoxSliceOwn]
        refine Entails.trans ?_ (sepExists_intro _ kpkSecPtr)
        simp only [BitVec.add_assoc, BitVec.reduceAdd, List.length_cons,
          Nat.succ_ne_zero, ↓reduceIte]
        exact pure_sepConj_intro_left
          ⟨hkSecBox, by rw [hk_eq] at hkSecLt63; simpa [List.length_cons] using hkSecLt63,
           hkSecNe, by rw [hk_eq] at hkSecBnd; simpa [List.length_cons] using hkSecBnd⟩
          (by sep_frame))
      ir_sep_apply (show (RustBoxSliceOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP
            e.kpkPub ∗
          RustBoxSliceOwn m.Block ((e.paramsPtr + 0xc0#64) + 16#64) e.dqP
            e.kpkSec) ⊢
          KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP
            e.kpkPub e.kpkSec by
        dsimp only [KemKeyPairOwn]
        exact pure_sepConj_intro_left ⟨hkem, hkpkPub, hkpkSec⟩ Entails.rfl)
      ir_sep_apply (show (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
          KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
          IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
          PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
          KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
          ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
          OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
          ptsToU8 (e.paramsPtr + 0x129#64) e.dqP
            (if e.selfSess then 1#8 else 0#8) ∗
          ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ⊢
          RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
            e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
            e.ourOpkKp e.selfSess by
        dsimp only [RecipientParamsOwn]
        refine Entails.trans ?_ (sepExists_intro _ pad6)
        exact pure_sepConj_intro_left ⟨hpar304, hpad6⟩ Entails.rfl)
      ir_sep_apply (show (ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗
          ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
          ptsTo ctPtr e.dqCt (8#8 :: c0 :: cTail) ∗
          (if e.dqCt = .full then m.Block ctPtr 1569 else emp)) ⊢
          RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs by
        rw [hct, hct_eq]; dsimp only [RustBoxSliceOwn]
        refine Entails.trans ?_ (sepExists_intro _ ctPtr)
        have hlen1569 : (8#8 :: c0 :: cTail).length = 1569 := by simp [hcTail1567]
        simp only [hlen1569, show ¬(1569 = 0) by decide, ↓reduceIte]
        exact pure_sepConj_intro_left ⟨hctBox16, by decide, hctNe, hctBnd⟩
          (by sep_frame))
      ir_call (abiCallSpecSret 2 0 (kyberDecapsTermCallSpec kyberDecaps 65536
          (e.ab 0 + 24#64) (e.ab 0 + 3192#64) (e.ab 0 + 4760#64)
          .full .full (k0 :: kTail) (c0 :: cTail)))
      · have hss32 : (kyberDecaps (k0 :: kTail) (c0 :: cTail)).length = 32 :=
          hdecapsLen _ _ (by simp [hkTail3167]) (by simp [hcTail1567])
        ir_call rustNoAllocShimSpec
        ir_steps
        ir_call (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed) with ssBuf
        · ir_pure_left ⟨hssNe, _, _, hssBnd⟩
          ir_steps
          ir_branch hoom
          · exfalso; simp [hssNe] at hoom
          · set ss := kyberDecaps (k0 :: kTail) (c0 :: cTail)
            have hsp_ss : ptsTo (e.ab 0 + 4760#64) .full ss =
                (ptsTo (e.ab 0 + 4760#64) .full
                    (leBytes128 (word128OfBytesLE ss 0)) ∗
                  ptsTo (e.ab 0 + 4776#64) .full
                    (leBytes128 (word128OfBytesLE ss 16))) := by
              rw [← leBytes128_pair_of_len32 hss32,
                  ptsTo_append (addr := e.ab 0 + 4760#64)
                    (by simp [AtomSep.Pure.leBytes128_length])]
              simp [AtomSep.Pure.leBytes128_length, BitVec.add_assoc]
            ir_enter
            ir_sep_rw [hsp_ss]
            ir_sep_apply (show ptsToUninit ssBuf (BitVec.zeroExtend 64 32#32).toNat ⊢
                ptsToUninit ssBuf 16 ∗ ptsToUninit (ssBuf + 16#64) 16 by
              rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]
              exact uninit_split ssBuf 16 16 (by decide))
            ir_steps
            ir_branch hls
            · exfalso
              rcases e.hsecCap with hc | hc <;> rcases hsecLen_or with h | h <;>
                rw [hc] at h hls <;> rw [h] at hls <;> revert hls <;> decide
            · ir_enter
              ir_sep_rw [show ptsTo ssBuf .full
                  (leBytes128 (word128OfBytesLE
                    (leBytes128 (word128OfBytesLE ss 0)) 0)) =
                  ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ss 0)) by
                rw [AtomSep.Pure.word128OfBytesLE_leBytes128]]
              ir_sep_rw [show ptsTo (ssBuf + 16#64) .full
                  (leBytes128 (word128OfBytesLE
                    (leBytes128 (word128OfBytesLE ss 16)) 0)) =
                  ptsTo (ssBuf + 16#64) .full
                    (leBytes128 (word128OfBytesLE ss 16)) by
                rw [AtomSep.Pure.word128OfBytesLE_leBytes128]]
              have hsp_sec_tail :
                  ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length)
                    (e.secCap - secPre.length) =
                  (ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) 16 ∗
                    ptsToUninit ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64)
                      16 ∗
                    ptsToUninit (secBuf + BitVec.ofNat 64 (secPre.length + 32))
                      (e.secCap - 32 - secPre.length)) := by
                have hadd :
                    ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64) + 16#64 =
                    secBuf + BitVec.ofNat 64 (secPre.length + 32) := by
                  rcases e.hsecCap with hc | hc <;> rcases hsecLen_or with h | h <;>
                    rw [hc] at h <;> rw [h] <;> bv_omega
                rw [show e.secCap - secPre.length =
                        16 + (16 + (e.secCap - 32 - secPre.length)) by
                      rcases e.hsecCap with hc | hc <;> rcases hsecLen_or with h | h <;>
                        omega,
                    ptsToUninit_add (addr := secBuf + BitVec.ofNat 64 secPre.length)
                      (m := 16) (n := 16 + (e.secCap - 32 - secPre.length))
                      (by rcases e.hsecCap with hc | hc <;> rcases hsecLen_or with h | h <;>
                            omega),
                    ptsToUninit_add
                      (addr := (secBuf + BitVec.ofNat 64 secPre.length) + 16#64)
                      (m := 16) (n := e.secCap - 32 - secPre.length)
                      (by rcases e.hsecCap with hc | hc <;> rcases hsecLen_or with h | h <;>
                            omega),
                    hadd]
              ir_sep_rw [hsp_sec_tail]
              ir_steps
              ir_sep_apply (forget_ptsTo ssBuf
                (leBytes128 (word128OfBytesLE ss 0)) 16
                (by simp [AtomSep.Pure.leBytes128_length]))
              ir_sep_apply (forget_ptsTo (ssBuf + 16#64)
                (leBytes128 (word128OfBytesLE ss 16)) 16
                (by simp [AtomSep.Pure.leBytes128_length]))
              ir_sep_apply (uninit_merge ssBuf 16 16 (by decide))
              set pa' := pa - mallocPhysCost 32
              set sa' := sa - mallocSlotsCost 32
              ir_call (freeBlockNoRefundSpec m.Heap m.Block ssBuf 32 pa' sa'
                m.freeStackNeed)
              · ir_sep_apply (forget_ptsTo (e.ab 0 + 24#64) (k0 :: kTail) 3168
                  (by simp [hkTail3167]))
                ir_sep_apply (forget_ptsTo (e.ab 0 + 3192#64) (c0 :: cTail) 1568
                  (by simp [hcTail1567]))
                ir_sep_apply (forget_ptsTo (e.ab 0 + 4760#64)
                  (leBytes128 (word128OfBytesLE ss 0)) 16
                  (by simp [AtomSep.Pure.leBytes128_length]))
                ir_sep_apply (forget_ptsTo (e.ab 0 + 4776#64)
                  (leBytes128 (word128OfBytesLE ss 16)) 16
                  (by simp [AtomSep.Pure.leBytes128_length]))
                ir_sep_apply (uninit_merge_off (e.ab 0) 4760 16 16 (by decide))
                ir_sep_apply (uninit_merge_off (e.ab 0) 4760 32 64 (by decide))
                ir_sep_apply (uninit_split (e.ab 0 + 4760#64) 16 80 (by decide))
                ir_sep_apply (uninit_split (e.ab 0 + 4776#64) 16 64 (by decide))
                ir_sep_apply (uninit_split (e.ab 0 + 4792#64) 16 48 (by decide))
                ir_sep_apply (uninit_split (e.ab 0 + 4808#64) 16 32 (by decide))
                ir_sep_apply (uninit_split (e.ab 0 + 4824#64) 16 16 (by decide))
                ir_sep_apply (uninit_split (e.ab 0 + 24#64) 176 2992 (by decide))
                have hmerge_sec :
                    (ptsTo secBuf .full secPre ∗
                      ptsTo (secBuf + BitVec.ofNat 64 secPre.length) .full
                        (leBytes128 (word128OfBytesLE
                          (leBytes128 (word128OfBytesLE ss 0)) 0)) ∗
                      ptsTo ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64)
                        .full
                        (leBytes128 (word128OfBytesLE
                          (leBytes128 (word128OfBytesLE ss 16)) 0))) ⊢
                    ptsTo secBuf .full (secPre ++ ss) := by
                  rw [AtomSep.Pure.word128OfBytesLE_leBytes128,
                      AtomSep.Pure.word128OfBytesLE_leBytes128]
                  conv_rhs =>
                    rw [← leBytes128_pair_of_len32 hss32,
                        ptsTo_append (addr := secBuf)
                          (by simp only [List.length_append,
                                AtomSep.Pure.leBytes128_length]
                              rcases e.hsecCap with hc | hc <;>
                                rcases hsecLen_or with h | h <;> omega),
                        ptsTo_append (addr := secBuf + BitVec.ofNat 64 secPre.length)
                          (by simp [AtomSep.Pure.leBytes128_length])]
                    simp only [AtomSep.Pure.leBytes128_length]
                  sep_perm
                ir_sep_apply hmerge_sec
                ir_steps
                ir_undef uSalt
                ir_sep_apply (show ctx ⊢ ctx ∗ HkdfSaltMem 0#64 .full none by
                  dsimp only [HkdfSaltMem]; sep_perm)
                have hsec_len_eq :
                    BitVec.ofNat 64 secPre.length + 32#64 =
                      BitVec.ofNat 64 (secPre ++ ss).length := by
                  rw [List.length_append, hss32]
                  rcases e.hsecCap with hc | hc <;>
                    rcases hsecLen_or with h | h <;> rw [hc] at h <;> rw [h] <;> rfl
                ir_call (hkdfExtractSpec F (m.Heap pa' sa') (e.ab 0 + 24#64)
                  0#64 secBuf .full .full none (secPre ++ ss))
                · set prk := hkdfExtractRawBytes F none (secPre ++ ss)
                  have hprk32 : prk.length = 32 :=
                    hkdfExtractRawBytes_length F none (secPre ++ ss)
                  dsimp only [HmacSha256Own, HmacSha256At]
                  ir_exists bufPad
                  ir_pure_left ⟨_, _, hbufPad⟩
                  have h_hmac_addr :
                      ptsTo ((e.ab 0 + 24#64) + 32#64) .full
                        (hmacSha256Bytes F prk [] bufPad) =
                      ptsTo (e.ab 0 + 56#64) .full
                        (hmacSha256Bytes F prk [] bufPad) := by
                    rw [show (e.ab 0 + 24#64) + 32#64 = e.ab 0 + 56#64 by bv_omega]
                  ir_sep_rw [h_hmac_addr]
                  set hmacBs := hmacSha256Bytes F prk [] bufPad
                  have hhmac144 : hmacBs.length = 144 :=
                    hmacSha256Bytes_length F prk [] bufPad hbufPad
                  ir_sep_rw [split_hmac144_9_single (e.ab 0 + 56#64) hmacBs
                    hhmac144]
                  ir_sep_apply (uninit_split (e.ab 0 + 3192#64) 144 1424
                    (by decide))
                  ir_sep_rw [split_uninit144_9 (e.ab 0 + 3192#64)]
                  ir_sep_apply (forget_ptsTo (e.ab 0 + 24#64) prk 32 hprk32)
                  ir_sep_apply (uninit_split (e.ab 0 + 24#64) 16 16 (by decide))
                  ir_sep_apply (forget_ptsTo secBuf (secPre ++ ss)
                    (secPre.length + 32) (by rw [List.length_append, hss32]))
                  ir_sep_apply (uninit_merge secBuf (secPre.length + 32)
                    (e.secCap - 32 - secPre.length)
                    (by rcases e.hsecCap with hc | hc <;>
                          rcases hsecLen_or with h | h <;> omega))
                  rw [show secPre.length + 32 + (e.secCap - 32 - secPre.length) =
                        e.secCap by
                    rcases e.hsecCap with hc | hc <;>
                      rcases hsecLen_or with h | h <;> omega]
                  ir_sep_apply (forget_u64 (e.ab 0) (BitVec.ofNat 64 e.secCap))
                  ir_sep_apply (forget_u64 (e.ab 0 + 8#64) secBuf)
                  ir_sep_apply (forget_u64 (e.ab 0 + 16#64)
                    (BitVec.ofNat 64 secPre.length))
                  ir_sep_apply (uninit_merge (e.ab 0) 8 8 (by decide))
                  ir_sep_apply (uninit_merge (e.ab 0) 16 8 (by decide))
                  ir_steps
                  rw [pqxdhAcceptCallees_symAddr_13]
                  ir_enter; ir_steps
                  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
                  have hpack_hmac :
                      (ptsTo (e.ab 0 + 3192#64) .full
                          (leBytes128 (word128OfBytesLE hmacBs 0)) ∗
                        ptsTo (e.ab 0 + 3208#64) .full
                          (leBytes128 (word128OfBytesLE hmacBs 16)) ∗
                        ptsTo (e.ab 0 + 3224#64) .full
                          (leBytes128 (word128OfBytesLE hmacBs 32)) ∗
                        ptsTo (e.ab 0 + 3240#64) .full
                          (leBytes128 (word128OfBytesLE hmacBs 48)) ∗
                        ptsTo (e.ab 0 + 3256#64) .full
                          (leBytes128 (word128OfBytesLE hmacBs 64)) ∗
                        ptsTo (e.ab 0 + 3272#64) .full
                          (leBytes128 (word128OfBytesLE hmacBs 80)) ∗
                        ptsTo (e.ab 0 + 3288#64) .full
                          (leBytes128 (word128OfBytesLE hmacBs 96)) ∗
                        ptsTo (e.ab 0 + 3304#64) .full
                          (leBytes128 (word128OfBytesLE hmacBs 112)) ∗
                        ptsTo (e.ab 0 + 3320#64) .full
                          (leBytes128 (word128OfBytesLE hmacBs 128))) ⊢
                      HmacSha256At F (e.ab 0 + 3192#64) .full prk [] := by
                    dsimp only [HmacSha256At]
                    refine Entails.trans ?_ (sepExists_intro _ bufPad)
                    rw [show hmacSha256Bytes F prk [] bufPad = hmacBs from rfl,
                        split_hmac144_9_single (e.ab 0 + 3192#64) hmacBs hhmac144]
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]
                    exact pure_sepConj_intro_left
                      ⟨by have := e.hab_bnd; have := e.hab_mod16; bv_omega,
                       e.ab0_bnd 3192 144 (by decide), hbufPad⟩ Entails.rfl
                  ir_sep_apply hpack_hmac
                  ir_sep_apply (forget_ptsTo (e.ab 0 + 4760#64) (leBytes128 0#128)
                    16 (by simp [AtomSep.Pure.leBytes128_length]))
                  ir_sep_apply (forget_ptsTo (e.ab 0 + 4776#64) (leBytes128 0#128)
                    16 (by simp [AtomSep.Pure.leBytes128_length]))
                  ir_sep_apply (forget_ptsTo (e.ab 0 + 4792#64) (leBytes128 0#128)
                    16 (by simp [AtomSep.Pure.leBytes128_length]))
                  ir_sep_apply (forget_ptsTo (e.ab 0 + 4808#64) (leBytes128 0#128)
                    16 (by simp [AtomSep.Pure.leBytes128_length]))
                  ir_sep_apply (forget_ptsTo (e.ab 0 + 4824#64) (leBytes128 0#128)
                    16 (by simp [AtomSep.Pure.leBytes128_length]))
                  ir_sep_apply (forget_ptsTo (e.ab 0 + 4840#64) (leBytes128 0#128)
                    16 (by simp [AtomSep.Pure.leBytes128_length]))
                  ir_sep_apply (uninit_merge_off (e.ab 0) 4760 16 16 (by decide))
                  ir_sep_apply (uninit_merge_off (e.ab 0) 4760 32 16 (by decide))
                  ir_sep_apply (uninit_merge_off (e.ab 0) 4760 48 16 (by decide))
                  ir_sep_apply (uninit_merge_off (e.ab 0) 4760 64 16 (by decide))
                  ir_sep_apply (uninit_merge_off (e.ab 0) 4760 80 16 (by decide))
                  ir_sep_apply (intro_ro_pqxdhInfo_atom e.hro362)
                  ir_pure_left hinfoBnd
                  ir_call (hkdfExpandMultiInfoSpec F (m.Heap pa' sa')
                    (e.ab 0 + 3192#64) (e.ab 0 + 24#64)
                    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
                    (e.ab 0 + 4760#64) .full .full .discarded prk pqxdhInfoBytes 96)
                  · set okm := hkdfExpand F prk pqxdhInfoBytes 96
                    have hokm96 : okm.length = 96 :=
                      hkdfExpand_96_length F prk pqxdhInfoBytes
                    ir_sep_apply (forget_u64 (e.ab 0 + 24#64)
                      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id))
                    ir_sep_apply (forget_u64 (e.ab 0 + 32#64)
                      (BitVec.zeroExtend 64 46#32))
                    ir_sep_apply (uninit_merge_off (e.ab 0) 24 8 8 (by decide))
                    ir_sep_apply (forget_ptsTo (e.ab 0 + 56#64)
                      (leBytes128 (word128OfBytesLE hmacBs 0)) 16
                      (by simp [AtomSep.Pure.leBytes128_length]))
                    ir_sep_apply (forget_ptsTo (e.ab 0 + 72#64)
                      (leBytes128 (word128OfBytesLE hmacBs 16)) 16
                      (by simp [AtomSep.Pure.leBytes128_length]))
                    ir_sep_apply (forget_ptsTo (e.ab 0 + 88#64)
                      (leBytes128 (word128OfBytesLE hmacBs 32)) 16
                      (by simp [AtomSep.Pure.leBytes128_length]))
                    ir_sep_apply (forget_ptsTo (e.ab 0 + 104#64)
                      (leBytes128 (word128OfBytesLE hmacBs 48)) 16
                      (by simp [AtomSep.Pure.leBytes128_length]))
                    ir_sep_apply (forget_ptsTo (e.ab 0 + 120#64)
                      (leBytes128 (word128OfBytesLE hmacBs 64)) 16
                      (by simp [AtomSep.Pure.leBytes128_length]))
                    ir_sep_apply (forget_ptsTo (e.ab 0 + 136#64)
                      (leBytes128 (word128OfBytesLE hmacBs 80)) 16
                      (by simp [AtomSep.Pure.leBytes128_length]))
                    ir_sep_apply (forget_ptsTo (e.ab 0 + 152#64)
                      (leBytes128 (word128OfBytesLE hmacBs 96)) 16
                      (by simp [AtomSep.Pure.leBytes128_length]))
                    ir_sep_apply (forget_ptsTo (e.ab 0 + 168#64)
                      (leBytes128 (word128OfBytesLE hmacBs 112)) 16
                      (by simp [AtomSep.Pure.leBytes128_length]))
                    ir_sep_apply (forget_ptsTo (e.ab 0 + 184#64)
                      (leBytes128 (word128OfBytesLE hmacBs 128)) 16
                      (by simp [AtomSep.Pure.leBytes128_length]))
                    have hforget_hmac :
                        HmacSha256At F (e.ab 0 + 3192#64) .full prk [] ⊢
                        |==> ptsToUninit (e.ab 0 + 3192#64) 144 := by
                      dsimp only [HmacSha256At]
                      exact sepExists_elim fun bp =>
                        pure_sepConj_elim_left fun ⟨_, _, hbp⟩ =>
                          forget_ptsTo _ _ 144
                            (hmacSha256Bytes_length F prk [] bp hbp)
                    ir_sep_apply hforget_hmac
                    ir_sep_apply (uninit_split (e.ab 0 + 3192#64) 16 128
                      (by decide))
                    ir_sep_apply (uninit_split (e.ab 0 + 3208#64) 16 112
                      (by decide))
                    ir_sep_apply (uninit_split (e.ab 0 + 3224#64) 16 96
                      (by decide))
                    ir_sep_apply (uninit_split (e.ab 0 + 3240#64) 16 80
                      (by decide))
                    ir_sep_apply (uninit_split (e.ab 0 + 3256#64) 16 64
                      (by decide))
                    ir_sep_apply (uninit_split (e.ab 0 + 3272#64) 16 48
                      (by decide))
                    ir_sep_rw [split_okm96 (e.ab 0 + 4760#64) okm hokm96]
                    ir_sep_rw [split_sret104 e.sretPtr]
                    simp only [BitVec.add_assoc, show (8 + 8 : Nat) = 16 from rfl,
                      show (24 : BitVec 64) + 16 = 40 from rfl,
                      show (4760 : BitVec 64) + 16 = 4776 from rfl,
                      show (4760 : BitVec 64) + 32 = 4792 from rfl,
                      show (4760 : BitVec 64) + 48 = 4808 from rfl,
                      show (4760 : BitVec 64) + 64 = 4824 from rfl,
                      show (4760 : BitVec 64) + 80 = 4840 from rfl]
                    ir_steps; ir_enter; ir_steps
                    ir_branch h192z
                    · exfalso
                      rcases e.hsecCap with hc | hc <;> rw [hc] at h192z <;>
                        revert h192z <;> decide
                    · ir_enter
                      simp only [AtomSep.Pure.word128OfBytesLE_leBytes128,
                        show (16 + 8 : Nat) = 24 from rfl,
                        show (24 : BitVec 64) + 176 = 200 from rfl,
                        show (3272 : BitVec 64) + 16 = 3288 from rfl,
                        show (3192 : BitVec 64) + 144 = 3336 from rfl]
                      ir_alloca_reclaim (e.ab 0) 4856
                        [24, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2992,
                         16, 16, 16, 16, 16, 16, 48, 1424, 16, 16, 16, 16, 16, 16]
                      have hpack := pack_sret_ok m.Block e.sretPtr F
                        (secPre ++ ss) okm rfl e.hsret104
                      ir_sep_apply hpack
                      have heval_eq : acceptRes =
                          .ok (pqxdhDeriveKeys F (secPre ++ ss)) := by
                        rw [heval_ok, hk_eq, hct_eq]
                      rw [← heval_eq]
                      exact IRReachesExit.conseq (by sep_frame)
                        (pqxdh_mut_b59_dealloc_ret e
                          (R := ctx ∗
                            PqxdhAcceptResultOwn m.Block e.sretPtr .full
                              acceptRes ∗
                            RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr
                              e.dqP e.ourIk e.ourIdSk e.ourSpkKp e.theirIk
                              e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
                            RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗
                            ptsTo (pl.atomAddr
                              lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
                              .discarded pqxdhInfoBytes)
                          hsecNe (Entails.trans (by sep_cancel) hret_ok))
                  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
                  · exact ⟨rfl, rfl, rfl, rfl, by decide, by decide,
                      by have := e.hab_bnd; have := e.hab_mod16; bv_omega,
                      e.ab0_bnd 3192 144 (by decide),
                      e.ab0_bnd 24 16 (by decide), hinfoBnd, by decide,
                      e.ab0_bnd 4760 96 (by decide)⟩
                · exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
                · exact ⟨rfl, rfl, rfl, hsec_len_eq,
                    by have := e.hab_bnd; have := e.hab_mod16; bv_omega,
                    e.ab0_bnd 24 176 (by decide),
                    by rw [List.length_append, hss32]
                       rcases e.hsecCap with hc | hc <;>
                         rcases hsecLen_or with h | h <;>
                         simp only [hc] at h hsecBnd ⊢ <;> omega,
                    by rw [List.length_append, hss32]
                       rcases e.hsecCap with hc | hc <;>
                         rcases hsecLen_or with h | h <;>
                         simp only [hc] at h hsecBnd ⊢ <;> omega⟩
        · exact ⟨by decide, by decide, by decide, by decide, hp32, hs32⟩
      · exact ⟨_, _, _, _, _, _, _, rfl⟩
      · exact ⟨rfl, rfl, rfl, by simp [hkTail3167], by simp [hcTail1567],
          by rw [← hk_eq]; exact hterm,
          e.ab0_bnd 24 3168 (by decide), e.ab0_bnd 3192 1568 (by decide),
          e.ab0_bnd 4760 32 (by decide)⟩
    · exact ⟨by rw [hcTail1567]; rfl, e.ab0_bnd 3193 1567 (by decide),
        by bv_omega⟩
  · exact ⟨by rw [hkTail3167]; rfl, e.ab0_bnd 25 3167 (by decide),
      by rw [hk_eq] at hkSecBnd
         simp only [List.length_cons, hkTail3167] at hkSecBnd; bv_omega⟩

end TailBlocks

end BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
