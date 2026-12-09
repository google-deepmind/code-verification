/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
public import LibsignalBinary.Proofs.Protocol.CryptoHmac
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a
public import LibsignalBinary.Proofs.Protocol.Pqxdh2
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a
public import LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase
public import GeneratedLean.ProtocolAtoms
public import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
public import BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
public import BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAcceptDecomp
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.SessionClone0
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd

/-!
# VDec Proof for `Historical/SmallSubgroup` `<Pqxdh as Handshake>::accept`

Proves `small_subgroup_accept_ok` over the canonical mutant `CodeAtom`
`smallSubgroupAcceptAtom` (`SmallSubgroupAcceptDecomp`) along the straight-line
happy path (`ourOpkKp = none`, non-zero X25519 agreements `DH1..DH3`, valid
1569-byte Kyber ciphertext, 3168-byte Kyber secret key, terminating
decapsulation) — matching the `Historical/SmallSubgroup` witness (`bobSt0` +
`highBitMsg`) without requiring `ProtocolPlacementCore` or bundled
`Protocol*Ctx` contexts.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAccept

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails MachineRegs Reaches SepPersistent SepProp
  StackBelow bupd_frame_r bupd_intro bupd_mono emp emp_sepConj pers_dup ptsTo
  ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsToUninit_add ptsTo_append
  ptsTo_uninit_of_full pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro
)
open AtomSep.ObjLink (
  CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded RelocSite TargetRef
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open CryptoGames.HKDF (hkdf hkdfExpand hkdfExtract)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey ShaCompress
  SignalProtocolError
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.RFC7748 (x25519Ref)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurveAgreementResultOwn privateKeyCalculateAgreementSpec
  privateKeyCalculateAgreementSym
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
  PrivateKeyAt PublicKeyAt RustBoxSliceOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec kyberDecapsTermCallSpec
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.Placement (kyber1024DecapsulateSym)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  HandshakeKeysAt OptKeyPairAt RecipientParamsOwn hkdfExpand_96_length
  pqxdhDeriveKeys pqxdhInfoBytes
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  PqxdhAcceptResultOwn leBytes128_pair_of_len32 split_bytes96
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase (
  forget_ptsTo forget_u64 uninit_merge uninit_merge_off uninit_split
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant (
  pqxdhAcceptSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail (
  pqxdhMutDp pqxdhMutEp pqxdhMutXp
)
open BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAcceptDecomp (
  smallSubgroupAcceptAtom smallSubgroupAcceptHints smallSubgroupAcceptIR
  smallSubgroupAcceptMachCFG smallSubgroupAccept_all64
  smallSubgroupAccept_decompiled
)

private theorem bv64_or_one_of_even (x : BitVec 64) (he : x.toNat % 2 = 0) :
    x ||| 1#64 = x + 1#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have h1 : x.toNat + 1 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt h1]
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero =>
    rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    have h0 : x.toNat % 2 = 0 := he
    have h2 : (x.toNat + 1) % 2 = 1 := by omega
    simp [h0, h2]
  | succ n =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have hdiv : (x.toNat + 1) / 2 = x.toNat / 2 := by omega
    rw [hdiv]
    simp
open VDec.IR (IRCallSpec IRReachesExit Val)
open VDec.Lift (
  CalleeAbiEnv abiCallSpec abiCallSpecSret calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret
  calleeEntryOk_data calleeEnvOfList
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)

/-! ## 1. Pure Evaluator & Happy-Path Precondition -/

/-- Pure `SmallSubgroup` `accept` evaluator (omits `is_canonical` check). -/
def smallSubgroupAcceptEval (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  let dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
  if dh1 == List.replicate 32 0#8 then .error .invalidKeyAgreement
  else
    let dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
    if dh2 == List.replicate 32 0#8 then .error .invalidKeyAgreement
    else
      let dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
      if dh3 == List.replicate 32 0#8 then .error .invalidKeyAgreement
      else
        let secPre : Option (List (BitVec 8)) :=
          match ourOpkKp with
          | none => some (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3)
          | some opk =>
            let dh4 := (x25519Ref opk.privateKey.bytes theirEk.bytes).toList
            if dh4 == List.replicate 32 0#8 then none
            else some (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4)
        match secPre with
        | none => .error .invalidKeyAgreement
        | some pre =>
          match ctBs with
          | [] => .error .noKeyTypeIdentifier
          | b0 :: ctRest =>
            if b0 != 8#8 then .error (.badKeyType b0)
            else if (b0 :: ctRest).length != 1569 then
              .error (.badKeyLength (b0 :: ctRest).length)
            else if kpkSec.length != 3168 then
              .error (.badKeyLength kpkSec.length)
            else .ok (pqxdhDeriveKeys F (pre ++ kyberDecaps kpkSec ctRest))

/-- Happy-path domain for `small_subgroup_accept_ok` (`opk = none`, valid
DH1..DH3, valid 1569B Kyber ciphertext and 3168B secret key). -/
def SmallSubgroupHappyDom (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) : Prop :=
  ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ((x25519Ref ourIdSk.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ourOpkKp = none ∧
  kpkSec.length = 3168 ∧
  ∃ ctRest : List (BitVec 8), ctBs = 8#8 :: ctRest ∧ ctRest.length = 1568

/-! ## 2. Minimal Callee Environment (`SymId 0..9`) -/

/-- Callee environment for `smallSubgroupAcceptIR` (`SymId 0..9`). -/
def smallSubgroupCallees {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)) :
    VDec.IR.CalleeEnv :=
  calleeEnvOfList pl smallSubgroupAcceptMachCFG.symSigs [
    fun s => ∃ pa sa : Nat,
      s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ (ptr : BitVec 64) (sz pa sa : Nat),
      s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr sz pa sa
        m.freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac)
        (sk : PrivateKey) (pk : PublicKey) (pa sa : Nat),
      s = abiCallSpecSret 2 0
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr
          dqSk dqPk sk pk pa sa),
    pqxdhMutDp kyberDecaps,
    fun s => ∃ (dq : Dfrac) (src : List (BitVec 8)),
      s = abiCallSpec 3 1 (memcpyUninitSpec dq src),
    fun _ => False,
    pqxdhMutEp F m,
    pqxdhMutXp F m,
    fun _ => False
  ]

private theorem smallSubgroupCallees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (hnoVen : ∀ off, pl.veneerAt smallSubgroupAcceptAtom.id off = none)
    (halloc : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr sz pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr sz pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hagr : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr
          dqSk dqPk sk pk pa sa))
    (hdecaps : ∀ skP ctP outP dqSk dqCt sk ct,
      AbiCallOk onExit (pl.symAddr kyber1024DecapsulateSym) ctx
        (kyberDecapsTermCallSpec kyberDecaps 65536 skP ctP outP dqSk dqCt sk ct))
    (hmemcpy : ∀ dq src,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src))
    (hexp : ∀ hkdfP infoCellP infoP okmP dqH dqC dqI prk info okmLen pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExpandMultiInfoAtom.id) ctx
        (hkdfExpandMultiInfoSpec F (m.Heap pa sa) hkdfP infoCellP infoP okmP
          dqH dqC dqI prk info okmLen))
    (hext : ∀ outP saltP ikmP dqS dqI salt? ikm pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExtractAtom.id) ctx
        (hkdfExtractSpec F (m.Heap pa sa) outP saltP ikmP dqS dqI salt? ikm)) :
    CalleeAbiEnv onExit smallSubgroupAcceptAtom pl ctx (pqxdhAcceptSubStack m)
      smallSubgroupAcceptMachCFG.symSigs (smallSubgroupCallees pl m F kyberDecaps)
      smallSubgroupAcceptMachCFG.sretSyms := by
  have hnv : ∀ {sym : TargetRef} (r : RelocSite),
      r ∈ smallSubgroupAcceptAtom.relocs →
      (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt smallSubgroupAcceptAtom.id r.offset = none :=
    fun r _ _ _ => hnoVen r.offset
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
      fun _ ⟨ptr, sz, pa, sa, hs⟩ =>
        ⟨_, hs, {},
          by dsimp only [freeBlockNoRefundSpec, pqxdhAcceptSubStack]; omega,
          hdealloc ptr sz pa sa⟩
  | 2 =>
    cases hget
    exact calleeEntryOk_abi (symId := 2) (symName := rustNoAllocShimSym) rfl hnv
      fun _ hs =>
        ⟨_, hs, {},
          by dsimp only [rustNoAllocShimSpec, pqxdhAcceptSubStack]; omega, hshim⟩
  | 3 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 3)
      (symName := privateKeyCalculateAgreementSym) rfl hnv
      fun _ ⟨sr, skp, pkp, dqS, dqP, sk, pk, pa, sa, hs⟩ =>
        ⟨_, hs, {},
          by dsimp only [privateKeyCalculateAgreementSpec, pqxdhAcceptSubStack]
             omega,
          hagr sr skp pkp dqS dqP sk pk pa sa⟩
  | 4 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 4)
      (symName := kyber1024DecapsulateSym) rfl hnv
      fun _ ⟨skP, ctP, outP, dqS, dqC, sk, ct, hs⟩ =>
        ⟨_, hs, {},
          by dsimp only [kyberDecapsTermCallSpec, pqxdhAcceptSubStack]; omega,
          hdecaps skP ctP outP dqS dqC sk ct⟩
  | 5 =>
    cases hget
    exact calleeEntryOk_abi (symId := 5) (symName := "memcpy") rfl hnv
      fun _ ⟨dq, src, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [memcpyUninitSpec, pqxdhAcceptSubStack]; omega,
          hmemcpy dq src⟩
  | 6 => cases hget; exact calleeEntryOk_data
  | 7 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 7)
      (calleeId := hkdfExpandMultiInfoAtom.id) (by decide) hnv
      fun _ ⟨hP, icP, iP, oP, dqH, dqC, dqI, prk, info, okmLen, pa, sa, hs⟩ =>
        ⟨_, hs, {},
          by dsimp only [hkdfExpandMultiInfoSpec, pqxdhAcceptSubStack]; omega,
          hexp hP icP iP oP dqH dqC dqI prk info okmLen pa sa⟩
  | 8 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 8)
      (calleeId := hkdfExtractAtom.id) (by decide) hnv
      fun _ ⟨oP, sP, iP, dqS, dqI, salt?, ikm, pa, sa, hs⟩ =>
        ⟨_, hs, {},
          by dsimp only [hkdfExtractSpec, pqxdhAcceptSubStack]; omega,
          hext oP sP iP dqS dqI salt? ikm pa sa⟩
  | 9 => cases hget; exact calleeEntryOk_data

/-! ## 3. Local Helpers -/

private theorem smallSubgroupCallees_symAddr_9 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m : MallocngIface onExit pl} {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)} :
    (smallSubgroupCallees pl m F kyberDecaps).symAddr 9 =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId := by
  simp [smallSubgroupCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    smallSubgroupAcceptMachCFG, AtomSep.ObjLink.LinkPlacement.targetBase]

private theorem abiCallOk_absorb_ctx {onExit : ProcessOutcome → Prop}
    {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (h : AbiCallOk onExit addr ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => ctx ∗ spec.pre rb
        post := spec.post }) :
    AbiCallOk onExit addr ctx spec := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.mono_pre ?_ (h rb spec.stackNeed hsp (Nat.le_refl _))
  refine Entails.trans (by rw [← pers_dup ctx]; exact Entails.rfl :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp spec.stackNeed ∗ spec.pre rb) ⊢
      (ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp spec.stackNeed ∗ spec.pre rb)
    (by dsimp only; sep_perm)

private theorem intro_ro_pqxdhInfo_atom {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hro362 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId).toNat + 46 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId)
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

private theorem pack_ff32 (secBuf : BitVec 64) :
    (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
      ptsTo (secBuf + 16#64) .full
        (leBytes128 0xffffffffffffffffffffffffffffffff#128)) ⊢
    ptsTo secBuf .full (List.replicate 32 0xff#8) := by
  have h16 : leBytes128 0xffffffffffffffffffffffffffffffff#128 =
      List.replicate 16 0xff#8 := by decide
  rw [h16]
  have h32 : List.replicate 32 (0xff#8 : BitVec 8) =
      List.replicate 16 0xff#8 ++ List.replicate 16 0xff#8 := by decide
  rw [h32, ptsTo_append (by decide), List.length_replicate]
  exact Entails.rfl

private theorem merge_sec_32 (secBuf : BitVec 64) (a b : List (BitVec 8))
    (ha : a.length ≤ 128) (hb : b.length = 32) :
    (ptsTo secBuf .full a ∗
      ptsTo (secBuf + BitVec.ofNat 64 a.length) .full b) ⊢
    ptsTo secBuf .full (a ++ b) := by
  rw [ptsTo_append (by omega)]; exact Entails.rfl

private theorem irReachesCore_of_exitFalse {fn : VDec.IR.IRFn}
    {callees : VDec.IR.CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {bid : Nat} {args : List Val} {P : SepProp}
    (h : IRReachesExit fn callees ab post tailPost (fun _ _ _ => False)
      bid args P) :
    VDec.IR.IRReachesCore fn callees ab post tailPost bid args P := by
  induction h with
  | exit_hook hfalse => exact False.elim hfalse
  | conseq hpre _ ih => exact .conseq hpre ih
  | bupd hupd _ ih => exact .bupd hupd ih
  | pure_left _ ih => exact .pure_left ih
  | exists_left _ ih => exact .exists_left ih
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len ih
  | step_block hblk hwp _ ih => exact .step_block hblk hwp ih

/-! ## 4. Main Happy-Path `AbiCallOk` Theorem -/

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1600000 in
/-- Straight-line happy-path `AbiCallOk` for `Historical/SmallSubgroup`
`smallSubgroupAcceptAtom` (`B0 → B1 → B2 → B3 → B4 → B6 → B7 → B8 → B9 →
B11 → B21 → B22 → B23 → B24 → B31..B40 → B46`). -/
theorem small_subgroup_accept_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (hdecapsLen : ∀ dk ct,
      dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    (hcode : ctx ⊢ CodeAtomLoaded smallSubgroupAcceptAtom pl)
    (hnoVen : ∀ off, pl.veneerAt smallSubgroupAcceptAtom.id off = none)
    (hro362 : ctx ⊢ RODataAtomLoaded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (halloc : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr sz pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr sz pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hagr : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr
          dqSk dqPk sk pk pa sa))
    (hdecaps : ∀ skP ctP outP dqSk dqCt sk ct,
      AbiCallOk onExit (pl.symAddr kyber1024DecapsulateSym) ctx
        (kyberDecapsTermCallSpec kyberDecaps 65536 skP ctP outP dqSk dqCt sk ct))
    (hmemcpy : ∀ dq src,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src))
    (hexp : ∀ hkdfP infoCellP infoP okmP dqH dqC dqI prk info okmLen pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExpandMultiInfoAtom.id) ctx
        (hkdfExpandMultiInfoSpec F (m.Heap pa sa) hkdfP infoCellP infoP okmP
          dqH dqC dqI prk info okmLen))
    (hext : ∀ outP saltP ikmP dqS dqI salt? ikm pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExtractAtom.id) ctx
        (hkdfExtractSpec F (m.Heap pa sa) outP saltP ikmP dqS dqI salt? ikm))
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail : Nat)
    (hhappy : SmallSubgroupHappyDom ourIdSk ourSpkKp theirIk theirEk
      kpkSec ctBs ourOpkKp) :
    AbiCallOk onExit (pl.atomAddr smallSubgroupAcceptAtom.id) ctx
      (pqxdhAcceptSpecOf true
        (smallSubgroupAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk
          kpkSec ctBs ourOpkKp)
        m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess physAvail slotsAvail
        pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
        (4944 + pqxdhAcceptSubStack m)) := by
  rcases hhappy with ⟨hdh1f, hdh2f, hdh3f, hopk, hkpk3168, ctRest, hctEq, hct1568⟩
  apply abiCallOk_absorb_ctx
  have hcallees := smallSubgroupCallees_ok m F kyberDecaps hnoVen halloc hdealloc
    hshim hagr hdecaps hmemcpy hexp hext
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    smallSubgroupAcceptAtom smallSubgroupAcceptMachCFG smallSubgroupAcceptHints
    smallSubgroupAcceptIR (smallSubgroupCallees pl m F kyberDecaps)
    _ 1 0 (pqxdhAcceptSubStack m) hcode smallSubgroupAccept_decompiled
    smallSubgroupAccept_all64 rfl rfl rfl (by dsimp only [pqxdhAcceptSpecOf]; rfl)
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero
      _ _ (by decide))
  intro ab args hallBnd
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
      VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecOf]
    exact VDec.IR.IRReaches.conseq (by sep_perm)
      (VDec.IR.IRReaches.pure_left False.elim)
  · cases v0 <;>
    · dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
        VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecOf]
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (VDec.IR.IRReaches.pure_left False.elim)
  swap
  · cases v0 <;>
    · dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
        VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecOf]
      try (cases v1 <;> dsimp only [VDec.Lift.packArgsAux, Option.elim])
      all_goals
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (VDec.IR.IRReaches.pure_left False.elim)
  · cases v0 with
    | i32 _ | v128 _ | flags _ =>
      dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
        VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecOf]
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (VDec.IR.IRReaches.pure_left False.elim)
    | i64 a8 =>
      cases v1 with
      | i32 _ | v128 _ | flags _ =>
        dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
          VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecOf]
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (VDec.IR.IRReaches.pure_left False.elim)
      | i64 a0 =>
        dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
          VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecOf]
        simp only [
          show ({ x8 := a8 : MachineRegs }.writeReg64 (Arm64.Reg.gpr 0#5) a0).x8 = a8
            from rfl,
          show ({ x8 := a8 : MachineRegs }.writeReg64 (Arm64.Reg.gpr 0#5) a0).x0 = a0
            from rfl]
        have hab_bnd : (ab 0).toNat + 4856 ≤ Arm64.USER_VA_LIMIT :=
          (hallBnd.1 0 4856 rfl).2
        have hab_mod16 : (ab 0).toNat % 16 = 8 := by
          simpa using hallBnd.2 0 8 rfl
        refine VDec.IR.IRReaches.conseq
          (by sep_perm : _ ⊢
            ⌜a8 = sretPtr ∧ a0 = paramsPtr ∧ sretPtr.toNat % 8 = 0 ∧
              sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
              (True → Kyber1024DecapsTerminates kpkSec) ∧
              pqxdhAcceptPhysNeed ≤ physAvail ∧ pqxdhAcceptSlotsNeed ≤ slotsAvail⌝ ∗
            (ctx ∗ ptsToUninit sretPtr 104 ∗
              RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
                ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp
                selfSess ∗
              RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
              m.Heap physAvail slotsAvail ∗
              VDec.IR.allocasUninit ab smallSubgroupAcceptIR.allocas 0)) ?_
        refine VDec.IR.IRReaches.pure_left
          fun ⟨hsretEq, hparEq, hsretAl, hsret104, hterm_imp, hpa0, hsa0⟩ => ?_
        subst a8 a0
        have hterm : Kyber1024DecapsTerminates kpkSec := hterm_imp trivial
        have hab0_bnd : ∀ off len, off + len ≤ 4856 →
            (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
          intro off len h
          have h2 : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
          bv_omega
        refine VDec.IR.IRReaches.conseq
          (by dsimp only [VDec.IR.allocasUninit, smallSubgroupAcceptIR]; sep_perm)
          (irReachesCore_of_exitFalse ?_)
        -- B0: zero [ab 0 + 760], rust_no_alloc_shim, rust_alloc(192, 1)
        ir_enter
        ir_sep_apply (uninit_split (ab 0) 760 4096 (by decide))
        ir_sep_apply (uninit_split (ab 0 + 760#64) 8 4088 (by decide))
        ir_steps
        ir_sep_apply (forget_u64 (ab 0 + 760#64) 0#64)
        ir_sep_apply (uninit_merge (ab 0 + 760#64) 8 4088 (by decide))
        ir_sep_apply (uninit_merge (ab 0) 760 4096 (by decide))
        ir_call rustNoAllocShimSpec
        ir_steps
        ir_call (rdlAllocSpec m.Heap m.Block physAvail slotsAvail
          m.mallocStackNeed) with secBuf
        · ir_pure_left ⟨hsecNe, _, _, hsecBnd⟩
          ir_steps
          ir_branch hsecZ
          · exfalso; simp [hsecNe] at hsecZ
          · -- B1: init secBuf with 0xFF*32, call DH1 = agreement(spkSk, theirIk)
            set pa1 := physAvail - mallocPhysCost 192
            set sa1 := slotsAvail - mallocSlotsCost 192
            ir_enter
            ir_sep_apply (uninit_split (ab 0) 8 4848 (by decide))
            ir_sep_apply (uninit_split (ab 0 + 8#64) 8 4840 (by decide))
            ir_sep_apply (uninit_split (ab 0 + 16#64) 8 4832 (by decide))
            ir_sep_apply (uninit_split (ab 0 + 24#64) 24 4808 (by decide))
            ir_sep_apply (uninit_split secBuf 16 176 (by decide))
            ir_sep_apply (uninit_split (secBuf + 16#64) 16 160 (by decide))
            dsimp only [RecipientParamsOwn]
            ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
            dsimp only [IdentityKeyPairAt, KeyPairAt, IdentityKeyAt]
            ir_pure_left _; ir_pure_left _
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            ir_steps
            ir_sep_apply (pack_ff32 secBuf)
            have hpa1_32 : mallocPhysCost 32 ≤ pa1 := by
              unfold pqxdhAcceptPhysNeed at hpa0; omega
            have hsa1_32 : mallocSlotsCost 32 ≤ sa1 := by
              unfold pqxdhAcceptSlotsNeed at hsa0; omega
            ir_call (abiCallSpecSret 2 0
              (privateKeyCalculateAgreementSpec m (ab 0 + 24#64)
                (paramsPtr + 0x60#64) (paramsPtr + 0x80#64)
                dqP dqP ourSpkKp.privateKey theirIk.publicKey pa1 sa1))
            · dsimp only [CurveAgreementResultOwn]
              set dh1 := (x25519Ref ourSpkKp.privateKey.bytes
                theirIk.publicKey.bytes).toList
              have hdh1_len : dh1.length = 32 := (x25519Ref _ _).toList_length
              simp only [hdh1f, Bool.false_eq_true, ↓reduceIte]
              ir_pure_left _; dsimp only [RustBoxSliceOwn]
              ir_exists dh1Buf; ir_pure_left ⟨_, _, hdh1Ne, hdh1Bnd⟩
              simp only [hdh1_len, show ¬(32 = 0) by decide, ↓reduceIte,
                BitVec.add_assoc, BitVec.reduceAdd]
              ir_steps
              ir_branch heq1
              · exfalso; revert heq1; decide
              · -- B2 → B3 → B4: append dh1 to secBuf[32..64], free dh1Buf
                ir_enter; ir_steps
                ir_branch hcs1
                · exfalso; revert hcs1; decide
                · ir_enter; ir_steps
                  ir_branch hdh1z
                  · exfalso; revert hdh1z; decide
                  · ir_enter
                    ir_sep_apply (uninit_split (secBuf + 32#64) 32 128 (by decide))
                    simp only [BitVec.add_assoc]
                    ir_call (memcpyUninitSpec .full dh1)
                    · ir_pure_left _; ir_steps
                      ir_sep_apply (forget_ptsTo dh1Buf dh1 32 hdh1_len)
                      set pa2 := pa1 - mallocPhysCost 32
                      set sa2 := sa1 - mallocSlotsCost 32
                      ir_call (freeBlockNoRefundSpec m.Heap m.Block dh1Buf 32
                        pa2 sa2 m.freeStackNeed)
                      · -- B6: call DH2 = agreement(ourIdSk, theirEk)
                        ir_steps
                        ir_sep_apply (merge_sec_32 secBuf
                          (List.replicate 32 0xff#8) dh1 (by decide) hdh1_len)
                        ir_sep_apply (forget_u64 (ab 0 + 24#64) 0#64)
                        ir_sep_apply (forget_u64 (ab 0 + 32#64) dh1Buf)
                        ir_sep_apply (forget_u64 (ab 0 + 40#64) 32#64)
                        ir_sep_apply (uninit_merge_off (ab 0) 24 8 8 (by decide))
                        ir_sep_apply (uninit_merge_off (ab 0) 24 16 8 (by decide))
                        have hpa2_32 : mallocPhysCost 32 ≤ pa2 := by
                          unfold pqxdhAcceptPhysNeed at hpa0; omega
                        have hsa2_32 : mallocSlotsCost 32 ≤ sa2 := by
                          unfold pqxdhAcceptSlotsNeed at hsa0; omega
                        ir_enter
                        ir_call (abiCallSpecSret 2 0
                          (privateKeyCalculateAgreementSpec m (ab 0 + 24#64)
                            (paramsPtr + 0x20#64) (paramsPtr + 0xa0#64)
                            dqP dqP ourIdSk theirEk pa2 sa2))
                        · dsimp only [CurveAgreementResultOwn]
                          set dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
                          have hdh2_len : dh2.length = 32 :=
                            (x25519Ref _ _).toList_length
                          simp only [hdh2f, Bool.false_eq_true, ↓reduceIte]
                          ir_pure_left _; dsimp only [RustBoxSliceOwn]
                          ir_exists dh2Buf; ir_pure_left ⟨_, _, hdh2Ne, hdh2Bnd⟩
                          simp only [hdh2_len, show ¬(32 = 0) by decide, ↓reduceIte,
                            BitVec.add_assoc, BitVec.reduceAdd]
                          ir_steps
                          ir_branch heq2
                          · exfalso; revert heq2; decide
                          · -- B7 → B8 → B9: append dh2 to secBuf[64..96], free dh2Buf
                            ir_enter; ir_steps
                            ir_branch hhi2
                            · exfalso; revert hhi2; decide
                            · ir_enter; ir_steps
                              ir_branch hdh2z
                              · exfalso; revert hdh2z; decide
                              · ir_enter
                                ir_sep_apply (uninit_split (secBuf + 64#64) 32 96
                                  (by decide))
                                simp only [BitVec.add_assoc]
                                ir_call (memcpyUninitSpec .full dh2)
                                · ir_pure_left _; ir_steps
                                  ir_sep_apply (forget_ptsTo dh2Buf dh2 32 hdh2_len)
                                  set pa3 := pa2 - mallocPhysCost 32
                                  set sa3 := sa2 - mallocSlotsCost 32
                                  ir_call (freeBlockNoRefundSpec m.Heap m.Block
                                    dh2Buf 32 pa3 sa3 m.freeStackNeed)
                                  · -- B11: call DH3 = agreement(spkSk, theirEk)
                                    ir_steps
                                    have hmerge2 :
                                        (ptsTo secBuf .full
                                            (List.replicate 32 0xff#8 ++ dh1) ∗
                                          ptsTo (secBuf +
                                            (BitVec.zeroExtend 64 32#32 + 32#64))
                                            .full dh2) ⊢
                                        ptsTo secBuf .full
                                          ((List.replicate 32 0xff#8 ++ dh1) ++ dh2) := by
                                      rw [show (BitVec.zeroExtend 64 32#32 : BitVec 64) +
                                          32#64 =
                                          BitVec.ofNat 64
                                            (List.replicate 32 0xff#8 ++ dh1).length by
                                        simp [hdh1_len]]
                                      exact merge_sec_32 secBuf
                                        (List.replicate 32 0xff#8 ++ dh1) dh2
                                        (by simp [hdh1_len]) hdh2_len
                                    ir_sep_apply hmerge2
                                    ir_sep_apply (forget_u64 (ab 0 + 24#64) 0#64)
                                    ir_sep_apply (forget_u64 (ab 0 + 32#64) dh2Buf)
                                    ir_sep_apply (forget_u64 (ab 0 + 40#64) 32#64)
                                    ir_sep_apply (uninit_merge_off (ab 0) 24 8 8
                                      (by decide))
                                    ir_sep_apply (uninit_merge_off (ab 0) 24 16 8
                                      (by decide))
                                    have hpa3_32 : mallocPhysCost 32 ≤ pa3 := by
                                      unfold pqxdhAcceptPhysNeed at hpa0; omega
                                    have hsa3_32 : mallocSlotsCost 32 ≤ sa3 := by
                                      unfold pqxdhAcceptSlotsNeed at hsa0; omega
                                    ir_enter
                                    ir_call (abiCallSpecSret 2 0
                                      (privateKeyCalculateAgreementSpec m
                                        (ab 0 + 24#64)
                                        (paramsPtr + 0x60#64) (paramsPtr + 0xa0#64)
                                        dqP dqP ourSpkKp.privateKey theirEk
                                        pa3 sa3))
                                    · dsimp only [CurveAgreementResultOwn]
                                      set dh3 := (x25519Ref
                                        ourSpkKp.privateKey.bytes
                                        theirEk.bytes).toList
                                      have hdh3_len : dh3.length = 32 :=
                                        (x25519Ref _ _).toList_length
                                      simp only [hdh3f, Bool.false_eq_true,
                                        ↓reduceIte]
                                      ir_pure_left _; dsimp only [RustBoxSliceOwn]
                                      ir_exists dh3Buf
                                      ir_pure_left ⟨_, _, hdh3Ne, hdh3Bnd⟩
                                      simp only [hdh3_len, show ¬(32 = 0) by decide,
                                        ↓reduceIte, BitVec.add_assoc,
                                        BitVec.reduceAdd]
                                      ir_steps
                                      ir_branch hne3
                                      · -- B21 → B22 → B23: append dh3, opk = none
                                        ir_enter; ir_steps
                                        ir_branch hhi3
                                        · exfalso; revert hhi3; decide
                                        · ir_enter; ir_steps
                                          ir_branch hdh3z
                                          · exfalso; revert hdh3z; decide
                                          · ir_enter
                                            ir_sep_apply (uninit_split
                                              (secBuf + 96#64) 32 64 (by decide))
                                            simp only [BitVec.add_assoc]
                                            ir_call (memcpyUninitSpec .full dh3)
                                            · ir_pure_left _; ir_steps
                                              ir_sep_apply (forget_ptsTo dh3Buf
                                                dh3 32 hdh3_len)
                                              set pa4 := pa3 - mallocPhysCost 32
                                              set sa4 := sa3 - mallocSlotsCost 32
                                              ir_call (freeBlockNoRefundSpec
                                                m.Heap m.Block dh3Buf 32 pa4 sa4
                                                m.freeStackNeed)
                                              · -- Check opk = none, B24 → B31..B34
                                                rw [hopk]
                                                dsimp only [OptKeyPairAt]
                                                ir_exists opkPad
                                                ir_pure_left ⟨_, hopkPad⟩
                                                ir_steps
                                                ir_branch hopkEq
                                                · exfalso; revert hopkEq; decide
                                                · ir_enter; ir_steps
                                                  have hmerge3 :
                                                      (ptsTo secBuf .full
                                                          (List.replicate 32 0xff#8 ++
                                                            dh1 ++ dh2) ∗
                                                        ptsTo (secBuf +
                                                          (BitVec.zeroExtend 64 32#32 +
                                                            64#64)) .full dh3) ⊢
                                                      ptsTo secBuf .full
                                                        ((List.replicate 32 0xff#8 ++
                                                          dh1 ++ dh2) ++ dh3) := by
                                                    rw [show (BitVec.zeroExtend 64 32#32 :
                                                        BitVec 64) + 64#64 =
                                                        BitVec.ofNat 64
                                                          (List.replicate 32 0xff#8 ++
                                                            dh1 ++ dh2).length by
                                                      simp [hdh1_len, hdh2_len]]
                                                    exact merge_sec_32 secBuf
                                                      (List.replicate 32 0xff#8 ++
                                                        dh1 ++ dh2) dh3
                                                      (by simp [hdh1_len, hdh2_len])
                                                      hdh3_len
                                                  ir_sep_apply hmerge3
                                                  set secPre :=
                                                    List.replicate 32 0xff#8 ++
                                                      dh1 ++ dh2 ++ dh3
                                                  have hsecPre128 :
                                                      secPre.length = 128 := by
                                                    simp [secPre, hdh1_len,
                                                      hdh2_len, hdh3_len]
                                                  ir_sep_apply (forget_u64
                                                    (ab 0 + 24#64) 0#64)
                                                  ir_sep_apply (forget_u64
                                                    (ab 0 + 32#64) dh3Buf)
                                                  ir_sep_apply (forget_u64
                                                    (ab 0 + 40#64) 32#64)
                                                  ir_sep_apply (uninit_merge_off
                                                    (ab 0) 24 8 8 (by decide))
                                                  ir_sep_apply (uninit_merge_off
                                                    (ab 0) 24 16 8 (by decide))
                                                  ir_sep_apply (uninit_merge_off
                                                    (ab 0) 24 24 4808 (by decide))
                                                  -- B31..B34: CT header & kpkSec len
                                                  dsimp only [KemKeyPairOwn]
                                                  ir_pure_left ⟨hkp32, hek1568, _⟩
                                                  dsimp only [RustBoxSliceOwn]
                                                  ir_exists kpkPubPtr
                                                  ir_pure_left
                                                    ⟨hkPubBox16, hkPubLt, hkPubNe,
                                                     hkPubBnd⟩
                                                  ir_exists kpkSecPtr
                                                  ir_pure_left
                                                    ⟨hkSecBox16, hkSecLt, hkSecNe,
                                                     hkSecBnd⟩
                                                  ir_exists ctPtr
                                                  ir_pure_left
                                                    ⟨hctBox16, hctLt63, hctNe, hctBnd⟩
                                                  rw [hctEq]
                                                  simp only [List.length_cons,
                                                    hct1568, hkpk3168,
                                                    show ¬(1568 + 1 = 0) by decide,
                                                    show ¬(3168 = 0) by decide,
                                                    ↓reduceIte, BitVec.add_assoc,
                                                    BitVec.reduceAdd]
                                                  ir_enter; ir_steps
                                                  ir_branch hctZ
                                                  · exfalso; revert hctZ; decide
                                                  · ir_enter
                                                    have hctHd :
                                                        ptsTo ctPtr dqCt
                                                          (8#8 :: ctRest) =
                                                        (ptsToU8 ctPtr dqCt 8#8 ∗
                                                          ptsTo (ctPtr + 1#64) dqCt
                                                            ctRest) := by
                                                      rw [show (8#8 :: ctRest) =
                                                          [8#8] ++ ctRest from rfl,
                                                        ptsTo_append (by simp [hct1568])]
                                                      rfl
                                                    ir_sep_rw [hctHd]; ir_steps
                                                    ir_branch htypeNe
                                                    · exfalso; revert htypeNe; decide
                                                    · ir_enter; ir_steps
                                                      ir_branch hlenNe
                                                      · exfalso; revert hlenNe; decide
                                                      · ir_enter; ir_steps
                                                        ir_branch hkpkNe
                                                        · exfalso
                                                          revert hkpkNe; decide
                                                        · -- B35: copy kpkSec & ctRest,
                                                          -- decapsulate, alloc(32, 1)
                                                          cases hk_eq : kpkSec with
                                                          | nil =>
                                                            simp [hk_eq] at hkpk3168
                                                          | cons k0 kTail =>
                                                            have hkTail3167 :
                                                                kTail.length = 3167 := by
                                                              rw [hk_eq] at hkpk3168
                                                              simpa using hkpk3168
                                                            cases hc_eq : ctRest with
                                                            | nil =>
                                                              simp [hc_eq] at hct1568
                                                            | cons c0 cTail =>
                                                              have hcTail1567 :
                                                                  cTail.length = 1567 := by
                                                                rw [hc_eq] at hct1568
                                                                simpa using hct1568
                                                              have hkSplit :
                                                                  ptsTo kpkSecPtr dqP
                                                                    (k0 :: kTail) =
                                                                  (ptsToU8 kpkSecPtr dqP k0 ∗
                                                                    ptsTo (kpkSecPtr + 1#64)
                                                                      dqP kTail) := by
                                                                rw [show (k0 :: kTail) =
                                                                    [k0] ++ kTail from rfl,
                                                                  ptsTo_append (by simp [hkTail3167])]
                                                                rfl
                                                              have hcSplit :
                                                                  ptsTo (ctPtr + 1#64) dqCt
                                                                    (c0 :: cTail) =
                                                                  (ptsToU8 (ctPtr + 1#64)
                                                                      dqCt c0 ∗
                                                                    ptsTo (ctPtr + 2#64)
                                                                      dqCt cTail) := by
                                                                rw [show (c0 :: cTail) =
                                                                    [c0] ++ cTail from rfl,
                                                                  ptsTo_append (by simp [hcTail1567])]
                                                                simp only [List.length_singleton,
                                                                  BitVec.add_assoc, BitVec.reduceAdd]
                                                                rfl
                                                              ir_enter
                                                              ir_sep_rw [hkSplit, hcSplit]
                                                              ir_sep_apply (uninit_split
                                                                (ab 0 + 24#64) 1 4831
                                                                (by decide))
                                                              ir_sep_apply (uninit_split
                                                                (ab 0 + 25#64) 3167 1664
                                                                (by decide))
                                                              ir_sep_apply (uninit_split
                                                                (ab 0 + 3192#64) 1 1663
                                                                (by decide))
                                                              ir_sep_apply (uninit_split
                                                                (ab 0 + 3193#64) 1567 96
                                                                (by decide))
                                                              ir_sep_apply (uninit_split
                                                                (ab 0 + 4760#64) 32 64
                                                                (by decide))
                                                              simp only [BitVec.add_assoc]
                                                              have h_or_24 :
                                                                  (ab 0 + BitVec.ofInt 64 24) ||| 1#64 =
                                                                    ab 0 + 25#64 := by
                                                                rw [show BitVec.ofInt 64 24 = 24#64 from rfl,
                                                                  bv64_or_one_of_even _
                                                                    (by have := hab_mod16; bv_omega)]
                                                                bv_omega
                                                              have h_or_3192 :
                                                                  (ab 0 + BitVec.ofInt 64 3192) ||| 1#64 =
                                                                    ab 0 + 3193#64 := by
                                                                rw [show BitVec.ofInt 64 3192 = 3192#64 from rfl,
                                                                  bv64_or_one_of_even _
                                                                    (by have := hab_mod16; bv_omega)]
                                                                bv_omega
                                                              ir_steps
                                                              rw [h_or_24]
                                                              ir_call (memcpyUninitSpec dqP
                                                                kTail)
                                                              · ir_pure_left _; ir_steps
                                                                rw [h_or_3192]
                                                                ir_call (memcpyUninitSpec
                                                                  dqCt cTail)
                                                                · ir_pure_left _; ir_steps
                                                                  have hmK :
                                                                      (ptsToU8 (ab 0 + 24#64)
                                                                          .full k0 ∗
                                                                        ptsTo (ab 0 + 25#64)
                                                                          .full kTail) ⊢
                                                                      ptsTo (ab 0 + 24#64)
                                                                        .full (k0 :: kTail) := by
                                                                    rw [show (k0 :: kTail) =
                                                                        [k0] ++ kTail from rfl,
                                                                      ptsTo_append (by simp [hkTail3167])]
                                                                    simp only [List.length_singleton,
                                                                      BitVec.add_assoc, BitVec.reduceAdd]
                                                                    exact Entails.rfl
                                                                  have hmC :
                                                                      (ptsToU8
                                                                          (ab 0 + 3192#64)
                                                                          .full c0 ∗
                                                                        ptsTo
                                                                          (ab 0 + 3193#64)
                                                                          .full cTail) ⊢
                                                                      ptsTo (ab 0 + 3192#64)
                                                                        .full (c0 :: cTail) := by
                                                                    rw [show (c0 :: cTail) =
                                                                        [c0] ++ cTail from rfl,
                                                                      ptsTo_append (by simp [hcTail1567])]
                                                                    simp only [List.length_singleton,
                                                                      BitVec.add_assoc, BitVec.reduceAdd]
                                                                    exact Entails.rfl
                                                                  rw [show BitVec.truncate 8
                                                                      (BitVec.zeroExtend 32 k0) = k0
                                                                      by bv_omega,
                                                                    show BitVec.truncate 8
                                                                      (BitVec.zeroExtend 32 c0) = c0
                                                                      by bv_omega]
                                                                  ir_sep_apply hmK
                                                                  ir_sep_apply hmC
                                                                  ir_call (abiCallSpecSret
                                                                    2 0
                                                                    (kyberDecapsTermCallSpec
                                                                      kyberDecaps 65536
                                                                      (ab 0 + 24#64)
                                                                      (ab 0 + 3192#64)
                                                                      (ab 0 + 4760#64)
                                                                      .full .full
                                                                      (k0 :: kTail)
                                                                      (c0 :: cTail)))
                                                                  · ir_call
                                                                      rustNoAllocShimSpec
                                                                    ir_steps
                                                                    have hp32 :
                                                                        mallocPhysCost 32 ≤
                                                                          pa4 := by
                                                                      dsimp only [pa4, pa3, pa2, pa1]
                                                                      unfold pqxdhAcceptPhysNeed at hpa0
                                                                      clear * - hpa0; omega
                                                                    have hs32 :
                                                                        mallocSlotsCost 32 ≤
                                                                          sa4 := by
                                                                      dsimp only [sa4, sa3, sa2, sa1]
                                                                      unfold pqxdhAcceptSlotsNeed at hsa0
                                                                      clear * - hsa0; omega
                                                                    ir_call (rdlAllocSpec
                                                                      m.Heap m.Block
                                                                      pa4 sa4
                                                                      m.mallocStackNeed)
                                                                      with ssBuf
                                                                    · ir_pure_left
                                                                        ⟨hssNe, _, _, _⟩
                                                                      ir_steps
                                                                      ir_branch hssZ
                                                                      · exfalso
                                                                        simp [hssNe] at hssZ
                                                                      · -- B36 → B37:
                                                                        set ss :=
                                                                          kyberDecaps
                                                                            (k0 :: kTail)
                                                                            (c0 :: cTail)
                                                                        have hss32 :
                                                                            ss.length = 32 :=
                                                                          hdecapsLen _ _
                                                                            (by simp [hkTail3167])
                                                                            (by simp [hcTail1567])
                                                                        have hsp_ss :
                                                                            ptsTo (ab 0 + 4760#64)
                                                                              .full ss =
                                                                            (ptsTo (ab 0 + 4760#64)
                                                                                .full
                                                                                (leBytes128
                                                                                  (word128OfBytesLE
                                                                                    ss 0)) ∗
                                                                              ptsTo (ab 0 + 4776#64)
                                                                                .full
                                                                                (leBytes128
                                                                                  (word128OfBytesLE
                                                                                    ss 16))) := by
                                                                          rw [← leBytes128_pair_of_len32
                                                                              hss32,
                                                                            ptsTo_append
                                                                              (addr := ab 0 + 4760#64)
                                                                              (by simp [AtomSep.Pure.leBytes128_length])]
                                                                          simp [AtomSep.Pure.leBytes128_length,
                                                                            BitVec.add_assoc]
                                                                        ir_enter
                                                                        ir_sep_rw [hsp_ss]
                                                                        ir_sep_apply (show
                                                                            ptsToUninit ssBuf
                                                                              (BitVec.zeroExtend 64 32#32).toNat ⊢
                                                                            ptsToUninit ssBuf 16 ∗
                                                                            ptsToUninit (ssBuf + 16#64) 16 by
                                                                          rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]
                                                                          exact uninit_split ssBuf 16 16
                                                                            (by decide))
                                                                        ir_steps
                                                                        ir_branch hls
                                                                        · exfalso
                                                                          revert hls; decide
                                                                        · ir_enter
                                                                          ir_sep_rw [show
                                                                              ptsTo ssBuf .full
                                                                                (leBytes128 (word128OfBytesLE
                                                                                  (leBytes128 (word128OfBytesLE ss 0)) 0)) =
                                                                              ptsTo ssBuf .full
                                                                                (leBytes128 (word128OfBytesLE ss 0)) by
                                                                            rw [AtomSep.Pure.word128OfBytesLE_leBytes128]]
                                                                          ir_sep_rw [show
                                                                              ptsTo (ssBuf + 16#64) .full
                                                                                (leBytes128 (word128OfBytesLE
                                                                                  (leBytes128 (word128OfBytesLE ss 16)) 0)) =
                                                                              ptsTo (ssBuf + 16#64) .full
                                                                                (leBytes128 (word128OfBytesLE ss 16)) by
                                                                            rw [AtomSep.Pure.word128OfBytesLE_leBytes128]]
                                                                          ir_sep_apply (uninit_split
                                                                            (secBuf + 128#64) 16 48
                                                                            (by decide))
                                                                          ir_sep_apply (uninit_split
                                                                            (secBuf + 144#64) 16 32
                                                                            (by decide))
                                                                          simp only [BitVec.add_assoc]
                                                                          ir_steps
                                                                          ir_sep_apply (forget_ptsTo
                                                                            ssBuf
                                                                            (leBytes128 (word128OfBytesLE ss 0))
                                                                            16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                          ir_sep_apply (forget_ptsTo
                                                                            (ssBuf + 16#64)
                                                                            (leBytes128 (word128OfBytesLE ss 16))
                                                                            16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                          ir_sep_apply (uninit_merge
                                                                            ssBuf 16 16 (by decide))
                                                                          set pa5 := pa4 - mallocPhysCost 32
                                                                          set sa5 := sa4 - mallocSlotsCost 32
                                                                          ir_call (freeBlockNoRefundSpec
                                                                            m.Heap m.Block ssBuf 32
                                                                            pa5 sa5 m.freeStackNeed)
                                                                          · -- HKDF extract + expand
                                                                            ir_sep_apply (forget_ptsTo
                                                                              (ab 0 + 24#64) (k0 :: kTail)
                                                                              3168 (by simp [hkTail3167]))
                                                                            ir_sep_apply (forget_ptsTo
                                                                              (ab 0 + 3192#64) (c0 :: cTail)
                                                                              1568 (by simp [hcTail1567]))
                                                                            ir_sep_apply (forget_ptsTo
                                                                              (ab 0 + 4760#64)
                                                                              (leBytes128 (word128OfBytesLE ss 0))
                                                                              16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                            ir_sep_apply (forget_ptsTo
                                                                              (ab 0 + 4776#64)
                                                                              (leBytes128 (word128OfBytesLE ss 16))
                                                                              16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                            ir_sep_apply (uninit_merge_off
                                                                              (ab 0) 4760 16 16 (by decide))
                                                                            ir_sep_apply (uninit_merge_off
                                                                              (ab 0) 4760 32 64 (by decide))
                                                                            ir_sep_apply (uninit_split
                                                                              (ab 0 + 4760#64) 16 80 (by decide))
                                                                            ir_sep_apply (uninit_split
                                                                              (ab 0 + 4776#64) 16 64 (by decide))
                                                                            ir_sep_apply (uninit_split
                                                                              (ab 0 + 4792#64) 16 48 (by decide))
                                                                            ir_sep_apply (uninit_split
                                                                              (ab 0 + 4808#64) 16 32 (by decide))
                                                                            ir_sep_apply (uninit_split
                                                                              (ab 0 + 4824#64) 16 16 (by decide))
                                                                            ir_sep_apply (uninit_split
                                                                              (ab 0 + 24#64) 176 2992 (by decide))
                                                                            have hmerge_sec :
                                                                                (ptsTo secBuf .full secPre ∗
                                                                                  ptsTo (secBuf + 128#64) .full
                                                                                    (leBytes128 (word128OfBytesLE
                                                                                      (leBytes128 (word128OfBytesLE ss 0)) 0)) ∗
                                                                                  ptsTo (secBuf + 144#64) .full
                                                                                    (leBytes128 (word128OfBytesLE
                                                                                      (leBytes128 (word128OfBytesLE ss 16)) 0))) ⊢
                                                                                ptsTo secBuf .full (secPre ++ ss) := by
                                                                              rw [AtomSep.Pure.word128OfBytesLE_leBytes128,
                                                                                AtomSep.Pure.word128OfBytesLE_leBytes128]
                                                                              conv_rhs =>
                                                                                rw [← leBytes128_pair_of_len32 hss32,
                                                                                  ptsTo_append (addr := secBuf)
                                                                                    (by simp [hsecPre128, AtomSep.Pure.leBytes128_length]),
                                                                                  hsecPre128,
                                                                                  ptsTo_append (addr := secBuf + 128#64)
                                                                                    (by simp [AtomSep.Pure.leBytes128_length])]
                                                                                simp only [AtomSep.Pure.leBytes128_length,
                                                                                  BitVec.add_assoc, BitVec.reduceAdd]
                                                                              sep_perm
                                                                            ir_sep_apply hmerge_sec
                                                                            ir_steps
                                                                            ir_undef uSalt
                                                                            ir_sep_apply (show ctx ⊢
                                                                                ctx ∗ HkdfSaltMem 0#64 .full none by
                                                                              dsimp only [HkdfSaltMem]; sep_perm)
                                                                            ir_call (hkdfExtractSpec F
                                                                              (m.Heap pa5 sa5) (ab 0 + 24#64)
                                                                              0#64 secBuf .full .full none
                                                                              (secPre ++ ss))
                                                                            · set prk := hkdfExtractRawBytes F none (secPre ++ ss)
                                                                              have hprk32 : prk.length = 32 :=
                                                                                hkdfExtractRawBytes_length F none (secPre ++ ss)
                                                                              dsimp only [HmacSha256Own, HmacSha256At]
                                                                              ir_exists bufPad
                                                                              ir_pure_left ⟨_, _, hbufPad⟩
                                                                              have h_hmac_addr :
                                                                                  ptsTo ((ab 0 + 24#64) + 32#64) .full
                                                                                    (hmacSha256Bytes F prk [] bufPad) =
                                                                                  ptsTo (ab 0 + 56#64) .full
                                                                                    (hmacSha256Bytes F prk [] bufPad) := by
                                                                                rw [show (ab 0 + 24#64) + 32#64 =
                                                                                  ab 0 + 56#64 by bv_omega]
                                                                              ir_sep_rw [h_hmac_addr]
                                                                              set hmacBs := hmacSha256Bytes F prk [] bufPad
                                                                              have hhmac144 : hmacBs.length = 144 :=
                                                                                hmacSha256Bytes_length F prk [] bufPad hbufPad
                                                                              ir_sep_rw [split_hmac144_9_single
                                                                                (ab 0 + 56#64) hmacBs hhmac144]
                                                                              ir_sep_apply (uninit_split
                                                                                (ab 0 + 3192#64) 144 1424 (by decide))
                                                                              ir_sep_rw [split_uninit144_9 (ab 0 + 3192#64)]
                                                                              ir_sep_apply (forget_ptsTo
                                                                                (ab 0 + 24#64) prk 32 hprk32)
                                                                              ir_sep_apply (uninit_split
                                                                                (ab 0 + 24#64) 16 16 (by decide))
                                                                              ir_sep_apply (forget_ptsTo secBuf
                                                                                (secPre ++ ss) 160
                                                                                (by rw [List.length_append, hsecPre128, hss32]))
                                                                              ir_sep_apply (uninit_merge secBuf 160 32
                                                                                (by decide))
                                                                              ir_sep_apply (forget_u64 (ab 0) 192#64)
                                                                              ir_sep_apply (forget_u64 (ab 0 + 8#64) secBuf)
                                                                              ir_sep_apply (forget_u64 (ab 0 + 16#64) 160#64)
                                                                              ir_sep_apply (uninit_merge (ab 0) 8 8 (by decide))
                                                                              ir_sep_apply (uninit_merge (ab 0) 16 8 (by decide))
                                                                              ir_steps
                                                                              rw [smallSubgroupCallees_symAddr_9]
                                                                              ir_enter; ir_steps
                                                                              simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
                                                                              have hpack_hmac :
                                                                                  (ptsTo (ab 0 + 3192#64) .full
                                                                                      (leBytes128 (word128OfBytesLE hmacBs 0)) ∗
                                                                                    ptsTo (ab 0 + 3208#64) .full
                                                                                      (leBytes128 (word128OfBytesLE hmacBs 16)) ∗
                                                                                    ptsTo (ab 0 + 3224#64) .full
                                                                                      (leBytes128 (word128OfBytesLE hmacBs 32)) ∗
                                                                                    ptsTo (ab 0 + 3240#64) .full
                                                                                      (leBytes128 (word128OfBytesLE hmacBs 48)) ∗
                                                                                    ptsTo (ab 0 + 3256#64) .full
                                                                                      (leBytes128 (word128OfBytesLE hmacBs 64)) ∗
                                                                                    ptsTo (ab 0 + 3272#64) .full
                                                                                      (leBytes128 (word128OfBytesLE hmacBs 80)) ∗
                                                                                    ptsTo (ab 0 + 3288#64) .full
                                                                                      (leBytes128 (word128OfBytesLE hmacBs 96)) ∗
                                                                                    ptsTo (ab 0 + 3304#64) .full
                                                                                      (leBytes128 (word128OfBytesLE hmacBs 112)) ∗
                                                                                    ptsTo (ab 0 + 3320#64) .full
                                                                                      (leBytes128 (word128OfBytesLE hmacBs 128))) ⊢
                                                                                  HmacSha256At F (ab 0 + 3192#64) .full prk [] := by
                                                                                dsimp only [HmacSha256At]
                                                                                have hsp := split_hmac144_9_single (ab 0 + 3192#64)
                                                                                  hmacBs hhmac144
                                                                                simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp
                                                                                rw [← hsp]
                                                                                refine Entails.trans ?_
                                                                                  (sepExists_intro _ bufPad)
                                                                                exact pure_sepConj_intro_left
                                                                                  ⟨by have := hab_bnd; have := hab_mod16; bv_omega,
                                                                                   hab0_bnd 3192 144 (by decide), hbufPad⟩ Entails.rfl
                                                                              ir_sep_apply hpack_hmac
                                                                              ir_sep_apply (forget_ptsTo (ab 0 + 4760#64)
                                                                                (leBytes128 0#128) 16
                                                                                (by simp [AtomSep.Pure.leBytes128_length]))
                                                                              ir_sep_apply (forget_ptsTo (ab 0 + 4776#64)
                                                                                (leBytes128 0#128) 16
                                                                                (by simp [AtomSep.Pure.leBytes128_length]))
                                                                              ir_sep_apply (forget_ptsTo (ab 0 + 4792#64)
                                                                                (leBytes128 0#128) 16
                                                                                (by simp [AtomSep.Pure.leBytes128_length]))
                                                                              ir_sep_apply (forget_ptsTo (ab 0 + 4808#64)
                                                                                (leBytes128 0#128) 16
                                                                                (by simp [AtomSep.Pure.leBytes128_length]))
                                                                              ir_sep_apply (forget_ptsTo (ab 0 + 4824#64)
                                                                                (leBytes128 0#128) 16
                                                                                (by simp [AtomSep.Pure.leBytes128_length]))
                                                                              ir_sep_apply (forget_ptsTo (ab 0 + 4840#64)
                                                                                (leBytes128 0#128) 16
                                                                                (by simp [AtomSep.Pure.leBytes128_length]))
                                                                              ir_sep_apply (uninit_merge_off (ab 0) 4760 16 16 (by decide))
                                                                              ir_sep_apply (uninit_merge_off (ab 0) 4760 32 16 (by decide))
                                                                              ir_sep_apply (uninit_merge_off (ab 0) 4760 48 16 (by decide))
                                                                              ir_sep_apply (uninit_merge_off (ab 0) 4760 64 16 (by decide))
                                                                              ir_sep_apply (uninit_merge_off (ab 0) 4760 80 16 (by decide))
                                                                              ir_sep_apply (intro_ro_pqxdhInfo_atom hro362)
                                                                              ir_pure_left hinfoBnd
                                                                              ir_call (hkdfExpandMultiInfoSpec F
                                                                                (m.Heap pa5 sa5) (ab 0 + 3192#64)
                                                                                (ab 0 + 24#64)
                                                                                (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId)
                                                                                (ab 0 + 4760#64)
                                                                                .full .full .discarded prk pqxdhInfoBytes 96)
                                                                              · set okm := hkdfExpand F prk pqxdhInfoBytes 96
                                                                                have hokm96 : okm.length = 96 :=
                                                                                  hkdfExpand_96_length F prk pqxdhInfoBytes
                                                                                ir_sep_apply (forget_u64 (ab 0 + 24#64)
                                                                                  (pl.atomAddr
                                                                                    lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId))
                                                                                ir_sep_apply (forget_u64 (ab 0 + 32#64) 46#64)
                                                                                ir_sep_apply (uninit_merge_off (ab 0) 24 8 8 (by decide))
                                                                                ir_sep_apply (forget_ptsTo (ab 0 + 56#64)
                                                                                  (leBytes128 (word128OfBytesLE hmacBs 0)) 16
                                                                                  (by simp [AtomSep.Pure.leBytes128_length]))
                                                                                ir_sep_apply (forget_ptsTo (ab 0 + 72#64)
                                                                                  (leBytes128 (word128OfBytesLE hmacBs 16)) 16
                                                                                  (by simp [AtomSep.Pure.leBytes128_length]))
                                                                                ir_sep_apply (forget_ptsTo (ab 0 + 88#64)
                                                                                  (leBytes128 (word128OfBytesLE hmacBs 32)) 16
                                                                                  (by simp [AtomSep.Pure.leBytes128_length]))
                                                                                ir_sep_apply (forget_ptsTo (ab 0 + 104#64)
                                                                                  (leBytes128 (word128OfBytesLE hmacBs 48)) 16
                                                                                  (by simp [AtomSep.Pure.leBytes128_length]))
                                                                                ir_sep_apply (forget_ptsTo (ab 0 + 120#64)
                                                                                  (leBytes128 (word128OfBytesLE hmacBs 64)) 16
                                                                                  (by simp [AtomSep.Pure.leBytes128_length]))
                                                                                ir_sep_apply (forget_ptsTo (ab 0 + 136#64)
                                                                                  (leBytes128 (word128OfBytesLE hmacBs 80)) 16
                                                                                  (by simp [AtomSep.Pure.leBytes128_length]))
                                                                                ir_sep_apply (forget_ptsTo (ab 0 + 152#64)
                                                                                  (leBytes128 (word128OfBytesLE hmacBs 96)) 16
                                                                                  (by simp [AtomSep.Pure.leBytes128_length]))
                                                                                ir_sep_apply (forget_ptsTo (ab 0 + 168#64)
                                                                                  (leBytes128 (word128OfBytesLE hmacBs 112)) 16
                                                                                  (by simp [AtomSep.Pure.leBytes128_length]))
                                                                                ir_sep_apply (forget_ptsTo (ab 0 + 184#64)
                                                                                  (leBytes128 (word128OfBytesLE hmacBs 128)) 16
                                                                                  (by simp [AtomSep.Pure.leBytes128_length]))
                                                                                ir_sep_apply (show
                                                                                    HmacSha256At F (ab 0 + 3192#64) .full prk [] ⊢
                                                                                    |==> ptsToUninit (ab 0 + 3192#64) 144 by
                                                                                  dsimp only [HmacSha256At]
                                                                                  refine AtomSep.sepExists_elim fun bp =>
                                                                                    AtomSep.pure_sepConj_elim_left fun ⟨_, _, hbp⟩ => ?_
                                                                                  exact forget_ptsTo _ _ 144
                                                                                    (hmacSha256Bytes_length F prk [] bp hbp))
                                                                                ir_sep_apply (uninit_split (ab 0 + 3192#64) 16 128 (by decide))
                                                                                ir_sep_apply (uninit_split (ab 0 + 3208#64) 16 112 (by decide))
                                                                                ir_sep_apply (uninit_split (ab 0 + 3224#64) 16 96 (by decide))
                                                                                ir_sep_apply (uninit_split (ab 0 + 3240#64) 16 80 (by decide))
                                                                                ir_sep_apply (uninit_split (ab 0 + 3256#64) 16 64 (by decide))
                                                                                ir_sep_apply (uninit_split (ab 0 + 3272#64) 16 48 (by decide))
                                                                                ir_sep_rw [split_okm96 (ab 0 + 4760#64) okm hokm96]
                                                                                ir_sep_rw [split_sret104 sretPtr]
                                                                                simp only [BitVec.add_assoc,
                                                                                  show (8 + 8 : Nat) = 16 from rfl,
                                                                                  show (24 : BitVec 64) + 16 = 40 from rfl,
                                                                                  show (4760 : BitVec 64) + 16 = 4776 from rfl,
                                                                                  show (4760 : BitVec 64) + 32 = 4792 from rfl,
                                                                                  show (4760 : BitVec 64) + 48 = 4808 from rfl,
                                                                                  show (4760 : BitVec 64) + 64 = 4824 from rfl,
                                                                                  show (4760 : BitVec 64) + 80 = 4840 from rfl]
                                                                                ir_steps; ir_enter; ir_steps
                                                                                ir_branch h192z
                                                                                · exfalso; revert h192z; decide
                                                                                · -- B40: dealloc secBuf, B46: ret
                                                                                  ir_enter
                                                                                  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128,
                                                                                    show (16 + 8 : Nat) = 24 from rfl,
                                                                                    show (24 : BitVec 64) + 176 = 200 from rfl,
                                                                                    show (3272 : BitVec 64) + 16 = 3288 from rfl,
                                                                                    show (3192 : BitVec 64) + 144 = 3336 from rfl]
                                                                                  ir_alloca_reclaim (ab 0) 4856
                                                                                    [24, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
                                                                                     2992, 16, 16, 16, 16, 16, 16, 48, 1424,
                                                                                     16, 16, 16, 16, 16, 16]
                                                                                  ir_call (freeBlockNoRefundSpec
                                                                                    m.Heap m.Block secBuf 192
                                                                                    pa5 sa5 m.freeStackNeed)
                                                                                  · ir_steps; ir_enter; ir_ret
                                                                                    · have hpack := pack_sret_ok m.Block sretPtr F
                                                                                        (secPre ++ ss) okm rfl hsret104
                                                                                      have heval_eq :
                                                                                          smallSubgroupAcceptEval F kyberDecaps
                                                                                            ourIdSk ourSpkKp theirIk theirEk
                                                                                            (k0 :: kTail) (8#8 :: (c0 :: cTail))
                                                                                            none =
                                                                                          .ok (pqxdhDeriveKeys F (secPre ++ ss)) := by
                                                                                        unfold smallSubgroupAcceptEval
                                                                                        dsimp only
                                                                                        have h1 : (x25519Ref ourSpkKp.privateKey.bytes
                                                                                            theirIk.publicKey.bytes).toList = dh1 := rfl
                                                                                        have h2 : (x25519Ref ourIdSk.bytes
                                                                                            theirEk.bytes).toList = dh2 := rfl
                                                                                        have h3 : (x25519Ref ourSpkKp.privateKey.bytes
                                                                                            theirEk.bytes).toList = dh3 := rfl
                                                                                        rw [h1, hdh1f, h2, hdh2f, h3, hdh3f]
                                                                                        simp [secPre, ss, hkTail3167, hcTail1567]
                                                                                      have hreK :
                                                                                          (ptsToU8 kpkSecPtr dqP k0 ∗
                                                                                            ptsTo (kpkSecPtr + 1#64) dqP kTail) ⊢
                                                                                          ptsTo kpkSecPtr dqP kpkSec := by
                                                                                        rw [hk_eq, ← hkSplit]; exact Entails.rfl
                                                                                      have hreC :
                                                                                          (ptsToU8 ctPtr dqCt 8#8 ∗
                                                                                            ptsToU8 (ctPtr + 1#64) dqCt c0 ∗
                                                                                            ptsTo (ctPtr + 2#64) dqCt cTail) ⊢
                                                                                          ptsTo ctPtr dqCt ctBs := by
                                                                                        rw [hctEq, hctHd, hc_eq, hcSplit]; sep_perm
                                                                                      have hreId :
                                                                                          (IdentityKeyAt paramsPtr dqP ourIk ∗
                                                                                            PrivateKeyAt (paramsPtr + 0x20#64) dqP ourIdSk) ⊢
                                                                                          IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk := by
                                                                                        dsimp only [IdentityKeyPairAt]
                                                                                        exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
                                                                                      have hreSpk :
                                                                                          (PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
                                                                                            PrivateKeyAt (paramsPtr + 0x60#64) dqP ourSpkKp.privateKey) ⊢
                                                                                          KeyPairAt (paramsPtr + 0x40#64) dqP ourSpkKp := by
                                                                                        dsimp only [KeyPairAt]
                                                                                        simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                                                                        exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
                                                                                      have hreOpk :
                                                                                          (ptsToU8 (paramsPtr + 0xe8#64) dqP 0#8 ∗
                                                                                            ptsTo (paramsPtr + 0xe9#64) dqP opkPad) ⊢
                                                                                          OptKeyPairAt (paramsPtr + 0xe8#64) dqP none := by
                                                                                        dsimp only [OptKeyPairAt]
                                                                                        refine Entails.trans ?_
                                                                                          (sepExists_intro _ opkPad)
                                                                                        refine pure_sepConj_intro_left ⟨by bv_omega, hopkPad⟩ ?_
                                                                                        simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                                                                        exact Entails.rfl
                                                                                      have hreKem :
                                                                                          (ptsToU64 (paramsPtr + 0xc0#64) dqP kpkPubPtr ∗
                                                                                            ptsToU64 (paramsPtr + 0xc8#64) dqP (BitVec.ofNat 64 kpkPub.length) ∗
                                                                                            ptsTo kpkPubPtr dqP kpkPub ∗
                                                                                            (if dqP = .full then m.Block kpkPubPtr kpkPub.length else emp) ∗
                                                                                            ptsToU64 (paramsPtr + 0xd0#64) dqP kpkSecPtr ∗
                                                                                            ptsToU64 (paramsPtr + 0xd8#64) dqP 3168#64 ∗
                                                                                            ptsTo kpkSecPtr dqP kpkSec ∗
                                                                                            (if dqP = .full then m.Block kpkSecPtr 3168 else emp)) ⊢
                                                                                          KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec := by
                                                                                        dsimp only [KemKeyPairOwn, RustBoxSliceOwn]
                                                                                        refine pure_sepConj_intro_left ⟨hkp32, hek1568, hkpk3168⟩ ?_
                                                                                        have hpub :
                                                                                            (ptsToU64 (paramsPtr + 0xc0#64) dqP kpkPubPtr ∗
                                                                                              ptsToU64 (paramsPtr + 0xc8#64) dqP
                                                                                                (BitVec.ofNat 64 kpkPub.length) ∗
                                                                                              ptsTo kpkPubPtr dqP kpkPub ∗
                                                                                              (if dqP = .full then m.Block kpkPubPtr kpkPub.length else emp)) ⊢
                                                                                            (∃ₛ bufPtr,
                                                                                              ⌜(paramsPtr + 0xc0#64).toNat + 16 ≤ 2 ^ 64 ∧
                                                                                                kpkPub.length < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧
                                                                                                bufPtr.toNat + kpkPub.length ≤ 2 ^ 64⌝ ∗
                                                                                              ptsToU64 (paramsPtr + 0xc0#64) dqP bufPtr ∗
                                                                                              ptsToU64 (paramsPtr + 0xc0#64 + 8#64) dqP
                                                                                                (BitVec.ofNat 64 kpkPub.length) ∗
                                                                                              (if kpkPub.length = 0 then emp else
                                                                                                ptsTo bufPtr dqP kpkPub ∗
                                                                                                if dqP = .full then m.Block bufPtr kpkPub.length else emp)) := by
                                                                                          refine Entails.trans ?_ (sepExists_intro _ kpkPubPtr)
                                                                                          refine pure_sepConj_intro_left ⟨hkPubBox16, hkPubLt, hkPubNe, hkPubBnd⟩ ?_
                                                                                          simp only [hek1568, show ¬(1568 = 0) by decide, ↓reduceIte,
                                                                                            BitVec.add_assoc, BitVec.reduceAdd]
                                                                                          sep_perm
                                                                                        have hsec :
                                                                                            (ptsToU64 (paramsPtr + 0xd0#64) dqP kpkSecPtr ∗
                                                                                              ptsToU64 (paramsPtr + 0xd8#64) dqP 3168#64 ∗
                                                                                              ptsTo kpkSecPtr dqP kpkSec ∗
                                                                                              (if dqP = .full then m.Block kpkSecPtr 3168 else emp)) ⊢
                                                                                            (∃ₛ bufPtr,
                                                                                              ⌜(paramsPtr + 0xc0#64 + 16#64).toNat + 16 ≤ 2 ^ 64 ∧
                                                                                                kpkSec.length < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧
                                                                                                bufPtr.toNat + kpkSec.length ≤ 2 ^ 64⌝ ∗
                                                                                              ptsToU64 (paramsPtr + 0xc0#64 + 16#64) dqP bufPtr ∗
                                                                                              ptsToU64 (paramsPtr + 0xc0#64 + 16#64 + 8#64) dqP
                                                                                                (BitVec.ofNat 64 kpkSec.length) ∗
                                                                                              (if kpkSec.length = 0 then emp else
                                                                                                ptsTo bufPtr dqP kpkSec ∗
                                                                                                if dqP = .full then m.Block bufPtr kpkSec.length else emp)) := by
                                                                                          refine Entails.trans ?_ (sepExists_intro _ kpkSecPtr)
                                                                                          refine pure_sepConj_intro_left ⟨hkSecBox16, hkSecLt, hkSecNe, hkSecBnd⟩ ?_
                                                                                          simp only [hkpk3168, show ¬(3168 = 0) by decide, ↓reduceIte,
                                                                                            BitVec.add_assoc, BitVec.reduceAdd]
                                                                                          sep_perm
                                                                                        sep_rw [hpub, hsec]; sep_perm
                                                                                      have hreCt :
                                                                                          (ptsToU64 ctBoxPtr dqCt ctPtr ∗
                                                                                            ptsToU64 (ctBoxPtr + 8#64) dqCt
                                                                                              (BitVec.ofNat 64 (1568 + 1)) ∗
                                                                                            ptsTo ctPtr dqCt ctBs ∗
                                                                                            (if dqCt = .full then m.Block ctPtr (1568 + 1)
                                                                                             else emp)) ⊢
                                                                                          RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs := by
                                                                                        dsimp only [RustBoxSliceOwn]
                                                                                        refine Entails.trans ?_
                                                                                          (sepExists_intro _ ctPtr)
                                                                                        refine pure_sepConj_intro_left ⟨hctBox16, hctLt63, hctNe, hctBnd⟩ ?_
                                                                                        simp only [hctEq, List.length_cons, hct1568,
                                                                                          show ¬(1568 + 1 = 0) by decide, ↓reduceIte]
                                                                                        sep_perm
                                                                                      have hrePar :
                                                                                          (IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk ∗
                                                                                            KeyPairAt (paramsPtr + 0x40#64) dqP ourSpkKp ∗
                                                                                            IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
                                                                                            PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
                                                                                            KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
                                                                                            ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
                                                                                            OptKeyPairAt (paramsPtr + 0xe8#64) dqP none ∗
                                                                                            ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
                                                                                            ptsTo (paramsPtr + 0x12a#64) dqP pad6) ⊢
                                                                                          RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
                                                                                            ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec
                                                                                            none selfSess := by
                                                                                        dsimp only [RecipientParamsOwn]
                                                                                        refine Entails.trans ?_
                                                                                          (sepExists_intro _ pad6)
                                                                                        exact pure_sepConj_intro_left ⟨hpar304, hpad6⟩ Entails.rfl
                                                                                      have hreOurIk :
                                                                                          PublicKeyAt paramsPtr dqP
                                                                                            ourIk.publicKey ⊢
                                                                                          IdentityKeyAt paramsPtr dqP
                                                                                            ourIk := Entails.rfl
                                                                                      have hreTheirIk :
                                                                                          PublicKeyAt (paramsPtr + 0x80#64)
                                                                                            dqP theirIk.publicKey ⊢
                                                                                          IdentityKeyAt (paramsPtr + 0x80#64)
                                                                                            dqP theirIk := Entails.rfl
                                                                                      dsimp only [VDec.Lift.abiCallPostSret,
                                                                                        VDec.IR.allocasUninit,
                                                                                        smallSubgroupAcceptIR, pqxdhAcceptSpecOf]
                                                                                      change _ ⊢ (_ ∗ (ptsToUninit (ab 0) 4856 ∗ emp))
                                                                                      rw [heval_eq]
                                                                                      simp only [hek1568] at hreKem
                                                                                      simp only [hek1568, show ¬(1568 = 0) by decide,
                                                                                        ↓reduceIte]
                                                                                      sep_rw [hpack, hreK, hreC, hreOurIk, hreTheirIk,
                                                                                        hreId, hreSpk, hreOpk, hreKem, hreCt, hrePar]
                                                                                      refine Entails.trans ?_
                                                                                        (sepConj_mono_left _
                                                                                          (sepExists_intro _ pa5))
                                                                                      refine Entails.trans ?_
                                                                                        (sepConj_mono_left _
                                                                                          (sepExists_intro _ sa5))
                                                                                      refine Entails.trans ?_
                                                                                        (sepConj_mono_left _
                                                                                          (pure_sepConj_intro_left
                                                                                            ⟨by dsimp only [pa5, pa4, pa3, pa2, pa1]
                                                                                                unfold pqxdhAcceptPhysNeed at hpa0 ⊢
                                                                                                clear * - hpa0; omega,
                                                                                             by dsimp only [sa5, sa4, sa3, sa2, sa1]
                                                                                                unfold pqxdhAcceptSlotsNeed at hsa0 ⊢
                                                                                                clear * - hsa0; omega⟩
                                                                                            Entails.rfl))
                                                                                      rw [hk_eq, hctEq, hc_eq]
                                                                                      dsimp only [RecipientParamsOwn, IdentityKeyPairAt,
                                                                                        KeyPairAt, IdentityKeyAt, KemKeyPairOwn,
                                                                                        OptKeyPairAt, RustBoxSliceOwn]
                                                                                      simp only [hek1568, hkTail3167, hcTail1567,
                                                                                        List.length_cons,
                                                                                        show (3167 + 1 : Nat) = 3168 from rfl,
                                                                                        show (1567 + 1 : Nat) = 1568 from rfl,
                                                                                        show ¬(1568 = 0) by decide,
                                                                                        show ¬(3168 = 0) by decide,
                                                                                        show ¬(1568 + 1 = 0) by decide, ↓reduceIte,
                                                                                        BitVec.add_assoc, BitVec.reduceAdd]
                                                                                      sep_cancel
                                                                              · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
                                                                              · exact ⟨rfl, rfl, rfl, rfl, by decide, by decide,
                                                                                  by bv_omega, hab0_bnd 3192 144 (by decide),
                                                                                  hab0_bnd 24 16 (by decide), hinfoBnd, by decide,
                                                                                  hab0_bnd 4760 96 (by decide)⟩
                                                                            · exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
                                                                            · exact ⟨rfl, rfl, rfl,
                                                                                by rw [List.length_append, hsecPre128, hss32]; rfl,
                                                                                by bv_omega, hab0_bnd 24 176 (by decide),
                                                                                by have h192 : (BitVec.zeroExtend 64 192#32).toNat = 192 := rfl
                                                                                   rw [List.length_append, hsecPre128, hss32]; omega,
                                                                                by have h192 : (BitVec.zeroExtend 64 192#32).toNat = 192 := rfl
                                                                                   rw [List.length_append, hsecPre128, hss32]; omega⟩
                                                                    · exact ⟨by decide, by decide, by decide, by decide, hp32, hs32⟩
                                                                  · exact ⟨_, _, _, _, _, _, _, rfl⟩
                                                                  · exact ⟨rfl, rfl, rfl, by simp [hkTail3167],
                                                                      by simp [hcTail1567], by rw [← hk_eq]; exact hterm,
                                                                      hab0_bnd 24 3168 (by decide), hab0_bnd 3192 1568 (by decide),
                                                                      hab0_bnd 4760 32 (by decide)⟩
                                                                · exact ⟨by rw [hcTail1567]; rfl, hab0_bnd 3193 1567 (by decide),
                                                                    by rw [hctEq, hc_eq] at hctBnd
                                                                       simp only [List.length_cons,
                                                                         hcTail1567] at hctBnd
                                                                       bv_omega⟩
                                                              · exact ⟨by rw [hkTail3167]; rfl, hab0_bnd 25 3167 (by decide),
                                                                  by rw [hk_eq] at hkSecBnd
                                                                     simp only [List.length_cons, hkTail3167] at hkSecBnd
                                                                     bv_omega⟩
                                            · exact ⟨by rw [hdh3_len]; rfl, by bv_omega, hdh3Bnd⟩
                                      · exfalso; revert hne3; decide
                                    · exact ⟨rfl, rfl, rfl, hab0_bnd 24 24 (by decide),
                                        hpa3_32, hsa3_32⟩
                                · exact ⟨by rw [hdh2_len]; rfl, by bv_omega, hdh2Bnd⟩
                        · exact ⟨rfl, rfl, rfl, hab0_bnd 24 24 (by decide),
                            hpa2_32, hsa2_32⟩
                    · exact ⟨by rw [hdh1_len]; rfl, by bv_omega, hdh1Bnd⟩
            · exact ⟨rfl, rfl, rfl, hab0_bnd 24 24 (by decide),
                hpa1_32, hsa1_32⟩
        · exact ⟨by decide, by decide, by decide, by decide,
            by rw [show (BitVec.zeroExtend 64 192#32).toNat = 192 from rfl]
               unfold pqxdhAcceptPhysNeed at hpa0; omega,
            by rw [show (BitVec.zeroExtend 64 192#32).toNat = 192 from rfl]
               unfold pqxdhAcceptSlotsNeed at hsa0; omega⟩

end BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAccept
