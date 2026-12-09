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
public import LibsignalBinary.Proofs.Protocol.AllocGrow
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a
public import LibsignalBinary.Proofs.Protocol.Pqxdh2
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a
public import LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase
public import GeneratedLean.ProtocolAtoms
public import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
public import BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
public import BugInjection.Proofs.Computational.Tier1a.Bug02AcceptDecomp
import BugInjection.Proofs.Computational.Tier1a.VDecPatch
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import GeneratedLean.VDec.PqxdhAcceptDecomp

/-!
# VDec Proof for `Natural/Bug02` `<Pqxdh as Handshake>::accept`

Proves `bug02_accept_ok` over the canonical mutant `CodeAtom`
`bug02AcceptAtom` (`Bug02AcceptDecomp`), which omits the 32-byte `0xFF` domain
separation prefix (`secCap = 160`, `secPre = dh1 ++ dh2 ++ dh3`).

Blocks `B37..B60` and `B64/B66/B67` are bit-for-bit identical to clean
`pqxdhAcceptIR`, so the entire ciphertext-check, ML-KEM decapsulation, and
HKDF-extract/expand tail is transferred directly from `PqxdhAcceptTail` via
`VDecPatch.irReachesExit_map_fn` with `secCap := 160`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.Bug02Accept

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails MachineRegs Reaches SepPersistent SepProp
  StackBelow emp emp_sepConj pers_dup ptsTo ptsToU64 ptsToU8 ptsToUninit
  ptsTo_append pure_sepConj_intro_left regsOwn sepConj_assoc sepExists_intro
)
open AtomSep.ObjLink (
  CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded RelocSite TargetRef
)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey ShaCompress
  SignalProtocolError
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.RFC7748 (x25519Ref)
open GeneratedLean.VDec.PqxdhAcceptDecomp (pqxdhAcceptIR pqxdhAcceptMachCFG)
open LibsignalBinary.Generated.Protocol (
  cst16_off4d0Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  vecAppendElementsAtom vecAppendElementsSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurveAgreementResultOwn privateKeyCalculateAgreementSpec
  privateKeyCalculateAgreementSym
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractAtom hkdfExtractSpec
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt IdentityKeyPairAt KemKeyPairOwn KeyPairAt PrivateKeyAt
  PublicKeyAt RustBoxSliceOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec kyberDecapsTermCallSpec
  publicKeyIsCanonicalPure publicKeyIsCanonicalSpec
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.Placement (kyber1024DecapsulateSym)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  OptKeyPairAt RecipientParamsOwn pqxdhDeriveKeys publicKeyIsCanonicalSym
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (PqxdhAcceptResultOwn)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase (
  forget_ptsTo forget_u64 pqxdhAcceptCallees uninit_merge uninit_merge_off
  uninit_split
)
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant (
  pqxdhAcceptSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail (
  PqxdhMutEnv pqxdhMutDp pqxdhMutEp pqxdhMutXp pqxdhPatchCallees_ok
  pqxdh_mut_b37_ct_stage pqxdh_mut_b41_to_ret
)
open BugInjection.Proofs.Computational.Tier1a.VDecPatch (
  irReachesExit_map_fn termSuccs
)
open BugInjection.Proofs.Computational.Tier1a.Bug02AcceptDecomp (
  bug02AcceptAtom bug02AcceptHints bug02AcceptIR bug02AcceptMachCFG
  bug02Accept_all64 bug02Accept_decompiled
)
open VDec.IR (BasicBlock IRCallSpec IRReachesExit Val)
open VDec.Lift (
  CalleeAbiEnv abiCallSpec abiCallSpecSret calleeEntryOk_abi_atom
  calleeEntryOk_abi_sret
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)

/-! ## 1. Pure Evaluator, Happy-Path Domain, & Tail Transfer -/

/-- Pure `Natural/Bug02` `accept` evaluator (omits the 32-byte `0xFF` prefix). -/
def bug02AcceptEval (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  if !publicKeyIsCanonicalPure theirEk then
    .error (.invalidMessage .preKey .decryptionFailed)
  else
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
            | none => some (dh1 ++ dh2 ++ dh3)
            | some opk =>
              let dh4 := (x25519Ref opk.privateKey.bytes theirEk.bytes).toList
              if dh4 == List.replicate 32 0#8 then none
              else some (dh1 ++ dh2 ++ dh3 ++ dh4)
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

/-- Happy-path domain for `bug02_accept_ok` (`theirEk` canonical, `opk = none`,
non-zero `DH1..DH3`, valid 1569B Kyber ciphertext and 3168B secret key). -/
def Bug02HappyDom (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) : Prop :=
  publicKeyIsCanonicalPure theirEk = true ∧
  ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ((x25519Ref ourIdSk.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ourOpkKp = none ∧
  kpkSec.length = 3168 ∧
  ∃ ctRest : List (BitVec 8), ctBs = 8#8 :: ctRest ∧ ctRest.length = 1568

/-- Closed tail region (`B37..B60`, `B64`, `B67`) bit-for-bit identical between
`pqxdhAcceptIR` and `bug02AcceptIR`. -/
private def isBug02Tail (b : Nat) : Bool :=
  (37 ≤ b && b ≤ 60) || b == 64 || b == 67

private theorem isBug02Tail_closed_check :
    ((List.range pqxdhAcceptIR.blocks.length).all fun b =>
      !isBug02Tail b ||
      match pqxdhAcceptIR.blocks[b]? with
      | none => true
      | some blk =>
        (bug02AcceptIR.blocks[b]? == some blk) &&
        (termSuccs blk.term).all isBug02Tail) = true := by
  decide +kernel

private theorem tail_transfer_to_bug02 {callees : VDec.IR.CalleeEnv}
    {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {exitHook : Nat → List Val → SepProp → Prop}
    {bid : Nat} {args : List Val} {P : SepProp}
    (hb : isBug02Tail bid = true)
    (h : IRReachesExit pqxdhAcceptIR callees ab post tailPost exitHook
      bid args P) :
    IRReachesExit bug02AcceptIR callees ab post tailPost exitHook
      bid args P := by
  refine irReachesExit_map_fn (fn1 := pqxdhAcceptIR) (fn2 := bug02AcceptIR)
    (fun b => isBug02Tail b = true) rfl
    (fun b hR => ?_) (fun b blk hR hblk b' hb' => ?_) hb h
  · by_cases hlt : b < pqxdhAcceptIR.blocks.length
    · have hall := List.all_eq_true.mp isBug02Tail_closed_check b
        (List.mem_range.mpr hlt)
      simp only [hR, Bool.not_true, Bool.false_or] at hall
      cases hblk : pqxdhAcceptIR.blocks[b]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp hblk) (Nat.not_le.mpr hlt)
      | some blk =>
        simp only [hblk, Bool.and_eq_true, beq_iff_eq] at hall
        exact hall.1.symm
    · have hlt2 : ¬ b < bug02AcceptIR.blocks.length := by
        have hlen : bug02AcceptIR.blocks.length = pqxdhAcceptIR.blocks.length := by
          decide
        rw [hlen]; exact hlt
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt),
        List.getElem?_eq_none (Nat.le_of_not_lt hlt2)]
  · have hlt : b < pqxdhAcceptIR.blocks.length :=
      (List.getElem?_eq_some_iff.mp hblk).1
    have hall := List.all_eq_true.mp isBug02Tail_closed_check b
      (List.mem_range.mpr hlt)
    simp only [hR, Bool.not_true, Bool.false_or, hblk, Bool.and_eq_true,
      beq_iff_eq] at hall
    exact List.all_eq_true.mp hall.2 b' hb'

private theorem bug02_symSigs_eq :
    bug02AcceptMachCFG.symSigs = pqxdhAcceptMachCFG.symSigs := by decide

private theorem bug02_sretSyms_eq :
    bug02AcceptMachCFG.sretSyms = pqxdhAcceptMachCFG.sretSyms := by decide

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

private theorem merge_sec_32 (secBuf : BitVec 64) (a b : List (BitVec 8))
    (ha : a.length ≤ 96) (hb : b.length = 32) :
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

/-! ## 2. Main Happy-Path `AbiCallOk` Theorem -/

set_option maxHeartbeats 1200000 in
/-- Straight-line happy-path `AbiCallOk` for `Natural/Bug02` `bug02AcceptAtom`
(`B0..B5 → B9..B12 → B14 → B26..B29 → B37..B46 → B59 → B60`), reusing
`PqxdhAcceptTail` (`secCap := 160`) for `B37..B60`. -/
theorem bug02_accept_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (hdecapsLen : ∀ dk ct,
      dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    (hcode : ctx ⊢ CodeAtomLoaded bug02AcceptAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug02AcceptAtom.id off = none)
    (hro400 : ctx ⊢ RODataAtomLoaded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom pl)
    (hro4d0 : ctx ⊢ RODataAtomLoaded cst16_off4d0Atom pl)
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
    (hcan : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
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
    (happend : ∀ selfP otherP dq cap bs other pa sa,
      AbiCallOk onExit (pl.atomAddr vecAppendElementsAtom.id) ctx
        (vecAppendElementsSpec m.Heap m.Block selfP otherP dq cap bs other
          pa sa (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))))
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail : Nat)
    (hhappy : Bug02HappyDom ourIdSk ourSpkKp theirIk theirEk
      kpkSec ctBs ourOpkKp) :
    AbiCallOk onExit (pl.atomAddr bug02AcceptAtom.id) ctx
      (pqxdhAcceptSpecOf true
        (bug02AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk
          kpkSec ctBs ourOpkKp)
        m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess physAvail slotsAvail
        pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
        (4944 + pqxdhAcceptSubStack m)) := by
  rcases hhappy with
    ⟨hcanT, hdh1f, hdh2f, hdh3f, rfl, hkpk3168, ctRest, hctEq, hct1568⟩
  apply abiCallOk_absorb_ctx
  have hnv : ∀ {sym : TargetRef} (r : RelocSite),
      r ∈ bug02AcceptAtom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bug02AcceptAtom.id r.offset = none :=
    fun r _ _ _ => hnoVen r.offset
  have hdp := calleeEntryOk_abi_sret (symId := 5)
    (symName := kyber1024DecapsulateSym) rfl hnv
    (onExit := onExit) (atom := bug02AcceptAtom) (pl := pl) (ctx := ctx)
    (maxCalleeStack := pqxdhAcceptSubStack m)
    (symSigs := pqxdhAcceptMachCFG.symSigs)
    (sretSyms := pqxdhAcceptMachCFG.sretSyms) (P := pqxdhMutDp kyberDecaps)
    fun _ ⟨skP, ctP, outP, dqSk, dqCt', sk, ct, hs⟩ =>
      ⟨_, hs, {}, by dsimp only [kyberDecapsTermCallSpec, pqxdhAcceptSubStack]; omega,
        hdecaps skP ctP outP dqSk dqCt' sk ct⟩
  have hep := calleeEntryOk_abi_atom (symId := 8)
    (calleeId := hkdfExpandMultiInfoAtom.id) (by decide) hnv
    (onExit := onExit) (atom := bug02AcceptAtom) (pl := pl) (ctx := ctx)
    (maxCalleeStack := pqxdhAcceptSubStack m)
    (symSigs := pqxdhAcceptMachCFG.symSigs)
    (sretSyms := pqxdhAcceptMachCFG.sretSyms) (P := pqxdhMutEp F m)
    fun _ ⟨hP, icP, iP, oP, dqH, dqC, dqI, prk, info, okmLen, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp only [hkdfExpandMultiInfoSpec, pqxdhAcceptSubStack]; omega,
        hexp hP icP iP oP dqH dqC dqI prk info okmLen pa sa⟩
  have hxp := calleeEntryOk_abi_atom (symId := 9)
    (calleeId := hkdfExtractAtom.id) (by decide) hnv
    (onExit := onExit) (atom := bug02AcceptAtom) (pl := pl) (ctx := ctx)
    (maxCalleeStack := pqxdhAcceptSubStack m)
    (symSigs := pqxdhAcceptMachCFG.symSigs)
    (sretSyms := pqxdhAcceptMachCFG.sretSyms) (P := pqxdhMutXp F m)
    fun _ ⟨oP, sP, iP, dqS, dqI, salt?, ikm, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp only [hkdfExtractSpec, pqxdhAcceptSubStack]; omega,
        hext oP sP iP dqS dqI salt? ikm pa sa⟩
  have hcallees := pqxdhPatchCallees_ok bug02AcceptAtom m
    (pqxdhMutDp kyberDecaps) (pqxdhMutEp F m) (pqxdhMutXp F m) hnv halloc
    hdealloc hshim hcan hagr hmemcpy happend hdp hep hxp
  rw [← bug02_symSigs_eq, ← bug02_sretSyms_eq] at hcallees
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    bug02AcceptAtom bug02AcceptMachCFG bug02AcceptHints bug02AcceptIR
    (pqxdhAcceptCallees pl m (pqxdhMutDp kyberDecaps) (pqxdhMutEp F m)
      (pqxdhMutXp F m))
    _ 1 0 (pqxdhAcceptSubStack m) hcode bug02Accept_decompiled bug02Accept_all64
    rfl rfl rfl (by dsimp only [pqxdhAcceptSpecOf]; rfl)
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
                ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec none
                selfSess ∗
              RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
              m.Heap physAvail slotsAvail ∗
              VDec.IR.allocasUninit ab bug02AcceptIR.allocas 0)) ?_
        refine VDec.IR.IRReaches.pure_left
          fun ⟨hsretEq, hparEq, hsretAl, hsret104, hterm_imp, hpa0, hsa0⟩ => ?_
        subst a8 a0
        have hterm : Kyber1024DecapsTerminates kpkSec := hterm_imp trivial
        let acceptRes := bug02AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk
          theirEk kpkSec ctBs none
        let postSpec : AbiSpec :=
          { stackNeed := 4944 + pqxdhAcceptSubStack m
            pre := fun rb => ctx ∗ (pqxdhAcceptSpecOf true acceptRes m.Heap m.Block
              sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp
              theirIk theirEk kpkPub kpkSec ctBs none selfSess physAvail
              slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
              (4944 + pqxdhAcceptSubStack m)).pre rb
            post := (pqxdhAcceptSpecOf true acceptRes m.Heap m.Block
              sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp
              theirIk theirEk kpkPub kpkSec ctBs none selfSess physAvail
              slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
              (4944 + pqxdhAcceptSubStack m)).post }
        set dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
        set dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
        set dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
        have hdh1_len : dh1.length = 32 := (x25519Ref _ _).toList_length
        have hdh2_len : dh2.length = 32 := (x25519Ref _ _).toList_length
        have hdh3_len : dh3.length = 32 := (x25519Ref _ _).toList_length
        have hpa160 : mallocPhysCost 160 ≤ mallocPhysCost 192 := by decide
        have hsa160 : mallocSlotsCost 160 ≤ mallocSlotsCost 192 := by decide
        let pPost : List Val → SepProp := fun retVals =>
          VDec.Lift.abiCallPostSret postSpec [.i64 sretPtr, .i64 paramsPtr]
            0 retVals ∗ VDec.IR.allocasUninit ab bug02AcceptIR.allocas 0
        let pTail : List Val → SepProp := fun retVals =>
          VDec.Lift.abiCallPostSret postSpec [.i64 sretPtr, .i64 paramsPtr]
            0 retVals
        let env : PqxdhMutEnv ctx m acceptRes (pqxdhMutDp kyberDecaps)
            (pqxdhMutEp F m) (pqxdhMutXp F m) pPost pTail
            (fun _ _ _ => False) :=
          { ab := ab, hab_bnd := hab_bnd, hab_mod16 := hab_mod16,
            sretPtr := sretPtr, paramsPtr := paramsPtr, ctBoxPtr := ctBoxPtr,
            dqP := dqP, dqCt := dqCt, ourIk := ourIk, ourIdSk := ourIdSk,
            ourSpkKp := ourSpkKp, theirIk := theirIk, theirEk := theirEk,
            kpkPub := kpkPub, kpkSec := kpkSec, ctBs := ctBs, ourOpkKp := none,
            selfSess := selfSess, physAvail := physAvail, slotsAvail := slotsAvail,
            hsretAl := hsretAl, hsret104 := hsret104, hpa0 := hpa0, hsa0 := hsa0,
            hro400 := hro400, hro4d0 := hro4d0, hro362 := hro362,
            hret_err := fun err _ _ herr _ _ => (by
              exfalso
              have hok : acceptRes = .ok (pqxdhDeriveKeys F
                  ((dh1 ++ dh2 ++ dh3) ++ kyberDecaps kpkSec ctRest)) := by
                dsimp only [acceptRes]; unfold bug02AcceptEval
                rw [hcanT, hctEq]; dsimp only
                have h1 : (x25519Ref ourSpkKp.privateKey.bytes
                    theirIk.publicKey.bytes).toList = dh1 := rfl
                have h2 : (x25519Ref ourIdSk.bytes theirEk.bytes).toList = dh2 := rfl
                have h3 : (x25519Ref ourSpkKp.privateKey.bytes
                    theirEk.bytes).toList = dh3 := rfl
                rw [h1, hdh1f, h2, hdh2f, h3, hdh3f]
                simp [hct1568, hkpk3168]
              rw [hok] at herr; cases herr),
            hpost_of_tail := by
              dsimp only [pPost, pTail, VDec.IR.allocasUninit, bug02AcceptIR]; sep_perm,
            secCap := 160,
            hsecCap := Or.inr rfl }
        refine VDec.IR.IRReaches.conseq
          (by dsimp only [VDec.IR.allocasUninit, bug02AcceptIR]; sep_perm)
          (irReachesCore_of_exitFalse ?_)
        change IRReachesExit bug02AcceptIR
          (pqxdhAcceptCallees pl m (pqxdhMutDp kyberDecaps)
            (pqxdhMutEp F m) (pqxdhMutXp F m)) ab
          pPost pTail (fun _ _ _ => False) 0
          [.i64 sretPtr, .i64 paramsPtr] _
        -- B0: zero [ab 0 + 760], is_canonical(theirEk)
        ir_enter
        ir_sep_apply (uninit_split (ab 0) 760 4096 (by decide))
        ir_sep_apply (uninit_split (ab 0 + 760#64) 8 4088 (by decide))
        dsimp only [RecipientParamsOwn]
        ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
        ir_steps
        ir_sep_apply (forget_u64 (ab 0 + 760#64) 0#64)
        ir_sep_apply (uninit_merge (ab 0 + 760#64) 8 4088 (by decide))
        ir_sep_apply (uninit_merge (ab 0) 760 4096 (by decide))
        ir_call (publicKeyIsCanonicalSpec (paramsPtr + 0xa0#64) dqP theirEk)
          with canRet
        · ir_pure_left hcanRet
          rw [hcanT] at hcanRet; simp only [↓reduceIte] at hcanRet
          ir_steps
          ir_branch hcanZ
          · exfalso
            have hbit := congrArg (·.getLsbD 0) hcanRet
            rw [BitVec.truncate_eq_setWidth] at hbit
            simp at hbit
            simp [hbit] at hcanZ
          · -- B1: rust_no_alloc_shim, rust_alloc(160, 1)
            ir_enter
            ir_call rustNoAllocShimSpec
            ir_steps
            ir_call (rdlAllocSpec m.Heap m.Block physAvail slotsAvail
              m.mallocStackNeed) with secBuf
            · ir_pure_left ⟨hsecNe, _, _, hsecBnd⟩
              ir_steps
              ir_branch hsecZ
              · exfalso; simp [hsecNe] at hsecZ
              · -- B2: init secBuf (len = 0, cap = 160, NO 0xFF prefix!), DH1
                set pa1 := physAvail - mallocPhysCost 160
                set sa1 := slotsAvail - mallocSlotsCost 160
                ir_enter
                ir_sep_apply (uninit_split (ab 0) 8 4848 (by decide))
                ir_sep_apply (uninit_split (ab 0 + 8#64) 8 4840 (by decide))
                ir_sep_apply (uninit_split (ab 0 + 16#64) 8 4832 (by decide))
                ir_sep_apply (uninit_split (ab 0 + 24#64) 24 4808 (by decide))
                dsimp only [IdentityKeyPairAt, KeyPairAt, IdentityKeyAt]
                ir_pure_left _; ir_pure_left _
                simp only [BitVec.add_assoc]
                ir_steps
                have hpa1_32 : mallocPhysCost 32 ≤ pa1 := by
                  unfold pqxdhAcceptPhysNeed at hpa0; omega
                have hsa1_32 : mallocSlotsCost 32 ≤ sa1 := by
                  unfold pqxdhAcceptSlotsNeed at hsa0; omega
                ir_call (abiCallSpecSret 2 0
                  (privateKeyCalculateAgreementSpec m (ab 0 + 24#64)
                    (paramsPtr + 0x60#64) (paramsPtr + 0x80#64)
                    dqP dqP ourSpkKp.privateKey theirIk.publicKey pa1 sa1))
                · dsimp only [CurveAgreementResultOwn]
                  dsimp only [dh1] at hdh1f
                  simp only [hdh1f, Bool.false_eq_true, ↓reduceIte]
                  ir_pure_left _; dsimp only [RustBoxSliceOwn]
                  ir_exists dh1Buf; ir_pure_left ⟨_, _, hdh1Ne, hdh1Bnd⟩
                  simp only [
                    show (x25519Ref ourSpkKp.privateKey.bytes
                      theirIk.publicKey.bytes).toList.length = 32 from hdh1_len,
                    show ¬(32 = 0) by decide, ↓reduceIte,
                    BitVec.add_assoc, BitVec.reduceAdd]
                  ir_steps
                  ir_branch heq1
                  · exfalso; revert heq1; decide
                  · -- B3 → B4 → B5: copy dh1 to secBuf[0..32], len = 32, free dh1Buf
                    ir_enter; ir_steps
                    ir_branch hcs1
                    · exfalso; revert hcs1; decide
                    · ir_enter; ir_steps
                      ir_branch hdh1z
                      · exfalso; revert hdh1z; decide
                      · ir_enter
                        ir_sep_apply (uninit_split secBuf 32 128 (by decide))
                        ir_call (memcpyUninitSpec .full dh1)
                        · ir_pure_left _; ir_steps
                          ir_sep_apply (forget_ptsTo dh1Buf dh1 32 hdh1_len)
                          set pa2 := pa1 - mallocPhysCost 32
                          set sa2 := sa1 - mallocSlotsCost 32
                          ir_call (freeBlockNoRefundSpec m.Heap m.Block dh1Buf 32
                            pa2 sa2 m.freeStackNeed)
                          · -- B9: DH2 = agreement(ourIdSk, theirEk)
                            ir_steps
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
                              dsimp only [dh2] at hdh2f
                              simp only [hdh2f, Bool.false_eq_true, ↓reduceIte]
                              ir_pure_left _; dsimp only [RustBoxSliceOwn]
                              ir_exists dh2Buf; ir_pure_left ⟨_, _, hdh2Ne, hdh2Bnd⟩
                              simp only [
                                show (x25519Ref ourIdSk.bytes
                                  theirEk.bytes).toList.length = 32 from hdh2_len,
                                show ¬(32 = 0) by decide, ↓reduceIte,
                                BitVec.add_assoc, BitVec.reduceAdd]
                              ir_steps
                              ir_branch heq2
                              · exfalso; revert heq2; decide
                              · -- B10 → B11 → B12: copy dh2 to secBuf[32..64]
                                ir_enter; ir_steps
                                ir_branch hhi2
                                · exfalso; revert hhi2; decide
                                · ir_enter; ir_steps
                                  ir_branch hdh2z
                                  · exfalso; revert hdh2z; decide
                                  · ir_enter
                                    ir_sep_apply (uninit_split (secBuf + 32#64) 32 96
                                      (by decide))
                                    simp only [BitVec.add_assoc]
                                    ir_call (memcpyUninitSpec .full dh2)
                                    · ir_pure_left _; ir_steps
                                      ir_sep_apply (forget_ptsTo dh2Buf dh2 32
                                        hdh2_len)
                                      set pa3 := pa2 - mallocPhysCost 32
                                      set sa3 := sa2 - mallocSlotsCost 32
                                      ir_call (freeBlockNoRefundSpec m.Heap m.Block
                                        dh2Buf 32 pa3 sa3 m.freeStackNeed)
                                      · -- B14: DH3 = agreement(spkSk, theirEk)
                                        ir_steps
                                        have hmerge2 :
                                            (ptsTo secBuf .full dh1 ∗
                                              ptsTo (secBuf + 32#64) .full dh2) ⊢
                                            ptsTo secBuf .full (dh1 ++ dh2) := by
                                          rw [show (32#64 : BitVec 64) =
                                              BitVec.ofNat 64 dh1.length by
                                            simp [hdh1_len]]
                                          exact merge_sec_32 secBuf dh1 dh2
                                            (by omega) hdh2_len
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
                                            (ab 0 + 24#64) (paramsPtr + 0x60#64)
                                            (paramsPtr + 0xa0#64) dqP dqP
                                            ourSpkKp.privateKey theirEk pa3 sa3))
                                        · dsimp only [CurveAgreementResultOwn]
                                          dsimp only [dh3] at hdh3f
                                          simp only [hdh3f, Bool.false_eq_true,
                                            ↓reduceIte]
                                          ir_pure_left _; dsimp only [RustBoxSliceOwn]
                                          ir_exists dh3Buf
                                          ir_pure_left ⟨_, _, hdh3Ne, hdh3Bnd⟩
                                          simp only [
                                            show (x25519Ref ourSpkKp.privateKey.bytes
                                              theirEk.bytes).toList.length = 32 from
                                              hdh3_len,
                                            show ¬(32 = 0) by decide, ↓reduceIte,
                                            BitVec.add_assoc, BitVec.reduceAdd]
                                          ir_steps
                                          ir_branch hne3
                                          · -- B26 → B27 → B28 → B29 → B37
                                            ir_enter; ir_steps
                                            ir_branch hhi3
                                            · exfalso; revert hhi3; decide
                                            · ir_enter; ir_steps
                                              ir_branch hdh3z
                                              · exfalso; revert hdh3z; decide
                                              · ir_enter
                                                ir_sep_apply (uninit_split
                                                  (secBuf + 64#64) 32 64 (by decide))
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
                                                  · dsimp only [OptKeyPairAt]
                                                    ir_exists opkPad
                                                    ir_pure_left ⟨_, hopkPad⟩
                                                    ir_steps
                                                    ir_branch hopkEq
                                                    · exfalso; revert hopkEq; decide
                                                    · ir_enter; ir_steps
                                                      have hmerge3 :
                                                          (ptsTo secBuf .full (dh1 ++ dh2) ∗
                                                            ptsTo (secBuf + 64#64) .full dh3) ⊢
                                                          ptsTo secBuf .full
                                                            ((dh1 ++ dh2) ++ dh3) := by
                                                        rw [show (64#64 : BitVec 64) =
                                                            BitVec.ofNat 64 (dh1 ++ dh2).length by
                                                          simp [hdh1_len, hdh2_len]]
                                                        exact merge_sec_32 secBuf
                                                          (dh1 ++ dh2) dh3
                                                          (by simp [hdh1_len, hdh2_len])
                                                          hdh3_len
                                                      ir_sep_apply hmerge3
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
                                                      -- Repack RecipientParamsOwn & hand off
                                                      -- to PqxdhAcceptTail at B37!
                                                      have hreId :
                                                          (IdentityKeyAt paramsPtr dqP ourIk ∗
                                                            PrivateKeyAt (paramsPtr + 0x20#64)
                                                              dqP ourIdSk) ⊢
                                                          IdentityKeyPairAt paramsPtr dqP
                                                            ourIk ourIdSk := by
                                                        dsimp only [IdentityKeyPairAt]
                                                        exact pure_sepConj_intro_left
                                                          (by bv_omega) Entails.rfl
                                                      have hreSpk :
                                                          (PublicKeyAt (paramsPtr + 0x40#64)
                                                              dqP ourSpkKp.publicKey ∗
                                                            PrivateKeyAt (paramsPtr + 0x60#64)
                                                              dqP ourSpkKp.privateKey) ⊢
                                                          KeyPairAt (paramsPtr + 0x40#64) dqP
                                                            ourSpkKp := by
                                                        dsimp only [KeyPairAt]
                                                        simp only [BitVec.add_assoc,
                                                          BitVec.reduceAdd]
                                                        exact pure_sepConj_intro_left
                                                          (by bv_omega) Entails.rfl
                                                      have hreOpk :
                                                          (ptsToU8 (paramsPtr + 0xe8#64) dqP 0#8 ∗
                                                            ptsTo (paramsPtr + 0xe9#64) dqP opkPad) ⊢
                                                          OptKeyPairAt (paramsPtr + 0xe8#64) dqP
                                                            none := by
                                                        dsimp only [OptKeyPairAt]
                                                        refine Entails.trans ?_
                                                          (sepExists_intro _ opkPad)
                                                        refine pure_sepConj_intro_left
                                                          ⟨by bv_omega, hopkPad⟩ ?_
                                                        simp only [BitVec.add_assoc,
                                                          BitVec.reduceAdd]
                                                        exact Entails.rfl
                                                      have hrePar :
                                                          (IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk ∗
                                                            KeyPairAt (paramsPtr + 0x40#64) dqP ourSpkKp ∗
                                                            IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
                                                            PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
                                                            KemKeyPairOwn m.Block
                                                              (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
                                                            ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
                                                            OptKeyPairAt (paramsPtr + 0xe8#64) dqP none ∗
                                                            ptsToU8 (paramsPtr + 0x129#64) dqP
                                                              (if selfSess then 1#8 else 0#8) ∗
                                                            ptsTo (paramsPtr + 0x12a#64) dqP pad6) ⊢
                                                          RecipientParamsOwn m.Block paramsPtr ctBoxPtr
                                                            dqP ourIk ourIdSk ourSpkKp theirIk theirEk
                                                            kpkPub kpkSec none selfSess := by
                                                        dsimp only [RecipientParamsOwn]
                                                        refine Entails.trans ?_
                                                          (sepExists_intro _ pad6)
                                                        exact pure_sepConj_intro_left ⟨hpar304, hpad6⟩
                                                          Entails.rfl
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
                                                      ir_sep_apply hreOurIk
                                                      ir_sep_apply hreTheirIk
                                                      ir_sep_apply hreId
                                                      ir_sep_apply hreSpk
                                                      ir_sep_apply hreOpk
                                                      ir_sep_apply hrePar
                                                      set secPre := dh1 ++ dh2 ++ dh3
                                                      have hsecPre96 : secPre.length = 96 := by
                                                        simp [secPre, hdh1_len, hdh2_len, hdh3_len]
                                                      have hpa_160_192 :
                                                          mallocPhysCost 160 ≤
                                                            mallocPhysCost 192 := by decide
                                                      have hsa_160_192 :
                                                          mallocSlotsCost 160 ≤
                                                            mallocSlotsCost 192 := by decide
                                                      have hpa_end :
                                                          physAvail - pqxdhAcceptPhysNeed ≤
                                                            pa4 - mallocPhysCost 32 := by
                                                        dsimp only [pa4, pa3, pa2, pa1]
                                                        unfold pqxdhAcceptPhysNeed at hpa0 ⊢
                                                        clear * - hpa0 hpa_160_192; omega
                                                      have hsa_end :
                                                          slotsAvail - pqxdhAcceptSlotsNeed ≤
                                                            sa4 - mallocSlotsCost 32 := by
                                                        dsimp only [sa4, sa3, sa2, sa1]
                                                        unfold pqxdhAcceptSlotsNeed at hsa0 ⊢
                                                        clear * - hsa0 hsa_160_192; omega
                                                      have htail := pqxdh_mut_b37_ct_stage env
                                                        (secBuf := secBuf) (secPre := secPre)
                                                        (pa := pa4) (sa := sa4) hsecNe
                                                        (by dsimp only [env]; omega)
                                                        (fun h => by
                                                          dsimp only [env] at h; rw [hctEq] at h; cases h)
                                                        (fun b0 r h hne => by
                                                          dsimp only [env] at h; rw [hctEq] at h
                                                          cases h; exact absurd rfl hne)
                                                        (fun r h hlen => by
                                                          dsimp only [env] at h; rw [hctEq] at h
                                                          cases h; simp [hct1568] at hlen)
                                                        hpa_end hsa_end
                                                        (fun ctPtr ctRest' hct' hct1568' hctBox16
                                                            hctNe hctBnd => by
                                                          have hcrEq : ctRest' = ctRest := by
                                                            dsimp only [env] at hct'
                                                            rw [hctEq] at hct'; cases hct'; rfl
                                                          subst hcrEq
                                                          refine pqxdh_mut_b41_to_ret env hdecapsLen
                                                            hsecNe hsecBnd hct' hct1568' hctBox16 hctNe hctBnd
                                                            (Or.inl (by dsimp only [env]; omega))
                                                            (by
                                                              dsimp only [acceptRes, env]
                                                              unfold bug02AcceptEval
                                                              rw [hcanT, hctEq]; dsimp only
                                                              have h1 : (x25519Ref ourSpkKp.privateKey.bytes
                                                                  theirIk.publicKey.bytes).toList = dh1 := rfl
                                                              have h2 : (x25519Ref ourIdSk.bytes
                                                                  theirEk.bytes).toList = dh2 := rfl
                                                              have h3 : (x25519Ref ourSpkKp.privateKey.bytes
                                                                  theirEk.bytes).toList = dh3 := rfl
                                                              rw [h1, hdh1f, h2, hdh2f, h3, hdh3f]
                                                              simp [secPre, hct1568, hkpk3168])
                                                            hterm
                                                            (by
                                                              dsimp only [pa4, pa3, pa2, pa1]
                                                              unfold pqxdhAcceptPhysNeed at hpa0
                                                              clear * - hpa0 hpa_160_192; omega)
                                                            (by
                                                              dsimp only [sa4, sa3, sa2, sa1]
                                                              unfold pqxdhAcceptSlotsNeed at hsa0
                                                              clear * - hsa0 hsa_160_192; omega)
                                                            ?_
                                                          dsimp only [pTail]
                                                          change _ ⊢ postSpec.post
                                                            (VDec.Lift.regsOfArgsSret
                                                              [.i64 sretPtr, .i64 paramsPtr]) {}
                                                          dsimp only [postSpec, pqxdhAcceptSpecOf]
                                                          refine Entails.trans ?_
                                                            (sepExists_intro _
                                                              (pa4 - mallocPhysCost 32))
                                                          refine Entails.trans ?_
                                                            (sepExists_intro _
                                                              (sa4 - mallocSlotsCost 32))
                                                          refine pure_sepConj_intro_left
                                                            ⟨hpa_end, hsa_end⟩ ?_
                                                          sep_cancel)
                                                      exact IRReachesExit.conseq
                                                        (by
                                                          dsimp only [env, RustBoxSliceOwn]
                                                          simp only [hsecPre96]; sep_cancel)
                                                        (tail_transfer_to_bug02 (by decide) htail)
                                                · exact ⟨by rw [hdh3_len]; rfl, by bv_omega, hdh3Bnd⟩
                                          · exfalso; revert hne3; decide
                                        · exact ⟨rfl, rfl, rfl,
                                            by have := hab_bnd
                                               have : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by
                                                 decide
                                               bv_omega,
                                            hpa3_32, hsa3_32⟩
                                    · exact ⟨by rw [hdh2_len]; rfl, by bv_omega, hdh2Bnd⟩
                            · exact ⟨rfl, rfl, rfl,
                                by have := hab_bnd
                                   have : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
                                   bv_omega,
                                hpa2_32, hsa2_32⟩
                        · exact ⟨by rw [hdh1_len]; rfl, by bv_omega, hdh1Bnd⟩
                · exact ⟨rfl, rfl, rfl,
                    by have := hab_bnd
                       have : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
                       bv_omega,
                    hpa1_32, hsa1_32⟩
            · exact ⟨by decide, by decide, by decide, by decide,
                by rw [show (BitVec.zeroExtend 64 160#32).toNat = 160 from rfl]
                   have : mallocPhysCost 160 ≤ mallocPhysCost 192 := by decide
                   unfold pqxdhAcceptPhysNeed at hpa0; omega,
                by rw [show (BitVec.zeroExtend 64 160#32).toNat = 160 from rfl]
                   have : mallocSlotsCost 160 ≤ mallocSlotsCost 192 := by decide
                   unfold pqxdhAcceptSlotsNeed at hsa0; omega⟩
        · exact ⟨rfl, by bv_omega⟩

end BugInjection.Proofs.Computational.Tier1a.Bug02Accept
