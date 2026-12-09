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
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber
import LibsignalBinary.Proofs.Protocol.Pqxdh3
import LibsignalBinary.Proofs.Protocol.Pqxdh4a
import GeneratedLean.ProtocolAtoms
meta import ProofLib

/-!
# Bob PQXDH Session Initialization `SampleNTT` Divergence (`Protocol.PqxdhStuckDiv`)

Lifts `<Pqxdh as Handshake>::accept` (`P122`) and `ratchet::initialize_bob_session` (`P123`) to
the genuine loop-diverging `SampleNttDivBase.SampleNttStuckPost pl` and
`SampleNttDivBase.SampleNttExcuseCtx onExit pl` contracts (matching
`Cli.ExtDepsProtocol.initialize_bob_session_stuck`) via `SampleNttDivKyber.kyber1024_decaps_stuck_ok`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PqxdhStuckDiv

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow emp
  pers_dup ptsTo ptsToUninit regsOwn sepConj_emp sepConj_mono_left sepConj_mono_right
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (step_atom_call26_enter)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (kyberDecapsSym)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (
  SampleNttStuckPost SampleNttExcuseCtx sampleNttStuckPost_absorb reaches_of_sampleNttStuck
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonPlacement)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber (kyber1024_decaps_stuck_ok)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolPqxdhCanonPlacement ProtocolPqxdhCanonCtx
  ProtocolAllocDropCtx ProtocolCoreCtx
  ProtocolMergedRoCtx ProtocolRatchetPqxdhCtx
  kyber1024DecapsulateSym
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolPqxdhAcceptCtx ProtocolInitBobSessionCtx
  protocolRatchetPqxdhCtx_to_pqxdhAccept protocolRatchetPqxdhCtx_to_initBobSession
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn KemKeyPairOwn KeyPairAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  publicKeyIsCanonicalAtom publicKeyIsCanonicalSpec ProtocolExtSupplement
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptSym initializeBobSessionSym RecipientParamsOwn pqxdhBobPreDecapsOk
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  pqxdhAcceptAtom initializeBobSessionAtom reaches_split_uninit
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3 (pqxdh_accept_atom_stuck_of_decaps_gen_of_ctx)

/-! ## 1. `<Pqxdh as Handshake>::accept` Divergence into `SampleNttDivBase.SampleNttStuckPost` -/

/-- Parameterized `<Pqxdh as Handshake>::accept` stuckness propagation into
`SampleNttDivBase.SampleNttStuckPost pl` given a `kyber_decaps` stuckness hook `hdecaps_stuck`. -/
theorem pqxdh_accept_atom_stuck_of_decaps_of_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail cap : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hacc : ctx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hdecaps_stuck : ∀ (rbDec : MachineRegs) (ctRest : List (BitVec 8)) (Frame : SepProp),
      rbDec.sp.toNat % 16 = 0 →
      kpkSec.length = 3168 → ctRest.length = 1568 →
      ¬ Kyber1024DecapsTerminates kpkSec →
      Reaches onExit (pl.symAddr kyberDecapsSym)
        (ctx ∗ regsOwn rbDec ∗ StackBelow rbDec.sp 36096 ∗
          ptsTo rbDec.x0 .full kpkSec ∗ ptsTo rbDec.x1 .full ctRest ∗
          ptsToUninit rbDec.x8 32 ∗ Frame)
        (SampleNttStuckPost pl))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hcap : 4944 + pqxdhAcceptSubStack m ≤ cap)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = paramsPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hpreOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa0 : pqxdhAcceptPhysNeed ≤ physAvail) (hsa0 : pqxdhAcceptSlotsNeed ≤ slotsAvail) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail)
      (SampleNttStuckPost pl) :=
  pqxdh_accept_atom_stuck_of_decaps_gen_of_ctx F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
    physAvail slotsAvail cap hpl hplCanon hextCrypto hextSupp hacc hcore halloc_ctx hcanonCtx hro hrt hm hcanon
    (fun rbDec ctRest Frame hspDec hkLen hctLen hdivD => by
      have hstk36 : StackBelow rbDec.sp (pqxdhAcceptSubStack m) ⊢ StackBelow rbDec.sp 36096 := by
        apply AtomSep.stackBelow_shrink; unfold pqxdhAcceptSubStack; omega
      have htb : pl.symAddr kyber1024DecapsulateSym = pl.symAddr kyberDecapsSym := rfl
      rw [htb]
      refine Reaches.mono_pre ?_ (hdecaps_stuck rbDec ctRest Frame hspDec hkLen hctLen hdivD)
      sep_rw [hstk36]; sep_perm)
    hsp0 hcap hx8 hx0 hsretAl hsret104 hpreOk hdiv hpa0 hsa0

theorem pqxdh_accept_atom_stuck_of_decaps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail cap : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hdecaps_stuck : ∀ (rbDec : MachineRegs) (ctRest : List (BitVec 8)) (Frame : SepProp),
      rbDec.sp.toNat % 16 = 0 →
      kpkSec.length = 3168 → ctRest.length = 1568 →
      ¬ Kyber1024DecapsTerminates kpkSec →
      Reaches onExit (pl.symAddr kyberDecapsSym)
        (ctx ∗ regsOwn rbDec ∗ StackBelow rbDec.sp 36096 ∗
          ptsTo rbDec.x0 .full kpkSec ∗ ptsTo rbDec.x1 .full ctRest ∗
          ptsToUninit rbDec.x8 32 ∗ Frame)
        (SampleNttStuckPost pl))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hcap : 4944 + pqxdhAcceptSubStack m ≤ cap)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = paramsPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hpreOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa0 : pqxdhAcceptPhysNeed ≤ physAvail) (hsa0 : pqxdhAcceptSlotsNeed ≤ slotsAvail) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail)
      (SampleNttStuckPost pl) :=
  pqxdh_accept_atom_stuck_of_decaps_of_ctx F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
    physAvail slotsAvail cap hpl hplCanon hextCrypto hextSupp
    (Entails.trans hrat protocolRatchetPqxdhCtx_to_pqxdhAccept)
    hcore halloc_ctx hcanonCtx hro hrt hm hcanon hdecaps_stuck
    hsp0 hcap hx8 hx0 hsretAl hsret104 hpreOk hdiv hpa0 hsa0

/-- Closed `<Pqxdh as Handshake>::accept` symbol-level divergence from `ProtocolPqxdhAcceptCtx`. -/
theorem pqxdh_accept_sym_stuck_div_of_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail cap : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hplK : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hacc : ctx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hkyber : ctx ⊢ Kyber1024LoadedCtx pl)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hcap : 4944 + pqxdhAcceptSubStack m ≤ cap)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = paramsPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hpreOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa0 : pqxdhAcceptPhysNeed ≤ physAvail) (hsa0 : pqxdhAcceptSlotsNeed ≤ slotsAvail) :
    Reaches onExit (pl.symAddr pqxdhAcceptSym)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail)
      (SampleNttStuckPost pl) := by
  rw [show pl.symAddr pqxdhAcceptSym = pl.atomAddr pqxdhAcceptAtom.id from hpl.sym_51]
  exact pqxdh_accept_atom_stuck_of_decaps_of_ctx F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
    physAvail slotsAvail cap hpl hplCanon hextCrypto hextSupp hacc hcore halloc_ctx hcanonCtx hro hrt hm hcanon
    (fun rbDec ctRest Frame hspD hkLen hctLen hdivD =>
      kyber1024_decaps_stuck_ok hplK hkeccak hkyber hspD (Nat.le_refl 36096) hkLen hctLen hdivD)
    hsp0 hcap hx8 hx0 hsretAl hsret104 hpreOk hdiv hpa0 hsa0

/-- Closed `<Pqxdh as Handshake>::accept` symbol-level divergence into
`SampleNttDivBase.SampleNttStuckPost pl` via `SampleNttDivKyber.kyber1024_decaps_stuck_ok`. -/
theorem pqxdh_accept_sym_stuck_div {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail cap : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hplK : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hkyber : ctx ⊢ Kyber1024LoadedCtx pl)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hcap : 4944 + pqxdhAcceptSubStack m ≤ cap)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = paramsPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hpreOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa0 : pqxdhAcceptPhysNeed ≤ physAvail) (hsa0 : pqxdhAcceptSlotsNeed ≤ slotsAvail) :
    Reaches onExit (pl.symAddr pqxdhAcceptSym)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail)
      (SampleNttStuckPost pl) :=
  pqxdh_accept_sym_stuck_div_of_ctx F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
    physAvail slotsAvail cap hpl hplCanon hplK hkeccak hextCrypto hextSupp
    (Entails.trans hrat protocolRatchetPqxdhCtx_to_pqxdhAccept)
    hcore halloc_ctx hcanonCtx hro hrt hm hkyber hcanon
    hsp0 hcap hx8 hx0 hsretAl hsret104 hpreOk hdiv hpa0 hsa0

/-! ## 2. `ratchet::initialize_bob_session` Divergence (`initialize_bob_session_stuck_div_ok`) -/

/-- Symbol-addressed `SampleNttDivBase.SampleNttStuckPost` propagation for `initialize_bob_session`
from a `pqxdhAcceptSym` stuckness hook. -/
theorem initialize_bob_session_stuck_div_of_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl)
    (hbob : ctx ⊢ ProtocolInitBobSessionCtx pl)
    (acceptPhysNeed acceptSlotsNeed acceptStackNeed : Nat)
    (callPhys callSlots callStack : Nat)
    (hpn : acceptPhysNeed ≤ callPhys := by omega)
    (hsln : acceptSlotsNeed ≤ callSlots := by omega)
    (hsn : 768 + acceptStackNeed ≤ callStack := by omega)
    (rb : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail cap : Nat)
    (haccept_stuck :
      ∀ (rbAcc : MachineRegs) (sretAccPtr : BitVec 64) (capAcc : Nat),
        rbAcc.sp.toNat % 16 = 0 → acceptStackNeed ≤ capAcc →
        rbAcc.x8 = sretAccPtr → rbAcc.x0 = paramsPtr →
        sretAccPtr.toNat % 8 = 0 → sretAccPtr.toNat + 104 ≤ 2 ^ 64 →
        pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        ¬ Kyber1024DecapsTerminates kpkSec →
        acceptPhysNeed ≤ physAvail → acceptSlotsNeed ≤ slotsAvail →
        Reaches onExit (pl.symAddr pqxdhAcceptSym)
          (ctx ∗ regsOwn rbAcc ∗ StackBelow rbAcc.sp capAcc ∗
            ptsToUninit sretAccPtr 104 ∗
            RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
              ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
            RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
            m.Heap physAvail slotsAvail)
          (SampleNttStuckPost pl))
    (hsp : rb.sp.toNat % 16 = 0) (hcap : callStack ≤ cap)
    (hx8 : rb.x8 = sretPtr) (hx0 : rb.x0 = paramsPtr) (hx1 : rb.x1 = ourRatchetKpPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hpre_ok : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa : callPhys ≤ physAvail) (hsa : callSlots ≤ slotsAvail) :
    Reaches onExit (pl.symAddr initializeBobSessionSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 344 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap physAvail slotsAvail)
      (SampleNttStuckPost pl) := by
  unfold initializeBobSessionSym
  rw [hpl.sym_50]
  have hcode : ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl :=
    Entails.trans hbob (by unfold ProtocolInitBobSessionCtx; sep_cancel)
  have _ := hsretAl; have _ := hsret344; have _ := hx8; have _ := hx1
  have h768_cap : 768 ≤ cap := by omega
  sym_stack_alloc 768
  have hsp_bound : 768 ≤ rb.sp.toNat := by omega
  have hsp_lt := rb.sp.isLt
  sym_steps to 0x34
  simp only [BitVec.sub_sub, BitVec.add_assoc, BitVec.reduceAdd]
  have hsub96 : rb.sp - 96#64 = (rb.sp - 768#64) + 672#64 := by bv_omega
  rw [hsub96]
  refine reaches_split_uninit (rb.sp - 768#64) 280 392 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit ((rb.sp - 768#64) + 280#64) 104 288 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbCall
  let sretAccPtr := (rb.sp - 768#64) + 280#64
  let FrameStuck : SepProp :=
    ptsToUninit (rb.sp - 768#64) 280 ∗
    ptsToUninit (((rb.sp - 768#64) + 280#64) + 104#64) 288 ∗
    ptsTo ((rb.sp - 768#64) + 672#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo ((rb.sp - 768#64) + 688#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
    ptsTo ((rb.sp - 768#64) + 704#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
    ptsTo ((rb.sp - 768#64) + 720#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
    ptsTo ((rb.sp - 768#64) + 736#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
    ptsTo ((rb.sp - 768#64) + 752#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
    ptsToUninit sretPtr 344 ∗
    KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp
  let CallRest : SepProp :=
    StackBelow (rb.sp - 768#64) (cap - 768) ∗
    ptsToUninit sretAccPtr 104 ∗
    RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
    RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
    m.Heap physAvail slotsAvail ∗ FrameStuck
  change Reaches onExit (pl.atomAddr initializeBobSessionAtom.id + BitVec.ofNat 64 0x34) _ _
  refine Reaches.mono_pre (by dsimp only [CallRest, FrameStuck, sretAccPtr]; sep_perm)
    (step_atom_call26_enter (R := CallRest) (rb := rbCall)
      (atom := initializeBobSessionAtom) (off := 0x34)
      (r := { offset := 0x34, kind := .call26,
              target := .sym pqxdhAcceptSym false, addend := 0 })
      hcode (by decide) rfl rfl rfl
      (hpl.no_veneers initializeBobSessionAtom.id 0x34) (by decide) (by decide) ?_)
  have htb : pl.targetBase (.sym pqxdhAcceptSym false) = pl.symAddr pqxdhAcceptSym := rfl
  rw [htb]
  let rbAcc : MachineRegs :=
    { rbCall with x30 := (pl.atomAddr initializeBobSessionAtom.id + BitVec.ofNat 64 0x34) + 4#64 }
  have hspAcc_eq : rbAcc.sp = rb.sp - 768#64 := rfl
  have hspAcc_al : rbAcc.sp.toNat % 16 = 0 := by rw [hspAcc_eq]; bv_omega
  have hx8Acc : rbAcc.x8 = sretAccPtr := rfl
  have hx0Acc : rbAcc.x0 = paramsPtr := by dsimp [rbAcc, rbCall]; exact hx0
  have hsretAcc_al : sretAccPtr.toNat % 8 = 0 := by dsimp [sretAccPtr]; bv_omega
  have hsretAcc_104 : sretAccPtr.toNat + 104 ≤ 2 ^ 64 := by dsimp [sretAccPtr]; bv_omega
  have hstuck := haccept_stuck rbAcc sretAccPtr (cap - 768)
    hspAcc_al (by omega) hx8Acc hx0Acc hsretAcc_al hsretAcc_104
    hpre_ok hdiv (by omega) (by omega)
  refine Reaches.mono_pre ?_
    (Reaches.mono_post (fun pc' => sampleNttStuckPost_absorb pl pc' FrameStuck)
      (Reaches.frame FrameStuck hstuck))
  dsimp only [rbAcc, CallRest]
  sep_perm

theorem initialize_bob_session_stuck_div {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (acceptPhysNeed acceptSlotsNeed acceptStackNeed : Nat)
    (callPhys callSlots callStack : Nat)
    (hpn : acceptPhysNeed ≤ callPhys := by omega)
    (hsln : acceptSlotsNeed ≤ callSlots := by omega)
    (hsn : 768 + acceptStackNeed ≤ callStack := by omega)
    (rb : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail cap : Nat)
    (haccept_stuck :
      ∀ (rbAcc : MachineRegs) (sretAccPtr : BitVec 64) (capAcc : Nat),
        rbAcc.sp.toNat % 16 = 0 → acceptStackNeed ≤ capAcc →
        rbAcc.x8 = sretAccPtr → rbAcc.x0 = paramsPtr →
        sretAccPtr.toNat % 8 = 0 → sretAccPtr.toNat + 104 ≤ 2 ^ 64 →
        pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        ¬ Kyber1024DecapsTerminates kpkSec →
        acceptPhysNeed ≤ physAvail → acceptSlotsNeed ≤ slotsAvail →
        Reaches onExit (pl.symAddr pqxdhAcceptSym)
          (ctx ∗ regsOwn rbAcc ∗ StackBelow rbAcc.sp capAcc ∗
            ptsToUninit sretAccPtr 104 ∗
            RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
              ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
            RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
            m.Heap physAvail slotsAvail)
          (SampleNttStuckPost pl))
    (hsp : rb.sp.toNat % 16 = 0) (hcap : callStack ≤ cap)
    (hx8 : rb.x8 = sretPtr) (hx0 : rb.x0 = paramsPtr) (hx1 : rb.x1 = ourRatchetKpPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hpre_ok : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa : callPhys ≤ physAvail) (hsa : callSlots ≤ slotsAvail) :
    Reaches onExit (pl.symAddr initializeBobSessionSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 344 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap physAvail slotsAvail)
      (SampleNttStuckPost pl) :=
  initialize_bob_session_stuck_div_of_ctx m hpl
    (Entails.trans hrat protocolRatchetPqxdhCtx_to_initBobSession)
    acceptPhysNeed acceptSlotsNeed acceptStackNeed callPhys callSlots callStack hpn hsln hsn rb
    sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess ourRatchetKp
    physAvail slotsAvail cap haccept_stuck
    hsp hcap hx8 hx0 hx1 hsretAl hsret344 hpre_ok hdiv hpa hsa

/-- Closed end-to-end `SampleNttDivBase.SampleNttStuckPost` divergence contract from focused
`ProtocolPqxdhAcceptCtx` and `ProtocolInitBobSessionCtx`. -/
theorem initialize_bob_session_stuck_div_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hplK : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hacc : ctx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hbob : ctx ⊢ ProtocolInitBobSessionCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hkyber : ctx ⊢ Kyber1024LoadedCtx pl)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (callPhys callSlots callStack : Nat)
    (hpn : pqxdhAcceptPhysNeed ≤ callPhys := by omega)
    (hsln : pqxdhAcceptSlotsNeed ≤ callSlots := by omega)
    (hsn : 768 + (4944 + pqxdhAcceptSubStack m) ≤ callStack := by omega)
    (rb : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : callStack ≤ cap)
    (hx8 : rb.x8 = sretPtr) (hx0 : rb.x0 = paramsPtr) (hx1 : rb.x1 = ourRatchetKpPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hpre_ok : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa : callPhys ≤ physAvail) (hsa : callSlots ≤ slotsAvail) :
    Reaches onExit (pl.symAddr initializeBobSessionSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 344 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap physAvail slotsAvail)
      (SampleNttStuckPost pl) :=
  initialize_bob_session_stuck_div_of_ctx m hpl hbob
    pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m)
    callPhys callSlots callStack hpn hsln hsn rb
    sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess ourRatchetKp
    physAvail slotsAvail cap
    (fun rbAcc sretAccPtr capAcc hspAcc hcapAcc hx8Acc hx0Acc halAcc h104Acc hpreAcc hdivAcc hpaAcc hsaAcc =>
      pqxdh_accept_sym_stuck_div_of_ctx F kyberDecaps m rbAcc sretAccPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail capAcc hpl hplCanon hplK hkeccak hextCrypto hextSupp hacc hcore hdrop hcanonCtx
        hro hrt hm hkyber hcanon hspAcc hcapAcc hx8Acc hx0Acc halAcc h104Acc hpreAcc hdivAcc hpaAcc hsaAcc)
    hsp hcap hx8 hx0 hx1 hsretAl hsret344 hpre_ok hdiv hpa hsa

/-- Closed end-to-end `SampleNttDivBase.SampleNttStuckPost` divergence contract for
`ratchet::initialize_bob_session` matching `Cli.ExtDepsProtocol.initialize_bob_session_stuck`. -/
theorem initialize_bob_session_stuck_div_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hplK : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hkyber : ctx ⊢ Kyber1024LoadedCtx pl)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (callPhys callSlots callStack : Nat)
    (hpn : pqxdhAcceptPhysNeed ≤ callPhys := by omega)
    (hsln : pqxdhAcceptSlotsNeed ≤ callSlots := by omega)
    (hsn : 768 + (4944 + pqxdhAcceptSubStack m) ≤ callStack := by omega)
    (rb : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : callStack ≤ cap)
    (hx8 : rb.x8 = sretPtr) (hx0 : rb.x0 = paramsPtr) (hx1 : rb.x1 = ourRatchetKpPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hpre_ok : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa : callPhys ≤ physAvail) (hsa : callSlots ≤ slotsAvail) :
    Reaches onExit (pl.symAddr initializeBobSessionSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 344 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap physAvail slotsAvail)
      (SampleNttStuckPost pl) :=
  initialize_bob_session_stuck_div_of_ctx_ok F kyberDecaps m hpl hplCanon hplK hkeccak
    hextCrypto hextSupp (Entails.trans hrat protocolRatchetPqxdhCtx_to_pqxdhAccept)
    (Entails.trans hrat protocolRatchetPqxdhCtx_to_initBobSession)
    hcore hdrop hcanonCtx hro hrt hm hkyber hcanon
    callPhys callSlots callStack hpn hsln hsn rb
    sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess ourRatchetKp
    physAvail slotsAvail cap hsp hcap hx8 hx0 hx1 hsretAl hsret344 hpre_ok hdiv hpa hsa

/-- Discharges `Reaches onExit (pl.symAddr initializeBobSessionSym) ... post` from focused
`ProtocolPqxdhAcceptCtx` and `ProtocolInitBobSessionCtx`. -/
theorem initialize_bob_session_reaches_of_stuck_div_of_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx Frame : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    {post : BitVec 64 → SepProp}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hplK : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hacc : ctx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hbob : ctx ⊢ ProtocolInitBobSessionCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hkyber : ctx ⊢ Kyber1024LoadedCtx pl)
    (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (callPhys callSlots callStack : Nat)
    (hpn : pqxdhAcceptPhysNeed ≤ callPhys := by omega)
    (hsln : pqxdhAcceptSlotsNeed ≤ callSlots := by omega)
    (hsn : 768 + (4944 + pqxdhAcceptSubStack m) ≤ callStack := by omega)
    (rb : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : callStack ≤ cap)
    (hx8 : rb.x8 = sretPtr) (hx0 : rb.x0 = paramsPtr) (hx1 : rb.x1 = ourRatchetKpPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hpre_ok : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa : callPhys ≤ physAvail) (hsa : callSlots ≤ slotsAvail) :
    Reaches onExit (pl.symAddr initializeBobSessionSym)
      ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 344 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap physAvail slotsAvail) ∗ Frame)
      post := by
  have hstuck := initialize_bob_session_stuck_div_of_ctx_ok F kyberDecaps m hpl hplCanon hplK hkeccak
    hextCrypto hextSupp hacc hbob hcore hdrop hcanonCtx hro hrt hm hkyber hcanon
    callPhys callSlots callStack hpn hsln hsn rb
    sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess ourRatchetKp
    physAvail slotsAvail cap hsp hcap hx8 hx0 hx1 hsretAl hsret344 hpre_ok hdiv hpa hsa
  have hdup : ctx ⊢ SampleNttExcuseCtx onExit pl ∗ ctx := by
    conv_lhs => rw [pers_dup ctx]
    exact sepConj_mono_left _ hexc
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left Frame (sepConj_mono_left _ hdup)) (by sep_perm))
    (Reaches.bind (Reaches.frame (SampleNttExcuseCtx onExit pl ∗ Frame) hstuck) fun pc' => ?_)
  exact reaches_of_sampleNttStuck (pl := pl) (R := Frame) (by sep_perm)

/-- Discharges `Reaches onExit (pl.symAddr initializeBobSessionSym) ... post` for arbitrary `post`
when `ctx ⊢ SampleNttDivBase.SampleNttExcuseCtx onExit pl`. -/
theorem initialize_bob_session_reaches_of_stuck_div {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx Frame : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    {post : BitVec 64 → SepProp}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hplK : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hkyber : ctx ⊢ Kyber1024LoadedCtx pl)
    (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (callPhys callSlots callStack : Nat)
    (hpn : pqxdhAcceptPhysNeed ≤ callPhys := by omega)
    (hsln : pqxdhAcceptSlotsNeed ≤ callSlots := by omega)
    (hsn : 768 + (4944 + pqxdhAcceptSubStack m) ≤ callStack := by omega)
    (rb : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : callStack ≤ cap)
    (hx8 : rb.x8 = sretPtr) (hx0 : rb.x0 = paramsPtr) (hx1 : rb.x1 = ourRatchetKpPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hpre_ok : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa : callPhys ≤ physAvail) (hsa : callSlots ≤ slotsAvail) :
    Reaches onExit (pl.symAddr initializeBobSessionSym)
      ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 344 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap physAvail slotsAvail) ∗ Frame)
      post :=
  initialize_bob_session_reaches_of_stuck_div_of_ctx F kyberDecaps m hpl hplCanon hplK hkeccak
    hextCrypto hextSupp (Entails.trans hrat protocolRatchetPqxdhCtx_to_pqxdhAccept)
    (Entails.trans hrat protocolRatchetPqxdhCtx_to_initBobSession)
    hcore hdrop hcanonCtx hro hrt hm hkyber hexc hcanon
    callPhys callSlots callStack hpn hsln hsn rb
    sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess ourRatchetKp
    physAvail slotsAvail cap hsp hcap hx8 hx0 hx1 hsretAl hsret344 hpre_ok hdiv hpa hsa

end LibsignalBinary.Proofs.Protocol.PqxdhStuckDiv
