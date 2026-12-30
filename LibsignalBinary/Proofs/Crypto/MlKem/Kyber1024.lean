/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CryptoV5MlKemKyber10241Decomp
import GeneratedLean.VDec.CryptoV5MlKemKyber10242Decomp
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsTop
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsTop

/-!
# Round-3 Kyber-1024 Top-Level Subsystem Contract (`Kyber1024`)

Assembles the verified `+0x0` AAPCS64 `AbiCallOk` contracts and `SampleNTT` divergence bridges for
`libcrux_ml_kem::mlkem1024::kyber::encapsulate` and `libcrux_ml_kem::mlkem1024::kyber::decapsulate`
(omitting unreachable `kyber_generate_keypair` in `LibsignalBinary`):

1. **Encapsulation (`kyberEncapsSym` / `kyberEncapsAtom`)**:
   - `kyber1024_encapsulate_vec_atom_ok` & `kyber1024_encapsulate_vec_sym_ok` (`List.Vector`)
   - `kyber1024_encapsulate_sym_ok` (`kyber1024EncapsulateCallSpec`, `rfl`-aligned with
     `Cli.ExtDepsProtocol3.kyber1024EncapsulateSpec kyber1024Encaps` for any `34288 ≤ stackNeed`)
   - `kyber1024_encapsulate_reaches_stuck` + re-exported `SampleNtt.stuckAt_kyber_encaps{,_atom}`
2. **Decapsulation (`kyberDecapsSym` / `kyberDecapsAtom`)**:
   - `kyber1024_decapsulate_vec_atom_ok` & `kyber1024_decapsulate_vec_sym_ok` (`List.Vector`)
   - `kyber1024_decapsulate_term_sym_ok` (`Kyber1024DecapsTerminates`-guarded `List (BitVec 8)`)
   - `kyber1024_decapsulate_sym_ok` & `kyber1024Decaps_len_32` (`kyber1024DecapsulateCallSpec`,
     `rfl`-aligned with `Protocol.DefsSpecsCrypto.kyberDecapsCallSpec kyber1024Decaps` for any
     `36096 ≤ stackNeed` including `65536`, discharging non-terminating `dk` via
     `SampleNttExcuseCtx onExit pl`)
   - `kyber1024_decapsulate_reaches_stuck` + re-exported `SampleNtt.stuckAt_kyber_decaps{,_atom}`
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CalleeSavedPreserved Dfrac Entails ExecAt MachineRegs Reaches
  SepPersistent SepProp StackBelow emp
  pers_dup pers_elim ptsTo ptsToUninit pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_emp sepConj_mono_left sepConj_mono_right
  sepExists_intro sepForall_elim sepImp_elim
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (
  Kyber1024EncapsTerminates Kyber1024DecapsTerminates
  Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates Mlkem768DecapsTerminates
  kyber1024Encaps kyber1024Decaps kyber1024EncapsVec kyber1024DecapsVec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (kyber1024Decaps_len)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  kyber1024EncapsVec_fst_toList kyber1024EncapsVec_snd_toList kyber1024DecapsVec_toList
)
open LibsignalBinary.Proofs.Crypto.Spec (
  CryptoSampleNttPlacement CryptoSampleNttSymtab
  kyberEncapsSym kyberDecapsSym mlkemFromSeedSym mlkemEncaps1Sym mlkemDecapsSym
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonPlacement KeccakNeonLoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsAtom kyberEncapsNeonAtom kyberDecapsAtom kyberDecapsNeonAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (
  kyberEncapsSpec kyberEncapsSpec_frameX16 kyberEncapsSpec_frameX30
  kyberDecapsSpec kyberDecapsSpec_frameX16 kyberDecapsSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsTop (kyber_encapsulate_neon_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsTop (kyber_decapsulate_neon_ok)
open GeneratedLean.VDec.CryptoV5MlKemKyber10241Decomp (
  cryptoMlKemKyber10241_cc cryptoMlKemKyber10241_ccTable cryptoMlKemKyber10241_hints
  cryptoMlKemKyber10241_l2 cryptoMlKemKyber10241_lowerSoundWith
)
open GeneratedLean.VDec.CryptoV5MlKemKyber10242Decomp (
  cryptoMlKemKyber10242_hints cryptoMlKemKyber10242_lowerSoundWith
)

export LibsignalBinary.Proofs.Crypto.Spec (
  CryptoSampleNttPlacement CryptoSampleNttSymtab kyberEncapsSym kyberDecapsSym
)
export LibsignalBinary.Proofs.Crypto.MlKem.SampleNtt (
  stuckAt_kyber_encaps stuckAt_kyber_encaps_atom
  stuckAt_kyber_decaps stuckAt_kyber_decaps_atom
)
export LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonPlacement)
export LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
export LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (kyberEncapsSpec kyberDecapsSpec)

/-! ## 1. `SampleNTT` Separation-Logic Excuse Token & Stuckness Bridges -/

/-- Separation-logic witness at `pc'` that execution has arrived at one of the 5 `libcrux_ml_kem`
    `SampleNTT` entry points on a non-terminating input (`rfl`-identical to
    `Cli.ExtDepsPlacement.SampleNttStuckPost` and `Protocol.Placement2.SampleNttStuckPost`). -/
@[expose] def SampleNttStuckPost (pl : LinkPlacement) (pc' : BitVec 64) : SepProp :=
  ∃ₛ (rb : MachineRegs) (dq : Dfrac) (bs : List (BitVec 8)) (R : SepProp),
    ⌜(pc' = pl.symAddr kyberEncapsSym ∧
        bs.length = 1568 ∧ ¬ Kyber1024EncapsTerminates bs) ∨
      (pc' = pl.symAddr kyberDecapsSym ∧
        bs.length = 3168 ∧ ¬ Kyber1024DecapsTerminates bs) ∨
      (pc' = pl.symAddr mlkemFromSeedSym ∧
        ∃ h : bs.length = 64, ¬ Mlkem768FromSeedTerminates ⟨bs, h⟩) ∨
      (pc' = pl.symAddr mlkemEncaps1Sym ∧
        bs.length = rb.x1.toNat ∧ ¬ Mlkem768Encaps1Terminates bs) ∨
      (pc' = pl.symAddr mlkemDecapsSym ∧
        ∃ h : bs.length = 2400, ¬ Mlkem768DecapsTerminates ⟨bs, h⟩)⌝ ∗
    regsOwn rb ∗
    ptsTo rb.x0 dq bs ∗
    R

/-- Persistent continuation token discharging any `¬ *Terminates` branch at a `SampleNTT` entry
    (`rfl`-identical to `Cli.ExtDepsPlacement.SampleNttExcuseCtx` and
    `Protocol.Placement2.SampleNttExcuseCtx`). -/
@[expose] def SampleNttExcuseCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) : SepProp :=
  AtomSep.pers (∀ₛ pc', SampleNttStuckPost pl pc' -∗ ExecAt onExit pc')

instance instSepPersistentSampleNttExcuseCtx (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) : SepPersistent (SampleNttExcuseCtx onExit pl) := by
  unfold SampleNttExcuseCtx; infer_instance

/-- Discharges `Reaches onExit pc P post` when `P` splits into
    `SampleNttExcuseCtx onExit pl ∗ SampleNttStuckPost pl pc ∗ R`. -/
theorem reaches_of_sampleNttStuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hsplit : P ⊢ (SampleNttExcuseCtx onExit pl ∗ SampleNttStuckPost pl pc) ∗ R) :
    Reaches onExit pc P post := by
  refine Reaches.of_execAt post (Entails.trans hsplit (ExecAt.frame_drop R ?_))
  unfold SampleNttExcuseCtx
  exact sepImp_elim
    (Entails.trans (pers_elim _)
      (sepForall_elim (fun pc' => SampleNttStuckPost pl pc' -∗ ExecAt onExit pc') pc))

/-- Direct `SampleNttStuckPost` divergence proof at `kyberEncapsSym` when
    `¬ Kyber1024EncapsTerminates pkBs` (`rfl`-aligned with `Cli.ExtDepsProtocol3`). -/
theorem kyber1024_encapsulate_reaches_stuck
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {dqPk : Dfrac} {pkBs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hlen : pkBs.length = 1568)
    (hdiv : ¬ Kyber1024EncapsTerminates pkBs) :
    Reaches onExit (pl.symAddr kyberEncapsSym)
      (SampleNttExcuseCtx onExit pl ∗ regsOwn rb ∗ ptsTo rb.x0 dqPk pkBs ∗ R) post := by
  refine reaches_of_sampleNttStuck (pl := pl) (R := emp) ?_
  rw [sepConj_emp]
  refine sepConj_mono_right _ ?_
  unfold SampleNttStuckPost
  refine Entails.trans ?_ (sepExists_intro _ rb)
  refine Entails.trans ?_ (sepExists_intro _ dqPk)
  refine Entails.trans ?_ (sepExists_intro _ pkBs)
  refine Entails.trans ?_ (sepExists_intro _ R)
  exact pure_sepConj_intro_left (Or.inl ⟨rfl, hlen, hdiv⟩) Entails.rfl

/-- Direct `SampleNttStuckPost` divergence proof at `kyberDecapsSym` when
    `¬ Kyber1024DecapsTerminates dkBs` (`rfl`-aligned with `Protocol.Placement2`). -/
theorem kyber1024_decapsulate_reaches_stuck
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {dqDk : Dfrac} {dkBs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hlen : dkBs.length = 3168)
    (hdiv : ¬ Kyber1024DecapsTerminates dkBs) :
    Reaches onExit (pl.symAddr kyberDecapsSym)
      (SampleNttExcuseCtx onExit pl ∗ regsOwn rb ∗ ptsTo rb.x0 dqDk dkBs ∗ R) post := by
  refine reaches_of_sampleNttStuck (pl := pl) (R := emp) ?_
  rw [sepConj_emp]
  refine sepConj_mono_right _ ?_
  unfold SampleNttStuckPost
  refine Entails.trans ?_ (sepExists_intro _ rb)
  refine Entails.trans ?_ (sepExists_intro _ dqDk)
  refine Entails.trans ?_ (sepExists_intro _ dkBs)
  refine Entails.trans ?_ (sepExists_intro _ R)
  exact pure_sepConj_intro_left (Or.inr (Or.inl ⟨rfl, hlen, hdiv⟩)) Entails.rfl

/-! ## 2. Caller-Aligned `List (BitVec 8)` AAPCS64 Specifications -/

/-- Caller-facing `List (BitVec 8)` contract for `libcrux_ml_kem::mlkem1024::kyber::encapsulate`
    (`rfl`-identical to `Cli.ExtDepsProtocol3.kyber1024EncapsulateSpec kyber1024Encaps`). -/
@[expose] noncomputable def kyber1024EncapsulateCallSpec
    (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqCoins : Dfrac)
    (pkBs coinsBs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pkPtr ∧ rb.x1 = coinsPtr ∧
      pkBs.length = 1568 ∧ coinsBs.length = 32 ∧
      Kyber1024EncapsTerminates pkBs ∧
      pkPtr.toNat + 1568 ≤ 2 ^ 64 ∧ coinsPtr.toNat + 32 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 1600 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 1600 ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs
  post := fun _ _ =>
    let (ctBs, ssBs) := kyber1024Encaps pkBs coinsBs
    ptsTo sretPtr .full (ctBs ++ ssBs) ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs

set_option maxRecDepth 4096 in
#derive_abi_frames kyber1024EncapsulateCallSpec

/-- `Kyber1024DecapsTerminates`-guarded `List (BitVec 8)` contract for
    `libcrux_ml_kem::mlkem1024::kyber::decapsulate`. -/
@[expose] noncomputable def kyber1024DecapsulateTermCallSpec
    (stackNeed : Nat) (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac)
    (dk ct : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = ctPtr ∧ rb.x8 = sretPtr ∧
      dk.length = 3168 ∧ ct.length = 1568 ∧
      Kyber1024DecapsTerminates dk ∧
      dkPtr.toNat + 3168 ≤ 2 ^ 64 ∧ ctPtr.toNat + 1568 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsTo sretPtr .full (kyber1024Decaps dk ct)

#derive_abi_frames kyber1024DecapsulateTermCallSpec

/-- Unconditional `List (BitVec 8)` contract for `libcrux_ml_kem::mlkem1024::kyber::decapsulate`
    (`rfl`-identical to `Protocol.DefsSpecsCrypto.kyberDecapsCallSpec kyber1024Decaps`). -/
@[expose] noncomputable def kyber1024DecapsulateCallSpec
    (stackNeed : Nat) (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac)
    (dk ct : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = ctPtr ∧ rb.x8 = sretPtr ∧ dk.length = 3168 ∧ ct.length = 1568 ∧
      dkPtr.toNat + 3168 ≤ 2 ^ 64 ∧ ctPtr.toNat + 1568 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsTo sretPtr .full (kyber1024Decaps dk ct)

#derive_abi_frames kyber1024DecapsulateCallSpec

/-- Output length invariant matching `Protocol.DefsSpecsCrypto.ProtocolExtCrypto.decaps_len`. -/
theorem kyber1024Decaps_len_32 :
    ∀ dk ct : List (BitVec 8),
      dk.length = 3168 → ct.length = 1568 → (kyber1024Decaps dk ct).length = 32 :=
  fun dk ct _ _ => kyber1024Decaps_len dk ct

/-! ## 3. Verified `+0x0` `AbiCallOk` Theorems for `kyber::encapsulate` & `kyber::decapsulate` -/

private theorem kyberLoadedCtx_encaps_code (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ AtomSep.CodeAtomLoaded kyberEncapsAtom pl :=
  AtomSep.sepConj_elim_left _ _

private theorem kyberLoadedCtx_decaps_code (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ AtomSep.CodeAtomLoaded kyberDecapsAtom pl :=
  Entails.trans (AtomSep.sepConj_elim_right _ _)
    (Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_left _ _))

private theorem kyberLoadedCtx_veneers_at12 {pl : LinkPlacement} {atom : AtomSep.ObjLink.CodeAtom}
    (hall : ∀ x ∈ atom.relocs, x.offset = 12) (hven : pl.veneerAt atom.id 12 = none) :
    Kyber1024LoadedCtx pl ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl := by
  refine Entails.trans (by rw [← sepConj_emp (Kyber1024LoadedCtx pl)]; exact AtomSep.sepConj_elim_right _ _)
    (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr _ => ?_)
  rw [hall r hr]; exact hven

private theorem kyber_sret_tailcall_wrapper_ok
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {wrapAddr neonAddr : BitVec 64} {stackNeed : Nat}
    {preNeon : List (BitVec 64) → SepProp}
    {postNeon : List (BitVec 64) → List (BitVec 64) → SepProp}
    {neonAbiSpec wrapAbiSpec : AbiSpec}
    (hNeonStack : neonAbiSpec.stackNeed ≤ stackNeed)
    (hNeonPre : ∀ rb : MachineRegs, preNeon [rb.x0, rb.x1, rb.x2] ⊢ neonAbiSpec.pre rb)
    (hNeonPost : ∀ rb rb' : MachineRegs, neonAbiSpec.post rb rb' ⊢ postNeon [rb.x0, rb.x1, rb.x2] [])
    (hNeonOk : AbiCallOk onExit neonAddr ctx neonAbiSpec)
    (hWrapEq :
      { stackNeed := stackNeed
        pre := fun rb => preNeon [rb.x8, rb.x0, rb.x1]
        post := fun rb _ => postNeon [rb.x8, rb.x0, rb.x1] [] } = wrapAbiSpec)
    (hLower : ∀ (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx),
      envCtx.symAddr = (fun s => if s = 0 then neonAddr else wrapAddr) →
      envCtx.callConvs = cryptoMlKemKyber10241_ccTable →
      (∀ (s : ProofLib.V4.SymId) (cId : ProofLib.V4.CallConvId)
          (c : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc)
          (sig : AtomSep.ABI.V2.CallSig) (sp : ProofLib.V4.V4CallSpec SepProp),
        cryptoMlKemKyber10241_ccTable.lookup cId = some c →
        ProofLib.Arm64.V4.callConvToCallSig? c stackNeed .sysv = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (envCtx.symAddr s)
          (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) →
      ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith onExit wrapAddr ctx envCtx
        cryptoMlKemKyber10241_cc stackNeed .sysv
        (ProofLib.Arm64.V4.FrameChunksAbLayout 0 []) cryptoMlKemKyber10241_l2) :
    AbiCallOk onExit wrapAddr ctx wrapAbiSpec := by
  subst hWrapEq
  let symAddr : ProofLib.V4.SymId → BitVec 64 := fun s =>
    if s = 0 then neonAddr else wrapAddr
  let stackOf : ProofLib.V4.SymId → Nat := fun _ => stackNeed
  let neonSpec := ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 3 0 preNeon postNeon
  let ext := (ProofLib.Arm64.V4.Arm64EnvCtx.empty symAddr cryptoMlKemKyber10241_ccTable).withCall
    0 1 neonSpec
  let P := ProofLib.Core.V5.MidProg.add ProofLib.Core.V5.MidProg.empty 1
    { fn := cryptoMlKemKyber10241_l2, cc := 0
      abPred := ProofLib.Arm64.V4.FrameChunksAbLayout 0 [] }
  let wrapSpec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        match args with
        | [.int .w64 sretPtr, .int .w64 a0, .int .w64 a1] => preNeon [sretPtr, a0, a1]
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 sretPtr, .int .w64 a0, .int .w64 a1], [] => postNeon [sretPtr, a0, a1] []
        | _, _ => ⌜False⌝ }
  have hExt : ProofLib.Arm64.V5.Arm64ExtSound onExit ctx ext stackOf .sysv :=
    ProofLib.Arm64.V5.arm64ExtSound_withCall_abiCallOk_gpr
      (ProofLib.Arm64.V5.arm64ExtSound_empty symAddr cryptoMlKemKyber10241_ccTable stackOf)
      (by rfl) hNeonStack hNeonPre hNeonPost hNeonOk
  have hLinked : ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine ProofLib.Arm64.V5.arm64ProgLinked_add
      (ProofLib.Arm64.V5.arm64ProgLinked_empty hExt) (by rfl) ?_
    intro envCtx hSym _ hCc hCalls
    exact hLower envCtx hSym hCc fun s cId c sig sp hLk hSig hCall => by
      rw [hSym]; exact hCalls s cId c sig sp hLk hSig hCall
  have hWp : ∀ args : List ProofLib.V4.Val,
      wrapSpec.pre args ⊢
        ProofLib.Core.V5.wpProgCall ProofLib.Arm64.V4.arm64V4Arch .erased P ext
          { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 args (wrapSpec.post args) := by
    intro args
    dsimp only [wrapSpec]
    split
    · next sretPtr a0 a1 =>
      prog_inline; intro ab _
      prog_enter
      prog_steps_block
      refine ProofLib.Arm64.V5.wpProgTerm_tailCall_ext_gpr0 (F := emp)
        (xs := [sretPtr, a0, a1])
        rfl (Or.inl ⟨rfl, rfl, rfl⟩) (by rfl) rfl ?_ ?_
      · simp only [sepConj_emp]; exact Entails.rfl
      · simp only [sepConj_emp]; exact Entails.rfl
    · exact AtomSep.pure_elim False.elim
  exact ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_noTpidr hLinked (by rfl) (by rfl) hWp

/-- `List.Vector` `AbiCallOk` at `pl.atomAddr kyberEncapsAtom.id`. -/
theorem kyber1024_encapsulate_vec_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (dqPk dqRand : Dfrac)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    AbiCallOk onExit (pl.atomAddr kyberEncapsAtom.id)
      (Kyber1024LoadedCtx pl) (kyberEncapsSpec dqPk dqRand pk rand) := by
  refine kyber_sret_tailcall_wrapper_ok (stackNeed := 34288)
    (preNeon := fun xs =>
      match xs with
      | [sretPtr, pkPtr, randPtr] =>
        ⌜Kyber1024EncapsTerminates pk.toList⌝ ∗
        ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗ ptsToUninit sretPtr 1600
      | _ => ⌜False⌝)
    (postNeon := fun xs _ =>
      match xs with
      | [sretPtr, pkPtr, randPtr] =>
        ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
        ptsTo sretPtr .full
          ((kyber1024EncapsVec pk rand).1.toList ++ (kyber1024EncapsVec pk rand).2.toList)
      | _ => ⌜False⌝)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (kyber_encapsulate_neon_ok hpl (keccak_neon_holds hkeccak) dqPk dqRand pk rand)
    rfl ?_
  intro envCtx hSym _ hCalls
  refine cryptoMlKemKyber10242_lowerSoundWith onExit pl (Kyber1024LoadedCtx pl) envCtx
    34288 (fun _ => 34288)
    (kyberLoadedCtx_encaps_code pl) (kyberLoadedCtx_veneers_at12 (by decide) hpl.ven_encaps_wrap)
    (fun _ _ => Nat.le_refl _) ?_
  intro desc calleeCc sig sp hMem hLk hSig hCall
  simp only [cryptoMlKemKyber10242_hints, List.mem_singleton] at hMem
  subst hMem
  have hEq := hCalls 0 1 calleeCc sig sp hLk hSig hCall
  exact ⟨rfl, by
    simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
      AtomSep.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    rw [hSym] at hEq
    exact hEq⟩

/-- `List.Vector` `AbiCallOk` at `pl.symAddr kyberEncapsSym`. -/
theorem kyber1024_encapsulate_vec_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (dqPk dqRand : Dfrac)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    AbiCallOk onExit (pl.symAddr kyberEncapsSym)
      (Kyber1024LoadedCtx pl) (kyberEncapsSpec dqPk dqRand pk rand) :=
  hpl.sym_kyber_encaps.symm ▸ kyber1024_encapsulate_vec_atom_ok hpl hkeccak dqPk dqRand pk rand

/-- Caller-aligned `List (BitVec 8)` `AbiCallOk` at `pl.symAddr kyberEncapsSym`
    (`rfl`-matching `Cli.ExtDepsProtocol3.kyber1024EncapsulateSpec kyber1024Encaps`) for any
    `34288 ≤ stackNeed` and persistent `ctx ⊢ Kyber1024LoadedCtx pl`. -/
theorem kyber1024_encapsulate_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hctx : ctx ⊢ Kyber1024LoadedCtx pl)
    (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqCoins : Dfrac)
    (pkBs coinsBs : List (BitVec 8)) (stackNeed : Nat)
    (hstack : 34288 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr kyberEncapsSym) ctx
      (kyber1024EncapsulateCallSpec sretPtr pkPtr coinsPtr dqPk dqCoins pkBs coinsBs stackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [kyber1024EncapsulateCallSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x8 = sretPtr ∧ rb.x0 = pkPtr ∧ rb.x1 = coinsPtr ∧
        pkBs.length = 1568 ∧ coinsBs.length = 32 ∧
        Kyber1024EncapsTerminates pkBs ∧
        pkPtr.toNat + 1568 ≤ 2 ^ 64 ∧ coinsPtr.toNat + 32 ≤ 2 ^ 64 ∧
        sretPtr.toNat + 1600 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsToUninit sretPtr 1600 ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx8, hx0, hx1, hpk_len, hcoins_len, hterm, _⟩ => ?_
  let pkVec : List.Vector (BitVec 8) 1568 := ⟨pkBs, hpk_len⟩
  let coinsVec : List.Vector (BitVec 8) 32 := ⟨coinsBs, hcoins_len⟩
  have hok := AbiCallOk.mono_ctx hctx
    (kyber1024_encapsulate_vec_sym_ok (onExit := onExit) hpl hkeccak dqPk dqCoins pkVec coinsVec)
  refine Reaches.conseq ?_ (fun _ => ?_) (hok rb stackNeed hsp hstack)
  · dsimp only [kyberEncapsSpec]
    rw [hx0, hx1, hx8]
    change (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsToUninit sretPtr 1600 ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs)) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (⌜Kyber1024EncapsTerminates pkBs⌝ ∗
          ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs ∗ ptsToUninit sretPtr 1600))
    exact Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hterm Entails.rfl))))
  · refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
    dsimp only [kyberEncapsSpec]
    rw [hx0, hx1, hx8, kyber1024EncapsVec_fst_toList, kyber1024EncapsVec_snd_toList]
    change (⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs ∗
          ptsTo sretPtr .full ((kyber1024Encaps pkBs coinsBs).1 ++ (kyber1024Encaps pkBs coinsBs).2))) ⊢
      (⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (ptsTo sretPtr .full ((kyber1024Encaps pkBs coinsBs).1 ++ (kyber1024Encaps pkBs coinsBs).2) ∗
          ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs))
    sep_perm

/-- `List.Vector` `AbiCallOk` at `pl.atomAddr kyberDecapsAtom.id`. -/
theorem kyber1024_decapsulate_vec_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (dqSk dqCt : Dfrac)
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568) :
    AbiCallOk onExit (pl.atomAddr kyberDecapsAtom.id)
      (Kyber1024LoadedCtx pl) (kyberDecapsSpec dqSk dqCt sk ct) := by
  refine kyber_sret_tailcall_wrapper_ok (stackNeed := 36096)
    (preNeon := fun xs =>
      match xs with
      | [sretPtr, skPtr, ctPtr] =>
        ⌜Kyber1024DecapsTerminates sk.toList⌝ ∗
        ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32
      | _ => ⌜False⌝)
    (postNeon := fun xs _ =>
      match xs with
      | [sretPtr, skPtr, ctPtr] =>
        ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗
        ptsTo sretPtr .full (kyber1024DecapsVec sk ct).toList
      | _ => ⌜False⌝)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (kyber_decapsulate_neon_ok hpl (keccak_neon_holds hkeccak) dqSk dqCt sk ct)
    rfl ?_
  intro envCtx hSym _ hCalls
  refine cryptoMlKemKyber10241_lowerSoundWith onExit pl (Kyber1024LoadedCtx pl) envCtx
    36096 (fun _ => 36096)
    (kyberLoadedCtx_decaps_code pl) (kyberLoadedCtx_veneers_at12 (by decide) hpl.ven_decaps_wrap)
    (fun _ _ => Nat.le_refl _) ?_
  intro desc calleeCc sig sp hMem hLk hSig hCall
  simp only [cryptoMlKemKyber10241_hints, List.mem_singleton] at hMem
  subst hMem
  have hEq := hCalls 0 1 calleeCc sig sp hLk hSig hCall
  exact ⟨rfl, by
    simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
      AtomSep.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    rw [hSym] at hEq
    exact hEq⟩

/-- `List.Vector` `AbiCallOk` at `pl.symAddr kyberDecapsSym`. -/
theorem kyber1024_decapsulate_vec_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (dqSk dqCt : Dfrac)
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568) :
    AbiCallOk onExit (pl.symAddr kyberDecapsSym)
      (Kyber1024LoadedCtx pl) (kyberDecapsSpec dqSk dqCt sk ct) :=
  hpl.sym_kyber_decaps.symm ▸ kyber1024_decapsulate_vec_atom_ok hpl hkeccak dqSk dqCt sk ct

/-- `Kyber1024DecapsTerminates`-guarded `List (BitVec 8)` `AbiCallOk` at
    `pl.symAddr kyberDecapsSym` (needs only `ctx ⊢ Kyber1024LoadedCtx pl`). -/
theorem kyber1024_decapsulate_term_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hctx : ctx ⊢ Kyber1024LoadedCtx pl)
    (stackNeed : Nat) (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac)
    (dk ct : List (BitVec 8))
    (hstack : 36096 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr kyberDecapsSym) ctx
      (kyber1024DecapsulateTermCallSpec stackNeed dkPtr ctPtr sretPtr dqDk dqCt dk ct) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [kyber1024DecapsulateTermCallSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = dkPtr ∧ rb.x1 = ctPtr ∧ rb.x8 = sretPtr ∧
        dk.length = 3168 ∧ ct.length = 1568 ∧
        Kyber1024DecapsTerminates dk ∧
        dkPtr.toNat + 3168 ≤ 2 ^ 64 ∧ ctPtr.toNat + 1568 ≤ 2 ^ 64 ∧
        sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx8, hdk_len, hct_len, hterm, _⟩ => ?_
  let dkVec : List.Vector (BitVec 8) 3168 := ⟨dk, hdk_len⟩
  let ctVec : List.Vector (BitVec 8) 1568 := ⟨ct, hct_len⟩
  have hok := AbiCallOk.mono_ctx hctx
    (kyber1024_decapsulate_vec_sym_ok (onExit := onExit) hpl hkeccak dqDk dqCt dkVec ctVec)
  refine Reaches.conseq ?_ (fun _ => ?_) (hok rb stackNeed hsp hstack)
  · dsimp only [kyberDecapsSpec]
    rw [hx0, hx1, hx8]
    change (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32)) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (⌜Kyber1024DecapsTerminates dk⌝ ∗
          ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32))
    exact Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hterm Entails.rfl))))
  · refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
    dsimp only [kyberDecapsSpec]
    rw [hx0, hx1, hx8, kyber1024DecapsVec_toList]
    exact Entails.rfl

/-- Unconditional caller-aligned `AbiCallOk` at `pl.symAddr kyberDecapsSym`
    (`rfl`-matching `Protocol.DefsSpecsCrypto.kyberDecapsCallSpec kyber1024Decaps` at
    `stackNeed = 65536` or any `36096 ≤ stackNeed`), discharging terminating `dk` via
    `kyber1024_decapsulate_vec_sym_ok` and non-terminating `dk` via
    `kyber1024_decapsulate_reaches_stuck` (`SampleNttExcuseCtx onExit pl`). -/
theorem kyber1024_decapsulate_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hctx : ctx ⊢ Kyber1024LoadedCtx pl)
    (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (stackNeed : Nat) (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac)
    (dk ct : List (BitVec 8))
    (hstack : 36096 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr kyberDecapsSym) ctx
      (kyber1024DecapsulateCallSpec stackNeed dkPtr ctPtr sretPtr dqDk dqCt dk ct) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [kyber1024DecapsulateCallSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = dkPtr ∧ rb.x1 = ctPtr ∧ rb.x8 = sretPtr ∧
        dk.length = 3168 ∧ ct.length = 1568 ∧
        dkPtr.toNat + 3168 ≤ 2 ^ 64 ∧ ctPtr.toNat + 1568 ≤ 2 ^ 64 ∧
        sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx8, hdk_len, hct_len, _⟩ => ?_
  by_cases hterm : Kyber1024DecapsTerminates dk
  · let dkVec : List.Vector (BitVec 8) 3168 := ⟨dk, hdk_len⟩
    let ctVec : List.Vector (BitVec 8) 1568 := ⟨ct, hct_len⟩
    have hok := AbiCallOk.mono_ctx hctx
      (kyber1024_decapsulate_vec_sym_ok (onExit := onExit) hpl hkeccak dqDk dqCt dkVec ctVec)
    refine Reaches.conseq ?_ (fun _ => ?_) (hok rb stackNeed hsp hstack)
    · dsimp only [kyberDecapsSpec]
      rw [hx0, hx1, hx8]
      change (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
          (ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32)) ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
          (⌜Kyber1024DecapsTerminates dk⌝ ∗
            ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32))
      exact Entails.trans (by sep_perm)
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left hterm Entails.rfl))))
    · refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
      dsimp only [kyberDecapsSpec]
      rw [hx0, hx1, hx8, kyber1024DecapsVec_toList]
      exact Entails.rfl
  · refine Reaches.mono_pre ?_
      (kyber1024_decapsulate_reaches_stuck (rb := rb) (dqDk := dqDk)
        (R := StackBelow rb.sp stackNeed ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32)
        hdk_len hterm)
    rw [← hx0]
    exact Entails.trans (sepConj_mono_left _ hexc) (by sep_perm)

end LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024
