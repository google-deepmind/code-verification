/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5KeygenKpkNewDecomp
import GeneratedLean.VDec.CliV5KeygenSpkEncToVecDecomp
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes
import LibsignalBinary.Proofs.Cli.SpqrSendOwn
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `SignedPreKeyRecordStructure::encode_to_vec` (`C001`) & `<KyberPreKeyRecord as GenericSignedPreKey>::new` (`Cli.KeygenProstSpk`)

ProofLib V5 (`v0.92.0`) proofs of `cli_spk_encode_to_vec_deser_atom_ok` and
`cli_kyber_pre_key_new_deser_atom_ok` plus `0-sorry` symbol wrappers (`C08`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenProstSpk

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64 (leBytes32 leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac GName Entails AbiSpec AbiCallOk Reaches CodeAtomLoaded emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noVeneers)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym)
open CryptoVerification.RecordCodecs (
  SignedPreKeyRecordStructure
  encodeProto3Uint32Field encodeProto3BytesField encodeProto3Fixed64Field
)
open CryptoVerification.SpqrV1.ProtoRepr (
  varintLen u32VarintFieldEncodedLen bytesFieldEncodedLen
  protoEncodedLenVarint_eq_varintLen varintLen_bounds
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (
  countLeadingZeros64_bitvec_eq_clz hw_clz_lsr6_eq_varintLen
  u32_field_zero_eq u32_field_nonzero bytes_field_zero bytes_field_nonzero
  ofNat_add_comm_eq ofNat_add_eq
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn RustVecU8Own KemKeyPairOwn)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  kemPubKeySerdeSym kemSecretKeySerdeSym kemKeySerdeDeserSpec ProtocolKeygenContracts
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys spqrEncodeVarint_eq_codec)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (rdlAllocDeserReqSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (SignedPreKeyRecordStructureOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (
  prostEncodeVarintCapSpec uninit_split_at ptsTo_append_at encodeVarint_len_pos
)
open LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes (
  bv64_ofNat_eq_zero_iff bv64_ofNat_ne_zero_iff
)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  CliKeygenPlacement CliKeygenLoadedCtx
  cliEncodeVarintAtom cliSpkEncodeToVecAtom cliKyberPreKeyNewAtom
  cliSpkEncodeToVecSym cliKyberPreKeyNewSym
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (KeygenPoolContracts)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  spkEncodeToVecPoolPhys spkEncodeToVecPoolSlots6400
  kyberPreKeyNewPoolPhys kyberPreKeyNewPoolSlots6400
  cliSpkEncodeToVecDeserSpec cliKyberPreKeyNewDeserSpec
)
open ProofLib.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5KeygenKpkNewDecomp (
  cliKeygenKpkNew_l2 cliKeygenKpkNew_hints cliKeygenKpkNew_ccTable
  cliKeygenKpkNew_lowerSoundWith
)
open GeneratedLean.VDec.CliV5KeygenSpkEncToVecDecomp (
  cliKeygenSpkEncToVec_l2 cliKeygenSpkEncToVec_hints cliKeygenSpkEncToVec_ccTable
  cliKeygenSpkEncToVec_lowerSoundWith
)

/-! ## 1. Common Spatial, Byte-Layout, & Pure Protobuf Helpers -/

private theorem pull_pure_2 {A B Q : SepProp} {P : Prop} (h : P → (A ∗ B) ⊢ Q) :
    (A ∗ ⌜P⌝ ∗ B) ⊢ Q :=
  Entails.trans (by sep_perm) (AtomSep.pure_sepConj_elim_left h)

private theorem pull_exists_l {α : Type _} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q := by
  ipm enter as [⟨x, hx⟩, hr]; ipm exit; exact Entails.trans (by sep_cancel) (h x)

private theorem abiCallOk_of_pre_false {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec}
    (hFalse : ∀ rb, spec.pre rb ⊢ ⌜False⌝) :
    AbiCallOk onExit entry ctx spec := by
  intro rb cap _ _
  refine AtomSep.Reaches.mono_pre ?_ (AtomSep.Reaches.false_left onExit entry _)
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (hFalse rb)))) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) ?_
  exact AtomSep.pure_sepConj_elim_left False.elim

private theorem ctx_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (bs : List (BitVec 8))
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
  (memcpy_uninit_sym_ok dq bs hplR.sym_memcpy).mono_ctx
    (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))

private theorem bupd_ptsTo_to_uninit (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr bs.length :=
  ProofLib.V4.Tactics.bupd_reclaim_ptsTo (L := AtomSep.IPM.instIpmLogicAtomSep) addr bs

private theorem ptsToU128_eq_pair64 (addr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    ptsToU128 addr dq (hi ++ lo) = (ptsToU64 addr dq lo ∗ ptsToU64 (addr + 8#64) dq hi) := by
  change ptsTo addr dq (AsmCore.leBytes128 (hi ++ lo)) =
    (ptsTo addr dq (AsmCore.leBytes64 lo) ∗ ptsTo (addr + 8#64) dq (AsmCore.leBytes64 hi))
  rw [show AsmCore.leBytes128 (hi ++ lo) = AsmCore.leBytes64 lo ++ AsmCore.leBytes64 hi from
        leBytes128_append64 hi lo,
      AtomSep.ptsTo_append (addr := addr) (dq := dq) (bs1 := AsmCore.leBytes64 lo)
        (bs2 := AsmCore.leBytes64 hi) (by simp only [leBytes64_len]; decide +kernel)]
  simp only [leBytes64_len]

private theorem unpack_rustVecU8Own_full (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (v : List (BitVec 8)) :
    RustVecU8Own block p .full v =
      (∃ₛ vCap : Nat, ∃ₛ vPtr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ vCap ∧ vCap < 2 ^ 63 ∧ vPtr ≠ 0#64 ∧ vPtr.toNat + vCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 vCap) ∗
        ptsToU64 (p + 8#64) .full vPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 v.length) ∗
        (if vCap = 0 then emp else ptsTo vPtr .full v ∗ ptsToUninit (vPtr + BitVec.ofNat 64 v.length) (vCap - v.length) ∗ block vPtr vCap)) := by
  unfold RustVecU8Own
  simp only [↓reduceIte]

private theorem pack_rustVecU8Own_full (block : BitVec 64 → Nat → SepProp)
    (p vPtr : BitVec 64) (vCap : Nat) (v : List (BitVec 8))
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hv_le : v.length ≤ vCap) (hv63 : vCap < 2 ^ 63)
    (hvNe : vPtr ≠ 0#64) (hvBd : vPtr.toNat + vCap ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 vCap) ∗
     ptsToU64 (p + 8#64) .full vPtr ∗
     ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 v.length) ∗
     (if vCap = 0 then emp else ptsTo vPtr .full v ∗ ptsToUninit (vPtr + BitVec.ofNat 64 v.length) (vCap - v.length) ∗ block vPtr vCap)) ⊢
      RustVecU8Own block p .full v := by
  rw [unpack_rustVecU8Own_full]
  refine Entails.trans ?_ (sepExists_intro _ vCap)
  refine Entails.trans ?_ (sepExists_intro _ vPtr)
  exact pure_sepConj_intro_left ⟨hp24, hv_le, hv63, hvNe, hvBd⟩ Entails.rfl

private theorem bupd_reclaim_in_wpOps {P_ : MidProg} {ext : arm64V4Arch.EnvCtx}
    {cfg : arm64V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ops : List Op} {env : List Val} {k : List Val → SepProp}
    {P P' F : SepProp}
    [hElim : @AtomSep.IPM.ElimBupd SepProp AtomSep.IPM.instIpmLogicAtomSep
      (wpOps (progArch arm64V4Arch .erased P_ ext cfg onExit) .erased ext cfg ab onExit ops env k)]
    (hReclaim : P ⊢ |==> P')
    (hCont : (P' ∗ F) ⊢ wpOps (progArch arm64V4Arch .erased P_ ext cfg onExit) .erased ext cfg ab onExit ops env k) :
    (P ∗ F) ⊢ wpOps (progArch arm64V4Arch .erased P_ ext cfg onExit) .erased ext cfg ab onExit ops env k := by
  refine Entails.trans (sepConj_mono hReclaim Entails.rfl) ?_
  refine Entails.trans (AtomSep.bupd_frame_r P' F) ?_
  exact Entails.trans (AtomSep.bupd_mono hCont) hElim.elim_bupd

/-! ## 2. `<KyberPreKeyRecord as GenericSignedPreKey>::new` (`CliV5KeygenKpkNewDecomp`) -/

/-- Shared join block (`blk 4`) of `<KyberPreKeyRecord as GenericSignedPreKey>::new`:
assembles the 88-byte `SignedPreKeyRecordStructureOwn` at `sretPtr` (with `timestamp = 0`),
reclaims the 96-byte local alloca, and returns `[]`. -/
private theorem kpk_new_blk4
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {γ : GName}
    {prog : MidProg} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {sretPtr kpPtr sigPtr sigBufPtr pkPtr skPtr : BitVec 64}
    {dqKp dqSig : Dfrac} {id : BitVec 32}
    {ek dk sig pad4 : List (BitVec 8)}
    {pkCap skCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remP remS : Nat}
    (hAb0 : (ab 0).toNat + 96 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (hpad4 : pad4.length = 4)
    (hpkLe : (8#8 :: ek).length ≤ pkCap) (hpk63 : pkCap < 2 ^ 63)
    (hpkNe : pkPtr ≠ 0#64) (hpkBd : pkPtr.toNat + pkCap ≤ 2 ^ 64)
    (hskLe : (8#8 :: dk).length ≤ skCap) (hsk63 : skCap < 2 ^ 63)
    (hskNe : skPtr ≠ 0#64) (hskBd : skPtr.toNat + skCap ≤ 2 ^ 64)
    (hsig63 : sig.length < 2 ^ 63)
    (hsigBufNe : sigBufPtr ≠ 0#64) (hsigBufBd : sigBufPtr.toNat + sig.length ≤ 2 ^ 64)
    (hHeapP : remPhys - kyberPreKeyNewPoolPhys ek.length dk.length sig.length ≤ remP)
    (hHeapS : remSlots6400 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length ≤ remS) :
    let post : List Val → SepProp := fun rets =>
      |==>
        (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenKpkNew_l2.allocas ab ∗
          matchGprList 0 rets fun _ =>
            SignedPreKeyRecordStructureOwn (MallocngBlock γ) sretPtr .full
              { id := id, publicKey := 8#8 :: ek, privateKey := 8#8 :: dk,
                signature := sig, timestamp := 0#64 } ∗
            KemKeyPairOwn (MallocngBlock γ) kpPtr dqKp ek dk ∗
            ptsTo sigPtr dqSig sig ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
              (remPhys - kyberPreKeyNewPoolPhys ek.length dk.length sig.length)
              (remSlots6400 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length))
    (ptsToU128 (ab 0) .full (pkPtr ++ BitVec.ofNat 64 pkCap) ∗
     ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (8#8 :: ek).length) ∗
     (if pkCap = 0 then emp else ptsTo pkPtr .full (8#8 :: ek) ∗
       ptsToUninit (pkPtr + BitVec.ofNat 64 (8#8 :: ek).length) (pkCap - (8#8 :: ek).length) ∗
       MallocngBlock γ pkPtr pkCap) ∗
     ptsToU128 (ab 0 + 24#64) .full (skPtr ++ BitVec.ofNat 64 skCap) ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (8#8 :: dk).length) ∗
     (if skCap = 0 then emp else ptsTo skPtr .full (8#8 :: dk) ∗
       ptsToUninit (skPtr + BitVec.ofNat 64 (8#8 :: dk).length) (skCap - (8#8 :: dk).length) ∗
       MallocngBlock γ skPtr skCap) ∗
     ptsToUninit (ab 0 + 48#64) 16 ∗
     ptsToUninit (ab 0 + 64#64) 8 ∗
     ptsToUninit (ab 0 + 72#64) 16 ∗
     ptsToUninit (ab 0 + 88#64) 8 ∗
     ptsToUninit sretPtr 16 ∗
     ptsToUninit (sretPtr + 16#64) 16 ∗
     ptsToUninit (sretPtr + 32#64) 16 ∗
     ptsToUninit (sretPtr + 48#64) 8 ∗
     ptsToUninit (sretPtr + 56#64) 8 ∗
     ptsToUninit (sretPtr + 64#64) 8 ∗
     ptsToUninit (sretPtr + 72#64) 8 ∗
     ptsToUninit (sretPtr + 80#64) 4 ∗
     ptsTo (sretPtr + 84#64) .full pad4 ∗
     (if sig.length = 0 then emp else ptsTo sigBufPtr .full sig ∗
       ptsToUninit (sigBufPtr + BitVec.ofNat 64 sig.length) 0 ∗
       MallocngBlock γ sigBufPtr sig.length) ∗
     KemKeyPairOwn (MallocngBlock γ) kpPtr dqKp ek dk ∗
     ptsTo sigPtr dqSig sig ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP remS) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliKeygenKpkNew_l2 ab post post (fun o _ => onExit o) 4
        [Val.int .w64 (BitVec.ofNat 64 sig.length),
         Val.int .w64 (BitVec.zeroExtend 64 id),
         Val.int .w64 sretPtr,
         Val.int .w64 sigBufPtr] := by
  intro post
  prog_enter
  -- First part of blk 4 up to storing ab 0 + 64..96 (stops at unaligned load w128 (ab 0 + 64))
  prog_steps_block
  -- Re-associate ab 0 + 64..96: [64,72) pkLen ∗ [72,88) (skPtr ++ skCap) ∗ [88,96) skLen
  --   ==> [64,80) (skCap ++ pkLen) ∗ [80,96) (skLen ++ skPtr)
  have hStraddle :
      (ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w64 (Val.int .w64 (BitVec.ofNat 64 (8#8 :: ek).length))) ∗
       ptsTo (ab 0 + 72#64) .full (Val.encodeLE .w128 (Val.v128 (skPtr ++ BitVec.ofNat 64 skCap))) ∗
       ptsTo (ab 0 + 88#64) .full (Val.encodeLE .w64 (Val.int .w64 (BitVec.ofNat 64 (8#8 :: dk).length)))) =
        (ptsToU128 (ab 0 + 64#64) .full (BitVec.ofNat 64 skCap ++ BitVec.ofNat 64 (8#8 :: ek).length) ∗
         ptsToU128 (ab 0 + 80#64) .full (BitVec.ofNat 64 (8#8 :: dk).length ++ skPtr)) := by
    dsimp only [Val.encodeLE, Val.as64, Val.as128]
    change (ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 (8#8 :: ek).length) ∗
            ptsToU128 (ab 0 + 72#64) .full (skPtr ++ BitVec.ofNat 64 skCap) ∗
            ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 (8#8 :: dk).length)) = _
    rw [ptsToU128_eq_pair64 (ab 0 + 72#64),
        ptsToU128_eq_pair64 (ab 0 + 64#64),
        ptsToU128_eq_pair64 (ab 0 + 80#64)]
    have e72 : ab 0 + 64#64 + 8#64 = ab 0 + 72#64 := by bv_omega
    have e80 : ab 0 + 72#64 + 8#64 = ab 0 + 80#64 := by bv_omega
    have e88 : ab 0 + 80#64 + 8#64 = ab 0 + 88#64 := by bv_omega
    rw [e72, e80, e88]
    simp only [AtomSep.sepConj_assoc]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w64 (Val.int .w64 (BitVec.ofNat 64 (8#8 :: ek).length))) ∗
         ptsTo (ab 0 + 72#64) .full (Val.encodeLE .w128 (Val.v128 (skPtr ++ BitVec.ofNat 64 skCap))) ∗
         ptsTo (ab 0 + 88#64) .full (Val.encodeLE .w64 (Val.int .w64 (BitVec.ofNat 64 (8#8 :: dk).length)))) ∗ _) ?_
  rw [hStraddle]
  -- Now finish blk 4 (loads w128 +64/+80, stores to sretPtr, returns [])
  have h64_16 : ab 0 + 64#64 + 16#64 = ab 0 + 80#64 := by bv_omega
  have hs64_8 : sretPtr + 64#64 + 8#64 = sretPtr + 72#64 := by bv_omega
  rw [← h64_16, ← hs64_8]
  prog_steps_block
  rw [h64_16, hs64_8]
  dsimp only [post, matchGprList, Val.encodeLE, Val.asInt, Val.as64, Val.as128]
  -- Reclaim 96-byte local alloca ab 0
  have hReclaimAb :
      (ptsToU128 (ab 0) .full (pkPtr ++ BitVec.ofNat 64 pkCap) ∗
       ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (8#8 :: ek).length) ∗
       ptsToU128 (ab 0 + 24#64) .full (skPtr ++ BitVec.ofNat 64 skCap) ∗
       ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (8#8 :: dk).length) ∗
       ptsToUninit (ab 0 + 48#64) 16 ∗
       ptsToU128 (ab 0 + 64#64) .full (BitVec.ofNat 64 skCap ++ BitVec.ofNat 64 (8#8 :: ek).length) ∗
       ptsToU128 (ab 0 + 80#64) .full (BitVec.ofNat 64 (8#8 :: dk).length ++ skPtr)) ⊢
        |==> midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenKpkNew_l2.allocas ab := by
    have h1 := bupd_ptsTo_to_uninit (ab 0) (leBytes128 (pkPtr ++ BitVec.ofNat 64 pkCap))
    have h2 := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 16#64) (BitVec.ofNat 64 (8#8 :: ek).length)
    have h3 := bupd_ptsTo_to_uninit (ab 0 + 24#64) (leBytes128 (skPtr ++ BitVec.ofNat 64 skCap))
    have h4 := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 40#64) (BitVec.ofNat 64 (8#8 :: dk).length)
    have h5 := bupd_ptsTo_to_uninit (ab 0 + 64#64) (leBytes128 (BitVec.ofNat 64 skCap ++ BitVec.ofNat 64 (8#8 :: ek).length))
    have h6 := bupd_ptsTo_to_uninit (ab 0 + 80#64) (leBytes128 (BitVec.ofNat 64 (8#8 :: dk).length ++ skPtr))
    have hPair := AtomSep.bupd_pair (AtomSep.bupd_pair h1 h2)
      (AtomSep.bupd_pair (AtomSep.bupd_pair h3 h4) (AtomSep.bupd_pair h5 h6))
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hPair (Entails.rfl : ptsToUninit (ab 0 + 48#64) 16 ⊢ _)) ?_)
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    have hLen128 : ∀ x : BitVec 128, (leBytes128 x).length = 16 := fun _ => by simp [leBytes128]
    simp only [hLen128]
    dsimp only [midAllocaRes, midAllocaResAux, cliKeygenKpkNew_l2, AllocaSlot.size]
    refine pure_sepConj_intro_left hAb0 ?_
    change _ ⊢ ptsToUninit (ab 0) 96 ∗ emp
    rw [AtomSep.sepConj_emp]
    have hSeg : ∀ a m n, m + n ≤ 2 ^ 64 →
        ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) :=
      fun a m n h => AtomSep.ptsToUninit_add (addr := a) (m := m) (n := n) h
    have m0 : ptsToUninit (ab 0) 24 = (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8) :=
      hSeg (ab 0) 16 8 (by decide)
    have m24 : ptsToUninit (ab 0 + 24#64) 24 = (ptsToUninit (ab 0 + 24#64) 16 ∗ ptsToUninit (ab 0 + 40#64) 8) := by
      simpa only [show ab 0 + 24#64 + 16#64 = ab 0 + 40#64 by bv_omega] using hSeg (ab 0 + 24#64) 16 8 (by decide)
    have m0_48 : ptsToUninit (ab 0) 48 = (ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 24) :=
      hSeg (ab 0) 24 24 (by decide)
    have m64_32 : ptsToUninit (ab 0 + 64#64) 32 = (ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16) := by
      simpa only [show ab 0 + 64#64 + 16#64 = ab 0 + 80#64 by bv_omega] using hSeg (ab 0 + 64#64) 16 16 (by decide)
    have m48_48 : ptsToUninit (ab 0 + 48#64) 48 = (ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 32) := by
      simpa only [show ab 0 + 48#64 + 16#64 = ab 0 + 64#64 by bv_omega] using hSeg (ab 0 + 48#64) 16 32 (by decide)
    have m0_96 : ptsToUninit (ab 0) 96 = (ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 48#64) 48) :=
      hSeg (ab 0) 48 48 (by decide)
    rw [m0_96, m0_48, m48_48, m0, m24, m64_32]
    sep_perm
  -- Pack sretPtr -> SignedPreKeyRecordStructureOwn
  have hPackSret :
      (ptsTo sretPtr .full (leBytes128 (pkPtr ++ BitVec.ofNat 64 pkCap)) ∗
       ptsTo (sretPtr + 16#64) .full (leBytes128 (BitVec.ofNat 64 skCap ++ BitVec.ofNat 64 (8#8 :: ek).length)) ∗
       ptsTo (sretPtr + 32#64) .full (leBytes128 (BitVec.ofNat 64 (8#8 :: dk).length ++ skPtr)) ∗
       ptsTo (sretPtr + 48#64) .full (leBytes64 (BitVec.ofNat 64 sig.length)) ∗
       ptsTo (sretPtr + 56#64) .full (leBytes64 sigBufPtr) ∗
       ptsTo (sretPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 sig.length)) ∗
       ptsTo (sretPtr + 72#64) .full (leBytes64 0#64) ∗
       ptsTo (sretPtr + 80#64) .full (leBytes32 id) ∗
       ptsTo (sretPtr + 84#64) .full pad4 ∗
       (if pkCap = 0 then emp else ptsTo pkPtr .full (8#8 :: ek) ∗
         ptsToUninit (pkPtr + BitVec.ofNat 64 (8#8 :: ek).length) (pkCap - (8#8 :: ek).length) ∗
         MallocngBlock γ pkPtr pkCap) ∗
       (if skCap = 0 then emp else ptsTo skPtr .full (8#8 :: dk) ∗
         ptsToUninit (skPtr + BitVec.ofNat 64 (8#8 :: dk).length) (skCap - (8#8 :: dk).length) ∗
         MallocngBlock γ skPtr skCap) ∗
       (if sig.length = 0 then emp else ptsTo sigBufPtr .full sig ∗
         ptsToUninit (sigBufPtr + BitVec.ofNat 64 sig.length) 0 ∗
         MallocngBlock γ sigBufPtr sig.length)) ⊢
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) sretPtr .full
          { id := id, publicKey := 8#8 :: ek, privateKey := 8#8 :: dk,
            signature := sig, timestamp := 0#64 } := by
    change (ptsToU128 sretPtr .full _ ∗
            ptsToU128 (sretPtr + 16#64) .full _ ∗
            ptsToU128 (sretPtr + 32#64) .full _ ∗
            ptsToU64 (sretPtr + 48#64) .full _ ∗
            ptsToU64 (sretPtr + 56#64) .full _ ∗
            ptsToU64 (sretPtr + 64#64) .full _ ∗
            ptsToU64 (sretPtr + 72#64) .full _ ∗
            ptsToU32 (sretPtr + 80#64) .full _ ∗ _) ⊢ _
    rw [ptsToU128_eq_pair64 sretPtr, ptsToU128_eq_pair64 (sretPtr + 16#64),
        ptsToU128_eq_pair64 (sretPtr + 32#64)]
    have e24 : sretPtr + 16#64 + 8#64 = sretPtr + 24#64 := by bv_omega
    have e40 : sretPtr + 32#64 + 8#64 = sretPtr + 40#64 := by bv_omega
    have e32 : sretPtr + 24#64 + 8#64 = sretPtr + 32#64 := by bv_omega
    have e40' : sretPtr + 24#64 + 16#64 = sretPtr + 40#64 := by bv_omega
    have e56 : sretPtr + 48#64 + 8#64 = sretPtr + 56#64 := by bv_omega
    have e64 : sretPtr + 48#64 + 16#64 = sretPtr + 64#64 := by bv_omega
    rw [e24, e40]
    have hPk := pack_rustVecU8Own_full (MallocngBlock γ) sretPtr pkPtr pkCap (8#8 :: ek)
      (by omega) hpkLe hpk63 hpkNe hpkBd
    have hSk := pack_rustVecU8Own_full (MallocngBlock γ) (sretPtr + 24#64) skPtr skCap (8#8 :: dk)
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hskLe hsk63 hskNe hskBd
    have hSig := pack_rustVecU8Own_full (MallocngBlock γ) (sretPtr + 48#64) sigBufPtr sig.length sig
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (Nat.le_refl _) hsig63 hsigBufNe hsigBufBd
    simp only [Nat.sub_self] at hSig
    rw [e32, e40'] at hSk
    rw [e56, e64] at hSig
    unfold SignedPreKeyRecordStructureOwn
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    refine pure_sepConj_intro_left ⟨hsret, hpad4⟩ ?_
    refine Entails.trans (by sep_perm)
      (sepConj_mono hPk (sepConj_mono hSk (sepConj_mono hSig Entails.rfl)))
  have hHeap : DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP remS ⊢
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - kyberPreKeyNewPoolPhys ek.length dk.length sig.length)
        (remSlots6400 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length) :=
    deserHeap0_mono γ pl hHeapP hHeapS
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hReclaimAb Entails.rfl) ?_)
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hPackSret Entails.rfl) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hHeap Entails.rfl) ?_)
  sep_cancel

/-- Pooled `<KyberPreKeyRecord as GenericSignedPreKey>::new` atom contract (`C08`). -/
theorem cli_kyber_pre_key_new_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (proto : ProtocolKeygenContracts onExit pl ctx γ)
    (sretPtr kpPtr sigPtr : BitVec 64) (dqKp dqSig : Dfrac)
    (id : BitVec 32) (ek dk sig : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliKyberPreKeyNewAtom.id) ctx
      (cliKyberPreKeyNewDeserSpec γ pl sretPtr kpPtr sigPtr dqKp dqSig id ek dk sig
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  by_cases hOk :
      sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ sigPtr.toNat + sig.length ≤ 2 ^ 64 ∧
      sig.length ≤ 2 ^ 30 ∧
      kyberPreKeyNewPoolPhys ek.length dk.length sig.length ≤ remPhys ∧
      kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length ≤ remSlots6400
  · obtain ⟨hsret, hsigBd, hsigLe, hPhys, hSlots⟩ := hOk
    by_cases hKp : kpPtr.toNat + 32 ≤ 2 ^ 64 ∧ ek.length = 1568 ∧ dk.length = 3168
    · obtain ⟨hKpBd, hEkLen, hDkLen⟩ := hKp
      obtain ⟨remP1, hremP1⟩ : ∃ x, x = remPhys - 2 * poolAllocPhys (1 + ek.length) := ⟨_, rfl⟩
      obtain ⟨remS1, hremS1⟩ : ∃ x, x = remSlots6400 - 2 * poolAllocSlots6400 (1 + ek.length) := ⟨_, rfl⟩
      obtain ⟨remP2, hremP2⟩ : ∃ x, x = remP1 - 2 * poolAllocPhys (1 + dk.length) := ⟨_, rfl⟩
      obtain ⟨remS2, hremS2⟩ : ∃ x, x = remS1 - 2 * poolAllocSlots6400 (1 + dk.length) := ⟨_, rfl⟩
      obtain ⟨remP3, hremP3⟩ : ∃ x, x = remP2 - poolAllocPhys sig.length := ⟨_, rfl⟩
      obtain ⟨remS3, hremS3⟩ : ∃ x, x = remS2 - poolAllocSlots6400 sig.length := ⟨_, rfl⟩
      have hPhysEk : 2 * poolAllocPhys (1 + ek.length) ≤ remPhys := by
        unfold kyberPreKeyNewPoolPhys at hPhys; omega
      have hSlotsEk : 2 * poolAllocSlots6400 (1 + ek.length) ≤ remSlots6400 := by
        unfold kyberPreKeyNewPoolSlots6400 at hSlots; omega
      have hPhysDk : 2 * poolAllocPhys (1 + dk.length) ≤ remP1 := by
        unfold kyberPreKeyNewPoolPhys at hPhys; omega
      have hSlotsDk : 2 * poolAllocSlots6400 (1 + dk.length) ≤ remS1 := by
        unfold kyberPreKeyNewPoolSlots6400 at hSlots; omega
      have hPhysSig : poolAllocPhys sig.length ≤ remP2 := by
        unfold kyberPreKeyNewPoolPhys at hPhys; omega
      have hSlotsSig : poolAllocSlots6400 sig.length ≤ remS2 := by
        unfold kyberPreKeyNewPoolSlots6400 at hSlots; omega
      have hsig63 : sig.length < 2 ^ 63 := by omega
      have hsig64 : sig.length < 2 ^ 64 := by omega
      let symAddr : SymId → BitVec 64
        | 0 => pl.symAddr kemPubKeySerdeSym
        | 1 => pl.symAddr kemSecretKeySerdeSym
        | 2 => pl.symAddr rustNoAllocShimSym
        | 3 => pl.symAddr rustAllocSym
        | 4 => pl.symAddr "memcpy"
        | 5 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
        | 10 => pl.atomAddr cliKyberPreKeyNewAtom.id
        | _ => 0#64
      let stackOf : SymId → Nat
        | 0 => 64 + 4880
        | 1 => 64 + 4880
        | 2 => 0
        | 3 => 4880
        | 4 => 0
        | 5 => 0
        | 10 => cliKeygenKpkNew_hints.frameSize + (64 + 4880)
        | _ => 0
      -- V4 callee pre/post families
      let ekPre : BitVec 64 → BitVec 64 → List (BitVec 64) → SepProp := fun dst x8 xs => match xs with
        | [x0] =>
          ⌜x8 = dst ∧ x0 = kpPtr ∧ dst.toNat + 24 ≤ 2 ^ 64⌝ ∗
          ptsToUninit dst 24 ∗ RustBoxSliceOwn (MallocngBlock γ) kpPtr dqKp ek ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        | _ => ⌜False⌝
      let ekPost : BitVec 64 → BitVec 64 → List (BitVec 64) → SepProp := fun dst _ _ =>
        RustBoxSliceOwn (MallocngBlock γ) kpPtr dqKp ek ∗
        RustVecU8Own (MallocngBlock γ) dst .full (8#8 :: ek) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP1 remS1
      let dkPre : BitVec 64 → BitVec 64 → List (BitVec 64) → SepProp := fun dst x8 xs => match xs with
        | [x0] =>
          ⌜x8 = dst ∧ x0 = kpPtr + 16#64 ∧ dst.toNat + 24 ≤ 2 ^ 64⌝ ∗
          ptsToUninit dst 24 ∗ RustBoxSliceOwn (MallocngBlock γ) (kpPtr + 16#64) dqKp dk ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP1 remS1
        | _ => ⌜False⌝
      let dkPost : BitVec 64 → BitVec 64 → List (BitVec 64) → SepProp := fun dst _ _ =>
        RustBoxSliceOwn (MallocngBlock γ) (kpPtr + 16#64) dqKp dk ∗
        RustVecU8Own (MallocngBlock γ) dst .full (8#8 :: dk) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP2 remS2
      let shimPre : Unit → List (BitVec 64) → SepProp := fun _ xs => match xs with
        | [] => emp
        | _ => ⌜False⌝
      let shimPost : Unit → List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ _ => emp
      let allocPre : Unit → List (BitVec 64) → SepProp := fun _ xs => match xs with
        | [x0, x1] =>
          ⌜x0 = BitVec.ofNat 64 sig.length ∧ x1 = 1#64 ∧ 1 ≤ sig.length⌝ ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP2 remS2
        | _ => ⌜False⌝
      let allocPost : Unit → List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ rets => match rets with
        | [r0] =>
          ⌜r0 ≠ 0#64 ∧ r0.toNat + sig.length ≤ 2 ^ 64⌝ ∗
          ptsToUninit r0 sig.length ∗ MallocngBlock γ r0 sig.length ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP3 remS3
        | _ => ⌜False⌝
      let mcPre : Unit → List (BitVec 64) → SepProp := fun _ xs => match xs with
        | [x0, x1, x2] =>
          ⌜x2 = BitVec.ofNat 64 sig.length ∧
            x0.toNat + sig.length ≤ 2 ^ 64 ∧ x1.toNat + sig.length ≤ 2 ^ 64⌝ ∗
          ptsToUninit x0 sig.length ∗ ptsTo x1 dqSig sig
        | _ => ⌜False⌝
      let mcPost : Unit → List (BitVec 64) → List (BitVec 64) → SepProp := fun _ xs _ => match xs with
        | [x0, x1, _] => ptsTo x0 .full sig ∗ ptsTo x1 dqSig sig
        | _ => ⌜False⌝
      let ext0 : Arm64EnvCtx := Arm64EnvCtx.empty symAddr cliKeygenKpkNew_ccTable
      let ext1 := ext0.withCallFam 0 1 (fun dst => mkV4SretSpec 1 1 (ekPre dst) (ekPost dst))
      let ext2 := ext1.withCallFam 1 1 (fun dst => mkV4SretSpec 1 1 (dkPre dst) (dkPost dst))
      let ext3 := ext2.withCallFam 2 2 (fun u => mkV4GprSpec 2 0 0 (shimPre u) (shimPost u))
      let ext4 := ext3.withCallFam 3 3 (fun u => mkV4GprSpec 3 2 1 (allocPre u) (allocPost u))
      let ext := ext4.withCallFam 4 4 (fun u => mkV4GprSpec 4 3 1 (mcPre u) (mcPost u))
      have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf :=
        arm64ExtSound_empty symAddr cliKeygenKpkNew_ccTable stackOf
      have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf :=
        arm64ExtSound_withCallFam_sret (sym := 0) (ccId := 1) (nArgs := 1)
          (abiSpec := fun dst => kemKeySerdeDeserSpec γ pl dst kpPtr dqKp ek gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
          (preFn := ekPre) (postFn := ekPost)
          hExt0 (by change cliKeygenKpkNew_ccTable.lookup 1 = _; decide +kernel) (fun _ => Nat.le_refl _)
          (fun dst rb => by
            dsimp only [ekPre, kemKeySerdeDeserSpec, aapcs64GprVals]
            apply AtomSep.pure_sepConj_elim_left; intro ⟨hx8, hx0, hdst⟩
            exact pure_sepConj_intro_left ⟨hx8, hx0, hdst, by omega, hPhysEk, hSlotsEk⟩ Entails.rfl)
          (fun dst _ _ => by dsimp only [ekPost, kemKeySerdeDeserSpec]; rw [hremP1, hremS1]; exact Entails.rfl)
          (fun dst => proto.kem_pub_key_serde_ok dst kpPtr dqKp ek gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf :=
        arm64ExtSound_withCallFam_sret (sym := 1) (ccId := 1) (nArgs := 1)
          (abiSpec := fun dst => kemKeySerdeDeserSpec γ pl dst (kpPtr + 16#64) dqKp dk gid0 ma0 m0 paFloor saFloor remP1 remS1)
          (preFn := dkPre) (postFn := dkPost)
          hExt1 (by change cliKeygenKpkNew_ccTable.lookup 1 = _; decide +kernel) (fun _ => Nat.le_refl _)
          (fun dst rb => by
            dsimp only [dkPre, kemKeySerdeDeserSpec, aapcs64GprVals]
            apply AtomSep.pure_sepConj_elim_left; intro ⟨hx8, hx0, hdst⟩
            exact pure_sepConj_intro_left ⟨hx8, hx0, hdst, by omega, hPhysDk, hSlotsDk⟩ Entails.rfl)
          (fun dst _ _ => by dsimp only [dkPost, kemKeySerdeDeserSpec]; rw [hremP2, hremS2]; exact Entails.rfl)
          (fun dst => proto.kem_secret_key_serde_ok dst (kpPtr + 16#64) dqKp dk gid0 ma0 m0 paFloor saFloor remP1 remS1)
      have hExt3 : Arm64ExtSound onExit ctx ext3 stackOf :=
        arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 2) (nArgs := 0) (nRets := 0)
          (abiSpec := fun _ => rustNoAllocShimSpec)
          (preFn := shimPre) (postFn := shimPost)
          hExt2 (by change cliKeygenKpkNew_ccTable.lookup 2 = _; decide +kernel) (fun _ => Nat.le_refl _)
          (fun _ _ => by dsimp only [shimPre, rustNoAllocShimSpec]; exact Entails.rfl)
          (fun _ _ _ => by dsimp only [shimPost, rustNoAllocShimSpec]; exact Entails.rfl)
          (fun _ => rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt)
      have hExt4 : Arm64ExtSound onExit ctx ext4 stackOf :=
        arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 3) (ccId := 3) (nArgs := 2) (nRets := 1)
          (abiSpec := fun _ => rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor sig.length remP2 remS2)
          (preFn := allocPre) (postFn := allocPost)
          hExt3 (by change cliKeygenKpkNew_ccTable.lookup 3 = _; decide +kernel) (fun _ => Nat.le_refl _)
          (fun _ rb => by
            dsimp only [allocPre, rdlAllocDeserReqSpec, aapcs64GprVals]
            apply AtomSep.pure_sepConj_elim_left; intro ⟨hx0, hx1, hPos⟩
            have hx0Nat : rb.x0.toNat = sig.length := by rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsig64]
            have hx1Nat : rb.x1.toNat = 1 := by rw [hx1]; rfl
            exact pure_sepConj_intro_left
              ⟨hx0Nat, hPos, hsigLe, by omega, by omega, hPhysSig, hSlotsSig⟩ Entails.rfl)
          (fun _ _ rb' => by
            dsimp only [allocPost, rdlAllocDeserReqSpec, aapcs64GprVals]
            apply AtomSep.pure_sepConj_elim_left; intro ⟨hne, _, _, hbd⟩
            rw [hremP3, hremS3]
            exact pure_sepConj_intro_left ⟨hne, hbd⟩ Entails.rfl)
          (fun _ => pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor sig.length remP2 remS2)
      have hExt : Arm64ExtSound onExit ctx ext stackOf :=
        arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 4) (ccId := 4) (nArgs := 3) (nRets := 1)
          (abiSpec := fun _ => memcpyUninitSpec dqSig sig)
          (preFn := mcPre) (postFn := mcPost)
          hExt4 (by change cliKeygenKpkNew_ccTable.lookup 4 = _; decide +kernel) (fun _ => Nat.le_refl _)
          (fun _ rb => by
            dsimp only [mcPre, memcpyUninitSpec, aapcs64GprVals]
            apply AtomSep.pure_sepConj_elim_left; intro ⟨hx2, hdst, hsrc⟩
            have hx2Nat : rb.x2.toNat = sig.length := by rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsig64]
            rw [hx2Nat]
            exact pure_sepConj_intro_left ⟨rfl, hdst, hsrc⟩ Entails.rfl)
          (fun _ rb rb' => by
            dsimp only [mcPost, memcpyUninitSpec, aapcs64GprVals]
            refine Entails.trans (by sep_perm :
              _ ⊢ ⌜rb'.x0 = rb.x0⌝ ∗ (ptsTo rb.x0 .full sig ∗ ptsTo rb.x1 dqSig sig))
              (AtomSep.pure_sepConj_elim_left fun _ => Entails.rfl))
          (fun _ => ctx_memcpy_uninit_ok dqSig sig hplR hrt)
      have hCode : ctx ⊢ CodeAtomLoaded cliKyberPreKeyNewAtom pl :=
        Entails.trans hctxK (by unfold CliKeygenLoadedCtx; sep_cancel)
      have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliKyberPreKeyNewAtom pl :=
        Entails.trans (by sep_cancel : ctx ⊢ emp)
          (atomVeneersLoaded_of_noVeneers (hplK.no_veneers _))
      let abPred := FrameChunksAbLayout cliKeygenKpkNew_hints.frameSize cliKeygenKpkNew_hints.chunks
      let prog : MidProg := MidProg.add MidProg.empty 10
        { fn := cliKeygenKpkNew_l2, cc := 0, abPred := abPred }
      have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
        (arm64ProgLinked_empty hExt).add
          (by change cliKeygenKpkNew_ccTable.lookup 0 = _; decide +kernel) fun envCtx hSa _ _ hCalls =>
          cliKeygenKpkNew_lowerSoundWith onExit pl ctx envCtx (64 + 4880)
            (fun d => stackOf d.sym) hCode hVen
            (by
              intro d hd
              simp only [cliKeygenKpkNew_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
            (by
              intro desc calleeCc sigSpec spec hmem hcc hsig hcall
              simp only [cliKeygenKpkNew_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 0 1 calleeCc sigSpec spec hcc hsig hcall⟩
              · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 1 1 calleeCc sigSpec spec hcc hsig hcall⟩
              · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 2 2 calleeCc sigSpec spec hcc hsig hcall⟩
              · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 3 3 calleeCc sigSpec spec hcc hsig hcall⟩
              · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 4 4 calleeCc sigSpec spec hcc hsig hcall⟩
              · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 5 5 calleeCc sigSpec spec hcc hsig hcall⟩)
      let preFn : List (BitVec 64) → SepProp := fun xs => match xs with
        | [x0, x1, x2, x3, x4] =>
          ⌜x0 = sretPtr ∧ x1.truncate 32 = id ∧ x2 = kpPtr ∧
            x3 = sigPtr ∧ x4 = BitVec.ofNat 64 sig.length⌝ ∗
          ptsToUninit sretPtr 88 ∗
          KemKeyPairOwn (MallocngBlock γ) kpPtr dqKp ek dk ∗
          ptsTo sigPtr dqSig sig ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        | _ => ⌜False⌝
      let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) sretPtr .full
          { id := id, publicKey := 8#8 :: ek, privateKey := 8#8 :: dk,
            signature := sig, timestamp := 0#64 } ∗
        KemKeyPairOwn (MallocngBlock γ) kpPtr dqKp ek dk ∗
        ptsTo sigPtr dqSig sig ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - kyberPreKeyNewPoolPhys ek.length dk.length sig.length)
          (remSlots6400 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length)
      exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 5) (nRets := 0)
        hLinked (by change cliKeygenKpkNew_ccTable.lookup 0 = _; decide +kernel)
        (by change cliKeygenKpkNew_hints.frameSize + (64 + 4880) ≤ 240 + 4880; decide +kernel)
        preFn postFn
        (by
          intro rb
          dsimp only [cliKyberPreKeyNewDeserSpec, preFn, aapcs64GprVals]
          apply AtomSep.pure_sepConj_elim_left; intro ⟨h0, h1, h2, h3, h4, _, _, _, _, _⟩
          exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4⟩ Entails.rfl)
        (by intro _ _; exact Entails.rfl)
        (by
          intro xs hLen
          match xs, hLen with
          | [x0, x1, x2, x3, x4], _ =>
            dsimp only [preFn, postFn]
            refine pull_pure_2 fun ⟨hx0, hx1, hx2, hx3, hx4⟩ => ?_
            subst x0 x2 x3 x4
            -- Split sretPtr 88 B into [16, 16, 16, 8, 8, 8, 8, 4, 4] and materialize pad4
            have hSretSplit : ptsToUninit sretPtr 88 =
                (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗
                 ptsToUninit (sretPtr + 32#64) 16 ∗ ptsToUninit (sretPtr + 48#64) 8 ∗
                 ptsToUninit (sretPtr + 56#64) 8 ∗ ptsToUninit (sretPtr + 64#64) 8 ∗
                 ptsToUninit (sretPtr + 72#64) 8 ∗ ptsToUninit (sretPtr + 80#64) 4 ∗
                 ptsToUninit (sretPtr + 84#64) 4) := by
              have hSeg : ∀ a m n, m + n ≤ 2 ^ 64 →
                  ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) :=
                fun a m n h => AtomSep.ptsToUninit_add (addr := a) (m := m) (n := n) h
              have s0 : ptsToUninit sretPtr 88 = (ptsToUninit sretPtr 48 ∗ ptsToUninit (sretPtr + 48#64) 40) :=
                hSeg sretPtr 48 40 (by decide)
              have s1 : ptsToUninit sretPtr 48 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 32) :=
                hSeg sretPtr 16 32 (by decide)
              have s2 : ptsToUninit (sretPtr + 16#64) 32 = (ptsToUninit (sretPtr + 16#64) 16 ∗ ptsToUninit (sretPtr + 32#64) 16) := by
                simpa only [show sretPtr + 16#64 + 16#64 = sretPtr + 32#64 by bv_omega] using hSeg (sretPtr + 16#64) 16 16 (by decide)
              have s3 : ptsToUninit (sretPtr + 48#64) 40 = (ptsToUninit (sretPtr + 48#64) 16 ∗ ptsToUninit (sretPtr + 64#64) 24) := by
                simpa only [show sretPtr + 48#64 + 16#64 = sretPtr + 64#64 by bv_omega] using hSeg (sretPtr + 48#64) 16 24 (by decide)
              have s4 : ptsToUninit (sretPtr + 48#64) 16 = (ptsToUninit (sretPtr + 48#64) 8 ∗ ptsToUninit (sretPtr + 56#64) 8) := by
                simpa only [show sretPtr + 48#64 + 8#64 = sretPtr + 56#64 by bv_omega] using hSeg (sretPtr + 48#64) 8 8 (by decide)
              have s5 : ptsToUninit (sretPtr + 64#64) 24 = (ptsToUninit (sretPtr + 64#64) 16 ∗ ptsToUninit (sretPtr + 80#64) 8) := by
                simpa only [show sretPtr + 64#64 + 16#64 = sretPtr + 80#64 by bv_omega] using hSeg (sretPtr + 64#64) 16 8 (by decide)
              have s6 : ptsToUninit (sretPtr + 64#64) 16 = (ptsToUninit (sretPtr + 64#64) 8 ∗ ptsToUninit (sretPtr + 72#64) 8) := by
                simpa only [show sretPtr + 64#64 + 8#64 = sretPtr + 72#64 by bv_omega] using hSeg (sretPtr + 64#64) 8 8 (by decide)
              have s7 : ptsToUninit (sretPtr + 80#64) 8 = (ptsToUninit (sretPtr + 80#64) 4 ∗ ptsToUninit (sretPtr + 84#64) 4) := by
                simpa only [show sretPtr + 80#64 + 4#64 = sretPtr + 84#64 by bv_omega] using hSeg (sretPtr + 80#64) 4 4 (by decide)
              rw [s0, s1, s2, s3, s4, s5, s6, s7]
              simp only [AtomSep.sepConj_assoc]
            rw [hSretSplit]
            prog_materialize (sretPtr + 84#64); intro pad4 hpad4
            -- Open KemKeyPairOwn into two RustBoxSliceOwn
            refine Entails.trans (by sep_perm :
              _ ⊢ KemKeyPairOwn (MallocngBlock γ) kpPtr dqKp ek dk ∗ _) ?_
            unfold KemKeyPairOwn
            rw [sepConj_assoc]
            apply AtomSep.pure_sepConj_elim_left; intro _
            prog_inline; intro ab hAb
            prog_alloca_split (ab 0) into [24, 24, 16, 8, 16, 8]
            refine pull_pure_2 fun hAb0 => ?_
            have hAb0' : (ab 0).toNat + 96 ≤ 2 ^ 64 := hAb0
            have hCall0 : ∀ dst, ext.calls 0 1 (mkV4SretSpec 1 1 (ekPre dst) (ekPost dst)) := fun dst =>
              Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
                (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext0 0 1 _ dst))))
            have hCall1 : ∀ dst, ext.calls 1 1 (mkV4SretSpec 1 1 (dkPre dst) (dkPost dst)) := fun dst =>
              Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
                (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext1 1 1 _ dst)))
            have hCall2 : ext.calls 2 2 (mkV4GprSpec 2 0 0 (shimPre ()) (shimPost ())) :=
              Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
                (Arm64EnvCtx.withCallFam_self ext2 2 2 _ ()))
            have hCall3 : ext.calls 3 3 (mkV4GprSpec 3 2 1 (allocPre ()) (allocPost ())) :=
              Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext3 3 3 _ ())
            have hCall4 : ext.calls 4 4 (mkV4GprSpec 4 3 1 (mcPre ()) (mcPost ())) :=
              Arm64EnvCtx.withCallFam_self ext4 4 4 _ ()
            -- blk 0: call kem_pub_key_serde, call kem_secret_key_serde, branch sigLen == 0
            prog_steps_block
            have hA0Bd24 : (ab 0).toNat + 24 ≤ 2 ^ 64 := by omega
            prog_ext_call! (hCall0 (ab 0)) => _
            prog_steps_block
            have hA24Bd24 : (ab 0 + 24#64).toNat + 24 ≤ 2 ^ 64 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            prog_ext_call! (hCall1 (ab 0 + 24#64)) => _
            -- Repack KemKeyPairOwn
            have hPackKp :
                (RustBoxSliceOwn (MallocngBlock γ) kpPtr dqKp ek ∗
                 RustBoxSliceOwn (MallocngBlock γ) (kpPtr + 16#64) dqKp dk) ⊢
                  KemKeyPairOwn (MallocngBlock γ) kpPtr dqKp ek dk := by
              unfold KemKeyPairOwn
              exact pure_sepConj_intro_left ⟨hKpBd, hEkLen, hDkLen⟩ Entails.rfl
            refine Entails.trans (by sep_perm :
              _ ⊢ (RustBoxSliceOwn (MallocngBlock γ) kpPtr dqKp ek ∗
                   RustBoxSliceOwn (MallocngBlock γ) (kpPtr + 16#64) dqKp dk) ∗ _) ?_
            refine Entails.trans (sepConj_mono hPackKp Entails.rfl) ?_
            -- Unpack pkVec at ab 0 and skVec at ab 0 + 24#64, merge cap+ptr into ptsToU128
            refine Entails.trans (by sep_perm :
              _ ⊢ RustVecU8Own (MallocngBlock γ) (ab 0) .full (8#8 :: ek) ∗ _) ?_
            rw [unpack_rustVecU8Own_full]
            refine pull_exists_l fun pkCap => pull_exists_l fun pkPtr => ?_
            rw [sepConj_assoc]; apply AtomSep.pure_sepConj_elim_left
            intro ⟨_, hpkLe, hpk63, hpkNe, hpkBd⟩
            refine Entails.trans (by sep_perm :
              _ ⊢ RustVecU8Own (MallocngBlock γ) (ab 0 + 24#64) .full (8#8 :: dk) ∗ _) ?_
            rw [unpack_rustVecU8Own_full]
            refine pull_exists_l fun skCap => pull_exists_l fun skPtr => ?_
            rw [sepConj_assoc]; apply AtomSep.pure_sepConj_elim_left
            intro ⟨_, hskLe, hsk63, hskNe, hskBd⟩
            have hPk128 : (ptsToU64 (ab 0) .full (BitVec.ofNat 64 pkCap) ∗
                ptsToU64 (ab 0 + 8#64) .full pkPtr) =
                ptsToU128 (ab 0) .full (pkPtr ++ BitVec.ofNat 64 pkCap) :=
              (ptsToU128_eq_pair64 (ab 0) .full (BitVec.ofNat 64 pkCap) pkPtr).symm
            have hSk128 : (ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 skCap) ∗
                ptsToU64 (ab 0 + 24#64 + 8#64) .full skPtr) =
                ptsToU128 (ab 0 + 24#64) .full (skPtr ++ BitVec.ofNat 64 skCap) :=
              (ptsToU128_eq_pair64 (ab 0 + 24#64) .full (BitVec.ofNat 64 skCap) skPtr).symm
            have h24_16 : ab 0 + 24#64 + 16#64 = ab 0 + 40#64 := by bv_omega
            rw [h24_16]
            refine Entails.trans (by sep_perm :
              _ ⊢ (ptsToU64 (ab 0) .full (BitVec.ofNat 64 pkCap) ∗ ptsToU64 (ab 0 + 8#64) .full pkPtr) ∗
                  (ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 skCap) ∗ ptsToU64 (ab 0 + 24#64 + 8#64) .full skPtr) ∗ _) ?_
            rw [hPk128, hSk128]
            -- Step to condBr (sigLen == 0)
            prog_steps_block
            rw [hx1]
            by_cases hSigZero : sig.length = 0
            · -- True branch -> blk 3 -> blk 4
              have hEq0 : (BitVec.ofNat 64 sig.length == 0#64) = true := by simp [hSigZero]
              prog_branch_true
              prog_enter
              prog_steps_block
              refine Entails.trans (by simp only [hSigZero, ↓reduceIte, AtomSep.emp_sepConj]; sep_perm)
                (kpk_new_blk4 (prog := prog) (ext := ext) (ab := ab)
                  (sigBufPtr := 1#64) (pkPtr := pkPtr) (skPtr := skPtr) (pad4 := pad4)
                  (pkCap := pkCap) (skCap := skCap) (remP := remP2) (remS := remS2)
                  hAb0' hsret hpad4 hpkLe hpk63 hpkNe hpkBd hskLe hsk63 hskNe hskBd
                  hsig63 (by decide) (by rw [hSigZero]; decide)
                  (by unfold kyberPreKeyNewPoolPhys at hPhys ⊢; omega)
                  (by unfold kyberPreKeyNewPoolSlots6400 at hSlots ⊢; omega))
            · -- False branch -> blk 1 -> blk 2 -> blk 4
              have hSigPos : 1 ≤ sig.length := by omega
              prog_branch_false
              prog_enter
              -- Call 2: shim
              prog_ext_call! hCall2 => _
              prog_steps_block
              -- Call 3: rust_alloc(sig.length, 1)
              prog_ext_call! hCall3 => sigBufPtr
              rw [sepConj_assoc]
              apply AtomSep.pure_sepConj_elim_left; intro ⟨hBufNe, hBufBd⟩
              prog_steps_block
              -- OOM check (sigBufPtr == 0) -> false -> blk 2
              prog_branch_false
              prog_enter
              prog_steps_block
              -- Call 4: memcpy(sigBufPtr, sigPtr, sig.length)
              prog_ext_call! hCall4 => _retMc
              prog_term
              refine Entails.trans (by
                have hU0 : ptsToUninit (sigBufPtr + BitVec.ofNat 64 sig.length) 0 = emp := AtomSep.ptsToUninit_zero _
                simp only [hSigZero, ↓reduceIte, hU0, AtomSep.emp_sepConj]
                sep_perm)
                (kpk_new_blk4 (prog := prog) (ext := ext) (ab := ab)
                  (sigBufPtr := sigBufPtr) (pkPtr := pkPtr) (skPtr := skPtr) (pad4 := pad4)
                  (pkCap := pkCap) (skCap := skCap) (remP := remP3) (remS := remS3)
                  hAb0' hsret hpad4 hpkLe hpk63 hpkNe hpkBd hskLe hsk63 hskNe hskBd
                  hsig63 hBufNe hBufBd
                  (by unfold kyberPreKeyNewPoolPhys at hPhys ⊢; omega)
                  (by unfold kyberPreKeyNewPoolSlots6400 at hSlots ⊢; omega)))
    · exact abiCallOk_of_pre_false fun rb => by
        dsimp only [cliKyberPreKeyNewDeserSpec]
        refine Entails.trans (by sep_perm : _ ⊢ KemKeyPairOwn (MallocngBlock γ) kpPtr dqKp ek dk ∗ _) ?_
        unfold KemKeyPairOwn
        rw [sepConj_assoc]
        apply AtomSep.pure_sepConj_elim_left; intro h
        exact False.elim (hKp h)
  · exact abiCallOk_of_pre_false fun rb => by
      dsimp only [cliKyberPreKeyNewDeserSpec]
      apply AtomSep.pure_sepConj_elim_left; intro ⟨_, _, _, _, _, h1, h2, h3, h4, h5⟩
      exact False.elim (hOk ⟨h1, h2, h3, h4, h5⟩)

/-- Symbol-addressed `<KyberPreKeyRecord as GenericSignedPreKey>::new` contract (`0-sorry` wrapper). -/
theorem cli_kyber_pre_key_new_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (proto : ProtocolKeygenContracts onExit pl ctx γ)
    (sretPtr kpPtr sigPtr : BitVec 64) (dqKp dqSig : Dfrac)
    (id : BitVec 32) (ek dk sig : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr cliKyberPreKeyNewSym) ctx
      (cliKyberPreKeyNewDeserSpec γ pl sretPtr kpPtr sigPtr dqKp dqSig id ek dk sig
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_kyber_pre_key_new]
  exact cli_kyber_pre_key_new_deser_atom_ok hplR hplK hctxK hrt pool proto
    sretPtr kpPtr sigPtr dqKp dqSig id ek dk sig gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-! ## 3. `SignedPreKeyRecordStructure::encode_to_vec` (`CliV5KeygenSpkEncToVecDecomp`) -/

private theorem spk_field1_ne {v : BitVec 32} (h : v ≠ 0#32) :
    encodeProto3Uint32Field 1 v = [8#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (v.zeroExtend 64) := by
  have h0 : v ≠ 0 := h; unfold encodeProto3Uint32Field
  simp only [h0, ↓reduceIte, CryptoVerification.LibsignalProtoCodec.encodeUint32Field, spqrEncodeVarint_eq_codec]; rfl

private theorem spk_field1_len (v : BitVec 32) : (encodeProto3Uint32Field 1 v).length = u32VarintFieldEncodedLen v := by
  by_cases h : v = 0#32
  · subst h; rfl
  · rw [spk_field1_ne h, List.length_append, List.length_singleton]
    have hv := protoEncodedLenVarint_eq_varintLen (v.zeroExtend 64)
    unfold CryptoVerification.LibsignalSpqrV1.Proto.encodedLenVarint at hv; unfold u32VarintFieldEncodedLen; simp only [h, ↓reduceIte, hv]

private theorem spk_bytes_field_ne {tag : Nat} {kb : BitVec 8}
    (hkey : CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited = [kb])
    {bs : List (BitVec 8)} (h : bs ≠ []) :
    encodeProto3BytesField tag bs = [kb] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 bs.length) ++ bs := by
  unfold encodeProto3BytesField; simp only [h, ↓reduceIte, CryptoVerification.LibsignalProtoCodec.encodeBytesField, hkey, spqrEncodeVarint_eq_codec]

private theorem spk_bytes_field_len {tag : Nat} {kb : BitVec 8}
    (hkey : CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited = [kb]) (bs : List (BitVec 8)) :
    (encodeProto3BytesField tag bs).length = bytesFieldEncodedLen bs := by
  cases bs with
  | nil => rfl
  | cons b tl =>
    rw [spk_bytes_field_ne hkey (List.cons_ne_nil b tl), List.length_append, List.length_append, List.length_singleton]
    have hv := protoEncodedLenVarint_eq_varintLen (BitVec.ofNat 64 (b :: tl).length)
    unfold CryptoVerification.LibsignalSpqrV1.Proto.encodedLenVarint at hv; unfold bytesFieldEncodedLen
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hv]

private theorem spk_field5_ne {v : BitVec 64} (h : v ≠ 0#64) : encodeProto3Fixed64Field 5 v = [41#8] ++ leBytes64 v := by
  have h0 : v ≠ 0 := h; unfold encodeProto3Fixed64Field; simp only [h0, ↓reduceIte]; rfl

private theorem spk_field5_len (v : BitVec 64) : (encodeProto3Fixed64Field 5 v).length = if v = 0#64 then 0 else 9 := by
  by_cases h : v = 0#64
  · subst h; rfl
  · rw [spk_field5_ne h]; simp [h, leBytes64]

private theorem spk_encode_len (rec : SignedPreKeyRecordStructure) :
    (SignedPreKeyRecordStructure.encode rec).length =
      u32VarintFieldEncodedLen rec.id + bytesFieldEncodedLen rec.publicKey +
      bytesFieldEncodedLen rec.privateKey + bytesFieldEncodedLen rec.signature + (if rec.timestamp = 0#64 then 0 else 9) := by
  unfold SignedPreKeyRecordStructure.encode
  simp only [List.length_append, spk_field1_len rec.id, spk_field5_len rec.timestamp,
    spk_bytes_field_len (tag := 2) (kb := 0x12#8) rfl, spk_bytes_field_len (tag := 3) (kb := 0x1a#8) rfl,
    spk_bytes_field_len (tag := 4) (kb := 0x22#8) rfl]

private theorem bytesFieldEncodedLen_eq_zero {bs : List (BitVec 8)} (h : bytesFieldEncodedLen bs = 0) : bs = [] := by
  cases bs with
  | nil => rfl
  | cons _ _ => unfold bytesFieldEncodedLen at h; simp at h

private theorem spk_encode_len_zero (rec : SignedPreKeyRecordStructure)
    (h0 : (SignedPreKeyRecordStructure.encode rec).length = 0) :
    rec.id = 0#32 ∧ rec.publicKey = [] ∧ rec.privateKey = [] ∧ rec.signature = [] ∧ rec.timestamp = 0#64 ∧
      SignedPreKeyRecordStructure.encode rec = [] := by
  have hlen := spk_encode_len rec; rw [h0] at hlen
  refine ⟨by by_contra hne; unfold u32VarintFieldEncodedLen at hlen; simp only [hne, ↓reduceIte] at hlen; omega,
    bytesFieldEncodedLen_eq_zero (by omega), bytesFieldEncodedLen_eq_zero (by omega), bytesFieldEncodedLen_eq_zero (by omega),
    by by_contra hne; simp only [hne, ↓reduceIte] at hlen; omega, List.eq_nil_of_length_eq_zero h0⟩

private theorem bvClz_eq_countLeadingZeros {n : Nat} (v : BitVec n) :
    bvClz v = Arm64.countLeadingZeros v := by
  have hgo : ∀ k, bvClz.go v k = AsmCore.countLeadingZeros.loop v k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => unfold bvClz.go AsmCore.countLeadingZeros.loop; simp [ih]
  exact hgo n

private theorem v5_u32_field_nonzero {v : BitVec 32} (h : (v == 0#32) = false) :
    ((BitVec.ofNat 64 (bvClz (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (bvClz (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen v) := by
  rw [bvClz_eq_countLeadingZeros]
  exact u32_field_nonzero h

private theorem v5_bytes_field_nonzero {bs : List (BitVec 8)}
    (h : (BitVec.ofNat 64 bs.length == 0#64) = false) :
    BitVec.ofNat 64 bs.length +
      ((BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) +
        (BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (bytesFieldEncodedLen bs) := by
  rw [bvClz_eq_countLeadingZeros]
  exact bytes_field_nonzero h

private theorem v5_evalOvf_addU_ofNat {a b : Nat} (h : a + b < 2 ^ 64) :
    evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  unfold evalOvfPred
  simp only [W.bits, BitVec.toNat_ofNat, decide_eq_false_iff_not, not_le]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact h

/-- Epilogue (`blk 38`): copies the 24-byte `Vec<u8>` header from `ab 0 + 8..32` into `sretPtr`,
reclaims the 32-byte local alloca `ab 0`, and packs `RustVecU8Own` at `sretPtr`. -/
private theorem spk_blk38
    {onExit : ProcessOutcome → Prop} {γ : GName}
    {prog : MidProg} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {sretPtr bufPtr : BitVec 64} {cap : Nat} {finalBs : List (BitVec 8)}
    {blockSep frame postRest : SepProp}
    (hAb0 : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hFrame : frame ⊢ postRest)
    (hPack :
      (ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
       ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 finalBs.length) ∗
       (if cap = 0 then emp else ptsTo bufPtr .full finalBs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 finalBs.length) (cap - finalBs.length)) ∗
       blockSep) ⊢ RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs) :
    let post : List Val → SepProp := fun rets =>
      |==>
        (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenSpkEncToVec_l2.allocas ab ∗
          matchGprList 0 rets fun _ =>
            RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs ∗ postRest)
    (ptsToUninit (ab 0) 8 ∗
     SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap finalBs ∗
     ptsToUninit sretPtr 16 ∗
     ptsToUninit (sretPtr + 16#64) 8 ∗
     blockSep ∗
     frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliKeygenSpkEncToVec_l2 ab post post (fun o _ => onExit o) 38
        [Val.int .w64 sretPtr] := by
  intro post
  prog_enter
  -- Open SpqrByteVecCapOwn at ab 0 + 8#64 and merge cap+ptr into ptsToU128
  refine Entails.trans (by sep_perm :
    _ ⊢ SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap finalBs ∗ _) ?_
  unfold SpqrByteVecCapOwn
  rw [sepConj_assoc]
  apply AtomSep.pure_sepConj_elim_left; intro _
  have h16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_omega
  have h24 : ab 0 + 8#64 + 16#64 = ab 0 + 24#64 := by bv_omega
  have hPair : (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ab 0 + 8#64 + 8#64) .full bufPtr) =
      ptsToU128 (ab 0 + 8#64) .full (bufPtr ++ BitVec.ofNat 64 cap) :=
    (ptsToU128_eq_pair64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) bufPtr).symm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (ab 0 + 8#64 + 8#64) .full bufPtr) ∗ _) ?_
  rw [hPair, h24]
  prog_steps_block
  dsimp only [post, matchGprList, Val.encodeLE, Val.as64, Val.as128]
  -- Reclaim 32-byte alloca ab 0
  have hReclaimAb :
      (ptsToUninit (ab 0) 8 ∗
       ptsToU128 (ab 0 + 8#64) .full (bufPtr ++ BitVec.ofNat 64 cap) ∗
       ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 finalBs.length)) ⊢
        |==> midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenSpkEncToVec_l2.allocas ab := by
    have h1 := bupd_ptsTo_to_uninit (ab 0 + 8#64) (leBytes128 (bufPtr ++ BitVec.ofNat 64 cap))
    have h2 := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 24#64) (BitVec.ofNat 64 finalBs.length)
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (AtomSep.bupd_pair h1 h2) (Entails.rfl : ptsToUninit (ab 0) 8 ⊢ _)) ?_)
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    have hLen128 : (leBytes128 (bufPtr ++ BitVec.ofNat 64 cap)).length = 16 := by simp [leBytes128]
    rw [hLen128]
    dsimp only [midAllocaRes, midAllocaResAux, cliKeygenSpkEncToVec_l2, AllocaSlot.size]
    refine pure_sepConj_intro_left hAb0 ?_
    change _ ⊢ ptsToUninit (ab 0) 32 ∗ emp
    rw [AtomSep.sepConj_emp]
    have h0_24 : ptsToUninit (ab 0) 24 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 16) :=
      AtomSep.ptsToUninit_add (addr := ab 0) (m := 8) (n := 16) (by decide)
    have h0_32 : ptsToUninit (ab 0) 32 = (ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 8) :=
      AtomSep.ptsToUninit_add (addr := ab 0) (m := 24) (n := 8) (by decide)
    rw [h0_32, h0_24]; sep_perm
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hReclaimAb Entails.rfl) ?_)
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  have hSret128 : ptsTo sretPtr .full (leBytes128 (bufPtr ++ BitVec.ofNat 64 cap)) =
      (ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (sretPtr + 8#64) .full bufPtr) :=
    ptsToU128_eq_pair64 sretPtr .full (BitVec.ofNat 64 cap) bufPtr
  rw [hSret128]
  change _ ⊢ _ ∗ RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs ∗ postRest
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hPack Entails.rfl) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hFrame Entails.rfl) ?_)
  sep_cancel

/-- Field 5 (`timestamp` fixed64, `blk 34`..`blk 37`) -> `spk_blk38`. -/
private theorem spk_blk34
    {onExit : ProcessOutcome → Prop} {γ : GName}
    {prog : MidProg} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {sretPtr bufPtr ts : BitVec 64} {cap : Nat} {bs4 finalBs : List (BitVec 8)}
    {blockSep frame postRest : SepProp}
    (hAb0 : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hCap63 : cap < 2 ^ 63)
    (hBufNe : bufPtr ≠ 0#64)
    (hBufBd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hFinalEq : finalBs = bs4 ++ encodeProto3Fixed64Field 5 ts)
    (hFinalLen : finalBs.length ≤ cap)
    (hFrame : frame ⊢ postRest)
    (hPack :
      (ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
       ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 finalBs.length) ∗
       (if cap = 0 then emp else ptsTo bufPtr .full finalBs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 finalBs.length) (cap - finalBs.length)) ∗
       blockSep) ⊢ RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs) :
    let post : List Val → SepProp := fun rets =>
      |==>
        (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenSpkEncToVec_l2.allocas ab ∗
          matchGprList 0 rets fun _ =>
            RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs ∗ postRest)
    (ptsToUninit (ab 0) 8 ∗
     SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap bs4 ∗
     ptsToUninit sretPtr 16 ∗
     ptsToUninit (sretPtr + 16#64) 8 ∗
     blockSep ∗
     frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliKeygenSpkEncToVec_l2 ab post post (fun o _ => onExit o) 34
        [Val.int .w64 sretPtr, Val.int .w64 ts] := by
  intro post
  prog_enter
  prog_steps_block
  by_cases hTs0 : ts = 0#64
  · have hEq : finalBs = bs4 := by rw [hFinalEq, hTs0]; simp [encodeProto3Fixed64Field]
    subst hEq
    have hCmpT : (ts == 0#64) = true := by simp [hTs0]
    prog_branch_true
    exact spk_blk38 hAb0 hFrame hPack
  · have hF5 : encodeProto3Fixed64Field 5 ts = [41#8] ++ leBytes64 ts := spk_field5_ne hTs0
    have hLen9 : bs4.length + 9 ≤ cap := by
      have := hFinalLen; rw [hFinalEq, hF5] at this; simp [leBytes64] at this; omega
    have hCapPos : cap ≠ 0 := by omega
    have hCmpF : (ts == 0#64) = false := by simp [hTs0]
    prog_branch_false
    prog_enter
    -- Open SpqrByteVecCapOwn at ab 0 + 8#64 to step blk 35 -> blk 36 -> blk 37
    refine Entails.trans (by sep_perm :
      _ ⊢ SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap bs4 ∗ _) ?_
    unfold SpqrByteVecCapOwn
    simp only [hCapPos, ↓reduceIte]
    rw [sepConj_assoc]
    apply AtomSep.pure_sepConj_elim_left; intro ⟨hHdr24, hBs4Le, _, _, _⟩
    have h16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_omega
    have h24 : ab 0 + 8#64 + 16#64 = ab 0 + 24#64 := by bv_omega
    rw [h16, h24]
    prog_steps_block
    -- blk 35: cap == bs4.length -> false -> blk 36
    have hCapNeLen : BitVec.ofNat 64 cap ≠ BitVec.ofNat 64 bs4.length := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    prog_branch_false
    prog_enter
    -- Split uninit at bufPtr + bs4.length into 1 B (tag 0x29) + 8 B (ts) + tail
    rw [uninit_split_at bufPtr bs4.length 1 cap (by omega) hBufBd]
    rw [uninit_split_at bufPtr (bs4.length + 1) 8 cap (by omega) hBufBd]
    have hAdd1 : bufPtr + BitVec.ofNat 64 bs4.length + 1#64 = bufPtr + BitVec.ofNat 64 (bs4.length + 1) := by
      bv_omega
    have hOfNat1 : BitVec.ofNat 64 bs4.length + 1#64 = BitVec.ofNat 64 (bs4.length + 1) := by bv_omega
    prog_steps_block
    -- blk 36: (cap - (bs4.length + 1)) <= 7 -> false -> blk 37
    have hRemGt7 : ¬ (BitVec.ofNat 64 cap - (BitVec.ofNat 64 bs4.length + 1#64) ≤ 7#64) := by
      have hSub : BitVec.ofNat 64 cap - (BitVec.ofNat 64 bs4.length + 1#64) =
          BitVec.ofNat 64 (cap - (bs4.length + 1)) := by bv_omega
      rw [hSub, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]; omega
    prog_branch_false
    prog_enter
    rw [hOfNat1]
    prog_steps_block
    -- Now at blk 38; repack SpqrByteVecCapOwn for finalBs = bs4 ++ [41#8] ++ leBytes64 ts
    dsimp only [Val.encodeLE, Val.asInt, Val.as64]
    have hLenFinal : bs4.length + 1 + 8 = finalBs.length := by
      rw [hFinalEq, hF5]; simp [leBytes64]
    have hOfNat9 : BitVec.ofNat 64 (bs4.length + 1) + 8#64 = BitVec.ofNat 64 finalBs.length := by
      rw [← hLenFinal]; bv_omega
    have hMergeBytes :
        (ptsTo bufPtr .full bs4 ∗
         ptsTo (bufPtr + BitVec.ofNat 64 bs4.length) .full [41#8] ∗
         ptsTo (bufPtr + BitVec.ofNat 64 (bs4.length + 1)) .full (leBytes64 ts)) =
          ptsTo bufPtr .full finalBs := by
      have h1 : (ptsTo bufPtr .full bs4 ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs4.length) .full [41#8]) =
          ptsTo bufPtr .full (bs4 ++ [41#8]) :=
        ptsTo_append_at bufPtr bs4 [41#8] (by simp; omega)
      have h2 : (ptsTo bufPtr .full (bs4 ++ [41#8]) ∗
          ptsTo (bufPtr + BitVec.ofNat 64 (bs4 ++ [41#8]).length) .full (leBytes64 ts)) =
          ptsTo bufPtr .full ((bs4 ++ [41#8]) ++ leBytes64 ts) :=
        ptsTo_append_at bufPtr (bs4 ++ [41#8]) (leBytes64 ts) (by simp [leBytes64]; omega)
      rw [List.length_append, List.length_singleton] at h2
      rw [← AtomSep.sepConj_assoc, h1, h2, hFinalEq, hF5, List.append_assoc]
    have hPackCap :
        (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
         ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 finalBs.length) ∗
         ptsTo bufPtr .full finalBs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 finalBs.length) (cap - finalBs.length)) ⊢
          SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap finalBs := by
      unfold SpqrByteVecCapOwn
      simp only [hCapPos, ↓reduceIte, h16, h24]
      exact pure_sepConj_intro_left ⟨hHdr24, hFinalLen, hCap63, hBufNe, hBufBd⟩ Entails.rfl
    have hTailEq : ptsToUninit (bufPtr + BitVec.ofNat 64 (bs4.length + 1 + 8)) (cap - (bs4.length + 1 + 8)) =
        ptsToUninit (bufPtr + BitVec.ofNat 64 finalBs.length) (cap - finalBs.length) := by
      rw [hLenFinal]
    rw [hOfNat9, hTailEq]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo bufPtr .full bs4 ∗
        ptsTo (bufPtr + BitVec.ofNat 64 bs4.length) .full [41#8] ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (bs4.length + 1)) .full (leBytes64 ts)) ∗ _) ?_
    rw [hMergeBytes]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 finalBs.length) ∗
        ptsTo bufPtr .full finalBs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 finalBs.length) (cap - finalBs.length)) ∗ _) ?_
    refine Entails.trans (sepConj_mono hPackCap Entails.rfl) ?_
    refine Entails.trans (by sep_perm)
      (spk_blk38 hAb0 hFrame hPack)

/-- Reusable bytes-field writer (`blk 22`/`26`/`30`): handles a single non-empty or empty
length-delimited bytes field (tag byte + `encode_varint(len)` + `memcpy(data)`). We instantiate
three thin wrappers (`spk_blk30`, `spk_blk26`, `spk_blk22`) for `signature`, `privateKey`,
and `publicKey`. -/
private theorem spk_blk30
    {onExit : ProcessOutcome → Prop} {γ : GName}
    {prog : MidProg} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {sretPtr recPtr sigPtr bufPtr ts : BitVec 64} {dqRec : Dfrac} {cap : Nat}
    {sig bs3 finalBs : List (BitVec 8)}
    {blockSep frame postRest : SepProp}
    (hFns3 : prog.fns 3 = none)
    (hFns4 : prog.fns 4 = none)
    (hAb0 : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hCap63 : cap < 2 ^ 63)
    (hBufNe : bufPtr ≠ 0#64)
    (hBufBd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hSig63 : sig.length < 2 ^ 63)
    (hFinalEq : finalBs = bs3 ++ encodeProto3BytesField 4 sig ++ encodeProto3Fixed64Field 5 ts)
    (hFinalLen : finalBs.length ≤ cap)
    (hCall3 : ∀ (p : BitVec 64 × List (BitVec 8)),
      p.1.toNat < 2 ^ 63 →
      ext.calls 3 4 (mkV4GprSpec 4 2 0
        (fun xs => match xs with
          | [x0, x1] =>
            ⌜x0 = p.1 ∧ x1 = ab 0 + 8#64 ∧
              p.2.length + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint p.1).length ≤ cap⌝ ∗
            SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap p.2
          | _ => ⌜False⌝)
        (fun _ _ =>
          emp ∗ SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap
            (p.2 ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint p.1))))
    (hCall4 : ∀ (bs : List (BitVec 8)),
      ext.calls 4 5 (mkV4GprSpec 5 3 1
        (fun xs => match xs with
          | [x0, x1, x2] =>
            ⌜x2 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64 ∧
              x0.toNat + bs.length ≤ 2 ^ 64 ∧ x1.toNat + bs.length ≤ 2 ^ 64⌝ ∗
            ptsToUninit x0 bs.length ∗ ptsTo x1 dqRec bs
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [x0, x1, _] => ptsTo x0 .full bs ∗ ptsTo x1 dqRec bs
          | _ => ⌜False⌝)))
    (hSigBd : sigPtr.toNat + sig.length ≤ 2 ^ 64)
    (hFrame : (ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
               (if sig.length = 0 then emp else ptsTo sigPtr dqRec sig) ∗ frame) ⊢ postRest)
    (hPack :
      (ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
       ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 finalBs.length) ∗
       (if cap = 0 then emp else ptsTo bufPtr .full finalBs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 finalBs.length) (cap - finalBs.length)) ∗
       blockSep) ⊢ RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs) :
    let post : List Val → SepProp := fun rets =>
      |==>
        (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenSpkEncToVec_l2.allocas ab ∗
          matchGprList 0 rets fun _ =>
            RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs ∗ postRest)
    (ptsToUninit (ab 0) 8 ∗
     SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap bs3 ∗
     ptsToUninit sretPtr 16 ∗
     ptsToUninit (sretPtr + 16#64) 8 ∗
     ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
     (if sig.length = 0 then emp else ptsTo sigPtr dqRec sig) ∗
     blockSep ∗
     frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliKeygenSpkEncToVec_l2 ab post post (fun o _ => onExit o) 30
        [Val.int .w64 sretPtr, Val.int .w64 recPtr, Val.int .w64 (BitVec.ofNat 64 sig.length), Val.int .w64 ts] := by
  intro post
  prog_enter
  prog_steps_block
  by_cases hSig0 : sig.length = 0
  · have hSigNil : sig = [] := List.eq_nil_of_length_eq_zero hSig0
    have hEq : finalBs = bs3 ++ encodeProto3Fixed64Field 5 ts := by
      rw [hFinalEq, hSigNil]; simp [encodeProto3BytesField]
    have hCmpT : (BitVec.ofNat 64 sig.length == 0#64) = true := by simp [hSig0]
    prog_branch_true
    refine Entails.trans (by sep_perm)
      (spk_blk34 hAb0 hCap63 hBufNe hBufBd hEq hFinalLen hFrame hPack)
  · have hSigNe : sig ≠ [] := fun h => hSig0 (by simp [h])
    have hF4 : encodeProto3BytesField 4 sig =
        [0x22#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 sig.length) ++ sig :=
      spk_bytes_field_ne (tag := 4) (kb := 0x22#8) rfl hSigNe
    have hBs4Len : bs3.length + 1 +
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 sig.length)).length +
        sig.length ≤ cap := by
      have := hFinalLen; rw [hFinalEq, hF4] at this
      simp only [List.length_append, List.length_singleton] at this; omega
    have hCapPos : cap ≠ 0 := by omega
    have hCmpF : (BitVec.ofNat 64 sig.length == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; exact hSig0 this
    prog_branch_false
    prog_enter
    -- Open SpqrByteVecCapOwn for blk 31 -> blk 32
    refine Entails.trans (by sep_perm :
      _ ⊢ SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap bs3 ∗ _) ?_
    unfold SpqrByteVecCapOwn
    simp only [hCapPos, ↓reduceIte]
    rw [sepConj_assoc]
    apply AtomSep.pure_sepConj_elim_left; intro ⟨hHdr24, hBs3Le, _, _, _⟩
    have h16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_omega
    have h24 : ab 0 + 8#64 + 16#64 = ab 0 + 24#64 := by bv_omega
    rw [h16, h24]
    prog_steps_block
    -- blk 31: cap == bs3.length -> false -> blk 32
    have hCapNeLen : BitVec.ofNat 64 cap ≠ BitVec.ofNat 64 bs3.length := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    prog_branch_false
    prog_enter
    -- Split 1 byte for tag 0x22#8
    rw [uninit_split_at bufPtr bs3.length 1 cap (by omega) hBufBd]
    prog_steps_block
    -- Pack SpqrByteVecCapOwn for (bs3 ++ [0x22#8]) before call 3 (encode_varint)
    dsimp only [Val.encodeLE, Val.asInt, Val.as64]
    have hOfNat1 : BitVec.ofNat 64 bs3.length + 1#64 = BitVec.ofNat 64 (bs3 ++ [0x22#8]).length := by
      simp only [List.length_append, List.length_singleton]; bv_omega
    have hMerge1 : (ptsTo bufPtr .full bs3 ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs3.length) .full [0x22#8]) =
        ptsTo bufPtr .full (bs3 ++ [0x22#8]) :=
      ptsTo_append_at bufPtr bs3 [0x22#8] (by simp; omega)
    have hTail1 : ptsToUninit (bufPtr + BitVec.ofNat 64 (bs3.length + 1)) (cap - (bs3.length + 1)) =
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs3 ++ [0x22#8]).length) (cap - (bs3 ++ [0x22#8]).length) := by
      simp only [List.length_append, List.length_singleton]
    have hPack1 :
        (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
         ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (bs3 ++ [0x22#8]).length) ∗
         ptsTo bufPtr .full (bs3 ++ [0x22#8]) ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (bs3 ++ [0x22#8]).length) (cap - (bs3 ++ [0x22#8]).length)) ⊢
          SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap (bs3 ++ [0x22#8]) := by
      unfold SpqrByteVecCapOwn
      simp only [hCapPos, ↓reduceIte, h16, h24]
      exact pure_sepConj_intro_left ⟨hHdr24, by simp; omega, hCap63, hBufNe, hBufBd⟩ Entails.rfl
    rw [hOfNat1, hTail1]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo bufPtr .full bs3 ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs3.length) .full [0x22#8]) ∗ _) ?_
    rw [hMerge1]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (bs3 ++ [0x22#8]).length) ∗
        ptsTo bufPtr .full (bs3 ++ [0x22#8]) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs3 ++ [0x22#8]).length) (cap - (bs3 ++ [0x22#8]).length)) ∗ _) ?_
    refine Entails.trans (sepConj_mono hPack1 Entails.rfl) ?_
    have hSigLenLt63 : (BitVec.ofNat 64 sig.length).toNat < 2 ^ 63 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hSig63
    have hVarFit : (bs3 ++ [0x22#8]).length +
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 sig.length)).length ≤ cap := by
      simp only [List.length_append, List.length_singleton]; omega
    -- Call 3: encode_varint(sig.length, ab 0 + 8#64)
    prog_ext_call! (hCall3 (BitVec.ofNat 64 sig.length, bs3 ++ [0x22#8]) hSigLenLt63) => _
    dsimp only []
    -- Open SpqrByteVecCapOwn after varint to check spare >= sig.length and call memcpy
    let bs3v := (bs3 ++ [0x22#8]) ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 sig.length)
    have hBs3vFit : bs3v.length + sig.length ≤ cap := by
      dsimp only [bs3v]; simp only [List.length_append, List.length_singleton]; omega
    refine Entails.trans (by simp only [AtomSep.emp_sepConj]; sep_perm :
      _ ⊢ SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap bs3v ∗ _) ?_
    unfold SpqrByteVecCapOwn
    simp only [hCapPos, ↓reduceIte, h16, h24]
    rw [sepConj_assoc]
    apply AtomSep.pure_sepConj_elim_left; intro _
    prog_steps_block
    -- blk 32: sig.length > cap - bs3v.length -> false -> blk 33
    have hNotUgt : ¬ (BitVec.ofNat 64 sig.length > BitVec.ofNat 64 cap - BitVec.ofNat 64 bs3v.length) := by
      have hSub : BitVec.ofNat 64 cap - BitVec.ofNat 64 bs3v.length = BitVec.ofNat 64 (cap - bs3v.length) := by
        bv_omega
      rw [hSub, gt_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    prog_branch_false
    prog_enter
    -- Split sig.length bytes from uninit tail for memcpy
    rw [uninit_split_at bufPtr bs3v.length sig.length cap hBs3vFit hBufBd]
    simp only [hSig0, ↓reduceIte]
    prog_steps_block
    have hSig64 : sig.length < 2 ^ 64 := by omega
    have hDstBd : (bufPtr + BitVec.ofNat 64 bs3v.length).toNat + sig.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    -- Call 4: memcpy(bufPtr + bs3v.length, sigPtr, sig.length)
    prog_ext_call! (hCall4 sig) => _retMc
    prog_steps_block
    -- Repack SpqrByteVecCapOwn for bs4 = bs3v ++ sig
    dsimp only [Val.encodeLE, Val.asInt, Val.as64]
    have hOfNatAdd : BitVec.ofNat 64 bs3v.length + BitVec.ofNat 64 sig.length =
        BitVec.ofNat 64 (bs3v ++ sig).length := by
      simp only [List.length_append]; bv_omega
    have hMergeSig : (ptsTo bufPtr .full bs3v ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs3v.length) .full sig) =
        ptsTo bufPtr .full (bs3v ++ sig) :=
      ptsTo_append_at bufPtr bs3v sig (by omega)
    have hTailSig : ptsToUninit (bufPtr + BitVec.ofNat 64 (bs3v.length + sig.length)) (cap - (bs3v.length + sig.length)) =
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs3v ++ sig).length) (cap - (bs3v ++ sig).length) := by
      simp only [List.length_append]
    have hPack4 :
        (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
         ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (bs3v ++ sig).length) ∗
         ptsTo bufPtr .full (bs3v ++ sig) ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (bs3v ++ sig).length) (cap - (bs3v ++ sig).length)) ⊢
          SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap (bs3v ++ sig) := by
      unfold SpqrByteVecCapOwn
      simp only [hCapPos, ↓reduceIte, h16, h24]
      exact pure_sepConj_intro_left ⟨hHdr24, by simp; omega, hCap63, hBufNe, hBufBd⟩ Entails.rfl
    rw [hOfNatAdd, hTailSig]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo bufPtr .full bs3v ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs3v.length) .full sig) ∗ _) ?_
    rw [hMergeSig]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (bs3v ++ sig).length) ∗
        ptsTo bufPtr .full (bs3v ++ sig) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs3v ++ sig).length) (cap - (bs3v ++ sig).length)) ∗ _) ?_
    refine Entails.trans (sepConj_mono hPack4 Entails.rfl) ?_
    have hFinal4 : finalBs = (bs3v ++ sig) ++ encodeProto3Fixed64Field 5 ts := by
      dsimp only [bs3v]; rw [hFinalEq, hF4]; simp [List.append_assoc]
    refine Entails.trans (by simp only [hSig0, ↓reduceIte]; sep_perm)
      (spk_blk34 hAb0 hCap63 hBufNe hBufBd hFinal4 hFinalLen hFrame hPack)

/-- Field 3 (`privateKey` bytes, `blk 26`..`blk 29`) -> `spk_blk30`. -/
private theorem spk_blk26
    {onExit : ProcessOutcome → Prop} {γ : GName}
    {prog : MidProg} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {sretPtr recPtr skPtr sigPtr bufPtr ts : BitVec 64} {dqRec : Dfrac} {cap : Nat}
    {sk sig bs2 finalBs : List (BitVec 8)}
    {blockSep frame postRest : SepProp}
    (hFns3 : prog.fns 3 = none)
    (hFns4 : prog.fns 4 = none)
    (hAb0 : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hCap63 : cap < 2 ^ 63)
    (hBufNe : bufPtr ≠ 0#64)
    (hBufBd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hSk63 : sk.length < 2 ^ 63)
    (hSkBd : skPtr.toNat + sk.length ≤ 2 ^ 64)
    (hSig63 : sig.length < 2 ^ 63)
    (hSigBd : sigPtr.toNat + sig.length ≤ 2 ^ 64)
    (hFinalEq : finalBs = bs2 ++ encodeProto3BytesField 3 sk ++
      encodeProto3BytesField 4 sig ++ encodeProto3Fixed64Field 5 ts)
    (hFinalLen : finalBs.length ≤ cap)
    (hCall3 : ∀ (p : BitVec 64 × List (BitVec 8)),
      p.1.toNat < 2 ^ 63 →
      ext.calls 3 4 (mkV4GprSpec 4 2 0
        (fun xs => match xs with
          | [x0, x1] =>
            ⌜x0 = p.1 ∧ x1 = ab 0 + 8#64 ∧
              p.2.length + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint p.1).length ≤ cap⌝ ∗
            SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap p.2
          | _ => ⌜False⌝)
        (fun _ _ =>
          emp ∗ SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap
            (p.2 ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint p.1))))
    (hCall4 : ∀ (bs : List (BitVec 8)),
      ext.calls 4 5 (mkV4GprSpec 5 3 1
        (fun xs => match xs with
          | [x0, x1, x2] =>
            ⌜x2 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64 ∧
              x0.toNat + bs.length ≤ 2 ^ 64 ∧ x1.toNat + bs.length ≤ 2 ^ 64⌝ ∗
            ptsToUninit x0 bs.length ∗ ptsTo x1 dqRec bs
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [x0, x1, _] => ptsTo x0 .full bs ∗ ptsTo x1 dqRec bs
          | _ => ⌜False⌝)))
    (hFrame : (ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
               (if sk.length = 0 then emp else ptsTo skPtr dqRec sk) ∗
               ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
               (if sig.length = 0 then emp else ptsTo sigPtr dqRec sig) ∗ frame) ⊢ postRest)
    (hPack :
      (ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
       ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 finalBs.length) ∗
       (if cap = 0 then emp else ptsTo bufPtr .full finalBs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 finalBs.length) (cap - finalBs.length)) ∗
       blockSep) ⊢ RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs) :
    let post : List Val → SepProp := fun rets =>
      |==>
        (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenSpkEncToVec_l2.allocas ab ∗
          matchGprList 0 rets fun _ =>
            RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs ∗ postRest)
    (ptsToUninit (ab 0) 8 ∗
     SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap bs2 ∗
     ptsToUninit sretPtr 16 ∗
     ptsToUninit (sretPtr + 16#64) 8 ∗
     ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
     (if sk.length = 0 then emp else ptsTo skPtr dqRec sk) ∗
     ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
     (if sig.length = 0 then emp else ptsTo sigPtr dqRec sig) ∗
     blockSep ∗
     frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliKeygenSpkEncToVec_l2 ab post post (fun o _ => onExit o) 26
        [Val.int .w64 sretPtr, Val.int .w64 recPtr,
         Val.int .w64 (BitVec.ofNat 64 sk.length),
         Val.int .w64 (BitVec.ofNat 64 sig.length), Val.int .w64 ts] := by
  intro post
  prog_enter
  prog_steps_block
  have hFrame30 :
      (ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
       (if sig.length = 0 then emp else ptsTo sigPtr dqRec sig) ∗
       (ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
        (if sk.length = 0 then emp else ptsTo skPtr dqRec sk) ∗ frame)) ⊢ postRest :=
    Entails.trans (by sep_perm) hFrame
  by_cases hSk0 : sk.length = 0
  · have hSkNil : sk = [] := List.eq_nil_of_length_eq_zero hSk0
    have hEq : finalBs = bs2 ++ encodeProto3BytesField 4 sig ++ encodeProto3Fixed64Field 5 ts := by
      rw [hFinalEq, hSkNil]; simp [encodeProto3BytesField]
    have hCmpT : (BitVec.ofNat 64 sk.length == 0#64) = true := by simp [hSk0]
    prog_branch_true
    refine Entails.trans (by sep_perm)
      (spk_blk30 hFns3 hFns4 hAb0 hCap63 hBufNe hBufBd hSig63 hEq hFinalLen hCall3 hCall4 hSigBd hFrame30 hPack)
  · have hSkNe : sk ≠ [] := fun h => hSk0 (by simp [h])
    have hF3 : encodeProto3BytesField 3 sk =
        [0x1a#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 sk.length) ++ sk :=
      spk_bytes_field_ne (tag := 3) (kb := 0x1a#8) rfl hSkNe
    have hBs3Len : bs2.length + 1 +
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 sk.length)).length +
        sk.length ≤ cap := by
      have := hFinalLen; rw [hFinalEq, hF3] at this
      simp only [List.length_append, List.length_singleton] at this; omega
    have hCapPos : cap ≠ 0 := by omega
    have hCmpF : (BitVec.ofNat 64 sk.length == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; exact hSk0 this
    prog_branch_false
    prog_enter
    refine Entails.trans (by sep_perm :
      _ ⊢ SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap bs2 ∗ _) ?_
    unfold SpqrByteVecCapOwn
    simp only [hCapPos, ↓reduceIte]
    rw [sepConj_assoc]
    apply AtomSep.pure_sepConj_elim_left; intro ⟨hHdr24, hBs2Le, _, _, _⟩
    have h16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_omega
    have h24 : ab 0 + 8#64 + 16#64 = ab 0 + 24#64 := by bv_omega
    rw [h16, h24]
    prog_steps_block
    have hCapNeLen : BitVec.ofNat 64 cap ≠ BitVec.ofNat 64 bs2.length := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    prog_branch_false
    prog_enter
    rw [uninit_split_at bufPtr bs2.length 1 cap (by omega) hBufBd]
    prog_steps_block
    dsimp only [Val.encodeLE, Val.asInt, Val.as64]
    have hOfNat1 : BitVec.ofNat 64 bs2.length + 1#64 = BitVec.ofNat 64 (bs2 ++ [0x1a#8]).length := by
      simp only [List.length_append, List.length_singleton]; bv_omega
    have hMerge1 : (ptsTo bufPtr .full bs2 ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs2.length) .full [0x1a#8]) =
        ptsTo bufPtr .full (bs2 ++ [0x1a#8]) :=
      ptsTo_append_at bufPtr bs2 [0x1a#8] (by simp; omega)
    have hTail1 : ptsToUninit (bufPtr + BitVec.ofNat 64 (bs2.length + 1)) (cap - (bs2.length + 1)) =
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs2 ++ [0x1a#8]).length) (cap - (bs2 ++ [0x1a#8]).length) := by
      simp only [List.length_append, List.length_singleton]
    have hPack1 :
        (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
         ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (bs2 ++ [0x1a#8]).length) ∗
         ptsTo bufPtr .full (bs2 ++ [0x1a#8]) ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (bs2 ++ [0x1a#8]).length) (cap - (bs2 ++ [0x1a#8]).length)) ⊢
          SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap (bs2 ++ [0x1a#8]) := by
      unfold SpqrByteVecCapOwn
      simp only [hCapPos, ↓reduceIte, h16, h24]
      exact pure_sepConj_intro_left ⟨hHdr24, by simp; omega, hCap63, hBufNe, hBufBd⟩ Entails.rfl
    rw [hOfNat1, hTail1]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo bufPtr .full bs2 ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs2.length) .full [0x1a#8]) ∗ _) ?_
    rw [hMerge1]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (bs2 ++ [0x1a#8]).length) ∗
        ptsTo bufPtr .full (bs2 ++ [0x1a#8]) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs2 ++ [0x1a#8]).length) (cap - (bs2 ++ [0x1a#8]).length)) ∗ _) ?_
    refine Entails.trans (sepConj_mono hPack1 Entails.rfl) ?_
    have hSkLenLt63 : (BitVec.ofNat 64 sk.length).toNat < 2 ^ 63 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hSk63
    have hVarFit : (bs2 ++ [0x1a#8]).length +
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 sk.length)).length ≤ cap := by
      simp only [List.length_append, List.length_singleton]; omega
    prog_ext_call! (hCall3 (BitVec.ofNat 64 sk.length, bs2 ++ [0x1a#8]) hSkLenLt63) => _
    dsimp only []
    let bs2v := (bs2 ++ [0x1a#8]) ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 sk.length)
    have hBs2vFit : bs2v.length + sk.length ≤ cap := by
      dsimp only [bs2v]; simp only [List.length_append, List.length_singleton]; omega
    refine Entails.trans (by simp only [AtomSep.emp_sepConj]; sep_perm :
      _ ⊢ SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap bs2v ∗ _) ?_
    unfold SpqrByteVecCapOwn
    simp only [hCapPos, ↓reduceIte, h16, h24]
    rw [sepConj_assoc]
    apply AtomSep.pure_sepConj_elim_left; intro _
    prog_steps_block
    have hNotUgt : ¬ (BitVec.ofNat 64 sk.length > BitVec.ofNat 64 cap - BitVec.ofNat 64 bs2v.length) := by
      have hSub : BitVec.ofNat 64 cap - BitVec.ofNat 64 bs2v.length = BitVec.ofNat 64 (cap - bs2v.length) := by
        bv_omega
      rw [hSub, gt_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    prog_branch_false
    prog_enter
    rw [uninit_split_at bufPtr bs2v.length sk.length cap hBs2vFit hBufBd]
    simp only [hSk0, ↓reduceIte]
    prog_steps_block
    have hSk64 : sk.length < 2 ^ 64 := by omega
    have hDstBd : (bufPtr + BitVec.ofNat 64 bs2v.length).toNat + sk.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    prog_ext_call! (hCall4 sk) => _retMc
    prog_steps_block
    dsimp only [Val.encodeLE, Val.asInt, Val.as64]
    have hOfNatAdd : BitVec.ofNat 64 bs2v.length + BitVec.ofNat 64 sk.length =
        BitVec.ofNat 64 (bs2v ++ sk).length := by
      simp only [List.length_append]; bv_omega
    have hMergeSk : (ptsTo bufPtr .full bs2v ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs2v.length) .full sk) =
        ptsTo bufPtr .full (bs2v ++ sk) :=
      ptsTo_append_at bufPtr bs2v sk (by omega)
    have hTailSk : ptsToUninit (bufPtr + BitVec.ofNat 64 (bs2v.length + sk.length)) (cap - (bs2v.length + sk.length)) =
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs2v ++ sk).length) (cap - (bs2v ++ sk).length) := by
      simp only [List.length_append]
    have hPack3 :
        (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
         ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (bs2v ++ sk).length) ∗
         ptsTo bufPtr .full (bs2v ++ sk) ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (bs2v ++ sk).length) (cap - (bs2v ++ sk).length)) ⊢
          SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap (bs2v ++ sk) := by
      unfold SpqrByteVecCapOwn
      simp only [hCapPos, ↓reduceIte, h16, h24]
      exact pure_sepConj_intro_left ⟨hHdr24, by simp; omega, hCap63, hBufNe, hBufBd⟩ Entails.rfl
    rw [hOfNatAdd, hTailSk]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo bufPtr .full bs2v ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs2v.length) .full sk) ∗ _) ?_
    rw [hMergeSk]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (bs2v ++ sk).length) ∗
        ptsTo bufPtr .full (bs2v ++ sk) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs2v ++ sk).length) (cap - (bs2v ++ sk).length)) ∗ _) ?_
    refine Entails.trans (sepConj_mono hPack3 Entails.rfl) ?_
    have hFinal3 : finalBs = (bs2v ++ sk) ++ encodeProto3BytesField 4 sig ++ encodeProto3Fixed64Field 5 ts := by
      dsimp only [bs2v]; rw [hFinalEq, hF3]; simp [List.append_assoc]
    refine Entails.trans (by simp only [hSk0, ↓reduceIte]; sep_perm)
      (spk_blk30 hFns3 hFns4 hAb0 hCap63 hBufNe hBufBd hSig63 hFinal3 hFinalLen hCall3 hCall4 hSigBd hFrame30 hPack)

/-- Field 2 (`publicKey` bytes, `blk 22`..`blk 25`) -> `spk_blk26`. -/
private theorem spk_blk22
    {onExit : ProcessOutcome → Prop} {γ : GName}
    {prog : MidProg} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {sretPtr recPtr pkPtr skPtr sigPtr bufPtr ts : BitVec 64} {dqRec : Dfrac} {cap : Nat}
    {pk sk sig bs1 finalBs : List (BitVec 8)}
    {blockSep frame postRest : SepProp}
    (hFns3 : prog.fns 3 = none)
    (hFns4 : prog.fns 4 = none)
    (hAb0 : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hCap63 : cap < 2 ^ 63)
    (hBufNe : bufPtr ≠ 0#64)
    (hBufBd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hPk63 : pk.length < 2 ^ 63)
    (hPkBd : pkPtr.toNat + pk.length ≤ 2 ^ 64)
    (hSk63 : sk.length < 2 ^ 63)
    (hSkBd : skPtr.toNat + sk.length ≤ 2 ^ 64)
    (hSig63 : sig.length < 2 ^ 63)
    (hSigBd : sigPtr.toNat + sig.length ≤ 2 ^ 64)
    (hFinalEq : finalBs = bs1 ++ encodeProto3BytesField 2 pk ++
      encodeProto3BytesField 3 sk ++ encodeProto3BytesField 4 sig ++ encodeProto3Fixed64Field 5 ts)
    (hFinalLen : finalBs.length ≤ cap)
    (hCall3 : ∀ (p : BitVec 64 × List (BitVec 8)),
      p.1.toNat < 2 ^ 63 →
      ext.calls 3 4 (mkV4GprSpec 4 2 0
        (fun xs => match xs with
          | [x0, x1] =>
            ⌜x0 = p.1 ∧ x1 = ab 0 + 8#64 ∧
              p.2.length + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint p.1).length ≤ cap⌝ ∗
            SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap p.2
          | _ => ⌜False⌝)
        (fun _ _ =>
          emp ∗ SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap
            (p.2 ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint p.1))))
    (hCall4 : ∀ (bs : List (BitVec 8)),
      ext.calls 4 5 (mkV4GprSpec 5 3 1
        (fun xs => match xs with
          | [x0, x1, x2] =>
            ⌜x2 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64 ∧
              x0.toNat + bs.length ≤ 2 ^ 64 ∧ x1.toNat + bs.length ≤ 2 ^ 64⌝ ∗
            ptsToUninit x0 bs.length ∗ ptsTo x1 dqRec bs
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [x0, x1, _] => ptsTo x0 .full bs ∗ ptsTo x1 dqRec bs
          | _ => ⌜False⌝)))
    (hFrame : (ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
               (if pk.length = 0 then emp else ptsTo pkPtr dqRec pk) ∗
               ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
               (if sk.length = 0 then emp else ptsTo skPtr dqRec sk) ∗
               ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
               (if sig.length = 0 then emp else ptsTo sigPtr dqRec sig) ∗ frame) ⊢ postRest)
    (hPack :
      (ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
       ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 finalBs.length) ∗
       (if cap = 0 then emp else ptsTo bufPtr .full finalBs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 finalBs.length) (cap - finalBs.length)) ∗
       blockSep) ⊢ RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs) :
    let post : List Val → SepProp := fun rets =>
      |==>
        (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenSpkEncToVec_l2.allocas ab ∗
          matchGprList 0 rets fun _ =>
            RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs ∗ postRest)
    (ptsToUninit (ab 0) 8 ∗
     SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap bs1 ∗
     ptsToUninit sretPtr 16 ∗
     ptsToUninit (sretPtr + 16#64) 8 ∗
     ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
     (if pk.length = 0 then emp else ptsTo pkPtr dqRec pk) ∗
     ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
     (if sk.length = 0 then emp else ptsTo skPtr dqRec sk) ∗
     ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
     (if sig.length = 0 then emp else ptsTo sigPtr dqRec sig) ∗
     blockSep ∗
     frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliKeygenSpkEncToVec_l2 ab post post (fun o _ => onExit o) 22
        [Val.int .w64 sretPtr, Val.int .w64 recPtr,
         Val.int .w64 (BitVec.ofNat 64 pk.length),
         Val.int .w64 (BitVec.ofNat 64 sk.length),
         Val.int .w64 (BitVec.ofNat 64 sig.length), Val.int .w64 ts] := by
  intro post
  prog_enter
  prog_steps_block
  have hFrame26 :
      (ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
       (if sk.length = 0 then emp else ptsTo skPtr dqRec sk) ∗
       ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
       (if sig.length = 0 then emp else ptsTo sigPtr dqRec sig) ∗
       (ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
        (if pk.length = 0 then emp else ptsTo pkPtr dqRec pk) ∗ frame)) ⊢ postRest :=
    Entails.trans (by sep_perm) hFrame
  by_cases hPk0 : pk.length = 0
  · have hPkNil : pk = [] := List.eq_nil_of_length_eq_zero hPk0
    have hEq : finalBs = bs1 ++ encodeProto3BytesField 3 sk ++
        encodeProto3BytesField 4 sig ++ encodeProto3Fixed64Field 5 ts := by
      rw [hFinalEq, hPkNil]; simp [encodeProto3BytesField]
    have hCmpT : (BitVec.ofNat 64 pk.length == 0#64) = true := by simp [hPk0]
    prog_branch_true
    refine Entails.trans (by sep_perm)
      (spk_blk26 hFns3 hFns4 hAb0 hCap63 hBufNe hBufBd hSk63 hSkBd hSig63 hSigBd hEq hFinalLen
        hCall3 hCall4 hFrame26 hPack)
  · have hPkNe : pk ≠ [] := fun h => hPk0 (by simp [h])
    have hF2 : encodeProto3BytesField 2 pk =
        [0x12#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 pk.length) ++ pk :=
      spk_bytes_field_ne (tag := 2) (kb := 0x12#8) rfl hPkNe
    have hBs2Len : bs1.length + 1 +
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 pk.length)).length +
        pk.length ≤ cap := by
      have := hFinalLen; rw [hFinalEq, hF2] at this
      simp only [List.length_append, List.length_singleton] at this; omega
    have hCapPos : cap ≠ 0 := by omega
    have hCmpF : (BitVec.ofNat 64 pk.length == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; exact hPk0 this
    prog_branch_false
    prog_enter
    refine Entails.trans (by sep_perm :
      _ ⊢ SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap bs1 ∗ _) ?_
    unfold SpqrByteVecCapOwn
    simp only [hCapPos, ↓reduceIte]
    rw [sepConj_assoc]
    apply AtomSep.pure_sepConj_elim_left; intro ⟨hHdr24, hBs1Le, _, _, _⟩
    have h16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_omega
    have h24 : ab 0 + 8#64 + 16#64 = ab 0 + 24#64 := by bv_omega
    rw [h16, h24]
    prog_steps_block
    have hCapNeLen : BitVec.ofNat 64 cap ≠ BitVec.ofNat 64 bs1.length := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    prog_branch_false
    prog_enter
    rw [uninit_split_at bufPtr bs1.length 1 cap (by omega) hBufBd]
    prog_steps_block
    dsimp only [Val.encodeLE, Val.asInt, Val.as64]
    have hOfNat1 : BitVec.ofNat 64 bs1.length + 1#64 = BitVec.ofNat 64 (bs1 ++ [0x12#8]).length := by
      simp only [List.length_append, List.length_singleton]; bv_omega
    have hMerge1 : (ptsTo bufPtr .full bs1 ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs1.length) .full [0x12#8]) =
        ptsTo bufPtr .full (bs1 ++ [0x12#8]) :=
      ptsTo_append_at bufPtr bs1 [0x12#8] (by simp; omega)
    have hTail1 : ptsToUninit (bufPtr + BitVec.ofNat 64 (bs1.length + 1)) (cap - (bs1.length + 1)) =
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs1 ++ [0x12#8]).length) (cap - (bs1 ++ [0x12#8]).length) := by
      simp only [List.length_append, List.length_singleton]
    have hPack1 :
        (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
         ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (bs1 ++ [0x12#8]).length) ∗
         ptsTo bufPtr .full (bs1 ++ [0x12#8]) ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (bs1 ++ [0x12#8]).length) (cap - (bs1 ++ [0x12#8]).length)) ⊢
          SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap (bs1 ++ [0x12#8]) := by
      unfold SpqrByteVecCapOwn
      simp only [hCapPos, ↓reduceIte, h16, h24]
      exact pure_sepConj_intro_left ⟨hHdr24, by simp; omega, hCap63, hBufNe, hBufBd⟩ Entails.rfl
    rw [hOfNat1, hTail1]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo bufPtr .full bs1 ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs1.length) .full [0x12#8]) ∗ _) ?_
    rw [hMerge1]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (bs1 ++ [0x12#8]).length) ∗
        ptsTo bufPtr .full (bs1 ++ [0x12#8]) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs1 ++ [0x12#8]).length) (cap - (bs1 ++ [0x12#8]).length)) ∗ _) ?_
    refine Entails.trans (sepConj_mono hPack1 Entails.rfl) ?_
    have hPkLenLt63 : (BitVec.ofNat 64 pk.length).toNat < 2 ^ 63 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hPk63
    have hVarFit : (bs1 ++ [0x12#8]).length +
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 pk.length)).length ≤ cap := by
      simp only [List.length_append, List.length_singleton]; omega
    prog_ext_call! (hCall3 (BitVec.ofNat 64 pk.length, bs1 ++ [0x12#8]) hPkLenLt63) => _
    dsimp only []
    let bs1v := (bs1 ++ [0x12#8]) ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 pk.length)
    have hBs1vFit : bs1v.length + pk.length ≤ cap := by
      dsimp only [bs1v]; simp only [List.length_append, List.length_singleton]; omega
    refine Entails.trans (by simp only [AtomSep.emp_sepConj]; sep_perm :
      _ ⊢ SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap bs1v ∗ _) ?_
    unfold SpqrByteVecCapOwn
    simp only [hCapPos, ↓reduceIte, h16, h24]
    rw [sepConj_assoc]
    apply AtomSep.pure_sepConj_elim_left; intro _
    prog_steps_block
    have hNotUgt : ¬ (BitVec.ofNat 64 pk.length > BitVec.ofNat 64 cap - BitVec.ofNat 64 bs1v.length) := by
      have hSub : BitVec.ofNat 64 cap - BitVec.ofNat 64 bs1v.length = BitVec.ofNat 64 (cap - bs1v.length) := by
        bv_omega
      rw [hSub, gt_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    prog_branch_false
    prog_enter
    rw [uninit_split_at bufPtr bs1v.length pk.length cap hBs1vFit hBufBd]
    simp only [hPk0, ↓reduceIte]
    prog_steps_block
    have hPk64 : pk.length < 2 ^ 64 := by omega
    have hDstBd : (bufPtr + BitVec.ofNat 64 bs1v.length).toNat + pk.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    prog_ext_call! (hCall4 pk) => _retMc
    prog_steps_block
    dsimp only [Val.encodeLE, Val.asInt, Val.as64]
    have hOfNatAdd : BitVec.ofNat 64 bs1v.length + BitVec.ofNat 64 pk.length =
        BitVec.ofNat 64 (bs1v ++ pk).length := by
      simp only [List.length_append]; bv_omega
    have hMergePk : (ptsTo bufPtr .full bs1v ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs1v.length) .full pk) =
        ptsTo bufPtr .full (bs1v ++ pk) :=
      ptsTo_append_at bufPtr bs1v pk (by omega)
    have hTailPk : ptsToUninit (bufPtr + BitVec.ofNat 64 (bs1v.length + pk.length)) (cap - (bs1v.length + pk.length)) =
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs1v ++ pk).length) (cap - (bs1v ++ pk).length) := by
      simp only [List.length_append]
    have hPack2 :
        (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
         ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (bs1v ++ pk).length) ∗
         ptsTo bufPtr .full (bs1v ++ pk) ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (bs1v ++ pk).length) (cap - (bs1v ++ pk).length)) ⊢
          SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr cap (bs1v ++ pk) := by
      unfold SpqrByteVecCapOwn
      simp only [hCapPos, ↓reduceIte, h16, h24]
      exact pure_sepConj_intro_left ⟨hHdr24, by simp; omega, hCap63, hBufNe, hBufBd⟩ Entails.rfl
    rw [hOfNatAdd, hTailPk]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo bufPtr .full bs1v ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs1v.length) .full pk) ∗ _) ?_
    rw [hMergePk]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (bs1v ++ pk).length) ∗
        ptsTo bufPtr .full (bs1v ++ pk) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs1v ++ pk).length) (cap - (bs1v ++ pk).length)) ∗ _) ?_
    refine Entails.trans (sepConj_mono hPack2 Entails.rfl) ?_
    have hFinal2 : finalBs = (bs1v ++ pk) ++ encodeProto3BytesField 3 sk ++
        encodeProto3BytesField 4 sig ++ encodeProto3Fixed64Field 5 ts := by
      dsimp only [bs1v]; rw [hFinalEq, hF2]; simp [List.append_assoc]
    refine Entails.trans (by simp only [hPk0, ↓reduceIte]; sep_perm)
      (spk_blk26 hFns3 hFns4 hAb0 hCap63 hBufNe hBufBd hSk63 hSkBd hSig63 hSigBd hFinal2 hFinalLen
        hCall3 hCall4 hFrame26 hPack)

/-- Allocation & Field 1 (`id` u32, `blk 16`..`blk 21`) -> `spk_blk22`. -/
private theorem spk_blk16
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {γ : GName}
    {prog : MidProg} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {sretPtr recPtr pkPtr skPtr sigPtr : BitVec 64} {dqRec : Dfrac}
    {rec : SignedPreKeyRecordStructure}
    {gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remP1 remS1 : Nat}
    {frame : SepProp}
    (hFns1 : prog.fns 1 = none)
    (hFns2 : prog.fns 2 = none)
    (hFns3 : prog.fns 3 = none)
    (hFns4 : prog.fns 4 = none)
    (hAb0 : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hOutLe : (SignedPreKeyRecordStructure.encode rec).length ≤ 2 ^ 30)
    (hPk63 : rec.publicKey.length < 2 ^ 63)
    (hPkBd : pkPtr.toNat + rec.publicKey.length ≤ 2 ^ 64)
    (hSk63 : rec.privateKey.length < 2 ^ 63)
    (hSkBd : skPtr.toNat + rec.privateKey.length ≤ 2 ^ 64)
    (hSig63 : rec.signature.length < 2 ^ 63)
    (hSigBd : sigPtr.toNat + rec.signature.length ≤ 2 ^ 64)
    (hHeapP0 : remPhys - spkEncodeToVecPoolPhys rec ≤ remPhys)
    (hHeapS0 : remSlots6400 - spkEncodeToVecPoolSlots6400 rec ≤ remSlots6400)
    (hHeapP1 : remPhys - spkEncodeToVecPoolPhys rec ≤ remP1)
    (hHeapS1 : remSlots6400 - spkEncodeToVecPoolSlots6400 rec ≤ remS1)
    (hCall1 : ext.calls 1 2 (mkV4GprSpec 2 0 0
      (fun xs => match xs with | [] => emp | _ => ⌜False⌝)
      (fun _ _ => emp)))
    (hCall2 : ext.calls 2 3 (mkV4GprSpec 3 2 1
      (fun xs => match xs with
        | [x0, x1] =>
          ⌜x0 = BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length ∧
            x1 = 1#64 ∧ 1 ≤ (SignedPreKeyRecordStructure.encode rec).length⌝ ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        | _ => ⌜False⌝)
      (fun _ rets => match rets with
        | [r0] =>
          ⌜r0 ≠ 0#64 ∧ r0.toNat + (SignedPreKeyRecordStructure.encode rec).length ≤ 2 ^ 64⌝ ∗
          ptsToUninit r0 (SignedPreKeyRecordStructure.encode rec).length ∗
          MallocngBlock γ r0 (SignedPreKeyRecordStructure.encode rec).length ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP1 remS1
        | _ => ⌜False⌝)))
    (hCall3 : ∀ (p : BitVec 64 × Nat × BitVec 64 × List (BitVec 8)),
      p.2.2.1.toNat < 2 ^ 63 →
      ext.calls 3 4 (mkV4GprSpec 4 2 0
        (fun xs => match xs with
          | [x0, x1] =>
            ⌜x0 = p.2.2.1 ∧ x1 = ab 0 + 8#64 ∧
              p.2.2.2.length + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint p.2.2.1).length ≤ p.2.1⌝ ∗
            SpqrByteVecCapOwn (ab 0 + 8#64) p.1 p.2.1 p.2.2.2
          | _ => ⌜False⌝)
        (fun _ _ =>
          emp ∗ SpqrByteVecCapOwn (ab 0 + 8#64) p.1 p.2.1
            (p.2.2.2 ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint p.2.2.1))))
    (hCall4 : ∀ (bs : List (BitVec 8)),
      ext.calls 4 5 (mkV4GprSpec 5 3 1
        (fun xs => match xs with
          | [x0, x1, x2] =>
            ⌜x2 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64 ∧
              x0.toNat + bs.length ≤ 2 ^ 64 ∧ x1.toNat + bs.length ≤ 2 ^ 64⌝ ∗
            ptsToUninit x0 bs.length ∗ ptsTo x1 dqRec bs
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [x0, x1, _] => ptsTo x0 .full bs ∗ ptsTo x1 dqRec bs
          | _ => ⌜False⌝)))
    (hRecPack :
      (ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
       (if rec.publicKey.length = 0 then emp else ptsTo pkPtr dqRec rec.publicKey) ∗
       ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
       (if rec.privateKey.length = 0 then emp else ptsTo skPtr dqRec rec.privateKey) ∗
       ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
       (if rec.signature.length = 0 then emp else ptsTo sigPtr dqRec rec.signature) ∗
       frame) ⊢ SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec) :
    let post : List Val → SepProp := fun rets =>
      |==>
        (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenSpkEncToVec_l2.allocas ab ∗
          matchGprList 0 rets fun _ =>
            RustVecU8Own (MallocngBlock γ) sretPtr .full (SignedPreKeyRecordStructure.encode rec) ∗
            SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
              (remPhys - spkEncodeToVecPoolPhys rec)
              (remSlots6400 - spkEncodeToVecPoolSlots6400 rec))
    (ptsToUninit (ab 0) 8 ∗
     ptsToUninit (ab 0 + 8#64) 16 ∗
     ptsToUninit (ab 0 + 24#64) 8 ∗
     ptsToUninit sretPtr 16 ∗
     ptsToUninit (sretPtr + 16#64) 8 ∗
     ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
     (if rec.publicKey.length = 0 then emp else ptsTo pkPtr dqRec rec.publicKey) ∗
     ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
     (if rec.privateKey.length = 0 then emp else ptsTo skPtr dqRec rec.privateKey) ∗
     ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
     (if rec.signature.length = 0 then emp else ptsTo sigPtr dqRec rec.signature) ∗
     frame ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliKeygenSpkEncToVec_l2 ab post post (fun o _ => onExit o) 16
        [Val.int .w64 sretPtr, Val.int .w64 recPtr,
         Val.int .w64 (BitVec.zeroExtend 64 rec.id),
         Val.int .w64 (BitVec.ofNat 64 rec.publicKey.length),
         Val.int .w64 (BitVec.ofNat 64 rec.privateKey.length),
         Val.int .w64 (BitVec.ofNat 64 rec.signature.length),
         Val.int .w64 (BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length),
         Val.int .w64 rec.timestamp] := by
  intro post
  prog_enter
  prog_steps_block
  have hAb8Bd : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_omega
  have h24 : ab 0 + 8#64 + 16#64 = ab 0 + 24#64 := by bv_omega
  by_cases hOut0 : (SignedPreKeyRecordStructure.encode rec).length = 0
  · obtain ⟨hId0, hPkNil, hSkNil, hSigNil, hTs0, hEncNil⟩ := spk_encode_len_zero rec hOut0
    have hCmpT : (BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length == 0#64) = true := by
      simp [hOut0]
    prog_branch_true
    prog_enter
    prog_steps_block
    have hIdNeF : (rec.id != 0#32) = false := by simp [hId0]
    prog_branch_false
    dsimp only [Val.encodeLE, Val.as64, Val.as128]
    have hConst128 : (0x00000000000000010000000000000000#128 : BitVec 128) = 1#64 ++ 0#64 := by decide
    rw [hConst128]
    have hSplit128 : ptsTo (ab 0 + 8#64) .full (leBytes128 (1#64 ++ 0#64)) =
        (ptsToU64 (ab 0 + 8#64) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64 + 8#64) .full 1#64) :=
      ptsToU128_eq_pair64 (ab 0 + 8#64) .full 0#64 1#64
    have hPackCap0 :
        (ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
         ptsToU64 (ab 0 + 8#64 + 8#64) .full 1#64 ∗
         ptsToU64 (ab 0 + 24#64) .full 0#64) ⊢
          SpqrByteVecCapOwn (ab 0 + 8#64) 1#64 0 [] := by
      unfold SpqrByteVecCapOwn
      simp only [↓reduceIte, h24, List.length_nil, AtomSep.sepConj_emp]
      exact pure_sepConj_intro_left ⟨hAb8Bd, Nat.le_refl _, by decide, by decide, by decide⟩ Entails.rfl
    rw [hSplit128]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
           ptsToU64 (ab 0 + 8#64 + 8#64) .full 1#64 ∗
           ptsToU64 (ab 0 + 24#64) .full 0#64) ∗ _) ?_
    refine Entails.trans (sepConj_mono hPackCap0 Entails.rfl) ?_
    have hFinalEq : SignedPreKeyRecordStructure.encode rec =
        [] ++ encodeProto3BytesField 2 rec.publicKey ++ encodeProto3BytesField 3 rec.privateKey ++
          encodeProto3BytesField 4 rec.signature ++ encodeProto3Fixed64Field 5 rec.timestamp := by
      rw [hEncNil, hPkNil, hSkNil, hSigNil, hTs0]; rfl
    have hFrame0 :
        (ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
         (if rec.publicKey.length = 0 then emp else ptsTo pkPtr dqRec rec.publicKey) ∗
         ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
         (if rec.privateKey.length = 0 then emp else ptsTo skPtr dqRec rec.privateKey) ∗
         ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
         (if rec.signature.length = 0 then emp else ptsTo sigPtr dqRec rec.signature) ∗
         (frame ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)) ⊢
          (SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
           DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
             (remPhys - spkEncodeToVecPoolPhys rec)
             (remSlots6400 - spkEncodeToVecPoolSlots6400 rec)) := by
      refine Entails.trans (by sep_perm)
        (sepConj_mono hRecPack (deserHeap0_mono γ pl hHeapP0 hHeapS0))
    have hPack0 :
        (ptsToU64 sretPtr .full (BitVec.ofNat 64 0) ∗
         ptsToU64 (sretPtr + 8#64) .full 1#64 ∗
         ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length) ∗
         (if (0 : Nat) = 0 then emp else ptsTo 1#64 .full (SignedPreKeyRecordStructure.encode rec) ∗
           ptsToUninit (1#64 + BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length)
             (0 - (SignedPreKeyRecordStructure.encode rec).length)) ∗
         emp) ⊢ RustVecU8Own (MallocngBlock γ) sretPtr .full (SignedPreKeyRecordStructure.encode rec) := by
      simp only [↓reduceIte, AtomSep.sepConj_emp]
      have hp := pack_rustVecU8Own_full (MallocngBlock γ) sretPtr 1#64 0 (SignedPreKeyRecordStructure.encode rec)
        hsret (by omega) (by decide) (by decide) (by decide)
      simp only [↓reduceIte, AtomSep.sepConj_emp] at hp
      exact hp
    refine Entails.trans (by simp only [AtomSep.emp_sepConj]; sep_perm)
      (spk_blk22 (blockSep := emp) hFns3 hFns4 hAb0 (by decide) (by decide) (by decide)
        hPk63 hPkBd hSk63 hSkBd hSig63 hSigBd hFinalEq (by omega)
        (fun p hp => hCall3 (1#64, 0, p.1, p.2) hp) hCall4 hFrame0 hPack0)
  · have hOutPos : 1 ≤ (SignedPreKeyRecordStructure.encode rec).length := by omega
    have hOut63 : (SignedPreKeyRecordStructure.encode rec).length < 2 ^ 63 := by omega
    have hCmpF : (BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; exact hOut0 this
    prog_branch_false
    prog_enter
    -- Call 1: shim
    prog_ext_call! hCall1 => _
    prog_steps_block
    -- Call 2: rust_alloc(outLen, 1)
    prog_ext_call! hCall2 => bufPtr
    rw [sepConj_assoc]
    apply AtomSep.pure_sepConj_elim_left; intro ⟨hBufNe, hBufBd⟩
    prog_steps_block
    -- OOM check (bufPtr == 0) -> false -> blk 18
    prog_branch_false
    prog_enter
    -- Split ab 0 + 8..24 (16 B) into [8, 16) + [16, 24)
    have hSplitAb8 : ptsToUninit (ab 0 + 8#64) 16 =
        (ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8) := by
      simpa only [h16] using AtomSep.ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 8) (by decide)
    rw [hSplitAb8]
    prog_steps_block
    dsimp only [Val.encodeLE, Val.as64]
    have hFramePos :
        (ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
         (if rec.publicKey.length = 0 then emp else ptsTo pkPtr dqRec rec.publicKey) ∗
         ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
         (if rec.privateKey.length = 0 then emp else ptsTo skPtr dqRec rec.privateKey) ∗
         ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
         (if rec.signature.length = 0 then emp else ptsTo sigPtr dqRec rec.signature) ∗
         (frame ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP1 remS1)) ⊢
          (SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
           DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
             (remPhys - spkEncodeToVecPoolPhys rec)
             (remSlots6400 - spkEncodeToVecPoolSlots6400 rec)) := by
      refine Entails.trans (by sep_perm)
        (sepConj_mono hRecPack (deserHeap0_mono γ pl hHeapP1 hHeapS1))
    have hPackPos :
        (ptsToU64 sretPtr .full (BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length) ∗
         ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
         ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length) ∗
         (if (SignedPreKeyRecordStructure.encode rec).length = 0 then emp
          else ptsTo bufPtr .full (SignedPreKeyRecordStructure.encode rec) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length)
              ((SignedPreKeyRecordStructure.encode rec).length - (SignedPreKeyRecordStructure.encode rec).length)) ∗
         MallocngBlock γ bufPtr (SignedPreKeyRecordStructure.encode rec).length) ⊢
          RustVecU8Own (MallocngBlock γ) sretPtr .full (SignedPreKeyRecordStructure.encode rec) := by
      refine Entails.trans ?_
        (pack_rustVecU8Own_full (MallocngBlock γ) sretPtr bufPtr
          (SignedPreKeyRecordStructure.encode rec).length (SignedPreKeyRecordStructure.encode rec)
          hsret (Nat.le_refl _) hOut63 hBufNe hBufBd)
      simp only [hOut0, ↓reduceIte]; sep_perm
    by_cases hId0 : rec.id = 0#32
    · have hIdEqT : (rec.id == 0#32) = true := by simp [hId0]
      prog_branch_true
      have hPackCap0 :
          (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length) ∗
           ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
           ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
           ptsToUninit bufPtr (SignedPreKeyRecordStructure.encode rec).length) ⊢
            SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr (SignedPreKeyRecordStructure.encode rec).length [] := by
        unfold SpqrByteVecCapOwn
        simp only [hOut0, ↓reduceIte, h16, h24, List.length_nil, Nat.sub_zero,
          AtomSep.ptsTo_nil, AtomSep.emp_sepConj, BitVec.add_zero]
        exact pure_sepConj_intro_left ⟨hAb8Bd, by omega, hOut63, hBufNe, hBufBd⟩ Entails.rfl
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length) ∗
             ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
             ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
             ptsToUninit bufPtr (SignedPreKeyRecordStructure.encode rec).length) ∗ _) ?_
      refine Entails.trans (sepConj_mono hPackCap0 Entails.rfl) ?_
      have hFinalEq : SignedPreKeyRecordStructure.encode rec =
          [] ++ encodeProto3BytesField 2 rec.publicKey ++ encodeProto3BytesField 3 rec.privateKey ++
            encodeProto3BytesField 4 rec.signature ++ encodeProto3Fixed64Field 5 rec.timestamp := by
        unfold SignedPreKeyRecordStructure.encode; rw [hId0]; rfl
      refine Entails.trans (by sep_perm)
        (spk_blk22 (blockSep := MallocngBlock γ bufPtr (SignedPreKeyRecordStructure.encode rec).length)
          hFns3 hFns4 hAb0 hOut63 hBufNe hBufBd hPk63 hPkBd hSk63 hSkBd hSig63 hSigBd hFinalEq (Nat.le_refl _)
          (fun p hp => hCall3 (bufPtr, (SignedPreKeyRecordStructure.encode rec).length, p.1, p.2) hp)
          hCall4 hFramePos hPackPos)
    · have hIdEqF : (rec.id == 0#32) = false := by simp [hId0]
      prog_branch_false
      prog_enter
      prog_steps_block
      -- blk 20: write 0x08#8 at bufPtr + 0, store len = 1 at ab 0 + 24, call encode_varint
      prog_enter
      have hSplitBuf : ptsToUninit bufPtr (SignedPreKeyRecordStructure.encode rec).length =
          (ptsToUninit bufPtr 1 ∗
           ptsToUninit (bufPtr + 1#64) ((SignedPreKeyRecordStructure.encode rec).length - 1)) := by
        simpa only [BitVec.add_zero, Nat.zero_add, Nat.sub_zero] using
          uninit_split_at bufPtr 0 1 (SignedPreKeyRecordStructure.encode rec).length hOutPos hBufBd
      rw [hSplitBuf]
      prog_steps_block
      dsimp only [Val.encodeLE, Val.asInt, Val.as64]
      have hPackCap1 :
          (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length) ∗
           ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
           ptsToU64 (ab 0 + 24#64) .full 1#64 ∗
           ptsTo bufPtr .full [8#8] ∗
           ptsToUninit (bufPtr + 1#64) ((SignedPreKeyRecordStructure.encode rec).length - 1)) ⊢
            SpqrByteVecCapOwn (ab 0 + 8#64) bufPtr (SignedPreKeyRecordStructure.encode rec).length [8#8] := by
        unfold SpqrByteVecCapOwn
        simp only [hOut0, ↓reduceIte, h16, h24, List.length_singleton]
        exact pure_sepConj_intro_left ⟨hAb8Bd, hOutPos, hOut63, hBufNe, hBufBd⟩ Entails.rfl
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length) ∗
             ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
             ptsToU64 (ab 0 + 24#64) .full 1#64 ∗
             ptsTo bufPtr .full [8#8] ∗
             ptsToUninit (bufPtr + 1#64) ((SignedPreKeyRecordStructure.encode rec).length - 1)) ∗ _) ?_
      refine Entails.trans (sepConj_mono hPackCap1 Entails.rfl) ?_
      have hId64Lt63 : (BitVec.zeroExtend 64 rec.id).toNat < 2 ^ 63 := by
        have := rec.id.isLt
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
        omega
      have hF1 : encodeProto3Uint32Field 1 rec.id =
          [8#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (rec.id.zeroExtend 64) :=
        spk_field1_ne hId0
      have hVarFit : ([8#8] : List (BitVec 8)).length +
          (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (rec.id.zeroExtend 64)).length ≤
            (SignedPreKeyRecordStructure.encode rec).length := by
        unfold SignedPreKeyRecordStructure.encode; rw [hF1]
        simp only [List.length_append, List.length_singleton]; omega
      prog_ext_call! (hCall3 (bufPtr, (SignedPreKeyRecordStructure.encode rec).length,
        BitVec.zeroExtend 64 rec.id, [8#8]) hId64Lt63) => _
      dsimp only []
      prog_term
      have hFinalEq : SignedPreKeyRecordStructure.encode rec =
          ([8#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (rec.id.zeroExtend 64)) ++
            encodeProto3BytesField 2 rec.publicKey ++ encodeProto3BytesField 3 rec.privateKey ++
            encodeProto3BytesField 4 rec.signature ++ encodeProto3Fixed64Field 5 rec.timestamp := by
        unfold SignedPreKeyRecordStructure.encode; rw [hF1]
      refine Entails.trans (by simp only [AtomSep.emp_sepConj]; sep_perm)
        (spk_blk22 (blockSep := MallocngBlock γ bufPtr (SignedPreKeyRecordStructure.encode rec).length)
          hFns3 hFns4 hAb0 hOut63 hBufNe hBufBd hPk63 hPkBd hSk63 hSkBd hSig63 hSigBd hFinalEq (Nat.le_refl _)
          (fun p hp => hCall3 (bufPtr, (SignedPreKeyRecordStructure.encode rec).length, p.1, p.2) hp)
          hCall4 hFramePos hPackPos)

/-- Length calculation tail (`blk 8`..`blk 13`: `signature` + `timestamp` + overflow check) -> `spk_blk16`. -/
private theorem spk_blk8
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {γ : GName}
    {prog : MidProg} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {sretPtr recPtr pkPtr skPtr sigPtr : BitVec 64} {dqRec : Dfrac}
    {rec : SignedPreKeyRecordStructure}
    {gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remP1 remS1 : Nat}
    {frame : SepProp}
    (hFns1 : prog.fns 1 = none)
    (hFns2 : prog.fns 2 = none)
    (hFns3 : prog.fns 3 = none)
    (hFns4 : prog.fns 4 = none)
    (hAb0 : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hOutLe : (SignedPreKeyRecordStructure.encode rec).length ≤ 2 ^ 30)
    (hPk63 : rec.publicKey.length < 2 ^ 63)
    (hPkBd : pkPtr.toNat + rec.publicKey.length ≤ 2 ^ 64)
    (hSk63 : rec.privateKey.length < 2 ^ 63)
    (hSkBd : skPtr.toNat + rec.privateKey.length ≤ 2 ^ 64)
    (hSig63 : rec.signature.length < 2 ^ 63)
    (hSigBd : sigPtr.toNat + rec.signature.length ≤ 2 ^ 64)
    (hHeapP0 : remPhys - spkEncodeToVecPoolPhys rec ≤ remPhys)
    (hHeapS0 : remSlots6400 - spkEncodeToVecPoolSlots6400 rec ≤ remSlots6400)
    (hHeapP1 : remPhys - spkEncodeToVecPoolPhys rec ≤ remP1)
    (hHeapS1 : remSlots6400 - spkEncodeToVecPoolSlots6400 rec ≤ remS1)
    (hCall1 : ext.calls 1 2 (mkV4GprSpec 2 0 0
      (fun xs => match xs with | [] => emp | _ => ⌜False⌝)
      (fun _ _ => emp)))
    (hCall2 : ext.calls 2 3 (mkV4GprSpec 3 2 1
      (fun xs => match xs with
        | [x0, x1] =>
          ⌜x0 = BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length ∧
            x1 = 1#64 ∧ 1 ≤ (SignedPreKeyRecordStructure.encode rec).length⌝ ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        | _ => ⌜False⌝)
      (fun _ rets => match rets with
        | [r0] =>
          ⌜r0 ≠ 0#64 ∧ r0.toNat + (SignedPreKeyRecordStructure.encode rec).length ≤ 2 ^ 64⌝ ∗
          ptsToUninit r0 (SignedPreKeyRecordStructure.encode rec).length ∗
          MallocngBlock γ r0 (SignedPreKeyRecordStructure.encode rec).length ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP1 remS1
        | _ => ⌜False⌝)))
    (hCall3 : ∀ (p : BitVec 64 × Nat × BitVec 64 × List (BitVec 8)),
      p.2.2.1.toNat < 2 ^ 63 →
      ext.calls 3 4 (mkV4GprSpec 4 2 0
        (fun xs => match xs with
          | [x0, x1] =>
            ⌜x0 = p.2.2.1 ∧ x1 = ab 0 + 8#64 ∧
              p.2.2.2.length + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint p.2.2.1).length ≤ p.2.1⌝ ∗
            SpqrByteVecCapOwn (ab 0 + 8#64) p.1 p.2.1 p.2.2.2
          | _ => ⌜False⌝)
        (fun _ _ =>
          emp ∗ SpqrByteVecCapOwn (ab 0 + 8#64) p.1 p.2.1
            (p.2.2.2 ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint p.2.2.1))))
    (hCall4 : ∀ (bs : List (BitVec 8)),
      ext.calls 4 5 (mkV4GprSpec 5 3 1
        (fun xs => match xs with
          | [x0, x1, x2] =>
            ⌜x2 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64 ∧
              x0.toNat + bs.length ≤ 2 ^ 64 ∧ x1.toNat + bs.length ≤ 2 ^ 64⌝ ∗
            ptsToUninit x0 bs.length ∗ ptsTo x1 dqRec bs
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [x0, x1, _] => ptsTo x0 .full bs ∗ ptsTo x1 dqRec bs
          | _ => ⌜False⌝)))
    (hRecPack :
      (ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
       (if rec.publicKey.length = 0 then emp else ptsTo pkPtr dqRec rec.publicKey) ∗
       ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
       (if rec.privateKey.length = 0 then emp else ptsTo skPtr dqRec rec.privateKey) ∗
       ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
       (if rec.signature.length = 0 then emp else ptsTo sigPtr dqRec rec.signature) ∗
       ptsToU64 (recPtr + 64#64) dqRec (BitVec.ofNat 64 rec.signature.length) ∗
       ptsToU64 (recPtr + 72#64) dqRec rec.timestamp ∗
       frame) ⊢ SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec) :
    let post : List Val → SepProp := fun rets =>
      |==>
        (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenSpkEncToVec_l2.allocas ab ∗
          matchGprList 0 rets fun _ =>
            RustVecU8Own (MallocngBlock γ) sretPtr .full (SignedPreKeyRecordStructure.encode rec) ∗
            SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
              (remPhys - spkEncodeToVecPoolPhys rec)
              (remSlots6400 - spkEncodeToVecPoolSlots6400 rec))
    (ptsToUninit (ab 0) 8 ∗
     ptsToUninit (ab 0 + 8#64) 16 ∗
     ptsToUninit (ab 0 + 24#64) 8 ∗
     ptsToUninit sretPtr 16 ∗
     ptsToUninit (sretPtr + 16#64) 8 ∗
     ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
     (if rec.publicKey.length = 0 then emp else ptsTo pkPtr dqRec rec.publicKey) ∗
     ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
     (if rec.privateKey.length = 0 then emp else ptsTo skPtr dqRec rec.privateKey) ∗
     ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
     (if rec.signature.length = 0 then emp else ptsTo sigPtr dqRec rec.signature) ∗
     ptsToU64 (recPtr + 64#64) dqRec (BitVec.ofNat 64 rec.signature.length) ∗
     ptsToU64 (recPtr + 72#64) dqRec rec.timestamp ∗
     frame ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliKeygenSpkEncToVec_l2 ab post post (fun o _ => onExit o) 8
        [Val.int .w64 recPtr, Val.int .w64 sretPtr, Val.int .w64 recPtr,
         Val.int .w64 (BitVec.zeroExtend 64 rec.id),
         Val.int .w64 (BitVec.ofNat 64 (u32VarintFieldEncodedLen rec.id +
           bytesFieldEncodedLen rec.publicKey + bytesFieldEncodedLen rec.privateKey)),
         Val.int .w64 (BitVec.ofNat 64 rec.publicKey.length),
         Val.int .w64 (BitVec.ofNat 64 rec.privateKey.length)] := by
  intro post
  have hLenTot := spk_encode_len rec
  let acc3 := u32VarintFieldEncodedLen rec.id + bytesFieldEncodedLen rec.publicKey +
    bytesFieldEncodedLen rec.privateKey
  let acc4 := acc3 + bytesFieldEncodedLen rec.signature
  have hRecPack16 :
      (ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
       (if rec.publicKey.length = 0 then emp else ptsTo pkPtr dqRec rec.publicKey) ∗
       ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
       (if rec.privateKey.length = 0 then emp else ptsTo skPtr dqRec rec.privateKey) ∗
       ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
       (if rec.signature.length = 0 then emp else ptsTo sigPtr dqRec rec.signature) ∗
       (ptsToU64 (recPtr + 64#64) dqRec (BitVec.ofNat 64 rec.signature.length) ∗
        ptsToU64 (recPtr + 72#64) dqRec rec.timestamp ∗ frame)) ⊢
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec :=
    Entails.trans (by sep_perm) hRecPack
  -- Shared continuation at blk 12 (timestamp + overflow + sign-bit check -> spk_blk16)
  have hBlk12 :
      (ptsToUninit (ab 0) 8 ∗
       ptsToUninit (ab 0 + 8#64) 16 ∗
       ptsToUninit (ab 0 + 24#64) 8 ∗
       ptsToUninit sretPtr 16 ∗
       ptsToUninit (sretPtr + 16#64) 8 ∗
       ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
       (if rec.publicKey.length = 0 then emp else ptsTo pkPtr dqRec rec.publicKey) ∗
       ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
       (if rec.privateKey.length = 0 then emp else ptsTo skPtr dqRec rec.privateKey) ∗
       ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
       (if rec.signature.length = 0 then emp else ptsTo sigPtr dqRec rec.signature) ∗
       ptsToU64 (recPtr + 64#64) dqRec (BitVec.ofNat 64 rec.signature.length) ∗
       ptsToU64 (recPtr + 72#64) dqRec rec.timestamp ∗
       frame ∗
       DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
          .erased ext {} cliKeygenSpkEncToVec_l2 ab post post (fun o _ => onExit o) 12
          [Val.int .w64 recPtr, Val.int .w64 sretPtr, Val.int .w64 recPtr,
           Val.int .w64 (BitVec.zeroExtend 64 rec.id),
           Val.int .w64 (BitVec.ofNat 64 acc4),
           Val.int .w64 (BitVec.ofNat 64 rec.publicKey.length),
           Val.int .w64 (BitVec.ofNat 64 rec.privateKey.length),
           Val.int .w64 (BitVec.ofNat 64 rec.signature.length)] := by
    prog_enter
    prog_steps_block
    have hSel : (if (rec.timestamp == 0#64) = true then (0#64 : BitVec 64) else 9#64) =
        BitVec.ofNat 64 (if rec.timestamp = 0#64 then 0 else 9) := by
      by_cases h : rec.timestamp = 0#64 <;> simp [h]
    rw [hSel]
    rw [v5_evalOvf_addU_ofNat (by dsimp only [acc4, acc3]; omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hSum12 : BitVec.ofNat 64 (if rec.timestamp = 0#64 then 0 else 9) + BitVec.ofNat 64 acc4 =
        BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length := by
      rw [ofNat_add_comm_eq, hLenTot]
    rw [hSum12]
    prog_enter
    prog_steps_block
    have hSign0 : (BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length &&& 0x8000000000000000#64) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hMask : ∀ j : Fin 64, (0x8000000000000000#64 : BitVec 64).getLsbD j.val = decide (j.val = 63) := by decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hMask ⟨i, hi⟩]
      by_cases h63 : i = 63
      · subst h63
        simp only [BitVec.getLsbD_ofNat, show (63 : Nat) < 64 by decide, decide_true, Bool.true_and,
          Bool.and_true]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.div_eq_of_lt (by omega : (SignedPreKeyRecordStructure.encode rec).length < 2 ^ 63)]
        rfl
      · simp [h63]
    prog_branch_true
    refine Entails.trans (by sep_perm)
      (spk_blk16 hFns1 hFns2 hFns3 hFns4 hAb0 hsret hOutLe hPk63 hPkBd hSk63 hSkBd hSig63 hSigBd
        hHeapP0 hHeapS0 hHeapP1 hHeapS1 hCall1 hCall2 hCall3 hCall4 hRecPack16)
  -- Step blk 8 -> blk 11 (sig == 0) or blk 9 (sig != 0) -> hBlk12
  prog_enter
  prog_steps_block
  by_cases hSig0 : rec.signature.length = 0
  · have hSigNil : rec.signature = [] := List.eq_nil_of_length_eq_zero hSig0
    have hL4 : bytesFieldEncodedLen rec.signature = 0 := by rw [hSigNil]; rfl
    have hCmpT : (BitVec.ofNat 64 rec.signature.length == 0#64) = true := by simp [hSig0]
    prog_branch_true
    prog_enter
    prog_steps_block
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        v5_evalOvf_addU_ofNat (a := 0) (b := acc3) (by dsimp only [acc3]; omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hAdd11 : BitVec.ofNat 64 acc3 = BitVec.ofNat 64 acc4 := by
      dsimp only [acc4]; rw [hL4, Nat.add_zero]
    rw [hAdd11]
    exact hBlk12
  · have hCmpF : (BitVec.ofNat 64 rec.signature.length == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; exact hSig0 this
    prog_branch_false
    prog_enter
    prog_steps_block
    rw [v5_bytes_field_nonzero hCmpF,
        v5_evalOvf_addU_ofNat (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ofNat_add_comm_eq]
    exact hBlk12

/-- Pooled `<SignedPreKeyRecordStructure as prost::Message>::encode_to_vec` (`C001`) atom contract (`C08`). -/
theorem cli_spk_encode_to_vec_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hvarint : ∀ val vecPtr bufPtr cap bs, val.toNat < 2 ^ 63 →
      AbiCallOk onExit (pl.atomAddr cliEncodeVarintAtom.id) ctx
        (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs))
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliSpkEncodeToVecAtom.id) ctx
      (cliSpkEncodeToVecDeserSpec γ pl sretPtr recPtr dqRec rec
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  by_cases hOk :
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      (SignedPreKeyRecordStructure.encode rec).length ≤ 2 ^ 30 ∧
      spkEncodeToVecPoolPhys rec ≤ remPhys ∧
      spkEncodeToVecPoolSlots6400 rec ≤ remSlots6400
  · obtain ⟨hsret, hOutLe, hPhys, hSlots⟩ := hOk
    let outLen := (SignedPreKeyRecordStructure.encode rec).length
    obtain ⟨remP1, hremP1⟩ : ∃ x, x = remPhys - poolAllocPhys outLen := ⟨_, rfl⟩
    obtain ⟨remS1, hremS1⟩ : ∃ x, x = remSlots6400 - poolAllocSlots6400 outLen := ⟨_, rfl⟩
    have hPhysOut : poolAllocPhys outLen ≤ remPhys := by
      dsimp only [outLen]; dsimp only [spkEncodeToVecPoolPhys] at hPhys; omega
    have hSlotsOut : poolAllocSlots6400 outLen ≤ remSlots6400 := by
      dsimp only [outLen]; dsimp only [spkEncodeToVecPoolSlots6400] at hSlots; omega
    have hOut64 : outLen < 2 ^ 64 := by omega
    let symAddr : SymId → BitVec 64
      | 0 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
      | 1 => pl.symAddr rustNoAllocShimSym
      | 2 => pl.symAddr rustAllocSym
      | 3 => pl.atomAddr cliEncodeVarintAtom.id
      | 4 => pl.symAddr "memcpy"
      | 5 => pl.atomAddr { unit := "libsignal_cli", idx := 22 }
      | 6 => match cliKeygenSpkEncToVec_hints.syms with
             | d :: _ => pl.resolveTarget d.target d.addend
             | [] => 0#64
      | 7 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
      | 10 => pl.atomAddr cliSpkEncodeToVecAtom.id
      | _ => 0#64
    let stackOf : SymId → Nat
      | 0 => 0
      | 1 => 0
      | 2 => 4880
      | 3 => 48
      | 4 => 0
      | 5 => 0
      | 7 => 0
      | 10 => cliKeygenSpkEncToVec_hints.frameSize + 4880
      | _ => 0
    -- V4 callee pre/post families
    let shimPre : Unit → List (BitVec 64) → SepProp := fun _ xs => match xs with
      | [] => emp | _ => ⌜False⌝
    let shimPost : Unit → List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ _ => emp
    let allocPre : Unit → List (BitVec 64) → SepProp := fun _ xs => match xs with
      | [x0, x1] =>
        ⌜x0 = BitVec.ofNat 64 outLen ∧ x1 = 1#64 ∧ 1 ≤ outLen⌝ ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
      | _ => ⌜False⌝
    let allocPost : Unit → List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ rets => match rets with
      | [r0] =>
        ⌜r0 ≠ 0#64 ∧ r0.toNat + outLen ≤ 2 ^ 64⌝ ∗
        ptsToUninit r0 outLen ∗ MallocngBlock γ r0 outLen ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP1 remS1
      | _ => ⌜False⌝
    let varPre : (BitVec 64 × BitVec 64 × Nat × BitVec 64 × List (BitVec 8)) →
        List (BitVec 64) → SepProp := fun p xs => match xs with
      | [x0, x1] =>
        ⌜x0 = p.2.2.2.1 ∧ x1 = p.1 ∧
          p.2.2.2.2.length + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint p.2.2.2.1).length ≤ p.2.2.1⌝ ∗
        SpqrByteVecCapOwn p.1 p.2.1 p.2.2.1 p.2.2.2.2
      | _ => ⌜False⌝
    let varPost : (BitVec 64 × BitVec 64 × Nat × BitVec 64 × List (BitVec 8)) →
        List (BitVec 64) → List (BitVec 64) → SepProp := fun p _ _ =>
      emp ∗ SpqrByteVecCapOwn p.1 p.2.1 p.2.2.1
        (p.2.2.2.2 ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint p.2.2.2.1)
    let mcPre : List (BitVec 8) → List (BitVec 64) → SepProp := fun bs xs => match xs with
      | [x0, x1, x2] =>
        ⌜x2 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64 ∧
          x0.toNat + bs.length ≤ 2 ^ 64 ∧ x1.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToUninit x0 bs.length ∗ ptsTo x1 dqRec bs
      | _ => ⌜False⌝
    let mcPost : List (BitVec 8) → List (BitVec 64) → List (BitVec 64) → SepProp := fun bs xs _ => match xs with
      | [x0, x1, _] => ptsTo x0 .full bs ∗ ptsTo x1 dqRec bs
      | _ => ⌜False⌝
    let ext0 : Arm64EnvCtx := Arm64EnvCtx.empty symAddr cliKeygenSpkEncToVec_ccTable
    let ext1 := ext0.withCallFam 1 2 (fun u => mkV4GprSpec 2 0 0 (shimPre u) (shimPost u))
    let ext2 := ext1.withCallFam 2 3 (fun u => mkV4GprSpec 3 2 1 (allocPre u) (allocPost u))
    let ext3 := ext2.withCallFam 3 4
      (fun (p : { q : BitVec 64 × BitVec 64 × Nat × BitVec 64 × List (BitVec 8) // q.2.2.2.1.toNat < 2 ^ 63 }) =>
        mkV4GprSpec 4 2 0 (varPre p.1) (varPost p.1))
    let ext := ext3.withCallFam 4 5 (fun bs => mkV4GprSpec 5 3 1 (mcPre bs) (mcPost bs))
    have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf :=
      arm64ExtSound_empty symAddr cliKeygenSpkEncToVec_ccTable stackOf
    have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf :=
      arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 1) (ccId := 2) (nArgs := 0) (nRets := 0)
        (abiSpec := fun _ => rustNoAllocShimSpec) (preFn := shimPre) (postFn := shimPost)
        hExt0 (by change cliKeygenSpkEncToVec_ccTable.lookup 2 = _; decide +kernel) (fun _ => Nat.le_refl _)
        (fun _ _ => by dsimp only [shimPre, rustNoAllocShimSpec]; exact Entails.rfl)
        (fun _ _ _ => by dsimp only [shimPost, rustNoAllocShimSpec]; exact Entails.rfl)
        (fun _ => rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt)
    have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf :=
      arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 3) (nArgs := 2) (nRets := 1)
        (abiSpec := fun _ => rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor outLen remPhys remSlots6400)
        (preFn := allocPre) (postFn := allocPost)
        hExt1 (by change cliKeygenSpkEncToVec_ccTable.lookup 3 = _; decide +kernel) (fun _ => Nat.le_refl _)
        (fun _ rb => by
          dsimp only [allocPre, rdlAllocDeserReqSpec, aapcs64GprVals]
          apply AtomSep.pure_sepConj_elim_left; intro ⟨hx0, hx1, hPos⟩
          have hx0Nat : rb.x0.toNat = outLen := by rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOut64]
          have hx1Nat : rb.x1.toNat = 1 := by rw [hx1]; rfl
          exact pure_sepConj_intro_left
            ⟨hx0Nat, hPos, hOutLe, by omega, by omega, hPhysOut, hSlotsOut⟩ Entails.rfl)
        (fun _ _ rb' => by
          dsimp only [allocPost, rdlAllocDeserReqSpec, aapcs64GprVals]
          apply AtomSep.pure_sepConj_elim_left; intro ⟨hne, _, _, hbd⟩
          rw [hremP1, hremS1]
          exact pure_sepConj_intro_left ⟨hne, hbd⟩ Entails.rfl)
        (fun _ => pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor outLen remPhys remSlots6400)
    have hExt3 : Arm64ExtSound onExit ctx ext3 stackOf :=
      arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 3) (ccId := 4) (nArgs := 2) (nRets := 0)
        (abiSpec := fun (p : { q : BitVec 64 × BitVec 64 × Nat × BitVec 64 × List (BitVec 8) // q.2.2.2.1.toNat < 2 ^ 63 }) =>
          prostEncodeVarintCapSpec p.1.2.2.2.1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.2)
        (preFn := fun p => varPre p.1) (postFn := fun p => varPost p.1)
        hExt2 (by change cliKeygenSpkEncToVec_ccTable.lookup 4 = _; decide +kernel) (fun _ => Nat.le_refl _)
        (fun p rb => by
          dsimp only [varPre, prostEncodeVarintCapSpec, aapcs64GprVals]
          apply AtomSep.pure_sepConj_elim_left; intro ⟨hx0, hx1, hfit⟩
          exact pure_sepConj_intro_left ⟨hx0, hx1, hfit⟩ Entails.rfl)
        (fun p _ _ => by dsimp only [varPost, prostEncodeVarintCapSpec]; rw [AtomSep.emp_sepConj]; exact Entails.rfl)
        (fun p => hvarint p.1.2.2.2.1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.2 p.2)
    have hExt : Arm64ExtSound onExit ctx ext stackOf :=
      arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 4) (ccId := 5) (nArgs := 3) (nRets := 1)
        (abiSpec := fun bs => memcpyUninitSpec dqRec bs)
        (preFn := mcPre) (postFn := mcPost)
        hExt3 (by change cliKeygenSpkEncToVec_ccTable.lookup 5 = _; decide +kernel) (fun _ => Nat.le_refl _)
        (fun bs rb => by
          dsimp only [mcPre, memcpyUninitSpec, aapcs64GprVals]
          apply AtomSep.pure_sepConj_elim_left; intro ⟨hx2, hBs64, hdst, hsrc⟩
          have hx2Nat : rb.x2.toNat = bs.length := by rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBs64]
          rw [hx2Nat]
          exact pure_sepConj_intro_left ⟨rfl, hdst, hsrc⟩ Entails.rfl)
        (fun bs rb rb' => by
          dsimp only [mcPost, memcpyUninitSpec, aapcs64GprVals]
          refine Entails.trans (by sep_perm :
            _ ⊢ ⌜rb'.x0 = rb.x0⌝ ∗ (ptsTo rb.x0 .full bs ∗ ptsTo rb.x1 dqRec bs))
            (AtomSep.pure_sepConj_elim_left fun _ => Entails.rfl))
        (fun bs => ctx_memcpy_uninit_ok dqRec bs hplR hrt)
    have hCode : ctx ⊢ CodeAtomLoaded cliSpkEncodeToVecAtom pl :=
      Entails.trans hctxK (by unfold CliKeygenLoadedCtx; sep_cancel)
    have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliSpkEncodeToVecAtom pl :=
      Entails.trans (by sep_cancel : ctx ⊢ emp)
        (atomVeneersLoaded_of_noVeneers (hplK.no_veneers _))
    let abPred := FrameChunksAbLayout cliKeygenSpkEncToVec_hints.frameSize cliKeygenSpkEncToVec_hints.chunks
    let prog : MidProg := MidProg.add MidProg.empty 10
      { fn := cliKeygenSpkEncToVec_l2, cc := 0, abPred := abPred }
    have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
      (arm64ProgLinked_empty hExt).add
        (by change cliKeygenSpkEncToVec_ccTable.lookup 0 = _; decide +kernel) fun envCtx hSa _ _ hCalls =>
        cliKeygenSpkEncToVec_lowerSoundWith onExit pl ctx envCtx 4880
          (fun d => stackOf d.sym) hCode hVen
          (by
            intro d hd
            simp only [cliKeygenSpkEncToVec_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
          (by
            intro desc calleeCc sigSpec spec hmem hcc hsig hcall
            simp only [cliKeygenSpkEncToVec_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 0 1 calleeCc sigSpec spec hcc hsig hcall⟩
            · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 1 2 calleeCc sigSpec spec hcc hsig hcall⟩
            · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 2 3 calleeCc sigSpec spec hcc hsig hcall⟩
            · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_atom_zero]; exact hCalls 3 4 calleeCc sigSpec spec hcc hsig hcall⟩
            · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 4 5 calleeCc sigSpec spec hcc hsig hcall⟩
            · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_atom_zero]; exact hCalls 5 6 calleeCc sigSpec spec hcc hsig hcall⟩
            · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 7 1 calleeCc sigSpec spec hcc hsig hcall⟩)
          (by
            intro desc hmem
            simp only [cliKeygenSpkEncToVec_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl
            rw [hSa]
            dsimp only [ext, ext3, ext2, ext1, ext0, Arm64EnvCtx.withCallFam,
              Arm64EnvCtx.empty, symAddr, cliKeygenSpkEncToVec_hints]
            rfl)
    let preFn : List (BitVec 64) → SepProp := fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = sretPtr ∧ x1 = recPtr⌝ ∗
        ptsToUninit sretPtr 24 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
      | _ => ⌜False⌝
    let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
      RustVecU8Own (MallocngBlock γ) sretPtr .full (SignedPreKeyRecordStructure.encode rec) ∗
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - spkEncodeToVecPoolPhys rec)
        (remSlots6400 - spkEncodeToVecPoolSlots6400 rec)
    exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 2) (nRets := 0)
      hLinked (by change cliKeygenSpkEncToVec_ccTable.lookup 0 = _; decide +kernel)
      (by change cliKeygenSpkEncToVec_hints.frameSize + 4880 ≤ 192 + 4960; decide +kernel)
      preFn postFn
      (by
        intro rb
        dsimp only [cliSpkEncodeToVecDeserSpec, preFn, aapcs64GprVals]
        apply AtomSep.pure_sepConj_elim_left; intro ⟨h0, h1, _, _, _, _⟩
        exact pure_sepConj_intro_left ⟨h0, h1⟩ Entails.rfl)
      (by intro _ _; exact Entails.rfl)
      (by
        intro xs hLen
        match xs, hLen with
        | [x0, x1], _ =>
          dsimp only [preFn, postFn]
          refine pull_pure_2 fun ⟨hx0, hx1⟩ => ?_
          subst x0 x1
          -- Split sretPtr 24 B into [16, 8]
          rw [show ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) from
            AtomSep.ptsToUninit_add (addr := sretPtr) (m := 16) (n := 8) (by decide)]
          -- Unpack SignedPreKeyRecordStructureOwn and its 3 Vec headers
          refine Entails.trans (by sep_perm :
            _ ⊢ SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗ _) ?_
          unfold SignedPreKeyRecordStructureOwn
          refine pull_exists_l fun pad4 => ?_
          rw [sepConj_assoc]; apply AtomSep.pure_sepConj_elim_left; intro ⟨hRecBd, hPad4⟩
          refine Entails.trans (by sep_perm :
            _ ⊢ RustVecU8Own (MallocngBlock γ) recPtr dqRec rec.publicKey ∗ _) ?_
          refine Entails.trans (sepConj_mono (by unfold RustVecU8Own; exact Entails.rfl) Entails.rfl) ?_
          refine pull_exists_l fun pkCap => pull_exists_l fun pkPtr => ?_
          rw [sepConj_assoc]; apply AtomSep.pure_sepConj_elim_left
          intro ⟨hPk24, hPkLe, hPk63, hPkNe, hPkBdCap⟩
          refine Entails.trans (by sep_perm :
            _ ⊢ RustVecU8Own (MallocngBlock γ) (recPtr + 24#64) dqRec rec.privateKey ∗ _) ?_
          refine Entails.trans (sepConj_mono (by unfold RustVecU8Own; exact Entails.rfl) Entails.rfl) ?_
          refine pull_exists_l fun skCap => pull_exists_l fun skPtr => ?_
          rw [sepConj_assoc]; apply AtomSep.pure_sepConj_elim_left
          intro ⟨hSk24, hSkLe, hSk63, hSkNe, hSkBdCap⟩
          refine Entails.trans (by sep_perm :
            _ ⊢ RustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec rec.signature ∗ _) ?_
          refine Entails.trans (sepConj_mono (by unfold RustVecU8Own; exact Entails.rfl) Entails.rfl) ?_
          refine pull_exists_l fun sigCap => pull_exists_l fun sigPtr => ?_
          rw [sepConj_assoc]; apply AtomSep.pure_sepConj_elim_left
          intro ⟨hSig24, hSigLe, hSig63, hSigNe, hSigBdCap⟩
          -- Normalize recPtr offsets (+24+8 = +32, +24+16 = +40, +48+8 = +56, +48+16 = +64)
          have r32 : recPtr + 24#64 + 8#64 = recPtr + 32#64 := by bv_omega
          have r40 : recPtr + 24#64 + 16#64 = recPtr + 40#64 := by bv_omega
          have r56 : recPtr + 48#64 + 8#64 = recPtr + 56#64 := by bv_omega
          have r64 : recPtr + 48#64 + 16#64 = recPtr + 64#64 := by bv_omega
          rw [r32, r40, r56, r64]
          -- Split each Vec tail into (if len = 0 then emp else ptsTo ptr dq v) ∗ restTail
          have hSplitTail : ∀ (p : BitVec 64) (cap : Nat) (v : List (BitVec 8)), v.length ≤ cap →
              (if cap = 0 then emp else ptsTo p dqRec v ∗
                (if dqRec = .full then ptsToUninit (p + BitVec.ofNat 64 v.length) (cap - v.length) ∗ MallocngBlock γ p cap else emp)) =
              ((if v.length = 0 then emp else ptsTo p dqRec v) ∗
               (if cap = 0 then emp else (if dqRec = .full then ptsToUninit (p + BitVec.ofNat 64 v.length) (cap - v.length) ∗ MallocngBlock γ p cap else emp))) := by
            intro p cap v hle
            by_cases hc : cap = 0
            · have hv : v.length = 0 := by omega
              simp [hc, hv]
            · by_cases hv : v.length = 0
              · have hnil : v = [] := List.eq_nil_of_length_eq_zero hv
                simp [hc, hnil, AtomSep.ptsTo_nil, AtomSep.emp_sepConj]
              · simp [hc, hv]
          rw [hSplitTail pkPtr pkCap rec.publicKey hPkLe,
              hSplitTail skPtr skCap rec.privateKey hSkLe,
              hSplitTail sigPtr sigCap rec.signature hSigLe]
          let pkRest := if pkCap = 0 then emp else
            if dqRec = .full then ptsToUninit (pkPtr + BitVec.ofNat 64 rec.publicKey.length) (pkCap - rec.publicKey.length) ∗ MallocngBlock γ pkPtr pkCap else emp
          let skRest := if skCap = 0 then emp else
            if dqRec = .full then ptsToUninit (skPtr + BitVec.ofNat 64 rec.privateKey.length) (skCap - rec.privateKey.length) ∗ MallocngBlock γ skPtr skCap else emp
          let sigRest := if sigCap = 0 then emp else
            if dqRec = .full then ptsToUninit (sigPtr + BitVec.ofNat 64 rec.signature.length) (sigCap - rec.signature.length) ∗ MallocngBlock γ sigPtr sigCap else emp
          let recRest : SepProp :=
            ptsToU64 recPtr dqRec (BitVec.ofNat 64 pkCap) ∗
            ptsToU64 (recPtr + 16#64) dqRec (BitVec.ofNat 64 rec.publicKey.length) ∗
            pkRest ∗
            ptsToU64 (recPtr + 24#64) dqRec (BitVec.ofNat 64 skCap) ∗
            ptsToU64 (recPtr + 40#64) dqRec (BitVec.ofNat 64 rec.privateKey.length) ∗
            skRest ∗
            ptsToU64 (recPtr + 48#64) dqRec (BitVec.ofNat 64 sigCap) ∗
            sigRest ∗
            ptsToU32 (recPtr + 80#64) dqRec rec.id ∗
            ptsTo (recPtr + 84#64) dqRec pad4
          have hRecPack :
              (ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
               (if rec.publicKey.length = 0 then emp else ptsTo pkPtr dqRec rec.publicKey) ∗
               ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
               (if rec.privateKey.length = 0 then emp else ptsTo skPtr dqRec rec.privateKey) ∗
               ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
               (if rec.signature.length = 0 then emp else ptsTo sigPtr dqRec rec.signature) ∗
               ptsToU64 (recPtr + 64#64) dqRec (BitVec.ofNat 64 rec.signature.length) ∗
               ptsToU64 (recPtr + 72#64) dqRec rec.timestamp ∗
               recRest) ⊢ SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec := by
            have hPkOwn :
                (ptsToU64 recPtr dqRec (BitVec.ofNat 64 pkCap) ∗
                 ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
                 ptsToU64 (recPtr + 16#64) dqRec (BitVec.ofNat 64 rec.publicKey.length) ∗
                 (if rec.publicKey.length = 0 then emp else ptsTo pkPtr dqRec rec.publicKey) ∗ pkRest) ⊢
                  RustVecU8Own (MallocngBlock γ) recPtr dqRec rec.publicKey := by
              unfold RustVecU8Own
              refine Entails.trans ?_ (sepExists_intro _ pkCap)
              refine Entails.trans ?_ (sepExists_intro _ pkPtr)
              refine pure_sepConj_intro_left ⟨hPk24, hPkLe, hPk63, hPkNe, hPkBdCap⟩ ?_
              rw [hSplitTail pkPtr pkCap rec.publicKey hPkLe]; dsimp only [pkRest]; sep_perm
            have hSkOwn :
                (ptsToU64 (recPtr + 24#64) dqRec (BitVec.ofNat 64 skCap) ∗
                 ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
                 ptsToU64 (recPtr + 40#64) dqRec (BitVec.ofNat 64 rec.privateKey.length) ∗
                 (if rec.privateKey.length = 0 then emp else ptsTo skPtr dqRec rec.privateKey) ∗ skRest) ⊢
                  RustVecU8Own (MallocngBlock γ) (recPtr + 24#64) dqRec rec.privateKey := by
              unfold RustVecU8Own
              refine Entails.trans ?_ (sepExists_intro _ skCap)
              refine Entails.trans ?_ (sepExists_intro _ skPtr)
              refine pure_sepConj_intro_left ⟨hSk24, hSkLe, hSk63, hSkNe, hSkBdCap⟩ ?_
              rw [r32, r40, hSplitTail skPtr skCap rec.privateKey hSkLe]; dsimp only [skRest]; sep_perm
            have hSigOwn :
                (ptsToU64 (recPtr + 48#64) dqRec (BitVec.ofNat 64 sigCap) ∗
                 ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
                 ptsToU64 (recPtr + 64#64) dqRec (BitVec.ofNat 64 rec.signature.length) ∗
                 (if rec.signature.length = 0 then emp else ptsTo sigPtr dqRec rec.signature) ∗ sigRest) ⊢
                  RustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec rec.signature := by
              unfold RustVecU8Own
              refine Entails.trans ?_ (sepExists_intro _ sigCap)
              refine Entails.trans ?_ (sepExists_intro _ sigPtr)
              refine pure_sepConj_intro_left ⟨hSig24, hSigLe, hSig63, hSigNe, hSigBdCap⟩ ?_
              rw [r56, r64, hSplitTail sigPtr sigCap rec.signature hSigLe]; dsimp only [sigRest]; sep_perm
            unfold SignedPreKeyRecordStructureOwn
            refine Entails.trans ?_ (sepExists_intro _ pad4)
            refine pure_sepConj_intro_left ⟨hRecBd, hPad4⟩ ?_
            dsimp only [recRest]
            refine Entails.trans (by sep_perm)
              (sepConj_mono hPkOwn (sepConj_mono hSkOwn (sepConj_mono hSigOwn Entails.rfl)))
          prog_inline; intro ab hAb
          prog_alloca_split (ab 0) into [8, 16, 8]
          refine pull_pure_2 fun hAb0 => ?_
          have hAb0' : (ab 0).toNat + 32 ≤ 2 ^ 64 := hAb0
          have hCall1 : ext.calls 1 2 (mkV4GprSpec 2 0 0 (shimPre ()) (shimPost ())) :=
            Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
              (Arm64EnvCtx.withCallFam_self ext0 1 2 _ ())))
          have hCall2 : ext.calls 2 3 (mkV4GprSpec 3 2 1 (allocPre ()) (allocPost ())) :=
            Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
              (Arm64EnvCtx.withCallFam_self ext1 2 3 _ ()))
          have hCall3 : ∀ (p : BitVec 64 × Nat × BitVec 64 × List (BitVec 8)),
              p.2.2.1.toNat < 2 ^ 63 →
              ext.calls 3 4 (mkV4GprSpec 4 2 0
                (fun xs => match xs with
                  | [x0, x1] =>
                    ⌜x0 = p.2.2.1 ∧ x1 = ab 0 + 8#64 ∧
                      p.2.2.2.length + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint p.2.2.1).length ≤ p.2.1⌝ ∗
                    SpqrByteVecCapOwn (ab 0 + 8#64) p.1 p.2.1 p.2.2.2
                  | _ => ⌜False⌝)
                (fun _ _ =>
                  emp ∗ SpqrByteVecCapOwn (ab 0 + 8#64) p.1 p.2.1
                    (p.2.2.2 ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint p.2.2.1))) :=
            fun p hp =>
              Arm64EnvCtx.withCallFam_prev
                (Arm64EnvCtx.withCallFam_self ext2 3 4 _
                  (Subtype.mk (ab 0 + 8#64, p.1, p.2.1, p.2.2.1, p.2.2.2) hp))
          have hCall4 : ∀ bs, ext.calls 4 5 (mkV4GprSpec 5 3 1 (mcPre bs) (mcPost bs)) := fun bs =>
            Arm64EnvCtx.withCallFam_self ext3 4 5 _ bs
          have hLenTot := spk_encode_len rec
          let l1 := u32VarintFieldEncodedLen rec.id
          let l2 := bytesFieldEncodedLen rec.publicKey
          let l3 := bytesFieldEncodedLen rec.privateKey
          -- Local join continuations for blk 3, blk 7, blk 2, blk 6 -> spk_blk8
          let post : List Val → SepProp := fun rets =>
            |==>
              (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenSpkEncToVec_l2.allocas ab ∗
                matchGprList 0 rets fun _ =>
                  RustVecU8Own (MallocngBlock γ) sretPtr .full (SignedPreKeyRecordStructure.encode rec) ∗
                  SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
                  DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
                    (remPhys - spkEncodeToVecPoolPhys rec)
                    (remSlots6400 - spkEncodeToVecPoolSlots6400 rec))
          have hToBlk8 :=
            spk_blk8 (onExit := onExit) (prog := prog) (ext := ext) (ab := ab)
              (hFns1 := rfl) (hFns2 := rfl) (hFns3 := rfl) (hFns4 := rfl)
              hAb0' hsret hOutLe (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)
              (by dsimp only [spkEncodeToVecPoolPhys, outLen] at hPhys hremP1 ⊢; omega)
              (by dsimp only [spkEncodeToVecPoolSlots6400, outLen] at hSlots hremS1 ⊢; omega)
              hCall1 hCall2 hCall3 hCall4 hRecPack
          have hBlk7 : rec.privateKey.length = 0 →
              (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 16 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
               ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
               ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
               (if rec.publicKey.length = 0 then emp else ptsTo pkPtr dqRec rec.publicKey) ∗
               ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
               (if rec.privateKey.length = 0 then emp else ptsTo skPtr dqRec rec.privateKey) ∗
               ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
               (if rec.signature.length = 0 then emp else ptsTo sigPtr dqRec rec.signature) ∗
               ptsToU64 (recPtr + 64#64) dqRec (BitVec.ofNat 64 rec.signature.length) ∗
               ptsToU64 (recPtr + 72#64) dqRec rec.timestamp ∗
               recRest ∗
               DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ⊢
                wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
                  .erased ext {} cliKeygenSpkEncToVec_l2 ab post post (fun o _ => onExit o) 7
                  [Val.int .w64 recPtr, Val.int .w64 sretPtr, Val.int .w64 recPtr,
                   Val.int .w64 (BitVec.zeroExtend 64 rec.id),
                   Val.int .w64 (BitVec.ofNat 64 (l1 + l2)),
                   Val.int .w64 (BitVec.ofNat 64 rec.publicKey.length),
                   Val.int .w64 (BitVec.ofNat 64 rec.privateKey.length)] := by
            intro hSk0
            have hL3 : l3 = 0 := by dsimp only [l3]; rw [List.eq_nil_of_length_eq_zero hSk0]; rfl
            prog_enter
            prog_steps_block
            rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
                v5_evalOvf_addU_ofNat (a := 0) (b := l1 + l2) (by dsimp only [l1, l2]; omega)]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show l1 + l2 = l1 + l2 + l3 by omega]
            exact hToBlk8
          have hBlk3 : (BitVec.ofNat 64 rec.privateKey.length == 0#64) = false →
              (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 16 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
               ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
               ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
               (if rec.publicKey.length = 0 then emp else ptsTo pkPtr dqRec rec.publicKey) ∗
               ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
               (if rec.privateKey.length = 0 then emp else ptsTo skPtr dqRec rec.privateKey) ∗
               ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
               (if rec.signature.length = 0 then emp else ptsTo sigPtr dqRec rec.signature) ∗
               ptsToU64 (recPtr + 64#64) dqRec (BitVec.ofNat 64 rec.signature.length) ∗
               ptsToU64 (recPtr + 72#64) dqRec rec.timestamp ∗
               recRest ∗
               DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ⊢
                wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
                  .erased ext {} cliKeygenSpkEncToVec_l2 ab post post (fun o _ => onExit o) 3
                  [Val.int .w64 recPtr, Val.int .w64 sretPtr, Val.int .w64 recPtr,
                   Val.int .w64 (BitVec.zeroExtend 64 rec.id),
                   Val.int .w64 (BitVec.ofNat 64 (l1 + l2)),
                   Val.int .w64 (BitVec.ofNat 64 rec.publicKey.length),
                   Val.int .w64 (BitVec.ofNat 64 rec.privateKey.length)] := by
            intro hSkNz
            prog_enter
            prog_steps_block
            rw [v5_bytes_field_nonzero hSkNz,
                v5_evalOvf_addU_ofNat (by dsimp only [l1, l2, l3]; omega)]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ofNat_add_comm_eq]
            exact hToBlk8
          have hBlk6 : rec.publicKey.length = 0 →
              (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 16 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
               ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
               ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
               (if rec.publicKey.length = 0 then emp else ptsTo pkPtr dqRec rec.publicKey) ∗
               ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
               (if rec.privateKey.length = 0 then emp else ptsTo skPtr dqRec rec.privateKey) ∗
               ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
               (if rec.signature.length = 0 then emp else ptsTo sigPtr dqRec rec.signature) ∗
               ptsToU64 (recPtr + 64#64) dqRec (BitVec.ofNat 64 rec.signature.length) ∗
               ptsToU64 (recPtr + 72#64) dqRec rec.timestamp ∗
               recRest ∗
               DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ⊢
                wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
                  .erased ext {} cliKeygenSpkEncToVec_l2 ab post post (fun o _ => onExit o) 6
                  [Val.int .w64 recPtr, Val.int .w64 sretPtr, Val.int .w64 recPtr,
                   Val.int .w64 (BitVec.zeroExtend 64 rec.id),
                   Val.int .w64 (BitVec.ofNat 64 l1),
                   Val.int .w64 (BitVec.ofNat 64 rec.publicKey.length)] := by
            intro hPk0
            have hL2 : l2 = 0 := by dsimp only [l2]; rw [List.eq_nil_of_length_eq_zero hPk0]; rfl
            prog_enter
            dsimp only [recRest]
            prog_steps_block
            rw [show l1 = l1 + l2 by omega]
            by_cases hSk0 : rec.privateKey.length = 0
            · have hNeF : (BitVec.ofNat 64 rec.privateKey.length != 0#64) = false := by simp [hSk0]
              prog_branch_false
              refine Entails.trans (by dsimp only [recRest]; sep_perm) (hBlk7 hSk0)
            · have hEqF : (BitVec.ofNat 64 rec.privateKey.length == 0#64) = false := by
                simp only [beq_eq_false_iff_ne]
                intro h; have := congrArg BitVec.toNat h
                simp only [BitVec.toNat_ofNat] at this
                rw [Nat.mod_eq_of_lt (by omega)] at this; exact hSk0 this
              have hNeT : (BitVec.ofNat 64 rec.privateKey.length != 0#64) = true := by
                simp only [bne, hEqF, Bool.not_false]
              prog_branch_true
              refine Entails.trans (by dsimp only [recRest]; sep_perm) (hBlk3 hEqF)
          have hBlk2 : (BitVec.ofNat 64 rec.publicKey.length == 0#64) = false →
              (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 16 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
               ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
               ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
               (if rec.publicKey.length = 0 then emp else ptsTo pkPtr dqRec rec.publicKey) ∗
               ptsToU64 (recPtr + 32#64) dqRec skPtr ∗
               (if rec.privateKey.length = 0 then emp else ptsTo skPtr dqRec rec.privateKey) ∗
               ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
               (if rec.signature.length = 0 then emp else ptsTo sigPtr dqRec rec.signature) ∗
               ptsToU64 (recPtr + 64#64) dqRec (BitVec.ofNat 64 rec.signature.length) ∗
               ptsToU64 (recPtr + 72#64) dqRec rec.timestamp ∗
               recRest ∗
               DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ⊢
                wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
                  .erased ext {} cliKeygenSpkEncToVec_l2 ab post post (fun o _ => onExit o) 2
                  [Val.int .w64 recPtr, Val.int .w64 sretPtr, Val.int .w64 recPtr,
                   Val.int .w64 (BitVec.zeroExtend 64 rec.id),
                   Val.int .w64 (BitVec.ofNat 64 l1),
                   Val.int .w64 (BitVec.ofNat 64 rec.publicKey.length)] := by
            intro hPkNz
            prog_enter
            dsimp only [recRest]
            prog_steps_block
            rw [v5_bytes_field_nonzero hPkNz, ofNat_add_comm_eq]
            by_cases hSk0 : rec.privateKey.length = 0
            · have hEqT : (BitVec.ofNat 64 rec.privateKey.length == 0#64) = true := by simp [hSk0]
              prog_branch_true
              refine Entails.trans (by dsimp only [recRest]; sep_perm) (hBlk7 hSk0)
            · have hEqF : (BitVec.ofNat 64 rec.privateKey.length == 0#64) = false := by
                simp only [beq_eq_false_iff_ne]
                intro h; have := congrArg BitVec.toNat h
                simp only [BitVec.toNat_ofNat] at this
                rw [Nat.mod_eq_of_lt (by omega)] at this; exact hSk0 this
              prog_branch_false
              refine Entails.trans (by dsimp only [recRest]; sep_perm) (hBlk3 hEqF)
          -- Entry blk 0: load rec.id at recPtr + 80#64, branch rec.id == 0
          prog_steps_block
          by_cases hId0 : rec.id = 0#32
          · have hEqT : (rec.id == 0#32) = true := by simp [hId0]
            have hL1 : BitVec.ofNat 64 l1 = 0#64 := u32_field_zero_eq hEqT
            prog_branch_true
            prog_enter
            prog_steps_block
            by_cases hPk0 : rec.publicKey.length = 0
            · have hNeF : (BitVec.ofNat 64 rec.publicKey.length != 0#64) = false := by simp [hPk0]
              prog_branch_false
              rw [show Val.int .w64 0#64 = Val.int .w64 (BitVec.ofNat 64 l1) from congrArg (Val.int .w64) hL1.symm]
              refine Entails.trans (by dsimp only [recRest]; sep_perm) (hBlk6 hPk0)
            · have hEqF : (BitVec.ofNat 64 rec.publicKey.length == 0#64) = false := by
                simp only [beq_eq_false_iff_ne]
                intro h; have := congrArg BitVec.toNat h
                simp only [BitVec.toNat_ofNat] at this
                rw [Nat.mod_eq_of_lt (by omega)] at this; exact hPk0 this
              have hNeT : (BitVec.ofNat 64 rec.publicKey.length != 0#64) = true := by
                simp only [bne, hEqF, Bool.not_false]
              prog_branch_true
              rw [show Val.int .w64 0#64 = Val.int .w64 (BitVec.ofNat 64 l1) from congrArg (Val.int .w64) hL1.symm]
              refine Entails.trans (by dsimp only [recRest]; sep_perm) (hBlk2 hEqF)
          · have hEqF : (rec.id == 0#32) = false := by simp [hId0]
            prog_branch_false
            prog_enter
            prog_steps_block
            rw [v5_u32_field_nonzero hEqF]
            by_cases hPk0 : rec.publicKey.length = 0
            · have hPkEqT : (BitVec.ofNat 64 rec.publicKey.length == 0#64) = true := by simp [hPk0]
              prog_branch_true
              refine Entails.trans (by dsimp only [recRest]; sep_perm) (hBlk6 hPk0)
            · have hPkEqF : (BitVec.ofNat 64 rec.publicKey.length == 0#64) = false := by
                simp only [beq_eq_false_iff_ne]
                intro h; have := congrArg BitVec.toNat h
                simp only [BitVec.toNat_ofNat] at this
                rw [Nat.mod_eq_of_lt (by omega)] at this; exact hPk0 this
              prog_branch_false
              refine Entails.trans (by dsimp only [recRest]; sep_perm) (hBlk2 hPkEqF))
  · exact abiCallOk_of_pre_false fun rb => by
      dsimp only [cliSpkEncodeToVecDeserSpec]
      apply AtomSep.pure_sepConj_elim_left; intro ⟨_, _, h1, h2, h3, h4⟩
      exact False.elim (hOk ⟨h1, h2, h3, h4⟩)

/-- Symbol-addressed `C001` contract (`0-sorry` wrapper). -/
theorem cli_spk_encode_to_vec_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hvarint : ∀ val vecPtr bufPtr cap bs, val.toNat < 2 ^ 63 →
      AbiCallOk onExit (pl.atomAddr cliEncodeVarintAtom.id) ctx
        (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs))
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr cliSpkEncodeToVecSym) ctx
      (cliSpkEncodeToVecDeserSpec γ pl sretPtr recPtr dqRec rec
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_spk_encode_to_vec]
  exact cli_spk_encode_to_vec_deser_atom_ok hplR hplK hctxK hrt pool hvarint sretPtr recPtr dqRec rec
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

end LibsignalBinary.Proofs.Cli.KeygenProstSpk
