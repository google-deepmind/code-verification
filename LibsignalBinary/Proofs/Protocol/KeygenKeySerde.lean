/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5Core03Decomp
import GeneratedLean.VDec.ProtoV5Core05Decomp
import GeneratedLean.VDec.ProtoV5Keygen05Decomp
import GeneratedLean.VDec.ProtoV5Keygen06Decomp
import GeneratedLean.VDec.ProtoV5Keygen07Decomp
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a

/-!
# `KeySerde::serialize` (`Xs1`, `Xs2`, `Xs3`, ICF `Xs4`) & Pooled Curve Serializers (`Protocol.KeygenKeySerde`)

Proves pooled `DeserHeap0` contracts for `curve::PublicKey::serialize`,
`curve::PrivateKey::serialize`, `<curve::PublicKey as KeySerde>::serialize` (`Xs1`),
`<curve::PrivateKey as KeySerde>::serialize` (`Xs2`), `<kem::Key<Public> as KeySerde>::serialize`
(`Xs3`), and ICF-aliased `<kem::Key<Secret> as KeySerde>::serialize` (`Xs4`, `0-sorry` alias
directly from `Xs3`), plus `0-sorry` assembly `protocol_keygen_contracts_of_parts` (`C06`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.KeygenKeySerde

open Arm64 (leBytes64 leBytes128 word128OfBytesLE USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac GName Entails AbiCallOk CodeAtomLoaded emp ptsTo ptsToU64
  ptsToUninit ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero sepExists_intro
  sepConj_mono pure_sepConj_intro_left bupd_frame_r)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (FnSpecAt CallSig AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (SymId CallConvId CallConvTable V4CallSpec Val wpOps wpTerm envGetList envGet
  evalOvfPred)
open ProofLib.Core.V5 (MidProg MidFn progArch)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64AtomHints FrameChunksAbLayout arm64V4Arch
  aapcs64Sret aapcs64SretCallSig)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList callConvToCallSig?_aapcs64Sret)
open ProofLib.Arm64.V5 (Arm64ExtCallee Arm64ExtSound Arm64ProgLinked aapcs64GprVals mkV4SretSpec
  arm64ExtSound_empty arm64ExtSound_withCall arm64ExtSound_withCallFam arm64ProgLinked_empty
  abiCallOk_of_wpProgCall_gpr abiCallOk_of_wpProgCall_sret_first arm64WpProgTerm_tailCall_ext_noFrame
  wpProgTerm_tailCall_ext_gpr0_bupd)
open GeneratedLean.VDec.ProtoV5Core03Decomp (protoCore03_ccTable protoCore03_hints protoCore03_l2
  protoCore03_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5Core05Decomp (protoCore05_cc protoCore05_ccTable protoCore05_hints
  protoCore05_l2 protoCore05_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5Keygen05Decomp (protoKeygen05_cc protoKeygen05_ccTable
  protoKeygen05_hints protoKeygen05_l2 protoKeygen05_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5Keygen06Decomp (protoKeygen06_cc protoKeygen06_ccTable
  protoKeygen06_hints protoKeygen06_l2 protoKeygen06_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5Keygen07Decomp (protoKeygen07_cc protoKeygen07_ccTable
  protoKeygen07_hints protoKeygen07_l2 protoKeygen07_lowerSoundWith)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface MallocngPlacement MallocngBlock mkMallocngIfaceGib2
  freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym)
open CryptoGames.LibsignalSession (PublicKey PrivateKey IdentityKey KeyPair djbType)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx
  rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own RustBoxSliceOwn PublicKeyAt
  PrivateKeyAt)
open LibsignalBinary.Proofs.Protocol.CoreCurve (BoxSliceRegsOwn publicKeySerializeSym
  privateKeySerializeSym)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserPoolHeap DeserHeap0 mkDeserPoolIface
  deserPoolHeap_absorb mkDeserPoolIface_ctx mkDeserPoolIface_heap mkDeserPoolIface_block
  mkDeserPoolIface_freeStackNeed)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (rust_alloc_deserHeap0_sym_ok)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (identityKeyPairSerializeSym
  preKeyRecordSerializeSym preKeyRecordNewSym preKeyRecordPublicKeySym curvePubKeySerdeSym
  curvePrivKeySerdeSym kemPubKeySerdeSym kemSecretKeySerdeSym curvePubKeySerdeAtom
  curvePrivKeySerdeAtom kemPubKeySerdeAtom ProtocolKeygenPlacement ProtocolKeygenLoadedCtx
  identityKeyPairSerializeDeserSpec preKeyRecordSerializeDeserSpec preKeyRecordNewDeserSpec
  preKeyRecordPublicKeySpec publicKeySerializeDeserSpec privateKeySerializeDeserSpec
  curvePubKeySerdeDeserSpec kemKeySerdeDeserSpec ProtocolKeygenContracts)
open LibsignalBinary.Generated.Protocol (
  rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom
  rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom)

/-! ## 1. Private Byte, Demotion & ProofLib V5 Callee Helpers -/

private theorem atomVeneersLoaded_of_ctx {ctx : SepProp} [SepPersistent ctx]
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    (hno : ∀ off, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers hno)

private def symAddrOfHints (hints : Arm64AtomHints) (pl : LinkPlacement)
    (entrySym : SymId) (entryAddr : BitVec 64) (s : SymId) : BitVec 64 :=
  if s = entrySym then entryAddr
  else match hints.callees.find? (·.sym == s) with
       | some d => pl.resolveTarget d.target d.addend
       | none => match hints.syms.find? (·.sym == s) with
                 | some d => pl.resolveTarget d.target d.addend
                 | none => 0#64

@[local simp] private theorem arm64EnvCtx_empty_symAddr
    (f : SymId → BitVec 64) (cc : CallConvTable Arm64Loc) :
    (Arm64EnvCtx.empty f cc).symAddr = f := rfl

private theorem ptsTo32_eq_v128_pair {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlen : bs.length = 32) :
    ptsTo ptr dq bs =
      (ptsTo ptr dq (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (ptr + 16#64) dq (leBytes128 (word128OfBytesLE bs 16))) := by
  have h1 : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp
  have h2 : leBytes128 (word128OfBytesLE bs 16) = bs.drop 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [hlen])]
  have hcat : leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
    rw [h1, h2, List.take_append_drop]
  have hlen1 : (leBytes128 (word128OfBytesLE bs 0)).length = 16 := by simp [h1, hlen]
  have hlen2 : (leBytes128 (word128OfBytesLE bs 16)).length = 16 := by simp [h2, hlen]
  conv_lhs => rw [← hcat]
  rw [ptsTo_append (by rw [hlen1, hlen2]; omega), hlen1]

private theorem ptsToUninit_split24 (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit_split32_16 (p : BitVec 64) :
    ptsToUninit p 32 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16) :=
  ptsToUninit_add (addr := p) (m := 16) (n := 16) (by decide)

private theorem ptsToUninit_split33 (p : BitVec 64) :
    ptsToUninit p 33 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 16 ∗ ptsToUninit (p + 17#64) 16) := by
  rw [ptsToUninit_add (addr := p) (m := 1) (n := 32) (by decide),
      ptsToUninit_add (addr := p + 1#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_pk_serialize_eq (p : BitVec 64) (pk : PublicKey) :
    (ptsTo p .full [5#8] ∗
     ptsTo (p + 1#64) .full (leBytes128 (word128OfBytesLE pk.bytes.toList 0)) ∗
     ptsTo (p + 17#64) .full (leBytes128 (word128OfBytesLE pk.bytes.toList 16))) =
    ptsTo p .full pk.serialize := by
  have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  have h32 := (ptsTo32_eq_v128_pair (ptr := p + 1#64) (dq := .full) hpk_len).symm
  rw [show pk.serialize = [5#8] ++ pk.bytes.toList by simp [PublicKey.serialize, djbType],
      ptsTo_append (by simp [hpk_len]), show ([5#8] : List (BitVec 8)).length = 1 from rfl,
      show BitVec.ofNat 64 1 = 1#64 from rfl, show p + 17#64 = p + 1#64 + 16#64 by bv_omega, h32]

private theorem ptsTo_pack_rustVecU8 {γ : GName} (sretPtr bufPtr : BitVec 64)
    (bs : List (BitVec 8)) (n : Nat)
    (hlen : bs.length = n) (hn0 : n ≠ 0) (hn63 : n < 2 ^ 63)
    (hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + n ≤ 2 ^ 64) :
    (ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 n)) ∗
     ptsTo (sretPtr + 8#64) .full (leBytes64 bufPtr) ∗
     ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 n)) ∗
     ptsTo bufPtr .full bs ∗
     MallocngBlock γ bufPtr n) ⊢
    RustVecU8Own (MallocngBlock γ) sretPtr .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ n)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hlen, hn0, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
  refine pure_sepConj_intro_left ⟨hsret24, Nat.le_refl _, hn63, hbuf_ne, hbuf_bnd⟩ ?_
  dsimp only [ptsToU64]; sep_perm

private theorem bit63_clear_of_lt {n : Nat} (hlt : n < 2 ^ 63) :
    ((BitVec.ofNat 64 n &&& 9223372036854775808#64) == 0#64) = true := by
  rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmask : n &&& 9223372036854775808 = 0 := by
    apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 63
    · rw [show (9223372036854775808 : Nat) = 2 ^ 63 by decide, Nat.testBit_two_pow]
      simp [show ¬(63 = i) by omega]
    · have hl : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hl]
  simpa using hmask

private def pkSerV4Pre (γ : GName) (pl : LinkPlacement) (pkPtr : BitVec 64) (dqPk : Dfrac)
    (pk : PublicKey) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    List (BitVec 64) → SepProp
  | [x0] =>
    ⌜x0 = pkPtr ∧ poolAllocPhys 33 ≤ remPhys ∧ poolAllocSlots6400 33 ≤ remSlots6400⌝ ∗
    PublicKeyAt pkPtr dqPk pk ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  | _ => ⌜False⌝

private def pkSerV4Post (γ : GName) (pl : LinkPlacement) (pkPtr : BitVec 64) (dqPk : Dfrac)
    (pk : PublicKey) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0, r1] =>
    PublicKeyAt pkPtr dqPk pk ∗
    BoxSliceRegsOwn (MallocngBlock γ) r0 r1 pk.serialize ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 33) (remSlots6400 - poolAllocSlots6400 33)
  | _, _ => ⌜False⌝

private def skSerV4Pre (γ : GName) (pl : LinkPlacement) (sretPtr skPtr : BitVec 64) (dqSk : Dfrac)
    (sk : PrivateKey) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    BitVec 64 → List (BitVec 64) → SepProp
  | sret, [x0] =>
    ⌜sret = sretPtr ∧ x0 = skPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      poolAllocPhys 32 ≤ remPhys ∧ poolAllocSlots6400 32 ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 24 ∗ PrivateKeyAt skPtr dqSk sk ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  | _, _ => ⌜False⌝

private def skSerV4Post (γ : GName) (pl : LinkPlacement) (sretPtr skPtr : BitVec 64) (dqSk : Dfrac)
    (sk : PrivateKey) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
  PrivateKeyAt skPtr dqSk sk ∗
  RustVecU8Own (MallocngBlock γ) sretPtr .full sk.bytes.toList ∗
  DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
    (remPhys - poolAllocPhys 32) (remSlots6400 - poolAllocSlots6400 32)

private structure DeserEnv (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (γ : GName) where
  hplM : MallocngPlacement pl
  muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl
  auxvPtr : BitVec 64
  pairs : List (BitVec 64 × BitVec 64)
  randPtr : BitVec 64
  rand16 : List (BitVec 8)
  secureByte : BitVec 8
  hplR : RuntimePlacement pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx

private def noAllocShimV4Spec (ccId : CallConvId) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 0 0 (fun _ => emp) (fun _ _ => emp)

private theorem fnSpecAt_noAllocShim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {ccId : CallConvId}
    (env : DeserEnv onExit pl ctx γ) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) (noAllocShimV4Spec ccId)) :=
  FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (rust_no_alloc_shim_in_runtime_ctx env.hplR env.hrt)

private def rustAllocDeserV4Spec (ccId : CallConvId) (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 2 1
    (fun | [sz, al] =>
            ⌜sz.toNat = req ∧ 1 ≤ req ∧ req ≤ 2 ^ 30 ∧ al.toNat ≤ 16 ∧ al.toNat ≤ req ∧
              poolAllocPhys req ≤ remPhys ∧ poolAllocSlots6400 req ≤ remSlots6400⌝ ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
         | _ => ⌜False⌝)
    (fun | _, [ptr] =>
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
            ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
              (remPhys - poolAllocPhys req) (remSlots6400 - poolAllocSlots6400 req)
         | _, _ => ⌜False⌝)

private theorem fnSpecAt_rustAllocDeser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {ccId : CallConvId}
    (env : DeserEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr rustAllocSym)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 2 1 4880 .sysv)
        (rustAllocDeserV4Spec ccId γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400)) :=
  FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (rust_alloc_deserHeap0_sym_ok env.hplM env.muslDeps env.auxvPtr env.pairs env.randPtr env.rand16
      env.secureByte γ env.hplR env.hrt env.hm gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400)

private def memcpyUninitV4Spec (ccId : CallConvId) (dq : Dfrac) (srcBs : List (BitVec 8))
    (len : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 1
    (fun | [dst, src, n] =>
            ⌜srcBs.length = len ∧ n.toNat = len ∧
              dst.toNat + len ≤ 2 ^ 64 ∧ src.toNat + len ≤ 2 ^ 64⌝ ∗
            ptsToUninit dst len ∗ ptsTo src dq srcBs
         | _ => ⌜False⌝)
    (fun | [dst, src, _], [ret] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜ret = dst⌝
         | _, _ => ⌜False⌝)

private theorem fnSpecAt_memcpyUninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {ccId : CallConvId}
    (env : DeserEnv onExit pl ctx γ) (dq : Dfrac) (bs : List (BitVec 8)) (len : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv)
        (memcpyUninitV4Spec ccId dq bs len)) :=
  FnSpecAt.ofAbiCallOk (Nat.le_refl _)
    (fun _ => by
      dsimp only [aapcs64GprVals, memcpyUninitSpec]
      exact AtomSep.pure_sepConj_elim_left fun ⟨hlen, hn, hd, hs⟩ =>
        AtomSep.pure_sepConj_intro_left ⟨by omega, by omega, by omega⟩ (by rw [hn]; exact Entails.rfl))
    (fun _ _ => Entails.rfl)
    (AbiCallOk.mono_ctx (Entails.trans env.hrt (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok dq bs env.hplR.sym_memcpy))

private def rustDeallocDeserV4Spec (ccId : CallConvId) (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 0
    (fun | [p, _, _] =>
            ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
         | _ => ⌜False⌝)
    (fun _ _ => DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)

private theorem fnSpecAt_rustDeallocDeser_of_iface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {ccId : CallConvId}
    (mPool : MallocngIface onExit pl) (hplR : RuntimePlacement pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hmPool : ctx ⊢ mPool.Ctx)
    (ptr : BitVec 64) (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hHeap : mPool.Heap = DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400)
    (hBlock : mPool.Block = MallocngBlock γ)
    (hFreeStk : mPool.freeStackNeed = 1680) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 3 0 1680 .sysv)
        (rustDeallocDeserV4Spec ccId γ pl ptr req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)) := by
  have hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      ⟨1680, fun rb => ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400,
       fun _ _ => DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400⟩ :=
    AbiCallOk.conseq (spec := freeBlockBudgetSpec mPool.Heap mPool.Block ptr req 0 0 mPool.freeStackNeed)
      (by rw [hFreeStk]; exact Nat.le_refl _)
      (fun _ => by dsimp only [freeBlockBudgetSpec, DeserHeap0]; rw [hHeap, hBlock]; exact Entails.rfl)
      (fun _ _ => by
        dsimp only [freeBlockBudgetSpec]
        rw [hHeap]
        exact deserPoolHeap_absorb γ pl (Nat.zero_le _) (Nat.zero_le _))
      (rust_dealloc_block_in_runtime_ctx mPool ptr req 0 0 hplR hrt hmPool)
  exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdealloc

private theorem fnSpecAt_rustDeallocDeser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {ccId : CallConvId}
    (env : DeserEnv onExit pl ctx γ)
    (ptr : BitVec 64) (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 3 0 1680 .sysv)
        (rustDeallocDeserV4Spec ccId γ pl ptr req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)) :=
  fnSpecAt_rustDeallocDeser_of_iface
    (mkDeserPoolIface env.hplM env.muslDeps env.auxvPtr env.pairs env.randPtr env.rand16
      env.secureByte γ gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400)
    env.hplR env.hrt
    ((mkDeserPoolIface_ctx env.hplM env.muslDeps env.auxvPtr env.pairs env.randPtr env.rand16
      env.secureByte γ gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400).symm ▸ env.hm)
    ptr req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
    (mkDeserPoolIface_heap env.hplM env.muslDeps env.auxvPtr env.pairs env.randPtr env.rand16
      env.secureByte γ gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400)
    (mkDeserPoolIface_block env.hplM env.muslDeps env.auxvPtr env.pairs env.randPtr env.rand16
      env.secureByte γ gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400)
    (mkDeserPoolIface_freeStackNeed env.hplM env.muslDeps env.auxvPtr env.pairs env.randPtr env.rand16
      env.secureByte γ gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400)

private theorem arm64ExtSound_shim_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : DeserEnv onExit pl ctx γ) (symAddr : SymId → BitVec 64)
    (ccTable : CallConvTable Arm64Loc) (stackOf : SymId → Nat)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat)
    (hcc1 : ccTable.lookup 1 = some (ProofLib.Arm64.V4.aapcs64CallConv 0 0 0 0 false))
    (hcc2 : ccTable.lookup 2 = some (ProofLib.Arm64.V4.aapcs64CallConv 2 1 0 0 false))
    (h0 : symAddr 0 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
    (h1 : symAddr 1 = pl.symAddr rustAllocSym)
    (hs0 : stackOf 0 = 0) (hs1 : stackOf 1 = 4880) :
    Arm64ExtSound onExit ctx
      (((Arm64EnvCtx.empty symAddr ccTable) |>.withCall 0 1 (noAllocShimV4Spec 1))
        |>.withCall 1 2 (rustAllocDeserV4Spec 2 γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400))
      stackOf .sysv :=
  arm64ExtSound_withCall
    (arm64ExtSound_withCall (arm64ExtSound_empty symAddr ccTable stackOf)
      (sig := CallSig.c 0 0 0 .sysv) hcc1 (by rw [hs0]; rfl)
      (by simpa [h0] using fnSpecAt_noAllocShim (ccId := 1) env))
    (sig := CallSig.c 2 1 4880 .sysv) hcc2 (by rw [hs1]; rfl)
    (by simpa [h1] using fnSpecAt_rustAllocDeser (ccId := 2) env gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400)

private theorem tail_dealloc_packVec_pre {γ : GName} {pl : LinkPlacement}
    {keyOwn : SepProp} (sretPtr buf1Ptr buf2Ptr : BitVec 64) (bs : List (BitVec 8))
    (n gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hlen : bs.length = n) (hn0 : n ≠ 0) (hn63 : n < 2 ^ 63)
    (hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hbuf1_ne : buf1Ptr ≠ 0#64) (hbuf2_ne : buf2Ptr ≠ 0#64)
    (hbuf2_bnd : buf2Ptr.toNat + n ≤ 2 ^ 64) :
    (ptsTo buf1Ptr .full bs ∗ MallocngBlock γ buf1Ptr n ∗
     ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 n)) ∗
     ptsTo (sretPtr + 8#64) .full (leBytes64 buf2Ptr) ∗
     ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 n)) ∗
     ptsTo buf2Ptr .full bs ∗ MallocngBlock γ buf2Ptr n ∗ keyOwn ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
       (remPhys - poolAllocPhys n - poolAllocPhys n)
       (remSlots6400 - poolAllocSlots6400 n - poolAllocSlots6400 n)) ⊢
    |==> ((⌜buf1Ptr = buf1Ptr ∧ buf1Ptr ≠ 0#64⌝ ∗ ptsToUninit buf1Ptr n ∗ MallocngBlock γ buf1Ptr n ∗
           DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
             (remPhys - 2 * poolAllocPhys n) (remSlots6400 - 2 * poolAllocSlots6400 n)) ∗
          (keyOwn ∗ RustVecU8Own (MallocngBlock γ) sretPtr .full bs)) := by
  rw [show remPhys - poolAllocPhys n - poolAllocPhys n = remPhys - 2 * poolAllocPhys n by omega,
      show remSlots6400 - poolAllocSlots6400 n - poolAllocSlots6400 n =
        remSlots6400 - 2 * poolAllocSlots6400 n by omega]
  have hdemote : ptsTo buf1Ptr .full bs ⊢ |==> ptsToUninit buf1Ptr n := by
    simpa [hlen] using ptsTo_uninit_of_full buf1Ptr bs
  have hvec := ptsTo_pack_rustVecU8 (γ := γ) sretPtr buf2Ptr bs n hlen hn0 hn63 hsret24 hbuf2_ne hbuf2_bnd
  refine Entails.trans (Entails.trans ?_ (bupd_frame_r (ptsToUninit buf1Ptr n)
    (⌜buf1Ptr = buf1Ptr ∧ buf1Ptr ≠ 0#64⌝ ∗ MallocngBlock γ buf1Ptr n ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - 2 * poolAllocPhys n) (remSlots6400 - 2 * poolAllocSlots6400 n) ∗
      keyOwn ∗ RustVecU8Own (MallocngBlock γ) sretPtr .full bs)))
    (AtomSep.bupd_mono (by sep_perm))
  refine Entails.trans ?_ (sepConj_mono hdemote Entails.rfl)
  sep_rw [hvec]; sep_cancel

/-! ## 2. Pooled `curve::PublicKey::serialize` & `curve::PrivateKey::serialize` -/

/-- Pooled `curve::PublicKey::serialize` atom contract on `DeserHeap0` (`C06`). -/
theorem public_key_serialize_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom.id)
      ctx (publicKeySerializeDeserSpec γ pl pkPtr dqPk pk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven := atomVeneersLoaded_of_ctx (ctx := ctx) (hplP.no_veneers
    rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom.id)
  let env : DeserEnv onExit pl ctx γ := ⟨hplM, muslDeps, auxvPtr, pairs, randPtr, rand16, secureByte, hplR, hrt, hm⟩
  let symAddr := symAddrOfHints protoCore03_hints pl 99
    (pl.atomAddr rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom.id)
  let stackOf : SymId → Nat := fun s => if s = 99 then 32 + 4880 else if s = 1 then 4880 else 0
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty symAddr protoCore03_ccTable) |>.withCall 0 1 (noAllocShimV4Spec 1))
      |>.withCall 1 2 (rustAllocDeserV4Spec 2 γ pl gid0 ma0 m0 paFloor saFloor 33 remPhys remSlots6400)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_shim_alloc env symAddr protoCore03_ccTable stackOf gid0 ma0 m0 paFloor saFloor 33
      remPhys remSlots6400 rfl rfl (by simp [symAddr, symAddrOfHints, protoCore03_hints])
      (by simp [symAddr, symAddrOfHints, protoCore03_hints, rustAllocSym]) rfl rfl
  let mf : MidFn :=
    { fn := protoCore03_l2, cc := 0, abPred := FrameChunksAbLayout protoCore03_hints.frameSize protoCore03_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx (MidProg.add MidProg.empty 99 mf) ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add rfl fun envCtx _ _ _ hCalls =>
      protoCore03_lowerSoundWith onExit pl ctx envCtx 4880 (fun d => stackOf d.sym)
        hcode hven (by intro d hd; simp [protoCore03_hints] at hd; rcases hd with rfl | rfl | rfl <;> decide)
        (Arm64ExtCallee.lowerCallsBridge hCalls (by
          intro d hd; simp [protoCore03_hints] at hd; rcases hd with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩))
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 99) (ccId := 0) (nArgs := 1) (nRets := 2)
    hLinked rfl (Nat.le_refl _)
    (pkSerV4Pre γ pl pkPtr dqPk pk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (pkSerV4Post γ pl pkPtr dqPk pk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  match xs with
  | [x0] =>
    dsimp only [pkSerV4Pre, pkSerV4Post, PublicKeyAt]
    ipm enter as [_, [pure h1, [[pure hpk32, hPk], hHeap]]]; ipm exit
    rcases h1 with ⟨rfl, hphys, hslots⟩
    prog_inline; intro ab _
    prog_steps_block; prog_ext_call! => _
    prog_steps_block; prog_ext_call! => bufPtr
    ipm enter as [[pure hbuf, [hUninit, [hBlk, hHeap']]], hPk]; ipm exit
    rcases hbuf with ⟨hbuf_ne, _, _, hbuf_bnd⟩
    prog_steps_block; prog_branch_false
    rw [ptsTo32_eq_v128_pair pk.bytes.toList_length, ptsToUninit_split33 bufPtr]
    prog_steps_block
    dsimp only [pkSerV4Post, matchGprList, Val.encodeLE, Val.as128, Val.asInt, PublicKeyAt, BoxSliceRegsOwn]
    have hser_len : pk.serialize.length = 33 := by simp [PublicKey.serialize, pk.bytes.toList_length]
    simp only [hser_len, show ¬(33 = 0) by decide, ↓reduceIte]
    change _ ⊢ _
    sep_rw [Entails.of_eq (ptsTo_pk_serialize_eq bufPtr pk),
      Entails.of_eq (ptsTo32_eq_v128_pair (ptr := x0) (dq := dqPk) pk.bytes.toList_length).symm]
    sep_cancel
    exact ⟨by decide, hbuf_ne, hbuf_bnd, trivial⟩

/-- Symbol-addressed pooled `curve::PublicKey::serialize` contract (`0-sorry` wrapper). -/
theorem public_key_serialize_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
      (publicKeySerializeDeserSpec γ pl pkPtr dqPk pk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [show pl.symAddr publicKeySerializeSym = _ from hplP.sym_25]
  exact public_key_serialize_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplR hplP hcore hrt hm pkPtr dqPk pk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Pooled `curve::PrivateKey::serialize` atom contract on `DeserHeap0` (`C06`). -/
theorem private_key_serialize_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom.id)
      ctx (privateKeySerializeDeserSpec γ pl sretPtr skPtr dqSk sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven := atomVeneersLoaded_of_ctx (ctx := ctx) (hplP.no_veneers
    rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom.id)
  let env : DeserEnv onExit pl ctx γ := ⟨hplM, muslDeps, auxvPtr, pairs, randPtr, rand16, secureByte, hplR, hrt, hm⟩
  let symAddr := symAddrOfHints protoCore05_hints pl 99
    (pl.atomAddr rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom.id)
  let stackOf : SymId → Nat := fun s => if s = 99 then 32 + 4880 else if s = 1 then 4880 else 0
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty symAddr protoCore05_ccTable) |>.withCall 0 1 (noAllocShimV4Spec 1))
      |>.withCall 1 2 (rustAllocDeserV4Spec 2 γ pl gid0 ma0 m0 paFloor saFloor 32 remPhys remSlots6400)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_shim_alloc env symAddr protoCore05_ccTable stackOf gid0 ma0 m0 paFloor saFloor 32
      remPhys remSlots6400 rfl rfl (by simp [symAddr, symAddrOfHints, protoCore05_hints])
      (by simp [symAddr, symAddrOfHints, protoCore05_hints, rustAllocSym]) rfl rfl
  let mf : MidFn :=
    { fn := protoCore05_l2, cc := 0, abPred := FrameChunksAbLayout protoCore05_hints.frameSize protoCore05_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx (MidProg.add MidProg.empty 99 mf) ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add rfl fun envCtx _ _ _ hCalls =>
      protoCore05_lowerSoundWith onExit pl ctx envCtx 4880 (fun d => stackOf d.sym)
        hcode hven (by intro d hd; simp [protoCore05_hints] at hd; rcases hd with rfl | rfl | rfl <;> decide)
        (Arm64ExtCallee.lowerCallsBridge hCalls (by
          intro d hd; simp [protoCore05_hints] at hd; rcases hd with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩))
  refine abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 99) (ccId := 0) (cc := protoCore05_cc)
    (nArgs := 1) hLinked rfl (Nat.le_refl _)
    (skSerV4Pre γ pl sretPtr skPtr dqSk sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (skSerV4Post γ pl sretPtr skPtr dqSk sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sret' xs hLen
  match xs with
  | [x0] =>
    dsimp only [skSerV4Pre, skSerV4Post, PrivateKeyAt]
    ipm enter as [_, [pure h1, [hSret, [[pure hsk32, hSk], hHeap]]]]; ipm exit
    rcases h1 with ⟨rfl, rfl, hsret24, hphys, hslots⟩
    prog_inline; intro ab _
    prog_steps_block; prog_ext_call! => _
    prog_steps_block; prog_ext_call! => bufPtr
    ipm enter as [[pure hbuf, [hUninit, [hBlk, hHeap']]], [hSret, hSk]]; ipm exit
    rcases hbuf with ⟨hbuf_ne, _, _, hbuf_bnd⟩
    prog_steps_block; prog_branch_false
    rw [ptsTo32_eq_v128_pair sk.bytes.toList_length, ptsToUninit_split24 sret',
        ptsToUninit_split32_16 bufPtr]
    prog_steps_block
    dsimp only [matchGprList, Val.encodeLE, Val.as128, Val.as64, PrivateKeyAt]
    have hbuf_eq := (ptsTo32_eq_v128_pair (ptr := bufPtr) (dq := .full) sk.bytes.toList_length).symm
    have hvec := ptsTo_pack_rustVecU8 (γ := γ) sret' bufPtr sk.bytes.toList 32
      sk.bytes.toList_length (by decide) (by decide) hsret24 hbuf_ne hbuf_bnd
    change _ ⊢ _
    sep_rw [Entails.of_eq hbuf_eq, hvec]; sep_cancel

/-- Symbol-addressed pooled `curve::PrivateKey::serialize` contract (`0-sorry` wrapper). -/
theorem private_key_serialize_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr privateKeySerializeSym) ctx
      (privateKeySerializeDeserSpec γ pl sretPtr skPtr dqSk sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [show pl.symAddr privateKeySerializeSym = _ from hplP.sym_37]
  exact private_key_serialize_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplR hplP hcore hrt hm sretPtr skPtr dqSk sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-! ## 3. `KeySerde::serialize` (`Xs1`, `Xs2`, `Xs3`/`Xs4`) & Assembly -/

/-- Pooled `<curve::PublicKey as KeySerde>::serialize` (`Xs1`) atom contract on `DeserHeap0`. -/
theorem curve_pub_key_serde_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr curvePubKeySerdeAtom.id) ctx
      (curvePubKeySerdeDeserSpec γ pl sretPtr pkPtr dqPk pk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded curvePubKeySerdeAtom pl :=
    Entails.trans hctxK (by unfold ProtocolKeygenLoadedCtx; sep_cancel)
  have hven := atomVeneersLoaded_of_ctx (ctx := ctx) (hplK.no_veneers curvePubKeySerdeAtom.id)
  have hser_len : pk.serialize.length = 33 := by simp [PublicKey.serialize, pk.bytes.toList_length]
  let env : DeserEnv onExit pl ctx γ := ⟨hplM, muslDeps, auxvPtr, pairs, randPtr, rand16, secureByte, hplR, hrt, hm⟩
  let symAddr := symAddrOfHints protoKeygen05_hints pl 99 (pl.atomAddr curvePubKeySerdeAtom.id)
  let stackOf : SymId → Nat := fun s =>
    if s = 99 then 48 + (32 + 4880) else if s = 0 then 32 + 4880
    else if s = 3 then 4880 else if s = 5 then 1680 else 0
  let pkSerSpec : V4CallSpec SepProp := mkV4GprSpec 1 1 2
    (pkSerV4Pre γ pl pkPtr dqPk pk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (pkSerV4Post γ pl pkPtr dqPk pk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  let ext : Arm64EnvCtx :=
    (((((Arm64EnvCtx.empty symAddr protoKeygen05_ccTable) |>.withCall 0 1 pkSerSpec)
      |>.withCall 2 3 (noAllocShimV4Spec 3))
      |>.withCall 3 4 (rustAllocDeserV4Spec 4 γ pl gid0 ma0 m0 paFloor saFloor 33
        (remPhys - poolAllocPhys 33) (remSlots6400 - poolAllocSlots6400 33)))
      |>.withCall 4 5 (memcpyUninitV4Spec 5 .full pk.serialize 33))
      |>.withCallFam 5 6 (fun ptr => rustDeallocDeserV4Spec 6 γ pl ptr 33 gid0 ma0 m0 paFloor saFloor
        (remPhys - 2 * poolAllocPhys 33) (remSlots6400 - 2 * poolAllocSlots6400 33))
  have hPkSerFn : ctx ⊢ FnSpecAt onExit (pl.symAddr publicKeySerializeSym)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 1 2 (32 + 4880) .sysv) pkSerSpec) :=
    FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (public_key_serialize_deser_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        hplR hplP hcore hrt hm pkPtr dqPk pk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam
      (arm64ExtSound_withCall
        (arm64ExtSound_withCall
          (arm64ExtSound_withCall
            (arm64ExtSound_withCall (arm64ExtSound_empty symAddr protoKeygen05_ccTable stackOf)
              (sig := CallSig.c 1 2 (32 + 4880) .sysv) rfl rfl
              (by simpa [ext, symAddr, symAddrOfHints, protoKeygen05_hints, publicKeySerializeSym] using hPkSerFn))
            (sig := CallSig.c 0 0 0 .sysv) rfl rfl
            (by simpa [ext, symAddr, symAddrOfHints, protoKeygen05_hints] using fnSpecAt_noAllocShim (ccId := 3) env))
          (sig := CallSig.c 2 1 4880 .sysv) rfl rfl
          (by simpa [ext, symAddr, symAddrOfHints, protoKeygen05_hints, rustAllocSym] using
                fnSpecAt_rustAllocDeser (ccId := 4) env gid0 ma0 m0 paFloor saFloor 33
                  (remPhys - poolAllocPhys 33) (remSlots6400 - poolAllocSlots6400 33)))
        (sig := CallSig.c 3 1 0 .sysv) rfl rfl
        (by simpa [ext, symAddr, symAddrOfHints, protoKeygen05_hints] using
              fnSpecAt_memcpyUninit (ccId := 5) env .full pk.serialize 33))
      (sig := CallSig.c 3 0 1680 .sysv) rfl rfl
      (fun ptr => by
        simpa [ext, symAddr, symAddrOfHints, protoKeygen05_hints, rustDeallocSym] using
          fnSpecAt_rustDeallocDeser (ccId := 6) env ptr 33 gid0 ma0 m0 paFloor saFloor
            (remPhys - 2 * poolAllocPhys 33) (remSlots6400 - 2 * poolAllocSlots6400 33))
  let mf : MidFn :=
    { fn := protoKeygen05_l2, cc := 0, abPred := FrameChunksAbLayout protoKeygen05_hints.frameSize protoKeygen05_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx (MidProg.add MidProg.empty 99 mf) ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add rfl fun envCtx _ _ _ hCalls =>
      protoKeygen05_lowerSoundWith onExit pl ctx envCtx (32 + 4880) (fun d => stackOf d.sym) hcode hven
        (by intro d hd; simp [protoKeygen05_hints] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (Arm64ExtCallee.lowerCallsBridge hCalls (by
          intro d hd; simp [protoKeygen05_hints] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩))
  refine abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 99) (ccId := 0)
    (cc := protoKeygen05_cc) (nArgs := 1) hLinked rfl
    (by change (if (99 : SymId) = 99 then 48 + (32 + 4880) else _) ≤ 48 + 32 + 4880; decide)
    (fun sret xs => match xs with
      | [x0] =>
        ⌜sret = sretPtr ∧ x0 = pkPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
          2 * poolAllocPhys 33 ≤ remPhys ∧ 2 * poolAllocSlots6400 33 ≤ remSlots6400⌝ ∗
        ptsToUninit sretPtr 24 ∗ PublicKeyAt pkPtr dqPk pk ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
      | _ => ⌜False⌝)
    (fun _ _ =>
      PublicKeyAt pkPtr dqPk pk ∗ RustVecU8Own (MallocngBlock γ) sretPtr .full pk.serialize ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - 2 * poolAllocPhys 33) (remSlots6400 - 2 * poolAllocSlots6400 33))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sret' xs hLen
  match xs with
  | [x0] =>
    ipm enter as [_, [pure h1, [hSret, [hPk, hHeap]]]]; ipm exit
    rcases h1 with ⟨rfl, rfl, hsret24, hphys, hslots⟩
    have hCallPkSer : ext.calls 0 1 pkSerSpec :=
      Arm64EnvCtx.withCallFam_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
          (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ 0 1 _))))
    have hCallShim : ext.calls 2 3 (noAllocShimV4Spec 3) :=
      Arm64EnvCtx.withCallFam_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ 2 3 _)))
    have hCallAlloc : ext.calls 3 4 (rustAllocDeserV4Spec 4 γ pl gid0 ma0 m0 paFloor saFloor 33
        (remPhys - poolAllocPhys 33) (remSlots6400 - poolAllocSlots6400 33)) :=
      Arm64EnvCtx.withCallFam_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ 3 4 _))
    have hCallMemcpy : ext.calls 4 5 (memcpyUninitV4Spec 5 .full pk.serialize 33) :=
      Arm64EnvCtx.withCallFam_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ 4 5 _)
    prog_inline; intro ab _
    prog_steps_block; prog_ext_call! hCallPkSer => (pub1Ptr, len1)
    · exact ⟨rfl, by omega, by omega⟩
    dsimp only [BoxSliceRegsOwn]; simp only [hser_len, show ¬(33 = 0) by decide, ↓reduceIte]
    ipm enter as [[hPk, [[pure hpub1, [hPub1Bs, hPub1Blk]], hHeap1]], hSret]; ipm exit
    rcases hpub1 with ⟨_, hpub1_ne, hpub1_bnd, rfl⟩
    prog_steps_block; prog_steps_block; prog_steps_block; prog_ext_call! hCallShim => _
    prog_steps_block; prog_ext_call! hCallAlloc => buf2Ptr
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by omega, by omega⟩
    ipm enter as [[pure hbuf2, [hBuf2Uninit, [hBuf2Blk, hHeap2]]], hRest]; ipm exit
    rcases hbuf2 with ⟨hbuf2_ne, _, _, hbuf2_bnd⟩
    prog_steps_block; prog_branch_false
    rw [ptsToUninit_split24 sret']
    prog_steps_block; prog_ext_call! hCallMemcpy => _ret
    prog_steps_block
    refine wpProgTerm_tailCall_ext_gpr0_bupd (nArgs := 3) (xs := [pub1Ptr, 33#64, 1#64])
      (F := PublicKeyAt x0 dqPk pk ∗ RustVecU8Own (MallocngBlock γ) sret' .full pk.serialize)
      rfl (Arm64EnvCtx.withCallFam_self _ 5 6 _ pub1Ptr) rfl rfl ?_
      (by dsimp only [matchGprList]; sep_perm)
    dsimp only [Val.encodeLE, Val.as64]
    exact Entails.trans (by sep_cancel)
      (tail_dealloc_packVec_pre sret' pub1Ptr buf2Ptr pk.serialize 33
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        hser_len (by decide) (by decide) hsret24 hpub1_ne hbuf2_ne hbuf2_bnd)

/-- Symbol-addressed `<curve::PublicKey as KeySerde>::serialize` (`Xs1`, `0-sorry` wrapper). -/
theorem curve_pub_key_serde_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr curvePubKeySerdeSym) ctx
      (curvePubKeySerdeDeserSpec γ pl sretPtr pkPtr dqPk pk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_curve_pub_serde]
  exact curve_pub_key_serde_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplR hplP hplK hcore hctxK hrt hm sretPtr pkPtr dqPk pk
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Pooled `<curve::PrivateKey as KeySerde>::serialize` (`Xs2`, 1-insn tail jump) atom contract. -/
theorem curve_priv_key_serde_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr curvePrivKeySerdeAtom.id) ctx
      (privateKeySerializeDeserSpec γ pl sretPtr skPtr dqSk sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded curvePrivKeySerdeAtom pl :=
    Entails.trans hctxK (by unfold ProtocolKeygenLoadedCtx; sep_cancel)
  have hven := atomVeneersLoaded_of_ctx (ctx := ctx) (hplK.no_veneers curvePrivKeySerdeAtom.id)
  let symAddr := symAddrOfHints protoKeygen06_hints pl 99 (pl.atomAddr curvePrivKeySerdeAtom.id)
  let stackOf : SymId → Nat := fun _ => 32 + 4880
  let preFn := skSerV4Pre γ pl sretPtr skPtr dqSk sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  let postFn := skSerV4Post γ pl sretPtr skPtr dqSk sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr protoKeygen06_ccTable) |>.withCall 0 1 (mkV4SretSpec 1 1 preFn postFn)
  have hPrivFn : ctx ⊢ FnSpecAt onExit (pl.symAddr privateKeySerializeSym)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (aapcs64SretCallSig 1 (32 + 4880) .sysv)
        (mkV4SretSpec 1 1 preFn postFn)) :=
    FnSpecAt.ofAbiCallOk_sret (ccId := 1) (nArgs := 1) (stackNeed := 32 + 4880)
      (preFn := preFn) (postFn := postFn) (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (private_key_serialize_deser_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        hplR hplP hcore hrt hm sretPtr skPtr dqSk sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall (arm64ExtSound_empty symAddr protoKeygen06_ccTable stackOf)
      (cc := aapcs64Sret 1) (sig := aapcs64SretCallSig 1 (32 + 4880) .sysv) rfl
      (callConvToCallSig?_aapcs64Sret 1 (32 + 4880) .sysv)
      (by simpa [ext, symAddr, symAddrOfHints, protoKeygen06_hints, privateKeySerializeSym] using hPrivFn)
  let mf : MidFn :=
    { fn := protoKeygen06_l2, cc := 0, abPred := FrameChunksAbLayout protoKeygen06_hints.frameSize protoKeygen06_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx (MidProg.add MidProg.empty 99 mf) ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add rfl fun envCtx _ _ _ hCalls => by
      rw [show stackOf 99 = protoKeygen06_hints.frameSize + (32 + 4880) by decide]
      exact protoKeygen06_lowerSoundWith onExit pl ctx envCtx (32 + 4880) (fun d => stackOf d.sym)
        hcode hven (by intro d hd; simp [protoKeygen06_hints] at hd; subst hd; decide)
        (Arm64ExtCallee.lowerCallsBridge hCalls (by
          intro d hd; simp [protoKeygen06_hints] at hd; subst hd; exact ⟨rfl, rfl, rfl⟩))
  refine abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 99) (ccId := 0)
    (cc := protoKeygen06_cc) (nArgs := 1) hLinked rfl (Nat.le_refl _)
    preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sret' xs hLen
  match xs with
  | [x0] =>
    prog_inline; intro ab _; prog_enter; dsimp only [wpOps]
    refine arm64WpProgTerm_tailCall_ext_noFrame rfl
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ 0 1 _)
      (by change ctx ∗ preFn sret' [x0] ⊢ preFn sret' [x0]; sep_cancel) ?_
    intro rets
    cases rets <;>
      (dsimp only [mkV4SretSpec, mkV4GprSpec, matchGprList, envGetList, envGet, List.map, List.reverse];
       exact Entails.rfl)

/-- Symbol-addressed `<curve::PrivateKey as KeySerde>::serialize` (`Xs2`, `0-sorry` wrapper). -/
theorem curve_priv_key_serde_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr curvePrivKeySerdeSym) ctx
      (privateKeySerializeDeserSpec γ pl sretPtr skPtr dqSk sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_curve_priv_serde]
  exact curve_priv_key_serde_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplR hplP hplK hcore hctxK hrt hm sretPtr skPtr dqSk sk
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Pooled `<kem::Key<Public/Secret> as KeySerde>::serialize` (`Xs3`/`Xs4`) atom contract. -/
theorem kem_pub_key_serde_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplK : ProtocolKeygenPlacement pl)
    (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr kemPubKeySerdeAtom.id) ctx
      (kemKeySerdeDeserSpec γ pl sretPtr keyPtr dqKey keyBytes
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded kemPubKeySerdeAtom pl :=
    Entails.trans hctxK (by unfold ProtocolKeygenLoadedCtx; sep_cancel)
  have hven := atomVeneersLoaded_of_ctx (ctx := ctx) (hplK.no_veneers kemPubKeySerdeAtom.id)
  set outLen := 1 + keyBytes.length
  let env : DeserEnv onExit pl ctx γ := ⟨hplM, muslDeps, auxvPtr, pairs, randPtr, rand16, secureByte, hplR, hrt, hm⟩
  let symAddr := symAddrOfHints protoKeygen07_hints pl 99 (pl.atomAddr kemPubKeySerdeAtom.id)
  let stackOf : SymId → Nat := fun s =>
    if s = 99 then 64 + 4880 else if s = 2 then 4880 else if s = 4 then 1680 else 0
  let ext : Arm64EnvCtx :=
    ((((Arm64EnvCtx.empty symAddr protoKeygen07_ccTable) |>.withCall 1 2 (noAllocShimV4Spec 2))
      |>.withCallFam 2 3 (fun p : Nat × Nat =>
        rustAllocDeserV4Spec 3 γ pl gid0 ma0 m0 paFloor saFloor outLen p.1 p.2))
      |>.withCallFam 3 4 (fun p : Dfrac × List (BitVec 8) × Nat => memcpyUninitV4Spec 4 p.1 p.2.1 p.2.2))
      |>.withCallFam 4 5 (fun ptr => rustDeallocDeserV4Spec 5 γ pl ptr outLen gid0 ma0 m0 paFloor saFloor
        (remPhys - 2 * poolAllocPhys outLen) (remSlots6400 - 2 * poolAllocSlots6400 outLen))
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam
      (arm64ExtSound_withCallFam
        (arm64ExtSound_withCallFam
          (arm64ExtSound_withCall (arm64ExtSound_empty symAddr protoKeygen07_ccTable stackOf)
            (sig := CallSig.c 0 0 0 .sysv) rfl rfl
            (by simpa [ext, symAddr, symAddrOfHints, protoKeygen07_hints] using fnSpecAt_noAllocShim (ccId := 2) env))
          (sig := CallSig.c 2 1 4880 .sysv) rfl rfl
          (fun p => by
            simpa [ext, symAddr, symAddrOfHints, protoKeygen07_hints, rustAllocSym] using
              fnSpecAt_rustAllocDeser (ccId := 3) env gid0 ma0 m0 paFloor saFloor outLen p.1 p.2))
        (sig := CallSig.c 3 1 0 .sysv) rfl rfl
        (fun p => by
          simpa [ext, symAddr, symAddrOfHints, protoKeygen07_hints] using
            fnSpecAt_memcpyUninit (ccId := 4) env p.1 p.2.1 p.2.2))
      (sig := CallSig.c 3 0 1680 .sysv) rfl rfl
      (fun ptr => by
        simpa [ext, symAddr, symAddrOfHints, protoKeygen07_hints, rustDeallocSym] using
          fnSpecAt_rustDeallocDeser (ccId := 5) env ptr outLen gid0 ma0 m0 paFloor saFloor
            (remPhys - 2 * poolAllocPhys outLen) (remSlots6400 - 2 * poolAllocSlots6400 outLen))
  let mf : MidFn :=
    { fn := protoKeygen07_l2, cc := 0, abPred := FrameChunksAbLayout protoKeygen07_hints.frameSize protoKeygen07_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx (MidProg.add MidProg.empty 99 mf) ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add rfl fun envCtx hSym _ _ hCalls =>
      protoKeygen07_lowerSoundWith onExit pl ctx envCtx 4880 (fun d => stackOf d.sym) hcode hven
        (by intro d hd; simp [protoKeygen07_hints] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (Arm64ExtCallee.lowerCallsBridge hCalls (by
          intro d hd; simp [protoKeygen07_hints] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩))
        (by intro d hd; simp [protoKeygen07_hints] at hd; subst hd; rw [hSym]; exact rfl)
  refine abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 99) (ccId := 0)
    (cc := protoKeygen07_cc) (nArgs := 1) hLinked rfl (Nat.le_refl _)
    (fun sret xs => match xs with
      | [x0] =>
        ⌜sret = sretPtr ∧ x0 = keyPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ outLen ≤ 2 ^ 30 ∧
          2 * poolAllocPhys outLen ≤ remPhys ∧ 2 * poolAllocSlots6400 outLen ≤ remSlots6400⌝ ∗
        ptsToUninit sretPtr 24 ∗ RustBoxSliceOwn (MallocngBlock γ) keyPtr dqKey keyBytes ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
      | _ => ⌜False⌝)
    (fun _ _ =>
      RustBoxSliceOwn (MallocngBlock γ) keyPtr dqKey keyBytes ∗
      RustVecU8Own (MallocngBlock γ) sretPtr .full (8#8 :: keyBytes) ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - 2 * poolAllocPhys outLen) (remSlots6400 - 2 * poolAllocSlots6400 outLen))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sret' xs hLen
  match xs with
  | [x0] =>
    conv_lhs => dsimp only [RustBoxSliceOwn]
    ipm enter as [_, [pure h1, [hSret, [exists keyBufPtr, [pure hkey, [hKeyBuf, [hKeyLen, hKeyData]]], hHeap]]]]; ipm exit
    rcases h1 with ⟨rfl, rfl, hsret24, hout_le, hphys, hslots⟩
    rcases hkey with ⟨hkey16, hkey63, hkey_ne, hkey_bnd⟩
    have hkey_toNat : (BitVec.ofNat 64 keyBytes.length).toNat = keyBytes.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hout_toNat : (BitVec.ofNat 64 outLen).toNat = outLen := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hout_eq : BitVec.ofNat 64 keyBytes.length + 1#64 = BitVec.ofNat 64 outLen := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]
    have hout_len : (8#8 :: keyBytes).length = outLen := by simp [outLen]; omega
    have hCallShim : ext.calls 1 2 (noAllocShimV4Spec 2) :=
      Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ 1 2 _)))
    have hCallAlloc : ∀ p : Nat × Nat,
        ext.calls 2 3 (rustAllocDeserV4Spec 3 γ pl gid0 ma0 m0 paFloor saFloor outLen p.1 p.2) :=
      fun p => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 2 3 _ p))
    have hCallMemcpy : ∀ p : Dfrac × List (BitVec 8) × Nat, ext.calls 3 4 (memcpyUninitV4Spec 4 p.1 p.2.1 p.2.2) :=
      fun p => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 3 4 _ p)
    prog_inline; intro ab _
    prog_steps_block
    have hno_ovf : evalOvfPred .addU .w64 (BitVec.ofNat 64 keyBytes.length) 1#64 = false := by
      simp only [evalOvfPred, ProofLib.V4.W.bits, hkey_toNat, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    conv_rhs => rw [ite_eq_right (by simp [hno_ovf])]
    prog_steps_block
    conv_rhs => rw [ite_eq_left (by rw [hout_eq]; exact bit63_clear_of_lt (by omega))]
    prog_steps_block; prog_ext_call! hCallShim => _
    prog_steps_block; prog_ext_call! (hCallAlloc (remPhys, remSlots6400)) => buf1Ptr
    · rw [hout_eq]; exact ⟨hout_toNat, by omega, hout_le, by decide, by change 1 ≤ outLen; omega, by omega, by omega⟩
    ipm enter as [[pure hbuf1, [hBuf1Uninit, [hBuf1Blk, hHeap1]]], hRest1]; ipm exit
    rcases hbuf1 with ⟨hbuf1_ne, _, _, hbuf1_bnd⟩
    prog_steps_block; prog_branch_false
    rw [show outLen = 1 + keyBytes.length from rfl,
        ptsToUninit_add (addr := buf1Ptr) (m := 1) (n := keyBytes.length) (by omega)]
    prog_steps_block
    let postKem : List Val → SepProp := fun rets => matchGprList 0 rets fun _ =>
      RustBoxSliceOwn (MallocngBlock γ) x0 dqKey keyBytes ∗
      RustVecU8Own (MallocngBlock γ) sret' .full (8#8 :: keyBytes) ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - 2 * poolAllocPhys outLen) (remSlots6400 - 2 * poolAllocSlots6400 outLen)
    have hBlk7 :
        (RustBoxSliceOwn (MallocngBlock γ) x0 dqKey keyBytes ∗ ptsToUninit sret' 24 ∗
         ptsTo buf1Ptr .full (8#8 :: keyBytes) ∗ MallocngBlock γ buf1Ptr outLen ∗
         DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
           (remPhys - poolAllocPhys outLen) (remSlots6400 - poolAllocSlots6400 outLen)) ⊢
        ProofLib.V4.wpBlockTerm
          (progArch arm64V4Arch .erased (MidProg.add MidProg.empty 99 mf) ext {} (fun o _ => onExit o))
          .erased ext {} protoKeygen07_l2 ab postKem postKem (fun o _ => onExit o) 7
          [.int .w64 (BitVec.ofNat 64 outLen), .int .w64 sret', .int .w64 buf1Ptr] := by
      prog_steps_block; prog_ext_call! hCallShim => _
      prog_steps_block
      prog_ext_call! (hCallAlloc (remPhys - poolAllocPhys outLen, remSlots6400 - poolAllocSlots6400 outLen)) => buf2Ptr
      · exact ⟨hout_toNat, by omega, hout_le, by decide, by change 1 ≤ outLen; omega, by omega, by omega⟩
      ipm enter as [[pure hbuf2, [hBuf2Uninit, [hBuf2Blk, hHeap2]]], hRest2]; ipm exit
      rcases hbuf2 with ⟨hbuf2_ne, _, _, hbuf2_bnd⟩
      prog_steps_block; prog_branch_false
      rw [ptsToUninit_split24 sret']
      prog_steps_block; prog_ext_call! (hCallMemcpy (.full, 8#8 :: keyBytes, outLen)) => _ret
      prog_steps_block
      refine wpProgTerm_tailCall_ext_gpr0_bupd (nArgs := 3) (xs := [buf1Ptr, BitVec.ofNat 64 outLen, 1#64])
        (F := RustBoxSliceOwn (MallocngBlock γ) x0 dqKey keyBytes ∗
          RustVecU8Own (MallocngBlock γ) sret' .full (8#8 :: keyBytes))
        rfl (Arm64EnvCtx.withCallFam_self _ 4 5 _ buf1Ptr) rfl rfl ?_
        (by dsimp only [postKem, matchGprList]; sep_perm)
      dsimp only [Val.encodeLE, Val.as64]
      exact Entails.trans (by sep_cancel)
        (tail_dealloc_packVec_pre sret' buf1Ptr buf2Ptr (8#8 :: keyBytes) outLen
          gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          hout_len (by omega) (by omega) hsret24 hbuf1_ne hbuf2_ne hbuf2_bnd)
    by_cases hlen0 : keyBytes.length = 0
    · conv_rhs => rw [ite_eq_left (by simp [hlen0])]
      have hnil : keyBytes = [] := List.eq_nil_of_length_eq_zero hlen0
      have hkey_repack :
          (ptsToU64 x0 dqKey keyBufPtr ∗ ptsToU64 (x0 + 8#64) dqKey 0#64) ⊢
          RustBoxSliceOwn (MallocngBlock γ) x0 dqKey keyBytes := by
        unfold RustBoxSliceOwn; refine Entails.trans ?_ (sepExists_intro _ keyBufPtr)
        simp only [hlen0, ↓reduceIte]
        exact pure_sepConj_intro_left ⟨hkey16, by decide, hkey_ne, by omega⟩ (by sep_perm)
      rw [hout_eq]; refine Entails.trans ?_ hBlk7
      dsimp only [Val.encodeLE, Val.asInt]
      have h8eq : ptsTo buf1Ptr .full [8#8] = ptsTo buf1Ptr .full (8#8 :: keyBytes) := by rw [hnil]
      simp only [hlen0, ↓reduceIte, ↓reduceDIte, ptsToUninit_zero]
      rw [show (1 + 0 : Nat) = outLen by omega]
      sep_rw [Entails.of_eq h8eq, hkey_repack]; sep_cancel
    · conv_rhs => rw [ite_eq_right (fun h => hlen0 (by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp h); rwa [hkey_toNat] at ht))]
      simp only [hlen0, ↓reduceIte]
      prog_steps_block
      prog_ext_call! (hCallMemcpy (dqKey, keyBytes, keyBytes.length)) => _ret
      · exact ⟨rfl, hkey_toNat, by bv_omega, hkey_bnd⟩
      dsimp only [wpOps, wpTerm, envGetList, envGet]
      rw [hout_eq]; refine Entails.trans ?_ hBlk7
      dsimp only [Val.encodeLE, Val.asInt]
      have hjoin8 : (ptsTo buf1Ptr .full [8#8] ∗ ptsTo (buf1Ptr + 1#64) .full keyBytes) =
          ptsTo buf1Ptr .full (8#8 :: keyBytes) := by
        simpa using (ptsTo_append (addr := buf1Ptr) (dq := .full) (bs1 := [8#8]) (bs2 := keyBytes)
          (by simp [outLen] at hbuf1_bnd ⊢; omega)).symm
      have hkey_repack :
          (ptsToU64 x0 dqKey keyBufPtr ∗ ptsToU64 (x0 + 8#64) dqKey (BitVec.ofNat 64 keyBytes.length) ∗
           ptsTo keyBufPtr dqKey keyBytes ∗
           (if dqKey = .full then MallocngBlock γ keyBufPtr keyBytes.length else emp)) ⊢
          RustBoxSliceOwn (MallocngBlock γ) x0 dqKey keyBytes := by
        unfold RustBoxSliceOwn
        refine Entails.trans ?_ (sepExists_intro _ keyBufPtr)
        simp only [hlen0, ↓reduceIte]
        exact pure_sepConj_intro_left ⟨hkey16, hkey63, hkey_ne, hkey_bnd⟩ (by sep_perm)
      sep_rw [Entails.of_eq hjoin8, hkey_repack]; sep_cancel

/-- Symbol-addressed `<kem::Key<Public> as KeySerde>::serialize` (`Xs3`, `0-sorry` wrapper). -/
theorem kem_pub_key_serde_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplK : ProtocolKeygenPlacement pl)
    (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr kemPubKeySerdeSym) ctx
      (kemKeySerdeDeserSpec γ pl sretPtr keyPtr dqKey keyBytes
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_kem_pub_serde]
  exact kem_pub_key_serde_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplR hplK hctxK hrt hm sretPtr keyPtr dqKey keyBytes
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Symbol-addressed `<kem::Key<Secret> as KeySerde>::serialize` (`Xs4`, `0-sorry` via verified
ICF alias to `Xs3`!). -/
theorem kem_secret_key_serde_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplK : ProtocolKeygenPlacement pl)
    (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr kemSecretKeySerdeSym) ctx
      (kemKeySerdeDeserSpec γ pl sretPtr keyPtr dqKey keyBytes
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_kem_secret_serde]
  exact kem_pub_key_serde_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplR hplK hctxK hrt hm sretPtr keyPtr dqKey keyBytes
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- `0-sorry` assembly of `ProtocolKeygenContracts` from `C03`–`C06`. -/
theorem protocol_keygen_contracts_of_parts
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hidSer : ∀ selfPtr dqSelf ik sk gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr identityKeyPairSerializeSym) ctx
        (identityKeyPairSerializeDeserSpec γ pl selfPtr dqSelf ik sk gid0 ma0 m0 paF saF rp rs))
    (hpkSer : ∀ sretPtr selfPtr dqSelf pubB privB id gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr preKeyRecordSerializeSym) ctx
        (preKeyRecordSerializeDeserSpec γ pl sretPtr selfPtr dqSelf pubB privB id
          gid0 ma0 m0 paF saF rp rs))
    (hpkNew : ∀ sretPtr kpPtr dqKp id kp gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr preKeyRecordNewSym) ctx
        (preKeyRecordNewDeserSpec γ pl sretPtr kpPtr dqKp id kp gid0 ma0 m0 paF saF rp rs))
    (hpkPub : ∀ sretPtr selfPtr dqSelf pubB privB id,
      AbiCallOk onExit (pl.symAddr preKeyRecordPublicKeySym) ctx
        (preKeyRecordPublicKeySpec (MallocngBlock γ) sretPtr selfPtr dqSelf pubB privB id)) :
    ProtocolKeygenContracts onExit pl ctx γ where
  identity_key_pair_serialize_ok := hidSer
  pre_key_record_serialize_ok := hpkSer
  pre_key_record_new_ok := hpkNew
  pre_key_record_public_key_ok := hpkPub
  public_key_serialize_ok := public_key_serialize_deser_sym_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hplP hcore hrt hm
  private_key_serialize_ok := private_key_serialize_deser_sym_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hplP hcore hrt hm
  curve_pub_key_serde_ok := curve_pub_key_serde_deser_sym_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hplP hplK hcore hctxK hrt hm
  curve_priv_key_serde_ok := curve_priv_key_serde_deser_sym_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hplP hplK hcore hctxK hrt hm
  kem_pub_key_serde_ok := kem_pub_key_serde_deser_sym_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hplK hctxK hrt hm
  kem_secret_key_serde_ok := kem_secret_key_serde_deser_sym_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hplK hctxK hrt hm

end LibsignalBinary.Proofs.Protocol.KeygenKeySerde
