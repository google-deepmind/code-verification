/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmac -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5HandshakeKeysDeriveDecomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand

/-!
# `HandshakeKeys::derive` (`P124`) & Shared PQXDH Helpers (`LibsignalBinary.Proofs.Protocol.Pqxdh2`)

Proves `0-sorry` `AbiCallOk` contracts (`handshake_keys_derive_atom_ok` and
`handshake_keys_derive_sym_ok`) for `<pqxdh::HandshakeKeys>::derive` (`P124`, `66` insns) via
ProofLib V5 verified decompilation (`ProtoV5HandshakeKeysDeriveDecomp`) with `AbiSpec`
`rfl`-identical to `Cli.ExtDepsProtocol3.handshakeKeysDeriveSpec`, and defines shared
HKDF-96 / `Pqxdh::accept` specifications and helpers for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent
  Entails Reaches emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_va_bound
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepExists_intro sepExists_elim
  pure_sepConj_elim_left
  sepConj_assoc sepConj_comm emp_sepConj sepConj_mono_left sepConj_mono_right
  bupd_frame_r pers_dup
)
open AtomSep.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.HKDF (hkdf hkdfExtract hkdfExpand bytesToKey32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey SignalProtocolError
)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.MuslRust (memsetUninitSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCryptoCtx ProtocolRatchetPqxdhCtx sha256CompressSym
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolHandshakeKeysDeriveCtx protocolRatchetPqxdhCtx_to_handshakeKeysDerive
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn ChainKeyAt SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (bytes144_chunks9)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  hmacSha256Bytes hmacSha256Bytes_length HmacSha256At HmacSha256Own
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractAtom hkdfExtractRawBytes hkdfExtractRawBytes_length
  HkdfSaltRegs HkdfSaltMem hkdfExtractSpec hkdf_extract_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq pure_eq_emp ptsToU64_pair_eq memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  handshakeKeysDeriveSym
  HandshakeKeysAt RecipientParamsOwn
  pqxdhInfoBytes pqxdhInfoBytes_eq_rodata pqxdhDeriveKeys pqxdhBobPreDecapsOk pqxdhAcceptEval
  hkdfExpand_96_length
)
open LibsignalBinary.Generated.Protocol (
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB4_13HandshakeKeys6deriveAtom
  rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom
  rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
)
open GeneratedLean.VDec.ProtoV5HandshakeKeysDeriveDecomp (
  protoHandshakeKeysDerive_cc protoHandshakeKeysDerive_ccTable
  protoHandshakeKeysDerive_hints protoHandshakeKeysDerive_l2
  protoHandshakeKeysDerive_lowerSoundWith
)

attribute [local irreducible] fpInv recoverXEven edSmul

abbrev handshakeKeysDeriveAtom :=
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB4_13HandshakeKeys6deriveAtom

abbrev pqxdhAcceptAtom :=
  rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom

abbrev initializeBobSessionAtom :=
  rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom

/-! ## 1. Shared Runtime, `.rodata`, & 144-Byte HMAC State Helpers -/

theorem simdCsEq_trans_csp {r0 r1 r1' r2 : MachineRegs}
    (h1 : SimdCsEq r0 r1) (h2 : CalleeSavedPreserved r1' r2)
    (hv8 : r1'.simd.v8 = r1.simd.v8 := by rfl) (hv9 : r1'.simd.v9 = r1.simd.v9 := by rfl)
    (hv10 : r1'.simd.v10 = r1.simd.v10 := by rfl) (hv11 : r1'.simd.v11 = r1.simd.v11 := by rfl)
    (hv12 : r1'.simd.v12 = r1.simd.v12 := by rfl) (hv13 : r1'.simd.v13 = r1.simd.v13 := by rfl)
    (hv14 : r1'.simd.v14 = r1.simd.v14 := by rfl) (hv15 : r1'.simd.v15 = r1.simd.v15 := by rfl) :
    SimdCsEq r0 r2 := by
  dsimp only [SimdCsEq] at h1 ⊢
  obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, d9, d10, d11, d12, d13, d14, d15⟩ := h2
  rw [hv8] at d8; rw [hv9] at d9; rw [hv10] at d10; rw [hv11] at d11
  rw [hv12] at d12; rw [hv13] at d13; rw [hv14] at d14; rw [hv15] at d15
  exact ⟨d8.trans e8, d9.trans e9, d10.trans e10, d11.trans e11,
    d12.trans e12, d13.trans e13, d14.trans e14, d15.trans e15⟩

theorem reaches_split_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr (m + n) ∗ R)
    (hk : Reaches onExit pc ((ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [ptsToUninit_add h]; exact Entails.rfl)) hk

theorem dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

theorem intro_ro_pqxdhInfo_of_ro {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hro : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
          .discarded pqxdhInfoBytes) := by
  let a := lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  have hpure : RODataAtomLoaded a pl ⊢ ⌜(pl.atomAddr a.id).toNat + 46 ≤ 2 ^ 64⌝ :=
    Entails.trans (roDataAtomLoaded_bounds a pl)
      (by rw [← AtomSep.sepConj_emp ⌜_⌝]
          exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by
            rw [pure_eq_emp (by have : a.size = 46 := rfl; omega)]; exact Entails.rfl)
  have hbnd : RODataAtomLoaded a pl ⊢
      ⌜(pl.atomAddr a.id).toNat + 46 ≤ 2 ^ 64⌝ ∗ RODataAtomLoaded a pl :=
    AtomSep.assert_pure_left hpure
  have hpts : RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded pqxdhInfoBytes := by
    rw [pqxdhInfoBytes_eq_rodata]
    exact roDataAtomLoaded_noRelocs (atom := a) (pl := pl) rfl rfl
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro (Entails.trans hbnd (sepConj_mono_right _ hpts))))

theorem intro_ro_pqxdhInfo {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
          .discarded pqxdhInfoBytes) :=
  intro_ro_pqxdhInfo_of_ro (Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel))

theorem leBytes128_pair_of_len32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)]
  have ht : (bs.drop 16).take 16 = bs.drop 16 := List.take_of_length_le (by simp [h])
  rw [List.drop_zero, ht, List.take_append_drop]

theorem qpair_copy_eq (a b : BitVec 128) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32) 16) =
    leBytes128 a ++ leBytes128 b := by
  have hlen : (leBytes128 a ++ leBytes128 b).length = 32 := by
    simp [AtomSep.Pure.leBytes128_length]
  have hr : AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 =
      leBytes128 a ++ leBytes128 b := by
    simp [AtomSep.Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hlen)]
  rw [hr]
  exact leBytes128_pair_of_len32 hlen

theorem split_bytes96 (bs : List (BitVec 8)) (h : bs.length = 96) :
    bs = bs.take 32 ++ (bs.drop 32).take 32 ++ (bs.drop 64).take 32 := by
  have h64 : (bs.drop 64).take 32 = bs.drop 64 := List.take_of_length_le (by simp [h])
  rw [h64, List.append_assoc]
  have hd : bs.drop 32 = (bs.drop 32).take 32 ++ bs.drop 64 := by
    conv_lhs => rw [← List.take_append_drop 32 (bs.drop 32), List.drop_drop]
  rw [← hd, List.take_append_drop]

theorem split_hmac144_9 (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 144) (_hbnd : addr.toNat + 144 ≤ 2 ^ 64) :
    ptsTo addr .full bs =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE bs 16) ++
          leBytes128 (word128OfBytesLE bs 32)) ∗
        ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE bs 48) ++
          leBytes128 (word128OfBytesLE bs 64)) ∗
        ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
        ptsTo (addr + 96#64) .full (leBytes128 (word128OfBytesLE bs 96) ++
          leBytes128 (word128OfBytesLE bs 112)) ∗
        ptsTo (addr + 128#64) .full (leBytes128 (word128OfBytesLE bs 128))) := by
  conv_lhs => rw [bytes144_chunks9 bs hlen]
  have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => AtomSep.Pure.leBytes128_length _
  let c0 := leBytes128 (word128OfBytesLE bs 0)
  let c12 := leBytes128 (word128OfBytesLE bs 16) ++ leBytes128 (word128OfBytesLE bs 32)
  let c34 := leBytes128 (word128OfBytesLE bs 48) ++ leBytes128 (word128OfBytesLE bs 64)
  let c5 := leBytes128 (word128OfBytesLE bs 80)
  let c67 := leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112)
  let c8 := leBytes128 (word128OfBytesLE bs 128)
  have heq :
      leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) ++
        leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48) ++
        leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80) ++
        leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112) ++
        leBytes128 (word128OfBytesLE bs 128) =
      c0 ++ (c12 ++ (c34 ++ (c5 ++ (c67 ++ c8)))) := by
    dsimp only [c0, c12, c34, c5, c67, c8]; simp only [List.append_assoc]
  rw [heq,
      ptsTo_append (bs1 := c0) (by simp [c0, c12, c34, c5, c67, c8, hl16]),
      show c0.length = 16 by simp [c0, hl16],
      ptsTo_append (bs1 := c12) (by simp [c12, c34, c5, c67, c8, hl16]),
      show c12.length = 32 by simp [c12, hl16],
      ptsTo_append (bs1 := c34) (by simp [c34, c5, c67, c8, hl16]),
      show c34.length = 32 by simp [c34, hl16],
      ptsTo_append (bs1 := c5) (by simp [c5, c67, c8, hl16]),
      show c5.length = 16 by simp [c5, hl16],
      ptsTo_append (bs1 := c67) (by simp [c67, c8, hl16]),
      show c67.length = 32 by simp [c67, hl16]]
  have h1 : (addr + 16#64) + 32#64 = addr + 48#64 := by bv_omega
  have h2 : (addr + 48#64) + 32#64 = addr + 80#64 := by bv_omega
  have h3 : (addr + 80#64) + 16#64 = addr + 96#64 := by bv_omega
  have h4 : (addr + 96#64) + 32#64 = addr + 128#64 := by bv_omega
  rw [h1, h2, h3, h4]

theorem reaches_forget_hmacAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {F : ShaCompress} {prk msg : List (BitVec 8)} (addr : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ HmacSha256At F addr .full prk msg ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr 144 ∗ R) post) :
    Reaches onExit pc P post := by
  have huninit : HmacSha256At F addr .full prk msg ⊢ |==> ptsToUninit addr 144 := by
    dsimp only [HmacSha256At]
    refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, _, hpad⟩ => ?_
    have hlen := hmacSha256Bytes_length F prk msg pad hpad
    exact hlen ▸ ptsTo_uninit_of_full addr (hmacSha256Bytes F prk msg pad)
  exact Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R huninit) (bupd_frame_r _ R))) hk

/-! ## 2. `P124` `<HandshakeKeys>::derive` (`66` insns, `rfl`-identical to `Cli.ExtDepsProtocol3`) -/

/-- `HandshakeKeys::derive(secrets @ x0/x1, sret @ x8 : 100 B)` (`rfl`-identical to
`Cli.ExtDepsProtocol3.handshakeKeysDeriveSpec`). -/
@[expose] def handshakeKeysDeriveSpec
    (deriveKeys : List (BitVec 8) → List (BitVec 8) × ChainKey × List (BitVec 8))
    (heap : Nat → Nat → SepProp)
    (sretPtr secretsPtr : BitVec 64) (dqSec : Dfrac) (secretsBs : List (BitVec 8))
    (pa sa stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = secretsPtr ∧ rb.x1 = BitVec.ofNat 64 secretsBs.length ∧
      secretsBs.length < 2 ^ 61 ∧
      sretPtr.toNat % 4 = 0 ∧ sretPtr.toNat + 100 ≤ 2 ^ 64 ∧
      secretsPtr.toNat + secretsBs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 100 ∗ ptsTo secretsPtr dqSec secretsBs ∗ heap pa sa
  post := fun _ _ =>
    let (rk, ck, pqrKey) := deriveKeys secretsBs
    HandshakeKeysAt sretPtr .full rk ck pqrKey ∗ ptsTo secretsPtr dqSec secretsBs ∗ heap pa sa

#derive_abi_frames handshakeKeysDeriveSpec

private theorem fnSpecAt_of_forall_abiCallOk {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {spec : AtomSep.ABI.V2.CallSpec} {abiAt : MachineRegs → AbiSpec}
    (hStack : ∀ rb, (abiAt rb).stackNeed ≤ spec.sig.stackNeed)
    (hPre : ∀ rb, spec.pre (spec.sig.readArgs rb) ⊢ (abiAt rb).pre rb)
    (hPost : ∀ rb rb', (abiAt rb).post rb rb' ⊢ spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb'))
    (hOk : ∀ rb, AbiCallOk onExit entry ctx (abiAt rb) spec.sig.flavor) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit entry spec := by
  refine AtomSep.ABI.V2.fnSpecAt_of_abiCallOk (AbiCallOk.def_iff.mpr fun rb cap hsp hcap => ?_)
  have h1 := (AbiCallOk.def_iff.mp (hOk rb)) rb cap hsp (Nat.le_trans (hStack rb) hcap)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ h1)
  · exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre rb)))
  · intro pc'
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rb')))

private theorem ptsTo_len_lt_2_59 {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} :
    ptsTo addr dq bs ⊢ ⌜bs.length < 2 ^ 59⌝ ∗ ptsTo addr dq bs := by
  by_cases hnil : bs = []
  · rw [pure_eq_emp (by simp [hnil]), emp_sepConj]; exact Entails.rfl
  · refine AtomSep.assert_pure_left (Entails.trans (ptsTo_va_bound hnil) ?_)
    rw [← AtomSep.sepConj_emp ⌜_⌝]
    exact pure_sepConj_elim_left fun hva => by
      have : USER_VA_LIMIT = 2 ^ 48 := rfl
      rw [pure_eq_emp (by omega)]; exact Entails.rfl

private theorem frameChunks_ab0_align16 {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hab : ProofLib.Arm64.V4.FrameChunksAbLayout
      protoHandshakeKeysDerive_hints.frameSize protoHandshakeKeysDerive_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hab with ⟨entrySp, hsp, hab_eq⟩
  rw [hab_eq]
  change (entrySp + BitVec.ofInt 64 (-464)).toNat % 16 = 0
  bv_omega

private def ptsTo16s (addr : BitVec 64) (off : Nat) : List (BitVec 128) → SepProp
  | [] => emp
  | [v] => ptsTo (addr + BitVec.ofNat 64 off) .full (leBytes128 v)
  | v :: vs =>
    ptsTo (addr + BitVec.ofNat 64 off) .full (leBytes128 v) ∗ ptsTo16s addr (off + 16) vs

private theorem ptsTo16s_bupd_uninit (addr : BitVec 64) (off : Nat) (vs : List (BitVec 128))
    (h : vs.length * 16 ≤ 2 ^ 64) :
    ptsTo16s addr off vs ⊢ |==> ptsToUninit (addr + BitVec.ofNat 64 off) (vs.length * 16) := by
  induction vs generalizing off with
  | nil =>
    dsimp only [ptsTo16s, List.length, Nat.zero_mul]
    rw [AtomSep.ptsToUninit_zero]
    exact AtomSep.bupd_intro _
  | cons v vs ih =>
    cases vs with
    | nil =>
      dsimp only [ptsTo16s, List.length]
      exact AtomSep.Pure.leBytes128_length v ▸ ptsTo_uninit_of_full _ _
    | cons w ws =>
      dsimp only [ptsTo16s]
      have hlen_le : (w :: ws).length * 16 ≤ 2 ^ 64 :=
        Nat.le_trans (Nat.mul_le_mul_right 16 (Nat.le_succ _)) h
      have h1 : ptsTo (addr + BitVec.ofNat 64 off) .full (leBytes128 v) ⊢
          |==> ptsToUninit (addr + BitVec.ofNat 64 off) 16 :=
        AtomSep.Pure.leBytes128_length v ▸ ptsTo_uninit_of_full _ _
      have h2 := ih (off + 16) hlen_le
      refine Entails.trans (AtomSep.bupd_sep_pair h1 h2) (AtomSep.bupd_mono ?_)
      have hadd : (v :: w :: ws).length * 16 = 16 + (w :: ws).length * 16 := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hadd, ptsToUninit_add (hadd ▸ h),
          show (addr + BitVec.ofNat 64 off) + 16#64 = addr + BitVec.ofNat 64 (off + 16) by
            rw [BitVec.add_assoc]; exact congrArg (addr + ·) (BitVec.ofNat_add off 16).symm]
      exact Entails.rfl

private theorem ptsTo16s_cons_ne (addr : BitVec 64) (off : Nat) (v : BitVec 128)
    {vs : List (BitVec 128)} (hne : vs ≠ []) :
    ptsTo16s addr off (v :: vs) =
      ptsTo (addr + BitVec.ofNat 64 off) .full (leBytes128 v) ∗ ptsTo16s addr (off + 16) vs := by
  cases vs with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

private theorem split_16s_aux (addr : BitVec 64) (off base n : Nat) (bs : List (BitVec 8))
    (hlen : base + (n + 1) * 16 = bs.length) (hsz : (n + 1) * 16 ≤ 2 ^ 64) :
    ptsTo (addr + BitVec.ofNat 64 off) .full (bs.drop base) =
      ptsTo16s addr off ((List.range (n + 1)).map fun i => word128OfBytesLE bs (base + i * 16)) := by
  induction n generalizing off base with
  | zero =>
    dsimp only [List.range, List.range.loop, List.map, ptsTo16s]
    rw [Nat.zero_mul, Nat.add_zero]
    refine congrArg (ptsTo _ .full) ?_
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        List.take_of_length_le (by simp; omega)]
  | succ n ih =>
    have htake : (bs.drop base).take 16 = leBytes128 (word128OfBytesLE bs base) :=
      (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := base) (by omega)).symm
    have h16 : ((bs.drop base).take 16).length = 16 := by simp; omega
    have hrest : ((bs.drop base).drop 16).length = (n + 1) * 16 := by simp; omega
    have hsz' : (n + 1) * 16 ≤ 2 ^ 64 :=
      Nat.le_trans (Nat.mul_le_mul_right 16 (Nat.le_succ _)) hsz
    have hlen_add : ((bs.drop base).take 16).length + ((bs.drop base).drop 16).length ≤ 2 ^ 64 := by
      rw [h16, hrest]
      exact Nat.le_trans (Nat.le_of_eq (by omega : 16 + (n + 1) * 16 = (n + 1 + 1) * 16)) hsz
    conv_lhs => rw [← List.take_append_drop 16 (bs.drop base)]
    rw [ptsTo_append hlen_add, h16, htake, List.drop_drop,
        show (addr + BitVec.ofNat 64 off) + 16#64 = addr + BitVec.ofNat 64 (off + 16) by
          rw [BitVec.add_assoc]; exact congrArg (addr + ·) (BitVec.ofNat_add off 16).symm,
        ih (off + 16) (base + 16) (by omega) hsz']
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hmap : ((List.range (n + 1)).map ((fun i => word128OfBytesLE bs (base + i * 16)) ∘ Nat.succ)) =
        ((List.range (n + 1)).map fun i => word128OfBytesLE bs (base + 16 + i * 16)) := by
      refine List.map_congr_left fun i _ => ?_
      dsimp only [Function.comp_apply]
      rw [Nat.succ_mul, Nat.add_comm (i * 16) 16, ← Nat.add_assoc]
    rw [hmap, ptsTo16s_cons_ne _ _ _ (by simp), Nat.zero_mul]
    rfl

private theorem split_16s (addr : BitVec 64) (off n : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = (n + 1) * 16) (hsz : (n + 1) * 16 ≤ 2 ^ 64 := by decide) :
    ptsTo (addr + BitVec.ofNat 64 off) .full bs =
      ptsTo16s addr off ((List.range (n + 1)).map fun i => word128OfBytesLE bs (i * 16)) := by
  have h := split_16s_aux addr off 0 n bs (by omega) hsz
  simpa only [List.drop_zero, Nat.zero_add] using h

private theorem split_32_8_8_16 (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 32) :
    ptsTo addr .full bs =
      (ptsToU64 addr .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (addr + 8#64) .full (word64OfBytesLE bs 8) ∗
        ptsTo (addr + 16#64) .full (bs.drop 16)) := by
  have h0 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  have h1 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 8) (by omega)
  have heq : bs = leBytes64 (word64OfBytesLE bs 0) ++
      (leBytes64 (word64OfBytesLE bs 8) ++ bs.drop 16) := by
    rw [h0, h1, List.drop_zero]
    have hd : bs.drop 8 = (bs.drop 8).take 8 ++ bs.drop 16 := by
      conv_lhs => rw [← List.take_append_drop 8 (bs.drop 8), List.drop_drop]
    rw [← hd, List.take_append_drop]
  have hl8 : ∀ w, (leBytes64 w).length = 8 := fun _ => AtomSep.Pure.leBytes64_length _
  have h3 : (bs.drop 16).length = 16 := by simp [hlen]
  conv_lhs => rw [heq]
  rw [ptsTo_append (by simp [hl8, h3]), hl8, ptsTo_append (by simp [hl8, h3]), hl8]
  rw [show (addr + 8#64) + 8#64 = addr + 16#64 by bv_omega]
  rfl

private theorem uninit_100_split (addr : BitVec 64) :
    ptsToUninit addr 100 =
      (ptsToUninit addr 16 ∗ ptsToUninit (addr + 16#64) 16 ∗ ptsToUninit (addr + 32#64) 16 ∗
        ptsToUninit (addr + 48#64) 16 ∗ ptsToUninit (addr + 64#64) 16 ∗
        ptsToUninit (addr + 80#64) 16 ∗ ptsToUninit (addr + 96#64) 4) := by
  have step : ∀ (k r : Nat), 16 + r ≤ 2 ^ 64 →
      ptsToUninit (addr + BitVec.ofNat 64 k) (16 + r) =
        ptsToUninit (addr + BitVec.ofNat 64 k) 16 ∗ ptsToUninit (addr + BitVec.ofNat 64 (k + 16)) r := by
    intro k r h
    rw [ptsToUninit_add h, BitVec.add_assoc]
    exact congrArg (fun x => _ ∗ ptsToUninit (addr + x) r) (BitVec.ofNat_add k 16).symm
  rw [show addr = addr + BitVec.ofNat 64 0 by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero],
      show (100 : Nat) = 16 + 84 from rfl, step 0 84 (by decide),
      show (84 : Nat) = 16 + 68 from rfl, step 16 68 (by decide),
      show (68 : Nat) = 16 + 52 from rfl, step 32 52 (by decide),
      show (52 : Nat) = 16 + 36 from rfl, step 48 36 (by decide),
      show (36 : Nat) = 16 + 20 from rfl, step 64 20 (by decide),
      show (20 : Nat) = 16 + 4 from rfl, step 80 4 (by decide)]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

private theorem wpOps_load_w128_fast
    {P : ProofLib.Core.V5.MidProg} {ext : ProofLib.Arm64.V4.Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop}
    {addrVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List ProofLib.V4.Val}
    {k : List ProofLib.V4.Val → SepProp} {Pre F : SepProp} {a : BitVec 64} {dq : Dfrac} {v : BitVec 128}
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = a)
    (hPull : Pre ⊢ ptsTo a dq (leBytes128 v) ∗ F)
    (hCont : (ptsTo a dq (leBytes128 v) ∗ F) ⊢
      ProofLib.V4.wpOps
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest (.v128 v :: env) k) :
    Pre ⊢
      ProofLib.V4.wpOps
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) (.load .w128 addrVar :: rest) env k := by
  have hdec : ProofLib.V4.Val.decodeLE .w128 (leBytes128 v) = .v128 v := by
    simp [ProofLib.V4.Val.decodeLE, AtomSep.Pure.word128OfBytesLE_leBytes128]
  exact Entails.trans hPull
    (ProofLib.V4.Tactics.wpOps_load_ptsTo_erased
      (A := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      hAddr (AtomSep.Pure.leBytes128_length v) (hdec ▸ hCont))

private theorem ptsTo_pair16_eq (addr : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (h : off + 32 ≤ bs.length) :
    (ptsTo addr .full (leBytes128 (word128OfBytesLE bs off)) ∗
      ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE bs (off + 16)))) =
    ptsTo addr .full ((bs.drop off).take 32) := by
  have h1 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := off) (by omega)
  have h2 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := off + 16) (by omega)
  have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => AtomSep.Pure.leBytes128_length _
  have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 (leBytes128 (word128OfBytesLE bs off)).length := by
    rw [hl16]
  rw [h16, ← ptsTo_append (by rw [hl16, hl16]; decide)]
  refine congrArg (ptsTo addr .full) ?_
  rw [h1, h2]
  have hdrop : (bs.drop off).take 32 = (bs.drop off).take 16 ++ ((bs.drop off).drop 16).take 16 := by
    have hsplit := (List.take_append_drop 16 ((bs.drop off).take 32)).symm
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at hsplit
    simpa [List.drop_drop] using hsplit
  rw [hdrop, List.drop_drop]

private def deriveExtractV4 (F : ShaCompress) (shaInv : SepProp)
    (secretsPtr : BitVec 64) (dqSec : Dfrac) (secretsBs : List (BitVec 8)) :
    ProofLib.V4.V4CallSpec SepProp :=
  ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 5 1
    (fun xs => match xs with
      | [outPtr, s1, _s2, ikmPtr, ikmLen] =>
        ⌜s1 = 0#64 ∧ ikmPtr = secretsPtr ∧ ikmLen = BitVec.ofNat 64 secretsBs.length ∧
          outPtr.toNat % 4 = 0 ∧ outPtr.toNat + 176 ≤ 2 ^ 64 ∧
          secretsPtr.toNat + secretsBs.length ≤ 2 ^ 64 ∧ secretsBs.length < 2 ^ 59⌝ ∗
        ptsToUninit outPtr 176 ∗ ptsTo secretsPtr dqSec secretsBs ∗ shaInv
      | _ => ⌜False⌝)
    (fun xs _ => match xs with
      | [outPtr, _, _, _, _] =>
        let prk := hkdfExtractRawBytes F none secretsBs
        ptsTo outPtr .full prk ∗ HmacSha256Own F (outPtr + 32#64) prk [] ∗
          ptsTo secretsPtr dqSec secretsBs ∗ shaInv
      | _ => ⌜False⌝)

private def deriveExpandV4 (F : ShaCompress) (shaInv : SepProp)
    (infoPtr : BitVec 64) (prk : List (BitVec 8)) :
    ProofLib.V4.V4CallSpec SepProp :=
  ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 4 1
    (fun xs => match xs with
      | [hkdfPtr, infoCellPtr, okmPtr, lenVal] =>
        ⌜lenVal = 96#64 ∧ hkdfPtr.toNat % 4 = 0 ∧ hkdfPtr.toNat + 144 ≤ 2 ^ 64 ∧
          infoCellPtr.toNat + 16 ≤ 2 ^ 64 ∧ infoPtr.toNat + pqxdhInfoBytes.length ≤ 2 ^ 64 ∧
          okmPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗
        HmacSha256At F hkdfPtr .full prk [] ∗
        ptsToU64 infoCellPtr .full infoPtr ∗
        ptsToU64 (infoCellPtr + 8#64) .full (BitVec.ofNat 64 pqxdhInfoBytes.length) ∗
        ptsTo infoPtr .discarded pqxdhInfoBytes ∗
        ptsToUninit okmPtr 96 ∗ shaInv
      | _ => ⌜False⌝)
    (fun xs _ => match xs with
      | [hkdfPtr, infoCellPtr, okmPtr, _] =>
        HmacSha256At F hkdfPtr .full prk [] ∗
        ptsToU64 infoCellPtr .full infoPtr ∗
        ptsToU64 (infoCellPtr + 8#64) .full (BitVec.ofNat 64 pqxdhInfoBytes.length) ∗
        ptsTo infoPtr .discarded pqxdhInfoBytes ∗
        ptsTo okmPtr .full (hkdfExpand F prk pqxdhInfoBytes 96) ∗ shaInv
      | _ => ⌜False⌝)

private theorem derive_body_wp
    (P : ProofLib.Core.V5.MidProg) (ext : ProofLib.Arm64.V4.Arm64EnvCtx)
    (onExit : ProcessOutcome → Prop) (ctx : SepProp) [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp)
    (sretPtr secretsPtr infoPtr : BitVec 64) (dqSec : Dfrac) (secretsBs : List (BitVec 8))
    (x2 : BitVec 64) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (hP0 : P.fns 0 = none) (hP2 : P.fns 2 = none)
    (hSym1 : ext.symAddr 1 = infoPtr)
    (hExt0 : ext.calls 0 1 (deriveExtractV4 F shaInv secretsPtr dqSec secretsBs))
    (hExt2 : ext.calls 2 2 (deriveExpandV4 F shaInv infoPtr (hkdfExtractRawBytes F none secretsBs)))
    (hro : ctx ⊢ ctx ∗ (⌜infoPtr.toNat + 46 ≤ 2 ^ 64⌝ ∗ ptsTo infoPtr .discarded pqxdhInfoBytes))
    (hsec59 : secretsBs.length < 2 ^ 59)
    (hsret100 : sretPtr.toNat + 100 ≤ 2 ^ 64)
    (hsecBnd : secretsPtr.toNat + secretsBs.length ≤ 2 ^ 64)
    (hab16 : (ab 0).toNat % 16 = 0) :
    ((ptsToUninit sretPtr 100 ∗ ptsTo secretsPtr dqSec secretsBs ∗ shaInv) ∗ ctx) ∗
      ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoHandshakeKeysDerive_l2.allocas ab ⊢
    ProofLib.V4.wpFnTerm
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext { tlsBase := 0#64 }
        (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } protoHandshakeKeysDerive_l2 ab
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
          protoHandshakeKeysDerive_l2.allocas ab ∗
        ⌜rets = []⌝ ∗
        let (rk, ck, pqrKey) := pqxdhDeriveKeys F secretsBs
        HandshakeKeysAt sretPtr .full rk ck pqrKey ∗ ptsTo secretsPtr dqSec secretsBs ∗ shaInv))
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
          protoHandshakeKeysDerive_l2.allocas ab ∗
        ⌜rets = []⌝ ∗
        let (rk, ck, pqrKey) := pqxdhDeriveKeys F secretsBs
        HandshakeKeysAt sretPtr .full rk ck pqrKey ∗ ptsTo secretsPtr dqSec secretsBs ∗ shaInv))
      (fun o _ => onExit o)
      [.int .w64 sretPtr, .int .w64 secretsPtr, .int .w64 (BitVec.ofNat 64 secretsBs.length), .int .w64 x2] := by
  prog_alloca_split (ab 0) into [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 176]
  rw [sepConj_comm _ (⌜_⌝ ∗ _), sepConj_assoc]
  refine pure_sepConj_elim_left fun hab416 => ?_
  change (ab 0).toNat + 416 ≤ 2 ^ 64 at hab416
  prog_enter
  let retPost : SepProp :=
    |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
        [{ size := 416, align := 16 }] ab ∗
      ⌜([] : List ProofLib.V4.Val) = []⌝ ∗
      let (rk, ck, pqrKey) := pqxdhDeriveKeys F secretsBs
      HandshakeKeysAt sretPtr .full rk ck pqrKey ∗ ptsTo secretsPtr dqSec secretsBs ∗ shaInv)
  refine Entails.trans ?_
    (ProofLib.V4.wpOps_mono
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext { tlsBase := 0#64 }
        (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } ab (fun _ _ h => h) _ _ (k1 := fun _ => retPost) ?_)
  swap
  · intro _env'
    prog_steps
    exact Entails.rfl
  generalize hRetPost : retPost = QRet
  prog_steps
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
    (xs := [ab 0 + 240#64, 0#64, x2, secretsPtr, BitVec.ofNat 64 secretsBs.length])
    (F := ((ptsToUninit sretPtr 100 ∗ ctx) ∗
      ptsTo (ab 0) .full (leBytes128 0#128) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes128 0#128) ∗
      ptsTo (ab 0 + 32#64) .full (leBytes128 0#128) ∗
      ptsTo (ab 0 + 48#64) .full (leBytes128 0#128) ∗
      ptsTo (ab 0 + 64#64) .full (leBytes128 0#128) ∗
      ptsTo (ab 0 + 80#64) .full (leBytes128 0#128) ∗
      ptsToUninit (ab 0 + 96#64) 16 ∗ ptsToUninit (ab 0 + 112#64) 16 ∗
      ptsToUninit (ab 0 + 128#64) 16 ∗ ptsToUninit (ab 0 + 144#64) 16 ∗
      ptsToUninit (ab 0 + 160#64) 16 ∗ ptsToUninit (ab 0 + 176#64) 16 ∗
      ptsToUninit (ab 0 + 192#64) 16 ∗ ptsToUninit (ab 0 + 208#64) 16 ∗
      ptsToUninit (ab 0 + 224#64) 16))
    hP0 hExt0 rfl rfl ?_ fun _r0 => ?_
  · dsimp only [ProofLib.V4.Val.encodeLE]
    rw [pure_eq_emp ⟨rfl, rfl, rfl, by bv_omega, by bv_omega, hsecBnd, hsec59⟩, emp_sepConj]
    sep_cancel
  · dsimp only
    rw [show (ab 0 + 240#64) + 32#64 = ab 0 + 272#64 by bv_omega]
    dsimp only [HmacSha256Own, HmacSha256At]
    set prk := hkdfExtractRawBytes F none secretsBs
    refine Entails.trans (by sep_frame; exact Entails.rfl :
      _ ⊢ (∃ₛ bufPad, ⌜(ab 0 + 272#64).toNat % 4 = 0 ∧ (ab 0 + 272#64).toNat + 144 ≤ 2 ^ 64 ∧
        bufPad.length = 63⌝ ∗ ptsTo (ab 0 + 272#64) .full (hmacSha256Bytes F prk [] bufPad)) ∗ _) ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun bufPad => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hb144, hpad63⟩ => ?_
    have hhmac144 : (hmacSha256Bytes F prk [] bufPad).length = 144 :=
      hmacSha256Bytes_length F prk [] bufPad hpad63
    generalize hbs144 : hmacSha256Bytes F prk [] bufPad = bs144 at hhmac144 ⊢
    have hprk32 : prk.length = 32 := hkdfExtractRawBytes_length F none secretsBs
    rw [split_16s (ab 0) 272 8 bs144 hhmac144,
        split_32_8_8_16 (ab 0 + 240#64) prk hprk32,
        show (ab 0 + 240#64) + 8#64 = ab 0 + 248#64 by bv_omega,
        show (ab 0 + 240#64) + 16#64 = ab 0 + 256#64 by bv_omega]
    simp only [List.range, List.range.loop, List.map, ptsTo16s, Nat.reduceAdd, Nat.reduceMul]
    generalize hw0 : word128OfBytesLE bs144 0 = w0
    generalize hw1 : word128OfBytesLE bs144 16 = w1
    generalize hw2 : word128OfBytesLE bs144 32 = w2
    generalize hw3 : word128OfBytesLE bs144 48 = w3
    generalize hw4 : word128OfBytesLE bs144 64 = w4
    generalize hw5 : word128OfBytesLE bs144 80 = w5
    generalize hw6 : word128OfBytesLE bs144 96 = w6
    generalize hw7 : word128OfBytesLE bs144 112 = w7
    generalize hw8 : word128OfBytesLE bs144 128 = w8
    generalize hp0 : word64OfBytesLE prk 0 = p0
    generalize hp1 : word64OfBytesLE prk 8 = p1
    refine Entails.trans (by simp only [ptsTo16s, Nat.reduceAdd]; sep_cancel :
        _ ⊢
        (ptsTo16s (ab 0) 272 [w0, w1, w2, w3, w4, w5, w6, w7, w8] ∗
         ptsToU64 (ab 0 + 240#64) .full p0 ∗ ptsToU64 (ab 0 + 248#64) .full p1 ∗
         ptsToUninit (ab 0 + 96#64) 16 ∗ ptsToUninit (ab 0 + 112#64) 16 ∗
         ptsToUninit (ab 0 + 128#64) 16 ∗ ptsToUninit (ab 0 + 144#64) 16 ∗
         ptsToUninit (ab 0 + 160#64) 16 ∗ ptsToUninit (ab 0 + 176#64) 16 ∗
         ptsToUninit (ab 0 + 192#64) 16 ∗ ptsToUninit (ab 0 + 208#64) 16 ∗
         ptsToUninit (ab 0 + 224#64) 16) ∗
        (ptsTo (ab 0 + 256#64) .full (prk.drop 16) ∗ ptsTo secretsPtr dqSec secretsBs ∗ shaInv ∗
         ptsToUninit sretPtr 100 ∗ ctx ∗
         ptsTo (ab 0) .full (leBytes128 0#128) ∗
         ptsTo16s (ab 0) 16 [0#128, 0#128, 0#128, 0#128, 0#128])) ?_
    generalize hF1 : (ptsTo (ab 0 + 256#64) .full (prk.drop 16) ∗ ptsTo secretsPtr dqSec secretsBs ∗ shaInv ∗
         ptsToUninit sretPtr 100 ∗ ctx ∗
         ptsTo (ab 0) .full (leBytes128 0#128) ∗
         ptsTo16s (ab 0) 16 [0#128, 0#128, 0#128, 0#128, 0#128]) = F1
    simp only [ptsTo16s, Nat.reduceAdd]
    repeat (first
      | prog_pure
      | prog_store
      | (refine wpOps_load_w128_fast rfl (by sep_frame; exact Entails.rfl) ?_))
    dsimp only [ProofLib.V4.envGet, List.getD, ProofLib.V4.Val.as64, ProofLib.V4.Val.as128,
      ProofLib.V4.Val.encodeLE, ProofLib.Core.V5.progArch, ProofLib.Core.V5.midArch,
      ProofLib.Arm64.V4.arm64V4Arch]
    simp only [List.getElem?_cons_zero, Option.getD_some]
    rw [hSym1, ← hF1]
    have hpack_hmac :
        ptsTo16s (ab 0) 96 [w0, w1, w2, w3, w4, w5, w6, w7, w8] ⊢
        HmacSha256At F (ab 0 + 96#64) .full prk [] := by
      rw [← hw0, ← hw1, ← hw2, ← hw3, ← hw4, ← hw5, ← hw6, ← hw7, ← hw8]
      change ptsTo16s (ab 0) 96 ((List.range 9).map fun i => word128OfBytesLE bs144 (i * 16)) ⊢ _
      rw [← split_16s (ab 0) 96 8 bs144 hhmac144, ← hbs144]
      dsimp only [HmacSha256At]
      refine Entails.trans ?_ (sepExists_intro _ bufPad)
      rw [pure_eq_emp ⟨by bv_omega, by bv_omega, hpad63⟩, emp_sepConj]
      exact Entails.rfl
    refine Entails.trans (by sep_rw [hro]; sep_frame; exact Entails.rfl :
      _ ⊢ ⌜infoPtr.toNat + 46 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hinfoBnd => ?_
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1_bupd
      (xs := [ab 0 + 96#64, ab 0 + 240#64, ab 0, 96#64])
      (F := (ptsTo16s (ab 0) 272 [w0, w1, w2, w3, w4, w5, w6, w7, w8] ∗
        ptsTo (ab 0 + 256#64) .full (prk.drop 16) ∗
        ptsTo secretsPtr dqSec secretsBs ∗ ptsToUninit sretPtr 100 ∗ ctx))
      hP2 hExt2 rfl rfl ?_ fun _r1 => ?_
    · dsimp only
      have hinfoLen : pqxdhInfoBytes.length = 46 := rfl
      rw [pure_eq_emp ⟨rfl, by bv_omega, by bv_omega, by bv_omega, by omega, by bv_omega⟩, emp_sepConj,
          show (ab 0 + 240#64) + 8#64 = ab 0 + 248#64 by bv_omega,
          show BitVec.ofNat 64 pqxdhInfoBytes.length = 46#64 from rfl]
      have hun96 := ptsTo16s_bupd_uninit (ab 0) 0 [0#128, 0#128, 0#128, 0#128, 0#128, 0#128]
        (by simp only [List.length_cons, List.length_nil]; decide)
      simp only [ptsTo16s, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] at hun96
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hun96
      simp only [ptsTo16s, Nat.reduceAdd] at hpack_hmac ⊢
      refine Entails.trans (by sep_rw [hpack_hmac]; sep_frame; exact Entails.rfl :
        _ ⊢ (ptsTo (ab 0) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 16#64) .full (leBytes128 0#128) ∗
          ptsTo (ab 0 + 32#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 48#64) .full (leBytes128 0#128) ∗
          ptsTo (ab 0 + 64#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 80#64) .full (leBytes128 0#128)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hun96) (Entails.trans (bupd_frame_r _ _) ?_)
      refine AtomSep.bupd_mono ?_
      dsimp only [ptsToU64]
      sep_cancel
    · dsimp only
      set okm := hkdfExpand F prk pqxdhInfoBytes 96
      have hokm96 : okm.length = 96 := hkdfExpand_96_length F prk pqxdhInfoBytes
      dsimp only [HmacSha256At]
      refine Entails.trans (by sep_frame; exact Entails.rfl :
        _ ⊢ (∃ₛ bufPad2, ⌜(ab 0 + 96#64).toNat % 4 = 0 ∧ (ab 0 + 96#64).toNat + 144 ≤ 2 ^ 64 ∧
          bufPad2.length = 63⌝ ∗ ptsTo (ab 0 + 96#64) .full (hmacSha256Bytes F prk [] bufPad2)) ∗ _) ?_
      rw [AtomSep.sepExists_sepConj_left]
      refine sepExists_elim fun bufPad2 => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨_, _, hpad2⟩ => ?_
      have hhmac2 : (hmacSha256Bytes F prk [] bufPad2).length = 144 :=
        hmacSha256Bytes_length F prk [] bufPad2 hpad2
      generalize hbs2 : hmacSha256Bytes F prk [] bufPad2 = bs2 at hhmac2 ⊢
      have hpair16 : (leBytes64 infoPtr ++ leBytes64 (BitVec.ofNat 64 pqxdhInfoBytes.length)).length = 16 := by
        simp [AtomSep.Pure.leBytes64_length]
      have hdrop16 : (prk.drop 16).length = 16 := by simp [hprk32]
      have hpair_eq :
          leBytes64 infoPtr ++ leBytes64 (BitVec.ofNat 64 pqxdhInfoBytes.length) =
            leBytes128 (word128OfBytesLE (leBytes64 infoPtr ++ leBytes64 (BitVec.ofNat 64 pqxdhInfoBytes.length)) 0) := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
            List.take_of_length_le (Nat.le_of_eq hpair16)]
      have hdrop_eq : prk.drop 16 = leBytes128 (word128OfBytesLE (prk.drop 16) 0) := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
            List.take_of_length_le (Nat.le_of_eq hdrop16)]
      have hokm_split := split_16s (ab 0) 0 5 okm hokm96
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hokm_split
      rw [hokm_split, uninit_100_split sretPtr,
          split_16s (ab 0) 96 8 bs2 hhmac2,
          ← sepConj_assoc (ptsToU64 (ab 0 + 240#64) _ _), ptsToU64_pair_eq, hpair_eq, hdrop_eq]
      simp only [List.range, List.range.loop, List.map, ptsTo16s, Nat.reduceAdd, Nat.reduceMul]
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      generalize ho0 : word128OfBytesLE okm 0 = o0
      generalize ho1 : word128OfBytesLE okm 16 = o1
      generalize ho2 : word128OfBytesLE okm 32 = o2
      generalize ho3 : word128OfBytesLE okm 48 = o3
      generalize ho4 : word128OfBytesLE okm 64 = o4
      generalize ho5 : word128OfBytesLE okm 80 = o5
      generalize hu0 : word128OfBytesLE bs2 0 = u0
      generalize hu1 : word128OfBytesLE bs2 16 = u1
      generalize hu2 : word128OfBytesLE bs2 32 = u2
      generalize hu3 : word128OfBytesLE bs2 48 = u3
      generalize hu4 : word128OfBytesLE bs2 64 = u4
      generalize hu5 : word128OfBytesLE bs2 80 = u5
      generalize hu6 : word128OfBytesLE bs2 96 = u6
      generalize hu7 : word128OfBytesLE bs2 112 = u7
      generalize hu8 : word128OfBytesLE bs2 128 = u8
      generalize hz0 : word128OfBytesLE (leBytes64 infoPtr ++ leBytes64 (BitVec.ofNat 64 pqxdhInfoBytes.length)) 0 = z0
      generalize hz1 : word128OfBytesLE (prk.drop 16) 0 = z1
      refine Entails.trans (by simp only [ptsTo16s, Nat.reduceAdd]; sep_cancel :
        _ ⊢
        (ptsTo (ab 0) .full (leBytes128 o0) ∗
         ptsTo16s (ab 0) 16 [o1, o2, o3, o4, o5, u0, u1, u2, u3, u4, u5, u6, u7, u8,
           z0, z1, w0, w1, w2, w3, w4, w5, w6, w7, w8] ∗
         ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗
         ptsToUninit (sretPtr + 32#64) 16 ∗ ptsToUninit (sretPtr + 48#64) 16 ∗
         ptsToUninit (sretPtr + 64#64) 16 ∗ ptsToUninit (sretPtr + 80#64) 16 ∗
         ptsToUninit (sretPtr + 96#64) 4) ∗
        (ptsTo infoPtr .discarded pqxdhInfoBytes ∗ shaInv ∗
         ptsTo secretsPtr dqSec secretsBs ∗ ctx)) ?_
      generalize hF2 : (ptsTo infoPtr .discarded pqxdhInfoBytes ∗ shaInv ∗
         ptsTo secretsPtr dqSec secretsBs ∗ ctx) = F2
      simp only [ptsTo16s, Nat.reduceAdd]
      repeat (first
        | prog_pure
        | prog_store
        | (refine wpOps_load_w128_fast rfl (by sep_frame; exact Entails.rfl) ?_))
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.envGet, List.getD, ProofLib.V4.Val.as64,
        ProofLib.V4.Val.as128, ProofLib.V4.Val.encodeLE]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      rw [← hRetPost, ← hF2]
      dsimp only [retPost]
      rw [ProofLib.Core.V5.midAllocaRes_singleton]
      change _ ⊢ |==> ((⌜(ab 0).toNat + 416 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 416 ∗ emp) ∗
        ⌜([] : List ProofLib.V4.Val) = []⌝ ∗ _)
      rw [pure_eq_emp hab416, emp_sepConj, AtomSep.sepConj_emp, pure_eq_emp rfl, emp_sepConj]
      have hreclaim := ptsTo16s_bupd_uninit (ab 0) 0
        [o0, o1, o2, o3, o4, o5,
         0#128, 0#128, 0#128, 0#128, u4, u5, u6, u7, u8,
         o0, o1, o2, o3, o4, o5, w4, w5, w6, w7, w8]
        (by simp only [List.length_cons, List.length_nil]; decide)
      simp only [ptsTo16s, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] at hreclaim
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hreclaim
      have hprk_eq : prk = hkdfExtract F none secretsBs := rfl
      have hokm_eq : okm = hkdfExpand F prk pqxdhInfoBytes 96 := rfl
      have hrk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm96]; omega
      have hck32 : ((okm.drop 32).take 32).length = 32 := by
        rw [List.length_take, List.length_drop, hokm96]; omega
      have hpqr32 : ((okm.drop 64).take 32).length = 32 := by
        rw [List.length_take, List.length_drop, hokm96]; omega
      have hsret_pack :
          (ptsTo sretPtr .full (leBytes128 o0) ∗ ptsTo (sretPtr + 16#64) .full (leBytes128 o1) ∗
           ptsTo (sretPtr + 32#64) .full (leBytes128 o4) ∗ ptsTo (sretPtr + 48#64) .full (leBytes128 o5) ∗
           ptsTo (sretPtr + 64#64) .full (leBytes128 o2) ∗ ptsTo (sretPtr + 80#64) .full (leBytes128 o3) ∗
           ptsTo (sretPtr + 96#64) .full (leBytes32 0#32)) ⊢
          HandshakeKeysAt sretPtr .full
            (pqxdhDeriveKeys F secretsBs).1 (pqxdhDeriveKeys F secretsBs).2.1
            (pqxdhDeriveKeys F secretsBs).2.2 := by
        dsimp only [pqxdhDeriveKeys, hkdf, HandshakeKeysAt, ChainKeyAt]
        rw [← hprk_eq, ← hokm_eq,
            pure_eq_emp ⟨hsret100, hrk32, hpqr32⟩, emp_sepConj,
            pure_eq_emp (by bv_omega : (sretPtr + 0x40#64).toNat + 36 ≤ 2 ^ 64), emp_sepConj,
            keyToBytes32_bytesToKey32 hck32,
            show (sretPtr + 0x40#64) + 0x20#64 = sretPtr + 96#64 by bv_omega,
            ← ho0, ← ho1, ← ho2, ← ho3, ← ho4, ← ho5]
        have hr := ptsTo_pair16_eq sretPtr okm 0 (by omega)
        have hc := ptsTo_pair16_eq (sretPtr + 64#64) okm 32 (by omega)
        have hp := ptsTo_pair16_eq (sretPtr + 32#64) okm 64 (by omega)
        rw [List.drop_zero] at hr
        rw [show (sretPtr + 64#64) + 16#64 = sretPtr + 80#64 by bv_omega] at hc
        rw [show (sretPtr + 32#64) + 16#64 = sretPtr + 48#64 by bv_omega] at hp
        rw [← hr, ← hc, ← hp]
        dsimp only [ptsToU32]
        sep_cancel
      refine Entails.trans (by simp only [ptsTo16s, Nat.reduceAdd]; sep_frame; exact Entails.rfl :
        _ ⊢ (ptsTo (ab 0) .full (leBytes128 o0) ∗
          ptsTo16s (ab 0) 16 [o1, o2, o3, o4, o5,
            0#128, 0#128, 0#128, 0#128, u4, u5, u6, u7, u8,
            o0, o1, o2, o3, o4, o5, w4, w5, w6, w7, w8]) ∗ _) ?_
      simp only [ptsTo16s, Nat.reduceAdd]
      refine Entails.trans (sepConj_mono_left _ hreclaim) (Entails.trans (bupd_frame_r _ _) ?_)
      refine AtomSep.bupd_mono ?_
      sep_rw [hsret_pack]
      sep_cancel

theorem handshake_keys_derive_atom_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (sretPtr secretsPtr : BitVec 64) (dqSec : Dfrac) (secretsBs : List (BitVec 8))
    (pa sa stackNeed : Nat)
    (hstack : 464 + 5120 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hder : ctx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr handshakeKeysDeriveAtom.id) ctx
      (handshakeKeysDeriveSpec (pqxdhDeriveKeys F) heap sretPtr secretsPtr dqSec secretsBs
        pa sa stackNeed) := by
  let prk := hkdfExtractRawBytes F none secretsBs
  let infoPtr := pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  let symAddr : ProofLib.V4.SymId → BitVec 64
    | 0 => pl.atomAddr hkdfExtractAtom.id
    | 1 => infoPtr
    | 2 => pl.atomAddr hkdfExpandMultiInfoAtom.id
    | _ => pl.atomAddr handshakeKeysDeriveAtom.id
  let stackOf : ProofLib.V4.SymId → Nat
    | 0 => 5120
    | 2 => 5120
    | _ => 464 + 5120
  let extractV4 := deriveExtractV4 F (heap pa sa) secretsPtr dqSec secretsBs
  let expandV4 := deriveExpandV4 F (heap pa sa) infoPtr prk
  let ext := ((ProofLib.Arm64.V4.Arm64EnvCtx.empty symAddr protoHandshakeKeysDerive_ccTable)
    |>.withCall 0 1 extractV4)
    |>.withCall 2 2 expandV4
  have hFnExtract :
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (ext.symAddr 0)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 5 1 5120 .sysv) extractV4) := by
    refine fnSpecAt_of_forall_abiCallOk
      (abiAt := fun rb => hkdfExtractSpec F (heap pa sa) rb.x0 0#64 secretsPtr .full dqSec none secretsBs)
      (fun _ => by dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, hkdfExtractSpec, AtomSep.ABI.V2.CallSig.c]; omega)
      (fun rb => ?_) (fun rb rb' => ?_)
      (fun rb => hkdf_extract_atom_ok F (heap pa sa) rb.x0 0#64 secretsPtr .full dqSec none secretsBs
        hcrypto hpl.no_veneers hsha256 hmemcpy hmemset)
    · dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, extractV4, deriveExtractV4,
        ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList,
        AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.RegLoc.read,
        ProofLib.Arm64.V4.abiValToVal, List.map, hkdfExtractSpec, HkdfSaltRegs, HkdfSaltMem]
      refine pure_sepConj_elim_left fun ⟨hs1, hikm, hlen, hal, h176, hbnd, h59⟩ => ?_
      rw [pure_eq_emp ⟨rfl, hs1, hikm, hlen, hal, h176, hbnd, h59⟩, emp_sepConj, emp_sepConj]
      exact Entails.rfl
    · dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, extractV4, deriveExtractV4,
        ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList,
        AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.readRets,
        AtomSep.ABI.V2.RegLoc.read, ProofLib.Arm64.V4.abiValToVal, List.map, hkdfExtractSpec, HkdfSaltMem]
      rw [emp_sepConj]
      exact Entails.rfl
  have hFnExpand :
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (ext.symAddr 2)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 4 1 5120 .sysv) expandV4) := by
    refine fnSpecAt_of_forall_abiCallOk
      (abiAt := fun rb => hkdfExpandMultiInfoSpec F (heap pa sa) rb.x0 rb.x1 infoPtr rb.x2
        .full .full .discarded prk pqxdhInfoBytes 96)
      (fun _ => by dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, hkdfExpandMultiInfoSpec, AtomSep.ABI.V2.CallSig.c]; omega)
      (fun rb => ?_) (fun rb rb' => ?_)
      (fun rb => hkdf_expand_multi_info_atom_ok F (heap pa sa) rb.x0 rb.x1 infoPtr rb.x2
        .full .full .discarded prk pqxdhInfoBytes 96 hcrypto hpl.no_veneers hsha256 hmemcpy hmemset)
    · dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, expandV4, deriveExpandV4,
        ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList,
        AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.RegLoc.read,
        ProofLib.Arm64.V4.abiValToVal, List.map, hkdfExpandMultiInfoSpec]
      refine pure_sepConj_elim_left fun ⟨hlen, hal, h144, h16, hinfo, h96⟩ => ?_
      have hinfo59 : pqxdhInfoBytes.length < 2 ^ 59 := by decide
      rw [pure_eq_emp ⟨rfl, rfl, rfl, hlen, by decide, by decide, hal, h144, h16, hinfo, hinfo59, h96⟩,
        emp_sepConj]
      exact Entails.rfl
    · dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, expandV4, deriveExpandV4,
        ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList,
        AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.readRets,
        AtomSep.ABI.V2.RegLoc.read, ProofLib.Arm64.V4.abiValToVal, List.map, hkdfExpandMultiInfoSpec]
      exact Entails.rfl
  have hExt : ProofLib.Arm64.V5.Arm64ExtSound onExit ctx ext stackOf .sysv :=
    ProofLib.Arm64.V5.arm64ExtSound_withCall
      (ProofLib.Arm64.V5.arm64ExtSound_withCall
        (ProofLib.Arm64.V5.arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv)
          symAddr protoHandshakeKeysDerive_ccTable stackOf)
        (cc := ProofLib.Arm64.V4.aapcs64CallConv 5 1 0 0 false)
        (sig := AtomSep.ABI.V2.CallSig.c 5 1 5120 .sysv) rfl rfl hFnExtract)
      (cc := ProofLib.Arm64.V4.aapcs64CallConv 4 1 0 0 false)
      (sig := AtomSep.ABI.V2.CallSig.c 4 1 5120 .sysv) rfl rfl hFnExpand
  let mf : ProofLib.Core.V5.MidFn :=
    { fn := protoHandshakeKeysDerive_l2
      cc := 0
      abPred := ProofLib.Arm64.V4.FrameChunksAbLayout
        protoHandshakeKeysDerive_hints.frameSize protoHandshakeKeysDerive_hints.chunks }
  let P : ProofLib.Core.V5.MidProg := ProofLib.Core.V5.MidProg.add ProofLib.Core.V5.MidProg.empty 3 mf
  have hcode : ctx ⊢ CodeAtomLoaded handshakeKeysDeriveAtom pl :=
    Entails.trans hder (by unfold ProtocolHandshakeKeysDeriveCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded handshakeKeysDeriveAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers handshakeKeysDeriveAtom.id))
  have hro := intro_ro_pqxdhInfo_of_ro (Entails.trans hder (by unfold ProtocolHandshakeKeysDeriveCtx; sep_cancel))
  have hLinked : ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine ProofLib.Arm64.V5.arm64ProgLinked_add (ProofLib.Arm64.V5.arm64ProgLinked_empty hExt) rfl
      fun envCtx hSym hInd hCc hCalls => ?_
    refine protoHandshakeKeysDerive_lowerSoundWith onExit pl ctx envCtx 5120 (fun _ => 5120)
      hcode hven (fun _ _ => Nat.le_refl _) ?_ ?_
    · intro desc calleeCc sig spec hMem hCcL hSig hCall
      simp only [protoHandshakeKeysDerive_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      have hres : ∀ id, pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := fun _ => by
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
      rcases hMem with rfl | rfl
      · exact ⟨rfl, by rw [hres]; exact hCalls 0 1 calleeCc sig spec hCcL hSig hCall⟩
      · exact ⟨rfl, by rw [hres]; exact hCalls 2 2 calleeCc sig spec hCcL hSig hCall⟩
    · intro symDesc hMem
      simp only [protoHandshakeKeysDerive_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl
      rw [hSym]
      dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
        ext, symAddr, infoPtr]
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
      rfl
  let deriveV4 : ProofLib.V4.V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => match args with
        | [v8, v0, v1, v2] => match v8, v0, v1, v2 with
          | .int .w64 x8, .int .w64 x0, .int .w64 x1, .int .w64 _x2 =>
            ⌜x8 = sretPtr ∧ x0 = secretsPtr ∧ x1 = BitVec.ofNat 64 secretsBs.length ∧
              secretsBs.length < 2 ^ 59 ∧
              sretPtr.toNat % 4 = 0 ∧ sretPtr.toNat + 100 ≤ 2 ^ 64 ∧
              secretsPtr.toNat + secretsBs.length ≤ 2 ^ 64⌝ ∗
            ptsToUninit sretPtr 100 ∗ ptsTo secretsPtr dqSec secretsBs ∗ heap pa sa
          | _, _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = []⌝ ∗
        let (rk, ck, pqrKey) := pqxdhDeriveKeys F secretsBs
        HandshakeKeysAt sretPtr .full rk ck pqrKey ∗ ptsTo secretsPtr dqSec secretsBs ∗ heap pa sa }
  have hV4Ok : AbiCallOk onExit (pl.atomAddr handshakeKeysDeriveAtom.id) ctx
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec protoHandshakeKeysDerive_cc (464 + 5120) deriveV4) .sysv := by
    refine ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_ctx (sym := 3) (ccId := 0) (tp := 0#64)
      hLinked rfl rfl fun args => ?_
    have hBad : ∀ a, deriveV4.pre a = ⌜False⌝ →
        (ctx ∗ deriveV4.pre a) ⊢
          ProofLib.Core.V5.wpProgCall ProofLib.Arm64.V4.arm64V4Arch .erased P ext { tlsBase := 0#64 }
            (fun o _ => onExit o) 3 0 a (deriveV4.post a) := by
      intro a h; rw [h, sepConj_comm]; exact pure_sepConj_elim_left False.elim
    rcases args with _ | ⟨v8, _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩⟩ <;> try exact hBad _ rfl
    rcases v8 with ⟨wt8, x8⟩ | _ | _ <;> try exact hBad _ rfl
    cases wt8 <;> try exact hBad _ rfl
    rcases v0 with ⟨wt0, x0⟩ | _ | _ <;> try exact hBad _ rfl
    cases wt0 <;> try exact hBad _ rfl
    rcases v1 with ⟨wt1, x1⟩ | _ | _ <;> try exact hBad _ rfl
    cases wt1 <;> try exact hBad _ rfl
    rcases v2 with ⟨wt2, x2⟩ | _ | _ <;> try exact hBad _ rfl
    cases wt2 <;> try exact hBad _ rfl
    dsimp only [deriveV4]
    rw [sepConj_comm ctx _, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hsec59, _hsretAl, hsret100, hsecBnd⟩ => ?_
    subst hx8 hx0 hx1
    prog_inline
    intro ab hab
    dsimp only [List.map]
    exact derive_body_wp P ext onExit ctx F (heap pa sa) x8 x0 infoPtr dqSec secretsBs x2 ab
      rfl rfl rfl
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
      hro hsec59 hsret100 hsecBnd (frameChunks_ab0_align16 hab)
  refine AbiCallOk.conseq
    (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec protoHandshakeKeysDerive_cc (464 + 5120) deriveV4)
    hstack (fun rb => ?_) (fun rb rb' => ?_) hV4Ok
  · change (handshakeKeysDeriveSpec (pqxdhDeriveKeys F) heap sretPtr secretsPtr dqSec secretsBs
      pa sa stackNeed).pre rb ⊢ deriveV4.pre [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2]
    dsimp only [handshakeKeysDeriveSpec, deriveV4]
    refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, _, hsretAl, hsret100, hsecBnd⟩ => ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ ptsTo_len_lt_2_59)) ?_
    refine Entails.trans (by sep_frame :
      ptsToUninit sretPtr 100 ∗ (⌜secretsBs.length < 2 ^ 59⌝ ∗ ptsTo secretsPtr dqSec secretsBs) ∗ heap pa sa ⊢
      ⌜secretsBs.length < 2 ^ 59⌝ ∗ ptsToUninit sretPtr 100 ∗ ptsTo secretsPtr dqSec secretsBs ∗ heap pa sa) ?_
    refine pure_sepConj_elim_left fun hsec59 => ?_
    rw [pure_eq_emp ⟨hx8, hx0, hx1, hsec59, hsretAl, hsret100, hsecBnd⟩, emp_sepConj]
    exact Entails.rfl
  · change deriveV4.post [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [] ⊢
      (handshakeKeysDeriveSpec (pqxdhDeriveKeys F) heap sretPtr secretsPtr dqSec secretsBs
        pa sa stackNeed).post rb rb'
    dsimp only [handshakeKeysDeriveSpec, deriveV4]
    rw [pure_eq_emp rfl, emp_sepConj]
    exact Entails.rfl

theorem handshake_keys_derive_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (sretPtr secretsPtr : BitVec 64) (dqSec : Dfrac) (secretsBs : List (BitVec 8))
    (pa sa stackNeed : Nat)
    (hstack : 464 + 5120 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr handshakeKeysDeriveAtom.id) ctx
      (handshakeKeysDeriveSpec (pqxdhDeriveKeys F) heap sretPtr secretsPtr dqSec secretsBs
        pa sa stackNeed) :=
  handshake_keys_derive_atom_of_ctx_ok F heap sretPtr secretsPtr dqSec secretsBs pa sa stackNeed
    hstack hpl (Entails.trans hrat protocolRatchetPqxdhCtx_to_handshakeKeysDerive)
    hcrypto hrt hsha256 hmemset

theorem handshake_keys_derive_sym_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (sretPtr secretsPtr : BitVec 64) (dqSec : Dfrac) (secretsBs : List (BitVec 8))
    (pa sa stackNeed : Nat)
    (hstack : 464 + 5120 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hder : ctx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr handshakeKeysDeriveSym) ctx
      (handshakeKeysDeriveSpec (pqxdhDeriveKeys F) heap sretPtr secretsPtr dqSec secretsBs
        pa sa stackNeed) := by
  unfold handshakeKeysDeriveSym
  rw [hpl.sym_40]
  exact handshake_keys_derive_atom_of_ctx_ok F heap sretPtr secretsPtr dqSec secretsBs pa sa
    stackNeed hstack hpl hder hcrypto hrt hsha256 hmemset

theorem handshake_keys_derive_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (sretPtr secretsPtr : BitVec 64) (dqSec : Dfrac) (secretsBs : List (BitVec 8))
    (pa sa stackNeed : Nat)
    (hstack : 464 + 5120 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr handshakeKeysDeriveSym) ctx
      (handshakeKeysDeriveSpec (pqxdhDeriveKeys F) heap sretPtr secretsPtr dqSec secretsBs
        pa sa stackNeed) :=
  handshake_keys_derive_sym_of_ctx_ok F heap sretPtr secretsPtr dqSec secretsBs pa sa stackNeed
    hstack hpl (Entails.trans hrat protocolRatchetPqxdhCtx_to_handshakeKeysDerive)
    hcrypto hrt hsha256 hmemset

/-! ## 3. `P122` `<Pqxdh as Handshake>::accept` Result Layout & `AbiSpec` -/

/-- `104 = 0x68`-byte `Result<HandshakeKeys, SignalProtocolError>` returned at `x8` by
`<Pqxdh as Handshake>::accept`. -/
@[expose] def PqxdhAcceptResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))) : SepProp :=
  match res with
  | .ok (rk, ck, pqrKey) =>
    ⌜sretPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
    ptsToU32 sretPtr dq 0#32 ∗
    HandshakeKeysAt (sretPtr + 4#64) dq rk ck pqrKey
  | .error err =>
    ∃ₛ pad4 tail48 : List (BitVec 8),
      ⌜sretPtr.toNat + 104 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧ tail48.length = 48⌝ ∗
      ptsToU32 sretPtr dq 1#32 ∗
      ptsTo (sretPtr + 4#64) dq pad4 ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x38#64) dq tail48

/-- Terminating `AbiSpec` for `<Pqxdh as Handshake>::accept(params @ x0, sret @ x8 : 104 B)`. -/
@[expose] def pqxdhAcceptSpec (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = paramsPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      (pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        Kyber1024DecapsTerminates kpkSec) ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗
    RecipientParamsOwn block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
    RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PqxdhAcceptResultOwn block sretPtr .full
        (pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp) ∗
      RecipientParamsOwn block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
      heap pa sa

#derive_abi_frames pqxdhAcceptSpec

end LibsignalBinary.Proofs.Protocol.Pqxdh2
