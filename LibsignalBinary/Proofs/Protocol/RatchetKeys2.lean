/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5RootKeyCreateChainDecomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `RootKey::create_chain` & Shared HKDF Helpers (`Protocol.RatchetKeys2`)

Proves `0-sorry` `AbiCallOk` contracts for `RootKey::create_chain` (`P110`) via **ProofLib V5**
Tier 0 `MidProg` (`GeneratedLean.VDec.ProtoV5RootKeyCreateChainDecomp`) and exports shared
deallocation and 144-byte HMAC copy helpers for `Protocol.RatchetKeys` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.RatchetKeys2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk MachineRegs Dfrac SepProp SepPersistent Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noVeneers)
open CryptoGames.HKDF (hkdfExpand)
open CryptoGames.Ratchet (whisperRatchetInfo)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey ChainKey SignalProtocolError)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memsetUninitSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolCryptoCtx ProtocolRatchetPqxdhCtx
  ProtocolMergedRoCtx subtleBlackBoxDalekSym
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolRootKeyCreateChainCtx protocolRatchetPqxdhCtx_to_rootKeyCreateChain
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord SpeRuntimeVal SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorOwn
  RustBoxSliceOwn PublicKeyAt PrivateKeyAt ChainKeyAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  subtleBlackBoxU8Spec hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurveAgreementResultOwn privateKeyCalculateAgreementSym privateKeyCalculateAgreementSpec
  private_key_calculate_agreement_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  hmacSha256Bytes hmacSha256Bytes_length HmacSha256At HmacSha256Own
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractAtom hkdfExtractRawBytes hkdfExtractRawBytes_length HkdfSaltMem
  hkdfExtractSpec hkdf_extract_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  rootKeyCreateChainAtom rootKeyCreateChainSym CreateChainResultOwn createChainEval
  hkdfExpand_length_64 keyToBytes32_bytesToKey32_of_len32 leBytes128_pair_of_len32
)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom)
open ProofLib.V4 (SymId V4CallSpec Val)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch FrameChunksAbLayout aapcs64Sret)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidFn MidProg wpProgCall wpProgCall_enter)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ExtSound_empty arm64ExtSound_withCall
  arm64ExtSound_withCall_abiCallOk_gpr arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_ctx abiCallOk_seam_fnSpecAt mkV4SretSpec
  midAllocaRes_arm64_eq allocaRes_extract_bounds
)
open GeneratedLean.VDec.ProtoV5RootKeyCreateChainDecomp (
  protoRootKeyCreateChain_cc protoRootKeyCreateChain_ccTable protoRootKeyCreateChain_hints
  protoRootKeyCreateChain_l2 protoRootKeyCreateChain_lowerSoundWith
)

/-! ## 0. Shared Deallocation, `.rodata`, & Byte-Split Helpers -/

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

theorem ptsTo_bytes32_split16 (addr : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo addr .full bs =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  conv_lhs => rw [← leBytes128_pair_of_len32 h]
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]),
      show (leBytes128 (word128OfBytesLE bs 0)).length = 16 by simp [AtomSep.Pure.leBytes128_length]]

/-- Split any 144-byte `ptsTo` into 9 contiguous 16-byte `ptsToU128` chunks (shared with `RatchetKeys3`). -/
theorem ptsTo_split144_u128 (addr : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 144) :
    ptsTo addr .full bs =
      (ptsToU128 addr .full (word128OfBytesLE bs 0) ∗
       ptsToU128 (addr + 16#64) .full (word128OfBytesLE bs 16) ∗
       ptsToU128 (addr + 32#64) .full (word128OfBytesLE bs 32) ∗
       ptsToU128 (addr + 48#64) .full (word128OfBytesLE bs 48) ∗
       ptsToU128 (addr + 64#64) .full (word128OfBytesLE bs 64) ∗
       ptsToU128 (addr + 80#64) .full (word128OfBytesLE bs 80) ∗
       ptsToU128 (addr + 96#64) .full (word128OfBytesLE bs 96) ∗
       ptsToU128 (addr + 112#64) .full (word128OfBytesLE bs 112) ∗
       ptsToU128 (addr + 128#64) .full (word128OfBytesLE bs 128)) := by
  have hslice : ∀ (k : Nat), k + 16 ≤ 144 →
      leBytes128 (word128OfBytesLE bs k) = (bs.drop k).take 16 := fun k hk =>
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have hjoin : bs = (bs.drop 0).take 16 ++ (bs.drop 16).take 16 ++ (bs.drop 32).take 16 ++
      (bs.drop 48).take 16 ++ (bs.drop 64).take 16 ++ (bs.drop 80).take 16 ++
      (bs.drop 96).take 16 ++ (bs.drop 112).take 16 ++ (bs.drop 128).take 16 := by
    have hstep : ∀ k n, k + n ≤ 144 →
        (bs.drop k).take n ++ bs.drop (k + n) = bs.drop k := fun k n _ => by
      rw [← List.drop_drop, List.take_append_drop]
    have h128 : (bs.drop 128).take 16 = bs.drop 128 := List.take_of_length_le (by simp [h])
    simp only [List.append_assoc, h128, hstep 112 16 (by omega), hstep 96 16 (by omega),
      hstep 80 16 (by omega), hstep 64 16 (by omega), hstep 48 16 (by omega),
      hstep 32 16 (by omega), hstep 16 16 (by omega), List.drop_zero, List.take_append_drop]
  unfold ptsToU128
  conv_lhs => rw [hjoin]
  simp only [List.append_assoc, ← hslice 0 (by omega), ← hslice 16 (by omega),
    ← hslice 32 (by omega), ← hslice 48 (by omega), ← hslice 64 (by omega),
    ← hslice 80 (by omega), ← hslice 96 (by omega), ← hslice 112 (by omega), ← hslice 128 (by omega)]
  repeat (rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]
          try rw [BitVec.add_assoc]
          try simp only [BitVec.reduceAdd])

private theorem whisperRatchet_ro_bytes :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.bytes = whisperRatchetInfo := by decide

private theorem intro_ro_whisperRatchet {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hrk : ctx ⊢ ProtocolRootKeyCreateChainCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id).toNat + 14 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id) .discarded whisperRatchetInfo := by
  let a := lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom
  have hro : ctx ⊢ RODataAtomLoaded a pl := Entails.trans hrk (by unfold ProtocolRootKeyCreateChainCtx; sep_cancel)
  have hpts : RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded whisperRatchetInfo := by
    rw [← whisperRatchet_ro_bytes]; exact roDataAtomLoaded_noRelocs (atom := a) (pl := pl) rfl rfl
  have hbnd : RODataAtomLoaded a pl ⊢ ⌜(pl.atomAddr a.id).toNat + 14 ≤ 2 ^ 64⌝ ∗ RODataAtomLoaded a pl :=
    AtomSep.assert_pure_left (Entails.trans (roDataAtomLoaded_bounds a pl) (by
      ipm enter as [pure h]; ipm goal pure; have : a.size = 14 := rfl; have := h.2; omega))
  exact Entails.trans hro (Entails.trans hbnd (sepConj_mono_right _ hpts))

/-! ## 1. `RootKey::create_chain` (`P110`, `0x2666a8`, `115i`) -/

/-- `RootKey::create_chain(rkPtr @ x0 : 32 B, theirRk @ x1, ourPriv @ x2, sret @ x8 : 72 B)`
(`rfl`-identical to `Cli.ExtDepsProtocol3.rootKeyCreateChainSpec`). -/
@[expose] def rootKeyCreateChainSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (createChainEval : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey))
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rkPtr ∧ rb.x1 = theirRkPtr ∧ rb.x2 = ourPrivPtr ∧
      rk.length = 32 ∧ rkPtr.toNat + 32 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 4 = 0 ∧ sretPtr.toNat + 72 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 72 ∗
    ptsTo rkPtr dqRk rk ∗
    PublicKeyAt theirRkPtr dqTrk theirRk ∗
    PrivateKeyAt ourPrivPtr dqPriv ourPriv ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      CreateChainResultOwn block sretPtr .full (createChainEval rk theirRk ourPriv) ∗
      ptsTo rkPtr dqRk rk ∗
      PublicKeyAt theirRkPtr dqTrk theirRk ∗
      PrivateKeyAt ourPrivPtr dqPriv ourPriv ∗
      heap pa sa

#derive_abi_frames rootKeyCreateChainSpec

attribute [local irreducible] x25519Ref hmacSha256Bytes hkdfExtractRawBytes hkdfExpand word128OfBytesLE

private theorem elim_bupd_pre {P Q W : SepProp}
    [hE : @AtomSep.IPM.ElimBupd SepProp AtomSep.IPM.instIpmLogicAtomSep W]
    (h : P ⊢ |==> Q) (hk : Q ⊢ W) : P ⊢ W :=
  Entails.trans h (Entails.trans (AtomSep.bupd_mono hk) hE.elim_bupd)

private theorem elim_bupd_store {P Q : SepProp} {Pg : MidProg} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {a v : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    (h : P ⊢ |==> Q)
    (hk : Q ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased Pg ext cfg onExit) .erased ext cfg ab onExit (.store w a v :: rest) env k) :
    P ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased Pg ext cfg onExit) .erased ext cfg ab onExit (.store w a v :: rest) env k :=
  @elim_bupd_pre P Q _ (ProofLib.Core.V5.instElimBupdWpOpsStore (ProofLib.Core.V5.progArch arm64V4Arch .erased Pg ext cfg onExit) ext cfg ab onExit w a v rest env k) h hk

local macro "step_load128" a:term "," w:term : tactic =>
  `(tactic| (refine Entails.trans (show _ ⊢ ptsTo $a .full (leBytes128 $w) ∗ _ by sep_perm) ?_; prog_load))

private theorem ptsToUninit_split64_16 (a : BitVec 64) :
    ptsToUninit a 64 =
      (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 ∗
       ptsToUninit (a + 32#64) 16 ∗ ptsToUninit (a + 48#64) 16) := by
  rw [ptsToUninit_add (addr := a) (m := 16) (n := 48) (by omega),
    ptsToUninit_add (addr := a + 16#64) (m := 16) (n := 32) (by omega),
    ptsToUninit_add (addr := a + 16#64 + 16#64) (m := 16) (n := 16) (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit_split144_16 (a : BitVec 64) :
    ptsToUninit a 144 =
      (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 ∗ ptsToUninit (a + 32#64) 16 ∗
       ptsToUninit (a + 48#64) 16 ∗ ptsToUninit (a + 64#64) 16 ∗ ptsToUninit (a + 80#64) 16 ∗
       ptsToUninit (a + 96#64) 16 ∗ ptsToUninit (a + 112#64) 16 ∗ ptsToUninit (a + 128#64) 16) := by
  rw [ptsToUninit_add (addr := a) (m := 64) (n := 80) (by omega),
    ptsToUninit_add (addr := a + 64#64) (m := 64) (n := 16) (by omega),
    ptsToUninit_split64_16 a, ptsToUninit_split64_16 (a + 64#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem ptsToUninit_split72_ok (a : BitVec 64) :
    ptsToUninit a 72 =
      (ptsToUninit a 4 ∗ ptsToUninit (a + 4#64) 16 ∗ ptsToUninit (a + 20#64) 16 ∗
       ptsToUninit (a + 36#64) 16 ∗ ptsToUninit (a + 52#64) 16 ∗ ptsToUninit (a + 68#64) 4) := by
  rw [ptsToUninit_add (addr := a) (m := 4) (n := 68) (by omega),
    ptsToUninit_add (addr := a + 4#64) (m := 64) (n := 4) (by omega),
    ptsToUninit_split64_16 (a + 4#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem reclaim_4x16 (a : BitVec 64) (w0 w1 w2 w3 : BitVec 128) :
    (ptsTo a .full (leBytes128 w0) ∗ ptsTo (a + 16#64) .full (leBytes128 w1) ∗
     ptsTo (a + 32#64) .full (leBytes128 w2) ∗ ptsTo (a + 48#64) .full (leBytes128 w3)) ⊢
    |==> ptsToUninit a 64 := by
  sep_rw [AtomSep.ptsTo_uninit_of_full a (leBytes128 w0),
    AtomSep.ptsTo_uninit_of_full (a + 16#64) (leBytes128 w1),
    AtomSep.ptsTo_uninit_of_full (a + 32#64) (leBytes128 w2),
    AtomSep.ptsTo_uninit_of_full (a + 48#64) (leBytes128 w3)]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  simp only [AtomSep.Pure.leBytes128_length, ptsToUninit_split64_16 a]; sep_perm

private theorem reclaim_3x16 (a : BitVec 64) (w0 w1 w2 : BitVec 128) :
    (ptsTo a .full (leBytes128 w0) ∗ ptsTo (a + 16#64) .full (leBytes128 w1) ∗
     ptsTo (a + 32#64) .full (leBytes128 w2)) ⊢
    |==> ptsToUninit a 48 := by
  sep_rw [AtomSep.ptsTo_uninit_of_full a (leBytes128 w0),
    AtomSep.ptsTo_uninit_of_full (a + 16#64) (leBytes128 w1),
    AtomSep.ptsTo_uninit_of_full (a + 32#64) (leBytes128 w2)]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  simp only [AtomSep.Pure.leBytes128_length]
  rw [ptsToUninit_add (addr := a) (m := 16) (n := 32) (by omega),
    ptsToUninit_add (addr := a + 16#64) (m := 16) (n := 16) (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem ptsToUninit_split512_chunks (a : BitVec 64) :
    ptsToUninit a 512 =
      (ptsToUninit a 64 ∗ ptsToUninit (a + 64#64) 64 ∗ ptsToUninit (a + 128#64) 64 ∗
       ptsToUninit (a + 192#64) 64 ∗ ptsToUninit (a + 256#64) 80 ∗
       ptsToUninit (a + 336#64) 64 ∗ ptsToUninit (a + 400#64) 64 ∗ ptsToUninit (a + 464#64) 48) := by
  rw [ptsToUninit_add (addr := a) (m := 64) (n := 448) (by omega),
    ptsToUninit_add (addr := a + 64#64) (m := 64) (n := 384) (by omega),
    ptsToUninit_add (addr := a + 64#64 + 64#64) (m := 64) (n := 320) (by omega),
    ptsToUninit_add (addr := a + 64#64 + 64#64 + 64#64) (m := 64) (n := 256) (by omega),
    ptsToUninit_add (addr := a + 64#64 + 64#64 + 64#64 + 64#64) (m := 80) (n := 176) (by omega),
    ptsToUninit_add (addr := a + 64#64 + 64#64 + 64#64 + 64#64 + 80#64) (m := 64) (n := 112) (by omega),
    ptsToUninit_add (addr := a + 64#64 + 64#64 + 64#64 + 64#64 + 80#64 + 64#64) (m := 64) (n := 48) (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem reclaim_stk512 (a : BitVec 64) (o0 o1 o2 o3 w2 w3 w4 w5 w6 w7 w8 : BitVec 128) :
    (ptsToUninit a 64 ∗
     ptsTo (a + 64#64) .full (leBytes128 o0) ∗ ptsTo (a + 80#64) .full (leBytes128 o1) ∗
     ptsTo (a + 96#64) .full (leBytes128 o2) ∗ ptsTo (a + 112#64) .full (leBytes128 o3) ∗
     ptsTo (a + 128#64) .full (leBytes128 o2) ∗ ptsTo (a + 144#64) .full (leBytes128 o3) ∗
     ptsTo (a + 160#64) .full (leBytes128 o0) ∗ ptsTo (a + 176#64) .full (leBytes128 o1) ∗
     ptsTo (a + 192#64) .full (leBytes128 0#128) ∗ ptsTo (a + 208#64) .full (leBytes128 0#128) ∗
     ptsTo (a + 224#64) .full (leBytes128 0#128) ∗ ptsTo (a + 240#64) .full (leBytes128 0#128) ∗
     ptsToUninit (a + 256#64) 80 ∗
     ptsTo (a + 336#64) .full (leBytes128 0#128) ∗ ptsTo (a + 352#64) .full (leBytes128 0#128) ∗
     ptsTo (a + 368#64) .full (leBytes128 0#128) ∗ ptsTo (a + 384#64) .full (leBytes128 0#128) ∗
     ptsTo (a + 400#64) .full (leBytes128 w2) ∗ ptsTo (a + 416#64) .full (leBytes128 w3) ∗
     ptsTo (a + 432#64) .full (leBytes128 w4) ∗ ptsTo (a + 448#64) .full (leBytes128 w5) ∗
     ptsTo (a + 464#64) .full (leBytes128 w6) ∗ ptsTo (a + 480#64) .full (leBytes128 w7) ∗
     ptsTo (a + 496#64) .full (leBytes128 w8)) ⊢
    |==> ptsToUninit a 512 := by
  have h1 := reclaim_4x16 (a + 64#64) o0 o1 o2 o3
  have h2 := reclaim_4x16 (a + 128#64) o2 o3 o0 o1
  have h3 := reclaim_4x16 (a + 192#64) 0#128 0#128 0#128 0#128
  have h4 := reclaim_4x16 (a + 336#64) 0#128 0#128 0#128 0#128
  have h5 := reclaim_4x16 (a + 400#64) w2 w3 w4 w5
  have h6 := reclaim_3x16 (a + 464#64) w6 w7 w8
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6
  sep_rw [h1, h2, h3, h4, h5, h6]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  rw [ptsToUninit_split512_chunks a]; sep_perm

private theorem abiCallOk_param {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {α : Type} (sn : Nat) (proj : MachineRegs → α) (specOf : α → AbiSpec)
    (hsn : ∀ a, (specOf a).stackNeed ≤ sn)
    (hok : ∀ a, AbiCallOk onExit entry ctx (specOf a) .sysv) :
    AbiCallOk onExit entry ctx
      { stackNeed := sn, pre := fun rb => (specOf (proj rb)).pre rb,
        post := fun rb rb' => (specOf (proj rb)).post rb rb' } .sysv :=
  AbiCallOk.def_iff.mpr fun rb cap hsp hcap =>
    AbiCallOk.def_iff.mp (hok (proj rb)) rb cap hsp (Nat.le_trans (hsn (proj rb)) hcap)

private def rkCreateChainProg : MidProg :=
  MidProg.add MidProg.empty 5
    { fn := protoRootKeyCreateChain_l2, cc := 0,
      abPred := FrameChunksAbLayout 576 protoRootKeyCreateChain_hints.chunks }

private def rkAgreeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirRkPtr ourPrivPtr : BitVec 64)
    (dqTrk dqPriv : Dfrac) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  mkV4SretSpec 1 2
    (fun dst => fun
      | [sk, pk] => (privateKeyCalculateAgreementSpec m dst ourPrivPtr theirRkPtr dqPriv dqTrk ourPriv theirRk physAvail slotsAvail).pre { x8 := dst, x0 := sk, x1 := pk }
      | _ => ⌜False⌝)
    (fun dst => fun
      | [sk, pk] => (privateKeyCalculateAgreementSpec m dst ourPrivPtr theirRkPtr dqPriv dqTrk ourPriv theirRk physAvail slotsAvail).post { x8 := dst, x0 := sk, x1 := pk } default
      | _ => ⌜False⌝)

private def rkExtractSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (rkPtr : BitVec 64) (dqRk : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey) (physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  let dh := (x25519Ref ourPriv.bytes theirRk.bytes).toList
  let heap1 := m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
  mkV4GprSpec 2 5 1
    (fun | [op, sp, sl, dp, dl] => (hkdfExtractSpec F heap1 op rkPtr dp dqRk .full (some rk) dh).pre { x0 := op, x1 := sp, x2 := sl, x3 := dp, x4 := dl } | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [op, sp, sl, dp, dl], [r0] => (hkdfExtractSpec F heap1 op rkPtr dp dqRk .full (some rk) dh).post { x0 := op, x1 := sp, x2 := sl, x3 := dp, x4 := dl } { x0 := r0 }
      | _, _ => ⌜False⌝)

private def rkExpandSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (roAddr : BitVec 64)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey) (physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  let prk := hkdfExtractRawBytes F (some rk) (x25519Ref ourPriv.bytes theirRk.bytes).toList
  let heap1 := m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
  mkV4GprSpec 3 4 1
    (fun | [hp, ip, op, ol] => (hkdfExpandMultiInfoSpec F heap1 hp ip roAddr op .full .full .discarded prk whisperRatchetInfo 64).pre { x0 := hp, x1 := ip, x2 := op, x3 := ol } | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [hp, ip, op, ol], [r0] => (hkdfExpandMultiInfoSpec F heap1 hp ip roAddr op .full .full .discarded prk whisperRatchetInfo 64).post { x0 := hp, x1 := ip, x2 := op, x3 := ol } { x0 := r0 }
      | _, _ => ⌜False⌝)

private def rkDeallocSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  let pa1 := physAvail - mallocPhysCost 32
  let sa1 := slotsAvail - mallocSlotsCost 32
  mkV4GprSpec 4 3 0
    (fun | [ptr, sz, al] => (freeBlockNoRefundSpec m.Heap m.Block ptr 32 pa1 sa1 m.freeStackNeed).pre { x0 := ptr, x1 := sz, x2 := al } | _ => ⌜False⌝)
    (fun xs _ => match xs with
      | [ptr, sz, al] => (freeBlockNoRefundSpec m.Heap m.Block ptr 32 pa1 sa1 m.freeStackNeed).post { x0 := ptr, x1 := sz, x2 := al } default
      | _ => ⌜False⌝)

private def rkCreateChainExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (rkPtr theirRkPtr ourPrivPtr roAddr : BitVec 64)
    (dqRk dqTrk dqPriv : Dfrac) (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail : Nat) (symAddr : SymId → BitVec 64) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty symAddr protoRootKeyCreateChain_ccTable)
    |>.withCall 0 1 (rkAgreeSpec m theirRkPtr ourPrivPtr dqTrk dqPriv theirRk ourPriv physAvail slotsAvail))
    |>.withCall 1 2 (rkExtractSpec m F rkPtr dqRk rk theirRk ourPriv physAvail slotsAvail))
    |>.withCall 3 3 (rkExpandSpec m F roAddr rk theirRk ourPriv physAvail slotsAvail))
    |>.withCall 4 4 (rkDeallocSpec m physAvail slotsAvail)

private theorem rk_l2_allocas :
    protoRootKeyCreateChain_l2.allocas = [{ size := 512, align := 16 }] := rfl

set_option maxHeartbeats 400000 in
private theorem root_key_create_chain_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sret a0 a1 a2 roAddr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed : Nat)
    (symAddr : SymId → BitVec 64) (hsym2 : symAddr 2 = roAddr)
    (hroBnd : roAddr.toNat + 14 ≤ 2 ^ 64)
    (hrkNe : a0 ≠ 0#64) (hrk32 : rk.length = 32) (hrkBnd : a0.toNat + 32 ≤ 2 ^ 64)
    (hsret72 : sret.toNat + 72 ≤ 2 ^ 64)
    (hphys : mallocPhysCost 32 ≤ physNeed) (hslots : mallocSlotsCost 32 ≤ slotsNeed)
    (hpa : physNeed ≤ physAvail) (hsa : slotsNeed ≤ slotsAvail) :
    (□ ptsTo roAddr .discarded whisperRatchetInfo ∗
      ptsToUninit sret 72 ∗ ptsTo a0 dqRk rk ∗
      PublicKeyAt a1 dqTrk theirRk ∗ PrivateKeyAt a2 dqPriv ourPriv ∗
      m.Heap physAvail slotsAvail) ⊢
    wpProgCall arm64V4Arch .erased rkCreateChainProg
      (rkCreateChainExt m F a0 a1 a2 roAddr dqRk dqTrk dqPriv rk theirRk ourPriv physAvail slotsAvail symAddr)
      { tlsBase := 0#64 } (fun o _ => onExit o) 5 0
      [.int .w64 sret, .int .w64 a0, .int .w64 a1, .int .w64 a2]
      (fun _ =>
        ∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          CreateChainResultOwn m.Block sret .full (createChainEval F rk theirRk ourPriv) ∗
          ptsTo a0 dqRk rk ∗ PublicKeyAt a1 dqTrk theirRk ∗ PrivateKeyAt a2 dqPriv ourPriv ∗
          m.Heap pa sa) := by
  let dhBytes := (x25519Ref ourPriv.bytes theirRk.bytes).toList
  have hdh32 : dhBytes.length = 32 := by simp [dhBytes]
  let pa1 := physAvail - mallocPhysCost 32
  let sa1 := slotsAvail - mallocSlotsCost 32
  let prk := hkdfExtractRawBytes F (some rk) dhBytes
  let okm := hkdfExpand F prk whisperRatchetInfo 64
  have hpa32 : mallocPhysCost 32 ≤ physAvail := Nat.le_trans hphys hpa
  have hsa32 : mallocSlotsCost 32 ≤ slotsAvail := Nat.le_trans hslots hsa
  let sretPre : SepProp :=
    if (dhBytes == List.replicate 32 0#8) = true then
      ptsToUninit sret 4 ∗ ptsToUninit (sret + 8#64) 8 ∗ ptsToUninit (sret + 16#64) 8 ∗
      (∃ₛ pad4 : List (BitVec 8), ⌜pad4.length = 4⌝ ∗ ptsTo (sret + 4#64) .full pad4) ∗
      (∃ₛ pad32 : List (BitVec 8), ⌜pad32.length = 32⌝ ∗ ptsTo (sret + 24#64) .full pad32) ∗
      (∃ₛ tail16 : List (BitVec 8), ⌜tail16.length = 16⌝ ∗ ptsTo (sret + 56#64) .full tail16)
    else ptsToUninit sret 72
  have hsr_split72 : ptsToUninit sret 72 ⊢
      ptsToUninit sret 4 ∗ ptsToUninit (sret + 4#64) 4 ∗ ptsToUninit (sret + 8#64) 8 ∗
      ptsToUninit (sret + 16#64) 8 ∗ ptsToUninit (sret + 24#64) 32 ∗ ptsToUninit (sret + 56#64) 16 := by
    rw [ptsToUninit_add (addr := sret) (m := 4) (n := 68) (by omega),
      ptsToUninit_add (addr := sret + 4#64) (m := 4) (n := 64) (by omega),
      ptsToUninit_add (addr := sret + 4#64 + 4#64) (m := 8) (n := 56) (by omega),
      ptsToUninit_add (addr := sret + 4#64 + 4#64 + 8#64) (m := 8) (n := 48) (by omega),
      ptsToUninit_add (addr := sret + 4#64 + 4#64 + 8#64 + 8#64) (m := 32) (n := 16) (by omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  suffices hMain : (□ ptsTo roAddr .discarded whisperRatchetInfo ∗ sretPre ∗ ptsTo a0 dqRk rk ∗
      PublicKeyAt a1 dqTrk theirRk ∗ PrivateKeyAt a2 dqPriv ourPriv ∗ m.Heap physAvail slotsAvail) ⊢ _ by
    ipm enter as [pers hroPts, hsr, hrkPts, htrk, hpriv, hheap]
    by_cases hdhZ : (dhBytes == List.replicate 32 0#8) = true
    · ipm have [hs0, hs4, hs8, hs16, hs24, hs56] consuming hsr by hsr_split72
      ipm update exists pad4, [pure hpad4, hsp4] from hyp hs4
      ipm update exists pad32, [pure hpad32, hsp32] from hyp hs24
      ipm update exists tail16, [pure htail16, hsp56] from hyp hs56
      ipm goal apply by hMain
      dsimp only [sretPre]; rw [hdhZ]; simp only [↓reduceIte]; ipm frame
      ipm goal split left [hsp4]
      · ipm goal exists pad4; ipm goal split; · exact hpad4
        ipm frame
      ipm goal split left [hsp32]
      · ipm goal exists pad32; ipm goal split; · exact hpad32
        ipm frame
      ipm goal exists tail16; ipm goal split; · exact htail16
      ipm frame
    · ipm goal apply by hMain
      dsimp only [sretPre]; rw [ite_eq_right (fun h => absurd h hdhZ)]; ipm frame
  dsimp only [rkCreateChainProg]
  refine wpProgCall_enter (A := arm64V4Arch) rfl rfl ?_
  intro ab hab
  rw [rk_l2_allocas]
  change (□ ptsTo roAddr .discarded whisperRatchetInfo ∗ sretPre ∗ ptsTo a0 dqRk rk ∗
      PublicKeyAt a1 dqTrk theirRk ∗ PrivateKeyAt a2 dqPriv ourPriv ∗ m.Heap physAvail slotsAvail) ∗
      ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic [{ size := 512, align := 16 }] ab ⊢ _
  rw [midAllocaRes_arm64_eq]
  refine Entails.trans (sepConj_mono_right _ (allocaRes_extract_bounds _ ab)) ?_
  ipm enter as [[pers hroPts, hsr, hrkPts, htrk, hpriv, hheap], [pure habBnd, halloca]]
  have hab0_bnd : (ab 0).toNat + 512 ≤ 2 ^ 64 := habBnd 0 { size := 512, align := 16 } rfl
  have hab0_m16 : (ab 0).toNat % 16 = 0 := by
    rcases hab with ⟨sp0, hsp16, rfl⟩
    change (sp0 + (-576#64)).toNat % 16 = 0
    bv_omega
  clear hab habBnd
  ipm exit
  prog_alloca_split (ab 0) into [64, 64, 64, 144, 24, 152]
  prog_enter
  prog_steps
  prog_ext_call! => _
  · exact ⟨rfl, rfl, rfl, by bv_omega, hpa32, hsa32⟩
  · dsimp only [CurveAgreementResultOwn]
    by_cases hdhZ : (dhBytes == List.replicate 32 0#8) = true
    · dsimp only [sretPre]
      rw [hdhZ]; simp only [↓reduceIte]
      ipm enter as [[hpriv, htrk, ⟨pad15, [pure hpad, htag, hpad15, hheap]⟩], pers hroPts,
        [[hs0, hs8, hs16, ⟨pad4, [pure hpad4, hsp4]⟩, ⟨pad32, [pure hpad32, hsp32]⟩, ⟨tail16, [pure htail16, hsp56]⟩], hrkPts],
        pure _, hstk, _]
      have hp15 : pad15.length = 15 := hpad.2
      have hpad_split : ptsTo (ab 0 + 336#64 + 8#64) .full (3#8 :: pad15) =
          (ptsToU64 (ab 0 + 344#64) .full (word64OfBytesLE (3#8 :: pad15) 0) ∗
           ptsToU64 (ab 0 + 352#64) .full (word64OfBytesLE (3#8 :: pad15) 8)) := by
        have h16 : (3#8 :: pad15).length = 16 := by simp [hp15]
        have hj : (3#8 :: pad15) = leBytes64 (word64OfBytesLE (3#8 :: pad15) 0) ++ leBytes64 (word64OfBytesLE (3#8 :: pad15) 8) := by
          rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
            List.drop_zero, show ((3#8 :: pad15).drop 8).take 8 = (3#8 :: pad15).drop 8 from List.take_of_length_le (by simp; omega),
            List.take_append_drop]
        rw [show ab 0 + 336#64 + 8#64 = ab 0 + 344#64 by bv_omega]; conv_lhs => rw [hj]
        rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
          show ab 0 + 344#64 + 8#64 = ab 0 + 352#64 by bv_omega]; rfl
      have hw0_lo : (word64OfBytesLE (3#8 :: pad15) 0).truncate 32 &&& 0xff#32 = 3#32 := by
        unfold word64OfBytesLE word32OfBytesLE
        generalize word32OfBytesLE (3#8 :: pad15) 4 = hi
        simp only [Nat.zero_add, show (3#8 :: pad15).getD 0 0#8 = 3#8 from rfl]
        generalize (3#8 :: pad15).getD 1 0#8 = b1; generalize (3#8 :: pad15).getD 2 0#8 = b2
        generalize (3#8 :: pad15).getD 3 0#8 = b3
        bv_solve
      ipm exit
      rw [hpad_split]
      prog_steps
      rw [hw0_lo]; simp only [BitVec.reduceSLT, ↓reduceIte]
      prog_steps
      prog_reclaim
      dsimp only [createChainEval]
      rw [hdhZ]; simp only [↓reduceIte, CreateChainResultOwn, SignalProtocolErrorOwn]
      have hval : (ptsTo (sret + 8#64) .full (Val.encodeLE .w64 (.int .w64 9223372036854775818#64)) ∗
          ptsTo (sret + 16#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
          ptsTo (sret + 24#64) .full pad32) ⊢
          ∃ₛ rv : SpeRuntimeVal, ⌜SpeMatchesModel rv .invalidKeyAgreement⌝ ∗ SignalProtocolErrorValOwn m.Block (sret + 8#64) .full rv := by
        refine Entails.trans ?_ (sepExists_intro _ (.copy 10 (leBytes64 0#64 ++ pad32)))
        refine pure_sepConj_intro_left (by unfold SpeMatchesModel; exact fun _ h => by cases h) ?_
        unfold SignalProtocolErrorValOwn
        refine pure_sepConj_intro_left ⟨by bv_omega, by decide, by simp [hpad32]⟩ ?_
        rw [show speTagBaseWord + BitVec.ofNat 64 10 = 0x800000000000000a#64 from rfl,
          ptsTo_append (by simp [hpad32]), AtomSep.Pure.leBytes64_length,
          show (sret + 8#64) + 8#64 = sret + 16#64 by bv_omega,
          show (sret + 16#64) + 8#64 = sret + 24#64 by bv_omega]
        exact Entails.rfl
      simp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt, ProofLib.V4.Val.as64, ↓reduceDIte] at hval ⊢
      ipm enter
      ipm goal exists physAvail, slotsAvail
      ipm goal split
      · exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
      ipm frame
      ipm goal exists pad4, tail16
      ipm goal split
      · exact ⟨hsret72, hpad4, htail16⟩
      unfold ptsToU32
      ipm frame
      ipm goal apply by hval
      ipm frame
    · have hdhF : ((x25519Ref ourPriv.bytes theirRk.bytes).toList == List.replicate 32 0#8) = false :=
        Bool.eq_false_iff.mpr hdhZ
      simp only [sretPre, dhBytes, hdhF, Bool.false_eq_true, ↓reduceIte, RustBoxSliceOwn]
      ipm enter as [[hpriv, htrk, [pure _, htag, ⟨boxPtr, [pure hboxP, hptr, hlen, hboxData]⟩, hheap]], pers hroPts, [hsr, hrkPts], pure _, [hs0, hs64, hs128, hs192, hs360], _]
      rcases hboxP with ⟨_, _, hboxNe, hbox32⟩
      ipm exit
      simp only [show (x25519Ref ourPriv.bytes theirRk.bytes).toList.length = 32 from hdh32,
        OfNat.ofNat_ne_zero, ↓reduceIte,
        show ab 0 + 336#64 + 8#64 = ab 0 + 344#64 by bv_omega,
        show ab 0 + 344#64 + 8#64 = ab 0 + 352#64 by bv_omega]
      rw [ptsToUninit_split64_16 (ab 0 + 64#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps
      have h176 : (ptsToU64 (ab 0 + 336#64) .full 0#64 ∗ ptsToU64 (ab 0 + 344#64) .full boxPtr ∗
          ptsToU64 (ab 0 + 352#64) .full 32#64 ∗ ptsToUninit (ab 0 + 360#64) 152) ⊢
          |==> ptsToUninit (ab 0 + 336#64) 176 := by
        sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 336#64) (leBytes64 0#64),
          AtomSep.ptsTo_uninit_of_full (ab 0 + 344#64) (leBytes64 boxPtr),
          AtomSep.ptsTo_uninit_of_full (ab 0 + 352#64) (leBytes64 32#64)]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        simp only [AtomSep.Pure.leBytes64_length]
        rw [ptsToUninit_add (addr := ab 0 + 336#64) (m := 8) (n := 168) (by bv_omega),
          ptsToUninit_add (addr := ab 0 + 336#64 + 8#64) (m := 8) (n := 160) (by bv_omega),
          ptsToUninit_add (addr := ab 0 + 336#64 + 8#64 + 8#64) (m := 8) (n := 152) (by bv_omega)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
      refine elim_bupd_pre (by sep_rw [h176]; exact AtomSep.bupd_intro _) ?_
      sep_rw [show ptsTo a0 dqRk rk = HkdfSaltMem a0 dqRk (some rk) from rfl,
        show ptsTo boxPtr .full (x25519Ref ourPriv.bytes theirRk.bytes).toList = ptsTo boxPtr .full dhBytes from rfl,
        show m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) = m.Heap pa1 sa1 from rfl]
      prog_ext_call! => _r1
      · exact ⟨rfl, ⟨rfl, hrkNe, by simp [hrk32], by omega, by omega⟩, rfl, by simp, by bv_omega, by bv_omega,
          hbox32, by rw [show (x25519Ref ourPriv.bytes theirRk.bytes).toList.length = 32 from hdh32]; decide⟩
      · dsimp only [HmacSha256Own, HmacSha256At, HkdfSaltMem]
        ipm enter as [[hprk, ⟨bufPad, [pure hpadP, hhmac]⟩, hrkPts, hdhPts, hheap], hrest]
        have hpad63 : bufPad.length = 63 := hpadP.2.2
        have hhmac144 : (hmacSha256Bytes F prk [] bufPad).length = 144 :=
          hmacSha256Bytes_length F prk [] bufPad hpad63
        ipm exit
        rw [show ab 0 + 336#64 + 32#64 = ab 0 + 368#64 by bv_omega,
          ptsTo_split144_u128 (ab 0 + 368#64) (hmacSha256Bytes F prk [] bufPad) hhmac144]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128]
        generalize hw0 : word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 0 = w0
        generalize hw1 : word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 16 = w1
        generalize hw2 : word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 32 = w2
        generalize hw3 : word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 48 = w3
        generalize hw4 : word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 64 = w4
        generalize hw5 : word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 80 = w5
        generalize hw6 : word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 96 = w6
        generalize hw7 : word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 112 = w7
        generalize hw8 : word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 128 = w8
        rw [ptsToUninit_split144_16 (ab 0 + 192#64)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
        prog_pure_n 2; step_load128 (ab 0 + 464#64), w6
        prog_pure_n 2; step_load128 (ab 0 + 480#64), w7
        prog_pure_n 3; step_load128 (ab 0 + 496#64), w8
        prog_pure_n 2; step_load128 (ab 0 + 448#64), w5
        prog_pure_n 5
        have hprk_uninit : ptsTo (ab 0 + 336#64) .full prk ⊢
            |==> (ptsToUninit (ab 0 + 336#64) 8 ∗ ptsToUninit (ab 0 + 344#64) 8 ∗ ptsToUninit (ab 0 + 352#64) 16) := by
          refine Entails.trans (AtomSep.ptsTo_uninit_of_full (ab 0 + 336#64) prk) (AtomSep.bupd_mono ?_)
          rw [show prk.length = 32 from hkdfExtractRawBytes_length F (some rk) dhBytes,
            ptsToUninit_add (addr := ab 0 + 336#64) (m := 8) (n := 24) (by omega),
            ptsToUninit_add (addr := ab 0 + 336#64 + 8#64) (m := 8) (n := 16) (by omega)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
        refine elim_bupd_store (by sep_rw [hprk_uninit]; exact AtomSep.bupd_intro _) ?_
        prog_store; prog_pure_n 2; prog_store
        prog_pure_n 2; step_load128 (ab 0 + 384#64), w1
        prog_pure_n 2; step_load128 (ab 0 + 400#64), w2
        prog_pure; prog_store
        prog_pure_n 2; step_load128 (ab 0 + 368#64), w0
        prog_pure_n 6; prog_store; prog_pure; prog_store; prog_pure_n 2; prog_store
        prog_pure_n 2; step_load128 (ab 0 + 416#64), w3
        prog_pure_n 2; step_load128 (ab 0 + 432#64), w4
        prog_steps
        simp only [ProofLib.V4.Tactics.val_encodeLE_w128, ProofLib.V4.Tactics.val_encodeLE_w64]
        rw [show (ProofLib.Core.V5.progArch arm64V4Arch .erased (MidProg.empty.add 5
            { fn := protoRootKeyCreateChain_l2, cc := 0,
              abPred := FrameChunksAbLayout 576 protoRootKeyCreateChain_hints.chunks })
          (rkCreateChainExt m F a0 a1 a2 roAddr dqRk dqTrk dqPriv rk theirRk ourPriv physAvail slotsAvail symAddr)
          { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
          (rkCreateChainExt m F a0 a1 a2 roAddr dqRk dqTrk dqPriv rk theirRk ourPriv physAvail slotsAvail symAddr) 2 = roAddr from hsym2]
        have hhmac_dst : (ptsTo (ab 0 + 192#64) .full (leBytes128 w0) ∗ ptsTo (ab 0 + 208#64) .full (leBytes128 w1) ∗
            ptsTo (ab 0 + 224#64) .full (leBytes128 w2) ∗ ptsTo (ab 0 + 240#64) .full (leBytes128 w3) ∗
            ptsTo (ab 0 + 256#64) .full (leBytes128 w4) ∗ ptsTo (ab 0 + 272#64) .full (leBytes128 w5) ∗
            ptsTo (ab 0 + 288#64) .full (leBytes128 w6) ∗ ptsTo (ab 0 + 304#64) .full (leBytes128 w7) ∗
            ptsTo (ab 0 + 320#64) .full (leBytes128 w8)) ⊢ HmacSha256At F (ab 0 + 192#64) .full prk [] := by
          subst hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8; unfold HmacSha256At
          refine Entails.trans ?_ (sepExists_intro _ bufPad)
          refine pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, hpad63⟩ ?_
          rw [ptsTo_split144_u128 (ab 0 + 192#64) (hmacSha256Bytes F prk [] bufPad) hhmac144]
          simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128]; exact Entails.rfl
        have h0_64 := reclaim_4x16 (ab 0 + 64#64) 0#128 0#128 0#128 0#128
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h0_64
        refine elim_bupd_pre (by sep_rw [h0_64]; exact AtomSep.bupd_intro _) ?_
        sep_rw [hhmac_dst,
          show ptsTo (ab 0 + 336#64) .full (leBytes64 roAddr) = ptsToU64 (ab 0 + 336#64) .full roAddr from rfl,
          show ptsTo (ab 0 + 344#64) .full (leBytes64 14#64) =
            ptsToU64 (ab 0 + 336#64 + 8#64) .full (BitVec.ofNat 64 whisperRatchetInfo.length) from by
            rw [show ab 0 + 336#64 + 8#64 = ab 0 + 344#64 by bv_omega]; rfl]
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
          (xs := [ab 0 + 192#64, ab 0 + 336#64, ab 0 + 64#64, 64#64])
          (F := ptsTo (ab 0 + 368#64) .full (leBytes128 w0) ∗ ptsTo (ab 0 + 384#64) .full (leBytes128 w1) ∗
            ptsTo (ab 0 + 400#64) .full (leBytes128 w2) ∗ ptsTo (ab 0 + 416#64) .full (leBytes128 w3) ∗
            ptsTo (ab 0 + 432#64) .full (leBytes128 w4) ∗ ptsTo (ab 0 + 448#64) .full (leBytes128 w5) ∗
            ptsTo (ab 0 + 464#64) .full (leBytes128 w6) ∗ ptsTo (ab 0 + 480#64) .full (leBytes128 w7) ∗
            ptsTo (ab 0 + 496#64) .full (leBytes128 w8) ∗ ptsToUninit (ab 0 + 352#64) 16 ∗
            ptsTo a0 dqRk rk ∗ ptsTo boxPtr .full dhBytes ∗ PrivateKeyAt a2 dqPriv ourPriv ∗
            PublicKeyAt a1 dqTrk theirRk ∗ m.Block boxPtr 32 ∗ ptsToUninit sret 72 ∗
            ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 128#64) 64)
          rfl (by dsimp only [rkCreateChainExt, rkExpandSpec]; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          rfl rfl ?_ ?_
        · dsimp only [hkdfExpandMultiInfoSpec]
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
            ⟨rfl, rfl, rfl, by decide, by decide, by decide, by bv_omega, by bv_omega, by bv_omega, hroBnd, by decide, by bv_omega⟩
            Entails.rfl))
          sep_rw [AtomSep.pers_elim (ptsTo roAddr .discarded whisperRatchetInfo), AtomSep.pers_elim emp]
          sep_cancel
        · intro _r2
          dsimp only [hkdfExpandMultiInfoSpec, HmacSha256At]
          ipm enter as [[⟨bufPad2, [pure hpadP2, hhmac2]⟩, hinfo0, hinfo1, hro2, hokmPts, hheap], hrest]
          have hpad63' : bufPad2.length = 63 := hpadP2.2.2
          have hhmac144' : (hmacSha256Bytes F prk [] bufPad2).length = 144 :=
            hmacSha256Bytes_length F prk [] bufPad2 hpad63'
          have hokm64 : okm.length = 64 := hkdfExpand_length_64 F prk whisperRatchetInfo
          have hokm_rk32 : (okm.take 32).length = 32 := by simp [hokm64]
          have hokm_ck32 : ((okm.drop 32).take 32).length = 32 := by simp [hokm64]
          have hokm_split : ptsTo (ab 0 + 64#64) .full okm =
              (ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
               ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
               ptsTo (ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
               ptsTo (ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16))) := by
            have h32 : ptsTo (ab 0 + 64#64) .full okm =
                (ptsTo (ab 0 + 64#64) .full (okm.take 32) ∗ ptsTo (ab 0 + 96#64) .full ((okm.drop 32).take 32)) := by
              conv_lhs => rw [← List.take_append_drop 32 okm,
                ← show (okm.drop 32).take 32 = okm.drop 32 from List.take_of_length_le (by simp [hokm64])]
              rw [ptsTo_append (by simp [hokm64]), hokm_rk32, show ab 0 + 64#64 + 32#64 = ab 0 + 96#64 by bv_omega]
            rw [h32, ptsTo_bytes32_split16 (ab 0 + 64#64) (okm.take 32) hokm_rk32,
              ptsTo_bytes32_split16 (ab 0 + 96#64) ((okm.drop 32).take 32) hokm_ck32]
            simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
          ipm exit
          rw [hokm_split]
          generalize ho0 : word128OfBytesLE (okm.take 32) 0 = o0
          generalize ho1 : word128OfBytesLE (okm.take 32) 16 = o1
          generalize ho2 : word128OfBytesLE ((okm.drop 32).take 32) 0 = o2
          generalize ho3 : word128OfBytesLE ((okm.drop 32).take 32) 16 = o3
          rw [ptsToUninit_split64_16 (ab 0 + 128#64), ptsToUninit_split72_ok sret]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          have hclr : (ptsTo (ab 0 + 192#64) .full (hmacSha256Bytes F prk [] bufPad2) ∗
              ptsToU64 (ab 0 + 336#64) .full roAddr ∗
              ptsToU64 (ab 0 + 336#64 + 8#64) .full (BitVec.ofNat 64 whisperRatchetInfo.length) ∗
              ptsToUninit (ab 0 + 352#64) 16 ∗ ptsTo (ab 0 + 368#64) .full (leBytes128 w0) ∗
              ptsTo (ab 0 + 384#64) .full (leBytes128 w1)) ⊢
              |==> (ptsToUninit (ab 0 + 192#64) 16 ∗ ptsToUninit (ab 0 + 208#64) 16 ∗
                ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 240#64) 16 ∗
                ptsToUninit (ab 0 + 256#64) 80 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
                ptsToUninit (ab 0 + 352#64) 16 ∗ ptsToUninit (ab 0 + 368#64) 16 ∗ ptsToUninit (ab 0 + 384#64) 16) := by
            sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 192#64) (hmacSha256Bytes F prk [] bufPad2),
              AtomSep.ptsTo_uninit_of_full (ab 0 + 336#64) (leBytes64 roAddr),
              AtomSep.ptsTo_uninit_of_full (ab 0 + 336#64 + 8#64) (leBytes64 (BitVec.ofNat 64 whisperRatchetInfo.length)),
              AtomSep.ptsTo_uninit_of_full (ab 0 + 368#64) (leBytes128 w0),
              AtomSep.ptsTo_uninit_of_full (ab 0 + 384#64) (leBytes128 w1)]
            refine Entails.trans ?_ (AtomSep.bupd_intro _)
            rw [hhmac144']; simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length]
            rw [ptsToUninit_add (addr := ab 0 + 192#64) (m := 64) (n := 80) (by omega),
              ptsToUninit_split64_16 (ab 0 + 192#64),
              ptsToUninit_add (addr := ab 0 + 336#64) (m := 8) (n := 8) (by omega)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
          prog_pure_n 3
          refine elim_bupd_store (by sep_rw [hclr]; exact AtomSep.bupd_intro _) ?_
          prog_store; prog_pure_n 2; prog_store; prog_pure_n 2; prog_store; prog_pure_n 2; prog_store
          simp only [ProofLib.V4.Tactics.val_encodeLE_w128]
          prog_pure_n 2; step_load128 (ab 0 + 336#64), 0#128
          prog_pure_n 2; step_load128 (ab 0 + 352#64), 0#128
          prog_pure_n 2; step_load128 (ab 0 + 368#64), 0#128
          prog_pure_n 2; step_load128 (ab 0 + 384#64), 0#128
          prog_pure; prog_store; prog_pure; prog_store; prog_pure; prog_store; prog_pure; prog_store
          prog_pure_n 4; prog_store
          prog_pure; step_load128 (ab 0 + 64#64), o0
          prog_pure_n 2; step_load128 (ab 0 + 80#64), o1
          prog_pure_n 2; prog_store
          prog_pure; step_load128 (ab 0 + 96#64), o2
          prog_pure_n 2; step_load128 (ab 0 + 112#64), o3
          prog_steps
          refine elim_bupd_pre
            (by sep_rw [AtomSep.ptsTo_uninit_of_full boxPtr dhBytes]; rw [hdh32]; exact AtomSep.bupd_intro _) ?_
          prog_ext_call! => _
          prog_steps
          simp only [ProofLib.V4.Tactics.val_encodeLE_w128]
          sep_rw [reclaim_stk512 (ab 0) o0 o1 o2 o3 w2 w3 w4 w5 w6 w7 w8]
          refine Entails.trans ?_ (AtomSep.bupd_intro _)
          dsimp only [ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux, createChainEval]
          rw [AtomSep.sepConj_emp]
          simp only [hdhF, Bool.false_eq_true, ↓reduceIte, CreateChainResultOwn, ChainKeyAt]
          rw [keyToBytes32_bytesToKey32_of_len32 hokm_ck32]
          subst ho0 ho1 ho2 ho3
          have hmerge_rk := (ptsTo_bytes32_split16 (sret + 4#64) (okm.take 32) hokm_rk32).symm
          have hmerge_ck := (ptsTo_bytes32_split16 (sret + 36#64) ((okm.drop 32).take 32) hokm_ck32).symm
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmerge_rk hmerge_ck
          sep_rw [hmerge_rk, hmerge_ck]
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab0_bnd Entails.rfl))
          ipm enter; ipm frame
          ipm goal exists pa1, sa1; ipm goal split
          · exact ⟨Nat.sub_le_sub_left hphys _, Nat.sub_le_sub_left hslots _⟩
          ipm frame

theorem root_key_create_chain_atom_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrkNe : rkPtr ≠ 0#64)
    (hphys : mallocPhysCost 32 ≤ physNeed)
    (hslots : mallocSlotsCost 32 ≤ slotsNeed)
    (hstack : 576 + max (4256 + m.mallocStackNeed) (max 5120 m.freeStackNeed) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (rt : RuntimeSatisfiesModule pl)
    (hrkCtx : ctx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr rootKeyCreateChainAtom.id) ctx
      (rootKeyCreateChainSpec m.Heap m.Block (createChainEval F)
        sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  let mcs := max (4256 + m.mallocStackNeed) (max 5120 m.freeStackNeed)
  let roAddr := pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id
  let dhBytes := (x25519Ref ourPriv.bytes theirRk.bytes).toList
  let pa1 := physAvail - mallocPhysCost 32
  let sa1 := slotsAvail - mallocSlotsCost 32
  let prk := hkdfExtractRawBytes F (some rk) dhBytes
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr privateKeyCalculateAgreementSym
    | 1 => pl.atomAddr hkdfExtractAtom.id
    | 2 => roAddr
    | 3 => pl.atomAddr hkdfExpandMultiInfoAtom.id
    | 4 => pl.symAddr rustDeallocSym
    | 5 => pl.atomAddr rootKeyCreateChainAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat
    | 0 => 4256 + m.mallocStackNeed
    | 1 => 5120
    | 3 => 5120
    | 4 => m.freeStackNeed
    | 5 => 576 + mcs
    | _ => 0
  let ext := rkCreateChainExt m F rkPtr theirRkPtr ourPrivPtr roAddr dqRk dqTrk dqPriv rk theirRk ourPriv physAvail slotsAvail symAddr
  have hAgreeOk := abiCallOk_param (stackOf 0) (fun rb => rb.x8)
    (fun dst => privateKeyCalculateAgreementSpec m dst ourPrivPtr theirRkPtr dqPriv dqTrk ourPriv theirRk physAvail slotsAvail)
    (fun _ => Nat.le_refl _)
    (fun dst => private_key_calculate_agreement_sym_ok m dst ourPrivPtr theirRkPtr dqPriv dqTrk ourPriv theirRk
      physAvail slotsAvail hpl rt hextCrypto hcore hro hrt hm hbb)
  have hExtractOk := abiCallOk_param (stackOf 1) (fun rb => (rb.x0, rb.x3))
    (fun p => hkdfExtractSpec F (m.Heap pa1 sa1) p.1 rkPtr p.2 dqRk .full (some rk) dhBytes)
    (fun _ => by change _ ≤ 5120; dsimp [hkdfExtractSpec]; omega)
    (fun p => hkdf_extract_atom_ok F (m.Heap pa1 sa1) p.1 rkPtr p.2 dqRk .full (some rk) dhBytes
      hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok pa1 sa1) hmemcpy hmemset)
  have hExpandOk := abiCallOk_param (stackOf 3) (fun rb => (rb.x0, rb.x1, rb.x2))
    (fun p => hkdfExpandMultiInfoSpec F (m.Heap pa1 sa1) p.1 p.2.1 roAddr p.2.2 .full .full .discarded prk whisperRatchetInfo 64)
    (fun _ => by change _ ≤ 5120; dsimp [hkdfExpandMultiInfoSpec]; omega)
    (fun p => hkdf_expand_multi_info_atom_ok F (m.Heap pa1 sa1) p.1 p.2.1 roAddr p.2.2 .full .full .discarded
      prk whisperRatchetInfo 64 hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok pa1 sa1) hmemcpy hmemset)
  have hDeallocOk := abiCallOk_param (stackOf 4) (fun rb => rb.x0)
    (fun ptr => freeBlockNoRefundSpec m.Heap m.Block ptr 32 pa1 sa1 m.freeStackNeed)
    (fun _ => Nat.le_refl _)
    (fun ptr => dealloc_no_refund_ok m ptr 32 pa1 sa1 hpl hrt hm)
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    dsimp only [ext, rkCreateChainExt, rkExtractSpec, rkExpandSpec, rkDeallocSpec]
    exact ((((arm64ExtSound_empty symAddr protoRootKeyCreateChain_ccTable stackOf)
      |> fun h => arm64ExtSound_withCall h (cc := aapcs64Sret 2) rfl rfl
          (abiCallOk_seam_fnSpecAt (cc := aapcs64Sret 2)
            (v4Spec := rkAgreeSpec m theirRkPtr ourPrivPtr dqTrk dqPriv theirRk ourPriv physAvail slotsAvail)
            rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hAgreeOk))
      |> fun h => arm64ExtSound_withCall_abiCallOk_gpr h rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hExtractOk)
      |> fun h => arm64ExtSound_withCall_abiCallOk_gpr h rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hExpandOk)
      |> fun h => arm64ExtSound_withCall_abiCallOk_gpr h rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hDeallocOk
  have hcode : ctx ⊢ CodeAtomLoaded rootKeyCreateChainAtom pl :=
    Entails.trans hrkCtx (by unfold ProtocolRootKeyCreateChainCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded rootKeyCreateChainAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  have hLinked : Arm64ProgLinked onExit ctx rkCreateChainProg ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) rfl fun envCtx hSym _ _ hCalls => by
      refine protoRootKeyCreateChain_lowerSoundWith onExit pl ctx envCtx mcs (fun d => stackOf d.sym)
        hcode hven ?_ ?_ ?_
      · intro d hd
        simp only [protoRootKeyCreateChain_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> simp [stackOf, mcs]
      · intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [protoRootKeyCreateChain_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl
        · exact ⟨rfl, by dsimp only; rw [show pl.resolveTarget _ 0 = ext.symAddr 0 by dsimp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; exact BitVec.add_zero _]; exact hCalls 0 1 calleeCc sig spec hLk hSig hCall⟩
        · exact ⟨rfl, by dsimp only; rw [show pl.resolveTarget _ 0 = ext.symAddr 1 by dsimp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; exact (BitVec.add_zero _).trans (BitVec.add_zero _)]; exact hCalls 1 2 calleeCc sig spec hLk hSig hCall⟩
        · exact ⟨rfl, by dsimp only; rw [show pl.resolveTarget _ 0 = ext.symAddr 3 by dsimp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; exact (BitVec.add_zero _).trans (BitVec.add_zero _)]; exact hCalls 3 3 calleeCc sig spec hLk hSig hCall⟩
        · exact ⟨rfl, by dsimp only; rw [show pl.resolveTarget _ 0 = ext.symAddr 4 by dsimp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; exact BitVec.add_zero _]; exact hCalls 4 4 calleeCc sig spec hLk hSig hCall⟩
      · intro desc hMem
        simp only [protoRootKeyCreateChain_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl
        simp [hSym, LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rfl
  let baseSpec := rootKeyCreateChainSpec m.Heap m.Block (createChainEval F)
    sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv
    physAvail slotsAvail physNeed slotsNeed (576 + mcs)
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args => match args with
      | [.int .w64 sret, .int .w64 a0, .int .w64 a1, .int .w64 a2] =>
        baseSpec.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2 }
      | _ => ⌜False⌝
    post := fun _ _ => baseSpec.post default default
  }
  have hWpAll : ∀ args, (ctx ∗ v4Spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased rkCreateChainProg ext { tlsBase := 0#64 } (fun o _ => onExit o) 5 0 args (v4Spec.post args) := by
    intro args
    dsimp only [v4Spec]
    split
    · rename_i sret a0 a1 a2
      change BitVec 64 at sret a0 a1 a2
      refine Entails.trans (sepConj_mono_left _ (intro_ro_whisperRatchet hrkCtx)) ?_
      dsimp only [baseSpec, rootKeyCreateChainSpec]
      ipm enter as [[pure hroBnd, pers hroPts], [pure hpreP, hsr, hrkPts, htrk, hpriv, hheap]]
      rcases hpreP with ⟨hx8, hx0, hx1, hx2, hrk32, hrkBnd, _, hsret72, hpa, hsa⟩
      subst hx8 hx0 hx1 hx2
      ipm exit
      refine Entails.trans ?_
        (root_key_create_chain_wp m F sret a0 a1 a2 roAddr dqRk dqTrk dqPriv rk theirRk ourPriv
          physAvail slotsAvail physNeed slotsNeed symAddr rfl hroBnd hrkNe hrk32 hrkBnd hsret72
          hphys hslots hpa hsa)
      sep_perm
    · exact Entails.trans (AtomSep.sepConj_elim_right _ _)
        (by rw [← AtomSep.sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim)
  have hCallOk := abiCallOk_of_wpProgCall_ctx (sym := 5) (ccId := 0) (cc := protoRootKeyCreateChain_cc)
    (sig := AtomSep.ABI.V2.CallSig.sret 3 (576 + mcs) .sysv)
    (spec := v4Spec) (tp := 0#64) hLinked rfl rfl hWpAll
  exact AbiCallOk.conseq
    (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec protoRootKeyCreateChain_cc (stackOf 5) v4Spec)
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hCallOk

theorem root_key_create_chain_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrkNe : rkPtr ≠ 0#64)
    (hphys : mallocPhysCost 32 ≤ physNeed)
    (hslots : mallocSlotsCost 32 ≤ slotsNeed)
    (hstack : 576 + max (4256 + m.mallocStackNeed) (max 5120 m.freeStackNeed) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (rt : RuntimeSatisfiesModule pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr rootKeyCreateChainAtom.id) ctx
      (rootKeyCreateChainSpec m.Heap m.Block (createChainEval F)
        sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  root_key_create_chain_atom_of_ctx_ok m F sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv
    rk theirRk ourPriv physAvail slotsAvail physNeed slotsNeed stackNeed
    hrkNe hphys hslots hstack hpl rt (Entails.trans hrat protocolRatchetPqxdhCtx_to_rootKeyCreateChain)
    hcore hcrypto hro hrt hm hextCrypto hmemset hbb

theorem root_key_create_chain_sym_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrkNe : rkPtr ≠ 0#64)
    (hphys : mallocPhysCost 32 ≤ physNeed)
    (hslots : mallocSlotsCost 32 ≤ slotsNeed)
    (hstack : 576 + max (4256 + m.mallocStackNeed) (max 5120 m.freeStackNeed) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (rt : RuntimeSatisfiesModule pl)
    (hrkCtx : ctx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.symAddr rootKeyCreateChainSym) ctx
      (rootKeyCreateChainSpec m.Heap m.Block (createChainEval F)
        sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  unfold rootKeyCreateChainSym
  rw [hpl.sym_19]
  exact root_key_create_chain_atom_of_ctx_ok m F sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk
    dqPriv rk theirRk ourPriv physAvail slotsAvail physNeed slotsNeed stackNeed
    hrkNe hphys hslots hstack hpl rt hrkCtx hcore hcrypto hro hrt hm hextCrypto hmemset hbb

theorem root_key_create_chain_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrkNe : rkPtr ≠ 0#64)
    (hphys : mallocPhysCost 32 ≤ physNeed)
    (hslots : mallocSlotsCost 32 ≤ slotsNeed)
    (hstack : 576 + max (4256 + m.mallocStackNeed) (max 5120 m.freeStackNeed) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (rt : RuntimeSatisfiesModule pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.symAddr rootKeyCreateChainSym) ctx
      (rootKeyCreateChainSpec m.Heap m.Block (createChainEval F)
        sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  root_key_create_chain_sym_of_ctx_ok m F sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv
    rk theirRk ourPriv physAvail slotsAvail physNeed slotsNeed stackNeed
    hrkNe hphys hslots hstack hpl rt (Entails.trans hrat protocolRatchetPqxdhCtx_to_rootKeyCreateChain)
    hcore hcrypto hro hrt hm hextCrypto hmemset hbb

end LibsignalBinary.Proofs.Protocol.RatchetKeys2
