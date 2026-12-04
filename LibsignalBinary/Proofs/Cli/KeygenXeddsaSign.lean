/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenCryptoDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.KeygenKeyPairGen
import LibsignalBinary.Proofs.Cli.KeygenScalarFromHash
import LibsignalBinary.Proofs.Cli.KeygenXeddsaSignBase
import LibsignalBinary.Proofs.Cli.KeygenXeddsaSignHash1
import LibsignalBinary.Proofs.Cli.KeygenXeddsaSignHash2

/-!
# Top-Level CLI Keygen XEdDSA & Crypto Bundle Assembly (`KeygenXeddsaSign`)

Composes `KeygenXeddsaSignHash1` and `KeygenXeddsaSignHash2` into
`xeddsa_sign_multipart_atom_ok` and `xeddsa_sign_multipart_sym_ok`, and assembles the
`keygen_crypto_holds : KeygenCryptoContracts pl` bundle combining `KeygenKeyPairGen`,
`KeygenScalarFromHash`, and `KeygenXeddsaSign`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenXeddsaSign

open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac Entails GName Reaches SepProp SepPersistent StackBelow emp
  ptsTo ptsToUninit regsOwn sepConj_mono_right sepExists_mono
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement)
open CryptoGames.LibsignalSession (PrivateKey)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (hwcapCalleeSpec)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PrivateKeyAt)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserPoolCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (
  xeddsaSignMultipartSym xeddsaSignMultipartAtom
  KeygenCryptoPlacement KeygenCryptoLoadedCtx
  xeddsaSignMultipartSpec KeygenCryptoContracts
)
open LibsignalBinary.Proofs.Cli.KeygenKeyPairGen (keypair_generate_coins_sym_ok)
open LibsignalBinary.Proofs.Cli.KeygenScalarFromHash (scalar_from_hash_sha512_sym_ok)
open LibsignalBinary.Proofs.Cli.KeygenXeddsaSignHash1 (xeddsa_sign_hash1_ok)
open LibsignalBinary.Proofs.Cli.KeygenXeddsaSignHash2 (xeddsa_sign_hash2_ok)

/-- `AbiCallOk` on `xeddsaSignMultipartAtom` composing `KeygenXeddsaSignHash1` and `KeygenXeddsaSignHash2`. -/
theorem xeddsa_sign_multipart_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γ : GName) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (dqSk dqMsg dqTape : Dfrac)
    (outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64)
    (sk : PrivateKey) (msg tape : List (BitVec 8))
    {stackNeed : Nat} (hstack : 8192 ≤ stackNeed := by decide)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hpool : ctx ⊢ deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
    (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp)) :
    AbiCallOk onExit (pl.atomAddr xeddsaSignMultipartAtom.id) ctx
      (xeddsaSignMultipartSpec γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = outResultPtr ∧ rb0.x1 = privKeyPtr ∧
        rb0.x2 = msgPtr ∧ rb0.x3 = BitVec.ofNat 64 msg.length ∧ rb0.x4 = coinsPtr ∧
        outResultPtr.toNat + 24 ≤ 2 ^ 64 ∧
        msg.length < 2 ^ 61 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
        ptsToUninit outResultPtr 24 ∗
        PrivateKeyAt privKeyPtr dqSk sk ∗
        ptsTo msgPtr dqMsg msg ∗
        CoinsState pl dqTape nextPtr tape ∗
        Sha512HwStorageInv pl ∗
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64) ∗ emp)))
    (by dsimp only [xeddsaSignMultipartSpec]; sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hx4, houtBnd, hmsgLt, hmsgBnd⟩ => ?_
  refine xeddsa_sign_hash1_ok.run hpl hctx hhw_bit hhwcap hstack hsp hx0 hx1 hx2 hx3 hx4
      houtBnd hmsgLt hmsgBnd fun rbM hmid => ?_
  exact Reaches.mono_post
    (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => by sep_cancel))
    (xeddsa_sign_hash2_ok.run (coinsPtr := coinsPtr) (R := emp)
      hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
      hctx hpool hhw_bit hhwcap hstack hsp houtBnd hmsgLt hmsgBnd hmid)

/-- Thin `0-sorry` symbol-addressed contract for `calculate_signature_for_multipart_message`. -/
theorem xeddsa_sign_multipart_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γ : GName) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (dqSk dqMsg dqTape : Dfrac)
    (outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64)
    (sk : PrivateKey) (msg tape : List (BitVec 8))
    {stackNeed : Nat} (hstack : 8192 ≤ stackNeed := by decide)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hpool : ctx ⊢ deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
    (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp)) :
    AbiCallOk onExit (pl.symAddr xeddsaSignMultipartSym) ctx
      (xeddsaSignMultipartSpec γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed) := by
  rw [hpl.sym_xeddsa_sign]
  exact xeddsa_sign_multipart_atom_ok hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
    γ gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape
    outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape hstack hctx hpool hhw_bit hhwcap

/-- Assembles `KeygenCryptoContracts pl` from `KeygenKeyPairGen`, `KeygenScalarFromHash`, and `KeygenXeddsaSign`. -/
theorem keygen_crypto_holds {pl : LinkPlacement} (hpl : KeygenCryptoPlacement pl) :
    KeygenCryptoContracts pl where
  placement := hpl
  keypair_generate_ok := by
    intro _onExit _ctx _ dqTape outPtr coinsPtr nextPtr tape _stackNeed hstack hctx
    exact keypair_generate_coins_sym_ok hpl dqTape outPtr coinsPtr nextPtr tape hstack hctx
  scalar_from_hash_ok := by
    intro _onExit _ctx _ _hwcapVal outPtr hasherPtr rem st blockLen _stackNeed hstack hctx hhw_bit hhwcap
    exact scalar_from_hash_sha512_sym_ok hpl outPtr hasherPtr rem st blockLen hstack hctx hhw_bit hhwcap
  xeddsa_sign_multipart_ok := by
    intro _onExit _ctx _ _hwcapVal hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
      γ gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape
      outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape _stackNeed hstack hctx hpool hhw_bit hhwcap
    exact xeddsa_sign_multipart_sym_ok hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
      γ gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape
      outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape hstack hctx hpool hhw_bit hhwcap

end LibsignalBinary.Proofs.Cli.KeygenXeddsaSign
