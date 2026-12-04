/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.Defs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEval -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.RealPrims.CryptoEval

/-!
# Pre-Evaluated Call-4 Trial Key & MAC Constants (`RealEvalTrials4.lean`)

Certifies the `leBytesFast` constants for Bob's self-ratchet (`rkBBBytes`, `cksBB1Bytes`), the
non-canonical Call-4 trial MAC (`fmac4K3ABytes`, `mac4K3ABytes`), and all five Call-4 trial
`(salt, seed)` message-key / MAC groups (`TrialGroupOk`) well within CI's `-M 4096` memory cap.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalTrials4

open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (ecKey)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (leBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (
  hkdfBlock1Fast hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CompI7003 (compPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs (
  macKey3Bytes salt1Bytes salt3Bytes seedB0Bytes wire4M2Bytes
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEval (
  cksBB0Bytes infoMessageKeysBytes infoRatchetBytes leBytes_eq_leBytesFast natBytes_eq_leBytesFast
  prkBBBytes seedBB0Bytes
)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

attribute [local irreducible] DY.Libsignal.Composed.Refinement.leBytes
attribute [local irreducible] Symbolic.BugInjection.natBytes

@[expose] def rkBBBytes : HwBytes := leBytesFast 32 0xe87f6593d9232a7c34b2ebb7aa4804ea629533d1b8899d9fba8db2dd42bf4562
@[expose] def cksBB1Bytes : HwBytes := leBytesFast 32 0x2b7c18b116cf242d9f6899dc585632d1596a2b42a69ffaad1e379cfb3c011c21
@[expose] def fmac4K3ABytes : HwBytes := leBytesFast 32 0x9fd7cc9f4180b0edac0a140eb597d3992ebe600dbf61d7ac03175ffca458effd
@[expose] def mac4K3ABytes : HwBytes := leBytesFast 8 0x03175ffca458effd
@[expose] def prkZ3Bytes : HwBytes := leBytesFast 32 0x88b82f7aea444ac00b171c68b07ecc4f024c168259d7d09b4d93751a3da75a5a
@[expose] def ckZ3Bytes : HwBytes := leBytesFast 32 0xef8e3817b30a0bebd1cb33ab24bda75658351b721331a8bcc5f07b04f4f45ee4
@[expose] def mkZ3Bytes : HwBytes := leBytesFast 32 0x3d0cbadfda03d6d67e0a2dc4cf74b16b4096dfed0d3c0ec03291056c64c2384b
@[expose] def ivZ3Bytes : HwBytes := leBytesFast 32 0x5218ab04a1d7c7a542242f84a58e15ce2c6b392010ce3d1a10f131d344aaa5bd
@[expose] def fmacZ3Bytes : HwBytes := leBytesFast 32 0x967b3baea677d1e5e90484444fb9b4c4bbe84325f4e419f464bc623b36c86fec
@[expose] def macZ3Bytes : HwBytes := leBytesFast 8 0x64bc623b36c86fec
@[expose] def prkK0BBytes : HwBytes := leBytesFast 32 0x33481237084423b33d3ba409a03cbdef58b0778345c46a115c98fa2e9edce823
@[expose] def ckK0BBytes : HwBytes := leBytesFast 32 0x8b04f889f71a37ec598d691513a9b1aa8672f1ae7a79c08cc5446d1e62a89af9
@[expose] def mkK0BBytes : HwBytes := leBytesFast 32 0x83a268a0c62fe9396a899e6c73762d3993cdb6dd3f2d2ff8a6e905f3fa6f89a5
@[expose] def ivK0BBytes : HwBytes := leBytesFast 32 0x24e65a086d0670487da8bbce1e32df3c329064e3dccf1e927a33da3494f0cd07
@[expose] def fmacK0BBytes : HwBytes := leBytesFast 32 0x8e4a6d612125a4539d08116975647321f34c66a27cc91d5ef6b2fa14047f3c4e
@[expose] def macK0BBytes : HwBytes := leBytesFast 8 0xf6b2fa14047f3c4e
@[expose] def prkZBBBytes : HwBytes := leBytesFast 32 0xf20067fb94af03dc6296b34f9cd72d0e20a405b6b956d9d64aa31d53eb224d0e
@[expose] def ckZBBBytes : HwBytes := leBytesFast 32 0x3da46aa44ba7d55135d83c144649a917afcdf9c7aa454ca4ea768a384196f744
@[expose] def mkZBBBytes : HwBytes := leBytesFast 32 0x08ff0289c49d37b29b5d011e27a310043ce19019eeb7535997410681015a30a6
@[expose] def ivZBBBytes : HwBytes := leBytesFast 32 0x619e07457ea3c55559b26bd7ff8bf31fc4099da3a9ee8e07d01666f2bc35bf19
@[expose] def fmacZBBBytes : HwBytes := leBytesFast 32 0x6fbadaf642b4b0d31c2c3f10490802f9ea7406726743666fed3de8bc93560cc1
@[expose] def macZBBBytes : HwBytes := leBytesFast 8 0xed3de8bc93560cc1
@[expose] def prkK0BBBytes : HwBytes := leBytesFast 32 0xf87a67cb9ba81ef460d32206be0e51b883dc159b525d1a7c36e7de7b9ad19b1b
@[expose] def ckK0BBBytes : HwBytes := leBytesFast 32 0xa268bc3e868f1411260336908126baa96fabc24c12572dc9c39be8406a422469
@[expose] def mkK0BBBytes : HwBytes := leBytesFast 32 0xf03d68fbe488c9a06b7fcdd6afb1d8e7cac5096568d045249b131c5e8ca1dfe6
@[expose] def ivK0BBBytes : HwBytes := leBytesFast 32 0x7d73c67140983f04981d2ec6d0af76ff443da6649a247e2144f36745efd9eeb1
@[expose] def fmacK0BBBytes : HwBytes := leBytesFast 32 0x0ea863c38811ab6579156d76cf010ce79fd4dca078999125366f6e88221ebb4f
@[expose] def macK0BBBytes : HwBytes := leBytesFast 8 0x366f6e88221ebb4f
@[expose] def prkK3BBBytes : HwBytes := leBytesFast 32 0xdcf253138f154fc5c68bcc3f4c45dd91cdf85a60a1439afb4a2cf50858384592
@[expose] def ckK3BBBytes : HwBytes := leBytesFast 32 0xd7ae3695e56affd959e586fc87da476c2e0d7414b6e08d28c991ed1fea2fccdb
@[expose] def mkK3BBBytes : HwBytes := leBytesFast 32 0x4c58106ae062b105729c1abe91bf4c9df573ea45c758a7a8cb40d53eaa50c6cd
@[expose] def ivK3BBBytes : HwBytes := leBytesFast 32 0x556c4002aeecd8584e37b7250a6bd62ff89c4c80f7001b505ce851bcbadd598f
@[expose] def fmacK3BBBytes : HwBytes := leBytesFast 32 0x6038856bc392f99023905a09af586bcfb1308a15200e98255ff15c451f9d2d4c
@[expose] def macK3BBBytes : HwBytes := leBytesFast 8 0x5ff15c451f9d2d4c

local macro "fast_beq" : tactic =>
  `(tactic| (
    dsimp -failIfUnchanged only [compPubOfIdx, salt1Bytes, salt3Bytes, seedB0Bytes, macKey3Bytes, wire4M2Bytes]
    simp -failIfUnchanged only [natBytes_eq_leBytesFast, leBytes_eq_leBytesFast]
    exact beq_iff_eq.mp (by decide +kernel)))

theorem call4_bb_and_k3a_facts :
    hkdfBlock1Fast prkBBBytes infoRatchetBytes = rkBBBytes ∧
    hmacSha256Fast cksBB0Bytes [0x02#8] = cksBB1Bytes ∧
    hmacSha256Fast macKey3Bytes (ecKey (compPubOfIdx 1) ++ (ecKey (compPubOfIdx 0) ++ wire4M2Bytes)) =
      fmac4K3ABytes ∧
    fmac4K3ABytes.take 8 = mac4K3ABytes := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fast_beq

@[expose] def TrialGroupOk (salt seed pIk mIk prk ck mk iv fmac mac : HwBytes) : Prop :=
  hmacSha256Fast salt seed = prk ∧
  hkdfBlock1Fast prk infoMessageKeysBytes = ck ∧
  hkdfBlock2Fast prk infoMessageKeysBytes = mk ∧
  hkdfBlock3Fast prk infoMessageKeysBytes = iv ∧
  hmacSha256Fast mk (pIk ++ (mIk ++ wire4M2Bytes)) = fmac ∧
  fmac.take 8 = mac

private theorem tg_z3 :
    TrialGroupOk (List.replicate 32 0#8) seedB0Bytes (ecKey (compPubOfIdx 1)) (ecKey (compPubOfIdx 0))
      prkZ3Bytes ckZ3Bytes mkZ3Bytes ivZ3Bytes fmacZ3Bytes macZ3Bytes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fast_beq

private theorem tg_k0b :
    TrialGroupOk salt1Bytes seedB0Bytes (ecKey (compPubOfIdx 1)) (ecKey (compPubOfIdx 0))
      prkK0BBytes ckK0BBytes mkK0BBytes ivK0BBytes fmacK0BBytes macK0BBytes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fast_beq

private theorem tg_zbb :
    TrialGroupOk (List.replicate 32 0#8) seedBB0Bytes (ecKey (compPubOfIdx 0)) (ecKey (compPubOfIdx 1))
      prkZBBBytes ckZBBBytes mkZBBBytes ivZBBBytes fmacZBBBytes macZBBBytes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fast_beq

private theorem tg_k0bb :
    TrialGroupOk salt1Bytes seedBB0Bytes (ecKey (compPubOfIdx 0)) (ecKey (compPubOfIdx 1))
      prkK0BBBytes ckK0BBBytes mkK0BBBytes ivK0BBBytes fmacK0BBBytes macK0BBBytes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fast_beq

private theorem tg_k3bb :
    TrialGroupOk salt3Bytes seedBB0Bytes (ecKey (compPubOfIdx 0)) (ecKey (compPubOfIdx 1))
      prkK3BBBytes ckK3BBBytes mkK3BBBytes ivK3BBBytes fmacK3BBBytes macK3BBBytes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fast_beq

theorem call4_trial_groups_ok :
    TrialGroupOk (List.replicate 32 0#8) seedB0Bytes (ecKey (compPubOfIdx 1)) (ecKey (compPubOfIdx 0))
      prkZ3Bytes ckZ3Bytes mkZ3Bytes ivZ3Bytes fmacZ3Bytes macZ3Bytes ∧
    TrialGroupOk salt1Bytes seedB0Bytes (ecKey (compPubOfIdx 1)) (ecKey (compPubOfIdx 0))
      prkK0BBytes ckK0BBytes mkK0BBytes ivK0BBytes fmacK0BBytes macK0BBytes ∧
    TrialGroupOk (List.replicate 32 0#8) seedBB0Bytes (ecKey (compPubOfIdx 0)) (ecKey (compPubOfIdx 1))
      prkZBBBytes ckZBBBytes mkZBBBytes ivZBBBytes fmacZBBBytes macZBBBytes ∧
    TrialGroupOk salt1Bytes seedBB0Bytes (ecKey (compPubOfIdx 0)) (ecKey (compPubOfIdx 1))
      prkK0BBBytes ckK0BBBytes mkK0BBBytes ivK0BBBytes fmacK0BBBytes macK0BBBytes ∧
    TrialGroupOk salt3Bytes seedBB0Bytes (ecKey (compPubOfIdx 0)) (ecKey (compPubOfIdx 1))
      prkK3BBBytes ckK3BBBytes mkK3BBBytes ivK3BBBytes fmacK3BBBytes macK3BBBytes :=
  ⟨tg_z3, tg_k0b, tg_zbb, tg_k0bb, tg_k3bb⟩

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalTrials4
