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
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Proofs.Crypto.Aes.Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress512 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenCryptoDefs -- proof-setup: allow-public-import

/-!
# XEdDSA Multipart Signing Midpoint Invariant & Seams (`KeygenXeddsaSignBase`)

Defines the midpoint cut (`+0x028c`, immediately after the first `Scalar::from_hash`
call computing the nonce scalar `r` at `[sp + 0x250 .. sp + 0x270)`) partitioning the
`289`-instruction `calculate_signature_for_multipart_message::<Coins>` atom into
`KeygenXeddsaSignHash1` and `KeygenXeddsaSignHash2`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenXeddsaSignBase

open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk CalleeSavedPreserved Dfrac Entails GName MachineRegs Reaches SepProp SepPersistent
  StackBelow emp ptsTo ptsToU64 ptsToUninit regsOwn sepExists
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (
  clampScalarBytes edBasepoint edOrderL edSmul encodeEd leBytesToNat natToLeBytes
)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement)
open CryptoGames.LibsignalSession (PrivateKey)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (hwcapCalleeSpec)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv sha512StateBytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (ed25519BasepointTableSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PrivateKeyAt)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (sha512IV sha512DigestBytes)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserPoolCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (
  xeddsaSignMultipartAtom KeygenCryptoPlacement KeygenCryptoLoadedCtx xeddsaSignMultipartSpec
)

/-! ## 1. Pure XEdDSA Intermediate Values & Midpoint Cut (`+0x028c`) -/

/-- Exact midpoint cut offset (`+0x028c`) right after `bl Scalar::from_hash` computes `r`. -/
@[expose] def xeddsaMidOff : BitVec 64 := 0x028c#64

/-- `32`-byte XEdDSA hash-1 domain-separation prefix `[0xfe, 0xff, ..., 0xff]`. -/
@[expose] def xeddsaPrefixBytes : List (BitVec 8) :=
  0xfe#8 :: List.replicate 31 0xff#8

/-- Reordered `64`-byte `SHA512_H0` saved on the stack at `[sp + 0x000 .. sp + 0x040)`
(`stp q2, q0, [sp]; stp q1, q0, [sp, #0x20]` in `xeddsaSignMultipartAtom`, reloaded in
reverse order at `+0x02a8..+0x02c4` to initialize hash 2). -/
@[expose] def xeddsaSavedIvBytes : List (BitVec 8) :=
  let iv := sha512StateBytes sha512IV
  (iv.drop 48).take 16 ++ (iv.drop 32).take 16 ++ (iv.drop 16).take 16 ++ iv.take 16

/-- Canonical `32`-byte scalar `a = clamp(sk) mod edOrderL`. -/
@[expose] def xeddsaScalarA (sk : PrivateKey) : List (BitVec 8) :=
  natToLeBytes 32 (leBytesToNat (clampScalarBytes sk.bytes.toList) % edOrderL)

/-- Compressed Edwards public point `A = encodeEd ([a] B)` (`32` B). -/
@[expose] def xeddsaCapA (sk : PrivateKey) : List (BitVec 8) :=
  encodeEd (edSmul (leBytesToNat (xeddsaScalarA sk)) edBasepoint)

/-- Nonce scalar `r = SHA-512(prefix ‖ clamp(sk) ‖ msg ‖ rand64) mod edOrderL` (`32` B). -/
@[expose] def xeddsaNonceR (sk : PrivateKey) (msg tape : List (BitVec 8)) : List (BitVec 8) :=
  let rand64 := (coinsDraw tape 64).1
  let h := sha512DigestBytes (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg ++ rand64)
  natToLeBytes 32 (leBytesToNat h % edOrderL)

/-! ## 2. Exact Live Register & Stack Invariant at `+0x028c` -/

/-- Exact live GP registers at `xeddsaSignMultipartAtom + 0x028c`:
- `sp = sp0 - 0x530`, `x29 = sp + 0x4d0 = sp0 - 0x60`,
- `x19 = outResultPtr`, `x20 = msg.length`, `x21 = msgPtr`, `x22 = sp + 0x450 = x29 - 0x80`,
- `x23 = (capA[31]).zeroExtend 64` (sign bit preserved through `bfxil w23, w20, #0, #7`),
- `x24 = page(ED25519_BASEPOINT_TABLE)` (`adrp` base for `ldr x1, [x24, #lo12]` at `+0x028c`). -/
structure XeddsaMidRegs (pl : LinkPlacement) (sk : PrivateKey) (msg : List (BitVec 8))
    (outResultPtr msgPtr : BitVec 64) (rb0 rbM : MachineRegs) : Prop where
  sp_eq : rbM.sp = rb0.sp - 0x530#64
  fp_eq : rbM.x29 = rb0.sp - 0x60#64
  x19_eq : rbM.x19 = outResultPtr
  x20_eq : rbM.x20 = BitVec.ofNat 64 msg.length
  x21_eq : rbM.x21 = msgPtr
  x22_eq : rbM.x22 = rb0.sp - 0xe0#64
  x23_eq : rbM.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64
  x24_eq : rbM.x24 = (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64
  d8_eq : rbM.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq : rbM.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rbM.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rbM.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rbM.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rbM.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rbM.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rbM.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

/-- Callee-saved GP register frame `[sp0 - 0x60 .. sp0)` (`96` B) of `xeddsaSignMultipartAtom`. -/
@[expose] def xeddsaSaveArea (sp0 : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsToU64 (sp0 - 0x60#64) .full rb0.x29 ∗ ptsToU64 (sp0 - 0x58#64) .full rb0.x30 ∗
  ptsToU64 (sp0 - 0x50#64) .full rb0.x28 ∗ ptsToU64 (sp0 - 0x48#64) .full rb0.x27 ∗
  ptsToU64 (sp0 - 0x40#64) .full rb0.x26 ∗ ptsToU64 (sp0 - 0x38#64) .full rb0.x25 ∗
  ptsToU64 (sp0 - 0x30#64) .full rb0.x24 ∗ ptsToU64 (sp0 - 0x28#64) .full rb0.x23 ∗
  ptsToU64 (sp0 - 0x20#64) .full rb0.x22 ∗ ptsToU64 (sp0 - 0x18#64) .full rb0.x21 ∗
  ptsToU64 (sp0 - 0x10#64) .full rb0.x20 ∗ ptsToU64 (sp0 - 0x08#64) .full rb0.x19

/-- Exact local stack frame partition `[sp .. sp + 0x4d0)` at `+0x028c`:
- `[sp + 0x000 .. sp + 0x040)`: `xeddsaSavedIvBytes`,
- `[sp + 0x040 .. sp + 0x060)`: `clampScalarBytes sk.bytes.toList`,
- `[sp + 0x0a0 .. sp + 0x0c0)`: `xeddsaScalarA sk`,
- `[sp + 0x160 .. sp + 0x180)`: `xeddsaCapA sk`,
- `[sp + 0x250 .. sp + 0x270)`: `xeddsaNonceR sk msg tape`,
- all other local slots uninitialized. -/
@[expose] def xeddsaMidStack (sp0 : BitVec 64) (sk : PrivateKey)
    (msg tape : List (BitVec 8)) (rb0 : MachineRegs) : SepProp :=
  let sp := sp0 - 0x530#64
  ptsTo sp .full xeddsaSavedIvBytes ∗
  ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
  ptsToUninit (sp + 0x060#64) 0x040 ∗
  ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
  ptsToUninit (sp + 0x0c0#64) 0x0a0 ∗
  ptsTo (sp + 0x160#64) .full (xeddsaCapA sk) ∗
  ptsToUninit (sp + 0x180#64) 0x0d0 ∗
  ptsTo (sp + 0x250#64) .full (xeddsaNonceR sk msg tape) ∗
  ptsToUninit (sp + 0x270#64) 0x260 ∗
  xeddsaSaveArea sp0 rb0

/-! ## 3. Segment Contracts -/

/-- First half (`+0x0000 → +0x028c`): Prologue, clamping `sk`, `Coins::fill_bytes` 64 B, `a`, `A = [a]B`,
and Hash 1 `r = SHA-512(prefix ‖ clamp(sk) ‖ msg ‖ rand64) mod L`. -/
structure XeddsaHash1Spec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
      (_hpl : KeygenCryptoPlacement pl)
      (_hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
      (_hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64)
      (_hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
        (hwcapCalleeSpec hwcapVal 32 emp emp))
      {dqSk dqMsg dqTape : Dfrac}
      {outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64}
      {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat}
      {rb0 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hstack : 8192 ≤ stackNeed) (_hsp : rb0.sp.toNat % 16 = 0)
      (_hx0 : rb0.x0 = outResultPtr) (_hx1 : rb0.x1 = privKeyPtr)
      (_hx2 : rb0.x2 = msgPtr) (_hx3 : rb0.x3 = BitVec.ofNat 64 msg.length)
      (_hx4 : rb0.x4 = coinsPtr)
      (_houtBnd : outResultPtr.toNat + 24 ≤ 2 ^ 64)
      (_hmsgLt : msg.length < 2 ^ 61) (_hmsgBnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
      (_hcont :
        let nowLen := min tape.length 64
        ∀ rbM : MachineRegs,
          XeddsaMidRegs pl sk msg outResultPtr msgPtr rb0 rbM →
          Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + xeddsaMidOff)
            (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x530#64) (stackNeed - 0x530) ∗
             xeddsaMidStack rb0.sp sk msg tape rb0 ∗
             ptsToUninit outResultPtr 24 ∗
             PrivateKeyAt privKeyPtr dqSk sk ∗
             ptsTo msgPtr dqMsg msg ∗
             ptsTo nextPtr dqTape (tape.take nowLen) ∗
             CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
             Sha512HwStorageInv pl ∗ R) post),
      Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id)
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
         ptsToUninit outResultPtr 24 ∗
         PrivateKeyAt privKeyPtr dqSk sk ∗
         ptsTo msgPtr dqMsg msg ∗
         CoinsState pl dqTape nextPtr tape ∗
         Sha512HwStorageInv pl ∗ R) post

/-- Second half (`+0x028c → ret`): `R = [r]B`, Hash 2 `h = SHA-512(R ‖ A ‖ msg) mod L`,
`s = h * a + r mod L`, sign-bit packing, `64`-byte `Box<[u8]>` allocation on `DeserHeap0`,
`StaticSecret::drop`, and epilogue `ret`. -/
structure XeddsaHash2Spec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
      (_hpl : KeygenCryptoPlacement pl)
      (_hplM : MallocngPlacement pl) (_muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
      (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
      (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
      (_hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
      (_hpool : ctx ⊢ deserPoolCtx _muslDeps auxvPtr pairs randPtr rand16 secureByte)
      (_hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64)
      (_hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
        (hwcapCalleeSpec hwcapVal 32 emp emp))
      {γ : GName} {gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat}
      {dqSk dqMsg dqTape : Dfrac}
      {outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64}
      {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat}
      {rb0 rbM : MachineRegs} {R : SepProp}
      (_hstack : 8192 ≤ stackNeed) (_hsp : rb0.sp.toNat % 16 = 0)
      (_houtBnd : outResultPtr.toNat + 24 ≤ 2 ^ 64)
      (_hmsgLt : msg.length < 2 ^ 61) (_hmsgBnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
      (_hmid : XeddsaMidRegs pl sk msg outResultPtr msgPtr rb0 rbM),
      let nowLen := min tape.length 64
      Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + xeddsaMidOff)
        (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x530#64) (stackNeed - 0x530) ∗
         xeddsaMidStack rb0.sp sk msg tape rb0 ∗
         ptsToUninit outResultPtr 24 ∗
         PrivateKeyAt privKeyPtr dqSk sk ∗
         ptsTo msgPtr dqMsg msg ∗
         ptsTo nextPtr dqTape (tape.take nowLen) ∗
         CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
         Sha512HwStorageInv pl ∗
         DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
           (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64) ∗ R)
        (fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          (sepExists fun rb' : MachineRegs =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            ctx ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
            (xeddsaSignMultipartSpec γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
              dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape
              stackNeed).post rb0 rb' ∗ R))

end LibsignalBinary.Proofs.Cli.KeygenXeddsaSignBase
