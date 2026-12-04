/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PlacementExtra -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519 -- proof-setup: allow-public-import

/-!
# External `Crypto` Callee `AbiSpec`s & Combined `ProtocolExtDeps` (`Protocol.DefsSpecsCrypto`)

Relational `curve25519-dalek` representation contracts (`Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop`),
`X25519` / `SHA-2` / `ML-KEM-1024` callee specifications, `ProtocolExtCrypto`, and `ProtocolExtDeps`
for `GeneratedLean.ProtocolAtoms` ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk sepExists ptsTo ptsToU64 ptsToUninit)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Common (
  p25519 edOrderL leBytesToNat natToLeBytes
  EdPoint edZero edBasepoint edAdd edNeg edSmul encodeEd fpAdd fpSub fpMul fpInv fpNeg recoverXEven
)
open CryptoGames.HMAC (ShaState chunks64)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.SHA512 (sha512CompressState)
open CryptoGames.RFC7748 (x25519 x25519Pubkey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (
  sha256CompressSym sha512CompressSym
  x25519DiffieHellmanSym x25519SharedSecretDropSym x25519StaticSecretDropSym
  montgomeryToEdwardsSym edwardsIsTorsionFreeSym edwardsNegSym
  edwardsDoubleScalarMulSym edwardsCompressSym
  scalarFromBytesModOrderSym scalarFromBytesModOrderWideSym
  kyber1024DecapsulateSym
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (
  ProtocolPlacementExtra ProtocolExtraCtx
  derivePublicKeyBytesSym x25519PublicFromStaticSym derive_public_key_bytes_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  MaxLogOffCtx ProtocolExtWire ProtocolExtSpqr
)

/-! ## 1. Reference Birational Lift (`montLiftEd`) -/

/-- Reference birational lift (`rfl`-identical to `Crypto.Curve25519.Top.montLiftEd`). -/
@[expose] def montLiftEd (uBytes : List.Vector (BitVec 8) 32) (sign : BitVec 8) :
    Option EdPoint :=
  let u := (leBytesToNat uBytes.toList % (2 ^ 255)) % p25519
  if u == p25519 - 1 then none
  else
    let y := fpMul (fpSub u 1) (fpInv (fpAdd u 1))
    (recoverXEven y).map fun xEven =>
      ⟨if (sign &&& 1#8) == 1#8 then fpNeg xEven else xEven, y⟩

/-! ## 2. `SHA-2`, `X25519`, Relational `Curve25519`, & `ML-KEM-1024` `AbiSpec`s -/

@[expose] def shaStateBytes (st : ShaState) : List (BitVec 8) :=
  st.toList.flatMap leBytes32

@[expose] def sha512StateBytes (st : List.Vector (BitVec 64) 8) : List (BitVec 8) :=
  st.toList.flatMap leBytes64

@[expose] def chunks128 (n : Nat) (bs : List (BitVec 8)) : List (List (BitVec 8)) :=
  (List.range n).map fun i => (bs.drop (128 * i)).take 128

@[expose] def sha256CompressBlocksCallSpec (F : ShaCompress) (stackNeed : Nat)
    (sha256Inv : SepProp) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac)
    (st : ShaState) (n : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧
      1 ≤ n ∧ n < 2 ^ 58 ∧ bs.length = 64 * n ∧
      stPtr.toNat % 4 = 0 ∧ stPtr.toNat + 32 ≤ 2 ^ 64 ∧ blkPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    sha256Inv ∗ ptsTo stPtr .full (shaStateBytes st) ∗ ptsTo blkPtr dqBlk bs
  post := fun _ _ =>
    sha256Inv ∗
    ptsTo stPtr .full (shaStateBytes ((chunks64 bs).foldl F st)) ∗
    ptsTo blkPtr dqBlk bs

theorem sha256CompressBlocksCallSpec_frameX16 (F : ShaCompress) (stackNeed : Nat)
    (sha256Inv : SepProp) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac)
    (st : ShaState) (n : Nat) (bs : List (BitVec 8)) :
    (sha256CompressBlocksCallSpec F stackNeed sha256Inv stPtr blkPtr dqBlk st n bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sha256CompressBlocksCallSpec_frameX30 (F : ShaCompress) (stackNeed : Nat)
    (sha256Inv : SepProp) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac)
    (st : ShaState) (n : Nat) (bs : List (BitVec 8)) :
    (sha256CompressBlocksCallSpec F stackNeed sha256Inv stPtr blkPtr dqBlk st n bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def sha512CompressBlocksCallSpec (stackNeed : Nat)
    (sha512Inv : SepProp) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac)
    (st : List.Vector (BitVec 64) 8) (n : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧
      1 ≤ n ∧ n < 2 ^ 57 ∧ bs.length = 128 * n ∧
      stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 64 ≤ 2 ^ 64 ∧ blkPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    sha512Inv ∗ ptsTo stPtr .full (sha512StateBytes st) ∗ ptsTo blkPtr dqBlk bs
  post := fun _ _ =>
    sha512Inv ∗
    ptsTo stPtr .full (sha512StateBytes ((chunks128 n bs).foldl sha512CompressState st)) ∗
    ptsTo blkPtr dqBlk bs

theorem sha512CompressBlocksCallSpec_frameX16 (stackNeed : Nat)
    (sha512Inv : SepProp) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac)
    (st : List.Vector (BitVec 64) 8) (n : Nat) (bs : List (BitVec 8)) :
    (sha512CompressBlocksCallSpec stackNeed sha512Inv stPtr blkPtr dqBlk st n bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sha512CompressBlocksCallSpec_frameX30 (stackNeed : Nat)
    (sha512Inv : SepProp) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac)
    (st : List.Vector (BitVec 64) 8) (n : Nat) (bs : List (BitVec 8)) :
    (sha512CompressBlocksCallSpec stackNeed sha512Inv stPtr blkPtr dqBlk st n bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def x25519DhCallSpec (stackNeed : Nat)
    (skPtr pkPtr sretPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk pk : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = skPtr ∧ rb.x1 = pkPtr ∧ rb.x8 = sretPtr ∧ sk.length = 32 ∧ pk.length = 32 ∧
      skPtr.toNat + 32 ≤ 2 ^ 64 ∧ pkPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo skPtr dqSk sk ∗ ptsTo pkPtr dqPk pk ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo skPtr dqSk sk ∗ ptsTo pkPtr dqPk pk ∗ ptsTo sretPtr .full (x25519 sk pk)

theorem x25519DhCallSpec_frameX16 (stackNeed : Nat)
    (skPtr pkPtr sretPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk pk : List (BitVec 8)) :
    (x25519DhCallSpec stackNeed skPtr pkPtr sretPtr dqSk dqPk sk pk).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem x25519DhCallSpec_frameX30 (stackNeed : Nat)
    (skPtr pkPtr sretPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk pk : List (BitVec 8)) :
    (x25519DhCallSpec stackNeed skPtr pkPtr sretPtr dqSk dqPk sk pk).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `<x25519_dalek::PublicKey as From<&StaticSecret>>::from` / `PrivateKey::derive_public_key_bytes`
(`rfl`-identical to `Cli.ExtDepsProtocol1.privateKeyDerivePubBytesSpec`). -/
@[expose] def x25519PublicFromStaticCallSpec (sretPtr skPtr : BitVec 64) (dqSk : Dfrac)
    (skBs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = skPtr ∧ skBs.length = 32 ∧
      sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ skPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 32 ∗ ptsTo skPtr dqSk skBs
  post := fun _ _ =>
    ptsTo sretPtr .full (x25519Pubkey skBs) ∗ ptsTo skPtr dqSk skBs

@[simp] theorem x25519PublicFromStaticCallSpec_frameX16 (sretPtr skPtr : BitVec 64) (dqSk : Dfrac)
    (skBs : List (BitVec 8)) (stackNeed : Nat) :
    (x25519PublicFromStaticCallSpec sretPtr skPtr dqSk skBs stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem x25519PublicFromStaticCallSpec_frameX30 (sretPtr skPtr : BitVec 64) (dqSk : Dfrac)
    (skBs : List (BitVec 8)) (stackNeed : Nat) :
    (x25519PublicFromStaticCallSpec sretPtr skPtr dqSk skBs stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def x25519Drop32CallSpec (stackNeed : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ bs.length = 32 ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full bs
  post := fun _ _ => ptsToUninit ptr 32

theorem x25519Drop32CallSpec_frameX16 (stackNeed : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    (x25519Drop32CallSpec stackNeed ptr bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem x25519Drop32CallSpec_frameX30 (stackNeed : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    (x25519Drop32CallSpec stackNeed ptr bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def MontToEdRelOutOwn (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (sretPtr : BitVec 64) : Option EdPoint → SepProp
  | some P => ptsToU64 sretPtr .full 1#64 ∗
      sepExists fun v : List.Vector (BitVec 8) 160 => ⌜Rep v P⌝ ∗ ptsTo (sretPtr + 8#64) .full v.toList
  | none => ptsToU64 sretPtr .full 0#64 ∗ ptsToUninit (sretPtr + 8#64) 160

@[expose] def montToEdRelCallSpec (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (stackNeed : Nat) (uPtr sretPtr : BitVec 64) (dq : Dfrac)
    (u : List.Vector (BitVec 8) 32) (sign : BitVec 8) : AbiSpec :=
  { stackNeed := stackNeed
    pre := fun rb => ⌜rb.x0 = uPtr ∧ rb.x1.truncate 8 = sign ∧ sign.toNat ≤ 1 ∧ rb.x8 = sretPtr ∧
        uPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 168 ≤ 2 ^ 64⌝ ∗
      ptsTo uPtr dq u.toList ∗ ptsToUninit sretPtr 168
    post := fun _ _ => ptsTo uPtr dq u.toList ∗ MontToEdRelOutOwn Rep sretPtr (montLiftEd u sign) }

@[simp] theorem montToEdRelCallSpec_frameX16 (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (sn : Nat) (uPtr sretPtr : BitVec 64) (dq : Dfrac) (u : List.Vector (BitVec 8) 32) (sign : BitVec 8) :
    (montToEdRelCallSpec Rep sn uPtr sretPtr dq u sign).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem montToEdRelCallSpec_frameX30 (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (sn : Nat) (uPtr sretPtr : BitVec 64) (dq : Dfrac) (u : List.Vector (BitVec 8) 32) (sign : BitVec 8) :
    (montToEdRelCallSpec Rep sn uPtr sretPtr dq u sign).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def edIsTorsionFreeRelCallSpec (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (stackNeed : Nat) (ptPtr : BitVec 64) (dq : Dfrac) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) : AbiSpec :=
  { stackNeed := stackNeed
    pre := fun rb => ⌜rb.x0 = ptPtr ∧ Rep pt P ∧ ptPtr.toNat % 8 = 0 ∧ ptPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsTo ptPtr dq pt.toList
    post := fun _ rb' => ⌜rb'.x0.truncate 32 = (if edSmul edOrderL P == edZero then 1#32 else 0#32)⌝ ∗ ptsTo ptPtr dq pt.toList }

@[simp] theorem edIsTorsionFreeRelCallSpec_frameX16 (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (sn : Nat) (ptPtr : BitVec 64) (dq : Dfrac) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) :
    (edIsTorsionFreeRelCallSpec Rep sn ptPtr dq pt P).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem edIsTorsionFreeRelCallSpec_frameX30 (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (sn : Nat) (ptPtr : BitVec 64) (dq : Dfrac) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) :
    (edIsTorsionFreeRelCallSpec Rep sn ptPtr dq pt P).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def edCompressRelCallSpec (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (stackNeed : Nat) (ptPtr sretPtr : BitVec 64) (dq : Dfrac) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) : AbiSpec :=
  { stackNeed := stackNeed
    pre := fun rb => ⌜rb.x0 = ptPtr ∧ rb.x8 = sretPtr ∧ Rep pt P ∧
        ptPtr.toNat % 8 = 0 ∧ ptPtr.toNat + 160 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsTo ptPtr dq pt.toList ∗ ptsToUninit sretPtr 32
    post := fun _ _ => ptsTo ptPtr dq pt.toList ∗ ptsTo sretPtr .full (encodeEd P) }

@[simp] theorem edCompressRelCallSpec_frameX16 (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (sn : Nat) (ptPtr sretPtr : BitVec 64) (dq : Dfrac) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) :
    (edCompressRelCallSpec Rep sn ptPtr sretPtr dq pt P).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem edCompressRelCallSpec_frameX30 (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (sn : Nat) (ptPtr sretPtr : BitVec 64) (dq : Dfrac) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) :
    (edCompressRelCallSpec Rep sn ptPtr sretPtr dq pt P).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def edNegRelCallSpec (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (stackNeed : Nat) (ptPtr sretPtr : BitVec 64) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) : AbiSpec :=
  { stackNeed := stackNeed
    pre := fun rb => ⌜rb.x0 = ptPtr ∧ rb.x8 = sretPtr ∧ Rep pt P ∧
        ptPtr.toNat % 8 = 0 ∧ ptPtr.toNat + 160 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsTo ptPtr .full pt.toList ∗ ptsToUninit sretPtr 160
    post := fun _ _ => ptsToUninit ptPtr 160 ∗
      sepExists fun out : List.Vector (BitVec 8) 160 => ⌜Rep out (edNeg P)⌝ ∗ ptsTo sretPtr .full out.toList }

@[simp] theorem edNegRelCallSpec_frameX16 (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (sn : Nat) (ptPtr sretPtr : BitVec 64) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) :
    (edNegRelCallSpec Rep sn ptPtr sretPtr pt P).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem edNegRelCallSpec_frameX30 (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (sn : Nat) (ptPtr sretPtr : BitVec 64) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) :
    (edNegRelCallSpec Rep sn ptPtr sretPtr pt P).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def edDsmbRelCallSpec (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (stackNeed : Nat) (aPtr ptPtr bPtr sretPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (a : List.Vector (BitVec 8) 32) (pt : List.Vector (BitVec 8) 160) (P : EdPoint)
    (b : List.Vector (BitVec 8) 32) : AbiSpec :=
  { stackNeed := stackNeed
    pre := fun rb => ⌜rb.x0 = aPtr ∧ rb.x1 = ptPtr ∧ rb.x2 = bPtr ∧ rb.x8 = sretPtr ∧
        Rep pt P ∧ leBytesToNat a.toList < 2 ^ 255 ∧ leBytesToNat b.toList < 2 ^ 255 ∧
        aPtr.toNat + 32 ≤ 2 ^ 64 ∧ ptPtr.toNat % 8 = 0 ∧ ptPtr.toNat + 160 ≤ 2 ^ 64 ∧
        bPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsTo aPtr dqA a.toList ∗ ptsTo ptPtr dqPt pt.toList ∗ ptsTo bPtr dqB b.toList ∗ ptsToUninit sretPtr 160
    post := fun _ _ => ptsTo aPtr dqA a.toList ∗ ptsTo ptPtr dqPt pt.toList ∗ ptsTo bPtr dqB b.toList ∗
      sepExists fun out : List.Vector (BitVec 8) 160 =>
        ⌜Rep out (edAdd (edSmul (leBytesToNat a.toList) P) (edSmul (leBytesToNat b.toList) edBasepoint))⌝ ∗
        ptsTo sretPtr .full out.toList }

@[simp] theorem edDsmbRelCallSpec_frameX16 (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (sn : Nat) (aPtr ptPtr bPtr sretPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (a : List.Vector (BitVec 8) 32) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) (b : List.Vector (BitVec 8) 32) :
    (edDsmbRelCallSpec Rep sn aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem edDsmbRelCallSpec_frameX30 (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (sn : Nat) (aPtr ptPtr bPtr sretPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (a : List.Vector (BitVec 8) 32) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) (b : List.Vector (BitVec 8) 32) :
    (edDsmbRelCallSpec Rep sn aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def scalarModVecCallSpec (stackNeed : Nat) (inPtr sretPtr : BitVec 64)
    (a : List.Vector (BitVec 8) 32) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = inPtr ∧ rb.x8 = sretPtr ∧ inPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr .full a.toList ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsToUninit inPtr 32 ∗ ptsTo sretPtr .full (natToLeBytes 32 (leBytesToNat a.toList % edOrderL))

@[simp] theorem scalarModVecCallSpec_frameX16 (sn : Nat) (inPtr sretPtr : BitVec 64)
    (a : List.Vector (BitVec 8) 32) :
    (scalarModVecCallSpec sn inPtr sretPtr a).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem scalarModVecCallSpec_frameX30 (sn : Nat) (inPtr sretPtr : BitVec 64)
    (a : List.Vector (BitVec 8) 32) :
    (scalarModVecCallSpec sn inPtr sretPtr a).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def scalarWideVecCallSpec (stackNeed : Nat) (inPtr sretPtr : BitVec 64) (dq : Dfrac)
    (a : List.Vector (BitVec 8) 64) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = inPtr ∧ rb.x8 = sretPtr ∧ inPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr dq a.toList ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo inPtr dq a.toList ∗ ptsTo sretPtr .full (natToLeBytes 32 (leBytesToNat a.toList % edOrderL))

@[simp] theorem scalarWideVecCallSpec_frameX16 (sn : Nat) (inPtr sretPtr : BitVec 64) (dq : Dfrac)
    (a : List.Vector (BitVec 8) 64) :
    (scalarWideVecCallSpec sn inPtr sretPtr dq a).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem scalarWideVecCallSpec_frameX30 (sn : Nat) (inPtr sretPtr : BitVec 64) (dq : Dfrac)
    (a : List.Vector (BitVec 8) 64) :
    (scalarWideVecCallSpec sn inPtr sretPtr dq a).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def kyberDecapsCallSpec
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (stackNeed : Nat) (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac)
    (dk ct : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = ctPtr ∧ rb.x8 = sretPtr ∧ dk.length = 3168 ∧ ct.length = 1568 ∧
      dkPtr.toNat + 3168 ≤ 2 ^ 64 ∧ ctPtr.toNat + 1568 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsTo sretPtr .full (kyberDecaps dk ct)

theorem kyberDecapsCallSpec_frameX16
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (stackNeed : Nat) (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac)
    (dk ct : List (BitVec 8)) :
    (kyberDecapsCallSpec kyberDecaps stackNeed dkPtr ctPtr sretPtr dqDk dqCt dk ct).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem kyberDecapsCallSpec_frameX30
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (stackNeed : Nat) (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac)
    (dk ct : List (BitVec 8)) :
    (kyberDecapsCallSpec kyberDecaps stackNeed dkPtr ctPtr sretPtr dqDk dqCt dk ct).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

abbrev EdPointRep : Type := List.Vector (BitVec 8) 160 → EdPoint → Prop

structure ProtocolExtCrypto (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (heap : Nat → Nat → SepProp)
    (F : ShaCompress)
    (Rep : EdPointRep)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)) : Prop where
  decaps_len : ∀ dk ct, dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32
  sha256_compress_ok : ∀ pa sa stPtr blkPtr dqBlk st n bs,
    AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs)
  sha512_compress_ok : ∀ pa sa stPtr blkPtr dqBlk st n bs,
    AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs)
  x25519_dh_ok : ∀ skPtr pkPtr sretPtr dqSk dqPk sk pk,
    AbiCallOk onExit (pl.symAddr x25519DiffieHellmanSym) ctx
      (x25519DhCallSpec 4096 skPtr pkPtr sretPtr dqSk dqPk sk pk)
  x25519_pub_from_static_ok : ∀ sretPtr skPtr dqSk skBs,
    AbiCallOk onExit (pl.symAddr x25519PublicFromStaticSym) ctx
      (x25519PublicFromStaticCallSpec sretPtr skPtr dqSk skBs 1920)
  x25519_shared_drop_ok : ∀ ptr bs,
    AbiCallOk onExit (pl.symAddr x25519SharedSecretDropSym) ctx
      (x25519Drop32CallSpec 512 ptr bs)
  x25519_static_drop_ok : ∀ ptr bs,
    AbiCallOk onExit (pl.symAddr x25519StaticSecretDropSym) ctx
      (x25519Drop32CallSpec 512 ptr bs)
  mont_to_ed_ok : ∀ uPtr sretPtr dq u sign,
    AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montToEdRelCallSpec Rep 4096 uPtr sretPtr dq u sign)
  ed_torsion_free_ok : ∀ ptPtr dq pt P,
    AbiCallOk onExit (pl.symAddr edwardsIsTorsionFreeSym) ctx
      (edIsTorsionFreeRelCallSpec Rep 8192 ptPtr dq pt P)
  ed_compress_ok : ∀ ptPtr sretPtr dq pt P,
    AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P)
  ed_neg_ok : ∀ ptPtr sretPtr pt P,
    AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx
      (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P)
  ed_dsmb_ok : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
    AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
      (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b)
  scalar_mod_ok : ∀ inPtr sretPtr a,
    AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a)
  scalar_wide_ok : ∀ inPtr sretPtr dq a,
    AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a)
  kyber_decaps_ok : ∀ dkPtr ctPtr sretPtr dqDk dqCt dk ct,
    AbiCallOk onExit (pl.symAddr kyber1024DecapsulateSym) ctx
      (kyberDecapsCallSpec kyberDecaps 65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct)

/-- Discharges `PrivateKey::derive_public_key_bytes` (`P010`) directly from `ProtocolExtCrypto`. -/
theorem derive_public_key_bytes_crypto_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp}
    {F : ShaCompress} {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (skBs : List (BitVec 8)) (stackNeed : Nat)
    (hstack : 1920 ≤ stackNeed)
    (hpl : ProtocolPlacementExtra pl)
    (hctx : ctx ⊢ ProtocolExtraCtx pl)
    (crypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps) :
    AbiCallOk onExit (pl.symAddr derivePublicKeyBytesSym) ctx
      (x25519PublicFromStaticCallSpec sretPtr skPtr dqSk skBs stackNeed) :=
  derive_public_key_bytes_sym_ok (x25519PublicFromStaticCallSpec sretPtr skPtr dqSk skBs stackNeed)
    (x25519PublicFromStaticCallSpec_frameX16 _ _ _ _ _) hpl hctx
    (AbiCallOk.conseq (spec := x25519PublicFromStaticCallSpec sretPtr skPtr dqSk skBs 1920)
      hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (crypto.x25519_pub_from_static_ok sretPtr skPtr dqSk skBs))

/-! ## 3. Combined External Callee Bundle (`ProtocolExtDeps`) -/

structure ProtocolExtDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress)
    (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)) : Prop where
  runtime : RuntimeSatisfiesModule pl
  runtimeCtx : ctx ⊢ RuntimeLoadedCtx pl
  mallocCtx : ctx ⊢ m.Ctx
  wire : ProtocolExtWire onExit pl ctx m
  crypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps
  spqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A
  maxLogOff : ctx ⊢ MaxLogOffCtx pl

end LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
