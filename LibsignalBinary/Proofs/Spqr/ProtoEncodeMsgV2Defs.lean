/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.IPM
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs

/-!
# Shared SPQR Protobuf `CallSpec` & Buffer Helpers for V2 Proofs (`ProtoEncodeMsgV2Defs`)

Internal ProofLib V2 helper module (not imported publicly from any specification seam) sharing:
1. `SpqrByteVecCapOwn` / `SpqrByteVecOwn` IPM open/close & niche-tag helpers across
   `ProtoEncodeMsgA`, `ProtoEncodeMsgCBase`, and `ProtoEncodeMsgC`.
2. Thin V2 `CallSpec` & `FnSpecAt` adapters for `prost::encoding::{encode_varint, message::encode}`
   and `prost::Message::encoded_len` across `ProtoEncodeMsg*` and `ProtoEncodeStateVDecBase`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails ptsTo ptsToUninit addPState)
open AtomSep.ABI.V2 (CallSpec FnSpecAt fnSpecAt_of_abiCallOk)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeMessage)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  SpqrByteVecCapOwn prostEncodeVarintCapSpec prostMsgEncodeChainParamsCapSpec
  prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  bv64_len_toNat VecCapFacts spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice VecBody
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs (encLenV2Spec ofNat_add_one)

/-! ## 1. SPQR Byte-Vector & Niche Helpers -/

public theorem uninit_len_toNat {p : BitVec 64} {fbs : List (BitVec 8)} {c : Nat}
    (hle : fbs.length ≤ c) (hc : c < 2 ^ 63) :
    ptsToUninit p fbs.length = ptsToUninit p (BitVec.ofNat 64 fbs.length).toNat := by
  rw [bv64_len_toNat hle hc]

public theorem cmn1_niche_eq_true :
    ConditionHolds .EQ (addPState vecNoneNicheWord 1#64) = true := by
  decide

public theorem vecCap_open {vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hcap : 0 < cap) :
    SpqrByteVecCapOwn vecPtr bufPtr cap bs ⊢
      ⌜VecCapFacts vecPtr bufPtr cap ∧ bs.length ≤ cap⌝ ∗
      ptsTo vecPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo (vecPtr + 8#64) .full (leBytes64 bufPtr) ∗
      ptsTo (vecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) := by
  unfold SpqrByteVecCapOwn
  rw [ite_eq_right (fun h => absurd h (by omega))]
  iStart as [%hp [hcapW [hbufW [hlenW [hbuf hu]]]]]
  rcases hp with ⟨h1, h2, h3, h4, h5⟩
  iFrame!
  exact ⟨⟨h1, h3, h4, h5⟩, h2⟩

public theorem vecCap_close_u8 {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (b : BitVec 8)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hfit : curBs.length + 1 ≤ cap) :
    (ptsTo vecPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
     ptsTo (vecPtr + 8#64) .full (leBytes64 bufPtr) ∗
     ptsTo (vecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (curBs.length + 1))) ∗
     ptsTo bufPtr .full curBs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full [b] ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
    SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [b]) := by
  have h := spqrByteVecCapOwn_close_byte curBs b hvf hfit
  rw [ofNat_add_one] at h
  exact h

public theorem vecCap_close_slice {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs sliceBs : List (BitVec 8)) (hcap : 0 < cap)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hfit : curBs.length + sliceBs.length ≤ cap) :
    (ptsTo vecPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
     ptsTo (vecPtr + 8#64) .full (leBytes64 bufPtr) ∗
     ptsTo (vecPtr + 16#64) .full
       (leBytes64 (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 sliceBs.length)) ∗
     ptsTo bufPtr .full curBs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full sliceBs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + sliceBs.length))
       (cap - (curBs.length + sliceBs.length))) ⊢
    SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ sliceBs) :=
  spqrByteVecCapOwn_close_slice curBs sliceBs hcap hvf hfit

public theorem vecOwn_open (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block p dq bs ⊢
      ∃ₛ c : Nat, ∃ₛ ptr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat + c ≤ 2 ^ 64⌝ ∗
        ptsTo p dq (leBytes64 (BitVec.ofNat 64 c)) ∗
        ptsTo (p + 8#64) dq (leBytes64 ptr) ∗
        ptsTo (p + 16#64) dq (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        VecBody block ptr dq c bs := Entails.rfl

public theorem vecOwn_close (block : BitVec 64 → Nat → SepProp) (p ptr : BitVec 64)
    (dq : Dfrac) (c : Nat) (bs : List (BitVec 8))
    (hp : p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat + c ≤ 2 ^ 64) :
    (ptsTo p dq (leBytes64 (BitVec.ofNat 64 c)) ∗
     ptsTo (p + 8#64) dq (leBytes64 ptr) ∗
     ptsTo (p + 16#64) dq (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
     VecBody block ptr dq c bs) ⊢
    SpqrByteVecOwn block p dq bs := by
  iStart as [h0 [h8 [h16 hbody]]]
  unfold SpqrByteVecOwn
  iExists c; iExists ptr; iFrame!

/-! ## 2. V2 `CallSpec` & `FnSpecAt` Adapters for `prost` Callees -/

@[expose] public def encodeVarintV2Spec (val vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) : CallSpec :=
  CallSpec.fn2 (stackNeed := 48)
    (pre := fun x0 x1 =>
      ⌜x0 = val ∧ x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (post := fun _ _ _ => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val))

@[expose] public def msgEncodeFixedV2Spec (msgPtr vecPtr bufPtr : BitVec 64) (ownPred : SepProp)
    (outBytes : List (BitVec 8)) (cap : Nat) (bs : List (BitVec 8)) (stackNeed : Nat) : CallSpec :=
  CallSpec.fn2 (stackNeed := stackNeed)
    (pre := fun x0 x1 =>
      ⌜x0 = msgPtr ∧ x1 = vecPtr ∧ bs.length + outBytes.length ≤ cap⌝ ∗
      ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (post := fun _ _ _ => ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBytes))

@[expose] public def msgEncodeDyn0V2Spec (tag : BitVec 32) (msgPtr vecPtr bufPtr : BitVec 64)
    (ownPred : SepProp) (outBytes : List (BitVec 8)) (cap : Nat) (bs : List (BitVec 8))
    (stackNeed : Nat) : CallSpec :=
  CallSpec.fn3_void (stackNeed := stackNeed)
    (pre := fun x0 x1 x2 =>
      ⌜x0.truncate 32 = tag ∧ x1 = msgPtr ∧ x2 = vecPtr ∧
        1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧ bs.length + outBytes.length ≤ cap⌝ ∗
      ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (post := fun _ _ _ => ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBytes))

@[expose] public def msgEncodeDyn1V2Spec (tag : BitVec 32) (msgPtr vecPtr bufPtr : BitVec 64)
    (ownPred : SepProp) (outBytes : List (BitVec 8)) (cap : Nat) (bs : List (BitVec 8))
    (stackNeed : Nat) : CallSpec :=
  CallSpec.fn3 (stackNeed := stackNeed)
    (pre := fun x0 x1 x2 =>
      ⌜x0.truncate 32 = tag ∧ x1 = msgPtr ∧ x2 = vecPtr ∧
        1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧ bs.length + outBytes.length ≤ cap⌝ ∗
      ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (post := fun _ _ _ _ => ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBytes))

@[expose] public def chainParamsV2Spec (tag : BitVec 32) (p : ChainParamsPB)
    (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : CallSpec :=
  CallSpec.fn4 (stackNeed := 96)
    (pre := fun x0 x1 x2 x3 =>
      ⌜x0.truncate 32 = tag ∧ x1.truncate 32 = p.maxJump ∧ x2.truncate 32 = p.maxOooKeys ∧
        x3 = vecPtr ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
        bs.length + (encodeMessage ChainParamsPB.encodeRaw tag p).length ≤ cap⌝ ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (post := fun _ _ _ _ _ =>
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage ChainParamsPB.encodeRaw tag p))

public theorem fnSpecAt_encLen {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {selfPtr : BitVec 64} {ownPred : SepProp} {encLen stackNeed : Nat}
    (h : AbiCallOk onExit addr ctx (prostEncodedLenSpec selfPtr ownPred encLen stackNeed)) :
    ctx ⊢ FnSpecAt onExit addr (encLenV2Spec selfPtr ownPred encLen stackNeed) :=
  fnSpecAt_of_abiCallOk
    (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) h)

public theorem fnSpecAt_encodeVarint {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {val vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (h : AbiCallOk onExit addr ctx (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs)) :
    ctx ⊢ FnSpecAt onExit addr (encodeVarintV2Spec val vecPtr bufPtr cap bs) :=
  fnSpecAt_of_abiCallOk
    (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) h)

public theorem fnSpecAt_msgEncodeFixed {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {msgPtr vecPtr bufPtr : BitVec 64} {ownPred : SepProp}
    {outBytes : List (BitVec 8)} {cap : Nat} {bs : List (BitVec 8)} {stackNeed : Nat}
    (h : AbiCallOk onExit addr ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr ownPred outBytes cap bs stackNeed)) :
    ctx ⊢ FnSpecAt onExit addr
      (msgEncodeFixedV2Spec msgPtr vecPtr bufPtr ownPred outBytes cap bs stackNeed) :=
  fnSpecAt_of_abiCallOk
    (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) h)

public theorem fnSpecAt_msgEncodeDyn0 {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {tag : BitVec 32} {msgPtr vecPtr bufPtr : BitVec 64} {ownPred : SepProp}
    {outBytes : List (BitVec 8)} {cap : Nat} {bs : List (BitVec 8)} {stackNeed : Nat}
    (h : AbiCallOk onExit addr ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr ownPred outBytes cap bs stackNeed)) :
    ctx ⊢ FnSpecAt onExit addr
      (msgEncodeDyn0V2Spec tag msgPtr vecPtr bufPtr ownPred outBytes cap bs stackNeed) :=
  fnSpecAt_of_abiCallOk
    (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) h)

public theorem fnSpecAt_msgEncodeDyn1 {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {tag : BitVec 32} {msgPtr vecPtr bufPtr : BitVec 64} {ownPred : SepProp}
    {outBytes : List (BitVec 8)} {cap : Nat} {bs : List (BitVec 8)} {stackNeed : Nat}
    (h : AbiCallOk onExit addr ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr ownPred outBytes cap bs stackNeed)) :
    ctx ⊢ FnSpecAt onExit addr
      (msgEncodeDyn1V2Spec tag msgPtr vecPtr bufPtr ownPred outBytes cap bs stackNeed) :=
  fnSpecAt_of_abiCallOk
    (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) h)

public theorem fnSpecAt_chainParams {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {tag : BitVec 32} {p : ChainParamsPB} {vecPtr bufPtr : BitVec 64}
    {cap : Nat} {bs : List (BitVec 8)}
    (h : AbiCallOk onExit addr ctx (prostMsgEncodeChainParamsCapSpec tag p vecPtr bufPtr cap bs)) :
    ctx ⊢ FnSpecAt onExit addr (chainParamsV2Spec tag p vecPtr bufPtr cap bs) :=
  fnSpecAt_of_abiCallOk
    (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) h)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs
