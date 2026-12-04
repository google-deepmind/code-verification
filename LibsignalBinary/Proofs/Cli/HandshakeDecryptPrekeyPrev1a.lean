/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms
import GeneratedLean.SpqrAtoms
import LibsignalBinary.Proofs.ProtoCodecRoundTrip
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintDec
import LibsignalBinary.Proofs.Spqr.Varint
import LibsignalBinary.Proofs.Wire.Prost

/-!
# `libsignal_cli_handshake` `prost::encoding::varint::decode_varint` Contract (`Cli.HandshakeDecryptPrekeyPrev1a`)

Proves `handshake_decode_varint_some_ok` and `handshake_decode_varint_encode_ok` for
`handshakeDecodeVarintAtom` (`145i`) via exact `LinkPlacement` clone transfer from
`Spqr.ProtoVarintDec.prost_decode_varint_of_code` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo Reaches pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono_right
)
open Carbon.ObjLink (AtomId LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (
  encodeVarint decodeVarint decodeVarint_encodeVarint
)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire decodeVarintSlowCallSpec prostDecodeErrorFromCallSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecodeVarintAtom hrm_ctx_decode_varint
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  CliProstBufCursorOwn reaches_pull_pure_4 rebindPlAtoms codeAtomLoaded_rebindAtoms
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (handshakeDecodeVarintSomeSpec)

private def hsVarintPairs : List (AtomId × AtomId) :=
  [ (LibsignalBinary.Generated.Spqr.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs9vWyNfiRYgx_4spqrAtomId,
     LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_225AtomId,
     LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_101AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_226AtomId,
     LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_102AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_227AtomId,
     LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_103AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_228AtomId,
     LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_104AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_229AtomId,
     LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_105AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_230AtomId,
     LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_106AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_231AtomId,
     LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_107AtomId) ]

private theorem spqr_decodeVarintAux_eq_cli :
    ∀ (fuel idx : Nat) (acc : BitVec 64) (bs : List (BitVec 8)),
      fuel + idx = 10 → idx < 10 →
      (match CryptoVerification.LibsignalSpqrV1.Proto.decodeVarintAux fuel idx acc bs with
       | .ok p => some p | .error _ => none) =
        CryptoVerification.LibsignalProtoCodec.decodeVarintAux idx acc bs
  | 0, _, _, _, h, hlt => by omega
  | fuel + 1, idx, acc, [], _, _ => rfl
  | fuel + 1, idx, acc, b :: rest, hsum, _ => by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.decodeVarintAux
      CryptoVerification.LibsignalProtoCodec.decodeVarintAux
    by_cases h9 : idx = 9
    · subst h9; simp only [beq_self_eq_true, ↓reduceIte, show 7 * 9 = 63 from rfl]
      by_cases hb2 : b ≥ 0x02#8
      · have hle : 2 ≤ b.toNat := BitVec.le_def.mp hb2
        simp only [hb2, ↓reduceIte]; split <;> [simp [hle]; rfl]
      · have hlt : b.toNat < 2 := by
          have : ¬ (2 ≤ b.toNat) := fun h => hb2 (BitVec.le_def.mpr h); omega
        have h127 : (0x7f#8 : BitVec 8) = 127 := rfl
        have h7f : (b &&& 0x7f#8) = b := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and, show (0x7f#8).toNat = 127 from rfl]
          have : b.toNat = 0 ∨ b.toNat = 1 := by omega
          rcases this with h | h <;> simp [h]
        simp only [hb2, ↓reduceIte, show b.toNat ≤ 127 by omega, show ¬ (2 ≤ b.toNat) by omega,
          and_false, ← h127, h7f]
    · have hne9 : (idx == 9) = false := beq_false_of_ne h9
      have h127 : (0x7f#8 : BitVec 8) = 127 := rfl
      simp only [hne9, Bool.false_eq_true, ↓reduceIte, h9, false_and, show 7 * idx = idx * 7 by omega, ← h127]
      by_cases hb80 : b < 0x80#8
      · have hlt80 : b.toNat < 128 := BitVec.lt_def.mp hb80
        simp only [hb80, ↓reduceIte, show b.toNat ≤ 127 by omega]
      · have hge80 : 128 ≤ b.toNat := by
          have : ¬ (b.toNat < 128) := fun h => hb80 (BitVec.lt_def.mpr h); omega
        simp only [hb80, ↓reduceIte, show ¬ (b.toNat ≤ 127) by omega]
        exact spqr_decodeVarintAux_eq_cli fuel (idx + 1) _ rest (by omega) (by omega)

private theorem inner0_wire_eq_proto (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) :
    LibsignalBinary.Proofs.Wire.Prost.ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 [] =
      ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 [] := by
  unfold LibsignalBinary.Proofs.Wire.Prost.ProstDecodeErrorInnerOwn ProstDecodeErrorInnerOwn
  congr 1; funext stackPtr
  simp only [LibsignalBinary.Proofs.Wire.Prost.ProstStackBufOwn,
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackBufOwn, Nat.lt_irrefl, ↓reduceIte]
  rfl

set_option maxRecDepth 2048 in
/-- `0-sorry` `AbiCallOk` contract for `handshakeDecodeVarintAtom` (`145i`) whenever
`decodeVarint bs = some (val, bs')`. -/
theorem handshake_decode_varint_some_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs bs' : List (BitVec 8)) (val : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) bufPtrPtr slicePtr dataPtr .full dq bs
        (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
        (fun kindBs boxPtr =>
          ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))) :
    AbiCallOk onExit (pl.atomAddr handshakeDecodeVarintAtom.id) ctx
      (handshakeDecodeVarintSomeSpec m bufPtrPtr slicePtr dataPtr dq bs bs' val physAvail slotsAvail) := by
  let pl' := rebindPlAtoms pl hsVarintPairs
  have hcode' : ctx ⊢ CodeAtomLoaded LibsignalBinary.Proofs.Spqr.ProtoVarintBase.decodeVarintAtom pl' :=
    Entails.trans (hrm_ctx_decode_varint hctx)
      (codeAtomLoaded_rebindAtoms handshakeDecodeVarintAtom
        LibsignalBinary.Proofs.Spqr.ProtoVarintBase.decodeVarintAtom pl hsVarintPairs rfl rfl rfl rfl rfl)
  have herr_from : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl'.symAddr LibsignalBinary.Proofs.Spqr.Defs.extProstDecodeErrorFromSym) ctx
        (LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorFromSpec
          m.Heap m.Block kindPtr .full kindBytes pa sa m.mallocStackNeed) := fun kp kb pa sa => by
    have hspec : LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorFromSpec
        m.Heap m.Block kp .full kb pa sa m.mallocStackNeed =
        prostDecodeErrorFromCallSpec m.Heap m.Block kp .full kb pa sa (32 + m.mallocStackNeed) := by
      unfold LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorFromSpec prostDecodeErrorFromCallSpec
      congr 1; funext _ rb'; rw [inner0_wire_eq_proto]
    rw [hspec]; exact hwire.prost_err_from_ok kp .full kb pa sa
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [handshakeDecodeVarintSomeSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hdec, hbs_lt, hp, hs⟩ => ?_
  have hspqr := LibsignalBinary.Proofs.Spqr.ProtoVarintDec.prost_decode_varint_of_code
    (pl := pl') m.Heap m.Block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail m.mallocStackNeed
    hbs_lt hcode' (hpl.no_veneers handshakeDecodeVarintAtom.id 0x1c8)
    (hpl.no_veneers handshakeDecodeVarintAtom.id 0x1e0)
    (fun hbud => AbiCallOk.conseq
      (by dsimp [LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowSpec, decodeVarintSlowCallSpec]; omega)
      (fun r => by
        dsimp only [LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowSpec, decodeVarintSlowCallSpec]
        exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hbud Entails.rfl)))))
      (fun _ _ => by
        dsimp only [LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowSpec, decodeVarintSlowCallSpec,
          LibsignalBinary.Proofs.Spqr.Varint.DecodeVarintSlowPost,
          LibsignalBinary.Proofs.Protocol.DefsSpecsWire.DecodeVarintSlowPost]
        cases CryptoVerification.LibsignalTripleRatchet.varintSlow bs with
        | some p => exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (Carbon.sepConj_elim_right _ _))))
        | none =>
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (Carbon.sepExists_mono fun padBs => sepConj_mono_right _ ?_)))
          rw [inner0_wire_eq_proto]; exact Entails.rfl)
      hslow)
    herr_from
  have hspqr_dec : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs = .ok (val, bs') := by
    have heq := spqr_decodeVarintAux_eq_cli 10 0 0#64 bs rfl (by decide)
    change (match CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with | .ok p => some p | .error _ => none) =
      decodeVarint bs at heq
    rw [hdec] at heq
    cases hsd : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with
    | error e => rw [hsd] at heq; cases heq
    | ok p => rw [hsd] at heq; exact congrArg Except.ok (Option.some.inj heq)
  have hcall := hspqr rb (160 + m.mallocStackNeed) hsp (Nat.le_refl _)
  dsimp only [LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.prostDecodeVarintSpec] at hcall
  rw [hspqr_dec] at hcall
  refine Reaches.mono_pre ?_ hcall
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨hx0, hp, hs⟩ Entails.rfl)))

/-- Specialization of `handshake_decode_varint_some_ok` to canonical `encodeVarint val ++ rest`. -/
@[expose] def handshakeDecodeVarintEncodeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (val : BitVec 64) (rest : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 160 + m.mallocStackNeed
  pre := fun rb =>
    let bs := encodeVarint val ++ rest
    ⌜rb.x0 = bufPtrPtr ∧ bs.length < 2 ^ 64 ∧
      mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let bs := encodeVarint val ++ rest
    ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val⌝ ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr
      (dataPtr + BitVec.ofNat 64 (encodeVarint val).length) rest ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail

@[simp] theorem handshakeDecodeVarintEncodeSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (val : BitVec 64) (rest : List (BitVec 8)) (pa sa : Nat) :
    (handshakeDecodeVarintEncodeSpec m bufPtrPtr slicePtr dataPtr dq val rest pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem handshakeDecodeVarintEncodeSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (val : BitVec 64) (rest : List (BitVec 8)) (pa sa : Nat) :
    (handshakeDecodeVarintEncodeSpec m bufPtrPtr slicePtr dataPtr dq val rest pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem handshake_decode_varint_encode_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (val : BitVec 64) (rest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) bufPtrPtr slicePtr dataPtr .full dq
        (encodeVarint val ++ rest)
        (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
        (fun kindBs boxPtr =>
          ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))) :
    AbiCallOk onExit (pl.atomAddr handshakeDecodeVarintAtom.id) ctx
      (handshakeDecodeVarintEncodeSpec m bufPtrPtr slicePtr dataPtr dq val rest physAvail slotsAvail) := by
  have hok := handshake_decode_varint_some_ok m bufPtrPtr slicePtr dataPtr dq
    (encodeVarint val ++ rest) rest val physAvail slotsAvail hpl hctx hwire hslow
  have hdec := decodeVarint_encodeVarint val rest
  have hlen : (encodeVarint val ++ rest).length - rest.length = (encodeVarint val).length := by
    rw [List.length_append, Nat.add_sub_cancel]
  apply AbiCallOk.of_exact_stack; intro rb hsp
  have hcall := hok rb (160 + m.mallocStackNeed) hsp (Nat.le_refl _)
  dsimp only [handshakeDecodeVarintSomeSpec, handshakeDecodeVarintEncodeSpec] at hcall ⊢
  rw [hlen] at hcall
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))) hcall
  exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ =>
    pure_sepConj_intro_left ⟨h1, hdec, h2, h3, h4⟩ Entails.rfl

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
