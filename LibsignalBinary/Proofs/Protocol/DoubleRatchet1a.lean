/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5FindRecvChainIdxDecomp

/-!
# `RatchetState::find_receiver_chain_index` & Slice Helpers (`Protocol.DoubleRatchet1a`)

Shared Double Ratchet result envelopes (`FindRecvChainKeyResultOwn`, `ConsumeMessageKeyResultOwn`),
`protoChainSliceOwn_split`, and `0-sorry` proof for `RatchetState::find_receiver_chain_index`
(`P113`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet1a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent
  Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add
  sepExists_intro pure_sepConj_intro_left emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right
  pers_dup bupd_intro
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open CryptoGames.LibsignalSession (
  PublicKey ChainKey ReceiverChain SignalProtocolError
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolMergedRoCtx
  maxLogLevelFilterSym subtleBlackBoxDalekSym ro_alias_cst16_off1a0
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolFindRecvChainCst8Ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own PublicKeyAt ChainKeyAt
  ProtoChainData ProtoChainOwn ProtoChainSliceOwn
  SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  subtleBlackBoxU8Spec publicKeyEqSym publicKeyDeserializeSym
  publicKeyEqSpec CurvePubKeyResultOwn publicKeyDeserializeSpec
  public_key_eq_sym_ok public_key_deserialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  MessageKeyGenVal MessageKeyGenValOwn leBytes128_pair_of_len32
)
open LibsignalBinary.Generated.Protocol (
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom
  cst16_off1a0Atom cst16_off1b0Atom cst8_off38Atom
)
open ProofLib.V4 (AllocaId CallConv CallConvTable Val V4CallSpec V4Fn wpFnTerm wpBlockTerm)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64AtomCalleeDesc Arm64DataRefDesc
  arm64V4Arch arm64CallConvTableOf aapcs64CallConv aapcs64Sret
  allocaRes fnUsesTlsBase
  Arm64AbiLowerSoundTermNoTpidrWith FrameChunksAbLayout
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
  abiCallOk_of_abiLowerSoundTermNoTpidrWith atomLiveVeneersLoaded_of_noVeneers
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (mkV4SretSpec)
open GeneratedLean.VDec.ProtoV5FindRecvChainIdxDecomp (
  protoFindRecvChainIdx_hints protoFindRecvChainIdx_l1 protoFindRecvChainIdx_l2
  protoFindRecvChainIdx_cert1 protoFindRecvChainIdx_cert2
)

abbrev findRecvChainIdxAtom :=
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom

abbrev ratchetFindRecvChainKeyAtom :=
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom

abbrev ratchetConsumeMessageKeyAtom :=
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom

@[expose] def ratchetFindRecvChainKeySym : String :=
  "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key"

@[expose] def ratchetConsumeMessageKeySym : String :=
  "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key"

/-! ## 1. Double Ratchet Result Envelopes (`rfl`-Aligned with `Cli`) -/

/-- `40 = 0x28`-byte `Result<Option<ChainKey>, InvalidSessionError>`
(`rfl`-identical to `Cli.ExtDepsProtocolLayout.FindRecvChainKeyResultOwn`). -/
@[expose] def FindRecvChainKeyResultOwn (sretPtr : BitVec 64)
    (res : Option (Option ChainKey)) : SepProp :=
  match res with
  | some none =>
    ∃ₛ tail36 : List (BitVec 8),
      ⌜sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ tail36.length = 36⌝ ∗
      ptsToU32 sretPtr .full 0#32 ∗
      ptsTo (sretPtr + 4#64) .full tail36
  | some (some ck) =>
    ⌜sretPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToU32 sretPtr .full 1#32 ∗
    ChainKeyAt (sretPtr + 4#64) .full ck
  | none =>
    ∃ₛ pad4 tail16 : List (BitVec 8), ∃ₛ sPtr : BitVec 64, ∃ₛ sBs : List (BitVec 8),
      ⌜sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧ tail16.length = 16 ∧
        sPtr ≠ 0#64 ∧ sBs.length < 2 ^ 63 ∧ sPtr.toNat + sBs.length ≤ 2 ^ 64⌝ ∗
      ptsToU32 sretPtr .full 2#32 ∗
      ptsTo (sretPtr + 4#64) .full pad4 ∗
      ptsToU64 (sretPtr + 8#64) .full sPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 sBs.length) ∗
      ptsTo (sretPtr + 24#64) .full tail16 ∗
      ptsTo sPtr .discarded sBs

/-- `88 = 0x58`-byte `Result<MessageKeyGenerator, SignalProtocolError>`
(`rfl`-identical to `Cli.ExtDepsProtocolLayout.ConsumeMessageKeyResultOwn`). -/
@[expose] def ConsumeMessageKeyResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError MessageKeyGenVal) : SepProp :=
  match res with
  | .ok v => MessageKeyGenValOwn block sretPtr dq v
  | .error err =>
    ∃ₛ pad4 tail32 : List (BitVec 8),
      ⌜sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
        pad4.length = 4 ∧ tail32.length = 32⌝ ∗
      ptsToU32 sretPtr dq 2#32 ∗
      ptsTo (sretPtr + 4#64) dq pad4 ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x38#64) dq tail32

/-! ## 2. Pure & Spatial Slice Helpers -/

theorem publicKey_deserialize_serialize (pk : PublicKey) :
    PublicKey.deserialize pk.serialize = .ok pk := by
  rcases pk with ⟨⟨bs, hbs⟩⟩
  have ht : bs.take 32 = bs := List.take_of_length_le (by omega)
  simp [PublicKey.serialize, PublicKey.deserialize, List.Vector.toList, hbs, ht]

theorem protoChainSliceOwn_split (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (chs : List ProtoChainData) :
    ∀ (basePtr : BitVec 64) (idx : Nat) (ch : ProtoChainData),
      chs[idx]? = some ch →
      ProtoChainSliceOwn block basePtr dq chs =
        (ProtoChainSliceOwn block basePtr dq (chs.take idx) ∗
          ProtoChainOwn block (basePtr + BitVec.ofNat 64 (104 * idx)) dq ch ∗
          ProtoChainSliceOwn block (basePtr + BitVec.ofNat 64 (104 * (idx + 1))) dq
            (chs.drop (idx + 1))) := by
  induction chs with
  | nil =>
    intro _ _ _ h
    simp at h
  | cons c cs ih =>
    intro basePtr idx ch h
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      have ha0 : basePtr + BitVec.ofNat 64 (104 * 0) = basePtr := by bv_omega
      have ha01 : basePtr + BitVec.ofNat 64 (104 * (0 + 1)) = basePtr + 104#64 := by bv_omega
      rw [ha0, ha01]
      simp only [List.take, List.drop, ProtoChainSliceOwn, emp_sepConj]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.take_succ_cons, List.drop_succ_cons, ProtoChainSliceOwn]
      rw [ih (basePtr + 104#64) k ch h]
      have ha1 : (basePtr + 104#64) + BitVec.ofNat 64 (104 * k) =
          basePtr + BitVec.ofNat 64 (104 * (k + 1)) := by bv_omega
      have ha2 : (basePtr + 104#64) + BitVec.ofNat 64 (104 * (k + 1)) =
          basePtr + BitVec.ofNat 64 (104 * (k + 1 + 1)) := by bv_omega
      rw [ha1, ha2]
      simp only [sepConj_assoc]

@[expose] def findIdxFrom {α : Type} (p : α → Bool) : Nat → List α → Option Nat
  | _, [] => none
  | idx, x :: xs => if p x then some idx else findIdxFrom p (idx + 1) xs

theorem findIdxFrom_eq_go {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (idx : Nat), findIdxFrom p idx xs = List.findIdx?.go p xs idx
  | [], _ => rfl
  | x :: xs, idx => by
    simp only [findIdxFrom, List.findIdx?.go]
    split
    · rfl
    · exact findIdxFrom_eq_go p xs (idx + 1)

theorem findIdxFrom_zero {α : Type} (p : α → Bool) (xs : List α) :
    findIdxFrom p 0 xs = xs.findIdx? p :=
  findIdxFrom_eq_go p xs 0

theorem findIdx_lt_length {α : Type} {p : α → Bool} {xs : List α} {idx : Nat}
    (h : xs.findIdx? p = some idx) : idx < xs.length :=
  (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1

private theorem orr1_eq_add1 {p : BitVec 64} (hal : p.toNat % 8 = 0) :
    (p ||| 1#64) = p + 1#64 := by
  have hlt := p.isLt
  have hadd_tn : (p + 1#64).toNat = p.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  ext i hi; rw [BitVec.getElem_or]
  simp only [BitVec.getElem_eq_testBit_toNat, hadd_tn, show (1#64 : BitVec 64).toNat = 1 from rfl]
  cases i with
  | zero => simp [show p.toNat % 2 = 0 by omega, show (p.toNat + 1) % 2 = 1 by omega]
  | succ j => simp [Nat.testBit_succ, show (p.toNat + 1) / 2 = p.toNat / 2 by omega]

theorem intro_ro_atom {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : ObjDataAtom) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    ctx ⊢ ctx ∗ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) := by
  have hbnd : RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗ RODataAtomLoaded atom pl :=
    AtomSep.assert_pure_left (roDataAtomLoaded_bounds atom pl)
  have hpts : RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
    roDataAtomLoaded_noRelocs (atom := atom) (pl := pl) hnorel hlen
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro (Entails.trans hbnd (sepConj_mono_right _ hpts))))

/-! ## 3. `RatchetState::find_receiver_chain_index` (`P113`, `0x265618`, `79i`) -/

@[expose] def FindIdxRetRegs (rb' : MachineRegs) (res : Option Nat) : Prop :=
  match res with
  | some idx => rb'.x0 = 1#64 ∧ rb'.x1 = BitVec.ofNat 64 idx
  | none => rb'.x0 = 0#64

/-- `RatchetState::find_receiver_chain_index(bufPtr @ x0, len @ x1, theirEkPtr @ x2)`
returning `Option<usize>` in `(x0, x1)`. -/
@[expose] def findReceiverChainIndexSpec (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (theirEk : PublicKey) : AbiSpec where
  stackNeed := 384
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 rcs.length ∧ rb.x2 = theirEkPtr ∧
      104 * rcs.length < 2 ^ 63 ∧
      (rcs.length = 0 ∨ bufPtr.toNat + 104 * rcs.length ≤ 2 ^ 64)⌝ ∗
    ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗
    PublicKeyAt theirEkPtr dqEk theirEk
  post := fun _ rb' =>
    ⌜FindIdxRetRegs rb' (rcs.findIdx? (fun c => c.senderRatchetKey == theirEk))⌝ ∗
    ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗
    PublicKeyAt theirEkPtr dqEk theirEk

#derive_abi_frames findReceiverChainIndexSpec

private theorem ptsTo_to_uninit {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hl; exact AtomSep.ptsTo_uninit_of_full p bs

private def findIdxCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [
    (0, aapcs64CallConv 3 2 0 0 false),
    (1, aapcs64CallConv 2 1 0 0 false),
    (2, aapcs64CallConv 2 0 0 0 true)
  ]

private def findIdxSymAddr (pl : LinkPlacement) : ProofLib.V4.SymId → BitVec 64
  | 0 => pl.atomAddr cst16_off1a0Atom.id
  | 1 => pl.atomAddr cst16_off1b0Atom.id
  | 2 => pl.atomAddr cst8_off38Atom.id
  | 3 => pl.symAddr maxLogLevelFilterSym
  | 4 => pl.atomAddr { unit := "libsignal_protocol", idx := 654 }
  | 5 => pl.atomAddr { unit := "libsignal_protocol", idx := 1284 }
  | _ => 0#64

private theorem findIdx_no_tls : fnUsesTlsBase protoFindRecvChainIdx_l1 = false := by
  decide +kernel

private theorem abiCallOk_conseq_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec target : AbiSpec}
    (hneed : spec.stackNeed ≤ target.stackNeed)
    (hpre : ∀ rb, ctx ∗ target.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ target.post rb rb')
    (hok : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx target := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.sepConj_mono_right _
      (AtomSep.sepExists_elim fun rb' => Entails.trans
        (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          (AtomSep.sepConj_mono_right _ (hpost rb rb'))))
        (sepExists_intro (fun rb' =>
          ⌜AtomSep.CalleeSavedPreservedFor AtomSep.AbiFlavor.sysv rb rb'⌝ ∗
          AtomSep.regsOwn rb' ∗ AtomSep.StackBelow rb.sp cap ∗ target.post rb rb') rb')))
      (hok rb cap hsp (Nat.le_trans hneed hcap))
  refine Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
  refine Entails.trans (by sep_perm :
      (ctx ∗ ctx) ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ target.pre rb ⊢
      ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ (ctx ∗ target.pre rb)) ?_
  exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (hpre rb)))

private def eqV4Spec (ptrA theirEkPtr : BitVec 64) (dqEk : Dfrac) (pkA theirEk : PublicKey) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1
    (fun xs => ⌜xs = [ptrA, theirEkPtr]⌝ ∗ PublicKeyAt ptrA .full pkA ∗ PublicKeyAt theirEkPtr dqEk theirEk)
    (fun _ rs => ⌜rs = [if pkA == theirEk then 1#64 else 0#64]⌝ ∗ PublicKeyAt ptrA .full pkA ∗ PublicKeyAt theirEkPtr dqEk theirEk)

private def deserV4Spec (sretPtr slicePtr : BitVec 64) (dqRs : Dfrac) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4SretSpec 2 2
    (fun sp xs => ⌜sp = sretPtr ∧ xs = [slicePtr, BitVec.ofNat 64 bs.length] ∧
      bs.length < 2 ^ 63 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 40 ∗ ptsTo slicePtr dqRs bs)
    (fun _ _ => ptsTo slicePtr dqRs bs ∗ CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs))

private def findIdxEnvCtx (pl : LinkPlacement) (dqRs dqEk : Dfrac)
    (theirEkPtr : BitVec 64) (theirEk : PublicKey) : Arm64EnvCtx :=
  { symAddr := findIdxSymAddr pl
    callConvs := findIdxCcTable
    calls := fun sym ccId spec =>
      (sym = 0 ∧ ccId = 1 ∧ ∃ ptrA pkA, spec = eqV4Spec ptrA theirEkPtr dqEk pkA theirEk) ∨
      (sym = 1 ∧ ccId = 2 ∧ ∃ sretPtr slicePtr bs, spec = deserV4Spec sretPtr slicePtr dqRs bs)
    callsInd := fun _ _ _ => False }

private def findIdxRetPost (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (theirEk : PublicKey)
    (ab : AllocaId → BitVec 64) : List Val → SepProp := fun rets =>
  |==> ((⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 192 ∗ emp) ∗
    ProofLib.Arm64.V4.Bridges.matchGprList 2 rets fun rs =>
      ⌜match rcs.findIdx? (fun c => c.senderRatchetKey == theirEk) with
        | some idx => rs = [1#64, BitVec.ofNat 64 idx]
        | none => ∃ u, rs = [0#64, u]⌝ ∗
      ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗
      PublicKeyAt theirEkPtr dqEk theirEk)

private theorem findIdx_ret_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (theirEk : PublicKey)
    (ab : AllocaId → BitVec 64) (hab0_bnd : (ab 0).toNat + 192 ≤ 2 ^ 64)
    (idxV tag : BitVec 64) (res : Option Nat)
    (htag : match res with | some i => tag = 1#64 ∧ idxV = BitVec.ofNat 64 i | none => tag = 0#64)
    (hres : res = rcs.findIdx? (fun c => c.senderRatchetKey == theirEk)) :
    (ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗
      PublicKeyAt theirEkPtr dqEk theirEk ∗ (|==> ptsToUninit (ab 0) 192)) ⊢
    wpBlockTerm arm64V4Arch .erased (findIdxEnvCtx pl dqRs dqEk theirEkPtr theirEk)
      { tlsBase := 0#64 } protoFindRecvChainIdx_l2 ab
      (findIdxRetPost block bufPtr theirEkPtr dqRs dqEk rcs theirEk ab)
      (findIdxRetPost block bufPtr theirEkPtr dqRs dqEk rcs theirEk ab)
      (fun out _ => onExit out) 8 [.int .w64 idxV, .int .w64 tag] := by
  prog_enter; prog_steps_block
  dsimp only [findIdxRetPost, ProofLib.Arm64.V4.Bridges.matchGprList]; rw [← hres]
  refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0) 192) ∗
      (ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗ PublicKeyAt theirEkPtr dqEk theirEk)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0) 192 ∗ emp) ∗
      (ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗ PublicKeyAt theirEkPtr dqEk theirEk)) ?_
  refine AtomSep.sepConj_mono (pure_sepConj_intro_left hab0_bnd Entails.rfl) (pure_sepConj_intro_left ?_ Entails.rfl)
  cases res with
  | none => exact ⟨idxV, by simp [htag]⟩
  | some i => rcases htag with ⟨rfl, rfl⟩; rfl

private theorem protoChainOwn_unpack (block : BitVec 64 → Nat → SepProp) (curPtr : BitVec 64)
    (dqRs : Dfrac) (hd : ReceiverChain) :
    ProtoChainOwn block curPtr dqRs (.ofReceiverChain hd) ⊢
    ∃ₛ pkBuf : BitVec 64,
      ⌜hd.senderRatchetKey.serialize.length < 2 ^ 63 ∧
        pkBuf.toNat + hd.senderRatchetKey.serialize.length ≤ 2 ^ 64⌝ ∗
      ptsToU64 (curPtr + 8#64) dqRs pkBuf ∗
      ptsToU64 (curPtr + 16#64) dqRs (BitVec.ofNat 64 hd.senderRatchetKey.serialize.length) ∗
      ptsTo pkBuf dqRs hd.senderRatchetKey.serialize ∗
      ((ptsToU64 (curPtr + 8#64) dqRs pkBuf ∗
        ptsToU64 (curPtr + 16#64) dqRs (BitVec.ofNat 64 hd.senderRatchetKey.serialize.length) ∗
        ptsTo pkBuf dqRs hd.senderRatchetKey.serialize) -∗
       ProtoChainOwn block curPtr dqRs (.ofReceiverChain hd)) := by
  have hunf : ProtoChainOwn block curPtr dqRs (.ofReceiverChain hd) =
      (⌜curPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
        (∃ₛ cap : Nat, ∃ₛ pBuf : BitVec 64,
          ⌜curPtr.toNat + 24 ≤ 2 ^ 64 ∧ hd.senderRatchetKey.serialize.length ≤ cap ∧
            cap < 2 ^ 63 ∧ pBuf ≠ 0#64 ∧ pBuf.toNat + cap ≤ 2 ^ 64⌝ ∗
          ptsToU64 curPtr dqRs (BitVec.ofNat 64 cap) ∗
          ptsToU64 (curPtr + 8#64) dqRs pBuf ∗
          ptsToU64 (curPtr + 16#64) dqRs (BitVec.ofNat 64 hd.senderRatchetKey.serialize.length) ∗
          if cap = 0 then emp
          else ptsTo pBuf dqRs hd.senderRatchetKey.serialize ∗
            if dqRs = .full then
              ptsToUninit (pBuf + BitVec.ofNat 64 hd.senderRatchetKey.serialize.length)
                (cap - hd.senderRatchetKey.serialize.length) ∗ block pBuf cap
            else emp) ∗
        RustVecU8Own block (curPtr + 24#64) dqRs [] ∗
        DefsLayout.VecProtoMessageKeyOwn block (curPtr + 48#64) dqRs (hd.messageKeys.map .ofGenerator) ∗
        DefsLayout.OptProtoChainKeyOwn block (curPtr + 72#64) dqRs (hd.chainKey.map .ofChainKey)) := rfl
  conv_lhs => rw [hunf]
  refine AtomSep.pure_sepConj_elim_left fun hcur104 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pkCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pkBuf => ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
    (AtomSep.pure_sepConj_elim_left fun ⟨hcur24, hpkLe, hpk63, hpkNz, hpkBnd⟩ => ?_)
  have hser33 : hd.senderRatchetKey.serialize.length = 33 := by
    rcases hd.senderRatchetKey with ⟨⟨bs, hbs⟩⟩; simp [PublicKey.serialize, hbs]
  have hpkCap_nz : pkCap ≠ 0 := by omega
  simp only [hpkCap_nz, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ pkBuf)
  refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (curPtr + 8#64) dqRs pkBuf ∗
         ptsToU64 (curPtr + 16#64) dqRs (BitVec.ofNat 64 hd.senderRatchetKey.serialize.length) ∗
         ptsTo pkBuf dqRs hd.senderRatchetKey.serialize) ∗
        (ptsToU64 curPtr dqRs (BitVec.ofNat 64 pkCap) ∗
         (if dqRs = .full then ptsToUninit (pkBuf + BitVec.ofNat 64 hd.senderRatchetKey.serialize.length)
           (pkCap - hd.senderRatchetKey.serialize.length) ∗ block pkBuf pkCap else emp) ∗
         RustVecU8Own block (curPtr + 24#64) dqRs [] ∗
         DefsLayout.VecProtoMessageKeyOwn block (curPtr + 48#64) dqRs (hd.messageKeys.map .ofGenerator) ∗
         DefsLayout.OptProtoChainKeyOwn block (curPtr + 72#64) dqRs (hd.chainKey.map .ofChainKey))) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
  refine sepConj_mono_right _ (AtomSep.sepImp_intro ?_)
  rw [hunf]; refine pure_sepConj_intro_left hcur104 ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pkCap))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pkBuf))
  simp only [hpkCap_nz, ↓reduceIte]
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hcur24, hpkLe, hpk63, hpkNz, hpkBnd⟩ Entails.rfl))
  sep_cancel

private theorem ab192_reclaim (p : BitVec 64) (pk : PublicKey) (pad7 : List (BitVec 8))
    (hpad7 : pad7.length = 7) :
    (ptsToUninit p 40 ∗ ptsToU8 (p + 40#64) .full 0#8 ∗
      ptsTo (p + 41#64) .full (pk.bytes.toList.take 16) ∗
      ptsTo (p + 57#64) .full (pk.bytes.toList.drop 16) ∗
      ptsTo (p + 73#64) .full pad7 ∗ PublicKeyAt (p + 80#64) .full pk ∗
      ptsToUninit (p + 112#64) 80) ⊢ |==> ptsToUninit p 192 := by
  have hl := pk.bytes.toList_length
  have hpk_sp : ptsTo (p + 41#64) .full pk.bytes.toList =
      (ptsTo (p + 41#64) .full (pk.bytes.toList.take 16) ∗ ptsTo (p + 57#64) .full (pk.bytes.toList.drop 16)) := by
    have ha := AtomSep.ptsTo_append (addr := p + 41#64) (dq := .full)
      (bs1 := pk.bytes.toList.take 16) (bs2 := pk.bytes.toList.drop 16) (by simp [hl])
    simp only [List.take_append_drop, List.length_take, hl, show min 16 32 = 16 from rfl,
      BitVec.add_assoc, BitVec.reduceAdd] at ha; exact ha
  have h1 : ptsToU8 (p + 40#64) .full 0#8 ⊢ |==> ptsToUninit (p + 40#64) 1 :=
    ptsTo_to_uninit (p := p + 40#64) (bs := [0#8]) (n := 1) rfl
  have h2 : ptsTo (p + 41#64) .full (pk.bytes.toList.take 16) ∗ ptsTo (p + 57#64) .full (pk.bytes.toList.drop 16) ⊢
      |==> ptsToUninit (p + 41#64) 32 := by
    rw [← hpk_sp]; exact ptsTo_to_uninit (p := p + 41#64) (bs := pk.bytes.toList) (n := 32) hl
  have h3 : ptsTo (p + 73#64) .full pad7 ⊢ |==> ptsToUninit (p + 73#64) 7 :=
    ptsTo_to_uninit (p := p + 73#64) (bs := pad7) (n := 7) hpad7
  have h4 : PublicKeyAt (p + 80#64) .full pk ⊢ |==> ptsToUninit (p + 80#64) 32 :=
    AtomSep.pure_sepConj_elim_left fun _ => ptsTo_to_uninit (p := p + 80#64) (bs := pk.bytes.toList) (n := 32) hl
  have bp := fun {A B C D : SepProp} (ha : A ⊢ |==> C) (hb : B ⊢ |==> D) =>
    Entails.trans (AtomSep.sepConj_mono ha hb) (AtomSep.bupd_sepConj C D)
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ (bp h1 (bp h2 (bp h3 h4))))
      (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)))
  conv_rhs =>
    rw [show (192 : Nat) = 112 + 80 from rfl, ptsToUninit_add (by decide),
        show (112 : Nat) = 80 + 32 from rfl, ptsToUninit_add (by decide),
        show (80 : Nat) = 40 + 40 from rfl, ptsToUninit_add (by decide),
        show (40 : Nat) = 33 + 7 from rfl, ptsToUninit_add (addr := p + 40#64) (by decide),
        show (33 : Nat) = 1 + 32 from rfl, ptsToUninit_add (addr := p + 40#64) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem findIdx_loop_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (theirEk : PublicKey)
    (ab : AllocaId → BitVec 64) (hab0_bnd : (ab 0).toNat + 192 ≤ 2 ^ 64)
    (rem : List ReceiverChain) :
    ∀ (idx : Nat) (curPtr logPage : BitVec 64) (Frame : SepProp),
      rem ≠ [] →
      104 * (idx + rem.length) < 2 ^ 63 →
      curPtr.toNat + 104 * rem.length ≤ 2 ^ 64 →
      findIdxFrom (fun c => c.senderRatchetKey == theirEk) idx rem =
        rcs.findIdx? (fun c => c.senderRatchetKey == theirEk) →
      (ProtoChainSliceOwn block curPtr dqRs (rem.map .ofReceiverChain) ∗ Frame ⊢
        ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain)) →
      (ProtoChainSliceOwn block curPtr dqRs (rem.map .ofReceiverChain) ∗ Frame ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗ (|==> ptsToUninit (ab 0) 192)) ⊢
      wpBlockTerm arm64V4Arch .erased (findIdxEnvCtx pl dqRs dqEk theirEkPtr theirEk)
        { tlsBase := 0#64 } protoFindRecvChainIdx_l2 ab
        (findIdxRetPost block bufPtr theirEkPtr dqRs dqEk rcs theirEk ab)
        (findIdxRetPost block bufPtr theirEkPtr dqRs dqEk rcs theirEk ab)
        (fun out _ => onExit out) 4
        [.int .w64 (BitVec.ofNat 64 idx), .int .w64 theirEkPtr, .int .w64 1#64,
         .int .w64 (curPtr + 16#64), .int .w64 (BitVec.ofNat 64 (104 * rem.length)),
         .int .w64 (ab 0 + 41#64), .int .w64 logPage] := by
  have hab0_sp2 : ptsToUninit (ab 0) 192 =
      (ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 40#64) 40 ∗
       ptsToUninit (ab 0 + 80#64) 32 ∗ ptsToUninit (ab 0 + 112#64) 80) := by
    conv_lhs =>
      rw [show (192 : Nat) = 112 + 80 from rfl, ptsToUninit_add (by decide),
          show (112 : Nat) = 80 + 32 from rfl, ptsToUninit_add (by decide),
          show (80 : Nat) = 40 + 40 from rfl, ptsToUninit_add (by decide)]
    simp only [sepConj_assoc]
  induction rem with
  | nil => intro _ _ _ _ hne; exact absurd rfl hne
  | cons hd tl ih =>
    intro idx curPtr logPage Frame _ h104_r hcur_r hfind_eq hframe
    prog_enter; prog_pure_n 2
    refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0) 192) ∗
        (ProtoChainSliceOwn block curPtr dqRs ((hd :: tl).map .ofReceiverChain) ∗ Frame ∗
          PublicKeyAt theirEkPtr dqEk theirEk)) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
    refine Entails.trans (AtomSep.bupd_mono ?_)
      (ProofLib.Arm64.V5.instElimBupdArm64WpOpsLoad _ _ _ _ _ _ _ _ _).elim_bupd
    simp only [List.map_cons, ProtoChainSliceOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ProtoChainOwn block curPtr dqRs (.ofReceiverChain hd) ∗
        (ProtoChainSliceOwn block (curPtr + 104#64) dqRs (tl.map .ofReceiverChain) ∗ Frame ∗
          PublicKeyAt theirEkPtr dqEk theirEk ∗ ptsToUninit (ab 0) 192)) ?_
    refine Entails.trans (sepConj_mono_left _ (protoChainOwn_unpack block curPtr dqRs hd)) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pkBuf => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
      (AtomSep.pure_sepConj_elim_left fun ⟨hpk63, hpkBnd⟩ => ?_)
    let hdWand := (ptsToU64 (curPtr + 8#64) dqRs pkBuf ∗
      ptsToU64 (curPtr + 16#64) dqRs (BitVec.ofNat 64 hd.senderRatchetKey.serialize.length) ∗
      ptsTo pkBuf dqRs hd.senderRatchetKey.serialize) -∗
      ProtoChainOwn block curPtr dqRs (.ofReceiverChain hd)
    conv_lhs => rw [hab0_sp2]
    prog_steps_block
    have hDeserCall : (findIdxEnvCtx pl dqRs dqEk theirEkPtr theirEk).calls 1 2
        (deserV4Spec (ab 0 + 40#64) pkBuf dqRs hd.senderRatchetKey.serialize) :=
      Or.inr ⟨rfl, rfl, ab 0 + 40#64, pkBuf, hd.senderRatchetKey.serialize, rfl⟩
    let frameDeser : SepProp :=
      ptsToU64 (curPtr + 8#64) dqRs pkBuf ∗
      ptsToU64 (curPtr + 16#64) dqRs (BitVec.ofNat 64 hd.senderRatchetKey.serialize.length) ∗
      hdWand ∗ ProtoChainSliceOwn block (curPtr + 104#64) dqRs (tl.map .ofReceiverChain) ∗
      Frame ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
      ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 80#64) 32 ∗ ptsToUninit (ab 0 + 112#64) 80
    refine ProofLib.Arm64.V4.Bridges.wpOps_call_mkV4GprSpec_void_erased (F := frameDeser)
      (argBvs := [pkBuf, BitVec.ofNat 64 hd.senderRatchetKey.serialize.length, ab 0 + 40#64])
      hDeserCall rfl rfl ?_ ?_
    · dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hpk63, by bv_omega, hpkBnd⟩ Entails.rfl))
      dsimp only [frameDeser, hdWand]; sep_perm
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    rw [publicKey_deserialize_serialize]; dsimp only [CurvePubKeyResultOwn]
    refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ pad7 : List (BitVec 8), ⌜(ab 0 + 40#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
          ptsToU8 (ab 0 + 40#64) .full 0#8 ∗ PublicKeyAt (ab 0 + 40#64 + 1#64) .full hd.senderRatchetKey ∗
          ptsTo (ab 0 + 40#64 + 33#64) .full pad7) ∗
        ptsTo pkBuf dqRs hd.senderRatchetKey.serialize ∗ frameDeser) ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun pad7 =>
      Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (AtomSep.pure_sepConj_elim_left fun ⟨_, hpad7⟩ => ?_)
    prog_steps_block
    rw [show ab 0 + 40#64 + 1#64 = ab 0 + 41#64 by bv_omega, show ab 0 + 40#64 + 33#64 = ab 0 + 73#64 by bv_omega]
    have hunf_pk : PublicKeyAt (ab 0 + 41#64) .full hd.senderRatchetKey =
        (⌜(ab 0 + 41#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 41#64) .full hd.senderRatchetKey.bytes.toList) := rfl
    conv_lhs => rw [hunf_pk]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0 + 41#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsToU8 (ab 0 + 40#64) .full 0#8 ∗ ptsTo (ab 0 + 41#64) .full hd.senderRatchetKey.bytes.toList ∗
        ptsTo (ab 0 + 73#64) .full pad7 ∗ ptsTo pkBuf dqRs hd.senderRatchetKey.serialize ∗ frameDeser) ?_
    refine AtomSep.pure_sepConj_elim_left fun _ => ?_
    have hl := hd.senderRatchetKey.bytes.toList_length
    have hpk_sp : ptsTo (ab 0 + 41#64) .full hd.senderRatchetKey.bytes.toList =
        (ptsTo (ab 0 + 41#64) .full (hd.senderRatchetKey.bytes.toList.take 16) ∗
         ptsTo (ab 0 + 57#64) .full (hd.senderRatchetKey.bytes.toList.drop 16)) := by
      have ha := AtomSep.ptsTo_append (addr := ab 0 + 41#64) (dq := .full)
        (bs1 := hd.senderRatchetKey.bytes.toList.take 16) (bs2 := hd.senderRatchetKey.bytes.toList.drop 16) (by simp [hl])
      simp only [List.take_append_drop, List.length_take, hl, show min 16 32 = 16 from rfl,
        BitVec.add_assoc, BitVec.reduceAdd] at ha; exact ha
    have htk_len : (hd.senderRatchetKey.bytes.toList.take 16).length = 16 := by simp [hl]
    have hdr_len : (hd.senderRatchetKey.bytes.toList.drop 16).length = 16 := by simp [hl]
    have hsp80 : ptsToUninit (ab 0 + 80#64) 32 = (ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16) := by
      rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    dsimp only [frameDeser]; conv_lhs => rw [hpk_sp, hsp80]
    prog_enter; prog_steps_block
    let bsLo := ProofLib.V4.Val.encodeLE .w128 (ProofLib.V4.Val.decodeLE .w128
      (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 (hd.senderRatchetKey.bytes.toList.take 16))))
    let bsHi := ProofLib.V4.Val.encodeLE .w128 (ProofLib.V4.Val.decodeLE .w128
      (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 (hd.senderRatchetKey.bytes.toList.drop 16))))
    have hpack_pk80 : (ptsTo (ab 0 + 80#64) .full bsLo ∗ ptsTo (ab 0 + 96#64) .full bsHi) ⊢
        PublicKeyAt (ab 0 + 80#64) .full hd.senderRatchetKey := by
      have h1 : bsLo = hd.senderRatchetKey.bytes.toList.take 16 := by
        dsimp only [bsLo]; rw [List.drop_zero, List.take_of_length_le (by simp [htk_len]),
            ProofLib.V4.Val.encodeLE_decodeLE .w128 htk_len]
      have h2 : bsHi = hd.senderRatchetKey.bytes.toList.drop 16 := by
        dsimp only [bsHi]; rw [List.drop_zero, List.take_of_length_le (by simp [hdr_len]),
            ProofLib.V4.Val.encodeLE_decodeLE .w128 hdr_len]
      have ha := AtomSep.ptsTo_append (addr := ab 0 + 80#64) (dq := .full)
        (bs1 := hd.senderRatchetKey.bytes.toList.take 16) (bs2 := hd.senderRatchetKey.bytes.toList.drop 16) (by simp [htk_len])
      simp only [List.take_append_drop, htk_len, BitVec.add_assoc, BitVec.reduceAdd] at ha
      rw [h1, h2, ← ha]; exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
    have hEqCall : (findIdxEnvCtx pl dqRs dqEk theirEkPtr theirEk).calls 0 1
        (eqV4Spec (ab 0 + 80#64) theirEkPtr dqEk hd.senderRatchetKey theirEk) :=
      Or.inl ⟨rfl, rfl, ab 0 + 80#64, hd.senderRatchetKey, rfl⟩
    let frameEq : SepProp :=
      ptsToU64 (curPtr + 8#64) dqRs pkBuf ∗
      ptsToU64 (curPtr + 16#64) dqRs (BitVec.ofNat 64 hd.senderRatchetKey.serialize.length) ∗
      ptsTo pkBuf dqRs hd.senderRatchetKey.serialize ∗ hdWand ∗
      ProtoChainSliceOwn block (curPtr + 104#64) dqRs (tl.map .ofReceiverChain) ∗ Frame ∗
      ptsToUninit (ab 0) 40 ∗ ptsToU8 (ab 0 + 40#64) .full 0#8 ∗
      ptsTo (ab 0 + 41#64) .full (hd.senderRatchetKey.bytes.toList.take 16) ∗
      ptsTo (ab 0 + 57#64) .full (hd.senderRatchetKey.bytes.toList.drop 16) ∗
      ptsTo (ab 0 + 73#64) .full pad7 ∗ ptsToUninit (ab 0 + 112#64) 80
    refine ProofLib.Arm64.V4.Bridges.wpOps_call_mkV4GprSpec_ret64_erased
      (F := frameEq) (argBvs := [ab 0 + 80#64, theirEkPtr]) hEqCall rfl rfl ?_ fun eqRet => ?_
    · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl (sepConj_mono_left _ hpack_pk80)))
      dsimp only [frameEq, bsLo, bsHi]; sep_perm
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
      (AtomSep.pure_sepConj_elim_left fun heqRet => ?_)
    simp only [List.cons.injEq, and_true] at heqRet; subst eqRet
    prog_steps_block
    have hrepack : (PublicKeyAt (ab 0 + 80#64) .full hd.senderRatchetKey ∗ PublicKeyAt theirEkPtr dqEk theirEk) ∗ frameEq ⊢
        ProtoChainSliceOwn block (curPtr + 104#64) dqRs (tl.map .ofReceiverChain) ∗
        (ProtoChainOwn block curPtr dqRs (.ofReceiverChain hd) ∗ Frame) ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗ (|==> ptsToUninit (ab 0) 192) := by
      refine Entails.trans ?_ (sepConj_mono_right _ (AtomSep.sepConj_mono
        (sepConj_mono_left _ (AtomSep.sepImp_elim (P := hdWand) Entails.rfl))
        (sepConj_mono_right _ (ab192_reclaim (ab 0) hd.senderRatchetKey pad7 hpad7))))
      dsimp only [frameEq]; sep_perm
    have hpack_all : (PublicKeyAt (ab 0 + 80#64) .full hd.senderRatchetKey ∗ PublicKeyAt theirEkPtr dqEk theirEk) ∗ frameEq ⊢
        ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗ (|==> ptsToUninit (ab 0) 192) :=
      Entails.trans hrepack (Entails.trans (by sep_perm : _ ⊢
          ((ProtoChainOwn block curPtr dqRs (.ofReceiverChain hd) ∗
            ProtoChainSliceOwn block (curPtr + 104#64) dqRs (tl.map .ofReceiverChain)) ∗ Frame) ∗
          PublicKeyAt theirEkPtr dqEk theirEk ∗ (|==> ptsToUninit (ab 0) 192))
        (sepConj_mono_left _ (Entails.trans (by simp only [List.map_cons, ProtoChainSliceOwn]; exact Entails.rfl) hframe)))
    cases hmatch : (hd.senderRatchetKey == theirEk) with
    | true =>
      simp only [↓reduceIte]; prog_branch_true
      exact Entails.trans hpack_all
        (findIdx_ret_wp block bufPtr theirEkPtr dqRs dqEk rcs theirEk ab hab0_bnd
          (BitVec.ofNat 64 idx) 1#64 (some idx) ⟨rfl, rfl⟩ (by rw [← hfind_eq]; simp [findIdxFrom, hmatch]))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; prog_branch_false; prog_enter; prog_steps_block
      cases tl with
      | nil =>
        simp only [List.length_cons, List.length_nil]; prog_branch_true; prog_enter
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := arm64V4Arch) fun v hv => ?_
        cases v with
        | int w u =>
          cases w with
          | w64 =>
            prog_steps_block
            exact Entails.trans hpack_all
              (findIdx_ret_wp block bufPtr theirEkPtr dqRs dqEk rcs theirEk ab hab0_bnd
                u 0#64 none rfl (by rw [← hfind_eq]; simp [findIdxFrom, hmatch]))
          | _ => cases hv
        | _ => cases hv
      | cons hd2 tl2 =>
        have hne104 : BitVec.ofNat 64 (104 * (hd :: hd2 :: tl2).length) ≠ 104#64 := by
          intro h0; have ht := congrArg BitVec.toNat h0
          have hlt : 104 * (hd :: hd2 :: tl2).length < 2 ^ 64 := by simp at h104_r ⊢; omega
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (104#64 : BitVec 64).toNat = 104 from rfl] at ht
          simp at ht
        prog_branch_false
        rw [show BitVec.ofNat 64 (104 * (hd :: hd2 :: tl2).length) - 104#64 = BitVec.ofNat 64 (104 * (hd2 :: tl2).length) by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega,
            show BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) by bv_omega,
            show curPtr + 120#64 = (curPtr + 104#64) + 16#64 by bv_omega]
        exact Entails.trans hrepack
          (ih (idx + 1) (curPtr + 104#64) logPage (ProtoChainOwn block curPtr dqRs (.ofReceiverChain hd) ∗ Frame)
            (by simp) (by simp at h104_r ⊢; omega) (by simp at hcur_r ⊢; bv_omega)
            (by rw [← hfind_eq]; simp [findIdxFrom, hmatch])
            (Entails.trans (by simp only [List.map_cons, ProtoChainSliceOwn]; sep_perm) hframe))

/-- `RatchetState::find_receiver_chain_index` (`P113`) satisfies `findReceiverChainIndexSpec`,
parameterized over the two `CoreCurve` callees (`publicKeyEqSym`, `publicKeyDeserializeSym`). -/
theorem find_receiver_chain_index_of_curve {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (theirEk : PublicKey)
    (hpl : ProtocolPlacementCore pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hpkEq : ∀ ptrA ptrB dqA dqB pkA pkB,
      AbiCallOk onExit (pl.symAddr publicKeyEqSym) ctx
        (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB))
    (hpkDeser : ∀ sretPtr slicePtr dqSlice bs,
      AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) ctx
        (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs)) :
    AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
      (findReceiverChainIndexSpec block bufPtr theirEkPtr dqRs dqEk rcs theirEk) := by
  have hPers : SepPersistent ctx := inferInstance
  have hcode : ctx ⊢ CodeAtomLoaded findRecvChainIdxAtom pl :=
    Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel)
  have hven : ctx ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded findRecvChainIdxAtom protoFindRecvChainIdx_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomLiveVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers findRecvChainIdxAtom.id off))
  have hro1a0 : ctx ⊢ RODataAtomLoaded cst16_off1a0Atom pl :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (ro_alias_cst16_off1a0 hpl))
  have hro1b0 : ctx ⊢ RODataAtomLoaded cst16_off1b0Atom pl :=
    Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel)
  have hro38 : ctx ⊢ ProtocolFindRecvChainCst8Ctx pl :=
    Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel)
  have h1a0_pts : ctx ⊢ ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded cst16_off1a0Atom.bytes :=
    Entails.trans hro1a0 (roDataAtomLoaded_noRelocs rfl (by decide))
  have h1b0_pts : ctx ⊢ ptsTo (pl.atomAddr cst16_off1b0Atom.id) .discarded cst16_off1b0Atom.bytes :=
    Entails.trans hro1b0 (roDataAtomLoaded_noRelocs rfl (by decide))
  let roCtx : SepProp :=
    ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded cst16_off1a0Atom.bytes ∗
    ptsTo (pl.atomAddr cst16_off1b0Atom.id) .discarded cst16_off1b0Atom.bytes ∗
    ProtocolFindRecvChainCst8Ctx pl
  have hro_ctx : ctx ⊢ roCtx :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (AtomSep.sepConj_mono h1a0_pts (Entails.trans (Entails.of_eq (pers_dup ctx))
        (AtomSep.sepConj_mono h1b0_pts hro38)))
  let envCtx := findIdxEnvCtx pl dqRs dqEk theirEkPtr theirEk
  have hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
      (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      desc ∈ protoFindRecvChainIdx_hints.callees →
      findIdxCcTable.lookup desc.ccId = some calleeCc →
      ProofLib.Arm64.V4.callConvToCallSig? calleeCc
        ((fun d : Arm64AtomCalleeDesc => if d.sym == 0 then 80 else 0) desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)) := by
    intro desc calleeCc sig spec hd hcc hsig hcall
    simp only [protoFindRecvChainIdx_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp only [findIdxCcTable, arm64CallConvTableOf] at hcc
      have hcc' : calleeCc = aapcs64CallConv 2 1 0 0 false := by simpa using hcc.symm
      subst hcc'
      have hsig_eq : ProofLib.Arm64.V4.callConvToCallSig? (aapcs64CallConv 2 1 0 0 false) 80 .sysv =
          some (AtomSep.ABI.V2.CallSig.c 2 1 80 .sysv) := rfl
      have hsig' : sig = AtomSep.ABI.V2.CallSig.c 2 1 80 .sysv := Option.some.inj (hsig.symm.trans hsig_eq)
      subst hsig'
      rcases hcall with ⟨_, _, ptrA, pkA, rfl⟩ | ⟨h0, _⟩
      · refine ⟨rfl, ?_⟩
        have hfn := AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (ccId := 1) (nArgs := 2) (nRets := 1) (stackNeed := 80)
          (preFn := fun xs => ⌜xs = [ptrA, theirEkPtr]⌝ ∗ PublicKeyAt ptrA .full pkA ∗ PublicKeyAt theirEkPtr dqEk theirEk)
          (postFn := fun _ rs => ⌜rs = [if pkA == theirEk then 1#64 else 0#64]⌝ ∗ PublicKeyAt ptrA .full pkA ∗ PublicKeyAt theirEkPtr dqEk theirEk)
          (Nat.le_refl 80)
          (fun rb => by
            dsimp only [publicKeyEqSpec, ProofLib.Arm64.V5.aapcs64GprVals]
            exact AtomSep.pure_sepConj_elim_left fun h => by
              simp only [List.cons.injEq, and_true] at h
              exact pure_sepConj_intro_left h Entails.rfl)
          (fun _ rb' => by
            dsimp only [publicKeyEqSpec, ProofLib.Arm64.V5.aapcs64GprVals]
            exact AtomSep.pure_sepConj_elim_left fun h =>
              pure_sepConj_intro_left (by simp [h]) Entails.rfl)
          (hpkEq ptrA theirEkPtr .full dqEk pkA theirEk)
        simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget, publicKeyEqSym, eqV4Spec] using hfn
      · cases h0
    · simp only [findIdxCcTable, arm64CallConvTableOf] at hcc
      have hcc' : calleeCc = aapcs64Sret 2 := by simpa [aapcs64Sret] using hcc.symm
      subst hcc'
      have hsig_eq : ProofLib.Arm64.V4.callConvToCallSig? (aapcs64Sret 2) 0 .sysv =
          some (ProofLib.Arm64.V4.aapcs64SretCallSig 2 0 .sysv) := rfl
      have hsig' : sig = ProofLib.Arm64.V4.aapcs64SretCallSig 2 0 .sysv := Option.some.inj (hsig.symm.trans hsig_eq)
      subst hsig'
      rcases hcall with ⟨h1, _⟩ | ⟨_, _, sretPtr, slicePtr, bs, rfl⟩
      · cases h1
      · refine ⟨rfl, ?_⟩
        have hfn := AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk_sret (ccId := 2) (nArgs := 2) (stackNeed := 0)
          (preFn := fun sp xs => ⌜sp = sretPtr ∧ xs = [slicePtr, BitVec.ofNat 64 bs.length] ∧
            bs.length < 2 ^ 63 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
            ptsToUninit sretPtr 40 ∗ ptsTo slicePtr dqRs bs)
          (postFn := fun _ _ => ptsTo slicePtr dqRs bs ∗ CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs))
          (Nat.le_refl 0)
          (fun rb => by
            dsimp only [publicKeyDeserializeSpec, ProofLib.Arm64.V5.aapcs64GprVals]
            exact AtomSep.pure_sepConj_elim_left fun h => by
              rcases h with ⟨hsp, hxs, h1, h2, h3⟩
              simp only [List.cons.injEq, and_true] at hxs
              exact pure_sepConj_intro_left ⟨hsp, hxs.1, hxs.2, h1, h2, h3⟩ Entails.rfl)
          (fun _ _ => by dsimp only [publicKeyDeserializeSpec]; exact Entails.rfl)
          (hpkDeser sretPtr slicePtr dqRs bs)
        simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget, publicKeyDeserializeSym, deserV4Spec] using hfn
  have hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ protoFindRecvChainIdx_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
    intro desc hd
    simp only [protoFindRecvChainIdx_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [envCtx, findIdxEnvCtx, findIdxSymAddr, cst16_off1a0Atom, cst16_off1b0Atom, cst8_off38Atom,
        maxLogLevelFilterSym, AtomSep.ObjLink.LinkPlacement.resolveTarget] <;> rfl
  have hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx envCtx
      (aapcs64CallConv 3 2 0 0 false) (304 + 80) .sysv
      (FrameChunksAbLayout 304 protoFindRecvChainIdx_hints.chunks) protoFindRecvChainIdx_l2 :=
    Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := protoFindRecvChainIdx_l2)
      (fnLo := protoFindRecvChainIdx_l1) (hPers := hPers) rfl (Entails.refl ctx)
      (ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx hPers protoFindRecvChainIdx_l1
        protoFindRecvChainIdx_l2 (ProofLib.V4.L2.L2Hints.canonical .erased)
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx) (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)
        protoFindRecvChainIdx_cert2)
      (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit findRecvChainIdxAtom pl ctx
        findIdxCcTable (aapcs64CallConv 3 2 0 0 false) protoFindRecvChainIdx_hints protoFindRecvChainIdx_l1
        envCtx 80 (fun d => if d.sym == 0 then 80 else 0)
        rfl (by intro _ h; exact h) findIdx_no_tls hcode hven protoFindRecvChainIdx_cert1
        (by intro d hd; simp only [protoFindRecvChainIdx_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl <;> decide)
        hCalls hDataRefs)
  let v4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 0 3 2
      (fun xs =>
        ⌜xs = [bufPtr, BitVec.ofNat 64 rcs.length, theirEkPtr] ∧
          104 * rcs.length < 2 ^ 63 ∧
          (rcs.length = 0 ∨ bufPtr.toNat + 104 * rcs.length ≤ 2 ^ 64)⌝ ∗
        roCtx ∗
        ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗
        PublicKeyAt theirEkPtr dqEk theirEk)
      (fun _ rs =>
        ⌜match rcs.findIdx? (fun c => c.senderRatchetKey == theirEk) with
          | some idx => rs = [1#64, BitVec.ofNat 64 idx]
          | none => ∃ u, rs = [0#64, u]⌝ ∗
        ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗
        PublicKeyAt theirEkPtr dqEk theirEk)
  have hOk : AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec (aapcs64CallConv 3 2 0 0 false) (304 + 80) v4Spec) .sysv := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower ?_
    intro args ab hab
    dsimp only [v4Spec, mkV4GprSpec]
    let postQ : List Val → List Val → SepProp := fun vals rets =>
      |==> (allocaRes protoFindRecvChainIdx_l2.allocas ab ∗
        ProofLib.Arm64.V4.Bridges.matchGprList 3 vals fun _ =>
          ProofLib.Arm64.V4.Bridges.matchGprList 2 rets fun rs =>
            ⌜match rcs.findIdx? (fun c => c.senderRatchetKey == theirEk) with
              | some idx => rs = [1#64, BitVec.ofNat 64 idx]
              | none => ∃ u, rs = [0#64, u]⌝ ∗
            ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗
            PublicKeyAt theirEkPtr dqEk theirEk)
    refine ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim3
      (Q := fun vals => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } protoFindRecvChainIdx_l2 ab
        (postQ vals) (postQ vals) (fun out _ => onExit out) vals)
      fun a0 a1 a2 => ?_
    dsimp only [postQ, ProofLib.Arm64.V4.Bridges.matchGprList]
    have hab0_al : (ab 0).toNat % 16 = 0 := by
      rcases hab with ⟨sp0, hsp16, rfl⟩
      have heq : ProofLib.Arm64.V4.frameChunksAb sp0 304 protoFindRecvChainIdx_hints.chunks 0 = sp0 - 304#64 := by
        change sp0 + BitVec.ofInt 64 (-304) = sp0 - 304#64; bv_omega
      rw [heq]; bv_omega
    rw [show allocaRes protoFindRecvChainIdx_l2.allocas ab =
        (⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 192 ∗ emp) from rfl]
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
      (AtomSep.pure_sepConj_elim_left fun ⟨hargs, h104, hbufOr⟩ => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗ roCtx ∗
        ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗ ptsToUninit (ab 0) 192) ?_
    refine AtomSep.pure_sepConj_elim_left fun hab0_bnd => ?_
    simp only [List.cons.injEq, and_true] at hargs; rcases hargs with ⟨ha0, ha1, ha2⟩; subst a0 a1 a2
    prog_enter; prog_steps_block
    cases rcs with
    | nil =>
      simp only [List.length_nil]; prog_branch_true; prog_enter
      refine ProofLib.V4.Tactics.wpOps_undef_erased (A := arm64V4Arch) fun v hv => ?_
      cases v with
      | int w u =>
        cases w with
        | w64 =>
          prog_steps_block
          refine Entails.trans ?_ (findIdx_ret_wp block bufPtr theirEkPtr dqRs dqEk [] theirEk ab hab0_bnd u 0#64 none rfl rfl)
          exact Entails.trans (by sep_cancel : _ ⊢ ProtoChainSliceOwn block bufPtr dqRs ([].map .ofReceiverChain) ∗
            PublicKeyAt theirEkPtr dqEk theirEk ∗ ptsToUninit (ab 0) 192)
            (sepConj_mono_right _ (sepConj_mono_right _ (bupd_intro _)))
        | _ => cases hv
      | _ => cases hv
    | cons rc rest =>
      have hlen_ne0 : BitVec.ofNat 64 (rc :: rest).length ≠ 0#64 := by
        simp only [List.length_cons] at h104 ⊢; bv_omega
      prog_branch_false; prog_enter
      dsimp only [roCtx, ProtocolFindRecvChainCst8Ctx]
      refine Entails.trans (by sep_perm : _ ⊢
          (∃ₛ bs38 : List (BitVec 8), ⌜bs38.length = 8⌝ ∗ ptsTo (pl.atomAddr cst8_off38Atom.id) .discarded bs38) ∗
          ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded cst16_off1a0Atom.bytes ∗
          ptsTo (pl.atomAddr cst16_off1b0Atom.id) .discarded cst16_off1b0Atom.bytes ∗
          ProtoChainSliceOwn block bufPtr dqRs ((rc :: rest).map .ofReceiverChain) ∗
          PublicKeyAt theirEkPtr dqEk theirEk ∗ ptsToUninit (ab 0) 192) ?_
      rw [AtomSep.sepExists_sepConj_left]
      refine AtomSep.sepExists_elim fun bs38 =>
        Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (AtomSep.pure_sepConj_elim_left fun hbs38 => ?_)
      have hab0_sp1 : ptsToUninit (ab 0) 192 =
          (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 160) := by
        conv_lhs =>
          rw [show (192 : Nat) = 32 + 160 from rfl, ptsToUninit_add (by decide),
              show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
        simp only [sepConj_assoc]
      have hsym0 : arm64V4Arch.symAddr envCtx 0 = pl.atomAddr cst16_off1a0Atom.id := rfl
      have hsym1 : arm64V4Arch.symAddr envCtx 1 = pl.atomAddr cst16_off1b0Atom.id := rfl
      have hsym2 : arm64V4Arch.symAddr envCtx 2 = pl.atomAddr cst8_off38Atom.id := rfl
      have h1a0_len : cst16_off1a0Atom.bytes.length = 16 := rfl
      have h1b0_len : cst16_off1b0Atom.bytes.length = 16 := rfl
      conv_lhs => rw [hab0_sp1, ← hsym0, ← hsym1, ← hsym2]
      prog_steps_block
      let b1b0 := ProofLib.V4.Val.encodeLE .w128 (ProofLib.V4.Val.decodeLE .w128
        (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 cst16_off1b0Atom.bytes)))
      let b1a0 := ProofLib.V4.Val.encodeLE .w128 (ProofLib.V4.Val.decodeLE .w128
        (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 cst16_off1a0Atom.bytes)))
      have hf_ab32 : (ptsTo (ab 0) .full b1b0 ∗ ptsTo (ab 0 + 16#64) .full b1a0 ∗
          ptsToUninit (ab 0 + 32#64) 160) ⊢ |==> ptsToUninit (ab 0) 192 := by
        refine Entails.trans (AtomSep.sepConj_mono (ptsTo_to_uninit (ProofLib.V4.Val.encodeLE_length .w128 _))
          (AtomSep.sepConj_mono (ptsTo_to_uninit (ProofLib.V4.Val.encodeLE_length .w128 _)) (bupd_intro _))) ?_
        refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))
          (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono (by rw [hab0_sp1]; sep_perm)))
      rw [show ((ab 0 + 40#64) ||| 1#64) = ab 0 + 41#64 by rw [orr1_eq_add1 (by bv_omega)]; bv_omega,
          show BitVec.ofNat 64 (rc :: rest).length * 104#64 = BitVec.ofNat 64 (104 * (rc :: rest).length) by bv_omega]
      have hcurBnd : bufPtr.toNat + 104 * (rc :: rest).length ≤ 2 ^ 64 := hbufOr.resolve_left (by simp)
      refine Entails.trans ?_
        (findIdx_loop_wp block bufPtr theirEkPtr dqRs dqEk (rc :: rest) theirEk ab hab0_bnd
          (rc :: rest) 0 bufPtr _ emp (by simp) (by simpa using h104) hcurBnd
          (findIdxFrom_zero _ _) (by sep_cancel))
      refine Entails.trans (by sep_cancel :
        _ ⊢ ProtoChainSliceOwn block bufPtr dqRs ((rc :: rest).map .ofReceiverChain) ∗ emp ∗
          PublicKeyAt theirEkPtr dqEk theirEk ∗
          (ptsTo (ab 0) .full b1b0 ∗ ptsTo (ab 0 + 16#64) .full b1a0 ∗ ptsToUninit (ab 0 + 32#64) 160)) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hf_ab32))
  refine abiCallOk_conseq_ctx (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec (aapcs64CallConv 3 2 0 0 false) (304 + 80) v4Spec)
    (Nat.le_refl _) ?_ ?_ hOk
  · intro rb
    simp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, mkV4GprSpec, findReceiverChainIndexSpec,
      ProofLib.Arm64.V4.readCallConvArgs, aapcs64CallConv, ProofLib.Arm64.V4.aapcs64GprLocs,
      ProofLib.Arm64.V4.aapcs64VecLocs, ProofLib.Arm64.V4.mkArm64CallConv,
      ProofLib.Arm64.V4.Arm64Loc.readMachineRegs, ProofLib.Arm64.V4.Arm64Loc.x0,
      ProofLib.Arm64.V4.Arm64Loc.x1, ProofLib.Arm64.V4.Arm64Loc.x2,
      ProofLib.Arm64.V4.Bridges.matchGprList,
      List.map, List.take, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    refine Entails.trans (sepConj_mono_left _ hro_ctx) ?_
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, h104, hbuf⟩ => ?_
    exact pure_sepConj_intro_left ⟨by change [rb.x0, rb.x1, rb.x2] = _; simp [hx0, hx1, hx2], h104, hbuf⟩ (by sep_perm)
  · intro _ rb'
    simp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, mkV4GprSpec, findReceiverChainIndexSpec, FindIdxRetRegs,
      ProofLib.Arm64.V4.readCallConvArgs, ProofLib.Arm64.V4.readCallConvRets,
      aapcs64CallConv, ProofLib.Arm64.V4.aapcs64GprLocs,
      ProofLib.Arm64.V4.aapcs64VecLocs, ProofLib.Arm64.V4.mkArm64CallConv,
      ProofLib.Arm64.V4.Arm64Loc.readMachineRegs, ProofLib.Arm64.V4.Arm64Loc.x0,
      ProofLib.Arm64.V4.Arm64Loc.x1, ProofLib.Arm64.V4.Arm64Loc.x2,
      ProofLib.Arm64.V4.Bridges.matchGprList,
      List.map, List.take, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    refine AtomSep.pure_sepConj_elim_left fun hres => pure_sepConj_intro_left ?_ Entails.rfl
    cases h : rcs.findIdx? (fun c => c.senderRatchetKey == theirEk) with
    | none => rw [h] at hres; rcases hres with ⟨u, hu⟩; simp at hu; exact hu.1
    | some idx => rw [h] at hres; simp at hres; exact hres

/-- `RatchetState::find_receiver_chain_index` (`P113`) closed against `CoreCurve` (`0-sorry`). -/
theorem find_receiver_chain_index_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (theirEk : PublicKey)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
      (findReceiverChainIndexSpec block bufPtr theirEkPtr dqRs dqEk rcs theirEk) :=
  find_receiver_chain_index_of_curve block bufPtr theirEkPtr dqRs dqEk rcs theirEk
    hpl hfind hro
    (fun ptrA ptrB dqA dqB pkA pkB =>
      public_key_eq_sym_ok ptrA ptrB dqA dqB pkA pkB hpl hcore hbb)
    (fun sretPtr slicePtr dqSlice bs =>
      public_key_deserialize_sym_ok sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd)

end LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
