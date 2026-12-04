/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode2 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SessionEncodeRawDecomp
import LibsignalBinary.Proofs.Protocol.SessionEncode3
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `SessionStructure::encode_raw` (`Protocol.SessionEncode4`, `P030`)

Proves `0-sorry` `AbiCallOk` contracts for `P030`:
`<SessionStructure as prost::Message>::encode_raw::<Vec<u8>>` (`697` instructions) via
`ProofLib.VDec` (`GeneratedLean.VDec.SessionEncodeRawDecomp`) on both `SessionStructureU32Own`
and `SessionStructureOwn` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionEncode4

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own OptProtoChainKeyOwn VecProtoMessageKeyOwn
  ProtoChainData ProtoChainOwn ProtoChainSliceOwn
  VecProtoChainOwn OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn
  ProtoPendingKyberData OptPendingKyberOwn ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn prostEncodeVarintCapSpec ProtocolProstPrimitives
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen u32Proto3FieldLen optU32FieldLen bytesProto3FieldLen
  i32Proto3FieldLen u64Proto3FieldLen nestedMsgFieldLen optU32Tag
  bv_ofNat_add cap_add_one_beq_zero_ne_true
  hw_varint_raw hw_varint_plus_one lsr64_ubfm6_eq hw_bytes_field_len
  ofNat64_eq_zero_iff ofNat64_ne_zero_iff encLenMessageKeyAtom
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (
  protoPendingPreKeyEncodedLen protoPendingKyberEncodedLen encLenChainAtom
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeProto3U32 encodeOptU32 encodeProto3Bytes encodeProto3I32 encodeProto3U64
  encodeDelimited encodeChainField encodeChainField_6 encodeChainField_7
  encodeOptChain encodeChainList encodePendingPreKey encodeOptPendingPreKey
  encodePendingKyber encodeOptPendingKyber encodeSessionStructure
  OptPendingPreKeyU32Own SessionStructureU32Own vecU8CapOwn_pure
)
open LibsignalBinary.Proofs.Protocol.SessionEncode2 (
  prostEncodeChainAtom encodePendingPreKey_length encodePendingKyber_length
  VecCapFacts vecU8CapOwn_drop_pure vecU8CapOwn_close_byte
  vecU8CapOwn_drop_copy vecU8CapOwn_close_slice
  memcpy_cap_pure VecDataRest vecDataRest_of_pos rustVecU8Own_eq_dataRest
  cap_eq_absurd
)
open LibsignalBinary.Proofs.Protocol.SessionEncode3 (
  prostEncodeChainSpec prost_encode_chain_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (memcpy_in_rt)
open LibsignalBinary.Generated.Protocol (
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message10encode_rawINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBaAtom
)
open VDec.IR (
  CalleeEnv IRFnOk IRReaches wpOps_call0 wpOps_call1
)
open VDec.Lift (
  abiCallSpec calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_data
  irFnOk_abi2 irReaches_noAllocas liftFnAtom_abi_sound_withMaxCalleeStack
  sepPure_frame_intro
)
open GeneratedLean.VDec.SessionEncodeRawDecomp (
  sessionEncodeRawMachCFG sessionEncodeRawHints sessionEncodeRawIR
  sessionEncodeRaw_decompiled sessionEncodeRaw_all64
  sessionEncodeRaw_ir_0 sessionEncodeRaw_ir_1 sessionEncodeRaw_ir_2 sessionEncodeRaw_ir_3
  sessionEncodeRaw_ir_4 sessionEncodeRaw_ir_5 sessionEncodeRaw_ir_6 sessionEncodeRaw_ir_7
  sessionEncodeRaw_ir_8 sessionEncodeRaw_ir_9 sessionEncodeRaw_ir_10 sessionEncodeRaw_ir_11
  sessionEncodeRaw_ir_12 sessionEncodeRaw_ir_13 sessionEncodeRaw_ir_14 sessionEncodeRaw_ir_15
  sessionEncodeRaw_ir_16 sessionEncodeRaw_ir_17 sessionEncodeRaw_ir_18 sessionEncodeRaw_ir_19
  sessionEncodeRaw_ir_20 sessionEncodeRaw_ir_21 sessionEncodeRaw_ir_22 sessionEncodeRaw_ir_23
  sessionEncodeRaw_ir_24 sessionEncodeRaw_ir_25 sessionEncodeRaw_ir_26 sessionEncodeRaw_ir_27
  sessionEncodeRaw_ir_28 sessionEncodeRaw_ir_29 sessionEncodeRaw_ir_30 sessionEncodeRaw_ir_31
  sessionEncodeRaw_ir_32 sessionEncodeRaw_ir_33 sessionEncodeRaw_ir_34 sessionEncodeRaw_ir_35
  sessionEncodeRaw_ir_36 sessionEncodeRaw_ir_37 sessionEncodeRaw_ir_38 sessionEncodeRaw_ir_39
  sessionEncodeRaw_ir_40 sessionEncodeRaw_ir_41 sessionEncodeRaw_ir_42 sessionEncodeRaw_ir_43
  sessionEncodeRaw_ir_44 sessionEncodeRaw_ir_45 sessionEncodeRaw_ir_46 sessionEncodeRaw_ir_47
  sessionEncodeRaw_ir_48 sessionEncodeRaw_ir_49 sessionEncodeRaw_ir_50 sessionEncodeRaw_ir_51
  sessionEncodeRaw_ir_52 sessionEncodeRaw_ir_53 sessionEncodeRaw_ir_54 sessionEncodeRaw_ir_55
  sessionEncodeRaw_ir_56 sessionEncodeRaw_ir_57 sessionEncodeRaw_ir_58 sessionEncodeRaw_ir_59
  sessionEncodeRaw_ir_60 sessionEncodeRaw_ir_61 sessionEncodeRaw_ir_62 sessionEncodeRaw_ir_63
  sessionEncodeRaw_ir_64 sessionEncodeRaw_ir_65 sessionEncodeRaw_ir_66 sessionEncodeRaw_ir_67
  sessionEncodeRaw_ir_68 sessionEncodeRaw_ir_69 sessionEncodeRaw_ir_70 sessionEncodeRaw_ir_71
  sessionEncodeRaw_ir_72 sessionEncodeRaw_ir_73 sessionEncodeRaw_ir_74 sessionEncodeRaw_ir_75
)

abbrev sessionStructureEncodeRawAtom :=
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message10encode_rawINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBaAtom

/-! ## 1. `AbiSpec` Definitions (`SessionStructureU32Own` and `SessionStructureOwn`) -/

/-- `AbiSpec` for `SessionStructure::encode_raw::<Vec<u8>>(selfPtr @ x0, vecPtr @ x1)` on
`SessionStructureU32Own` (unconditional across all `sd : ProtoSessionData`). -/
@[expose] def sessionStructureEncodeRawU32Spec (block : BitVec 64 → Nat → SepProp)
    (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = vecPtr ∧
      bs.length + (encodeSessionStructure sd).length ≤ cap⌝ ∗
    SessionStructureU32Own block selfPtr dq sd ∗
    VecU8CapOwn vecPtr bufPtr cap bs
  post := fun _ _ =>
    SessionStructureU32Own block selfPtr dq sd ∗
    VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeSessionStructure sd)

theorem sessionStructureEncodeRawU32Spec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8)) :
    (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sessionStructureEncodeRawU32Spec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8)) :
    (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `AbiSpec` for `SessionStructure::encode_raw::<Vec<u8>>(selfPtr @ x0, vecPtr @ x1)` on
`DefsLayout.SessionStructureOwn` (unconditional across all `sd : ProtoSessionData`). -/
abbrev sessionStructureEncodeRawSpec := sessionStructureEncodeRawU32Spec

theorem sessionStructureEncodeRawSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8)) :
    (sessionStructureEncodeRawSpec block selfPtr vecPtr bufPtr dq sd cap bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sessionStructureEncodeRawSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8)) :
    (sessionStructureEncodeRawSpec block selfPtr vecPtr bufPtr dq sd cap bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. VDec Callee Environment & Shared `LowIR` Stepping Helpers -/

private def sessionEncodeRawCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl sessionEncodeRawMachCFG.symSigs [
    fun s => ∃ dq bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    fun s => ∃ val vecPtr bufPtr cap bs,
      s = abiCallSpec 2 1 (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs),
    fun s => ∃ block tag chainPtr vecPtr bufPtr dq ch cap bs,
      s = abiCallSpec 3 1 (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs),
    fun _ => False
  ]

private theorem session_encode_raw_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl)
    (hchEnc : ctx ⊢ CodeAtomLoaded prostEncodeChainAtom pl)
    (hchLen : ctx ⊢ CodeAtomLoaded encLenChainAtom pl)
    (hmkLen : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    VDec.Lift.CalleeAbiEnv onExit sessionStructureEncodeRawAtom pl ctx 176
      sessionEncodeRawMachCFG.symSigs (sessionEncodeRawCallees pl) := by
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionStructureEncodeRawAtom.id r.offset)
      fun _ ⟨dq, bs, hs⟩ =>
        ⟨memcpyUninitSpec dq bs, hs, {}, by dsimp [memcpyUninitSpec]; decide, memcpy_in_rt dq bs hpl hrt⟩
  | 1 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers sessionStructureEncodeRawAtom.id r.offset)
      fun _ ⟨val, vecPtr, bufPtr, cap, bs, hs⟩ =>
        ⟨prostEncodeVarintCapSpec val vecPtr bufPtr cap bs, hs, {},
          by dsimp [prostEncodeVarintCapSpec]; decide,
          hext.encode_varint_cap_ok val vecPtr bufPtr cap bs⟩
  | 2 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers sessionStructureEncodeRawAtom.id r.offset)
      fun _ ⟨block, tag, chainPtr, vecPtr, bufPtr, dq, ch, cap, bs, hs⟩ =>
        ⟨prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs, hs, {},
          by dsimp [prostEncodeChainSpec]; decide,
          prost_encode_chain_atom_ok m block tag chainPtr vecPtr bufPtr dq ch cap bs
            hpl hchEnc hchLen hmkLen hrt hext⟩
  | 3 => cases h; exact calleeEntryOk_data
  | _ + 4 => cases h

private theorem vecU8CapOwn_close_byte_u8 {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (bs : List (BitVec 8)) (b : BitVec 8)
    (hv : VecCapFacts vecPtr bufPtr cap) (hle : bs.length + 1 ≤ cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length + 1#64) ∗
     ptsTo bufPtr .full bs ∗
     Carbon.ptsToU8 (bufPtr + BitVec.ofNat 64 bs.length) .full b ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
    VecU8CapOwn vecPtr bufPtr cap (bs ++ [b]) :=
  vecU8CapOwn_close_byte bs b hv hle

private theorem toNat_sub_not_lt {n m cap : Nat}
    (hfit : n + m ≤ cap) (hc64 : cap < 2 ^ 64)
    (h : ((BitVec.ofNat 64 cap - BitVec.ofNat 64 n).toNat < (BitVec.ofNat 64 m).toNat)) :
    False := by
  have h1 : (BitVec.ofNat 64 cap - BitVec.ofNat 64 n).toNat = cap - n := by
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hc64]; omega)]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt (by omega)]
  have h2 : (BitVec.ofNat 64 m).toNat = m := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem hw_varint_raw_vdec (x : BitVec 64) :
    (((BitVec.ofNat 64 (countLeadingZeros (x ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (countLeadingZeros (x ||| 1#64)) ^^^ 63#64) <<< 3) + 73#64) >>> (6 % 64) =
      BitVec.ofNat 64 (varintLen x) := by
  have h := hw_varint_raw x; simpa [lsr64_ubfm6_eq] using h

private theorem hw_varint_plus_one_vdec (x : BitVec 64) :
    (((BitVec.ofNat 64 (countLeadingZeros (x ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (countLeadingZeros (x ||| 1#64)) ^^^ 63#64) <<< 3) + 73#64) >>> (6 % 64) + 1#64 =
      BitVec.ofNat 64 (1 + varintLen x) := by
  have h := hw_varint_plus_one x; simpa [lsr64_ubfm6_eq] using h

private theorem hw_bytes_field_len_vdec {len : Nat}
    (hlen : 1 + varintLen (BitVec.ofNat 64 len) + len < 2 ^ 64) :
    (BitVec.ofNat 64 len +
      ((((BitVec.ofNat 64 (countLeadingZeros (BitVec.ofNat 64 len ||| 1#64)) ^^^ 63#64) +
         (BitVec.ofNat 64 (countLeadingZeros (BitVec.ofNat 64 len ||| 1#64)) ^^^ 63#64) <<< 3) + 73#64) >>> (6 % 64))) + 1#64 =
      BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 len) + len) := by
  have h := hw_bytes_field_len (len := len) hlen; simpa [lsr64_ubfm6_eq] using h

private theorem signExtend_truncate_32 (w : BitVec 32) : (w.signExtend 64).truncate 32 = w := by
  ext i hi; simp [BitVec.getLsbD_signExtend, hi]; omega

private theorem sub_104_mul_succ {k : Nat} (hlt : 104 * (k + 1) < 2 ^ 64) :
    BitVec.ofNat 64 (104 * (k + 1)) - 104#64 = BitVec.ofNat 64 (104 * k) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 (104 * (k + 1))).toNat = 104 * (k + 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hle : 104#64 ≤ BitVec.ofNat 64 (104 * (k + 1)) := by
    rw [BitVec.le_def, h1, show (104#64 : BitVec 64).toNat = 104 from rfl]; omega
  rw [BitVec.toNat_sub_of_le hle, h1, show (104#64 : BitVec 64).toNat = 104 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem mul_104_eq {n : Nat} (hlt : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * BitVec.zeroExtend 64 104#32 = BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [show BitVec.zeroExtend 64 104#32 = BitVec.ofNat 64 104 from rfl,
    BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 104 < 2 ^ 64),
    Nat.mul_comm, Nat.mod_eq_of_lt hlt]

private theorem drop_memcpy_post_pure {A B R : SepProp} {φ : Prop} :
    ((A ∗ B ∗ ⌜φ⌝) ∗ R) ⊢ A ∗ B ∗ R := by
  have h1 : (A ∗ B ∗ ⌜φ⌝) ⊢ A ∗ B ∗ emp :=
    Carbon.sepConj_mono_right A (Carbon.sepConj_mono_right B (Carbon.pure_elim fun _ => Entails.rfl))
  exact Entails.trans (Carbon.sepConj_mono_left R h1) (by sep_perm)

private theorem irReaches_open_vec {fn : VDec.IR.IRFn} {callees : CalleeEnv}
    {ab : VDec.IR.AllocaId → BitVec 64} {post : List VDec.IR.Val → SepProp}
    {bid : VDec.IR.BlockId} {args : List VDec.IR.Val}
    {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64} {dq : Dfrac} {xs : List (BitVec 8)}
    {P R : SepProp}
    (hent : P ⊢ RustVecU8Own block ptr dq xs ∗ R)
    (h : ∀ (fCap : Nat) (fBuf : BitVec 64),
      (ptr.toNat + 24 ≤ 2 ^ 64 ∧ xs.length ≤ fCap ∧ fCap < 2 ^ 63 ∧
        fBuf ≠ 0#64 ∧ fBuf.toNat + fCap ≤ 2 ^ 64) →
      IRReaches fn callees ab post bid args
        (ptsToU64 ptr dq (BitVec.ofNat 64 fCap) ∗
         ptsToU64 (ptr + 8#64) dq fBuf ∗
         ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 xs.length) ∗
         VecDataRest block fBuf dq fCap xs ∗ R)) :
    IRReaches fn callees ab post bid args P := by
  refine IRReaches.conseq hent ?_
  rw [rustVecU8Own_eq_dataRest block ptr dq xs, sepExists_sepConj_left]
  refine IRReaches.exists_left fun fCap => ?_
  rw [sepExists_sepConj_left]
  refine IRReaches.exists_left fun fBuf => ?_
  refine IRReaches.conseq (P' := ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ xs.length ≤ fCap ∧ fCap < 2 ^ 63 ∧
      fBuf ≠ 0#64 ∧ fBuf.toNat + fCap ≤ 2 ^ 64⌝ ∗
      (ptsToU64 ptr dq (BitVec.ofNat 64 fCap) ∗
       ptsToU64 (ptr + 8#64) dq fBuf ∗
       ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 xs.length) ∗
       VecDataRest block fBuf dq fCap xs ∗ R))
    (by sep_perm) (IRReaches.pure_left fun hfp => h fCap fBuf hfp)

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

local macro "ir_call_varint" val:term "," vecPtr:term "," bufPtr:term "," cap:term "," bs:term : tactic => `(tactic| (
  apply wpOps_call1 (sym := 1)
    (spec := abiCallSpec 2 1 (prostEncodeVarintCapSpec $val $vecPtr $bufPtr $cap $bs))
  · exact ⟨$val, $vecPtr, $bufPtr, $cap, $bs, rfl⟩
  · ir_abi_simp; dsimp only [prostEncodeVarintCapSpec]
    apply sepPure_frame_intro ⟨rfl, rfl, by
      try simp only [List.length_append, List.length_singleton]
      omega⟩
    ir_pull_frame
  intro _rv; ir_abi_simp; dsimp only [prostEncodeVarintCapSpec]))

local macro "ir_call_memcpy" dq:term "," xs:term "," hpure:term : tactic => `(tactic| (
  apply wpOps_call1 (sym := 0)
    (spec := abiCallSpec 3 1 (memcpyUninitSpec $dq $xs))
  · exact ⟨$dq, $xs, rfl⟩
  · ir_abi_simp; dsimp only [memcpyUninitSpec]
    apply sepPure_frame_intro $hpure
    ir_pull_frame
  intro _rv; ir_abi_simp; dsimp only [memcpyUninitSpec]
  refine VDec.IR.wpOps.conseq drop_memcpy_post_pure ?_))

local macro "ir_call_chain" block:term "," tag:term "," chainPtr:term "," vecPtr:term "," bufPtr:term ","
    dq:term "," ch:term "," cap:term "," bs:term : tactic => `(tactic| (
  apply wpOps_call1 (sym := 2)
    (spec := abiCallSpec 3 1 (prostEncodeChainSpec $block $tag $chainPtr $vecPtr $bufPtr $dq $ch $cap $bs))
  · exact ⟨$block, $tag, $chainPtr, $vecPtr, $bufPtr, $dq, $ch, $cap, $bs, rfl⟩
  · ir_abi_simp; dsimp only [prostEncodeChainSpec]
    apply sepPure_frame_intro ⟨rfl, rfl, rfl, by
      try simp only [List.length_append, List.length_singleton]
      omega⟩
    ir_pull_frame
  intro _rv; ir_abi_simp; dsimp only [prostEncodeChainSpec]))

/-- Step a 3-block proto3 `u32` field (`bChk → bCap → bEmit`) and hand off both arms to `hk`. -/
local macro "ir_u32_field" bChk:term "," bCap:term "," bEmit:term ","
    vecPtr:term "," bufPtr:term "," cap:term "," tagByte:term "," v:term "," curBs:term ","
    hfitBs:term "," hv:term "," hc64:term "," hk:term : tactic => `(tactic| (
  have hfit_u : ($curBs : List (BitVec 8)).length + (encodeProto3U32 $tagByte $v).length ≤ $cap := $hfitBs
  ir_blk $bChk; ir_branch_bv hz0
  · have hz : $v = 0#32 := by simpa [beq_iff_eq] using hz0
    have hnb : $curBs ++ encodeProto3U32 $tagByte $v = $curBs := by simp [encodeProto3U32, hz]
    exact IRReaches.conseq (by rw [hnb]; sep_perm) $hk
  · have hnz : $v ≠ 0#32 := by simpa [beq_eq_false_iff_ne] using hz0
    have hfl : (encodeProto3U32 $tagByte $v).length = 1 + (encodeVarint (($v : BitVec 32).zeroExtend 64)).length := by
      simp [encodeProto3U32, hnz]; omega
    refine IRReaches.conseq (by sep_rw [vecU8CapOwn_drop_pure (cap := $cap) $curBs (by omega)]; exact Entails.rfl) ?_
    ir_blk $bCap; ir_branch_bv hcap_u
    · exfalso; exact cap_eq_absurd (by omega) $hc64 hcap_u
    ir_blk $bEmit
    refine VDec.IR.wpOps.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 $curBs $tagByte $hv (by omega)]; exact Entails.rfl) ?_
    ir_call_varint (($v : BitVec 32).zeroExtend 64), $vecPtr, $bufPtr, $cap, ($curBs ++ [$tagByte])
    ir_steps
    have hnb : ($curBs ++ [$tagByte]) ++ encodeVarint (($v : BitVec 32).zeroExtend 64) =
        $curBs ++ encodeProto3U32 $tagByte $v := by
      simp [encodeProto3U32, hnz, List.append_assoc]
    exact IRReaches.conseq (by rw [hnb]; sep_perm) $hk))

/-- Step the 3-block non-empty proto3 `bytes` body (`bCap → bTag → bCopy`). -/
local macro "ir_bytes_body" bCap:term "," bTag:term "," bCopy:term ","
    block:term "," dq:term "," vecPtr:term "," bufPtr:term "," cap:term ","
    tagByte:term "," xs:term "," curBs:term "," hnz:term "," hfitBs:term ","
    hv:term "," hc64:term "," fCap:ident "," fBuf:ident ","
    hfLe:ident "," hf63:ident "," hfBnd:ident : tactic => `(tactic| (
  have hfit_bs_arg : ($curBs : List (BitVec 8)).length + (encodeProto3Bytes $tagByte $xs).length ≤ $cap := $hfitBs
  have hpos_f : 1 ≤ ($xs : List (BitVec 8)).length := by omega
  have hfit_f : ($curBs : List (BitVec 8)).length +
      (1 + (encodeVarint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length)).length +
       ($xs : List (BitVec 8)).length) ≤ $cap := by
    have hfl : (encodeProto3Bytes $tagByte $xs).length =
        1 + (encodeVarint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length)).length +
        ($xs : List (BitVec 8)).length := by
      rw [encodeProto3Bytes, ite_eq_right (by simpa using $hnz)]; simp; omega
    omega
  refine IRReaches.conseq (by sep_rw [vecU8CapOwn_drop_pure (cap := $cap) $curBs (by omega)]; exact Entails.rfl) ?_
  ir_blk $bCap; ir_branch_bv hcap_f
  · exfalso; exact cap_eq_absurd (by omega) $hc64 hcap_f
  ir_blk $bTag
  refine VDec.IR.wpOps.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 $curBs $tagByte $hv (by omega)]; exact Entails.rfl) ?_
  ir_call_varint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length), $vecPtr, $bufPtr, $cap, ($curBs ++ [$tagByte])
  let midF := ($curBs ++ [$tagByte]) ++ encodeVarint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length)
  have hmidF_len : midF.length + ($xs : List (BitVec 8)).length ≤ $cap := by
    simp only [midF, List.length_append, List.length_singleton]; omega
  refine VDec.IR.wpOps.conseq (by
    sep_rw [vecU8CapOwn_drop_copy midF hmidF_len]
    rw [vecDataRest_of_pos $block $fBuf $dq $fCap $xs hpos_f $hfLe]
    exact Entails.rfl) ?_
  ir_steps; ir_branch_bv hhi_f
  · exfalso
    simp only [decide_eq_true_eq] at hhi_f
    exact toNat_sub_not_lt hmidF_len $hc64 hhi_f
  ir_blk $bCopy
  obtain ⟨hmp1, hmp2, hmp3⟩ := memcpy_cap_pure hpos_f hmidF_len $hfLe $hf63 $hfBnd $hv
  ir_call_memcpy $dq, $xs, ⟨hmp1, hmp2, hmp3⟩
  ir_steps
  refine IRReaches.conseq (by
    sep_rw [vecU8CapOwn_close_slice midF $xs $hv hmidF_len]
    sep_rw [Entails.of_eq (vecDataRest_of_pos $block $fBuf $dq $fCap $xs hpos_f $hfLe).symm]
    exact Entails.rfl) ?_))

/-- Step a complete `RustVecU8Own` proto3 `bytes` field (`bChk → bCap → bTag → bCopy`). -/
local macro "ir_bytes_field" bChk:term "," bCap:term "," bTag:term "," bCopy:term ","
    block:term "," dq:term "," vecPtr:term "," bufPtr:term "," cap:term ","
    fieldPtr:term "," tagByte:term "," xs:term "," curBs:term "," hfitBs:term ","
    hv:term "," hc64:term "," hk:term : tactic => `(tactic| (
  apply irReaches_open_vec (block := $block) (ptr := $fieldPtr) (dq := $dq) (xs := $xs)
  · ir_pull_frame
  intro fCap fBuf hfp
  obtain ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩ := hfp
  have hrep : (ptsToU64 $fieldPtr $dq (BitVec.ofNat 64 fCap) ∗
      ptsToU64 ($fieldPtr + 8#64) $dq fBuf ∗
      ptsToU64 ($fieldPtr + 16#64) $dq (BitVec.ofNat 64 ($xs : List (BitVec 8)).length) ∗
      VecDataRest $block fBuf $dq fCap $xs) ⊢ RustVecU8Own $block $fieldPtr $dq $xs := by
    rw [rustVecU8Own_eq_dataRest]
    refine Entails.trans ?_ (sepExists_intro _ fCap)
    refine Entails.trans ?_ (sepExists_intro _ fBuf)
    exact pure_sepConj_intro_left ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩ (by sep_perm)
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrep ⊢
  ir_blk $bChk; ir_branch_bv hz0
  · have hz : ($xs : List (BitVec 8)).length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hz0
    have hnb : $curBs ++ encodeProto3Bytes $tagByte $xs = $curBs := by simp [encodeProto3Bytes, hz]
    exact IRReaches.conseq (by rw [hnb]; sep_rw [hrep]; sep_perm) $hk
  · have hnz : ($xs : List (BitVec 8)).length ≠ 0 := fun hz => by simp [hz] at hz0
    ir_bytes_body $bCap, $bTag, $bCopy, $block, $dq, $vecPtr, $bufPtr, $cap, $tagByte, $xs, $curBs, hnz, $hfitBs, $hv, $hc64, fCap, fBuf, hfLe, hf63, hfBnd
    have hnb : (($curBs ++ [$tagByte]) ++ encodeVarint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length)) ++ $xs =
        $curBs ++ encodeProto3Bytes $tagByte $xs := by
      rw [encodeProto3Bytes, ite_eq_right (by simpa using hnz)]; simp [List.append_assoc]
    exact IRReaches.conseq (by rw [hnb]; sep_rw [hrep]; sep_perm) $hk))

/-! ## 3. `receiverChains` Loop (`b22`), `pendingPreKey` (`b23..b46`), & `pendingKyberPreKey` (`b57..b70`) -/

private theorem ss_receiver_chains_loop (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (selfPtr vecPtr bufPtr : BitVec 64) (cap : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) :
    ∀ (chs : List ProtoChainData) (ch0 : ProtoChainData)
      (curPtr : BitVec 64) (curBs : List (BitVec 8)) (Frame : SepProp),
      104 * (ch0 :: chs).length < 2 ^ 64 →
      curBs.length + (encodeChainList (ch0 :: chs)).length ≤ cap →
      IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 23
        [.i64 selfPtr, .i64 vecPtr]
        (ProtoChainSliceOwn block curPtr dq (ch0 :: chs) ∗
         VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeChainList (ch0 :: chs)) ∗ Frame) →
      IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 22
        [.i64 vecPtr, .i64 curPtr, .i64 (BitVec.ofNat 64 (104 * (ch0 :: chs).length)), .i64 selfPtr]
        (ProtoChainSliceOwn block curPtr dq (ch0 :: chs) ∗
         VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) := by
  intro chs
  induction chs with
  | nil =>
    intro ch0 curPtr curBs Frame _ hfit hk
    have hfit0 : curBs.length + (encodeChainField 7#32 ch0).length ≤ cap := by
      simpa [encodeChainList, encodeChainField_7] using hfit
    refine IRReaches.conseq (by dsimp only [ProtoChainSliceOwn]; sep_perm) ?_
    ir_blk sessionEncodeRaw_ir_22
    ir_call_chain block, 7#32, curPtr, vecPtr, bufPtr, dq, ch0, cap, curBs
    ir_steps; ir_branch_bv hne
    · exfalso; simp at hne
    · refine IRReaches.conseq (by
        dsimp only [ProtoChainSliceOwn, encodeChainList]
        rw [List.append_nil, ← encodeChainField_7]; sep_perm) hk
  | cons ch1 rest ih =>
    intro ch0 curPtr curBs Frame hr hfit hk
    have hfit0 : curBs.length + (encodeChainField 7#32 ch0).length ≤ cap := by
      simp only [encodeChainList, List.length_append] at hfit; rw [encodeChainField_7]; omega
    refine IRReaches.conseq (by dsimp only [ProtoChainSliceOwn]; sep_perm) ?_
    ir_blk sessionEncodeRaw_ir_22
    ir_call_chain block, 7#32, curPtr, vecPtr, bufPtr, dq, ch0, cap, curBs
    ir_steps; ir_branch_bv hne
    · rw [List.length_cons, sub_104_mul_succ (k := (ch1 :: rest).length) (by simpa using hr)]
      let nextBs := curBs ++ encodeChainField 7#32 ch0
      have hfit_n : nextBs.length + (encodeChainList (ch1 :: rest)).length ≤ cap := by
        simp only [nextBs, encodeChainList, encodeChainField_7, List.length_append] at hfit ⊢; omega
      have hcat : nextBs ++ encodeChainList (ch1 :: rest) = curBs ++ encodeChainList (ch0 :: ch1 :: rest) := by
        simp [nextBs, encodeChainList, encodeChainField_7, List.append_assoc]
      refine IRReaches.conseq (by dsimp only [ProtoChainSliceOwn, nextBs]; sep_perm) <|
        ih ch1 (curPtr + 104#64) nextBs (ProtoChainOwn block curPtr dq ch0 ∗ Frame)
          (by simp at hr ⊢; omega) hfit_n
          (IRReaches.conseq (by rw [hcat]; dsimp only [ProtoChainSliceOwn]; sep_perm) hk)
    · exfalso
      have hsub := sub_104_mul_succ (k := (ch1 :: rest).length) (by simpa using hr)
      have hne0 : BitVec.ofNat 64 (104 * (ch1 :: rest).length) ≠ 0#64 := fun hz => by
        have h := congrArg BitVec.toNat hz
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [List.length_cons] at hr ⊢; omega)] at h
        simp at h
      have hne' : BitVec.ofNat 64 (104 * ((ch1 :: rest).length + 1)) = 104#64 := by
        simpa [bne_eq_false_iff_eq, List.length_cons] using hne
      exact hne0 (by rw [← hsub, hne']; rfl)

private theorem optPendingPreKey_some_open (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (p : ProtoPendingPreKeyData) :
    OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq (some p) ⊢
      ∃ₛ padEnd : List (BitVec 8), ∃ₛ pkW1 : BitVec 32,
        ⌜(selfPtr + 248#64).toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧
          (∀ v, p.preKeyId = some v → pkW1 = v)⌝ ∗
        RustVecU8Own block (selfPtr + 248#64) dq p.baseKey ∗
        ptsToU32 (selfPtr + 272#64) dq (optU32Tag p.preKeyId) ∗
        ptsToU32 (selfPtr + 276#64) dq pkW1 ∗
        ptsToU64 (selfPtr + 280#64) dq p.timestamp ∗
        ptsToU32 (selfPtr + 288#64) dq p.signedPreKeyId ∗
        ptsTo (selfPtr + 292#64) dq padEnd := by
  dsimp only [OptPendingPreKeyU32Own, OptPendingPreKeyOwn]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine sepExists_elim fun padEnd => pure_sepConj_elim_left fun ⟨hb48, hpe4⟩ => ?_
  cases hpk : p.preKeyId with
  | none =>
    dsimp only [optU32Tag]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗
        ptsToU32 (selfPtr + 272#64) dq 0#32 ∗ ptsTo (selfPtr + 276#64) dq padId) ∗
      (RustVecU8Own block (selfPtr + 248#64) dq p.baseKey ∗
       ptsToU64 (selfPtr + 280#64) dq p.timestamp ∗
       ptsToU32 (selfPtr + 288#64) dq p.signedPreKeyId ∗
       ptsTo (selfPtr + 292#64) dq padEnd)) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun padId => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜padId.length = 4⌝ ∗ _) <|
      pure_sepConj_elim_left fun hpi4 => ?_
    have hw1 : leBytes32 (word32OfBytesLE padId 0) = padId := by
      rw [Carbon.Pure.leBytes32_word32OfBytesLE (by omega)]
      exact List.take_of_length_le (by simp [hpi4])
    refine Entails.trans ?_ (sepExists_intro (fun pe => ∃ₛ w, _) padEnd)
    refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE padId 0))
    refine pure_sepConj_intro_left ⟨hb48, hpe4, fun _ h => by cases h⟩ ?_
    dsimp only [ptsToU32]; rw [hw1]; sep_perm
  | some idVal =>
    dsimp only [optU32Tag]
    refine Entails.trans ?_ (sepExists_intro (fun pe => ∃ₛ w, _) padEnd)
    refine Entails.trans ?_ (sepExists_intro _ idVal)
    exact pure_sepConj_intro_left ⟨hb48, hpe4, fun _ h => Option.some.inj h⟩ (by sep_perm)

private theorem optPendingPreKey_some_close (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (p : ProtoPendingPreKeyData)
    (padEnd : List (BitVec 8)) (pkW1 : BitVec 32)
    (hb48 : (selfPtr + 248#64).toNat + 48 ≤ 2 ^ 64) (hpe4 : padEnd.length = 4)
    (hpkInv : ∀ v, p.preKeyId = some v → pkW1 = v) :
    (RustVecU8Own block (selfPtr + 248#64) dq p.baseKey ∗
     ptsToU32 (selfPtr + 272#64) dq (optU32Tag p.preKeyId) ∗
     ptsToU32 (selfPtr + 276#64) dq pkW1 ∗
     ptsToU64 (selfPtr + 280#64) dq p.timestamp ∗
     ptsToU32 (selfPtr + 288#64) dq p.signedPreKeyId ∗
     ptsTo (selfPtr + 292#64) dq padEnd) ⊢
    OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq (some p) := by
  dsimp only [OptPendingPreKeyU32Own, OptPendingPreKeyOwn]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepExists_intro _ padEnd)
  refine pure_sepConj_intro_left ⟨hb48, hpe4⟩ ?_
  cases hpk : p.preKeyId with
  | none =>
    dsimp only [optU32Tag]
    have hpackId : (ptsToU32 (selfPtr + 272#64) dq 0#32 ∗ ptsToU32 (selfPtr + 276#64) dq pkW1) ⊢
        (∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗
          ptsToU32 (selfPtr + 272#64) dq 0#32 ∗ ptsTo (selfPtr + 276#64) dq padId) := by
      refine Entails.trans ?_ (sepExists_intro _ (leBytes32 pkW1))
      exact pure_sepConj_intro_left rfl (by dsimp only [ptsToU32]; exact Entails.rfl)
    sep_rw [hpackId]; sep_perm
  | some idVal =>
    dsimp only [optU32Tag]; obtain rfl := hpkInv idVal hpk; sep_perm

private theorem ss_pending_prekey_ir (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (selfPtr vecPtr bufPtr : BitVec 64) (cap : Nat) (hv : VecCapFacts vecPtr bufPtr cap)
    (optPpk : Option ProtoPendingPreKeyData) (curBs : List (BitVec 8)) (remBytes : Nat)
    (hfit : curBs.length + ((encodeOptPendingPreKey optPpk).length + remBytes) ≤ cap)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) (Frame : SepProp)
    (hk : IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 47
      [.i64 selfPtr, .i64 vecPtr]
      (OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq optPpk ∗
       VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeOptPendingPreKey optPpk) ∗ Frame)) :
    IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 23
      [.i64 selfPtr, .i64 vecPtr]
      (OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq optPpk ∗
       VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) := by
  have hc63 := hv.2.2.1; have hc64 : cap < 2 ^ 64 := by omega
  cases optPpk with
  | none =>
    refine IRReaches.conseq (P' := (∃ₛ tail : List (BitVec 8),
        ⌜(selfPtr + 248#64).toNat + 48 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
        ptsToU64 (selfPtr + 248#64) dq vecNoneNicheWord ∗
        ptsTo ((selfPtr + 248#64) + 8#64) dq tail) ∗
        (VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame))
      (by dsimp only [OptPendingPreKeyU32Own, OptPendingPreKeyOwn]; sep_perm) ?_
    rw [sepExists_sepConj_left]; refine IRReaches.exists_left fun tail => ?_
    refine IRReaches.conseq (P' := ⌜(selfPtr + 248#64).toNat + 48 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun ⟨hb48, ht40⟩ => ?_)
    ir_blk sessionEncodeRaw_ir_23; ir_branch_bv hcmn
    · refine IRReaches.conseq (by
        dsimp only [encodeOptPendingPreKey]; rw [List.append_nil]
        have hpack : (ptsToU64 (selfPtr + 248#64) dq vecNoneNicheWord ∗
            ptsTo ((selfPtr + 248#64) + 8#64) dq tail) ⊢
            OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq none := by
          dsimp only [OptPendingPreKeyU32Own, OptPendingPreKeyOwn]
          refine Entails.trans ?_ (sepExists_intro _ tail)
          exact pure_sepConj_intro_left ⟨hb48, ht40⟩ (by sep_perm)
        sep_rw [hpack]; sep_perm) hk
    · exfalso; simp [vecNoneNicheWord] at hcmn
  | some p =>
    refine IRReaches.conseq (by sep_rw [optPendingPreKey_some_open block selfPtr dq p]; sep_perm) ?_
    rw [sepExists_sepConj_left]; refine IRReaches.exists_left fun padEnd => ?_
    rw [sepExists_sepConj_left]; refine IRReaches.exists_left fun pkW1 => ?_
    refine IRReaches.conseq (P' := ⌜(selfPtr + 248#64).toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧
        (∀ v, p.preKeyId = some v → pkW1 = v)⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun ⟨hb48, hpe4, hpkInv⟩ => ?_)
    apply irReaches_open_vec (block := block) (ptr := selfPtr + 248#64) (dq := dq) (xs := p.baseKey)
    · ir_pull_frame
    intro fCap fBuf ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    let PpkFlat : SepProp :=
      ptsToU64 (selfPtr + 248#64) dq (BitVec.ofNat 64 fCap) ∗
      ptsToU64 (selfPtr + 256#64) dq fBuf ∗
      ptsToU64 (selfPtr + 264#64) dq (BitVec.ofNat 64 p.baseKey.length) ∗
      VecDataRest block fBuf dq fCap p.baseKey ∗
      ptsToU32 (selfPtr + 272#64) dq (optU32Tag p.preKeyId) ∗
      ptsToU32 (selfPtr + 276#64) dq pkW1 ∗
      ptsToU64 (selfPtr + 280#64) dq p.timestamp ∗
      ptsToU32 (selfPtr + 288#64) dq p.signedPreKeyId ∗
      ptsTo (selfPtr + 292#64) dq padEnd
    have hpackPpk : PpkFlat ⊢ OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq (some p) := by
      dsimp only [PpkFlat]
      have hvec : (ptsToU64 (selfPtr + 248#64) dq (BitVec.ofNat 64 fCap) ∗
          ptsToU64 (selfPtr + 256#64) dq fBuf ∗
          ptsToU64 (selfPtr + 264#64) dq (BitVec.ofNat 64 p.baseKey.length) ∗
          VecDataRest block fBuf dq fCap p.baseKey) ⊢ RustVecU8Own block (selfPtr + 248#64) dq p.baseKey := by
        rw [rustVecU8Own_eq_dataRest]
        refine Entails.trans ?_ (sepExists_intro _ fCap)
        refine Entails.trans ?_ (sepExists_intro _ fBuf)
        exact pure_sepConj_intro_left ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      sep_rw [hvec]
      exact Entails.trans (by sep_perm) (optPendingPreKey_some_close block selfPtr dq p padEnd pkW1 hb48 hpe4 hpkInv)
    have hppk_len : (encodePendingPreKey p).length = protoPendingPreKeyEncodedLen p :=
      encodePendingPreKey_length p
    have hnl : nestedMsgFieldLen (protoPendingPreKeyEncodedLen p) =
        1 + varintLen (BitVec.ofNat 64 (protoPendingPreKeyEncodedLen p)) + protoPendingPreKeyEncodedLen p := rfl
    have hppl : protoPendingPreKeyEncodedLen p =
        optU32FieldLen p.preKeyId + bytesProto3FieldLen p.baseKey.length +
        i32Proto3FieldLen p.signedPreKeyId + u64Proto3FieldLen p.timestamp := rfl
    have hppk_fit : curBs.length + (nestedMsgFieldLen (protoPendingPreKeyEncodedLen p) + remBytes) ≤ cap := by
      rw [encodeOptPendingPreKey, encodeDelimited, List.length_append, List.length_append,
        List.length_singleton, SessionEncode1.encodeVarint_length, hppk_len] at hfit
      dsimp only [nestedMsgFieldLen]; omega
    have hppk_lt : protoPendingPreKeyEncodedLen p < 2 ^ 64 := by omega
    let bsHdr := curBs ++ [0x4a#8] ++ encodeVarint (BitVec.ofNat 64 (encodePendingPreKey p).length)
    let bs1 := bsHdr ++ encodeOptU32 0x08#8 p.preKeyId
    let bs2 := bs1 ++ encodeProto3Bytes 0x12#8 p.baseKey
    let bs3 := bs2 ++ encodeProto3I32 0x18#8 p.signedPreKeyId
    have hbsHdr_fit : bsHdr.length + protoPendingPreKeyEncodedLen p ≤ cap := by
      simp only [bsHdr, List.length_append, List.length_singleton,
        SessionEncode1.encodeVarint_length, hppk_len]; omega
    -- Tail `b37..b46`: emit `baseKey`, `signedPreKeyId`, `timestamp` → `b47`
    suffices hk37 : IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 37
        [.i64 (BitVec.ofNat 64 p.baseKey.length), .i64 (p.signedPreKeyId.signExtend 64),
         .i64 vecPtr, .i64 selfPtr, .i64 p.timestamp]
        (PpkFlat ∗ VecU8CapOwn vecPtr bufPtr cap bs1 ∗ Frame) by
      -- Emit optional `preKeyId` (`b35..b36` when `p.preKeyId = some id`)
      have hk_after_varint : ∀ (bsIn : List (BitVec 8)), bsIn = bsHdr →
          (optU32Tag p.preKeyId ≠ 0#32 →
            IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 35
              [.i64 vecPtr, .i64 selfPtr, .i64 (BitVec.ofNat 64 p.baseKey.length),
               .i64 (p.signedPreKeyId.signExtend 64), .i64 p.timestamp]
              (PpkFlat ∗ VecU8CapOwn vecPtr bufPtr cap bsIn ∗ Frame)) ∧
          (optU32Tag p.preKeyId = 0#32 →
            IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 37
              [.i64 (BitVec.ofNat 64 p.baseKey.length), .i64 (p.signedPreKeyId.signExtend 64),
               .i64 vecPtr, .i64 selfPtr, .i64 p.timestamp]
              (PpkFlat ∗ VecU8CapOwn vecPtr bufPtr cap bsIn ∗ Frame)) := by
        intro bsIn hbsIn; subst hbsIn; constructor
        · intro htagNz
          cases hpk : p.preKeyId with
          | none => simp [hpk, optU32Tag] at htagNz
          | some id =>
            have hpkEq : pkW1 = id := hpkInv id hpk
            have hfit_id : bsHdr.length + (1 + (encodeVarint (id.zeroExtend 64)).length) ≤ cap := by
              have ho : optU32FieldLen (some id) = 1 + varintLen (id.zeroExtend 64) := rfl
              rw [hpk] at hppl
              rw [SessionEncode1.encodeVarint_length]; omega
            refine IRReaches.conseq (by dsimp only [PpkFlat]; sep_rw [vecU8CapOwn_drop_pure (cap := cap) bsHdr (by omega)]; exact Entails.rfl) ?_
            ir_blk sessionEncodeRaw_ir_35; ir_branch_bv hcap_id
            · exfalso; exact cap_eq_absurd (by omega) hc64 hcap_id
            ir_blk sessionEncodeRaw_ir_36
            refine VDec.IR.wpOps.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 bsHdr 0x08#8 hv (by omega)]; exact Entails.rfl) ?_
            rw [hpkEq]
            ir_call_varint (id.zeroExtend 64), vecPtr, bufPtr, cap, (bsHdr ++ [0x08#8])
            ir_steps
            have hbs1_eq : (bsHdr ++ [0x08#8]) ++ encodeVarint (id.zeroExtend 64) = bs1 := by
              simp [bs1, hpk, encodeOptU32, List.append_assoc]
            exact IRReaches.conseq (by rw [hbs1_eq, ← hpkEq]; dsimp only [PpkFlat]; sep_perm) hk37
        · intro htagZ
          cases hpk : p.preKeyId with
          | some id => simp [hpk, optU32Tag] at htagZ
          | none =>
            have hbs1_eq : bs1 = bsHdr := by simp [bs1, hpk, encodeOptU32]
            exact IRReaches.conseq (by rw [hbs1_eq]; sep_perm) hk37
      -- Stage 4 of length diamond (`b29` vs `b34`): `timestamp`
      have hfit_vl : curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 (encodePendingPreKey p).length)).length ≤ cap := by
        rw [SessionEncode1.encodeVarint_length, hppk_len]; omega
      let P_hdr : SepProp := PpkFlat ∗ VecU8CapOwn vecPtr bufPtr cap (curBs ++ [0x4a#8]) ∗ Frame
      have hk_ts :
          (p.timestamp ≠ 0#64 →
            IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 29
              [.i64 p.timestamp, .i64 (BitVec.ofNat 64 (bytesProto3FieldLen p.baseKey.length)),
               .i64 (BitVec.ofNat 64 (optU32FieldLen p.preKeyId)),
               .i64 (BitVec.ofNat 64 (i32Proto3FieldLen p.signedPreKeyId)),
               .i64 vecPtr, .i64 ((optU32Tag p.preKeyId).zeroExtend 64), .i64 selfPtr,
               .i64 (BitVec.ofNat 64 p.baseKey.length), .i64 (p.signedPreKeyId.signExtend 64)] P_hdr) ∧
          (p.timestamp = 0#64 →
            IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 34
              [.i64 (BitVec.ofNat 64 (bytesProto3FieldLen p.baseKey.length)),
               .i64 (BitVec.ofNat 64 (optU32FieldLen p.preKeyId)),
               .i64 (BitVec.ofNat 64 (i32Proto3FieldLen p.signedPreKeyId)),
               .i64 vecPtr, .i64 ((optU32Tag p.preKeyId).zeroExtend 64),
               .i64 (BitVec.ofNat 64 p.baseKey.length), .i64 selfPtr,
               .i64 (p.signedPreKeyId.signExtend 64), .i64 p.timestamp] P_hdr) := by
        constructor
        · intro htsNz
          have htsLen : u64Proto3FieldLen p.timestamp = 1 + varintLen p.timestamp := by
            simp [u64Proto3FieldLen, htsNz]
          ir_blk sessionEncodeRaw_ir_29
          rw [hw_varint_plus_one_vdec, bv_ofNat_add (by omega), bv_ofNat_add (by omega), bv_ofNat_add (by omega),
            show BitVec.ofNat 64
                ((bytesProto3FieldLen p.baseKey.length + optU32FieldLen p.preKeyId) +
                 (i32Proto3FieldLen p.signedPreKeyId + (1 + varintLen p.timestamp))) =
                BitVec.ofNat 64 (encodePendingPreKey p).length by
              rw [hppk_len]; congr 1; omega]
          dsimp only [P_hdr]
          ir_call_varint (BitVec.ofNat 64 (encodePendingPreKey p).length), vecPtr, bufPtr, cap, (curBs ++ [0x4a#8])
          ir_steps; ir_branch_bv htagBr
          · have hnz : optU32Tag p.preKeyId ≠ 0#32 := by simpa [bne_iff_ne] using htagBr
            exact IRReaches.conseq (by sep_perm) ((hk_after_varint bsHdr rfl).1 hnz)
          · have hz : optU32Tag p.preKeyId = 0#32 := by simpa [bne_eq_false_iff_eq] using htagBr
            ir_blk sessionEncodeRaw_ir_30
            exact IRReaches.conseq (by sep_perm) ((hk_after_varint bsHdr rfl).2 hz)
        · intro htsZ
          have htsLen : u64Proto3FieldLen p.timestamp = 0 := by simp [u64Proto3FieldLen, htsZ]
          ir_blk sessionEncodeRaw_ir_34
          rw [bv_ofNat_add (by omega), bv_ofNat_add (by omega),
            show BitVec.ofNat 64
                ((bytesProto3FieldLen p.baseKey.length + optU32FieldLen p.preKeyId) +
                 i32Proto3FieldLen p.signedPreKeyId) =
                BitVec.ofNat 64 (encodePendingPreKey p).length by
              rw [hppk_len]; congr 1; omega]
          dsimp only [P_hdr]
          ir_call_varint (BitVec.ofNat 64 (encodePendingPreKey p).length), vecPtr, bufPtr, cap, (curBs ++ [0x4a#8])
          ir_steps; ir_branch_bv htagBr
          · have hz : optU32Tag p.preKeyId = 0#32 := by simpa [beq_iff_eq] using htagBr
            exact IRReaches.conseq (by sep_perm) ((hk_after_varint bsHdr rfl).2 hz)
          · have hnz : optU32Tag p.preKeyId ≠ 0#32 := by simpa [beq_eq_false_iff_ne] using htagBr
            exact IRReaches.conseq (by sep_perm) ((hk_after_varint bsHdr rfl).1 hnz)
      -- Stage 3 (`b28` vs `b33`): `signedPreKeyId`
      have hk_spk :
          (p.signedPreKeyId ≠ 0#32 →
            IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 28
              [.i64 (p.signedPreKeyId.signExtend 64), .i64 selfPtr,
               .i64 (BitVec.ofNat 64 (bytesProto3FieldLen p.baseKey.length)),
               .i64 (BitVec.ofNat 64 (optU32FieldLen p.preKeyId)),
               .i64 vecPtr, .i64 ((optU32Tag p.preKeyId).zeroExtend 64),
               .i64 (BitVec.ofNat 64 p.baseKey.length)] P_hdr) ∧
          (p.signedPreKeyId = 0#32 →
            IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 33
              [.i64 selfPtr, .i64 (BitVec.ofNat 64 (bytesProto3FieldLen p.baseKey.length)),
               .i64 (BitVec.ofNat 64 (optU32FieldLen p.preKeyId)),
               .i64 vecPtr, .i64 ((optU32Tag p.preKeyId).zeroExtend 64),
               .i64 (BitVec.ofNat 64 p.baseKey.length), .i64 (p.signedPreKeyId.signExtend 64)] P_hdr) := by
        constructor
        · intro hspkNz
          have hspkLen : i32Proto3FieldLen p.signedPreKeyId = 1 + varintLen (p.signedPreKeyId.signExtend 64) := by
            simp [i32Proto3FieldLen, hspkNz]
          refine IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; exact Entails.rfl) ?_
          ir_blk sessionEncodeRaw_ir_28
          rw [hw_varint_plus_one_vdec, ← hspkLen]
          ir_branch_bv htsBr
          · exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; sep_perm) (hk_ts.2 (by simpa [beq_iff_eq] using htsBr))
          · exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; sep_perm) (hk_ts.1 (by simpa [beq_eq_false_iff_ne] using htsBr))
        · intro hspkZ
          have hspkLen : i32Proto3FieldLen p.signedPreKeyId = 0 := by simp [i32Proto3FieldLen, hspkZ]
          refine IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; exact Entails.rfl) ?_
          ir_blk sessionEncodeRaw_ir_33
          ir_branch_bv htsBr
          · rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (i32Proto3FieldLen p.signedPreKeyId) by rw [hspkLen]]
            exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; sep_perm) (hk_ts.1 (by simpa [bne_iff_ne] using htsBr))
          · rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (i32Proto3FieldLen p.signedPreKeyId) by rw [hspkLen]]
            exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; sep_perm) (hk_ts.2 (by simpa [bne_eq_false_iff_eq] using htsBr))
      -- Stage 2 (`b27` vs `b32`): `baseKey`
      have hk_bk :
          (p.baseKey.length ≠ 0 →
            IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 27
              [.i64 (BitVec.ofNat 64 p.baseKey.length), .i64 selfPtr,
               .i64 (BitVec.ofNat 64 (optU32FieldLen p.preKeyId)),
               .i64 vecPtr, .i64 ((optU32Tag p.preKeyId).zeroExtend 64)] P_hdr) ∧
          (p.baseKey.length = 0 →
            IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 32
              [.i64 selfPtr, .i64 (BitVec.ofNat 64 (optU32FieldLen p.preKeyId)),
               .i64 vecPtr, .i64 ((optU32Tag p.preKeyId).zeroExtend 64),
               .i64 (BitVec.ofNat 64 p.baseKey.length)] P_hdr) := by
        constructor
        · intro hbkNz
          have hbkLt : 1 + varintLen (BitVec.ofNat 64 p.baseKey.length) + p.baseKey.length < 2 ^ 64 := by
            simpa [bytesProto3FieldLen, hbkNz] using (by omega : bytesProto3FieldLen p.baseKey.length < 2 ^ 64)
          refine IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; exact Entails.rfl) ?_
          ir_blk sessionEncodeRaw_ir_27
          rw [hw_bytes_field_len_vdec hbkLt,
            show BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 p.baseKey.length) + p.baseKey.length) =
                BitVec.ofNat 64 (bytesProto3FieldLen p.baseKey.length) by
              simp [bytesProto3FieldLen, hbkNz],
            signExtend_truncate_32]
          ir_branch_bv hspkBr
          · exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; sep_perm) (hk_spk.2 (by simpa [beq_iff_eq] using hspkBr))
          · exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; sep_perm) (hk_spk.1 (by simpa [beq_eq_false_iff_ne] using hspkBr))
        · intro hbkZ
          have hbkLen : bytesProto3FieldLen p.baseKey.length = 0 := by simp [bytesProto3FieldLen, hbkZ]
          refine IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; exact Entails.rfl) ?_
          ir_blk sessionEncodeRaw_ir_32
          rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (bytesProto3FieldLen p.baseKey.length) by rw [hbkLen],
            signExtend_truncate_32]
          ir_branch_bv hspkBr
          · exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; sep_perm) (hk_spk.1 (by simpa [bne_iff_ne] using hspkBr))
          · exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; sep_perm) (hk_spk.2 (by simpa [bne_eq_false_iff_eq] using hspkBr))
      -- Entry `b23 → b24 → b25 → b26 / b31`
      ir_blk sessionEncodeRaw_ir_23; ir_branch_bv hcmn
      · exfalso; exact cap_add_one_beq_zero_ne_true hf63 hcmn
      refine IRReaches.conseq (by sep_rw [vecU8CapOwn_drop_pure (cap := cap) curBs (by omega)]; exact Entails.rfl) ?_
      ir_blk sessionEncodeRaw_ir_24; ir_branch_bv hcap0
      · exfalso; exact cap_eq_absurd (by omega) hc64 hcap0
      ir_blk sessionEncodeRaw_ir_25; ir_branch_bv htag1
      · -- `optU32Tag p.preKeyId ≠ 1#32` → `none` (`b31`)
        refine IRReaches.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 curBs 0x4a#8 hv (by omega)]; exact Entails.rfl) ?_
        cases hpk : p.preKeyId with
        | some id => exfalso; simp [hpk, optU32Tag] at htag1
        | none =>
          rw [hpk] at hk_bk
          ir_blk sessionEncodeRaw_ir_31
          ir_branch_bv hbkBr
          · rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (optU32FieldLen none) by rfl]
            exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; rw [hpk]; sep_perm)
              (hk_bk.1 ((ofNat64_ne_zero_iff (by omega)).mp hbkBr))
          · rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (optU32FieldLen none) by rfl]
            exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; rw [hpk]; sep_perm)
              (hk_bk.2 (by by_contra hne; exact Bool.eq_false_iff.mp hbkBr ((ofNat64_ne_zero_iff (by omega)).mpr hne)))
      · -- `optU32Tag p.preKeyId = 1#32` → `some id` (`b26`)
        refine IRReaches.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 curBs 0x4a#8 hv (by omega)]; exact Entails.rfl) ?_
        cases hpk : p.preKeyId with
        | none => exfalso; simp [hpk, optU32Tag] at htag1
        | some id =>
          have hpkEq : pkW1 = id := hpkInv id hpk
          rw [hpk] at hk_bk
          ir_blk sessionEncodeRaw_ir_26
          rw [hpkEq, hw_varint_plus_one_vdec,
            show BitVec.ofNat 64 (1 + varintLen (id.zeroExtend 64)) =
                BitVec.ofNat 64 (optU32FieldLen (some id)) by rfl]
          ir_branch_bv hbkBr
          · exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; rw [hpk, ← hpkEq]; sep_perm)
              (hk_bk.2 ((ofNat64_eq_zero_iff (by omega)).mp hbkBr))
          · exact IRReaches.conseq (by dsimp only [P_hdr, PpkFlat]; rw [hpk, ← hpkEq]; sep_perm)
              (hk_bk.1 (fun hz => by simp [hz] at hbkBr))
    -- Tail `b37..b46`: `baseKey` (b37..40) → `signedPreKeyId` (b41..43) → `timestamp` (b44..46) → `b47`
    have hbs1_fit : bs1.length + ((encodeProto3Bytes 0x12#8 p.baseKey).length +
        (encodeProto3I32 0x18#8 p.signedPreKeyId).length +
        (encodeProto3U64 0x20#8 p.timestamp).length) ≤ cap := by
      simp only [bs1, List.length_append, SessionEncode1.encodeOptU32_length,
        SessionEncode1.encodeProto3Bytes_length, SessionEncode1.encodeProto3I32_length,
        SessionEncode1.encodeProto3U64_length]
      omega
    suffices hk41 : IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 41
        [.i64 (p.signedPreKeyId.signExtend 64), .i64 p.timestamp, .i64 vecPtr, .i64 selfPtr]
        (PpkFlat ∗ VecU8CapOwn vecPtr bufPtr cap bs2 ∗ Frame) by
      ir_blk sessionEncodeRaw_ir_37; ir_branch_bv hbk0
      · have hz : p.baseKey.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbk0
        exact IRReaches.conseq (by
          have : bs2 = bs1 := by simp [bs2, encodeProto3Bytes, hz]
          rw [this]; sep_perm) hk41
      · have hnz : p.baseKey.length ≠ 0 := fun hz => by simp [hz] at hbk0
        refine IRReaches.conseq (by dsimp only [PpkFlat]; sep_perm) ?_
        ir_bytes_body sessionEncodeRaw_ir_38, sessionEncodeRaw_ir_39, sessionEncodeRaw_ir_40,
          block, dq, vecPtr, bufPtr, cap, 0x12#8, p.baseKey, bs1, hnz, (by omega),
          hv, hc64, fCap, fBuf, hfLe, hf63, hfBnd
        have hbs2_eq : ((bs1 ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 p.baseKey.length)) ++ p.baseKey = bs2 := by
          simp [bs2, encodeProto3Bytes, hnz, List.append_assoc]
        exact IRReaches.conseq (by rw [hbs2_eq]; dsimp only [PpkFlat]; sep_perm) hk41
    suffices hk44 : IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 44
        [.i64 p.timestamp, .i64 selfPtr, .i64 vecPtr]
        (PpkFlat ∗ VecU8CapOwn vecPtr bufPtr cap bs3 ∗ Frame) by
      ir_blk sessionEncodeRaw_ir_41; rw [signExtend_truncate_32]; ir_branch_bv hspk0
      · have hz : p.signedPreKeyId = 0#32 := by simpa [beq_iff_eq] using hspk0
        exact IRReaches.conseq (by
          have : bs3 = bs2 := by simp [bs3, encodeProto3I32, hz]
          rw [this]; sep_perm) hk44
      · have hnz : p.signedPreKeyId ≠ 0#32 := by simpa [beq_eq_false_iff_ne] using hspk0
        have hfl : (encodeProto3I32 0x18#8 p.signedPreKeyId).length =
            1 + (encodeVarint (p.signedPreKeyId.signExtend 64)).length := by
          simp [encodeProto3I32, hnz]; omega
        have hbs2_fit : bs2.length + (1 + (encodeVarint (p.signedPreKeyId.signExtend 64)).length) ≤ cap := by
          simp only [bs2, List.length_append]; omega
        refine IRReaches.conseq (by sep_rw [vecU8CapOwn_drop_pure (cap := cap) bs2 (by omega)]; exact Entails.rfl) ?_
        ir_blk sessionEncodeRaw_ir_42; ir_branch_bv hcap_s
        · exfalso; exact cap_eq_absurd (by omega) hc64 hcap_s
        ir_blk sessionEncodeRaw_ir_43
        refine VDec.IR.wpOps.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 bs2 0x18#8 hv (by omega)]; exact Entails.rfl) ?_
        ir_call_varint (p.signedPreKeyId.signExtend 64), vecPtr, bufPtr, cap, (bs2 ++ [0x18#8])
        ir_steps
        have hbs3_eq : (bs2 ++ [0x18#8]) ++ encodeVarint (p.signedPreKeyId.signExtend 64) = bs3 := by
          simp [bs3, encodeProto3I32, hnz, List.append_assoc]
        exact IRReaches.conseq (by rw [hbs3_eq]; sep_perm) hk44
    have hout_ppk : bs3 ++ encodeProto3U64 0x20#8 p.timestamp = curBs ++ encodeOptPendingPreKey (some p) := by
      simp [bs3, bs2, bs1, bsHdr, encodeOptPendingPreKey, encodeDelimited, encodePendingPreKey, List.append_assoc]
    ir_blk sessionEncodeRaw_ir_44; ir_branch_bv hts0
    · have hz : p.timestamp = 0#64 := by simpa [beq_iff_eq] using hts0
      have hbs_end : bs3 = curBs ++ encodeOptPendingPreKey (some p) := by
        rw [← hout_ppk]; simp [encodeProto3U64, hz]
      exact IRReaches.conseq (by rw [hbs_end]; sep_rw [hpackPpk]; sep_perm) hk
    · have hnz : p.timestamp ≠ 0#64 := by simpa [beq_eq_false_iff_ne] using hts0
      have hfl : (encodeProto3U64 0x20#8 p.timestamp).length = 1 + (encodeVarint p.timestamp).length := by
        simp [encodeProto3U64, hnz]; omega
      have hbs3_fit : bs3.length + (1 + (encodeVarint p.timestamp).length) ≤ cap := by
        simp only [bs3, bs2, List.length_append]; omega
      refine IRReaches.conseq (by sep_rw [vecU8CapOwn_drop_pure (cap := cap) bs3 (by omega)]; exact Entails.rfl) ?_
      ir_blk sessionEncodeRaw_ir_45; ir_branch_bv hcap_t
      · exfalso; exact cap_eq_absurd (by omega) hc64 hcap_t
      ir_blk sessionEncodeRaw_ir_46
      refine VDec.IR.wpOps.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 bs3 0x20#8 hv (by omega)]; exact Entails.rfl) ?_
      ir_call_varint p.timestamp, vecPtr, bufPtr, cap, (bs3 ++ [0x20#8])
      ir_steps
      have hbs_end : (bs3 ++ [0x20#8]) ++ encodeVarint p.timestamp = curBs ++ encodeOptPendingPreKey (some p) := by
        rw [← hout_ppk]; simp [encodeProto3U64, hnz, List.append_assoc]
      exact IRReaches.conseq (by rw [hbs_end]; sep_rw [hpackPpk]; sep_perm) hk

private theorem ss_pending_kyber_ir (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (selfPtr vecPtr bufPtr x0In : BitVec 64) (cap : Nat) (hv : VecCapFacts vecPtr bufPtr cap)
    (optPkb : Option ProtoPendingKyberData) (curBs : List (BitVec 8)) (remBytes : Nat)
    (hfit : curBs.length + ((encodeOptPendingKyber optPkb).length + remBytes) ≤ cap)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) (Frame : SepProp)
    (hk : ∀ x0Out : BitVec 64, IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 71
      [.i64 selfPtr, .i64 x0Out, .i64 vecPtr]
      (OptPendingKyberOwn block (selfPtr + 0x128#64) dq optPkb ∗
       VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeOptPendingKyber optPkb) ∗ Frame)) :
    IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 57
      [.i64 selfPtr, .i64 vecPtr, .i64 x0In]
      (OptPendingKyberOwn block (selfPtr + 0x128#64) dq optPkb ∗
       VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) := by
  have hc63 := hv.2.2.1; have hc64 : cap < 2 ^ 64 := by omega
  cases optPkb with
  | none =>
    refine IRReaches.conseq (P' := (∃ₛ tail : List (BitVec 8),
        ⌜(selfPtr + 296#64).toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24⌝ ∗
        ptsToU64 (selfPtr + 296#64) dq vecNoneNicheWord ∗
        ptsTo ((selfPtr + 296#64) + 8#64) dq tail) ∗
        (VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame))
      (by dsimp only [OptPendingKyberOwn]; sep_perm) ?_
    rw [sepExists_sepConj_left]; refine IRReaches.exists_left fun tail => ?_
    refine IRReaches.conseq (P' := ⌜(selfPtr + 296#64).toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun ⟨hb32, ht24⟩ => ?_)
    ir_blk sessionEncodeRaw_ir_57; ir_branch_bv hcmn
    · refine IRReaches.conseq (by
        dsimp only [encodeOptPendingKyber]; rw [List.append_nil]
        have hpack : (ptsToU64 (selfPtr + 296#64) dq vecNoneNicheWord ∗
            ptsTo ((selfPtr + 296#64) + 8#64) dq tail) ⊢
            OptPendingKyberOwn block (selfPtr + 0x128#64) dq none := by
          dsimp only [OptPendingKyberOwn]
          refine Entails.trans ?_ (sepExists_intro _ tail)
          exact pure_sepConj_intro_left ⟨hb32, ht24⟩ (by sep_perm)
        sep_rw [hpack]; sep_perm) (hk _)
    · exfalso; simp [vecNoneNicheWord] at hcmn
  | some p =>
    refine IRReaches.conseq (P' := (∃ₛ pad : List (BitVec 8),
        ⌜(selfPtr + 296#64).toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        RustVecU8Own block (selfPtr + 296#64) dq p.ciphertext ∗
        ptsToU32 ((selfPtr + 296#64) + 24#64) dq p.preKeyId ∗
        ptsTo ((selfPtr + 296#64) + 28#64) dq pad) ∗
        (VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame))
      (by dsimp only [OptPendingKyberOwn]; sep_perm) ?_
    rw [sepExists_sepConj_left]; refine IRReaches.exists_left fun pkbPad => ?_
    refine IRReaches.conseq (P' := ⌜(selfPtr + 296#64).toNat + 32 ≤ 2 ^ 64 ∧ pkbPad.length = 4⌝ ∗ _)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (IRReaches.pure_left fun ⟨hb32, hpad4⟩ => ?_)
    apply irReaches_open_vec (block := block) (ptr := selfPtr + 296#64) (dq := dq) (xs := p.ciphertext)
    · ir_pull_frame
    intro fCap fBuf ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpackPkb :
        (ptsToU64 (selfPtr + 296#64) dq (BitVec.ofNat 64 fCap) ∗
         ptsToU64 (selfPtr + 304#64) dq fBuf ∗
         ptsToU64 (selfPtr + 312#64) dq (BitVec.ofNat 64 p.ciphertext.length) ∗
         VecDataRest block fBuf dq fCap p.ciphertext ∗
         ptsToU32 (selfPtr + 320#64) dq p.preKeyId ∗
         ptsTo (selfPtr + 324#64) dq pkbPad) ⊢
        OptPendingKyberOwn block (selfPtr + 0x128#64) dq (some p) := by
      dsimp only [OptPendingKyberOwn]
      refine Entails.trans ?_ (sepExists_intro _ pkbPad)
      refine pure_sepConj_intro_left ⟨hb32, hpad4⟩ ?_
      have hvec : (ptsToU64 (selfPtr + 296#64) dq (BitVec.ofNat 64 fCap) ∗
          ptsToU64 (selfPtr + 304#64) dq fBuf ∗
          ptsToU64 (selfPtr + 312#64) dq (BitVec.ofNat 64 p.ciphertext.length) ∗
          VecDataRest block fBuf dq fCap p.ciphertext) ⊢
          RustVecU8Own block (selfPtr + 296#64) dq p.ciphertext := by
        rw [rustVecU8Own_eq_dataRest]
        refine Entails.trans ?_ (sepExists_intro _ fCap)
        refine Entails.trans ?_ (sepExists_intro _ fBuf)
        exact pure_sepConj_intro_left ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [hvec]; sep_perm
    have hpkb_len : (encodePendingKyber p).length = protoPendingKyberEncodedLen p :=
      encodePendingKyber_length p
    have hpkb_fit : curBs.length + (nestedMsgFieldLen (protoPendingKyberEncodedLen p) + remBytes) ≤ cap := by
      rw [encodeOptPendingKyber, encodeDelimited, List.length_append, List.length_append,
        List.length_singleton, SessionEncode1.encodeVarint_length, hpkb_len] at hfit
      dsimp only [nestedMsgFieldLen]; omega
    have hnl : nestedMsgFieldLen (protoPendingKyberEncodedLen p) =
        1 + varintLen (BitVec.ofNat 64 (protoPendingKyberEncodedLen p)) + protoPendingKyberEncodedLen p := rfl
    have hpkl : protoPendingKyberEncodedLen p =
        u32Proto3FieldLen p.preKeyId + bytesProto3FieldLen p.ciphertext.length := rfl
    have hp_lt : protoPendingKyberEncodedLen p < 2 ^ 64 := by omega
    have hfit_p0 : curBs.length + 1 ≤ cap := by omega
    have hfit_vl : curBs.length + 1 +
        (encodeVarint (BitVec.ofNat 64 (encodePendingKyber p).length)).length ≤ cap := by
      rw [SessionEncode1.encodeVarint_length, hpkb_len]; omega
    let bsHdr := curBs ++ [0x72#8] ++ encodeVarint (BitVec.ofNat 64 (encodePendingKyber p).length)
    let bsIdx := bsHdr ++ encodeProto3U32 0x08#8 p.preKeyId
    suffices hk67 : ∀ x0Mid : BitVec 64, IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 67
        [.i64 (BitVec.ofNat 64 p.ciphertext.length), .i64 selfPtr, .i64 vecPtr, .i64 x0Mid]
        (ptsToU64 (selfPtr + 296#64) dq (BitVec.ofNat 64 fCap) ∗
         ptsToU64 (selfPtr + 304#64) dq fBuf ∗
         ptsToU64 (selfPtr + 312#64) dq (BitVec.ofNat 64 p.ciphertext.length) ∗
         VecDataRest block fBuf dq fCap p.ciphertext ∗
         ptsToU32 (selfPtr + 320#64) dq p.preKeyId ∗
         ptsTo (selfPtr + 324#64) dq pkbPad ∗
         VecU8CapOwn vecPtr bufPtr cap bsIdx ∗ Frame) by
      ir_blk sessionEncodeRaw_ir_57; ir_branch_bv hcmn
      · exfalso; exact cap_add_one_beq_zero_ne_true hf63 hcmn
      refine IRReaches.conseq (by sep_rw [vecU8CapOwn_drop_pure (cap := cap) curBs hfit_p0]; exact Entails.rfl) ?_
      ir_blk sessionEncodeRaw_ir_58; ir_branch_bv hcap0
      · exfalso; exact cap_eq_absurd hfit_p0 hc64 hcap0
      ir_blk sessionEncodeRaw_ir_59; ir_branch_bv hidx0
      · refine IRReaches.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 curBs 0x72#8 hv hfit_p0]; exact Entails.rfl) ?_
        have hz_idx : p.preKeyId = 0#32 := by simpa [beq_iff_eq] using hidx0
        have hbsIdx_eq : bsIdx = bsHdr := by simp [bsIdx, encodeProto3U32, hz_idx]
        ir_blk sessionEncodeRaw_ir_63; ir_branch_bv hct_nz
        · have hnz_c : p.ciphertext.length ≠ 0 := (ofNat64_ne_zero_iff (by omega)).mp hct_nz
          have hcl_lt : 1 + varintLen (BitVec.ofNat 64 p.ciphertext.length) + p.ciphertext.length < 2 ^ 64 := by
            simpa [bytesProto3FieldLen, hnz_c] using (by omega : bytesProto3FieldLen p.ciphertext.length < 2 ^ 64)
          ir_blk sessionEncodeRaw_ir_61
          rw [hw_bytes_field_len_vdec hcl_lt,
            show BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 p.ciphertext.length) + p.ciphertext.length) =
                BitVec.ofNat 64 (encodePendingKyber p).length by
              rw [hpkb_len]; simp [protoPendingKyberEncodedLen, u32Proto3FieldLen, bytesProto3FieldLen, hz_idx, hnz_c]]
          ir_call_varint (BitVec.ofNat 64 (encodePendingKyber p).length), vecPtr, bufPtr, cap, (curBs ++ [0x72#8])
          ir_steps; ir_branch_bv hnz_i
          · exfalso; simp [hz_idx] at hnz_i
          · ir_blk sessionEncodeRaw_ir_62
            exact IRReaches.conseq (by rw [hbsIdx_eq]; dsimp only [bsHdr]; sep_perm) (hk67 _)
        · have hz_c : p.ciphertext.length = 0 := by
            by_contra hne; exact Bool.eq_false_iff.mp hct_nz ((ofNat64_ne_zero_iff (by omega)).mpr hne)
          have hlen_z : (encodePendingKyber p).length = 0 := by
            rw [hpkb_len]; simp [protoPendingKyberEncodedLen, u32Proto3FieldLen, bytesProto3FieldLen, hz_idx, hz_c]
          ir_blk sessionEncodeRaw_ir_64
          rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (encodePendingKyber p).length by rw [hlen_z]]
          ir_call_varint (BitVec.ofNat 64 (encodePendingKyber p).length), vecPtr, bufPtr, cap, (curBs ++ [0x72#8])
          ir_steps; ir_branch_bv hz_i
          · exact IRReaches.conseq (by rw [hbsIdx_eq]; dsimp only [bsHdr]; sep_perm) (hk67 _)
          · exfalso; simp [hz_idx] at hz_i
      · refine IRReaches.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 curBs 0x72#8 hv hfit_p0]; exact Entails.rfl) ?_
        have hnz_idx : p.preKeyId ≠ 0#32 := by simpa [beq_eq_false_iff_ne] using hidx0
        suffices hk65 : IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab post 65
            [.i64 vecPtr, .i64 (p.preKeyId.zeroExtend 64), .i64 (BitVec.ofNat 64 p.ciphertext.length), .i64 selfPtr]
            (ptsToU64 (selfPtr + 296#64) dq (BitVec.ofNat 64 fCap) ∗
             ptsToU64 (selfPtr + 304#64) dq fBuf ∗
             ptsToU64 (selfPtr + 312#64) dq (BitVec.ofNat 64 p.ciphertext.length) ∗
             VecDataRest block fBuf dq fCap p.ciphertext ∗
             ptsToU32 (selfPtr + 320#64) dq p.preKeyId ∗
             ptsTo (selfPtr + 324#64) dq pkbPad ∗
             VecU8CapOwn vecPtr bufPtr cap bsHdr ∗ Frame) by
          ir_blk sessionEncodeRaw_ir_60; rw [hw_varint_plus_one_vdec]; ir_branch_bv hct0
          · have hz_c : p.ciphertext.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hct0
            ir_blk sessionEncodeRaw_ir_64
            rw [BitVec.zero_add, show BitVec.ofNat 64 (1 + varintLen (p.preKeyId.zeroExtend 64)) =
                  BitVec.ofNat 64 (encodePendingKyber p).length by
                rw [hpkb_len]; simp [protoPendingKyberEncodedLen, u32Proto3FieldLen, bytesProto3FieldLen, hnz_idx, hz_c]]
            ir_call_varint (BitVec.ofNat 64 (encodePendingKyber p).length), vecPtr, bufPtr, cap, (curBs ++ [0x72#8])
            ir_steps; ir_branch_bv hz_i
            · exfalso; simp [hnz_idx] at hz_i
            · exact IRReaches.conseq (by dsimp only [bsHdr]; sep_perm) hk65
          · have hnz_c : p.ciphertext.length ≠ 0 := fun hz => by simp [hz] at hct0
            have hu : u32Proto3FieldLen p.preKeyId = 1 + varintLen (p.preKeyId.zeroExtend 64) := by
              simp [u32Proto3FieldLen, hnz_idx]
            have hb : bytesProto3FieldLen p.ciphertext.length =
                1 + varintLen (BitVec.ofNat 64 p.ciphertext.length) + p.ciphertext.length := by
              simp [bytesProto3FieldLen, hnz_c]
            ir_blk sessionEncodeRaw_ir_61
            rw [hw_varint_raw_vdec, bv_ofNat_add (by omega), bv_ofNat_add (by omega), bv_ofNat_add (by omega),
              show BitVec.ofNat 64
                  ((p.ciphertext.length + varintLen (BitVec.ofNat 64 p.ciphertext.length) + 1) +
                   (1 + varintLen (p.preKeyId.zeroExtend 64))) =
                  BitVec.ofNat 64 (encodePendingKyber p).length by
                rw [hpkb_len]; congr 1; omega]
            ir_call_varint (BitVec.ofNat 64 (encodePendingKyber p).length), vecPtr, bufPtr, cap, (curBs ++ [0x72#8])
            ir_steps; ir_branch_bv hnz_i
            · exact IRReaches.conseq (by dsimp only [bsHdr]; sep_perm) hk65
            · exfalso; simp [hnz_idx] at hnz_i
        have hfit_iv : bsHdr.length + 1 + (encodeVarint (p.preKeyId.zeroExtend 64)).length ≤ cap := by
          have hu : u32Proto3FieldLen p.preKeyId = 1 + varintLen (p.preKeyId.zeroExtend 64) := by
            simp [u32Proto3FieldLen, hnz_idx]
          simp only [bsHdr, List.length_append, List.length_singleton,
            SessionEncode1.encodeVarint_length, hpkb_len]; omega
        refine IRReaches.conseq (by sep_rw [vecU8CapOwn_drop_pure (cap := cap) bsHdr (by omega)]; exact Entails.rfl) ?_
        ir_blk sessionEncodeRaw_ir_65; ir_branch_bv hcap_i
        · exfalso; exact cap_eq_absurd (by omega) hc64 hcap_i
        ir_blk sessionEncodeRaw_ir_66
        refine VDec.IR.wpOps.conseq (by sep_rw [vecU8CapOwn_close_byte_u8 bsHdr 0x08#8 hv (by omega)]; exact Entails.rfl) ?_
        ir_call_varint (p.preKeyId.zeroExtend 64), vecPtr, bufPtr, cap, (bsHdr ++ [0x08#8])
        ir_steps
        have hbsIdx_eq : (bsHdr ++ [0x08#8]) ++ encodeVarint (p.preKeyId.zeroExtend 64) = bsIdx := by
          simp [bsIdx, encodeProto3U32, hnz_idx, List.append_assoc]
        exact IRReaches.conseq (by rw [hbsIdx_eq]; sep_perm) (hk67 _)
    intro x0Mid
    have hfit_c0 : bsIdx.length + (encodeProto3Bytes 0x12#8 p.ciphertext).length ≤ cap := by
      simp only [bsIdx, bsHdr, List.length_append, List.length_singleton,
        SessionEncode1.encodeVarint_length, hpkb_len,
        SessionEncode1.encodeProto3U32_length, SessionEncode1.encodeProto3Bytes_length]; omega
    have hout_pkb : bsIdx ++ encodeProto3Bytes 0x12#8 p.ciphertext =
        curBs ++ encodeOptPendingKyber (some p) := by
      simp [bsIdx, bsHdr, encodeOptPendingKyber, encodeDelimited, encodePendingKyber, List.append_assoc]
    ir_blk sessionEncodeRaw_ir_67; ir_branch_bv hct0
    · have hz : p.ciphertext.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hct0
      have hbs_end : bsIdx = curBs ++ encodeOptPendingKyber (some p) := by
        rw [← hout_pkb]; simp [encodeProto3Bytes, hz]
      exact IRReaches.conseq (by rw [hbs_end]; sep_rw [hpackPkb]; sep_perm) (hk _)
    · have hnz : p.ciphertext.length ≠ 0 := fun hz => by simp [hz] at hct0
      ir_bytes_body sessionEncodeRaw_ir_68, sessionEncodeRaw_ir_69, sessionEncodeRaw_ir_70,
        block, dq, vecPtr, bufPtr, cap, 0x12#8, p.ciphertext, bsIdx, hnz, hfit_c0,
        hv, hc64, fCap, fBuf, hfLe, hf63, hfBnd
      have hbs_end : ((bsIdx ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 p.ciphertext.length)) ++ p.ciphertext =
          curBs ++ encodeOptPendingKyber (some p) := by
        rw [← hout_pkb]; simp [encodeProto3Bytes, hnz, List.append_assoc]
      exact IRReaches.conseq (by rw [hbs_end]; sep_rw [hpackPkb]; sep_perm) (hk _)

/-! ## 4. Main `LowIR` Proof & Top-Level `P030` Contracts -/

private theorem session_encode_raw_ir_ok (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8)) :
    IRFnOk sessionEncodeRawIR (sessionEncodeRawCallees pl)
      (abiCallSpec 2 1 (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs)) := by
  apply irFnOk_abi2; intro ab a0 a1
  apply irReaches_noAllocas rfl
  dsimp only [sessionEncodeRawIR, sessionStructureEncodeRawU32Spec]
  refine IRReaches.pure_left fun ⟨hx0, hx1, hfit⟩ => ?_
  subst a0; subst a1
  refine IRReaches.conseq (by sep_rw [vecU8CapOwn_pure vecPtr bufPtr cap bs]; sep_perm) ?_
  refine IRReaches.pure_left fun ⟨hv24, _, hpos, hc63, hbne, hbbd⟩ => ?_
  have hv : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hpos, hc63, hbne, hbbd⟩
  have hc64 : cap < 2 ^ 64 := by omega
  let PFields : SepProp :=
    RustVecU8Own block selfPtr dq sd.localIdentityPublic ∗
    RustVecU8Own block (selfPtr + 0x18#64) dq sd.remoteIdentityPublic ∗
    RustVecU8Own block (selfPtr + 0x30#64) dq sd.rootKey ∗
    VecProtoChainOwn block (selfPtr + 0x48#64) dq sd.receiverChains ∗
    RustVecU8Own block (selfPtr + 0x60#64) dq sd.aliceBaseKey ∗
    RustVecU8Own block (selfPtr + 0x78#64) dq sd.pqRatchetState ∗
    OptProtoChainOwn block (selfPtr + 0x90#64) dq sd.senderChain ∗
    OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq sd.pendingPreKey ∗
    OptPendingKyberOwn block (selfPtr + 0x128#64) dq sd.pendingKyberPreKey ∗
    ptsToU32 (selfPtr + 0x148#64) dq sd.sessionVersion ∗
    ptsToU32 (selfPtr + 0x14c#64) dq sd.previousCounter ∗
    ptsToU32 (selfPtr + 0x150#64) dq sd.remoteRegistrationId ∗
    ptsToU32 (selfPtr + 0x154#64) dq sd.localRegistrationId
  refine IRReaches.conseq (P' := ⌜selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ PFields ∗ VecU8CapOwn vecPtr bufPtr cap bs)
    (by dsimp only [PFields, SessionStructureU32Own, SessionStructureOwn, OptPendingPreKeyU32Own]; sep_perm)
    (IRReaches.pure_left fun hss344 => ?_)
  have hpackSS : PFields ⊢ SessionStructureU32Own block selfPtr dq sd := by
    dsimp only [PFields, SessionStructureU32Own, SessionStructureOwn, OptPendingPreKeyU32Own]
    exact pure_sepConj_intro_left hss344 Entails.rfl
  let postSS := fun rv =>
    VDec.Lift.abiCallPost (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs)
      [.i64 selfPtr, .i64 vecPtr] 1 rv
  have hfit_exp : bs.length +
      ((encodeProto3U32 0x08#8 sd.sessionVersion).length +
       (encodeProto3Bytes 0x12#8 sd.localIdentityPublic).length +
       (encodeProto3Bytes 0x1a#8 sd.remoteIdentityPublic).length +
       (encodeProto3Bytes 0x22#8 sd.rootKey).length +
       (encodeProto3U32 0x28#8 sd.previousCounter).length +
       (encodeOptChain sd.senderChain).length +
       (encodeChainList sd.receiverChains).length +
       (encodeOptPendingPreKey sd.pendingPreKey).length +
       (encodeProto3U32 0x50#8 sd.remoteRegistrationId).length +
       (encodeProto3U32 0x58#8 sd.localRegistrationId).length +
       (encodeProto3Bytes 0x6a#8 sd.aliceBaseKey).length +
       (encodeOptPendingKyber sd.pendingKyberPreKey).length +
       (encodeProto3Bytes 0x7a#8 sd.pqRatchetState).length) ≤ cap := by
    simpa [encodeSessionStructure, List.length_append, Nat.add_assoc] using hfit
  let b1 := bs ++ encodeProto3U32 0x08#8 sd.sessionVersion
  let b2 := b1 ++ encodeProto3Bytes 0x12#8 sd.localIdentityPublic
  let b3 := b2 ++ encodeProto3Bytes 0x1a#8 sd.remoteIdentityPublic
  let b4 := b3 ++ encodeProto3Bytes 0x22#8 sd.rootKey
  let b5 := b4 ++ encodeProto3U32 0x28#8 sd.previousCounter
  let b6 := b5 ++ encodeOptChain sd.senderChain
  let b7 := b6 ++ encodeChainList sd.receiverChains
  let b8 := b7 ++ encodeOptPendingPreKey sd.pendingPreKey
  let b9 := b8 ++ encodeProto3U32 0x50#8 sd.remoteRegistrationId
  let b10 := b9 ++ encodeProto3U32 0x58#8 sd.localRegistrationId
  let b11 := b10 ++ encodeProto3Bytes 0x6a#8 sd.aliceBaseKey
  let b12 := b11 ++ encodeOptPendingKyber sd.pendingKyberPreKey
  have hb1 : b1.length = bs.length + (encodeProto3U32 0x08#8 sd.sessionVersion).length := List.length_append
  have hb2 : b2.length = b1.length + (encodeProto3Bytes 0x12#8 sd.localIdentityPublic).length := List.length_append
  have hb3 : b3.length = b2.length + (encodeProto3Bytes 0x1a#8 sd.remoteIdentityPublic).length := List.length_append
  have hb4 : b4.length = b3.length + (encodeProto3Bytes 0x22#8 sd.rootKey).length := List.length_append
  have hb5 : b5.length = b4.length + (encodeProto3U32 0x28#8 sd.previousCounter).length := List.length_append
  have hb6 : b6.length = b5.length + (encodeOptChain sd.senderChain).length := List.length_append
  have hb7 : b7.length = b6.length + (encodeChainList sd.receiverChains).length := List.length_append
  have hb8 : b8.length = b7.length + (encodeOptPendingPreKey sd.pendingPreKey).length := List.length_append
  have hb9 : b9.length = b8.length + (encodeProto3U32 0x50#8 sd.remoteRegistrationId).length := List.length_append
  have hb10 : b10.length = b9.length + (encodeProto3U32 0x58#8 sd.localRegistrationId).length := List.length_append
  have hb11 : b11.length = b10.length + (encodeProto3Bytes 0x6a#8 sd.aliceBaseKey).length := List.length_append
  have hb12 : b12.length = b11.length + (encodeOptPendingKyber sd.pendingKyberPreKey).length := List.length_append
  -- Fields 1..5 (`b0..b17`)
  suffices hk3 : IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab postSS 3 [.i64 selfPtr, .i64 vecPtr]
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b1) by
    dsimp only [PFields, b1] at hk3
    refine IRReaches.conseq (by dsimp only [PFields]; exact Entails.rfl) ?_
    ir_u32_field sessionEncodeRaw_ir_0, sessionEncodeRaw_ir_1, sessionEncodeRaw_ir_2,
      vecPtr, bufPtr, cap, 0x08#8, sd.sessionVersion, bs, (by omega), hv, hc64, hk3
  suffices hk7 : IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab postSS 7 [.i64 selfPtr, .i64 vecPtr]
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b2) by
    dsimp only [PFields, b2] at hk7
    refine IRReaches.conseq (by dsimp only [PFields]; exact Entails.rfl) ?_
    ir_bytes_field sessionEncodeRaw_ir_3, sessionEncodeRaw_ir_4, sessionEncodeRaw_ir_5, sessionEncodeRaw_ir_6,
      block, dq, vecPtr, bufPtr, cap, selfPtr, 0x12#8, sd.localIdentityPublic, b1, (by omega), hv, hc64, hk7
  suffices hk11 : IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab postSS 11 [.i64 selfPtr, .i64 vecPtr]
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b3) by
    dsimp only [PFields, b3] at hk11
    refine IRReaches.conseq (by dsimp only [PFields]; exact Entails.rfl) ?_
    ir_bytes_field sessionEncodeRaw_ir_7, sessionEncodeRaw_ir_8, sessionEncodeRaw_ir_9, sessionEncodeRaw_ir_10,
      block, dq, vecPtr, bufPtr, cap, (selfPtr + 0x18#64), 0x1a#8, sd.remoteIdentityPublic, b2, (by omega), hv, hc64, hk11
  suffices hk15 : IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab postSS 15 [.i64 selfPtr, .i64 vecPtr]
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b4) by
    dsimp only [PFields, b4] at hk15
    refine IRReaches.conseq (by dsimp only [PFields]; exact Entails.rfl) ?_
    ir_bytes_field sessionEncodeRaw_ir_11, sessionEncodeRaw_ir_12, sessionEncodeRaw_ir_13, sessionEncodeRaw_ir_14,
      block, dq, vecPtr, bufPtr, cap, (selfPtr + 0x30#64), 0x22#8, sd.rootKey, b3, (by omega), hv, hc64, hk15
  suffices hk18 : IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab postSS 18 [.i64 selfPtr, .i64 vecPtr]
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b5) by
    dsimp only [PFields, b5] at hk18
    refine IRReaches.conseq (by dsimp only [PFields]; exact Entails.rfl) ?_
    ir_u32_field sessionEncodeRaw_ir_15, sessionEncodeRaw_ir_16, sessionEncodeRaw_ir_17,
      vecPtr, bufPtr, cap, 0x28#8, sd.previousCounter, b4, (by omega), hv, hc64, hk18
  -- Field 6 (`b18..b19`): `senderChain`
  suffices hk20 : IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab postSS 20 [.i64 selfPtr, .i64 vecPtr]
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b6) by
    cases hsc : sd.senderChain with
    | none =>
      refine IRReaches.conseq (P' := (∃ₛ tail : List (BitVec 8),
          ⌜(selfPtr + 144#64).toNat + 104 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗
          ptsToU64 (selfPtr + 144#64) dq vecNoneNicheWord ∗
          ptsTo ((selfPtr + 144#64) + 8#64) dq tail) ∗ _)
        (by dsimp only [PFields, OptProtoChainOwn]; rw [hsc]; dsimp only; sep_perm) ?_
      rw [sepExists_sepConj_left]; refine IRReaches.exists_left fun tail => ?_
      refine IRReaches.conseq (P' := ⌜(selfPtr + 144#64).toNat + 104 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗ _)
        (by sep_perm) (IRReaches.pure_left fun ⟨hb104, ht96⟩ => ?_)
      ir_blk sessionEncodeRaw_ir_18; ir_branch_bv hcmn
      · refine IRReaches.conseq (by
          have hb6_eq : b6 = b5 := by simp [b6, hsc, encodeOptChain]
          have hpack : (ptsToU64 (selfPtr + 144#64) dq vecNoneNicheWord ∗
              ptsTo ((selfPtr + 144#64) + 8#64) dq tail) ⊢
              OptProtoChainOwn block (selfPtr + 0x90#64) dq sd.senderChain := by
            rw [hsc]; dsimp only [OptProtoChainOwn]
            refine Entails.trans ?_ (sepExists_intro _ tail)
            exact pure_sepConj_intro_left ⟨hb104, ht96⟩ (by sep_perm)
          rw [hb6_eq]; sep_rw [hpack]; dsimp only [PFields]; sep_perm) hk20
      · exfalso; simp [vecNoneNicheWord] at hcmn
    | some ch =>
      refine IRReaches.conseq (by dsimp only [PFields, OptProtoChainOwn]; rw [hsc]; dsimp only [ProtoChainOwn]; exact Entails.rfl) ?_
      refine IRReaches.conseq (P' := ⌜(selfPtr + 144#64).toNat + 104 ≤ 2 ^ 64⌝ ∗ _)
        (by sep_perm) (IRReaches.pure_left fun hch104 => ?_)
      apply irReaches_open_vec (block := block) (ptr := selfPtr + 144#64) (dq := dq) (xs := ch.senderRatchetKey)
      · ir_pull_frame
      intro fCap fBuf ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
      ir_blk sessionEncodeRaw_ir_18; ir_branch_bv hcmn
      · exfalso; exact cap_add_one_beq_zero_ne_true hf63 hcmn
      have hrepackCh :
          (ptsToU64 (selfPtr + 144#64) dq (BitVec.ofNat 64 fCap) ∗
           ptsToU64 (selfPtr + 144#64 + 8#64) dq fBuf ∗
           ptsToU64 (selfPtr + 144#64 + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
           VecDataRest block fBuf dq fCap ch.senderRatchetKey ∗
           RustVecU8Own block (selfPtr + 144#64 + 24#64) dq ch.senderRatchetKeyPrivate ∗
           VecProtoMessageKeyOwn block (selfPtr + 144#64 + 48#64) dq ch.messageKeys ∗
           OptProtoChainKeyOwn block (selfPtr + 144#64 + 72#64) dq ch.chainKey) ⊢
          ProtoChainOwn block (selfPtr + 144#64) dq ch := by
        dsimp only [ProtoChainOwn]; refine pure_sepConj_intro_left hch104 ?_
        have hvec : (ptsToU64 (selfPtr + 144#64) dq (BitVec.ofNat 64 fCap) ∗
            ptsToU64 (selfPtr + 144#64 + 8#64) dq fBuf ∗
            ptsToU64 (selfPtr + 144#64 + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
            VecDataRest block fBuf dq fCap ch.senderRatchetKey) ⊢
            RustVecU8Own block (selfPtr + 144#64) dq ch.senderRatchetKey := by
          rw [rustVecU8Own_eq_dataRest]
          refine Entails.trans ?_ (sepExists_intro _ fCap)
          refine Entails.trans ?_ (sepExists_intro _ fBuf)
          exact pure_sepConj_intro_left ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩ (by sep_perm)
        sep_rw [hvec]; sep_perm
      refine IRReaches.conseq (by sep_rw [hrepackCh]; exact Entails.rfl) ?_
      have hfit_sc : b5.length + (encodeChainField 6#32 ch).length ≤ cap := by
        rw [encodeChainField_6]; rw [hsc] at hfit_exp; dsimp only [encodeOptChain] at hfit_exp; omega
      ir_blk sessionEncodeRaw_ir_19
      ir_call_chain block, 6#32, (selfPtr + 0x90#64), vecPtr, bufPtr, dq, ch, cap, b5
      ir_steps
      exact IRReaches.conseq (by
        have hb6_eq : b5 ++ encodeChainField 6#32 ch = b6 := by
          simp [b6, hsc, encodeOptChain, encodeChainField_6]
        rw [hb6_eq]; dsimp only [PFields, OptProtoChainOwn]; rw [hsc]; dsimp only; sep_perm) hk20
  -- Field 7 (`b20..b22`): `receiverChains`
  suffices hk23 : IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab postSS 23 [.i64 selfPtr, .i64 vecPtr]
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b7) by
    refine IRReaches.conseq (P' := (∃ₛ rcCap : Nat, ∃ₛ rcBuf : BitVec 64,
        ⌜(selfPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ sd.receiverChains.length ≤ rcCap ∧
          rcCap < 2 ^ 63 ∧ 104 * rcCap < 2 ^ 63 ∧ rcBuf ≠ 0#64 ∧ rcBuf.toNat % 8 = 0 ∧
          rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 (selfPtr + 72#64) dq (BitVec.ofNat 64 rcCap) ∗
        ptsToU64 (selfPtr + 80#64) dq rcBuf ∗
        ptsToU64 (selfPtr + 88#64) dq (BitVec.ofNat 64 sd.receiverChains.length) ∗
        (if rcCap = 0 then emp
         else ProtoChainSliceOwn block rcBuf dq sd.receiverChains ∗
           (if dq = .full then
              ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length))
                (104 * (rcCap - sd.receiverChains.length)) ∗
              block rcBuf (104 * rcCap)
            else emp))) ∗ _)
      (by dsimp only [PFields, VecProtoChainOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) ?_
    rw [sepExists_sepConj_left]; refine IRReaches.exists_left fun rcCap => ?_
    rw [sepExists_sepConj_left]; refine IRReaches.exists_left fun rcBuf => ?_
    refine IRReaches.conseq (P' := ⌜(selfPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ sd.receiverChains.length ≤ rcCap ∧
        rcCap < 2 ^ 63 ∧ 104 * rcCap < 2 ^ 63 ∧ rcBuf ≠ 0#64 ∧ rcBuf.toNat % 8 = 0 ∧
        rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun hrcBnd => ?_)
    have hpackRc :
        (ptsToU64 (selfPtr + 72#64) dq (BitVec.ofNat 64 rcCap) ∗
         ptsToU64 (selfPtr + 80#64) dq rcBuf ∗
         ptsToU64 (selfPtr + 88#64) dq (BitVec.ofNat 64 sd.receiverChains.length) ∗
         (if rcCap = 0 then emp
          else ProtoChainSliceOwn block rcBuf dq sd.receiverChains ∗
            (if dq = .full then
               ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length))
                 (104 * (rcCap - sd.receiverChains.length)) ∗
               block rcBuf (104 * rcCap)
             else emp))) ⊢ VecProtoChainOwn block (selfPtr + 0x48#64) dq sd.receiverChains := by
      dsimp only [VecProtoChainOwn]
      refine Entails.trans ?_ (sepExists_intro _ rcCap)
      refine Entails.trans ?_ (sepExists_intro _ rcBuf)
      exact pure_sepConj_intro_left hrcBnd (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    cases hrc : sd.receiverChains with
    | nil =>
      simp only [hrc, List.length_nil] at hrcBnd hpackRc ⊢
      ir_blk sessionEncodeRaw_ir_20; ir_branch_bv hrc0
      · exact IRReaches.conseq (by
          have hb7_eq : b7 = b6 := by simp [b7, hrc, encodeChainList]
          rw [hb7_eq]; dsimp only [PFields]; rw [hrc]; sep_rw [hpackRc]; sep_perm) hk23
      · exfalso; simp at hrc0
    | cons ch0 chsRest =>
      have hrcCap_ne : rcCap ≠ 0 := by simp [hrc] at hrcBnd; omega
      simp only [hrc, hrcCap_ne, ↓reduceIte] at hrcBnd hpackRc ⊢
      ir_blk sessionEncodeRaw_ir_20; ir_branch_bv hrc0
      · exfalso
        have hz := (ofNat64_eq_zero_iff (by simp [List.length_cons] at hrcBnd ⊢; omega)).mp hrc0
        simp at hz
      · ir_blk sessionEncodeRaw_ir_21
        rw [mul_104_eq (n := (ch0 :: chsRest).length) (by simp [List.length_cons] at hrcBnd ⊢; omega)]
        refine IRReaches.conseq (by sep_perm) <|
          ss_receiver_chains_loop pl block dq selfPtr vecPtr bufPtr cap ab postSS
            chsRest ch0 rcBuf b6 _
            (by simp [List.length_cons] at hrcBnd ⊢; omega) (by rw [← hrc]; omega) ?_
        exact IRReaches.conseq (by
          have hb7_eq : b6 ++ encodeChainList (ch0 :: chsRest) = b7 := by simp [b7, hrc]
          rw [hb7_eq]; dsimp only [PFields]; rw [hrc]; sep_rw [hpackRc]; sep_perm) hk23
  -- Field 9 (`b23..b46`): `pendingPreKey`
  suffices hk47 : IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab postSS 47 [.i64 selfPtr, .i64 vecPtr]
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b8) by
    refine IRReaches.conseq (by dsimp only [PFields]; sep_perm) <|
      ss_pending_prekey_ir pl block dq selfPtr vecPtr bufPtr cap hv sd.pendingPreKey b7
        ((encodeProto3U32 0x50#8 sd.remoteRegistrationId).length +
         (encodeProto3U32 0x58#8 sd.localRegistrationId).length +
         (encodeProto3Bytes 0x6a#8 sd.aliceBaseKey).length +
         (encodeOptPendingKyber sd.pendingKyberPreKey).length +
         (encodeProto3Bytes 0x7a#8 sd.pqRatchetState).length)
        (by omega) ab postSS _ (IRReaches.conseq (by dsimp only [PFields]; sep_perm) hk47)
  -- Fields 10, 11, 13 (`b47..b56`): `remoteRegistrationId`, `localRegistrationId`, `aliceBaseKey`
  suffices hk50 : IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab postSS 50 [.i64 selfPtr, .i64 vecPtr]
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b9) by
    dsimp only [PFields, b9] at hk50
    refine IRReaches.conseq (by dsimp only [PFields]; exact Entails.rfl) ?_
    ir_u32_field sessionEncodeRaw_ir_47, sessionEncodeRaw_ir_48, sessionEncodeRaw_ir_49,
      vecPtr, bufPtr, cap, 0x50#8, sd.remoteRegistrationId, b8, (by omega), hv, hc64, hk50
  suffices hk53 : ∀ x0m : BitVec 64,
      IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab postSS 53 [.i64 selfPtr, .i64 vecPtr, .i64 x0m]
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b10) by
    dsimp only [PFields, b10] at hk53
    refine IRReaches.conseq (by dsimp only [PFields]; exact Entails.rfl) ?_
    ir_u32_field sessionEncodeRaw_ir_50, sessionEncodeRaw_ir_51, sessionEncodeRaw_ir_52,
      vecPtr, bufPtr, cap, 0x58#8, sd.localRegistrationId, b9, (by omega), hv, hc64, (hk53 _)
  intro x0m
  suffices hk57 : ∀ x0m' : BitVec 64,
      IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab postSS 57 [.i64 selfPtr, .i64 vecPtr, .i64 x0m']
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b11) by
    dsimp only [PFields, b11] at hk57
    refine IRReaches.conseq (by dsimp only [PFields]; exact Entails.rfl) ?_
    ir_bytes_field sessionEncodeRaw_ir_53, sessionEncodeRaw_ir_54, sessionEncodeRaw_ir_55, sessionEncodeRaw_ir_56,
      block, dq, vecPtr, bufPtr, cap, (selfPtr + 0x60#64), 0x6a#8, sd.aliceBaseKey, b10, (by omega), hv, hc64, (hk57 _)
  intro x0m'
  -- Field 14 (`b57..b70`): `pendingKyberPreKey`
  suffices hk71 : ∀ x0m'' : BitVec 64,
      IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab postSS 71 [.i64 selfPtr, .i64 x0m'', .i64 vecPtr]
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap b12) by
    refine IRReaches.conseq (by dsimp only [PFields]; sep_perm) <|
      ss_pending_kyber_ir pl block dq selfPtr vecPtr bufPtr x0m' cap hv sd.pendingKyberPreKey b11
        (encodeProto3Bytes 0x7a#8 sd.pqRatchetState).length (by omega) ab postSS _
        (fun x0Out => IRReaches.conseq (by dsimp only [PFields]; sep_perm) (hk71 x0Out))
  intro x0m''
  -- Field 15 (`b71..b74`): `pqRatchetState` → `b75` (`.ret [0]`)
  suffices hk75 : ∀ x0End : BitVec 64,
      IRReaches sessionEncodeRawIR (sessionEncodeRawCallees pl) ab postSS 75 [.i64 x0End]
      (PFields ∗ VecU8CapOwn vecPtr bufPtr cap (b12 ++ encodeProto3Bytes 0x7a#8 sd.pqRatchetState)) by
    dsimp only [PFields] at hk75
    refine IRReaches.conseq (by dsimp only [PFields]; exact Entails.rfl) ?_
    ir_bytes_field sessionEncodeRaw_ir_71, sessionEncodeRaw_ir_72, sessionEncodeRaw_ir_73, sessionEncodeRaw_ir_74,
      block, dq, vecPtr, bufPtr, cap, (selfPtr + 0x78#64), 0x7a#8, sd.pqRatchetState, b12, (by omega), hv, hc64, (hk75 _)
  intro x0End
  ir_blk sessionEncodeRaw_ir_75
  dsimp only [postSS]; ir_abi_simp; dsimp only [sessionStructureEncodeRawU32Spec]
  have hout : b12 ++ encodeProto3Bytes 0x7a#8 sd.pqRatchetState = bs ++ encodeSessionStructure sd := by
    simp [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, encodeSessionStructure, List.append_assoc]
  rw [hout]; sep_rw [hpackSS]; sep_perm

theorem session_structure_encode_raw_u32_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionStructureEncodeRawAtom pl)
    (hchEnc : ctx ⊢ CodeAtomLoaded prostEncodeChainAtom pl)
    (hchLen : ctx ⊢ CodeAtomLoaded encLenChainAtom pl)
    (hmkLen : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionStructureEncodeRawAtom.id) ctx
      (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs) :=
  liftFnAtom_abi_sound_withMaxCalleeStack
    sessionStructureEncodeRawAtom sessionEncodeRawMachCFG sessionEncodeRawHints sessionEncodeRawIR
    (sessionEncodeRawCallees pl)
    (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs) 2 1 176
    hcode sessionEncodeRaw_decompiled sessionEncodeRaw_all64
    rfl rfl rfl rfl {}
    (session_encode_raw_callees_ok m hpl hchEnc hchLen hmkLen hrt hext)
    (session_encode_raw_ir_ok pl block selfPtr vecPtr bufPtr dq sd cap bs)

theorem session_structure_encode_raw_u32_ctx_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionStructureEncodeRawAtom.id) ctx
      (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs) :=
  session_structure_encode_raw_u32_atom_ok m block selfPtr vecPtr bufPtr dq sd cap bs hpl
    (Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel))
    (Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel))
    (Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel))
    (Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel))
    hrt hext

theorem session_structure_encode_raw_u32_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr sessionStructureEncodeRawAtom.id)
    (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs) :=
  hsym ▸ session_structure_encode_raw_u32_ctx_ok m block selfPtr vecPtr bufPtr dq sd cap bs
    hpl hcodecs hsess hrt hext

theorem session_structure_encode_raw_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionStructureEncodeRawAtom pl)
    (hchEnc : ctx ⊢ CodeAtomLoaded prostEncodeChainAtom pl)
    (hchLen : ctx ⊢ CodeAtomLoaded encLenChainAtom pl)
    (hmkLen : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionStructureEncodeRawAtom.id) ctx
      (sessionStructureEncodeRawSpec block selfPtr vecPtr bufPtr dq sd cap bs) :=
  session_structure_encode_raw_u32_atom_ok m block selfPtr vecPtr bufPtr dq sd cap bs
    hpl hcode hchEnc hchLen hmkLen hrt hext

theorem session_structure_encode_raw_ctx_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionStructureEncodeRawAtom.id) ctx
      (sessionStructureEncodeRawSpec block selfPtr vecPtr bufPtr dq sd cap bs) :=
  session_structure_encode_raw_atom_ok m block selfPtr vecPtr bufPtr dq sd cap bs hpl
    (Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel))
    (Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel))
    (Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel))
    (Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel))
    hrt hext

theorem session_structure_encode_raw_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr sessionStructureEncodeRawAtom.id)
    (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (sessionStructureEncodeRawSpec block selfPtr vecPtr bufPtr dq sd cap bs) :=
  hsym ▸ session_structure_encode_raw_ctx_ok m block selfPtr vecPtr bufPtr dq sd cap bs
    hpl hcodecs hsess hrt hext

end LibsignalBinary.Proofs.Protocol.SessionEncode4
