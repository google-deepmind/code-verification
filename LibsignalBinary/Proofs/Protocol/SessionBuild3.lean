/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild1 -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5SessionRemoteIkDecomp
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `SessionState::remote_identity_key` (`Protocol.SessionBuild3`, `P066`)

Proves `0-sorry` `AbiCallOk` contracts via ProofLib V5 (`ProtoV5SessionRemoteIkDecomp`) for
[LibsignalBinary](../../../README.md):
- `session_state_remote_ik_exact_atom_ok` / `session_state_remote_ik_exact_sym_ok`: unconditional
  `56`-byte hardware envelope (`Result<Option<IdentityKey>, InvalidSessionError>`).
- `session_state_remote_ik_atom_ok` / `session_state_remote_ik_sym_ok`: `DefsSpecsHkdf.sessionStateRemoteIkSpec`
  (`rfl`-identical to `Cli.ExtDepsProtocol2.sessionStateRemoteIkSpec`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CodeAtomLoaded emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full sepExists_intro sepExists_elim
  sepConj_assoc emp_sepConj sepConj_mono sepConj_mono_right bupd_intro
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalProtocolError)
open GeneratedLean.VDec.ProtoV5SessionRemoteIkDecomp (
  protoSessionRemoteIk_cc protoSessionRemoteIk_ccTable protoSessionRemoteIk_hints
  protoSessionRemoteIk_l2 protoSessionRemoteIk_lowerSoundWith
)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx ProtocolSessionCoreCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord isSpeCopyTag RustVecU8Own PublicKeyAt IdentityKeyAt ProtoSessionData
  SessionStructureOwn VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  decodeIdentityKey RemoteIkResultOwn sessionRemoteIkAtom sessionStateRemoteIkSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  publicKeyTryFromSym CurvePubKeyResultOwn publicKeyDeserializeSpec public_key_try_from_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  sessionStateRemoteIkSym dropGlueSpeAtom dropGlueSpeCopySpec deser_cases vec_slice_borrow
  drop_glue_spe_copy_le27_atom_ok
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_310AtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtomId
)

/-! ## 1. Exact Envelope Spec & `P066` `SessionState::remote_identity_key` (`0x265ae8`, `101i`) -/

/-- Exact `56`-byte hardware envelope of `SessionState::remote_identity_key`
(`Result<Option<IdentityKey>, InvalidSessionError>`). -/
@[expose] def RemoteIkExactResultOwn (pl : LinkPlacement)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (Option IdentityKey)) : SepProp :=
  match res with
  | .ok none =>
    ∃ₛ pad54 : List (BitVec 8), ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad54.length = 54⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗ ptsToU8 (sretPtr + 1#64) dq 0#8 ∗ ptsTo (sretPtr + 2#64) dq pad54
  | .ok (some ik) =>
    ∃ₛ pad22 : List (BitVec 8), ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad22.length = 22⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗ ptsToU8 (sretPtr + 1#64) dq 1#8 ∗
      IdentityKeyAt (sretPtr + 2#64) dq ik ∗ ptsTo (sretPtr + 0x22#64) dq pad22
  | .error _ =>
    ∃ₛ pad7 tail32 : List (BitVec 8),
      ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail32.length = 32⌝ ∗
      ptsToU8 sretPtr dq 1#8 ∗ ptsTo (sretPtr + 1#64) dq pad7 ∗
      ptsToU64 (sretPtr + 8#64) dq (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) ∗
      ptsToU64 (sretPtr + 16#64) dq 27#64 ∗ ptsTo (sretPtr + 24#64) dq tail32

@[expose] def sessionStateRemoteIkExactSpec (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 56 ≤ 2 ^ 64 ∧
      sd.remoteIdentityPublic.length < 2 ^ 63⌝ ∗
    ptsToUninit sretPtr 56 ∗ SessionStructureOwn block selfPtr dq sd
  post := fun _ _ =>
    let res : Except SignalProtocolError (Option IdentityKey) :=
      if sd.remoteIdentityPublic.isEmpty then .ok none
      else (decodeIdentityKey sd.remoteIdentityPublic).map some
    RemoteIkExactResultOwn pl sretPtr .full res ∗
    SessionStructureOwn block selfPtr dq sd

#derive_abi_frames sessionStateRemoteIkExactSpec

/-! ## 2. ProofLib V5 Callee Adapters & Layout Helpers -/

private abbrev pkTryFromV4Pre (dq : Dfrac) (bs : List (BitVec 8)) (sretPtr : BitVec 64) : List (BitVec 64) → SepProp
  | [slicePtr, lenW] =>
    ⌜lenW = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 63 ∧
      sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 40 ∗ ptsTo slicePtr dq bs
  | _ => ⌜False⌝

private abbrev pkTryFromV4Post (dq : Dfrac) (bs : List (BitVec 8)) (sretPtr : BitVec 64) : List (BitVec 64) → SepProp
  | [slicePtr, _] => ptsTo slicePtr dq bs ∗ CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs)
  | _ => ⌜False⌝

private abbrev dropGlueV4Pre : List (BitVec 64) → SepProp
  | [selfPtr] =>
    ∃ₛ tag : Nat, ∃ₛ payload40 : List (BitVec 8),
      ⌜selfPtr.toNat + 48 ≤ 2 ^ 64 ∧ tag ≤ 27 ∧ isSpeCopyTag tag = true ∧ payload40.length = 40⌝ ∗
      ptsToU64 selfPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (selfPtr + 8#64) .full payload40
  | _ => ⌜False⌝

private abbrev dropGlueV4Post : List (BitVec 64) → List (BitVec 64) → SepProp
  | [selfPtr], _ => ptsToUninit selfPtr 48
  | _, _ => ⌜False⌝

private def pkTryFromPolySpec (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec :=
  ⟨0, fun rb => pkTryFromV4Pre dq bs rb.x8 [rb.x0, rb.x1], fun rb _ => pkTryFromV4Post dq bs rb.x8 [rb.x0, rb.x1]⟩

private def dropGlueSpeCopyPolySpec : AbiSpec :=
  ⟨32, fun rb => dropGlueV4Pre [rb.x0], fun rb _ => dropGlueV4Post [rb.x0] []⟩

private theorem pk_try_from_poly_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.symAddr publicKeyTryFromSym) ctx (pkTryFromPolySpec dq bs) := fun rb cap hsp hcap => by
  have h := public_key_try_from_sym_ok (onExit := onExit) rb.x8 rb.x0 dq bs hpl hcore hlog hlog_align hlog_bnd rb cap hsp hcap
  dsimp only [pkTryFromPolySpec, pkTryFromV4Pre, pkTryFromV4Post, publicKeyDeserializeSpec] at h ⊢
  simp only [true_and] at h
  exact Reaches.mono_pre (by sep_perm) h

private theorem drop_glue_spe_copy_poly_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) :
    AbiCallOk onExit (pl.atomAddr dropGlueSpeAtom.id) ctx dropGlueSpeCopyPolySpec := by
  intro rb cap hsp hcap
  dsimp only [dropGlueSpeCopyPolySpec, dropGlueV4Pre, dropGlueV4Post]
  simp only [AtomSep.sepExists_sepConj_right]
  refine Reaches.exists_left fun tag => Reaches.exists_left fun payload40 => ?_
  have h := drop_glue_spe_copy_le27_atom_ok (onExit := onExit) rb.x0 tag payload40 hdrop rb cap hsp hcap
  dsimp only [dropGlueSpeCopySpec] at h
  simp only [true_and, AtomSep.sepExists_sepConj_right] at h
  exact h

private theorem ab_layout_rel {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout protoSessionRemoteIk_hints.frameSize protoSessionRemoteIk_hints.chunks ab) :
    ab 0 + 136#64 = ab 1 := by
  rcases hab with ⟨sp0, _, rfl⟩
  have h0 : frameChunksAb sp0 protoSessionRemoteIk_hints.frameSize protoSessionRemoteIk_hints.chunks 0 = sp0 + (-144#64) := rfl
  have h1 : frameChunksAb sp0 protoSessionRemoteIk_hints.frameSize protoSessionRemoteIk_hints.chunks 1 = sp0 + (-8#64) := rfl
  rw [h0, h1]; bv_omega

private theorem hid310 :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_310AtomId = lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id := by
  decide +kernel

private theorem hdrop_id :
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtomId =
      dropGlueSpeAtom.id := by
  decide +kernel

private def remoteIkPre (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (sr : BitVec 64) : List (BitVec 64) → SepProp
  | [x0] =>
    ⌜sr = sretPtr ∧ x0 = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 56 ≤ 2 ^ 64 ∧
      sd.remoteIdentityPublic.length < 2 ^ 63⌝ ∗
    ptsToUninit sretPtr 56 ∗ SessionStructureOwn block selfPtr dq sd
  | _ => ⌜False⌝

private def remoteIkPost (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : SepProp :=
  RemoteIkExactResultOwn pl sretPtr .full
    (if sd.remoteIdentityPublic.isEmpty then .ok none else (decodeIdentityKey sd.remoteIdentityPublic).map some) ∗
  SessionStructureOwn block selfPtr dq sd

private theorem ptsToU16_zero_eq (addr : BitVec 64) :
    ptsTo addr .full (Val.encodeLE .w16 (.int .w16 0#16)) =
      (ptsToU8 addr .full 0#8 ∗ ptsToU8 (addr + 1#64) .full 0#8) := by
  rw [show Val.encodeLE .w16 (.int .w16 0#16) = [0#8] ++ [0#8] by decide +kernel, ptsTo_append (by simp)]; rfl

private theorem wpOps_load_mat {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {LHS R : SepProp} (addr : BitVec 64) (len : Nat) (hPull : LHS ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit (.load w addrVar :: rest) env k) :
    LHS ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit (.load w addrVar :: rest) env k :=
  Entails.trans hPull
    ((instElimUninitWpOpsLoad (progArch arm64V4Arch .erased P ext cfg onExit) ext cfg ab onExit w addrVar rest env k).elim_uninit addr len R hk)

private theorem ptsTo_merge_at {a : BitVec 64} {bs1 bs2 : List (BitVec 8)} {k n : Nat}
    (hn : bs1.length = n) (hsz : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsTo (a + BitVec.ofNat 64 k) .full bs1 ∗ ptsTo (a + BitVec.ofNat 64 (k + n)) .full bs2 =
      ptsTo (a + BitVec.ofNat 64 k) .full (bs1 ++ bs2) := by
  have haddr : a + BitVec.ofNat 64 (k + n) = (a + BitVec.ofNat 64 k) + BitVec.ofNat 64 bs1.length := by
    rw [hn, BitVec.add_assoc]; congr 1; exact BitVec.ofNat_add k n
  rw [haddr, ← ptsTo_append hsz]

private theorem ptsTo_join_drop {a : BitVec 64} {xs : List (BitVec 8)} {k m : Nat}
    (hk : k + m ≤ xs.length) (hlen : xs.length ≤ 2 ^ 64) :
    ptsTo (a + BitVec.ofNat 64 k) .full ((xs.drop k).take m) ∗
    ptsTo (a + BitVec.ofNat 64 (k + m)) .full (xs.drop (k + m)) =
      ptsTo (a + BitVec.ofNat 64 k) .full (xs.drop k) := by
  have hm := ptsTo_merge_at (a := a) (bs1 := (xs.drop k).take m) (bs2 := xs.drop (k + m))
    (k := k) (n := m) (by simp; omega) (by simp; omega)
  have heq : (xs.drop k).take m ++ xs.drop (k + m) = xs.drop k := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [hm, heq]

private theorem slice_eq_of_get? {b target : List (BitVec 8)} {a m : Nat}
    (ht : target.length = m) (h : ∀ i, i < m → b[a + i]? = target[i]?) :
    (b.drop a).take m = target := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < m
  · rw [List.getElem?_take_of_lt hi, List.getElem?_drop, h i hi]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

private theorem slice_eq_pk (pk : List (BitVec 8)) {b : List (BitVec 8)} {a p m : Nat} (hpk : p + m ≤ pk.length)
    (h : ∀ i, i < m → b[a + i]? = pk[p + i]?) :
    (b.drop a).take m = (pk.drop p).take m := by
  refine slice_eq_of_get? (by simp; omega) fun i hi => ?_
  rw [h i hi, List.getElem?_take_of_lt hi, List.getElem?_drop]

private theorem patch_get?_out {bs w : List (BitVec 8)} {off m i : Nat}
    (hm : w.length = m := by simp [*]) (hB : off + m ≤ bs.length := by omega)
    (ho : i < off ∨ off + m ≤ i := by omega) :
    (bs.take off ++ w ++ bs.drop (off + m))[i]? = bs[i]? := by
  rcases ho with h1 | h2
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h1]
  · rw [List.getElem?_append_right (by simp [hm]; omega), List.length_append,
      List.length_take_of_le (by omega), hm, List.getElem?_drop,
      show off + m + (i - (off + m)) = i by omega]

private theorem patch_get?_in {bs w : List (BitVec 8)} {off m i : Nat}
    (hm : w.length = m := by simp [*]) (hB : off + m ≤ bs.length := by omega)
    (h1 : off ≤ i := by omega) (h2 : i < off + m := by omega) :
    (bs.take off ++ w ++ bs.drop (off + m))[i]? = w[i - off]? := by
  rw [List.getElem?_append_left (by simp [hm]; omega),
    List.getElem?_append_right (by simp; omega), List.length_take_of_le (by omega)]

private theorem get_out {b' bs w : List (BitVec 8)} {off m i : Nat}
    (heq : bs.take off ++ w ++ bs.drop (off + m) = b')
    (hm : w.length = m := by simp [*]) (hB : off + m ≤ bs.length := by omega)
    (ho : i < off ∨ off + m ≤ i := by omega) : b'[i]? = bs[i]? := by
  rw [← heq]; exact patch_get?_out hm hB ho

private theorem get_in {b' bs w : List (BitVec 8)} {off m i : Nat}
    (heq : bs.take off ++ w ++ bs.drop (off + m) = b')
    (hm : w.length = m := by simp [*]) (hB : off + m ≤ bs.length := by omega)
    (h1 : off ≤ i := by omega) (h2 : i < off + m := by omega) : b'[i]? = w[i - off]? := by
  rw [← heq]; exact patch_get?_in hm hB h1 h2

private theorem remote_ik_err_blk11 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {P : MidProg} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (sretPtr x8v x10v : BitVec 64) (err : SignalProtocolError) (tag : Nat) (F : SepProp)
    (hP1 : P.fns 1 = none) (hDrop : ext.calls 1 2 (mkV4GprSpec 2 1 1 dropGlueV4Pre dropGlueV4Post))
    (hSym2 : ext.symAddr 2 = pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id)
    (hsret56 : sretPtr.toNat + 56 ≤ 2 ^ 64) (hab0 : (ab 0).toNat + 112 ≤ 2 ^ 64)
    (hab1 : (ab 1).toNat + 8 ≤ 2 ^ 64) (htag : tag ≤ 27 ∧ isSpeCopyTag tag = true) :
    (ptsToUninit (ab 0) 112 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 56 ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } protoSessionRemoteIk_l2 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic protoSessionRemoteIk_l2.allocas ab ∗
          matchGprList 0 rets fun _ => RemoteIkExactResultOwn pl sretPtr .full (.error err) ∗ F))
        tailPost (fun o _ => onExit o) 11
        [Val.int .w64 x8v, Val.int .w64 sretPtr, Val.int .w64 (ab 0 + 112#64),
         Val.int .w64 (speTagBaseWord + BitVec.ofNat 64 tag), Val.int .w64 x10v] := by
  prog_enter
  prog_alloca_split (ab 0) into [48, 8, 56]
  prog_alloca_split sretPtr into [1, 7, 8, 8, 32]
  prog_steps_block
  refine wpOps_load_mat (ab 0) 48 (by sep_frame; exact Entails.rfl) fun a48 ha48 => ?_
  refine wpOps_load_mat (ab 0 + 56#64) 56 (by sep_frame; exact Entails.rfl) fun a56 ha56 => ?_
  refine wpOps_load_mat (sretPtr + 1#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hpad7 => ?_
  refine wpOps_load_mat (sretPtr + 24#64) 32 (by sep_frame; exact Entails.rfl) fun tail32 htail32 => ?_
  have hw8 : (Val.encodeLE .w64 (.int .w64 (x8v ||| x10v &&& 255#64))).length = 8 := by simp [Val.encodeLE_length, MemW.bytes]
  have hm1 := ptsTo_merge_at (a := ab 0) (bs1 := a48) (bs2 := Val.encodeLE .w64 (.int .w64 (x8v ||| x10v &&& 255#64))) (k := 0) (n := 48) ha48 (by omega)
  have hm2 := ptsTo_merge_at (a := ab 0) (bs1 := a48 ++ Val.encodeLE .w64 (.int .w64 (x8v ||| x10v &&& 255#64))) (bs2 := a56) (k := 0) (n := 56) (by simp [ha48, hw8]) (by simp [ha48, hw8, ha56])
  simp only [BitVec.add_zero, Nat.zero_add] at hm1 hm2
  refine Entails.trans (by sep_rw [Entails.of_eq hm1]; sep_rw [Entails.of_eq hm2]; exact Entails.rfl) ?_
  have hb0_len : (a48 ++ Val.encodeLE .w64 (.int .w64 (x8v ||| x10v &&& 255#64)) ++ a56).length = 112 := by simp [ha48, hw8, ha56]
  generalize a48 ++ Val.encodeLE .w64 (.int .w64 (x8v ||| x10v &&& 255#64)) ++ a56 = b0 at hb0_len ⊢
  prog_steps_block
  generalize hb1 : b0.take 64 ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag) ++ b0.drop (64 + 8) = b1
  have hb1_len : b1.length = 112 := by rw [← hb1]; simp [hb0_len]
  prog_steps_block
  generalize hb2 : b1.take 72 ++ leBytes64 (x8v ||| x10v &&& 255#64) ++ b1.drop (72 + 8) = b2
  have hb2_len : b2.length = 112 := by rw [← hb2]; simp [hb1_len]
  prog_steps_block
  have hdec8 : (Val.encodeLE .w64 (Val.decodeLE .w64 ((b0.drop 55).take 8))).length = 8 := by simp [Val.encodeLE_length, MemW.bytes]
  generalize hb3 : b2.take 79 ++ Val.encodeLE .w64 (Val.decodeLE .w64 ((b0.drop 55).take 8)) ++ b2.drop (79 + 8) = b3
  have hb3_len : b3.length = 112 := by rw [← hb3]; simp [hb2_len, hdec8]
  have ht3 : (b3.drop 64).take 8 = leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag) :=
    slice_eq_of_get? (by simp) fun i hi => by rw [get_out hb3, get_out hb2, get_in hb1]; congr 1; omega
  have hsplit3 : ptsTo (ab 0) .full b3 ⊢
      (ptsToU64 (ab 0 + 64#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
       ptsTo ((ab 0 + 64#64) + 8#64) .full (b3.drop 72) ∗ ptsTo (ab 0) .full (b3.take 64)) := by
    have h1 := AtomSep.ptsTo_split_at (addr := ab 0) (dq := .full) (bs := b3) (n := 64) (by omega) (by omega)
    have h2 := AtomSep.ptsTo_split_at (addr := ab 0 + 64#64) (dq := .full) (bs := b3.drop 64) (n := 8) (by simp [hb3_len]) (by simp [hb3_len])
    simp only [ht3, List.drop_drop] at h2; rw [h1, h2]; sep_perm
  refine Entails.trans (by sep_rw [hsplit3]; exact Entails.rfl) ?_
  prog_ext_call! hDrop => r0
  · exact ⟨by bv_omega, htag.1, htag.2, by simp [hb3_len]⟩
  prog_steps_block
  have hSym2' : (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr ext 2 =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id := hSym2
  rw [hSym2']
  have htake64 : (b3.take 64).length = 64 := by simp [hb3_len]
  prog_reclaim
  dsimp only [matchGprList, RemoteIkExactResultOwn]; sep_frame
  refine Entails.trans ?_ (sepExists_intro (fun p7 => ∃ₛ t32, _) pad7)
  refine Entails.trans ?_ (sepExists_intro _ tail32)
  rw [pure_eq_emp ⟨hsret56, hpad7, htail32⟩, emp_sepConj]; dsimp only [ptsToU8, ptsToU64, Val.encodeLE]; sep_perm

private theorem remote_ik_ok_some_blk6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {P : MidProg} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (sretPtr : BitVec 64) (pk : PublicKey) (pad7 : List (BitVec 8)) (F : SepProp)
    (hpad7 : pad7.length = 7) (habRel : ab 0 + 136#64 = ab 1) (hsret56 : sretPtr.toNat + 56 ≤ 2 ^ 64)
    (hab0 : (ab 0).toNat + 112 ≤ 2 ^ 64) (hab1 : (ab 1).toNat + 8 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 64 ∗ ptsToU8 (ab 0 + 64#64) .full 0#8 ∗
     ptsTo (ab 0 + 65#64) .full pk.bytes.toList ∗ ptsTo (ab 0 + 97#64) .full pad7 ∗
     ptsToUninit (ab 0 + 104#64) 8 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 56 ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } protoSessionRemoteIk_l2 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic protoSessionRemoteIk_l2.allocas ab ∗
          matchGprList 0 rets fun _ => RemoteIkExactResultOwn pl sretPtr .full (.ok (some ⟨pk⟩)) ∗ F))
        tailPost (fun o _ => onExit o) 6 [Val.int .w64 sretPtr, Val.int .w64 (ab 0 + 112#64)] := by
  have hpkLen : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  prog_enter
  prog_alloca_split (ab 1) into [4, 2, 2]
  prog_alloca_split sretPtr into [9, 8, 8, 8, 1, 22]
  prog_pure_n 2
  refine wpOps_load_mat (ab 0) 64 (by sep_frame; exact Entails.rfl) fun init64 hinit64 => ?_
  refine wpOps_load_mat (ab 0 + 104#64) 8 (by sep_frame; exact Entails.rfl) fun tail8 htail8 => ?_
  refine wpOps_load_mat sretPtr 9 (by sep_frame; exact Entails.rfl) fun out9 hout9 => ?_
  refine wpOps_load_mat (sretPtr + 34#64) 22 (by sep_frame; exact Entails.rfl) fun pad22 hpad22 => ?_
  have hm0 := ptsTo_merge_at (a := ab 0) (bs1 := init64) (bs2 := [0#8]) (k := 0) (n := 64) hinit64 (by simp [hinit64])
  have hm1 := ptsTo_merge_at (a := ab 0) (bs1 := init64 ++ [0#8]) (bs2 := pk.bytes.toList) (k := 0) (n := 65) (by simp [hinit64]) (by simp [hinit64, hpkLen])
  have hm2 := ptsTo_merge_at (a := ab 0) (bs1 := init64 ++ [0#8] ++ pk.bytes.toList) (bs2 := pad7) (k := 0) (n := 97) (by simp [hinit64, hpkLen]) (by simp [hinit64, hpkLen, hpad7])
  have hm3 := ptsTo_merge_at (a := ab 0) (bs1 := init64 ++ [0#8] ++ pk.bytes.toList ++ pad7) (bs2 := tail8) (k := 0) (n := 104) (by simp [hinit64, hpkLen, hpad7]) (by simp [hinit64, hpkLen, hpad7, htail8])
  simp only [BitVec.add_zero, Nat.zero_add] at hm0 hm1 hm2 hm3
  dsimp only [ptsToU8]
  refine Entails.trans (by sep_rw [Entails.of_eq hm0]; sep_rw [Entails.of_eq hm1]; sep_rw [Entails.of_eq hm2]; sep_rw [Entails.of_eq hm3]; exact Entails.rfl) ?_
  have hb0_len : (init64 ++ [0#8] ++ pk.bytes.toList ++ pad7 ++ tail8).length = 112 := by simp [hinit64, hpkLen, hpad7, htail8]
  have hb0_pk : ∀ a, 65 ≤ a → a < 97 → (init64 ++ [0#8] ++ pk.bytes.toList ++ pad7 ++ tail8)[a]? = pk.bytes.toList[a - 65]? := by
    intro a ha1 ha2
    rw [List.getElem?_append_left (by simp [hinit64, hpkLen, hpad7]; omega),
      List.getElem?_append_left (by simp [hinit64, hpkLen]; omega),
      List.getElem?_append_right (by simp [hinit64]; omega)]; simp [hinit64]
  generalize init64 ++ [0#8] ++ pk.bytes.toList ++ pad7 ++ tail8 = b0 at hb0_len hb0_pk ⊢
  have h136 : ptsToUninit (ab 1) 4 = ptsToUninit (ab 0 + 136#64) 4 := by rw [habRel]
  have h140 : ptsToUninit (ab 1 + 4#64) 2 = ptsToUninit (ab 0 + 140#64) 2 := by rw [show ab 0 + 140#64 = ab 1 + 4#64 by rw [← habRel]; bv_omega]
  refine Entails.trans (by sep_rw [Entails.of_eq h136]; sep_rw [Entails.of_eq h140]; exact Entails.rfl) ?_
  -- Steps 1-9: shuffle pk into scratch slots of ab 0
  prog_steps_block
  rw [Val.encodeLE_decodeLE .w32 (by simp [MemW.bytes, hb0_len]),
    show (b0.drop 65).take 4 = pk.bytes.toList.take 4 by simpa using slice_eq_pk pk.bytes.toList (p := 0) (by omega) fun i hi => by rw [hb0_pk (65 + i) (by omega) (by omega)]; congr 1; omega]
  generalize hb1 : b0.take 48 ++ pk.bytes.toList.take 4 ++ b0.drop (48 + 4) = b1
  have hb1_len : b1.length = 112 := by rw [← hb1]; simp [hb0_len, hpkLen]
  prog_steps_block
  rw [Val.encodeLE_decodeLE .w32 (by simp [MemW.bytes, hb0_len]),
    slice_eq_pk pk.bytes.toList (p := 3) (by omega) fun i hi => by rw [hb0_pk (68 + i) (by omega) (by omega)]; congr 1; omega]
  generalize hb2 : b1.take 51 ++ (pk.bytes.toList.drop 3).take 4 ++ b1.drop (51 + 4) = b2
  have hb2_len : b2.length = 112 := by rw [← hb2]; simp [hb1_len, hpkLen]
  prog_steps_block
  rw [Val.encodeLE_decodeLE .w64 (by simp [MemW.bytes, hb2_len]),
    slice_eq_pk pk.bytes.toList (p := 23) (by omega) fun i hi => by rw [get_out hb2, get_out hb1, hb0_pk (88 + i) (by omega) (by omega)]; congr 1; omega]
  generalize hb3 : b2.take 32 ++ (pk.bytes.toList.drop 23).take 8 ++ b2.drop (32 + 8) = b3
  have hb3_len : b3.length = 112 := by rw [← hb3]; simp [hb2_len, hpkLen]
  prog_steps_block
  rw [Val.encodeLE_decodeLE .w16 (by simp [MemW.bytes, hb1_len]),
    slice_eq_pk pk.bytes.toList (p := 13) (by omega) fun i hi => by rw [get_out hb1, hb0_pk (78 + i) (by omega) (by omega)]; congr 1; omega]
  generalize hb4 : b3.take 61 ++ (pk.bytes.toList.drop 13).take 2 ++ b3.drop (61 + 2) = b4
  have hb4_len : b4.length = 112 := by rw [← hb4]; simp [hb3_len, hpkLen]
  prog_steps_block
  rw [Val.encodeLE_decodeLE .w16 (by simp [MemW.bytes, hb0_len]),
    slice_eq_pk pk.bytes.toList (p := 7) (by omega) fun i hi => by rw [hb0_pk (72 + i) (by omega) (by omega)]; congr 1; omega]
  generalize hb5 : b4.take 55 ++ (pk.bytes.toList.drop 7).take 2 ++ b4.drop (55 + 2) = b5
  have hb5_len : b5.length = 112 := by rw [← hb5]; simp [hb4_len, hpkLen]
  prog_steps_block
  rw [Val.encodeLE_decodeLE .w32 (by simp [MemW.bytes, hb4_len]),
    slice_eq_pk pk.bytes.toList (p := 3) (by omega) fun i hi => by
      rw [get_out hb4, get_out hb3, get_in hb2, List.getElem?_take_of_lt (by omega), List.getElem?_drop]; congr 1; omega]
  generalize hb6 : b5.take 11 ++ (pk.bytes.toList.drop 3).take 4 ++ b5.drop (11 + 4) = b6
  have hb6_len : b6.length = 112 := by rw [← hb6]; simp [hb5_len, hpkLen]
  prog_steps_block
  rw [Val.encodeLE_decodeLE .w32 (by simp [MemW.bytes, hb3_len]),
    show (b3.drop 48).take 4 = pk.bytes.toList.take 4 by
      simpa using slice_eq_pk pk.bytes.toList (p := 0) (by omega) fun i hi => by
        rw [get_out hb3]; by_cases h : i < 3
        · rw [get_out hb2, get_in hb1, List.getElem?_take_of_lt (by omega)]; congr 1; omega
        · rw [get_in hb2, List.getElem?_take_of_lt (by omega), List.getElem?_drop]; congr 1; omega]
  generalize hb7 : b6.take 8 ++ pk.bytes.toList.take 4 ++ b6.drop (8 + 4) = b7
  have hb7_len : b7.length = 112 := by rw [← hb7]; simp [hb6_len, hpkLen]
  prog_steps_block
  rw [show b0[96] = pk.bytes.toList[31] by
    have h := hb0_pk 96 (by omega) (by omega); rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h; exact Option.some.inj h]
  generalize hb8 : b7.take 24 ++ [pk.bytes.toList[31]] ++ b7.drop (24 + 1) = b8
  have hb8_len : b8.length = 112 := by rw [← hb8]; simp [hb7_len]
  prog_steps_block
  rw [Val.encodeLE_decodeLE .w64 (by simp [MemW.bytes, hb7_len]),
    slice_eq_pk pk.bytes.toList (p := 23) (by omega) fun i hi => by
      rw [get_out hb7, get_out hb6, get_out hb5, get_out hb4, get_in hb3, List.getElem?_take_of_lt (by omega), List.getElem?_drop]; congr 1; omega]
  generalize hb9 : b8.take 16 ++ (pk.bytes.toList.drop 23).take 8 ++ b8.drop (16 + 8) = b9
  have hb9_len : b9.length = 112 := by rw [← hb9]; simp [hb8_len, hpkLen]
  -- Steps 10-12: populate sretPtr and return
  prog_steps_block
  rw [show List.take 0 out9 ++ leBytes16 256#16 ++ List.drop (0 + 2) out9 = [0#8, 1#8] ++ out9.drop 2 by
    rw [List.take_zero, List.nil_append, show leBytes16 256#16 = [0#8, 1#8] by decide +kernel]]
  generalize ho1 : [0#8, 1#8] ++ out9.drop 2 = o1
  have ho1_len : o1.length = 9 := by rw [← ho1]; simp [hout9]
  prog_steps_block
  rw [Val.encodeLE_decodeLE .w32 (bs := (b9.drop 8).take 4) (by simp [MemW.bytes, hb9_len]),
    show (b9.drop 8).take 4 = pk.bytes.toList.take 4 by
      simpa using slice_eq_pk pk.bytes.toList (p := 0) (by omega) fun i hi => by
        rw [get_out hb9, get_out hb8, get_in hb7, List.getElem?_take_of_lt (by omega)]; congr 1; omega,
    slice_eq_pk pk.bytes.toList (p := 9) (by omega) fun i hi => by rw [hb0_pk (74 + i) (by omega) (by omega)]; congr 1; omega,
    Val.encodeLE_decodeLE .w32 (bs := (pk.bytes.toList.drop 9).take 4) (by simp [MemW.bytes, hpkLen])]
  generalize ho2 : o1.take 2 ++ pk.bytes.toList.take 4 ++ o1.drop (2 + 4) = o2
  have ho2_len : o2.length = 9 := by rw [← ho2]; simp [ho1_len, hpkLen]
  generalize hb10 : b9.take 57 ++ (pk.bytes.toList.drop 9).take 4 ++ b9.drop (57 + 4) = b10
  have hb10_len : b10.length = 112 := by rw [← hb10]; simp [hb9_len, hpkLen]
  prog_steps_block
  rw [Val.encodeLE_decodeLE .w32 (bs := (b9.drop 11).take 4) (by simp [MemW.bytes, hb9_len]),
    Val.encodeLE_decodeLE .w64 (bs := (b9.drop 80).take 8) (by simp [MemW.bytes, hb9_len]),
    Val.encodeLE_decodeLE .w64 (bs := (b10.drop 55).take 8) (by simp [MemW.bytes, hb10_len]),
    Val.encodeLE_decodeLE .w64 (bs := (b10.drop 16).take 8) (by simp [MemW.bytes, hb10_len]),
    slice_eq_pk pk.bytes.toList (b := b9) (a := 11) (p := 3) (m := 4) (by omega) fun i hi => by
      rw [get_out hb9, get_out hb8]; by_cases h : i = 0
      · subst h; rw [get_in hb7, List.getElem?_take_of_lt (by omega)]
      · rw [get_out hb7, get_in hb6, List.getElem?_take_of_lt (by omega), List.getElem?_drop]; congr 1; omega,
    slice_eq_pk pk.bytes.toList (b := b9) (a := 80) (p := 15) (m := 8) (by omega) fun i hi => by
      rw [get_out hb9, get_out hb8, get_out hb7, get_out hb6, get_out hb5, get_out hb4, get_out hb3, get_out hb2, get_out hb1,
        hb0_pk (80 + i) (by omega) (by omega)]; congr 1; omega,
    slice_eq_pk pk.bytes.toList (b := b10) (a := 55) (p := 7) (m := 8) (by omega) fun i hi => by
      by_cases h1 : i < 2
      · rw [get_out hb10, get_out hb9, get_out hb8, get_out hb7, get_out hb6, get_in hb5, List.getElem?_take_of_lt (by omega), List.getElem?_drop]; congr 1; omega
      · by_cases h2 : i < 6
        · rw [get_in hb10, List.getElem?_take_of_lt (by omega), List.getElem?_drop]; congr 1; omega
        · rw [get_out hb10, get_out hb9, get_out hb8, get_out hb7, get_out hb6, get_out hb5, get_in hb4, List.getElem?_take_of_lt (by omega), List.getElem?_drop]; congr 1; omega,
    slice_eq_pk pk.bytes.toList (b := b10) (a := 16) (p := 23) (m := 8) (by omega) fun i hi => by
      rw [get_out hb10, get_in hb9, List.getElem?_take_of_lt (by omega), List.getElem?_drop]; congr 1; omega,
    show b10[24] = pk.bytes.toList[31] by
      have h : b10[24]? = some pk.bytes.toList[31] := by rw [get_out hb10, get_out hb9, get_in hb8]; rfl
      rw [List.getElem?_eq_getElem (by omega)] at h; exact Option.some.inj h]
  have ho3_eq : o2.take 5 ++ (pk.bytes.toList.drop 3).take 4 ++ o2.drop (5 + 4) = [0#8, 1#8] ++ pk.bytes.toList.take 7 := by
    apply List.ext_getElem?; intro i; by_cases h1 : i < 2
    · rw [patch_get?_out, get_out ho2, ← ho1, List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    · by_cases h2 : i < 5
      · rw [patch_get?_out, get_in ho2, List.getElem?_append_right (by simp; omega), List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]; rfl
      · by_cases h3 : i < 9
        · rw [patch_get?_in, List.getElem?_append_right (by simp; omega), List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by simp; omega), List.getElem?_drop]; congr 1; simp; omega
        · rw [List.getElem?_eq_none (by simp [ho2_len, hpkLen]; omega), List.getElem?_eq_none (by simp [hpkLen]; omega)]
  rw [ho3_eq, habRel, show ab 0 + 140#64 = ab 1 + 4#64 by rw [← habRel]; bv_omega]
  have hb11_len : (b10.take 40 ++ [pk.bytes.toList[31]] ++ b10.drop (40 + 1)).length = 112 := by simp [hb10_len]
  have hlen4 : ((pk.bytes.toList.drop 9).take 4).length = 4 := by simp [hpkLen]
  have hlen2 : ((pk.bytes.toList.drop 13).take 2).length = 2 := by simp [hpkLen]
  prog_reclaim
  dsimp only [matchGprList, RemoteIkExactResultOwn, IdentityKeyAt, PublicKeyAt]; sep_frame
  refine Entails.trans ?_ (sepExists_intro _ pad22)
  rw [pure_eq_emp ⟨hsret56, hpad22⟩, emp_sepConj]
  have hsplit0 : ptsTo sretPtr .full ([0#8, 1#8] ++ pk.bytes.toList.take 7) =
      (ptsToU8 sretPtr .full 0#8 ∗ ptsToU8 (sretPtr + 1#64) .full 1#8 ∗ ptsTo (sretPtr + 2#64) .full (pk.bytes.toList.take 7)) := by
    rw [ptsTo_append (by simp [hpkLen]), show ([0#8, 1#8] : List (BitVec 8)) = [0#8] ++ [1#8] from rfl, ptsTo_append (by simp)]
    dsimp only [ptsToU8]; simp [sepConj_assoc]
  have h31 : Val.encodeLE .w8 (.int .w8 pk.bytes.toList[31]) = pk.bytes.toList.drop 31 := by
    dsimp only [Val.encodeLE]; apply List.ext_getElem (by simp [hpkLen]); intro i hi _; simp at hi; subst hi; simp
  have hj1 := ptsTo_join_drop (a := sretPtr + 2#64) (xs := pk.bytes.toList) (k := 23) (m := 8) (by omega) (by omega)
  have hj2 := ptsTo_join_drop (a := sretPtr + 2#64) (xs := pk.bytes.toList) (k := 15) (m := 8) (by omega) (by omega)
  have hj3 := ptsTo_join_drop (a := sretPtr + 2#64) (xs := pk.bytes.toList) (k := 7) (m := 8) (by omega) (by omega)
  have hj4 := ptsTo_join_drop (a := sretPtr + 2#64) (xs := pk.bytes.toList) (k := 0) (m := 7) (by omega) (by omega)
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, List.drop_zero] at hj1 hj2 hj3 hj4
  rw [h31]
  refine Entails.trans (by sep_rw [Entails.of_eq hsplit0]; sep_rw [Entails.of_eq hj1]; sep_rw [Entails.of_eq hj2]; sep_rw [Entails.of_eq hj3]; sep_rw [Entails.of_eq hj4]; exact Entails.rfl) ?_
  sep_cancel; bv_omega

private theorem blk11_absorbs : blockAbsorbsBupd protoSessionRemoteIk_l2 2 11 false = true := by decide +kernel
private theorem allocas_eq :
    protoSessionRemoteIk_l2.allocas = [{ size := 112, align := 16 }, { size := 8, align := 8 }] := by decide +kernel

private theorem ptsToU64_small_split (a : BitVec 64) {b : BitVec 8} {w : BitVec 64}
    (hw : leBytes64 w = b :: [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) :
    ptsToU64 a .full w = (ptsToU8 a .full b ∗ ptsTo (a + 1#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
  dsimp only [ptsToU64, ptsToU8]
  rw [hw, show b :: [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] = [b] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] from rfl,
    ptsTo_append (by simp)]; rfl

private theorem demote_ab0_err {a off : BitVec 64} {pad7 b3 b4 : List (BitVec 8)} {k : Nat}
    (hp : pad7.length = 7) (h3 : b3.length = k) (h4 : b4.length = 32 - k) (hk : k ≤ 32)
    (hoff : off = BitVec.ofNat 64 (72 + k) := by decide +kernel) :
    ptsToUninit a 64 ∗ ptsToU8 (a + 64#64) .full 1#8 ∗ ptsTo (a + 65#64) .full pad7 ∗
    ptsTo (a + 72#64) .full b3 ∗ ptsTo (a + off) .full b4 ∗
    ptsToUninit (a + 104#64) 8 ⊢ |==> ptsToUninit a 112 := by
  subst hoff
  have hm1 := ptsTo_merge_at (a := a) (bs1 := [1#8]) (bs2 := pad7) (k := 64) (n := 1) rfl (by simp [hp])
  have hm2 := ptsTo_merge_at (a := a) (bs1 := [1#8] ++ pad7) (bs2 := b3) (k := 64) (n := 8) (by simp [hp]) (by simp [hp, h3]; omega)
  have hm3 := ptsTo_merge_at (a := a) (bs1 := [1#8] ++ pad7 ++ b3) (bs2 := b4) (k := 64) (n := 8 + k) (by simp [hp, h3]; omega) (by simp [hp, h3, h4]; omega)
  simp only [Nat.reduceAdd, show 64 + (8 + k) = 72 + k by omega] at hm1 hm2 hm3
  have h40 : ptsTo (a + 64#64) .full ([1#8] ++ pad7 ++ b3 ++ b4) ⊢ |==> ptsToUninit (a + 64#64) 40 := by
    have hlen : ([1#8] ++ pad7 ++ b3 ++ b4).length = 40 := by simp [hp, h3, h4]; omega
    rw [← hlen]; exact ptsTo_uninit_of_full _ _
  dsimp only [ptsToU8]
  refine Entails.trans (Q := ptsToUninit a 64 ∗ ptsTo (a + 64#64) .full ([1#8] ++ pad7 ++ b3 ++ b4) ∗ ptsToUninit (a + 104#64) 8)
    (by sep_rw [Entails.of_eq hm1]; sep_rw [Entails.of_eq hm2]; sep_rw [Entails.of_eq hm3]; sep_perm) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono h40 Entails.rfl))
    (Entails.trans (sepConj_mono Entails.rfl (AtomSep.bupd_frame_r _ _))
      (Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)))
  rw [ptsToUninit_add (addr := a) (m := 64) (n := 48) (by decide +kernel),
      ptsToUninit_add (addr := a + 64#64) (m := 40) (n := 8) (by decide +kernel)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem finish_err_blk11 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {P : MidProg} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {sretPtr x8v x10v : BitVec 64} {err : SignalProtocolError} {tag : Nat} {F Pre PreAb0 : SepProp}
    (hP1 : P.fns 1 = none) (hDrop : ext.calls 1 2 (mkV4GprSpec 2 1 1 dropGlueV4Pre dropGlueV4Post))
    (hSym2 : ext.symAddr 2 = pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id)
    (hsret56 : sretPtr.toNat + 56 ≤ 2 ^ 64) (hab0 : (ab 0).toNat + 112 ≤ 2 ^ 64) (hab1 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (htag : tag ≤ 27 ∧ isSpeCopyTag tag = true)
    (hDemote : PreAb0 ⊢ |==> ptsToUninit (ab 0) 112)
    (hPerm : Pre ⊢ PreAb0 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 56 ∗ F) :
    Pre ⊢ wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } protoSessionRemoteIk_l2 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic protoSessionRemoteIk_l2.allocas ab ∗
          matchGprList 0 rets fun _ => RemoteIkExactResultOwn pl sretPtr .full (.error err) ∗ F))
        tailPost (fun o _ => onExit o) 11
        [Val.int .w64 x8v, Val.int .w64 sretPtr, Val.int .w64 (ab 0 + 112#64),
         Val.int .w64 (speTagBaseWord + BitVec.ofNat 64 tag), Val.int .w64 x10v] :=
  Entails.trans hPerm (Entails.trans (sepConj_mono hDemote Entails.rfl)
    (Entails.trans (AtomSep.bupd_frame_r _ _)
      (Entails.trans (AtomSep.bupd_mono (remote_ik_err_blk11 sretPtr x8v x10v err tag F hP1 hDrop hSym2 hsret56 hab0 hab1 htag))
        (wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch) (fun h => by cases h) blk11_absorbs))))

private theorem elim_sepExists2_left {α β : Sort _} {Φ : α → β → SepProp} {R Q : SepProp}
    (h : ∀ x y, Φ x y ∗ R ⊢ Q) : (∃ₛ x y, Φ x y) ∗ R ⊢ Q :=
  Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _))
    (sepExists_elim fun x => Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim (h x)))

private theorem midAllocaRes_unpack (ab : AllocaId → BitVec 64) :
    midAllocaRes arm64V4Arch.logic protoSessionRemoteIk_l2.allocas ab ⊢
      ⌜(ab 0).toNat + 112 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 112 ∗ ptsToUninit (ab 1) 8 := by
  rw [allocas_eq]
  change (⌜(ab 0).toNat + 112 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 112 ∗ ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 1) 8 ∗ emp) ⊢ _
  refine AtomSep.pure_sepConj_elim_left fun h0 =>
    Entails.trans (Q := ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 112 ∗ ptsToUninit (ab 1) 8)
      (by sep_perm) (AtomSep.pure_sepConj_elim_left fun h1 => ?_)
  rw [pure_eq_emp ⟨h0, h1⟩, emp_sepConj]; exact Entails.rfl

theorem session_state_remote_ik_exact_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionRemoteIkAtom.id) ctx
      (sessionStateRemoteIkExactSpec pl block sretPtr selfPtr dq sd stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionRemoteIkAtom pl := Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded sessionRemoteIkAtom pl := Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  let cTryFrom : Arm64ExtCallee onExit ctx protoSessionRemoteIk_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOkSret 0 1 2 (pl.symAddr publicKeyTryFromSym)
      (pkTryFromV4Pre dq sd.remoteIdentityPublic) (pkTryFromV4Post dq sd.remoteIdentityPublic)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (pk_try_from_poly_ok dq sd.remoteIdentityPublic hpl hcore hlog hlog_align hlog_bnd) (by decide +kernel)
  let cDropGlue : Arm64ExtCallee onExit ctx protoSessionRemoteIk_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 1 2 1 1 (pl.atomAddr dropGlueSpeAtom.id)
      dropGlueV4Pre dropGlueV4Post (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (drop_glue_spe_copy_poly_ok hdrop) (by decide +kernel)
  let callees : List (Arm64ExtCallee onExit ctx protoSessionRemoteIk_ccTable .sysv) := [cTryFrom, cDropGlue]
  let extraSymAddr : SymId → BitVec 64 := fun _ => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id
  let abPred := FrameChunksAbLayout protoSessionRemoteIk_hints.frameSize protoSessionRemoteIk_hints.chunks
  have hLinked : Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 3 0 protoSessionRemoteIk_l2 abPred)
      (Arm64ExtCallee.envCtxOf 3 (pl.atomAddr sessionRemoteIkAtom.id) callees extraSymAddr)
      (Arm64ExtCallee.stackOf 3 176 callees) .sysv :=
    arm64ProgLinked_midFn_ext (cc := protoSessionRemoteIk_cc) (by decide +kernel)
      (by dsimp only [callees, cTryFrom, cDropGlue, List.map, Arm64ExtCallee.ofAbiCallOkSret, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
      (by dsimp only [callees, cTryFrom, cDropGlue, List.map, Arm64ExtCallee.ofAbiCallOkSret, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
      fun envCtx hSym _ _ hEnvCalls =>
        protoSessionRemoteIk_lowerSoundWith onExit pl ctx envCtx 32
          (fun d => Arm64ExtCallee.stackOf 3 176 callees d.sym) hcode hven
          (by intro d hd; simp only [protoSessionRemoteIk_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl <;>
                (dsimp only [callees, cTryFrom, cDropGlue, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOkSret,
                  Arm64ExtCallee.ofAbiCallOk, pkTryFromPolySpec, dropGlueSpeCopyPolySpec, List.foldr]; simp))
          (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
            intro d hd; simp only [protoSessionRemoteIk_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl
            · exact ⟨rfl, rfl, by simp only [LinkPlacement.resolveTarget_sym_zero, callees, cTryFrom, cDropGlue,
                Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOkSret, Arm64ExtCallee.ofAbiCallOk, List.foldr, publicKeyTryFromSym]; rfl⟩
            · exact ⟨rfl, rfl, by simp only [LinkPlacement.resolveTarget_atom_zero, callees, cTryFrom, cDropGlue,
                Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOkSret, Arm64ExtCallee.ofAbiCallOk, List.foldr, hdrop_id]; rfl⟩))
          (by intro d hd; simp only [protoSessionRemoteIk_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
              subst hd; rw [hSym]
              simp only [LinkPlacement.resolveTarget_atom_zero, callees, cTryFrom, cDropGlue, extraSymAddr,
                Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOkSret, Arm64ExtCallee.ofAbiCallOk, List.foldr, hid310]; rfl)
  have hRes := abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 3) (ccId := 0)
    (cc := protoSessionRemoteIk_cc) (nArgs := 1)
    (abiSpec := sessionStateRemoteIkExactSpec pl block sretPtr selfPtr dq sd stackNeed)
    hLinked (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide +kernel)
    (by dsimp only [sessionStateRemoteIkExactSpec, callees, cTryFrom, cDropGlue, Arm64ExtCallee.stackOf,
          Arm64ExtCallee.ofAbiCallOkSret, Arm64ExtCallee.ofAbiCallOk, List.foldr]; exact hsn)
    (remoteIkPre block sretPtr selfPtr dq sd) (fun _ _ => remoteIkPost pl block sretPtr selfPtr dq sd)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun sr xs _ => by
      match xs with
      | [x0] =>
        dsimp only [remoteIkPre, remoteIkPost, List.map]
        refine Entails.trans (Q := ⌜sr = sretPtr ∧ x0 = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧
            sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ sd.remoteIdentityPublic.length < 2 ^ 63⌝ ∗
            ptsToUninit sretPtr 56 ∗ SessionStructureOwn block selfPtr dq sd) (by sep_cancel) ?_
        refine AtomSep.pure_sepConj_elim_left fun ⟨hsr, hx0, _, hsret56, hlen63⟩ => ?_
        rw [hsr, hx0]
        refine Entails.trans (Q := ⌜selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ _)
          (by dsimp only [SessionStructureOwn]; sep_frame; exact Entails.rfl)
          (AtomSep.pure_sepConj_elim_left fun hself344 => ?_)
        refine Entails.trans (Q := (∃ₛ capR bufR, _) ∗ _)
          (by conv in (RustVecU8Own block (selfPtr + 0x18#64) dq sd.remoteIdentityPublic) => dsimp only [RustVecU8Own]
              sep_frame; exact Entails.rfl)
          (elim_sepExists2_left fun capR bufR => ?_)
        rw [sepConj_assoc]
        refine AtomSep.pure_sepConj_elim_left fun ⟨hh24, hleR, hc63R, hneR, hbndR⟩ => ?_
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        obtain ⟨hbuf_eq, hslice_bnd⟩ := vec_slice_borrow (block := block) (dq := dq) hleR hbndR
        refine Entails.trans (by sep_rw [Entails.of_eq hbuf_eq]; exact Entails.rfl) ?_
        have hv : (ptsToU64 (selfPtr + 24#64) dq (BitVec.ofNat 64 capR) ∗ ptsToU64 (selfPtr + 32#64) dq bufR ∗
            ptsToU64 (selfPtr + 40#64) dq (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
            ptsTo bufR dq sd.remoteIdentityPublic ∗
            (if capR = 0 then emp else if dq = .full then
               ptsToUninit (bufR + BitVec.ofNat 64 sd.remoteIdentityPublic.length) (capR - sd.remoteIdentityPublic.length) ∗
               block bufR capR else emp)) ⊢ RustVecU8Own block (selfPtr + 0x18#64) dq sd.remoteIdentityPublic := by
          dsimp only [RustVecU8Own]
          refine Entails.trans ?_ (sepExists_intro _ capR); refine Entails.trans ?_ (sepExists_intro _ bufR)
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          rw [hbuf_eq, pure_eq_emp ⟨hh24, hleR, hc63R, hneR, hbndR⟩, emp_sepConj]; sep_perm
        by_cases hlen0 : sd.remoteIdentityPublic.length = 0
        · -- Empty `sd.remoteIdentityPublic` -> `.ok none`
          simp only [List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero hlen0), ↓reduceIte]
          rw [ptsToUninit_add (addr := sretPtr) (m := 2) (n := 54) (by decide +kernel)]
          prog_materialize (sretPtr + 2#64); intro pad54 hpad54
          prog_inline; intro ab hab
          refine Entails.trans (sepConj_mono Entails.rfl (midAllocaRes_unpack ab)) ?_
          rw [AtomSep.sepConj_comm, sepConj_assoc]
          refine AtomSep.pure_sepConj_elim_left fun ⟨hab0_bnd, hab1_bnd⟩ => ?_
          prog_steps_block; prog_branch_true; prog_steps_block; prog_reclaim
          dsimp only [matchGprList, RemoteIkExactResultOwn, SessionStructureOwn]
          rw [pure_eq_emp hself344, emp_sepConj]; sep_rw [hv]; sep_frame
          refine Entails.trans ?_ (sepExists_intro _ pad54)
          rw [ptsToU16_zero_eq, pure_eq_emp ⟨hsret56, hpad54⟩, emp_sepConj]; sep_perm
        · -- Non-empty `sd.remoteIdentityPublic`
          simp only [show sd.remoteIdentityPublic.isEmpty = false by cases h : sd.remoteIdentityPublic <;> simp_all, Bool.false_eq_true, ↓reduceIte]
          prog_inline; intro ab hab
          have habRel : ab 0 + 136#64 = ab 1 := ab_layout_rel hab
          refine Entails.trans (sepConj_mono Entails.rfl (midAllocaRes_unpack ab)) ?_
          rw [AtomSep.sepConj_comm, sepConj_assoc]
          refine AtomSep.pure_sepConj_elim_left fun ⟨hab0_bnd, hab1_bnd⟩ => ?_
          prog_steps_block; prog_branch_false; prog_alloca_split (ab 0) into [64, 40, 8]; prog_steps_block
          prog_ext_call! => _
          · exact ⟨rfl, hlen63, by bv_omega, hslice_bnd⟩
          refine Entails.trans (Q := CurvePubKeyResultOwn (ab 0 + 64#64) .full (PublicKey.deserialize sd.remoteIdentityPublic) ∗
              SessionStructureOwn block selfPtr dq sd ∗ ptsToUninit (ab 0) 64 ∗
              ptsToUninit (ab 0 + 104#64) 8 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 56)
            (by dsimp only [SessionStructureOwn]; rw [pure_eq_emp hself344, emp_sepConj]; sep_rw [hv]; sep_perm) ?_
          have hP1 : (Arm64ExtCallee.progOf 3 0 protoSessionRemoteIk_l2 abPred).fns 1 = none := rfl
          have hDrop : (Arm64ExtCallee.envCtxOf 3 (pl.atomAddr sessionRemoteIkAtom.id) callees extraSymAddr).calls
              1 2 (mkV4GprSpec 2 1 1 dropGlueV4Pre dropGlueV4Post) :=
            ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
          have hSym2 : (Arm64ExtCallee.envCtxOf 3 (pl.atomAddr sessionRemoteIkAtom.id) callees extraSymAddr).symAddr 2 =
              pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id := by rw [Arm64ExtCallee.envCtxOf_symAddr]; rfl
          rcases deser_cases sd.remoteIdentityPublic with ⟨pk, hdes⟩ | hdes | ⟨t, hdes⟩ | ⟨n, hdes⟩
          · -- `.ok pk` -> `.ok (some ⟨pk⟩)`
            rw [show (decodeIdentityKey sd.remoteIdentityPublic).map some = .ok (some ⟨pk⟩) by simp [decodeIdentityKey, hdes]; rfl, hdes]
            dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
            refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim fun pad7 => ?_)
            rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨_, hpad7⟩ => ?_
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
            exact Entails.trans (by sep_cancel)
              (remote_ik_ok_some_blk6 sretPtr pk pad7 (SessionStructureOwn block selfPtr dq sd) hpad7 habRel hsret56 hab0_bnd hab1_bnd)
          · -- `.error .noKeyTypeIdentifier` (`tag = 7`)
            rw [show (decodeIdentityKey sd.remoteIdentityPublic).map some = .error .noKeyTypeIdentifier by simp [decodeIdentityKey, hdes]; rfl, hdes]
            dsimp only [CurvePubKeyResultOwn]; refine elim_sepExists2_left fun pad7 tail24 => ?_
            rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨_, hpad7, htail24⟩ => ?_
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            have h72 : ptsToU64 (ab 0 + 72#64) .full 0#64 = (ptsToU8 (ab 0 + 72#64) .full 0#8 ∗ ptsTo (ab 0 + 73#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
              simpa [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU64_small_split (ab 0 + 72#64) (b := 0#8) (w := 0#64) (by decide +kernel)
            refine Entails.trans (by sep_rw [Entails.of_eq h72]; exact Entails.rfl) ?_
            prog_steps_block; prog_steps_block; prog_steps_block; prog_steps_block
            rw [show (9223372036854775815#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 7 by decide +kernel]
            rename_i v10 hv10; cases v10 with
            | int w x10v =>
              cases hv10
              exact finish_err_blk11 hP1 hDrop hSym2 hsret56 hab0_bnd hab1_bnd ⟨by decide +kernel, by decide +kernel⟩
                (demote_ab0_err (off := 80#64) (k := 8) (b3 := leBytes64 0#64) hpad7 rfl htail24 (by decide +kernel))
                (by sep_rw [Entails.of_eq h72.symm]; dsimp only [ptsToU64]; sep_perm)
            | _ => cases hv10
          · -- `.error (.badKeyType t)` (`tag = 8`)
            rw [show (decodeIdentityKey sd.remoteIdentityPublic).map some = .error (.badKeyType t) by simp [decodeIdentityKey, hdes]; rfl, hdes]
            dsimp only [CurvePubKeyResultOwn]; refine elim_sepExists2_left fun pad7 tail30 => ?_
            rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨_, hpad7, htail30⟩ => ?_
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            have h89 : ptsTo (ab 0 + 72#64) .full [1#8, t] = (ptsToU8 (ab 0 + 72#64) .full 1#8 ∗ ptsToU8 (ab 0 + 73#64) .full t) := by
              change ptsTo _ .full ([1#8] ++ [t]) = _; rw [ptsTo_append (by simp)]; simp [BitVec.add_assoc, BitVec.reduceAdd]; rfl
            refine Entails.trans (by sep_rw [Entails.of_eq h89]; exact Entails.rfl) ?_
            prog_steps_block; prog_steps_block; prog_steps_block; prog_steps_block
            rw [show (9223372036854775816#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 8 by decide +kernel]
            exact finish_err_blk11 hP1 hDrop hSym2 hsret56 hab0_bnd hab1_bnd ⟨by decide +kernel, by decide +kernel⟩
              (demote_ab0_err (off := 74#64) (k := 2) (b3 := [1#8, t]) hpad7 rfl htail30 (by decide +kernel))
              (by sep_rw [Entails.of_eq h89.symm]; sep_perm)
          · -- `.error (.badKeyLength n)` (`tag = 9`)
            rw [show (decodeIdentityKey sd.remoteIdentityPublic).map some = .error (.badKeyLength n) by simp [decodeIdentityKey, hdes]; rfl, hdes]
            dsimp only [CurvePubKeyResultOwn]; refine elim_sepExists2_left fun pad7 tail16 => ?_
            rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨_, hpad7, htail16⟩ => ?_
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            have h72 : ptsToU64 (ab 0 + 72#64) .full 2#64 = (ptsToU8 (ab 0 + 72#64) .full 2#8 ∗ ptsTo (ab 0 + 73#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
              simpa [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU64_small_split (ab 0 + 72#64) (b := 2#8) (w := 2#64) (by decide +kernel)
            refine Entails.trans (by sep_rw [Entails.of_eq h72]; exact Entails.rfl) ?_
            prog_steps_block; prog_steps_block; prog_steps_block; prog_steps_block
            rw [show (9223372036854775817#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 9 by decide +kernel]
            have hm24 := ptsTo_merge_at (a := ab 0) (bs1 := leBytes64 (BitVec.ofNat 64 n)) (bs2 := tail16) (k := 80) (n := 8) rfl (by simp [htail16])
            simp only [Nat.reduceAdd] at hm24
            exact finish_err_blk11 hP1 hDrop hSym2 hsret56 hab0_bnd hab1_bnd ⟨by decide +kernel, by decide +kernel⟩
              (demote_ab0_err (off := 80#64) (k := 8) (b3 := leBytes64 2#64) (b4 := leBytes64 (BitVec.ofNat 64 n) ++ tail16) hpad7 rfl (by simp [htail16]) (by decide +kernel))
              (by sep_rw [Entails.of_eq h72.symm]; dsimp only [ptsToU64]; sep_rw [Entails.of_eq hm24]; sep_perm))
    rfl (by omega)
  rw [Arm64ExtCallee.envCtxOf_symAddr] at hRes; exact hRes

theorem session_state_remote_ik_exact_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hsn : 176 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
      (sessionStateRemoteIkExactSpec pl block sretPtr selfPtr dq sd stackNeed) := by
  rw [show pl.symAddr sessionStateRemoteIkSym = _ from hpl.sym_09]
  exact session_state_remote_ik_exact_atom_ok block sretPtr selfPtr dq sd stackNeed
    hpl hcore hsess hdrop hlog hsn hlog_align hlog_bnd

theorem session_state_remote_ik_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hok : sd.remoteIdentityPublic.isEmpty = true ∨ ∃ ik, decodeIdentityKey sd.remoteIdentityPublic = .ok ik)
    (hsretAl : sretPtr.toNat % 8 = 0) (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionRemoteIkAtom.id) ctx
      (sessionStateRemoteIkSpec block sretPtr selfPtr dq sd stackNeed) := by
  have hex := session_state_remote_ik_exact_atom_ok (onExit := onExit) block sretPtr selfPtr dq sd stackNeed
    hpl hcore hsess hdrop hlog hsn hlog_align hlog_bnd
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hex rb cap hsp hcap))
  · dsimp only [sessionStateRemoteIkSpec, sessionStateRemoteIkExactSpec]
    sep_cancel; rcases ‹_ ∧ _› with ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, hsretAl, h3, h4⟩
  · intro pc'; dsimp only [sessionStateRemoteIkSpec, sessionStateRemoteIkExactSpec]
    rcases hok with hemp | ⟨ik, hik⟩
    · simp only [hemp, ↓reduceIte]; dsimp only [RemoteIkExactResultOwn, RemoteIkResultOwn]; exact Entails.rfl
    · cases hemp : sd.remoteIdentityPublic.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, hik, Except.map]
        dsimp only [RemoteIkExactResultOwn, RemoteIkResultOwn]; exact Entails.rfl
      · simp only [↓reduceIte]; dsimp only [RemoteIkExactResultOwn, RemoteIkResultOwn]; exact Entails.rfl

theorem session_state_remote_ik_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hok : sd.remoteIdentityPublic.isEmpty = true ∨ ∃ ik, decodeIdentityKey sd.remoteIdentityPublic = .ok ik)
    (hsretAl : sretPtr.toNat % 8 = 0) (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
      (sessionStateRemoteIkSpec block sretPtr selfPtr dq sd stackNeed) := by
  rw [show pl.symAddr sessionStateRemoteIkSym = _ from hpl.sym_09]
  exact session_state_remote_ik_atom_ok block sretPtr selfPtr dq sd stackNeed
    hok hsretAl hpl hcore hsess hdrop hlog hsn hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.SessionBuild3
