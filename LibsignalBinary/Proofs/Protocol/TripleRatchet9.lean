/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild1 -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5OutgoingTripleRatchetFromSessDecomp
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionBuild3
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.TripleRatchetV1Common
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `OutgoingTripleRatchet::from_session_state` ProofLib V5 Proof (`Protocol.TripleRatchet9`, `P118`)

Verifies `P118` (`OutgoingTripleRatchet::from_session_state`) on its decompiled ProofLib V5
`MidProg` certificate (`GeneratedLean.VDec.ProtoV5OutgoingTripleRatchetFromSessDecomp`),
exposing `otr_from_session_state_of_exact_remote_ik_atom_ok`, `otr_from_session_state_atom_ok`,
`otr_from_session_state_sym_ok`, and `otr_from_session_state_of_remote_ik_spec_sym_ok` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet9

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Entails Dfrac emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit sepExists_intro emp_sepConj sepConj_emp sepConj_mono_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Common (clampScalarBytes)
open CryptoGames.LibsignalSession (PublicKey InvalidSessionReason SignalProtocolError)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym ProtocolPlacementCore ProtocolCoreCtx ProtocolAllocDropCtx ProtocolSessionCoreCtx ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord isSpeCopyTag RustVecU8Own VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainOwn OptProtoChainOwn VecProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData SessionStructureOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt ChainKeyAt OutgoingTripleRatchetOwn OutgoingTripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey sessionStateRemoteIkSpec)
open LibsignalBinary.Proofs.Protocol.CoreCurve (curveKeyPairDecode CurvePubKeyResultOwn publicKeyDeserializeSpec public_key_deserialize_sym_ok public_key_try_from_sym_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp pack_rustVecU8Src)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (sessionStateRemoteIkSym dropGlueSpeCopySpec drop_glue_spe_copy_le27_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild3 (session_state_remote_ik_exact_sym_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (otrFromSessionStateAtom otrFromSessionStateSym)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (protoSenderChainDecode protoChainKeyDecode protoSessionVersion protoRemoteIkDecode RemoteIkExactResultOwn sessionStateRemoteIkExactSpec otrExtract otrSessionAfter otrFromPhysNeed otrFromSlotsNeed otrFromStackNeed otrFromSessionStateSpec cst16_off120_extract cst16_off120_le128 pack_otr_err20)
open LibsignalBinary.Proofs.Protocol.TripleRatchetV1Common (b7 w16 w32 w64 ab0_off_bound_of PqVecOk PqTail abiCallOk_absorb_pers remote_ik_spec_lift_exact)
open LibsignalBinary.Generated.Protocol (cst16_off120Atom cst16_off120AtomId cst32_off60AtomId lanon_c518ed943afc4d1f65a73b0e5cb56628_4AtomId lanon_c518ed943afc4d1f65a73b0e5cb56628_146AtomId lanon_c518ed943afc4d1f65a73b0e5cb56628_256AtomId lanon_c518ed943afc4d1f65a73b0e5cb56628_308AtomId lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_311AtomId lanon_c518ed943afc4d1f65a73b0e5cb56628_312AtomId lanon_c518ed943afc4d1f65a73b0e5cb56628_316AtomId rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtomId)
open ProofLib.V4 (Val AllocaId SymId CallConvId BlockId V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch FrameChunksAbLayout readCallConvArgs)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidFn MidProg midAllocaRes wpProgCall)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_noTpidr abiCallOk_seam_fnSpecAt mkV4SretSpec v4SpecExact)
open GeneratedLean.VDec.ProtoV5OutgoingTripleRatchetFromSessDecomp (outgoingTripleRatchetFromSess_cc outgoingTripleRatchetFromSess_ccEntries outgoingTripleRatchetFromSess_ccTable outgoingTripleRatchetFromSess_hints outgoingTripleRatchetFromSess_l2 outgoingTripleRatchetFromSess_lowerSoundWith)

/-! ## 1. V5 `MidProg`, External Callee Environment, & Framing Helpers -/

private abbrev otrSymId : SymId := 14

private def otrSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey11deserialize"
  | 1 => pl.atomAddr cst32_off60AtomId | 2 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_4AtomId
  | 3 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_256AtomId | 4 => pl.atomAddr cst16_off120AtomId
  | 5 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_316AtomId | 6 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_311AtomId
  | 7 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_312AtomId | 8 => pl.symAddr "_RNvXs4_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"
  | 9 => pl.symAddr "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" | 10 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_146AtomId
  | 11 => pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtomId | 12 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_308AtomId
  | 13 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" | 14 => pl.atomAddr otrFromSessionStateAtom.id | _ => 0#64

private def deserV4Spec (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4SretSpec 1 2 (fun s xs => ⌜s = sretPtr ∧ xs = [slicePtr, BitVec.ofNat 64 bs.length] ∧ bs.length < 2 ^ 63 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 40 ∗ ptsTo slicePtr dqSlice bs)
    (fun _ _ => CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs) ∗ ptsTo slicePtr dqSlice bs)
private def remIkV4Spec {pl : LinkPlacement} (block : BitVec 64 → Nat → SepProp) (remSret statePtr : BitVec 64) (sdAfter : ProtoSessionData) : V4CallSpec SepProp :=
  mkV4SretSpec 2 1 (fun s xs => ⌜s = remSret ∧ xs = [statePtr] ∧ remSret.toNat % 8 = 0 ∧ remSret.toNat + 56 ≤ 2 ^ 64 ∧ sdAfter.remoteIdentityPublic.length < 2 ^ 63⌝ ∗ ptsToUninit remSret 56 ∗ SessionStructureOwn block statePtr .full sdAfter)
    (fun _ _ => RemoteIkExactResultOwn pl remSret .full (protoRemoteIkDecode sdAfter.remoteIdentityPublic) ∗ SessionStructureOwn block statePtr .full sdAfter)
private def dropSpeV4Spec (selfPtr : BitVec 64) (tag : Nat) (payload40 : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 3 1 1 (fun xs => ⌜xs = [selfPtr] ∧ selfPtr.toNat + 48 ≤ 2 ^ 64 ∧ tag ≤ 27 ∧ isSpeCopyTag tag = true ∧ payload40.length = 40⌝ ∗ ptsToU64 selfPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (selfPtr + 8#64) .full payload40) (fun _ _ => ptsToUninit selfPtr 48)
private def deallocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 4 3 0 (fun xs => ⌜xs = [ptr, BitVec.ofNat 64 req, 1#64] ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa) (fun _ _ => m.Heap pa sa)

private def otrCalls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) : SymId → CallConvId → V4CallSpec SepProp → Prop
  | 0, 1, spec | 8, 1, spec => ∃ sretPtr slicePtr dqSlice bs, spec = deserV4Spec sretPtr slicePtr dqSlice bs
  | 9, 2, spec => ∃ remSret, spec = remIkV4Spec (pl := pl) m.Block remSret statePtr (otrSessionAfter sd)
  | 11, 3, spec => ∃ selfPtr tag payload40, spec = dropSpeV4Spec selfPtr tag payload40
  | 13, 4, spec => ∃ ptr req pa sa, spec = deallocV4Spec m ptr req pa sa | _, _, _ => False

private def otrExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) : Arm64EnvCtx :=
  { symAddr := otrSymAddr pl, calls := otrCalls m statePtr sd, callsInd := fun _ _ _ => False, callConvs := outgoingTripleRatchetFromSess_ccTable }
private def otrStackOf (mcs : Nat) (s : SymId) : Nat := if s == 14 then 384 + mcs else mcs
private abbrev OtrAbPred : (AllocaId → BitVec 64) → Prop := FrameChunksAbLayout outgoingTripleRatchetFromSess_hints.frameSize outgoingTripleRatchetFromSess_hints.chunks
private def otrMidFn : MidFn := { fn := outgoingTripleRatchetFromSess_l2, cc := 0, abPred := OtrAbPred }
private def otrProg : MidProg := MidProg.add MidProg.empty otrSymId otrMidFn
private abbrev cst120 (pl : LinkPlacement) : SepProp := ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes

private theorem otrExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) (mcs : Nat) (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ remSret, AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (otrSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hmcs_free : m.freeStackNeed ≤ mcs) (hmcs_176 : 176 ≤ mcs) : Arm64ExtSound onExit ctx (otrExt m statePtr sd) (otrStackOf mcs) .sysv := by
  have hDeser : ∀ {pc sig sn} (_ : ProofLib.Arm64.V4.callConvToCallSig? (ProofLib.Arm64.V4.aapcs64Sret 2) sn .sysv = some sig)
      (s p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (_ : AbiCallOk onExit pc ctx (publicKeyDeserializeSpec s p dq bs)),
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit pc (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (deserV4Spec s p dq bs)) := by
    intro pc sig sn hSig s p dq bs hOk
    refine abiCallOk_seam_fnSpecAt hSig (by simp [publicKeyDeserializeSpec]) (fun rb => ?_) (fun rb rb' => ?_) hOk
    · dsimp [deserV4Spec, mkV4SretSpec, readCallConvArgs, ProofLib.Arm64.V4.aapcs64Sret, ProofLib.Arm64.V4.aapcs64CallConv, publicKeyDeserializeSpec]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hSret, hXs, hLen, hB1, hB2⟩ => ?_
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at hXs
      injection hXs with hX0 hT; injection hT with hX1 _; rw [pure_eq_emp ⟨hSret, hX0, hX1, hLen, hB1, hB2⟩, emp_sepConj]; sep_perm
    · change (ptsTo p dq bs ∗ CurvePubKeyResultOwn s .full (PublicKey.deserialize bs)) ⊢ (CurvePubKeyResultOwn s .full (PublicKey.deserialize bs) ∗ ptsTo p dq bs); sep_perm
  intro sym ccId cc sig spec hCall hCc hSig; dsimp [otrExt, otrCalls] at hCall; split at hCall
  · rcases hCall with ⟨s, p, dq, bs, rfl⟩; simp [otrExt, outgoingTripleRatchetFromSess_ccTable, outgoingTripleRatchetFromSess_ccEntries] at hCc; subst hCc
    exact hDeser hSig s p dq bs (public_key_deserialize_sym_ok s p dq bs hpl hcore hlog hlog_align hlog_bnd)
  · rcases hCall with ⟨s, p, dq, bs, rfl⟩; simp [otrExt, outgoingTripleRatchetFromSess_ccTable, outgoingTripleRatchetFromSess_ccEntries] at hCc; subst hCc
    exact hDeser hSig s p dq bs (public_key_try_from_sym_ok s p dq bs hpl hcore hlog hlog_align hlog_bnd)
  · rcases hCall with ⟨remSret, rfl⟩; simp [otrExt, outgoingTripleRatchetFromSess_ccTable, outgoingTripleRatchetFromSess_ccEntries] at hCc; subst hCc
    refine abiCallOk_seam_fnSpecAt hSig (by simp [sessionStateRemoteIkExactSpec, otrStackOf]; omega) (fun rb => ?_) (fun rb rb' => ?_) (hRemoteIk remSret)
    · dsimp [remIkV4Spec, mkV4SretSpec, readCallConvArgs, ProofLib.Arm64.V4.aapcs64Sret, ProofLib.Arm64.V4.aapcs64CallConv, sessionStateRemoteIkExactSpec]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hS, hXs, hA, hB, hL⟩ => ?_
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append] at hXs; injection hXs with hX0 _; rw [pure_eq_emp ⟨hS, hX0, hA, hB, hL⟩, emp_sepConj]; sep_perm
    · change _ ⊢ (RemoteIkExactResultOwn pl remSret .full _ ∗ SessionStructureOwn m.Block statePtr .full _); dsimp only [sessionStateRemoteIkExactSpec]; sep_perm
  · rcases hCall with ⟨selfPtr, tag, payload40, rfl⟩; simp [otrExt, outgoingTripleRatchetFromSess_ccTable, outgoingTripleRatchetFromSess_ccEntries] at hCc; subst hCc
    refine abiCallOk_seam_fnSpecAt hSig (by simp [dropGlueSpeCopySpec, otrStackOf]; omega) (fun rb => ?_) (fun rb rb' => Entails.rfl) (drop_glue_spe_copy_le27_atom_ok selfPtr tag payload40 hdrop)
    dsimp [dropSpeV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, readCallConvArgs, ProofLib.Arm64.V4.aapcs64CallConv, dropGlueSpeCopySpec]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hXs, hB, hT, hC, hL⟩ => ?_; injection hXs with hX0 _; rw [pure_eq_emp ⟨hX0, hB, hT, hC, hL⟩, emp_sepConj]; sep_perm
  · rcases hCall with ⟨ptr, req, pa, sa, rfl⟩; simp [otrExt, outgoingTripleRatchetFromSess_ccTable, outgoingTripleRatchetFromSess_ccEntries] at hCc; subst hCc
    refine abiCallOk_seam_fnSpecAt hSig (by simp [freeBlockNoRefundSpec, otrStackOf]; omega) (fun rb => ?_) (fun rb rb' => Entails.rfl) (dealloc_no_refund_in_runtime_ctx m ptr req pa sa hpl hrt hm)
    dsimp [deallocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, readCallConvArgs, ProofLib.Arm64.V4.aapcs64CallConv, freeBlockNoRefundSpec]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hXs, hNe⟩ => ?_; injection hXs with hX0 _; rw [pure_eq_emp ⟨hX0, hNe⟩, emp_sepConj]; sep_perm
  · exact False.elim hCall

private theorem otrProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) (mcs : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hExt : Arm64ExtSound onExit ctx (otrExt m statePtr sd) (otrStackOf mcs) .sysv) : Arm64ProgLinked onExit ctx otrProg (otrExt m statePtr sd) (otrStackOf mcs) .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ _ hCalls => ?_
  have hven : ctx ⊢ AtomVeneersLoaded otrFromSessionStateAtom pl := Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers otrFromSessionStateAtom.id off))
  refine outgoingTripleRatchetFromSess_lowerSoundWith onExit pl ctx envCtx mcs (fun _ => mcs) hcode hven (fun _ _ => Nat.le_refl mcs) ?_ ?_ ?_
  · intro _ calleeCc sig spec hMem hCc hSig hCall; simp only [outgoingTripleRatchetFromSess_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl <;> (refine ⟨rfl, ?_⟩; have hFn := hCalls _ _ calleeCc sig spec hCc (by simpa [otrStackOf] using hSig) hCall; convert hFn using 2; simp [otrExt, otrSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget])
  · intro _ hMem; simp only [outgoingTripleRatchetFromSess_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hSym, otrExt, otrSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget]
  · intro _ hMem; simp only [outgoingTripleRatchetFromSess_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; rcases hMem with rfl; simp [hSym, otrExt, otrSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget]

private theorem ab0_232_align8 {ab : AllocaId → BitVec 64} (hab : OtrAbPred ab) (hbnd : (ab 0).toNat + 288 ≤ 2 ^ 64) : (ab 0 + 232#64).toNat % 8 = 0 := by
  rcases hab with ⟨entrySp, hMod16, _, rfl⟩
  have h0 : ProofLib.Arm64.V4.frameChunksAb entrySp outgoingTripleRatchetFromSess_hints.frameSize outgoingTripleRatchetFromSess_hints.chunks 0 = entrySp + (-384#64) := rfl
  rw [h0] at hbnd ⊢; bv_omega

private def OtrSessCore (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗ RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗ VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗ OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗ OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗ ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId
private def OtrSessRestNoLoc (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp := ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗ OtrSessCore block ptr sd
private def OtrSessRest (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp := RustVecU8Own block ptr .full sd.localIdentityPublic ∗ OtrSessRestNoLoc block ptr sd
private def OtrSessNoPrev (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block ptr .full sd.localIdentityPublic ∗ RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗ OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗ ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗ OtrSessCore block ptr sd
private theorem session_otr_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢ ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗ OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗ ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗ OtrSessRest block ptr sd := by
  dsimp only [SessionStructureOwn, OtrSessRest, OtrSessRestNoLoc, OtrSessCore]; sep_perm
private theorem session_otr_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) (pq' : List (BitVec 8)) (hsd344 : ptr.toNat + 344 ≤ 2 ^ 64) :
    (RustVecU8Own block (ptr + 0x78#64) .full pq' ∗ OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗ ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗ OtrSessRest block ptr sd) ⊢ SessionStructureOwn block ptr .full { sd with pqRatchetState := pq' } := by
  dsimp only [SessionStructureOwn, OtrSessRest, OtrSessRestNoLoc, OtrSessCore]; rw [pure_eq_emp hsd344, emp_sepConj]; sep_perm
private theorem session_prev_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢ ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗ OtrSessNoPrev block ptr sd := by dsimp only [SessionStructureOwn, OtrSessNoPrev, OtrSessCore]; sep_perm
private theorem session_prev_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) :
    (ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗ OtrSessNoPrev block ptr sd) ⊢ SessionStructureOwn block ptr .full sd := by dsimp only [SessionStructureOwn, OtrSessNoPrev, OtrSessCore]; sep_perm

private theorem otr_pack_ok_result (block : BitVec 64 → Nat → SepProp) (sretPtr pqBuf : BitVec 64) (sd : ProtoSessionData) (ch : DefsLayout.ProtoChainData)
    (srPk locPk : PublicKey) (remIk : CryptoGames.LibsignalSession.IdentityKey) (ckData : DefsLayout.ProtoChainKeyData) (pqCap : Nat) (pad7_out : List (BitVec 8))
    (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState) (hsk32 : ch.senderRatchetKeyPrivate.length = 32) (hpad7 : pad7_out.length = 7) :
    (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (sretPtr + 8#64) .full pqBuf ∗ ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
      PqTail block pqCap pqBuf sd.pqRatchetState ∗ ptsTo (sretPtr + 24#64) .full srPk.bytes.toList ∗ ptsTo (sretPtr + 56#64) .full (clampScalarBytes ch.senderRatchetKeyPrivate) ∗
      ptsTo (sretPtr + 88#64) .full locPk.bytes.toList ∗ ptsTo (sretPtr + 120#64) .full remIk.publicKey.bytes.toList ∗
      ptsTo (sretPtr + 152#64) .full (CryptoGames.HMAC.keyToBytes32 (CryptoGames.HKDF.bytesToKey32 ckData.key)) ∗ ptsToU32 (sretPtr + 184#64) .full ckData.index ∗
      ptsToU32 (sretPtr + 188#64) .full sd.previousCounter ∗ ptsToU8 (sretPtr + 192#64) .full (BitVec.ofNat 8 (protoSessionVersion sd).toNat) ∗ ptsTo (sretPtr + 193#64) .full pad7_out) ⊢
    OutgoingTripleRatchetResultOwn block sretPtr .full (.ok ⟨⟨srPk, ⟨⟨clampScalarBytes ch.senderRatchetKeyPrivate, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
      ⟨CryptoGames.HKDF.bytesToKey32 ckData.key, ckData.index⟩, sd.previousCounter, sd.pqRatchetState, BitVec.ofNat 8 (protoSessionVersion sd).toNat, ⟨locPk⟩, remIk⟩) := by
  have hpack_pq := pack_rustVecU8Src (block := block) (ptr := sretPtr) (bufPtr := pqBuf) (dq := .full) (cap := pqCap) (bs := sd.pqRatchetState) ⟨by omega, hpq⟩
  simp only [↓reduceIte] at hpack_pq; dsimp only [OutgoingTripleRatchetResultOwn, OutgoingTripleRatchetOwn, KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt, PqTail]
  refine Entails.trans ?_ (sepExists_intro _ pad7_out)
  rw [pure_eq_emp ⟨hsret200, hpad7⟩, pure_eq_emp (show (sretPtr + 0x18#64).toNat + 64 ≤ 2 ^ 64 by bv_omega), pure_eq_emp (show (sretPtr + 0x18#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
      pure_eq_emp (show (sretPtr + 0x18#64 + 32#64).toNat + 32 ≤ 2 ^ 64 by bv_omega), pure_eq_emp (show (sretPtr + 0x58#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
      pure_eq_emp (show (sretPtr + 0x78#64).toNat + 32 ≤ 2 ^ 64 by bv_omega), pure_eq_emp (show (sretPtr + 0x98#64).toNat + 36 ≤ 2 ^ 64 by bv_omega)]
  simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd, List.Vector.toList]; sep_rw [hpack_pq]; sep_perm

private abbrev otrPostRes {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) : SepProp :=
  OutgoingTripleRatchetResultOwn m.Block sretPtr .full (otrExtract sd) ∗ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗ m.Heap pa sa ∗ cst120 pl
private abbrev otrEntryV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) : V4CallSpec SepProp :=
  v4SpecExact 0 [.int .w64 sretPtr, .int .w64 statePtr] (⌜sretPtr.toNat + 200 ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 200 ∗ SessionStructureOwn m.Block statePtr .full sd ∗ m.Heap pa sa ∗ cst120 pl) (fun _ => otrPostRes m sretPtr statePtr sd pa sa)

/-! ## 2. Factored `MidProg` Stage Proofs -/

section Stages
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {m : MallocngIface onExit pl}
  {ab : AllocaId → BitVec 64} {sretPtr statePtr : BitVec 64} {sd : ProtoSessionData} {pa sa : Nat}

private abbrev otrBlkPost (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) : List Val → SepProp :=
  fun _ => |==> (midAllocaRes arm64V4Arch.logic outgoingTripleRatchetFromSess_l2.allocas ab ∗ otrPostRes m sretPtr statePtr sd pa sa)

private abbrev otrBlk (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) (bid : BlockId) (args : List Val) : SepProp :=
  ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased otrProg (otrExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (otrExt m statePtr sd) { tlsBase := 0#64 } outgoingTripleRatchetFromSess_l2 ab
    (otrBlkPost m ab sretPtr statePtr sd pa sa) (otrBlkPost m ab sretPtr statePtr sd pa sa) (fun o _ => onExit o) bid args

private theorem bupd_pull {A P Q R G : SepProp} (h : P ⊢ |==> Q) (hp : A ⊢ P ∗ R) (hn : Q ∗ R ⊢ |==> G) : A ⊢ |==> G :=
  AtomSep.goal_bupd_trans A (Q ∗ R) G (Entails.trans hp (Entails.trans (AtomSep.sepConj_mono_left R h) (AtomSep.bupd_frame_r Q R))) hn
private theorem sep_unpack {α : Type} {P : α → SepProp} {R G : SepProp} (h : ∀ x, P x ∗ R ⊢ G) : (∃ₛ x, P x) ∗ R ⊢ G :=
  ProofLib.Core.V5.entails_unpack_exists_left (L := AtomSep.IPM.instIpmLogicAtomSep) h
private theorem sep_unpack_pure {α : Type} {p : α → Prop} {P : α → SepProp} {R G : SepProp} (h : ∀ x, p x → P x ∗ R ⊢ G) : (∃ₛ x, ⌜p x⌝ ∗ P x) ∗ R ⊢ G :=
  sep_unpack fun x => by rw [AtomSep.sepConj_assoc]; exact AtomSep.pure_sepConj_elim_left (h x)
private theorem sep_ex5 {α β γ δ ε : Type} {P : α → β → γ → δ → ε → SepProp} {Q : SepProp} (a b c d e) (h : Q ⊢ P a b c d e) : Q ⊢ ∃ₛ a b c d e, P a b c d e := by
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ a); refine Entails.trans ?_ (AtomSep.sepExists_intro _ b); refine Entails.trans ?_ (AtomSep.sepExists_intro _ c); refine Entails.trans ?_ (AtomSep.sepExists_intro _ d); exact Entails.trans h (AtomSep.sepExists_intro _ e)
private theorem demote_full (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  simpa [hn] using AtomSep.ptsTo_uninit_of_full p bs
private theorem wpOps_bupd_store {w : ProofLib.V4.MemW} {aVar vVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} {P Q : SepProp}
    (hUpd : P ⊢ |==> Q) (hCont : Q ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased otrProg (otrExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (otrExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.store w aVar vVar :: rest) env k) :
    P ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased otrProg (otrExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (otrExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.store w aVar vVar :: rest) env k :=
  Entails.trans hUpd (Entails.trans (AtomSep.bupd_mono hCont) (@AtomSep.IPM.ElimBupd.elim_bupd _ _ _ (ProofLib.Core.V5.instElimBupdWpOpsStore (ProofLib.Core.V5.progArch arm64V4Arch .erased otrProg (otrExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o)) (otrExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o) w aVar vVar rest env k)))
private theorem wpOps_demote {w : ProofLib.V4.MemW} {aVar vVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} {A P Q R : SepProp}
    (h : P ⊢ |==> Q) (hp : A ⊢ P ∗ R) (hCont : Q ∗ R ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased otrProg (otrExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (otrExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.store w aVar vVar :: rest) env k) :
    A ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased otrProg (otrExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (otrExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.store w aVar vVar :: rest) env k :=
  Entails.trans hp (wpOps_bupd_store (Entails.trans (AtomSep.sepConj_mono_left R h) (AtomSep.bupd_frame_r Q R)) hCont)

private theorem pqTail_to_uninit {block : BitVec 64 → Nat → SepProp} {pqCap : Nat} {pqBuf : BitVec 64} {bs : List (BitVec 8)}
    (hpq : PqVecOk pqCap pqBuf bs) (hne : pqCap ≠ 0) : PqTail block pqCap pqBuf bs ⊢ |==> (ptsToUninit pqBuf pqCap ∗ block pqBuf pqCap) := by
  have ⟨hle, _, _, hbnd⟩ := hpq; dsimp only [PqTail]; simp only [hne, ↓reduceIte]
  refine bupd_pull (AtomSep.ptsTo_uninit_of_full pqBuf bs) Entails.rfl ?_
  rw [← AtomSep.sepConj_assoc, TripleRatchetV1Common.uninit_join_eq (p := pqBuf) (m := bs.length) (n := pqCap - bs.length) rfl (by omega), Nat.add_sub_of_le hle]; exact AtomSep.bupd_intro _
private theorem ptsTo_split_take {p : BitVec 64} {bs : List (BitVec 8)} {k : Nat} (hk : k ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64 := by simp_all <;> omega) :
    ptsTo p .full bs = ptsTo p .full (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k) := by
  have hlen : (bs.take k).length = k := List.length_take_of_le hk; conv => lhs; rw [← List.take_append_drop k bs]; rw [AtomSep.ptsTo_append (by simp; omega), hlen]
private theorem sret_split_16_8_8_24 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 200) :
    ptsTo p .full bs = ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 16).take 8) ∗ ptsTo (p + 24#64) .full ((bs.drop 24).take 8) ∗ ptsTo (p + 32#64) .full ((bs.drop 32).take 24) ∗ ptsTo (p + 56#64) .full (bs.drop 56) := by
  rw [ptsTo_split_take (bs := bs) (k := 16) (by omega), ptsTo_split_take (bs := bs.drop 16) (k := 8) (by simp [h]),
      ptsTo_split_take (bs := (bs.drop 16).drop 8) (k := 8) (by simp [h]), ptsTo_split_take (bs := ((bs.drop 16).drop 8).drop 8) (k := 24) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
private theorem sret_split_16_16_24 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 200) :
    ptsTo p .full bs = ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗ ptsTo (p + 32#64) .full ((bs.drop 32).take 24) ∗ ptsTo (p + 56#64) .full (bs.drop 56) := by
  rw [ptsTo_split_take (bs := bs) (k := 16) (by omega), ptsTo_split_take (bs := bs.drop 16) (k := 16) (by simp [h]), ptsTo_split_take (bs := (bs.drop 16).drop 16) (k := 24) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]

private theorem open_vec_pull {A R G : SepProp} (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8))
    (hp : A ⊢ RustVecU8Own block ptr .full bs ∗ R)
    (hk : ∀ cap buf, ptr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 → buf ≠ 0#64 → buf.toNat + cap ≤ 2 ^ 64 →
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full buf ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ PqTail block cap buf bs ∗ R) ⊢ G) : A ⊢ G := by
  refine Entails.trans hp (Entails.trans (AtomSep.sepConj_mono_left _ (TripleRatchetV1Common.open_vec_at ptr bs)) ?_)
  refine sep_unpack fun cap => sep_unpack fun buf => ?_; rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨h24, hle, hcap, hnz, hbnd⟩ => Entails.trans (by dsimp only [PqTail]; sep_perm) (hk cap buf h24 hle hcap hnz hbnd)

private theorem pk_bytes_ofFn (pk : PublicKey) : pk.bytes.toList = List.ofFn pk.bytes.get := by
  rcases pk with ⟨⟨bs, hbs⟩⟩; exact List.ext_getElem (by simp [hbs]) fun i _ _ => by simp only [List.getElem_ofFn]; rfl

private theorem open_pk_ok {A R G : SepProp} (p : BitVec 64) (pk : PublicKey) (hb : (p + 1#64).toNat + 32 ≤ 2 ^ 64)
    (hp : A ⊢ CurvePubKeyResultOwn p .full (.ok pk) ∗ R)
    (hk : ∀ pad7, pad7.length = 7 → (ptsToU8 p .full 0#8 ∗ ptsTo (p + 1#64) .full (List.ofFn pk.bytes.get) ∗ ptsTo (p + 33#64) .full pad7 ∗ R) ⊢ G) : A ⊢ G := by
  refine Entails.trans hp ?_; dsimp only [CurvePubKeyResultOwn, PublicKeyAt]; refine sep_unpack_pure fun pad7 ⟨_, hpad7⟩ => ?_
  rw [pure_eq_emp hb, emp_sepConj, pk_bytes_ofFn pk]; exact Entails.trans (by sep_perm) (hk pad7 hpad7)

private theorem call_deser {sym : SymId} {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {Pre ab_res F : SepProp} {cap : Nat} {buf : BitVec 64} {bs : List (BitVec 8)}
    (hsym : sym = 0 ∨ sym = 8) (hvec : PqVecOk cap buf bs)
    (hArgs : ProofLib.V4.envGetList env argVars = ([buf, BitVec.ofNat 64 bs.length] ++ [ab 0 + 232#64]).map (Val.int .w64))
    (hbnd : (ab 0).toNat + 288 ≤ 2 ^ 64) (h40 : ab_res ⊢ |==> ptsToUninit (ab 0 + 232#64) 40)
    (hp : Pre ⊢ (ab_res ∗ PqTail m.Block cap buf bs) ∗ F)
    (hCont : (CurvePubKeyResultOwn (ab 0 + 232#64) .full (PublicKey.deserialize bs) ∗ PqTail m.Block cap buf bs ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased otrProg (otrExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (otrExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased otrProg (otrExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (otrExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call sym 1 argVars :: rest) env k := by
  have hNone : otrProg.fns sym = none := by rcases hsym with rfl | rfl <;> rfl
  have hExt : (otrExt m statePtr sd).calls sym 1 (deserV4Spec (ab 0 + 232#64) buf .full bs) := by rcases hsym with rfl | rfl <;> exact ⟨ab 0 + 232#64, buf, .full, bs, rfl⟩
  have ⟨hle, hcap, _, hbuf⟩ := hvec; have hopen := TripleRatchetV1Common.vec_slice_open (block := m.Block) cap buf bs hle
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret_bupd (P := otrProg) (ext := otrExt m statePtr sd) (cfg := { tlsBase := 0#64 }) (onExit := onExit)
    (sym := sym) (cc := 1) (sretPtr := ab 0 + 232#64) (xs := [buf, BitVec.ofNat 64 bs.length])
    (preFn := fun s xs => ⌜s = ab 0 + 232#64 ∧ xs = [buf, BitVec.ofNat 64 bs.length] ∧ bs.length < 2 ^ 63 ∧ (ab 0 + 232#64).toNat + 40 ≤ 2 ^ 64 ∧ buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0 + 232#64) 40 ∗ ptsTo buf .full bs)
    (postFn := fun _ _ => CurvePubKeyResultOwn (ab 0 + 232#64) .full (PublicKey.deserialize bs) ∗ ptsTo buf .full bs)
    (F := (if cap = 0 then emp else ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block buf cap) ∗ F)
    hNone hExt hArgs rfl ?_ ?_
  · refine Entails.trans hp (bupd_pull h40 (by sep_perm) ?_); rw [pure_eq_emp ⟨rfl, rfl, by omega, ab0_off_bound_of hbnd (by omega), by omega⟩, emp_sepConj]
    sep_apply hopen; exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
  · refine Entails.trans ?_ hCont
    have hclose : (ptsTo buf .full bs ∗ (if cap = 0 then emp else ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block buf cap)) ⊢ PqTail m.Block cap buf bs := by
      by_cases hc : cap = 0
      · subst hc; have h0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst h0; dsimp only [PqTail]; simp [AtomSep.ptsTo_nil]; sep_perm
      · dsimp only [PqTail]; simp only [hc, ↓reduceIte]; sep_perm
    sep_apply hclose; sep_perm

private theorem call_drop_spe {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} {tag : Nat} {pl40 : List (BitVec 8)}
    (hArgs : ProofLib.V4.envGetList env argVars = [Val.int .w64 (ab 0 + 232#64)]) (hbnd : (ab 0).toNat + 288 ≤ 2 ^ 64) (htag : tag ≤ 27 ∧ isSpeCopyTag tag = true) (hpl : pl40.length = 40)
    (hp : Pre ⊢ (ptsToU64 (ab 0 + 232#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (ab 0 + 240#64) .full pl40) ∗ F)
    (hCont : ∀ r0, (ptsToUninit (ab 0 + 232#64) 48 ∗ F) ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased otrProg (otrExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (otrExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased otrProg (otrExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (otrExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 11 3 argVars :: rest) env k := by
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := otrProg) (ext := otrExt m statePtr sd) (cfg := { tlsBase := 0#64 }) (onExit := onExit) (sym := 11) (cc := 3) (xs := [ab 0 + 232#64])
    (preFn := fun xs => ⌜xs = [ab 0 + 232#64] ∧ (ab 0 + 232#64).toNat + 48 ≤ 2 ^ 64 ∧ tag ≤ 27 ∧ isSpeCopyTag tag = true ∧ pl40.length = 40⌝ ∗ ptsToU64 (ab 0 + 232#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (ab 0 + 232#64 + 8#64) .full pl40)
    (postFn := fun _ _ => ptsToUninit (ab 0 + 232#64) 48) (F := F) rfl ⟨ab 0 + 232#64, tag, pl40, rfl⟩ hArgs rfl ?_ hCont
  rw [pure_eq_emp ⟨rfl, ab0_off_bound_of hbnd (by omega), htag.1, htag.2, hpl⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans hp (by sep_perm)

private theorem ptsTo_val64 (p w : BitVec 64) : ptsTo p .full (Val.encodeLE .w64 (.int .w64 w)) = ptsToU64 p .full w := rfl
private theorem ptsTo_val32 (p : BitVec 64) (w : BitVec 32) : ptsTo p .full (Val.encodeLE .w32 (.int .w32 w)) = ptsToU32 p .full w := rfl
private theorem ptsTo_val16 (p : BitVec 64) (w : BitVec 16) : ptsTo p .full (Val.encodeLE .w16 (.int .w16 w)) = AtomSep.ptsToU16 p .full w := rfl
private theorem ptsTo_val8 (p : BitVec 64) (b : BitVec 8) : ptsTo p .full (Val.encodeLE .w8 (.int .w8 b)) = ptsToU8 p .full b := rfl
private theorem ptsTo_le64 (p w : BitVec 64) : ptsTo p .full (leBytes64 w) = ptsToU64 p .full w := rfl
private theorem ptsTo_le32 (p : BitVec 64) (w : BitVec 32) : ptsTo p .full (leBytes32 w) = ptsToU32 p .full w := rfl
private theorem ptsTo_le16 (p : BitVec 64) (w : BitVec 16) : ptsTo p .full (leBytes16 w) = AtomSep.ptsToU16 p .full w := rfl
private theorem ptsTo_le8 (p : BitVec 64) (b : BitVec 8) : ptsTo p .full [b] = ptsToU8 p .full b := rfl
private theorem bv64_shift (a x y z : BitVec 64) (h : x = y + z) : a + x = (a + y) + z := by rw [h, BitVec.add_assoc]
private theorem symAddr_otr (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) (s : SymId) :
    (ProofLib.Core.V5.progArch arm64V4Arch .erased otrProg (otrExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr (otrExt m statePtr sd) s = otrSymAddr pl s := rfl
private theorem symAddr_cst120 (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) :
    (ProofLib.Core.V5.progArch arm64V4Arch .erased otrProg (otrExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr (otrExt m statePtr sd) 4 = pl.atomAddr cst16_off120AtomId := rfl
private theorem cst16_off120_enc_dec :
    Val.encodeLE .w128 (Val.decodeLE .w128 (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 cst16_off120Atom.bytes))) = leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 20#64) := by rw [← cst16_off120_le128]; rfl
private theorem ptsTo_pq_empty16 (p : BitVec 64) : ptsTo p .full (Val.encodeLE .w128 (.v128 18446744073709551616#128)) = ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 := by
  have h16 : Val.encodeLE .w128 (.v128 18446744073709551616#128) = leBytes64 0#64 ++ leBytes64 1#64 := by decide
  rw [h16]; exact (TripleRatchetV1Common.ptsTo_join_step (p := p) (dq := .full) (a := leBytes64 0#64) (b := leBytes64 1#64) (n := 8) (by decide) (by decide)).symm
private theorem ptsTo_join_1_4_2_1 (p w : BitVec 64) :
    (ptsTo p .full [BitVec.truncate 8 w] ∗ ptsTo (p + 1#64) .full (leBytes32 (BitVec.truncate 32 (w >>> 8#64))) ∗
     ptsTo (p + 5#64) .full (leBytes16 (BitVec.truncate 16 (w >>> 40#64))) ∗ ptsTo (p + 7#64) .full [BitVec.truncate 8 (w >>> 56#64)]) = ptsToU64 p .full w := by
  have h8 : [BitVec.truncate 8 w] ++ leBytes32 (BitVec.truncate 32 (w >>> 8#64)) ++ leBytes16 (BitVec.truncate 16 (w >>> 40#64)) ++ [BitVec.truncate 8 (w >>> 56#64)] = leBytes64 w := by
    simp [leBytes16, leBytes32, leBytes64]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_solve
  rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, TripleRatchetV1Common.ptsTo_join_step (n := 1) (by simp) (by simp),
      TripleRatchetV1Common.ptsTo_join_step (n := 5) (by simp) (by simp), TripleRatchetV1Common.ptsTo_join_step (n := 7) (by simp) (by simp), h8]; rfl
private theorem clamp_lo_v5 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b) &&& 4294967288#32)) = b &&& 248#8 := by bv_solve
private theorem clamp_hi_v5 (b : BitVec 8) : BitVec.truncate 8 (ProofLib.V4.bvInsertBits 0 6 64#32 (BitVec.truncate 32 (BitVec.zeroExtend 64 b))) = (b &&& 127#8) ||| 64#8 := by simp only [ProofLib.V4.bvInsertBits]; bv_solve
private theorem pack_loc7_14_v5 (b7 b8 b9 b10 b11 b12 b13 b14 : BitVec 8) :
    (BitVec.zeroExtend 64 b7 ||| BitVec.zeroExtend 64 b8 <<< 8 ||| (BitVec.zeroExtend 64 (word32OfBytesLE [b9, b10, b11, b12] 0) <<< 16 ||| BitVec.zeroExtend 64 (word16OfBytesLE [b13, b14] 0) <<< 48)) = word64OfBytesLE [b7, b8, b9, b10, b11, b12, b13, b14] 0 := by
  simp [word16OfBytesLE, word32OfBytesLE, word64OfBytesLE]; bv_solve
private theorem pack_loc06_mid (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    BitVec.truncate 16 ((BitVec.zeroExtend 64 (word32OfBytesLE [b0, b1, b2, b3] 0) ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE [b4, b5] 0) ||| BitVec.zeroExtend 32 b6 <<< 16) <<< 32) >>> 32) = word16OfBytesLE [b4, b5] 0 := by
  simp [word16OfBytesLE, word32OfBytesLE]; bv_solve
private theorem trunc8_v32 (v : BitVec 32) : BitVec.truncate 8 v = BitVec.ofNat 8 v.toNat := by bv_solve
private theorem ptsTo_u64_insert32 (p : BitVec 64) (a b : BitVec 32) : ptsTo p .full (leBytes64 (ProofLib.V4.bvInsertBits 32 32 (BitVec.zeroExtend 64 a) (BitVec.zeroExtend 64 b))) = ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b := by
  have h : leBytes64 (ProofLib.V4.bvInsertBits 32 32 (BitVec.zeroExtend 64 a) (BitVec.zeroExtend 64 b)) = leBytes32 a ++ leBytes32 b := by simp [leBytes64, leBytes32, ProofLib.V4.bvInsertBits]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_solve
  rw [h, AtomSep.ptsTo_append (by simp), TripleRatchetV1Common.len_le32]; rfl

private theorem curvePubKeyResultOwn_err_split (p : BitVec 64) (e : SignalProtocolError) :
    CurvePubKeyResultOwn p .full (.error e) ⊢ ∃ₛ pad7 b8 b9 tail6 d24, ⌜pad7.length = 7 ∧ tail6.length = 6 ∧ d24.length = 24⌝ ∗ ptsToU8 p .full 1#8 ∗ ptsTo (p + 1#64) .full pad7 ∗ ptsToU8 (p + 8#64) .full b8 ∗ ptsToU8 (p + 9#64) .full b9 ∗ ptsTo (p + 10#64) .full tail6 ∗ ptsTo (p + 16#64) .full d24 := by
  cases e with
  | noKeyTypeIdentifier =>
    dsimp only [CurvePubKeyResultOwn]; rw [← AtomSep.sepConj_emp (AtomSep.sepExists _)]; refine sep_unpack fun pad7 => sep_unpack_pure fun tail24 ⟨_, h7, h24⟩ => sep_ex5 pad7 0#8 0#8 ((leBytes64 0#64).drop 2) tail24 ?_
    rw [AtomSep.sepConj_emp, TripleRatchetV1Common.ptsTo_split_u64_b8 (p + 8#64) 0#64]; simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.zero_ushiftRight]
    rw [show BitVec.truncate 8 0#64 = 0#8 from rfl, pure_eq_emp ⟨h7, by decide, h24⟩, emp_sepConj]; sep_perm
  | badKeyType t =>
    dsimp only [CurvePubKeyResultOwn]; rw [← AtomSep.sepConj_emp (AtomSep.sepExists _)]; refine sep_unpack fun pad7 => sep_unpack_pure fun tail30 ⟨_, h7, h30⟩ => sep_ex5 pad7 1#8 t (tail30.take 6) (tail30.drop 6) ?_
    have hsp := TripleRatchetV1Common.ptsTo_split_n (p + 10#64) .full 6 tail30 (by omega) (by omega)
    have hc1 := TripleRatchetV1Common.ptsTo_cons_eq (p + 8#64) .full 1#8 [t] (by simp); have hc2 := TripleRatchetV1Common.ptsTo_cons_eq (p + 9#64) .full t [] (by decide)
    rw [AtomSep.sepConj_emp, hsp, hc1]; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hc2 ⊢; rw [hc2, AtomSep.ptsTo_nil, AtomSep.sepConj_emp, pure_eq_emp ⟨h7, by simp [h30], by simp [h30]⟩, emp_sepConj]; sep_perm
  | badKeyLength n =>
    dsimp only [CurvePubKeyResultOwn]; rw [← AtomSep.sepConj_emp (AtomSep.sepExists _)]; refine sep_unpack fun pad7 => sep_unpack_pure fun tail16 ⟨_, h7, h16⟩ => sep_ex5 pad7 2#8 (BitVec.truncate 8 (2#64 >>> 8)) ((leBytes64 2#64).drop 2) (leBytes64 (BitVec.ofNat 64 n) ++ tail16) ?_
    have h24 := TripleRatchetV1Common.ptsTo_join_u64_tail (p + 16#64) (BitVec.ofNat 64 n) tail16 (by omega); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h24
    rw [AtomSep.sepConj_emp, TripleRatchetV1Common.ptsTo_split_u64_b8 (p + 8#64) 2#64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [show BitVec.truncate 8 2#64 = 2#8 from rfl, pure_eq_emp ⟨h7, by decide, by simp [h16]⟩, emp_sepConj, ← h24]; sep_perm
  | _ => dsimp only [CurvePubKeyResultOwn]; rw [← AtomSep.sepConj_emp ⌜False⌝]; exact AtomSep.pure_sepConj_elim_left False.elim

private theorem otr_blk12 {ab0_res : SepProp} (hbnd : (ab 0).toNat + 288 ≤ 2 ^ 64) (hab0 : ab0_res ⊢ |==> ptsToUninit (ab 0) 288) :
    (OutgoingTripleRatchetResultOwn m.Block sretPtr .full (otrExtract sd) ∗ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗ m.Heap pa sa ∗ cst120 pl ∗ ab0_res) ⊢ otrBlk m ab sretPtr statePtr sd pa sa 12 [] := by
  prog_steps_block; dsimp only [otrBlkPost]; exact bupd_pull hab0 (by sep_perm) (by prog_reclaim)

private theorem otr_blk10 {ab0_res : SepProp} (r : InvalidSessionReason) (w1 w2 : BitVec 64) (sret0 : List (BitVec 8))
    (hbnd : (ab 0).toNat + 288 ≤ 2 ^ 64) (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) (hsret0 : sret0.length = 200)
    (hextr : otrExtract sd = .error (.invalidSessionStructure r)) (hafter : otrSessionAfter sd = sd) (hab0 : ab0_res ⊢ |==> ptsToUninit (ab 0) 288) :
    (ptsTo sretPtr .full sret0 ∗ SessionStructureOwn m.Block statePtr .full sd ∗ m.Heap pa sa ∗ cst120 pl ∗ ab0_res) ⊢ otrBlk m ab sretPtr statePtr sd pa sa 10 [.int .w64 w1, .int .w64 sretPtr, .int .w64 w2] := by
  rw [sret_split_16_8_8_24 sretPtr sret0 hsret0]
  have h16 : (sret0.take 16).length = 16 := (by simp [hsret0]); have h8a : ((sret0.drop 16).take 8).length = 8 := (by simp [hsret0]); have h8b : ((sret0.drop 24).take 8).length = 8 := (by simp [hsret0])
  have h24 : ((sret0.drop 32).take 24).length = 24 := (by simp [hsret0]); have h144 : (sret0.drop 56).length = 144 := (by simp [hsret0])
  prog_steps_block; rw [symAddr_cst120]; dsimp only [cst120]; prog_steps_block; prog_steps_block; rw [cst16_off120_enc_dec]; simp only [ptsTo_val64]
  have hjoin := TripleRatchetV1Common.ptsTo_join_pair64_pad24 (sretPtr + 16#64) w1 w2 ((sret0.drop 32).take 24) h24; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin
  refine Entails.trans ?_ (otr_blk12 hbnd hab0); rw [hextr, hafter]; dsimp only [cst120]
  sep_rw [hjoin]; sep_apply (pack_otr_err20 (block := m.Block) (sretPtr := sretPtr) (payload40 := leBytes64 w1 ++ leBytes64 w2 ++ (sret0.drop 32).take 24) (tail144 := sret0.drop 56) r hsret200 (by simp [h24]) h144); sep_perm

private theorem otr_blk15 {ab0_res : SepProp} (r : InvalidSessionReason) (w1 : BitVec 64) (sret0 : List (BitVec 8))
    (hbnd : (ab 0).toNat + 288 ≤ 2 ^ 64) (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) (hsret0 : sret0.length = 200)
    (hextr : otrExtract sd = .error (.invalidSessionStructure r)) (hafter : otrSessionAfter sd = sd) (hab0 : ab0_res ⊢ |==> ptsToUninit (ab 0) 288) :
    (ptsTo sretPtr .full sret0 ∗ SessionStructureOwn m.Block statePtr .full sd ∗ m.Heap pa sa ∗ cst120 pl ∗ ab0_res) ⊢ otrBlk m ab sretPtr statePtr sd pa sa 15 [.int .w64 w1, .int .w64 sretPtr] := by
  rw [sret_split_16_8_8_24 sretPtr sret0 hsret0, ptsTo_split_take (bs := (sret0.drop 24).take 8) (k := 2) (by simp [hsret0]),
      ptsTo_split_take (bs := ((sret0.drop 24).take 8).drop 2) (k := 1) (by simp [hsret0]), ptsTo_split_take (bs := (((sret0.drop 24).take 8).drop 2).drop 1) (k := 4) (by simp [hsret0])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  have h16 : (sret0.take 16).length = 16 := (by simp [hsret0]); have h8 : ((sret0.drop 16).take 8).length = 8 := (by simp [hsret0]); have h2 : (((sret0.drop 24).take 8).take 2).length = 2 := (by simp [hsret0]); have h1a : ((((sret0.drop 24).take 8).drop 2).take 1).length = 1 := (by simp [hsret0])
  have h4 : ((((sret0.drop 24).take 8).drop 3).take 4).length = 4 := (by simp [hsret0]); have h1b : (((sret0.drop 24).take 8).drop 7).length = 1 := (by simp [hsret0]); have h24 : ((sret0.drop 32).take 24).length = 24 := (by simp [hsret0]); have h144 : (sret0.drop 56).length = 144 := (by simp [hsret0])
  prog_steps_block; rw [symAddr_cst120]; dsimp only [cst120]; prog_steps_block; prog_steps_block; rw [cst16_off120_enc_dec]
  simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w32, ProofLib.V4.Tactics.val_encodeLE_w16, ProofLib.V4.Tactics.val_encodeLE_w8]
  have h24w : ptsTo (sretPtr + 24#64) .full (leBytes16 24#16) ∗ ptsTo (sretPtr + 26#64) .full [0#8] ∗ ptsTo (sretPtr + 27#64) .full (leBytes32 0#32) ∗ ptsTo (sretPtr + 31#64) .full [0#8] = ptsToU64 (sretPtr + 24#64) .full 24#64 := by
    rw [← AtomSep.sepConj_assoc, TripleRatchetV1Common.ptsTo_join_off (o1 := 24#64) (o2 := 26#64) (by simp) (by simp), ← AtomSep.sepConj_assoc, TripleRatchetV1Common.ptsTo_join_off (o1 := 24#64) (o2 := 27#64) (by simp) (by simp),
        TripleRatchetV1Common.ptsTo_join_off (o1 := 24#64) (o2 := 31#64) (by simp) (by simp)]; rw [show leBytes16 24#16 ++ [0#8] ++ leBytes32 0#32 ++ [0#8] = leBytes64 24#64 by decide]; rfl
  have hjoin := TripleRatchetV1Common.ptsTo_join_pair64_pad24 (sretPtr + 16#64) w1 24#64 ((sret0.drop 32).take 24) h24; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin
  refine Entails.trans ?_ (otr_blk12 hbnd hab0); rw [hextr, hafter]; dsimp only [cst120]; rw [ptsTo_le64]
  sep_rw [h24w]; sep_rw [hjoin]; sep_apply (pack_otr_err20 (block := m.Block) (sretPtr := sretPtr) (payload40 := leBytes64 w1 ++ leBytes64 24#64 ++ (sret0.drop 32).take 24) (tail144 := sret0.drop 56) r hsret200 (by simp [h24]) h144); sep_perm

private theorem otr_blk32 {pqBuf : BitVec 64} {pqCap : Nat} {ab0_res : SepProp} (r : InvalidSessionReason)
    (hbnd : (ab 0).toNat + 288 ≤ 2 ^ 64) (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState)
    (hextr : otrExtract sd = .error (.invalidSessionStructure r)) (hdr16 payload40 tail144 : List (BitVec 8))
    (hhdr16 : hdr16.length = 16) (hpl40 : payload40.length = 40) (htail144 : tail144.length = 144) (hab0 : ab0_res ⊢ |==> ptsToUninit (ab 0) 288) :
    (ptsTo sretPtr .full hdr16 ∗ ptsTo (sretPtr + 0x10#64) .full payload40 ∗ ptsTo (sretPtr + 0x38#64) .full tail144 ∗
      SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗ PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ m.Heap pa sa ∗ cst120 pl ∗ ab0_res) ⊢
    otrBlk m ab sretPtr statePtr sd pa sa 32 [.int .w64 pqBuf, .int .w64 sretPtr, Val.decodeLE .w128 (List.take 16 (List.drop 0 cst16_off120Atom.bytes)), .int .w64 (BitVec.ofNat 64 pqCap)] := by
  have hdec : Val.decodeLE .w128 (List.take 16 (List.drop 0 cst16_off120Atom.bytes)) = .v128 (word128OfBytesLE cst16_off120Atom.bytes 0) := rfl
  rw [hdec]; prog_steps_block; rw [ProofLib.V4.Tactics.val_encodeLE_w128, cst16_off120_le128]
  have hpack := pack_otr_err20 (block := m.Block) (sretPtr := sretPtr) (payload40 := payload40) (tail144 := tail144) r hsret200 hpl40 htail144; rw [← hextr] at hpack
  by_cases hcap : pqCap = 0
  · subst hcap; simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]; dsimp only [PqTail]; simp only [↓reduceIte]; refine Entails.trans ?_ (otr_blk12 hbnd hab0); sep_apply hpack; sep_perm
  · have hlt := hpq.2.1; have hneq0 := hpq.2.2.1
    have hcond : (BitVec.ofNat 64 pqCap == 0#64) = false := by simp only [beq_eq_false_iff_ne, ne_eq, BitVec.toNat_eq, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]; prog_steps_block
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := otrProg) (ext := otrExt m statePtr sd) (cfg := { tlsBase := 0#64 }) (onExit := onExit) (sym := 13) (cc := 4)
      (preFn := fun xs => ⌜xs = [pqBuf, BitVec.ofNat 64 pqCap, 1#64] ∧ pqBuf ≠ 0#64⌝ ∗ ptsToUninit pqBuf pqCap ∗ m.Block pqBuf pqCap ∗ m.Heap pa sa) (postFn := fun _ _ => m.Heap pa sa) (xs := [pqBuf, BitVec.ofNat 64 pqCap, 1#64])
      (F := ptsTo sretPtr .full (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 20#64)) ∗ ptsTo (sretPtr + 0x10#64) .full payload40 ∗ ptsTo (sretPtr + 0x38#64) .full tail144 ∗ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗ cst120 pl ∗ ab0_res)
      rfl ⟨pqBuf, pqCap, pa, sa, rfl⟩ rfl rfl ?_ ?_
    · refine bupd_pull (pqTail_to_uninit (block := m.Block) hpq hcap) (by sep_perm) ?_; rw [pure_eq_emp ⟨rfl, hneq0⟩, emp_sepConj]; exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
    · prog_term; refine Entails.trans ?_ (otr_blk12 hbnd hab0); sep_apply hpack; sep_perm

private theorem otr_blk30 {pqBuf : BitVec 64} {pqCap tag : Nat} {ab0_low ab232 : SepProp} (r : InvalidSessionReason) (p0 p4 : BitVec 64) (sret0 d24 : List (BitVec 8))
    (hbnd : (ab 0).toNat + 288 ≤ 2 ^ 64) (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) (hsret0 : sret0.length = 200) (hd24 : d24.length = 24)
    (htag : tag ≤ 27 ∧ isSpeCopyTag tag = true) (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState) (hextr : otrExtract sd = .error (.invalidSessionStructure r))
    (h232 : ab232 ⊢ |==> ptsToUninit (ab 0 + 232#64) 16)
    (hab0 : (ptsTo (ab 0 + 112#64) .full (leBytes64 pqBuf) ∗ ptsTo (ab 0 + 120#64) .full (leBytes64 (BitVec.ofNat 64 pqCap)) ∗ ab0_low ∗ ptsToUninit (ab 0 + 232#64) 56) ⊢ |==> ptsToUninit (ab 0) 288) :
    (ptsTo sretPtr .full sret0 ∗ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗ PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ m.Heap pa sa ∗ cst120 pl ∗
      ptsTo (ab 0 + 112#64) .full (leBytes64 pqBuf) ∗ ptsTo (ab 0 + 120#64) .full (leBytes64 (BitVec.ofNat 64 pqCap)) ∗ ab0_low ∗
      ab232 ∗ ptsTo (ab 0 + 248#64) .full d24 ∗ ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 8) ⊢
    otrBlk m ab sretPtr statePtr sd pa sa 30 [.int .w64 p0, .int .w64 sretPtr, .int .w64 (ab 0 + 288#64), .int .w64 (speTagBaseWord + BitVec.ofNat 64 tag), .int .w64 p4] := by
  rw [sret_split_16_8_8_24 sretPtr sret0 hsret0]
  have h16 : (sret0.take 16).length = 16 := (by simp [hsret0]); have h8a : ((sret0.drop 16).take 8).length = 8 := (by simp [hsret0]); have h8b : ((sret0.drop 24).take 8).length = 8 := (by simp [hsret0])
  have h24 : ((sret0.drop 32).take 24).length = 24 := (by simp [hsret0]); have h144 : (sret0.drop 56).length = 144 := (by simp [hsret0])
  prog_steps_block; refine wpOps_demote h232 (by sep_perm) ?_; prog_alloca_split (ab 0 + 232#64) into [8, 8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
  refine Entails.trans (show _ ⊢ ptsToUninit (ab 0 + 272#64) 8 ∗ _ by sep_perm)
    (@AtomSep.IPM.ElimUninit.elim_uninit _ _ _ (ProofLib.Arm64.V5.instElimUninitArm64WpOpsProgCall otrProg (otrExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o) 11 3 [5] _ _ _) (ab 0 + 272#64) 8 _ fun d8c hd8c => ?_)
  change (ptsTo (ab 0 + 272#64) .full d8c ∗ _) ⊢ _; set pl40 := leBytes64 (p0 ||| (p4 &&& 255#64)) ++ d24 ++ d8c
  have hjoin0 : ptsToU64 (ab 0 + 240#64) .full (p0 ||| (p4 &&& 255#64)) ∗ ptsTo (ab 0 + 248#64) .full d24 ∗ ptsTo (ab 0 + 272#64) .full d8c = ptsTo (ab 0 + 240#64) .full pl40 := by
    rw [← ptsTo_le64, ← AtomSep.sepConj_assoc, TripleRatchetV1Common.ptsTo_join_off (o1 := 240#64) (o2 := 248#64) (by simp) (by simp [hd24]), TripleRatchetV1Common.ptsTo_join_off (o1 := 240#64) (o2 := 272#64) (by simp [hd24]) (by simp [hd24, hd8c])]
  refine call_drop_spe (pl40 := pl40) rfl hbnd htag (by simp [pl40, hd24, hd8c]) (by simp only [ptsTo_val64]; sep_rw [hjoin0]; sep_perm) fun _ => ?_
  prog_steps_block; rw [symAddr_cst120]; dsimp only [cst120]; prog_steps_block; prog_steps_block
  set w12 := (ProofLib.Core.V5.progArch arm64V4Arch .erased otrProg (otrExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr (otrExt m statePtr sd) 12
  set out40 := leBytes64 w12 ++ leBytes64 26#64 ++ (sret0.drop 32).take 24
  have hjoin := TripleRatchetV1Common.ptsTo_join_pair64_pad24 (sretPtr + 16#64) w12 26#64 ((sret0.drop 32).take 24) h24
  refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin ⊢; dsimp only [cst120, out40]; sep_rw [hjoin]; sep_perm)
    (otr_blk32 r hbnd hsret200 hpq hextr _ out40 _ h16 (by simp [out40, h24]) h144 ?_)
  have hm56 : ptsToUninit (ab 0 + 232#64) 48 ∗ ptsToUninit (ab 0 + 280#64) 8 = ptsToUninit (ab 0 + 232#64) 56 := by rw [TripleRatchetV1Common.uninit_join_eq (by simp [BitVec.add_assoc, BitVec.reduceAdd]) (by omega)]
  refine Entails.trans ?_ hab0; sep_rw [hm56]; sep_perm

private theorem otr_blk17 {pqBuf : BitVec 64} {pqCap : Nat} {ab0_low ab232 : SepProp} (r : InvalidSessionReason) (b8 b9 : BitVec 8) (sret0 d24 : List (BitVec 8))
    (hbnd : (ab 0).toNat + 288 ≤ 2 ^ 64) (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) (hsret0 : sret0.length = 200) (hd24 : d24.length = 24)
    (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState) (hextr : otrExtract sd = .error (.invalidSessionStructure r))
    (h232 : (ptsToU8 (ab 0 + 240#64) .full b8 ∗ ab232) ⊢ |==> ptsToUninit (ab 0 + 232#64) 16)
    (hab0 : (ptsTo (ab 0 + 112#64) .full (leBytes64 pqBuf) ∗ ptsTo (ab 0 + 120#64) .full (leBytes64 (BitVec.ofNat 64 pqCap)) ∗ ab0_low ∗ ptsToUninit (ab 0 + 232#64) 56) ⊢ |==> ptsToUninit (ab 0) 288) :
    (ptsTo sretPtr .full sret0 ∗ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗ PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ m.Heap pa sa ∗ cst120 pl ∗
      ptsTo (ab 0 + 112#64) .full (leBytes64 pqBuf) ∗ ptsTo (ab 0 + 120#64) .full (leBytes64 (BitVec.ofNat 64 pqCap)) ∗
      ptsToU8 (ab 0 + 240#64) .full b8 ∗ ab232 ∗ ptsTo (ab 0 + 248#64) .full d24 ∗ ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 8 ∗ ab0_low) ⊢
    otrBlk m ab sretPtr statePtr sd pa sa 17 [.int .w64 sretPtr, .int .w64 (ab 0 + 288#64), .int .w64 (BitVec.zeroExtend 64 b9)] := by
  have go := fun tag p0 p4 htag => otr_blk30 (m := m) (statePtr := statePtr) (pa := pa) (sa := sa) (tag := tag) r p0 p4 sret0 d24 hbnd hsret200 hsret0 hd24 htag hpq hextr h232 hab0
  prog_steps_block; split <;> (prog_steps_block; split)
  · prog_steps_block; exact Entails.trans (by sep_perm) (go 10 _ _ (by decide))
  · prog_steps_block; prog_steps_block; exact Entails.trans (by sep_perm) (go 9 _ _ (by decide))
  · prog_steps_block; prog_steps_block; exact Entails.trans (by sep_perm) (go 8 _ _ (by decide))
  · prog_steps_block; exact Entails.trans (by sep_perm) (go 7 _ _ (by decide))

private def AbLoc0_72 (p : BitVec 64) (locPk : PublicKey) : SepProp :=
  ptsToUninit p 8 ∗ ptsToU64 (p + 8#64) .full (BitVec.zeroExtend 64 (w32 locPk.bytes.get 9)) ∗ ptsToU64 (p + 16#64) .full (BitVec.zeroExtend 64 (w16 locPk.bytes.get 13)) ∗
  ptsToU64 (p + 24#64) .full (BitVec.zeroExtend 64 (locPk.bytes.get 7)) ∗ ptsToU64 (p + 32#64) .full (BitVec.zeroExtend 64 (w32 locPk.bytes.get 0)) ∗
  ptsToU32 (p + 40#64) .full (BitVec.zeroExtend 32 (w16 locPk.bytes.get 4)) ∗ ptsToUninit (p + 44#64) 4 ∗ ptsToU32 (p + 48#64) .full (BitVec.zeroExtend 32 (locPk.bytes.get 6)) ∗
  ptsToUninit (p + 52#64) 4 ∗ ptsToU64 (p + 56#64) .full (BitVec.zeroExtend 64 (locPk.bytes.get 8)) ∗ ptsToU64 (p + 64#64) .full (w64 locPk.bytes.get 15)
private theorem abLoc0_72_uninit (p : BitVec 64) (locPk : PublicKey) : AbLoc0_72 p locPk ⊢ |==> ptsToUninit p 72 := by dsimp only [AbLoc0_72]; prog_reclaim
private def AbCk72_112 (p : BitVec 64) (sd : ProtoSessionData) (ckData : DefsLayout.ProtoChainKeyData) (ck : Fin 32 → BitVec 8) : SepProp :=
  ptsToU64 (p + 72#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ ptsToU64 (p + 80#64) .full (w64 ck 4) ∗ ptsToUninit (p + 88#64) 4 ∗
  ptsToU32 (p + 92#64) .full (w32 ck 0) ∗ ptsToU32 (p + 96#64) .full (protoSessionVersion sd) ∗ ptsToU32 (p + 100#64) .full ckData.index ∗ ptsToU64 (p + 104#64) .full (w64 ck 15)
private theorem abCk72_112_uninit (p : BitVec 64) (sd : ProtoSessionData) (ckData : DefsLayout.ProtoChainKeyData) (ck : Fin 32 → BitVec 8) : AbCk72_112 p sd ckData ck ⊢ |==> ptsToUninit (p + 72#64) 40 := by
  dsimp only [AbCk72_112]; rw [bv64_shift p 80#64 72#64 8#64 rfl, bv64_shift p 88#64 72#64 16#64 rfl, bv64_shift p 92#64 72#64 20#64 rfl, bv64_shift p 96#64 72#64 24#64 rfl, bv64_shift p 100#64 72#64 28#64 rfl, bv64_shift p 104#64 72#64 32#64 rfl]; prog_reclaim
private def AbSr128_159 (p : BitVec 64) (srPk : PublicKey) (sk : Fin 32 → BitVec 8) : SepProp :=
  ptsToU32 (p + 128#64) .full (w32 sk 1) ∗ AtomSep.ptsToU16 (p + 132#64) .full (w16 sk 5) ∗ ptsToUninit (p + 134#64) 2 ∗
  ptsToU64 (p + 136#64) .full (w64 srPk.bytes.get 23) ∗ ptsToU8 (p + 144#64) .full (srPk.bytes.get 31) ∗ ptsToUninit (p + 145#64) 7 ∗ ptsTo (p + 152#64) .full (b7 srPk.bytes.get)
private theorem abSr128_159_uninit (p : BitVec 64) (srPk : PublicKey) (sk : Fin 32 → BitVec 8) : AbSr128_159 p srPk sk ⊢ |==> ptsToUninit (p + 128#64) 31 := by
  dsimp only [AbSr128_159]; rw [bv64_shift p 132#64 128#64 4#64 rfl, bv64_shift p 134#64 128#64 6#64 rfl, bv64_shift p 136#64 128#64 8#64 rfl, bv64_shift p 144#64 128#64 16#64 rfl, bv64_shift p 145#64 128#64 17#64 rfl, bv64_shift p 152#64 128#64 24#64 rfl]; prog_reclaim
private def AbLoc159_176 (p : BitVec 64) (locPk : PublicKey) : SepProp :=
  ptsToUninit (p + 159#64) 1 ∗ ptsToU64 (p + 160#64) .full (w64 locPk.bytes.get 23) ∗ ptsToU8 (p + 168#64) .full (locPk.bytes.get 31) ∗ ptsToUninit (p + 169#64) 7
private theorem abLoc159_176_uninit (p : BitVec 64) (locPk : PublicKey) : AbLoc159_176 p locPk ⊢ |==> ptsToUninit (p + 159#64) 17 := by
  dsimp only [AbLoc159_176]; rw [bv64_shift p 160#64 159#64 1#64 rfl, bv64_shift p 168#64 159#64 9#64 rfl, bv64_shift p 169#64 159#64 10#64 rfl]; prog_reclaim
private def AbCk216_232 (p : BitVec 64) (ck : Fin 32 → BitVec 8) : SepProp :=
  ptsToU64 (p + 216#64) .full (w64 ck 23) ∗ ptsToU8 (p + 224#64) .full (ck 31) ∗ ptsToUninit (p + 225#64) 7
private theorem abCk216_232_uninit (p : BitVec 64) (ck : Fin 32 → BitVec 8) : AbCk216_232 p ck ⊢ |==> ptsToUninit (p + 216#64) 16 := by
  dsimp only [AbCk216_232]; rw [bv64_shift p 224#64 216#64 8#64 rfl, bv64_shift p 225#64 216#64 9#64 rfl]; prog_reclaim
private abbrev Ab20Uninit (p : BitVec 64) : SepProp :=
  ptsToUninit (p + 176#64) 4 ∗ ptsToUninit (p + 180#64) 2 ∗ ptsToUninit (p + 182#64) 2 ∗ ptsToUninit (p + 184#64) 4 ∗ ptsToUninit (p + 188#64) 4 ∗
  ptsToUninit (p + 192#64) 8 ∗ ptsToUninit (p + 200#64) 2 ∗ ptsToUninit (p + 202#64) 6 ∗ ptsToUninit (p + 208#64) 4 ∗ ptsToUninit (p + 212#64) 2 ∗ ptsToUninit (p + 214#64) 2

private structure OtrMid (ab : AllocaId → BitVec 64) (sretPtr pqBuf : BitVec 64) (sd : ProtoSessionData) (pqCap : Nat) where
  ch : DefsLayout.ProtoChainData
  srPk : PublicKey
  ckData : DefsLayout.ProtoChainKeyData
  sk : Fin 32 → BitVec 8
  ck : Fin 32 → BitVec 8
  sret0 : List (BitVec 8)
  hbnd : (ab 0).toNat + 288 ≤ 2 ^ 64
  hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64
  hsret0 : sret0.length = 200
  hsender : sd.senderChain = some ch
  hdes : PublicKey.deserialize ch.senderRatchetKey = .ok srPk
  hsk_eq : ch.senderRatchetKeyPrivate = List.ofFn sk
  hck : ch.chainKey = some ckData
  hck_eq : ckData.key = List.ofFn ck
  hver : ¬ 256 ≤ (protoSessionVersion sd).toNat
  hpq : PqVecOk pqCap pqBuf sd.pqRatchetState

private theorem OtrMid.hsk32 {pqBuf : BitVec 64} {pqCap : Nat} (c : OtrMid ab sretPtr pqBuf sd pqCap) : c.ch.senderRatchetKeyPrivate.length = 32 := by simp [c.hsk_eq]
private theorem OtrMid.hck32 {pqBuf : BitVec 64} {pqCap : Nat} (c : OtrMid ab sretPtr pqBuf sd pqCap) : c.ckData.key.length = 32 := by simp [c.hck_eq]
private theorem OtrMid.hsc_some {pqBuf : BitVec 64} {pqCap : Nat} (c : OtrMid ab sretPtr pqBuf sd pqCap) :
    sd.senderChain.bind protoSenderChainDecode = some ⟨⟨c.srPk, ⟨⟨clampScalarBytes c.ch.senderRatchetKeyPrivate, by simp [clampScalarBytes, c.hsk32]⟩⟩⟩, ⟨CryptoGames.HKDF.bytesToKey32 c.ckData.key, c.ckData.index⟩⟩ := by
  simp [protoSenderChainDecode, curveKeyPairDecode, protoChainKeyDecode, c.hsender, c.hdes, c.hsk32, c.hck, c.hck32]
private theorem OtrMid.hafter {pqBuf : BitVec 64} {pqCap : Nat} (c : OtrMid ab sretPtr pqBuf sd pqCap) : otrSessionAfter sd = { sd with pqRatchetState := [] } := by simp [otrSessionAfter, c.hsc_some]
private theorem otr_close_sd_of {opt : Option DefsLayout.ProtoChainData} (hsd344 : statePtr.toNat + 344 ≤ 2 ^ 64) (hsender : sd.senderChain = opt) :
    (RustVecU8Own m.Block (statePtr + 0x78#64) .full sd.pqRatchetState ∗ OptProtoChainOwn m.Block (statePtr + 0x90#64) .full opt ∗
     ptsToU32 (statePtr + 0x148#64) .full sd.sessionVersion ∗ OtrSessRest m.Block statePtr sd) ⊢ SessionStructureOwn m.Block statePtr .full sd := by
  have hc := session_otr_close m.Block statePtr sd sd.pqRatchetState hsd344; have heq : { sd with pqRatchetState := sd.pqRatchetState } = sd := by cases sd; rfl
  rw [heq] at hc; rwa [← hsender]
private theorem ab0_common_uninit {pqBuf : BitVec 64} {pqCap : Nat} (locPk : PublicKey) (c : OtrMid ab sretPtr pqBuf sd pqCap) :
    (AbLoc0_72 (ab 0) locPk ∗ AbCk72_112 (ab 0) sd c.ckData c.ck ∗ ptsToU64 (ab 0 + 112#64) .full pqBuf ∗ ptsToU64 (ab 0 + 120#64) .full (BitVec.ofNat 64 pqCap) ∗
     AbSr128_159 (ab 0) c.srPk c.sk ∗ AbLoc159_176 (ab 0) locPk ∗ AbCk216_232 (ab 0) c.ck) ⊢ |==> (ptsToUninit (ab 0) 176 ∗ ptsToUninit (ab 0 + 216#64) 16) := by
  refine bupd_pull (abLoc0_72_uninit (ab 0) locPk) (by sep_perm) (bupd_pull (abCk72_112_uninit (ab 0) sd c.ckData c.ck) (by sep_perm)
    (bupd_pull (abSr128_159_uninit (ab 0) c.srPk c.sk) (by sep_perm) (bupd_pull (abLoc159_176_uninit (ab 0) locPk) (by sep_perm) (bupd_pull (abCk216_232_uninit (ab 0) c.ck) (by sep_perm) ?_))))
  exact bupd_pull (show (ptsToUninit (ab 0) 72 ∗ ptsToUninit (ab 0 + 72#64) 40 ∗ ptsToU64 (ab 0 + 112#64) .full pqBuf ∗ ptsToU64 (ab 0 + 120#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToUninit (ab 0 + 128#64) 31 ∗ ptsToUninit (ab 0 + 159#64) 17) ⊢ |==> ptsToUninit (ab 0) 176 by prog_reclaim) (by sep_perm) (Entails.trans (by sep_perm) (AtomSep.bupd_intro _))
private abbrev OtrPost20Frame {pqBuf : BitVec 64} {pqCap : Nat} (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) (locPk : PublicKey) (c : OtrMid ab sretPtr pqBuf sd pqCap) : SepProp :=
  ptsTo sretPtr .full c.sret0 ∗ PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ m.Heap pa sa ∗ cst120 pl ∗
  AbLoc0_72 (ab 0) locPk ∗ AbCk72_112 (ab 0) sd c.ckData c.ck ∗ ptsToU64 (ab 0 + 112#64) .full pqBuf ∗ ptsToU64 (ab 0 + 120#64) .full (BitVec.ofNat 64 pqCap) ∗
  AbSr128_159 (ab 0) c.srPk c.sk ∗ AbLoc159_176 (ab 0) locPk ∗ Ab20Uninit (ab 0) ∗ AbCk216_232 (ab 0) c.ck
private abbrev otrBlk24Args {pqBuf : BitVec 64} {pqCap : Nat} (ab : AllocaId → BitVec 64) (sretPtr statePtr : BitVec 64) (c : OtrMid ab sretPtr pqBuf sd pqCap) : List Val :=
  [.int .w64 sretPtr, .int .w64 (ab 0 + 288#64), .int .w64 statePtr, .int .w64 (w64 c.srPk.bytes.get 15), .int .w64 (w64 c.srPk.bytes.get 7),
   .int .w64 (BitVec.zeroExtend 64 (c.sk 31)), .int .w64 (BitVec.zeroExtend 64 (c.sk 0)), .int .w64 (w64 c.sk 7), .int .w64 (w64 c.sk 15), .int .w64 (w64 c.sk 23), .int .w64 (w64 c.ck 7)]
private abbrev locPack06 (locPk : PublicKey) : BitVec 64 :=
  BitVec.zeroExtend 64 (w32 locPk.bytes.get 0) ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (w16 locPk.bytes.get 4) ||| BitVec.zeroExtend 32 (locPk.bytes.get 6) <<< 16) <<< 32

private theorem otr_blk34 {pqBuf : BitVec 64} {pqCap : Nat} (locPk : PublicKey) (c : OtrMid ab sretPtr pqBuf sd pqCap) (pad54 : List (BitVec 8)) (hpad54 : pad54.length = 54)
    (hloc : PublicKey.deserialize sd.localIdentityPublic = .ok locPk) (hrem : protoRemoteIkDecode sd.remoteIdentityPublic = .ok none) :
    (OtrPost20Frame m ab sretPtr sd pa sa locPk c ∗ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗
      ptsToU8 (ab 0 + 232#64) .full 0#8 ∗ ptsToU8 (ab 0 + 233#64) .full 0#8 ∗ ptsTo (ab 0 + 234#64) .full pad54) ⊢ otrBlk m ab sretPtr statePtr sd pa sa 24 (otrBlk24Args ab sretPtr statePtr c) := by
  have hextr : otrExtract sd = .error (.invalidSessionStructure .missingRemoteIdentity) := by simp [otrExtract, c.hsc_some, c.hver, decodeIdentityKey, hloc, Except.map, hrem]
  dsimp only [OtrPost20Frame, Ab20Uninit]
  have hp54 := ptsTo_split_take (p := ab 0 + 234#64) (k := 32) (by omega) (by omega) (bs := pad54)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp54; sep_rw [hp54]
  obtain ⟨pf, hpf⟩ := TripleRatchetV1Common.list_eq_ofFn_32 (bs := pad54.take 32) (by simp [hpad54])
  rw [hpf, TripleRatchetV1Common.ptsTo_split_rem (ab 0 + 234#64) .full pf]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
  refine wpOps_demote (show (ptsToU8 (ab 0 + 232#64) .full 0#8 ∗ ptsToU8 (ab 0 + 233#64) .full 0#8 ∗ ptsToU32 (ab 0 + 234#64) .full (w32 pf 0) ∗ AtomSep.ptsToU16 (ab 0 + 238#64) .full (w16 pf 4)) ⊢ |==> ptsToUninit (ab 0 + 232#64) 8 by
    rw [bv64_shift (ab 0) 233#64 232#64 1#64 rfl, bv64_shift (ab 0) 234#64 232#64 2#64 rfl, bv64_shift (ab 0) 238#64 232#64 6#64 rfl]; prog_reclaim) (by sep_perm) ?_
  rw [symAddr_otr m statePtr sd 10]; prog_steps_block; simp only [ptsTo_val64, ptsTo_val16]
  set b24 := leBytes64 (otrSymAddr pl 10) ++ leBytes64 27#64 ++ leBytes64 (w64 pf 22)
  have h240_j := TripleRatchetV1Common.ptsTo_join_u64_3 (ab 0 + 240#64) (otrSymAddr pl 10) 27#64 (w64 pf 22)
  have h240_r := TripleRatchetV1Common.ptsTo_reslice_b24 (ab 0 + 240#64) b24 (by simp [b24]); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h240_j h240_r
  refine Entails.trans (show _ ⊢ (ptsToU64 (ab 0 + 240#64) .full (otrSymAddr pl 10) ∗ ptsToU64 (ab 0 + 248#64) .full 27#64 ∗ ptsToU64 (ab 0 + 256#64) .full (w64 pf 22)) ∗ _ by sep_perm) ?_
  rw [h240_j, h240_r]
  have hs : ptsTo sretPtr .full c.sret0 = ptsTo sretPtr .full (c.sret0.take 16) ∗ ptsTo (sretPtr + 16#64) .full ((c.sret0.drop 16).take 22) ∗ ptsTo (sretPtr + 38#64) .full ((c.sret0.drop 38).take 18) ∗ ptsTo (sretPtr + 56#64) .full (c.sret0.drop 56) := by
    rw [ptsTo_split_take (bs := c.sret0) (k := 16) (by simp [c.hsret0]) (by simp [c.hsret0]), ptsTo_split_take (bs := c.sret0.drop 16) (k := 22) (by simp [c.hsret0]) (by simp [c.hsret0]), ptsTo_split_take (bs := (c.sret0.drop 16).drop 22) (k := 18) (by simp [c.hsret0]) (by simp [c.hsret0])]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  sep_rw [hs]; prog_steps_block
  refine wpOps_demote (demote_full (sretPtr + 16#64) ((c.sret0.drop 16).take 22) 22 (by simp [c.hsret0])) (by sep_perm) ?_
  prog_alloca_split (sretPtr + 16#64) into [4, 2, 8, 8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block; rw [symAddr_cst120]; dsimp only [cst120]; prog_steps_block; prog_steps_block
  set out40 := leBytes32 (word32OfBytesLE (b24.take 4) 0) ++ leBytes16 (word16OfBytesLE ((b24.drop 4).take 2) 0) ++ leBytes64 (word64OfBytesLE ((b24.drop 6).take 8) 0) ++ leBytes64 (word64OfBytesLE ((b24.drop 14).take 8) 0) ++ (c.sret0.drop 38).take 18
  have hjoin := TripleRatchetV1Common.ptsTo_join_b36_pl40 (sretPtr + 16#64) (word32OfBytesLE (b24.take 4) 0) (word16OfBytesLE ((b24.drop 4).take 2) 0) (word64OfBytesLE ((b24.drop 6).take 8) 0) (word64OfBytesLE ((b24.drop 14).take 8) 0) ((c.sret0.drop 38).take 18) (by simp [c.hsret0])
  refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsTo_val64, ptsTo_val32, ptsTo_val16] at hjoin ⊢; dsimp only [cst120, out40]; sep_rw [hjoin]; sep_perm)
    (otr_blk32 .missingRemoteIdentity c.hbnd c.hsret200 c.hpq hextr (c.sret0.take 16) out40 (c.sret0.drop 56) (by simp [c.hsret0]) (by simp [out40, c.hsret0]) (by simp [c.hsret0]) ?_)
  refine bupd_pull (ab0_common_uninit locPk c) (by sep_perm) ?_
  have hb24_len : b24.length = 24 := (by simp [b24]); have hdrop22 : (b24.drop 22).length = 2 := (by simp [hb24_len]); have hdrop32 : (pad54.drop 32).length = 22 := (by simp [hpad54]); prog_reclaim

private def Ab25Hold (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (statePtr pqBuf : BitVec 64) (sd : ProtoSessionData) (pa sa pqCap : Nat)
    (locPk : PublicKey) (remIk : CryptoGames.LibsignalSession.IdentityKey) (ckData : DefsLayout.ProtoChainKeyData) (ck : Fin 32 → BitVec 8) (locPack714 : BitVec 64) (pad22 : List (BitVec 8)) : SepProp :=
  SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗ PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ m.Heap pa sa ∗ cst120 pl ∗
  ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.zeroExtend 64 (w16 locPk.bytes.get 13)) ∗
  ptsToU64 (ab 0 + 24#64) .full (BitVec.zeroExtend 64 (locPk.bytes.get 7)) ∗ ptsToU64 (ab 0 + 40#64) .full locPack714 ∗
  ptsToU64 (ab 0 + 48#64) .full (w64 remIk.publicKey.bytes.get 6) ∗ ptsToU64 (ab 0 + 56#64) .full (w64 remIk.publicKey.bytes.get 14) ∗
  ptsToU64 (ab 0 + 64#64) .full (w64 locPk.bytes.get 15) ∗ ptsToU64 (ab 0 + 80#64) .full (w64 ck 4) ∗ ptsToUninit (ab 0 + 88#64) 4 ∗
  ptsToU32 (ab 0 + 92#64) .full (w32 ck 0) ∗ ptsToU32 (ab 0 + 96#64) .full (protoSessionVersion sd) ∗ ptsToU32 (ab 0 + 100#64) .full ckData.index ∗
  ptsToU64 (ab 0 + 104#64) .full (w64 ck 15) ∗ AbLoc159_176 (ab 0) locPk ∗ ptsToUninit (ab 0 + 176#64) 4 ∗ ptsToUninit (ab 0 + 180#64) 2 ∗
  ptsToUninit (ab 0 + 182#64) 2 ∗ ptsToUninit (ab 0 + 184#64) 4 ∗ ptsToUninit (ab 0 + 188#64) 4 ∗ ptsToUninit (ab 0 + 202#64) 6 ∗
  ptsToUninit (ab 0 + 214#64) 2 ∗ ptsTo (ab 0 + 280#64) .full (pad22.drop 14)
private def Sret25Done (sretPtr pqBuf : BitVec 64) (pqCap : Nat) (sd : ProtoSessionData) (srPk : PublicKey)
    (remIk : CryptoGames.LibsignalSession.IdentityKey) (sk ck : Fin 32 → BitVec 8) (pad7 : List (BitVec 8)) : SepProp :=
  ptsToU64 sretPtr .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (sretPtr + 8#64) .full pqBuf ∗ ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
  ptsTo (sretPtr + 24#64) .full [srPk.bytes.get 0, srPk.bytes.get 1, srPk.bytes.get 2] ∗ ptsToU32 (sretPtr + 27#64) .full (word32OfBytesLE [srPk.bytes.get 3, srPk.bytes.get 4, srPk.bytes.get 5, srPk.bytes.get 6] 0) ∗
  ptsToU64 (sretPtr + 31#64) .full (w64 srPk.bytes.get 7) ∗ ptsToU64 (sretPtr + 39#64) .full (w64 srPk.bytes.get 15) ∗ ptsToU64 (sretPtr + 47#64) .full (w64 srPk.bytes.get 23) ∗
  ptsToU8 (sretPtr + 55#64) .full (srPk.bytes.get 31) ∗ ptsToU8 (sretPtr + 56#64) .full (sk 0 &&& 248#8) ∗ ptsToU32 (sretPtr + 57#64) .full (w32 sk 1) ∗
  AtomSep.ptsToU16 (sretPtr + 61#64) .full (w16 sk 5) ∗ ptsToU8 (sretPtr + 87#64) .full ((sk 31 &&& 127#8) ||| 64#8) ∗
  ptsToU32 (sretPtr + 120#64) .full (w32 remIk.publicKey.bytes.get 0) ∗ AtomSep.ptsToU16 (sretPtr + 124#64) .full (w16 remIk.publicKey.bytes.get 4) ∗
  AtomSep.ptsToU16 (sretPtr + 172#64) .full (w16 ck 20) ∗ ptsToU8 (sretPtr + 174#64) .full (ck 22) ∗ ptsToU64 (sretPtr + 175#64) .full (w64 ck 23) ∗
  ptsToU8 (sretPtr + 183#64) .full (ck 31) ∗ ptsTo (sretPtr + 193#64) .full pad7
private def Sret26Uninit (sretPtr : BitVec 64) : SepProp :=
  ptsToUninit (sretPtr + 63#64) 24 ∗ ptsToUninit (sretPtr + 88#64) 32 ∗ ptsToUninit (sretPtr + 126#64) 46 ∗ ptsToUninit (sretPtr + 184#64) 9

private def Ab26Live (p : BitVec 64) (sd : ProtoSessionData) (locPk : PublicKey) (remIk : CryptoGames.LibsignalSession.IdentityKey) (ckData : DefsLayout.ProtoChainKeyData) (ck : Fin 32 → BitVec 8) : SepProp :=
  ptsToU64 (p + 40#64) .full (w64 locPk.bytes.get 7) ∗ ptsToU64 (p + 48#64) .full (w64 remIk.publicKey.bytes.get 6) ∗ ptsToU64 (p + 56#64) .full (w64 remIk.publicKey.bytes.get 14) ∗
  ptsToU64 (p + 64#64) .full (w64 locPk.bytes.get 15) ∗ ptsToU64 (p + 80#64) .full (w64 ck 4) ∗ ptsToU32 (p + 92#64) .full (w32 ck 0) ∗
  ptsToU32 (p + 96#64) .full (protoSessionVersion sd) ∗ ptsToU32 (p + 100#64) .full ckData.index ∗ ptsToU64 (p + 104#64) .full (w64 ck 15) ∗
  ptsToU64 (p + 160#64) .full (w64 locPk.bytes.get 23) ∗ ptsToU8 (p + 168#64) .full (locPk.bytes.get 31) ∗ ptsToU64 (p + 232#64) .full (w64 remIk.publicKey.bytes.get 22) ∗ AtomSep.ptsToU16 (p + 240#64) .full (w16 remIk.publicKey.bytes.get 30)

set_option maxHeartbeats 400000 in
private theorem otr_blk26 {pqBuf : BitVec 64} {pqCap : Nat} (locPk : PublicKey) (remIk : CryptoGames.LibsignalSession.IdentityKey)
    (c : OtrMid ab sretPtr pqBuf sd pqCap) (pad7_out : List (BitVec 8)) (hpad7 : pad7_out.length = 7)
    (hloc : PublicKey.deserialize sd.localIdentityPublic = .ok locPk) (hrem : protoRemoteIkDecode sd.remoteIdentityPublic = .ok (some remIk))
    {ab_rest : SepProp} (hab_all : (Ab26Live (ab 0) sd locPk remIk c.ckData c.ck ∗ ab_rest) ⊢ |==> ptsToUninit (ab 0) 288) :
    (Sret25Done sretPtr pqBuf pqCap sd c.srPk remIk c.sk c.ck pad7_out ∗ Sret26Uninit sretPtr ∗ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗
      PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ m.Heap pa sa ∗ cst120 pl ∗ Ab26Live (ab 0) sd locPk remIk c.ckData c.ck ∗ ab_rest) ⊢
    otrBlk m ab sretPtr statePtr sd pa sa 26 [.int .w64 (locPack06 locPk >>> 48), .int .w64 sretPtr, .int .w64 (ab 0 + 288#64), .int .w64 (locPack06 locPk >>> 32), .int .w64 statePtr,
       .int .w64 (w64 c.sk 7), .int .w64 (w64 c.sk 15), .int .w64 (w64 c.sk 23), .int .w64 (locPack06 locPk), .int .w64 (w64 c.ck 7 >>> 40)] := by
  have hextr : otrExtract sd = .ok ⟨⟨c.srPk, ⟨⟨clampScalarBytes c.ch.senderRatchetKeyPrivate, by simp [clampScalarBytes, c.hsk32]⟩⟩⟩,
      ⟨CryptoGames.HKDF.bytesToKey32 c.ckData.key, c.ckData.index⟩, sd.previousCounter, sd.pqRatchetState, BitVec.ofNat 8 (protoSessionVersion sd).toNat, ⟨locPk⟩, remIk⟩ := by
    simp [otrExtract, c.hsc_some, c.hver, decodeIdentityKey, hloc, Except.map, hrem]
  dsimp only [Sret26Uninit, Ab26Live]
  refine Entails.trans (show _ ⊢ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗ _ by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (session_prev_open m.Block statePtr (otrSessionAfter sd))) ?_)
  have hprev_eq : (otrSessionAfter sd).previousCounter = sd.previousCounter := by rw [c.hafter]
  rw [hprev_eq]; prog_alloca_split (sretPtr + 63#64) into [8, 8, 8]; prog_alloca_split (sretPtr + 88#64) into [4, 2, 1, 8, 8, 8, 1]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
  set Done26a : SepProp :=
    ptsTo (sretPtr + 94#64) .full [BitVec.truncate 8 (locPack06 locPk >>> 48)] ∗ ptsTo (sretPtr + 92#64) .full (leBytes16 (BitVec.truncate 16 (locPack06 locPk >>> 32))) ∗
    ptsTo (sretPtr + 95#64) .full (leBytes64 (w64 locPk.bytes.get 7)) ∗ ptsTo (sretPtr + 103#64) .full (leBytes64 (w64 locPk.bytes.get 15)) ∗
    ptsTo (sretPtr + 119#64) .full [locPk.bytes.get 31] ∗ ptsTo (sretPtr + 111#64) .full (leBytes64 (w64 locPk.bytes.get 23)) ∗
    ptsTo (sretPtr + 63#64) .full (leBytes64 (w64 c.sk 7)) ∗ ptsTo (sretPtr + 71#64) .full (leBytes64 (w64 c.sk 15)) ∗
    ptsToU64 (ab 0 + 40#64) .full (w64 locPk.bytes.get 7) ∗ ptsToU64 (ab 0 + 48#64) .full (w64 remIk.publicKey.bytes.get 6) ∗ ptsToU64 (ab 0 + 56#64) .full (w64 remIk.publicKey.bytes.get 14) ∗
    ptsToU64 (ab 0 + 64#64) .full (w64 locPk.bytes.get 15) ∗ ptsToU64 (ab 0 + 160#64) .full (w64 locPk.bytes.get 23) ∗ ptsToU8 (ab 0 + 168#64) .full (locPk.bytes.get 31)
  refine Entails.trans (show _ ⊢ Done26a ∗ _ by dsimp only [Done26a]; sep_perm) ?_; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_alloca_split (sretPtr + 134#64) into [8, 8, 2, 4, 8, 2, 1, 4, 1]; prog_alloca_split (sretPtr + 184#64) into [8, 1]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block; prog_steps_block; dsimp only [Done26a, otrBlkPost]
  have hclose_prev : (ptsToU32 (statePtr + 0x14c#64) .full sd.previousCounter ∗ OtrSessNoPrev m.Block statePtr (otrSessionAfter sd)) ⊢ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) := by rw [← hprev_eq]; exact session_prev_close m.Block statePtr (otrSessionAfter sd)
  have hsr7 := TripleRatchetV1Common.ptsTo_split_7b_hi (sretPtr + 24#64) .full (c.srPk.bytes.get 0) (c.srPk.bytes.get 1) (c.srPk.bytes.get 2) (c.srPk.bytes.get 3) (c.srPk.bytes.get 4) (c.srPk.bytes.get 5) (c.srPk.bytes.get 6)
  have hsr_join := (TripleRatchetV1Common.ptsTo_split_rk (sretPtr + 24#64) .full c.srPk.bytes.get).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd, b7, ← pk_bytes_ofFn c.srPk] at hsr7 hsr_join; rw [hsr7, AtomSep.sepConj_assoc] at hsr_join
  have hsk_join : (ptsToU8 (sretPtr + 56#64) .full (c.sk 0 &&& 248#8) ∗ ptsToU32 (sretPtr + 57#64) .full (w32 c.sk 1) ∗ AtomSep.ptsToU16 (sretPtr + 61#64) .full (w16 c.sk 5) ∗
      ptsToU64 (sretPtr + 63#64) .full (w64 c.sk 7) ∗ ptsToU64 (sretPtr + 71#64) .full (w64 c.sk 15) ∗ ptsToU64 (sretPtr + 79#64) .full (w64 c.sk 23) ∗ ptsToU8 (sretPtr + 87#64) .full ((c.sk 31 &&& 127#8) ||| 64#8)) = ptsTo (sretPtr + 56#64) .full (clampScalarBytes c.ch.senderRatchetKeyPrivate) := by
    rw [c.hsk_eq, TripleRatchetV1Common.clampScalarBytes_ofFn]; have h := TripleRatchetV1Common.ptsTo_split_sk_otr (sretPtr + 56#64) .full (fun i : Fin 32 => if i.val = 0 then c.sk 0 &&& 248#8 else if i.val = 31 then (c.sk 31 &&& 127#8) ||| 64#8 else c.sk i); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h.symm
  have hloc_join := (TripleRatchetV1Common.ptsTo_split_loc_out (sretPtr + 88#64) .full locPk.bytes.get).symm; have hrem_join := (TripleRatchetV1Common.ptsTo_split_rem (sretPtr + 120#64) .full remIk.publicKey.bytes.get).symm
  have hck_join := (TripleRatchetV1Common.ptsTo_split_ck_out (sretPtr + 152#64) .full c.ck).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ← pk_bytes_ofFn locPk, ← pk_bytes_ofFn remIk.publicKey] at hloc_join hrem_join hck_join; rw [← c.hck_eq, ← TripleRatchet4.keyToBytes32_bytesToKey32 c.hck32] at hck_join
  have hpack_ok := otr_pack_ok_result m.Block sretPtr pqBuf sd c.ch c.srPk locPk remIk c.ckData pqCap pad7_out c.hsret200 c.hpq c.hsk32 hpad7; rw [← hextr] at hpack_ok
  dsimp only [Sret25Done, locPack06]
  have h184 := ptsTo_u64_insert32 (sretPtr + 184#64) c.ckData.index sd.previousCounter; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h184; sep_rw [h184]
  simp only [ptsTo_val64, ptsTo_val32, ptsTo_val16, ptsTo_val8, ptsTo_le64, ptsTo_le16, ptsTo_le8]
  rw [TripleRatchetV1Common.trunc8_lsr48_loc6_direct, pack_loc06_mid, TripleRatchetV1Common.trunc32_pack_lo, TripleRatchetV1Common.trunc16_lsr40_w64, TripleRatchetV1Common.trunc8_lsr16_lsr40_w64, TripleRatchetV1Common.trunc32_w64_eq, TripleRatchetV1Common.trunc8_lsr32_w64, trunc8_v32]
  sep_apply hclose_prev; sep_rw [hsr_join]; sep_rw [hsk_join]; sep_rw [hloc_join]; sep_rw [hrem_join]; sep_rw [hck_join]; sep_apply hpack_ok
  exact bupd_pull hab_all (by dsimp only [Ab26Live]; sep_perm) (by have hbnd := c.hbnd; prog_reclaim; dsimp only [otrPostRes]; sep_perm)

set_option maxHeartbeats 400000 in
private theorem otr_blk25 {pqBuf : BitVec 64} {pqCap : Nat} (locPk : PublicKey) (remIk : CryptoGames.LibsignalSession.IdentityKey)
    (c : OtrMid ab sretPtr pqBuf sd pqCap) (pad22 : List (BitVec 8)) (hpad22 : pad22.length = 22)
    (hloc : PublicKey.deserialize sd.localIdentityPublic = .ok locPk) (hrem : protoRemoteIkDecode sd.remoteIdentityPublic = .ok (some remIk)) :
    (ptsTo sretPtr .full c.sret0 ∗ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗ PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ m.Heap pa sa ∗ cst120 pl ∗
      AbLoc0_72 (ab 0) locPk ∗ AbCk72_112 (ab 0) sd c.ckData c.ck ∗ ptsToU64 (ab 0 + 112#64) .full pqBuf ∗ ptsToU64 (ab 0 + 120#64) .full (BitVec.ofNat 64 pqCap) ∗
      AbSr128_159 (ab 0) c.srPk c.sk ∗ AbLoc159_176 (ab 0) locPk ∗ ptsToUninit (ab 0 + 176#64) 4 ∗ ptsToUninit (ab 0 + 180#64) 2 ∗ ptsToUninit (ab 0 + 182#64) 2 ∗
      ptsToUninit (ab 0 + 184#64) 4 ∗ ptsToUninit (ab 0 + 188#64) 4 ∗ ptsToU64 (ab 0 + 192#64) .full (w64 remIk.publicKey.bytes.get 22) ∗
      AtomSep.ptsToU16 (ab 0 + 200#64) .full (w16 remIk.publicKey.bytes.get 30) ∗ ptsToUninit (ab 0 + 202#64) 6 ∗ ptsToU32 (ab 0 + 208#64) .full (w32 remIk.publicKey.bytes.get 0) ∗
      AtomSep.ptsToU16 (ab 0 + 212#64) .full (w16 remIk.publicKey.bytes.get 4) ∗ ptsToUninit (ab 0 + 214#64) 2 ∗ AbCk216_232 (ab 0) c.ck ∗
      ptsToU64 (ab 0 + 232#64) .full (speTagBaseWord + 20#64) ∗ ptsToU64 (ab 0 + 240#64) .full (otrSymAddr pl 10) ∗ ptsToU64 (ab 0 + 248#64) .full 27#64 ∗
      ptsToU64 (ab 0 + 256#64) .full (w64 remIk.publicKey.bytes.get 22) ∗ AtomSep.ptsToU16 (ab 0 + 264#64) .full (w16 remIk.publicKey.bytes.get 30) ∗ ptsTo (ab 0 + 266#64) .full pad22) ⊢
    otrBlk m ab sretPtr statePtr sd pa sa 25 [.int .w64 sretPtr, .int .w64 (ab 0 + 288#64), .int .w64 statePtr, .int .w64 (w64 c.srPk.bytes.get 15), .int .w64 (w64 c.srPk.bytes.get 7),
       .int .w64 (BitVec.zeroExtend 64 (c.sk 31)), .int .w64 (BitVec.zeroExtend 64 (c.sk 0)), .int .w64 (w64 c.sk 7), .int .w64 (w64 c.sk 15), .int .w64 (w64 c.sk 23),
       .int .w64 (w64 remIk.publicKey.bytes.get 6), .int .w64 (w64 remIk.publicKey.bytes.get 14), .int .w64 (w64 c.ck 7)] := by
  dsimp only [AbLoc0_72, AbCk72_112]; prog_steps_block
  refine wpOps_demote (show (ptsToU32 (ab 0 + 48#64) .full (BitVec.zeroExtend 32 (locPk.bytes.get 6)) ∗ ptsToUninit (ab 0 + 52#64) 4) ⊢ |==> ptsToUninit (ab 0 + 48#64) 8 by rw [bv64_shift (ab 0) 52#64 48#64 4#64 rfl]; prog_reclaim) (by sep_perm) ?_
  prog_steps_block
  refine wpOps_demote (show ptsToU64 (ab 0 + 8#64) .full (BitVec.zeroExtend 64 (w32 locPk.bytes.get 9)) ⊢ |==> ptsToUninit (ab 0 + 8#64) 8 by prog_reclaim) (by sep_perm) ?_
  prog_alloca_split (ab 0 + 8#64) into [4, 4]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
  refine wpOps_demote (show (ptsToU32 (ab 0 + 40#64) .full (BitVec.zeroExtend 32 (w16 locPk.bytes.get 4)) ∗ ptsToUninit (ab 0 + 44#64) 4) ⊢ |==> ptsToUninit (ab 0 + 40#64) 8 by rw [bv64_shift (ab 0) 44#64 40#64 4#64 rfl]; prog_reclaim) (by sep_perm) ?_
  prog_steps_block
  have hpad22_sp := ptsTo_split_take (p := ab 0 + 266#64) (k := 14) (by omega) (by omega) (bs := pad22); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpad22_sp; sep_rw [hpad22_sp]
  set spe40 := leBytes64 (otrSymAddr pl 10) ++ leBytes64 27#64 ++ leBytes64 (w64 remIk.publicKey.bytes.get 22) ++ leBytes16 (w16 remIk.publicKey.bytes.get 30) ++ pad22.take 14
  have hspe40_j := TripleRatchetV1Common.ptsTo_join_spe40 (ab 0 + 240#64) (otrSymAddr pl 10) 27#64 (w64 remIk.publicKey.bytes.get 22) (w16 remIk.publicKey.bytes.get 30) (pad22.take 14) (by simp [hpad22]); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hspe40_j
  set locPack714 : BitVec 64 := BitVec.zeroExtend 64 (locPk.bytes.get 7) ||| BitVec.zeroExtend 64 (locPk.bytes.get 8) <<< 8 ||| (BitVec.zeroExtend 64 (w32 locPk.bytes.get 9) <<< 16 ||| BitVec.zeroExtend 64 (w16 locPk.bytes.get 13) <<< 48)
  set sk31Clamped : BitVec 32 := ProofLib.V4.bvInsertBits 0 6 (64#32) (BitVec.truncate 32 (BitVec.zeroExtend 64 (c.sk 31)))
  refine Entails.trans (show _ ⊢ Ab25Hold m ab statePtr pqBuf sd pa sa pqCap locPk remIk c.ckData c.ck locPack714 pad22 ∗ _ by
    simp only [ptsTo_val64, ptsTo_val32, locPack714]; dsimp only [Ab25Hold]; sep_perm) ?_
  refine call_drop_spe (tag := 20) (pl40 := spe40) (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) c.hbnd (by decide) (by simp [spe40, hpad22])
    (by dsimp only [spe40]; sep_rw [hspe40_j]; sep_perm) fun _ => ?_
  prog_alloca_split (ab 0 + 232#64) into [8, 2, 38]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [ptsTo_split_take (p := sretPtr) (k := 193) (by simp [c.hsret0]) (by simp [c.hsret0]) (bs := c.sret0)]; prog_steps_block
  refine wpOps_demote (demote_full sretPtr (c.sret0.take 193) 193 (by simp [c.hsret0])) (by sep_perm) ?_
  prog_alloca_split sretPtr into [8, 8, 8, 4, 3, 8, 8, 8, 1, 1, 4, 2, 24, 1, 32, 4, 2, 46, 2, 1, 8, 1, 9]
  refine Entails.trans (show _ ⊢ Sret26Uninit sretPtr ∗ _ by dsimp only [Sret26Uninit]; sep_perm) ?_
  dsimp only [AbSr128_159, AbCk216_232]
  have hsr7_lo := TripleRatchetV1Common.ptsTo_split_7b_lo (ab 0 + 152#64) .full (c.srPk.bytes.get 0) (c.srPk.bytes.get 1) (c.srPk.bytes.get 2) (c.srPk.bytes.get 3) (c.srPk.bytes.get 4) (c.srPk.bytes.get 5) (c.srPk.bytes.get 6)
  have hsr7_hi := TripleRatchetV1Common.ptsTo_split_7b_hi (ab 0 + 152#64) .full (c.srPk.bytes.get 0) (c.srPk.bytes.get 1) (c.srPk.bytes.get 2) (c.srPk.bytes.get 3) (c.srPk.bytes.get 4) (c.srPk.bytes.get 5) (c.srPk.bytes.get 6)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsr7_lo hsr7_hi; dsimp only [b7] at *; sep_rw [hsr7_lo]; prog_steps_block
  refine Entails.trans (show _ ⊢ (ptsToU32 (ab 0 + 152#64) .full (word32OfBytesLE [c.srPk.bytes.get 0, c.srPk.bytes.get 1, c.srPk.bytes.get 2, c.srPk.bytes.get 3] 0) ∗ ptsTo (ab 0 + 156#64) .full [c.srPk.bytes.get 4, c.srPk.bytes.get 5, c.srPk.bytes.get 6]) ∗ _ by sep_perm) ?_
  rw [← hsr7_lo, hsr7_hi]; prog_steps_block
  sep_rw [(by rw [ProofLib.V4.Tactics.val_encodeLE_w32, TripleRatchetV1Common.le32_eq]; simpa [BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_split_take (p := sretPtr + 24#64) (k := 3) (by simp) (by simp) (bs := [c.srPk.bytes.get 0, c.srPk.bytes.get 1, c.srPk.bytes.get 2, c.srPk.bytes.get 3]) : ptsTo (sretPtr + 24#64) .full (Val.encodeLE .w32 (.int .w32 (word32OfBytesLE [c.srPk.bytes.get 0, c.srPk.bytes.get 1, c.srPk.bytes.get 2, c.srPk.bytes.get 3] 0))) = ptsTo (sretPtr + 24#64) .full [c.srPk.bytes.get 0, c.srPk.bytes.get 1, c.srPk.bytes.get 2] ∗ ptsTo (sretPtr + 27#64) .full [c.srPk.bytes.get 3])]
  refine wpOps_demote (show (ptsTo (sretPtr + 27#64) .full [c.srPk.bytes.get 3] ∗ ptsToUninit (sretPtr + 28#64) 3) ⊢ |==> ptsToUninit (sretPtr + 27#64) 4 by rw [bv64_shift sretPtr 28#64 27#64 1#64 rfl]; prog_reclaim) (by sep_perm) ?_
  set Done25a : SepProp :=
    ptsTo (ab 0 + 240#64) .full (leBytes16 (w16 remIk.publicKey.bytes.get 30)) ∗ ptsTo (ab 0 + 232#64) .full (leBytes64 (w64 remIk.publicKey.bytes.get 22)) ∗
    ptsTo (sretPtr + 124#64) .full (leBytes16 (w16 remIk.publicKey.bytes.get 4)) ∗ ptsTo (sretPtr + 120#64) .full (leBytes32 (w32 remIk.publicKey.bytes.get 0)) ∗
    ptsTo (sretPtr + 172#64) .full (leBytes16 (BitVec.truncate 16 (w64 c.ck 15 >>> 40))) ∗ ptsTo (sretPtr + 24#64) .full [c.srPk.bytes.get 0, c.srPk.bytes.get 1, c.srPk.bytes.get 2] ∗
    Sret26Uninit sretPtr ∗ ptsTo (sretPtr + 193#64) .full (c.sret0.drop 193) ∗ Ab25Hold m ab statePtr pqBuf sd pa sa pqCap locPk remIk c.ckData c.ck locPack714 pad22 ∗
    ptsToU64 (ab 0 + 32#64) .full (locPack06 locPk) ∗ ptsToU64 (ab 0 + 192#64) .full (w64 remIk.publicKey.bytes.get 22) ∗ AtomSep.ptsToU16 (ab 0 + 200#64) .full (w16 remIk.publicKey.bytes.get 30) ∗
    ptsToU32 (ab 0 + 208#64) .full (w32 remIk.publicKey.bytes.get 0) ∗ AtomSep.ptsToU16 (ab 0 + 212#64) .full (w16 remIk.publicKey.bytes.get 4) ∗
    ptsTo (ab 0 + 152#64) .full [c.srPk.bytes.get 0, c.srPk.bytes.get 1, c.srPk.bytes.get 2] ∗ ptsToU32 (ab 0 + 155#64) .full (word32OfBytesLE [c.srPk.bytes.get 3, c.srPk.bytes.get 4, c.srPk.bytes.get 5, c.srPk.bytes.get 6] 0) ∗ ptsToUninit (ab 0 + 242#64) 38
  refine Entails.trans (show _ ⊢ Done25a ∗ _ by simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w32, ProofLib.V4.Tactics.val_encodeLE_w16]; dsimp only [Done25a, locPack06]; sep_perm) ?_; prog_steps 49; prog_term
  refine Entails.trans (by
      dsimp only [Done25a, Ab25Hold, AbLoc159_176, Sret25Done, Ab26Live, locPack714, sk31Clamped]
      simp only [ptsTo_val64, ptsTo_val32, ptsTo_val16, ptsTo_val8, ptsTo_le64, ptsTo_le32, ptsTo_le16]
      rw [clamp_lo_v5, clamp_hi_v5, pack_loc7_14_v5, TripleRatchetV1Common.trunc16_lsr40_w64, TripleRatchetV1Common.trunc8_lsr16_lsr40_w64]; sep_perm)
    (otr_blk26 locPk remIk c (c.sret0.drop 193) (by simp [c.hsret0]) hloc hrem ?_)
  have hdrop14 : (pad22.drop 14).length = 8 := (by simp [hpad22]); dsimp only [Ab26Live]; prog_reclaim

private theorem otr_blk24 {pqBuf : BitVec 64} {pqCap : Nat} (locPk : PublicKey) (remIk : CryptoGames.LibsignalSession.IdentityKey)
    (c : OtrMid ab sretPtr pqBuf sd pqCap) (pad22 : List (BitVec 8)) (hpad22 : pad22.length = 22)
    (hloc : PublicKey.deserialize sd.localIdentityPublic = .ok locPk) (hrem : protoRemoteIkDecode sd.remoteIdentityPublic = .ok (some remIk)) :
    (OtrPost20Frame m ab sretPtr sd pa sa locPk c ∗ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗
      ptsToU8 (ab 0 + 232#64) .full 0#8 ∗ ptsToU8 (ab 0 + 233#64) .full 1#8 ∗ ptsTo (ab 0 + 234#64) .full remIk.publicKey.bytes.toList ∗ ptsTo (ab 0 + 266#64) .full pad22) ⊢
    otrBlk m ab sretPtr statePtr sd pa sa 24 (otrBlk24Args ab sretPtr statePtr c) := by
  dsimp only [OtrPost20Frame, Ab20Uninit]
  rw [pk_bytes_ofFn remIk.publicKey, TripleRatchetV1Common.ptsTo_split_rem (ab 0 + 234#64) .full remIk.publicKey.bytes.get]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
  refine wpOps_demote (show (ptsToU8 (ab 0 + 232#64) .full 0#8 ∗ ptsToU8 (ab 0 + 233#64) .full 1#8 ∗
      ptsToU32 (ab 0 + 234#64) .full (w32 remIk.publicKey.bytes.get 0) ∗ AtomSep.ptsToU16 (ab 0 + 238#64) .full (w16 remIk.publicKey.bytes.get 4)) ⊢ |==> ptsToUninit (ab 0 + 232#64) 8 by
    rw [bv64_shift (ab 0) 233#64 232#64 1#64 rfl, bv64_shift (ab 0) 234#64 232#64 2#64 rfl, bv64_shift (ab 0) 238#64 232#64 6#64 rfl]; prog_reclaim) (by sep_perm) ?_
  rw [symAddr_otr m statePtr sd 10]; prog_steps 5
  refine Entails.trans ?_ (otr_blk25 locPk remIk c pad22 hpad22 hloc hrem)
  simp only [ptsTo_val64, ptsTo_val32, ptsTo_val16]
  rw [show (9223372036854775816#64 + 12#64 : BitVec 64) = speTagBaseWord + 20#64 from rfl]; sep_perm

private def AbLoc232_288 (p : BitVec 64) (locPk : PublicKey) (pad7 : List (BitVec 8)) : SepProp :=
  ptsToU8 (p + 232#64) .full 0#8 ∗ ptsToU32 (p + 233#64) .full (w32 locPk.bytes.get 0) ∗ AtomSep.ptsToU16 (p + 237#64) .full (w16 locPk.bytes.get 4) ∗
  ptsToU8 (p + 239#64) .full (locPk.bytes.get 6) ∗ ptsToU8 (p + 240#64) .full (locPk.bytes.get 7) ∗ ptsToU8 (p + 241#64) .full (locPk.bytes.get 8) ∗
  ptsToU32 (p + 242#64) .full (w32 locPk.bytes.get 9) ∗ AtomSep.ptsToU16 (p + 246#64) .full (w16 locPk.bytes.get 13) ∗
  ptsToU64 (p + 248#64) .full (w64 locPk.bytes.get 15) ∗ ptsToU64 (p + 256#64) .full (w64 locPk.bytes.get 23) ∗
  ptsToU8 (p + 264#64) .full (locPk.bytes.get 31) ∗ ptsTo (p + 265#64) .full pad7 ∗ ptsToUninit (p + 272#64) 16
private theorem abLoc232_288_uninit (p : BitVec 64) (locPk : PublicKey) (pad7 : List (BitVec 8)) (hpad7 : pad7.length = 7) :
    AbLoc232_288 p locPk pad7 ⊢ |==> ptsToUninit (p + 232#64) 56 := by
  dsimp only [AbLoc232_288]
  rw [bv64_shift p 233#64 232#64 1#64 rfl, bv64_shift p 237#64 232#64 5#64 rfl, bv64_shift p 239#64 232#64 7#64 rfl, bv64_shift p 240#64 232#64 8#64 rfl,
    bv64_shift p 241#64 232#64 9#64 rfl, bv64_shift p 242#64 232#64 10#64 rfl, bv64_shift p 246#64 232#64 14#64 rfl, bv64_shift p 248#64 232#64 16#64 rfl,
    bv64_shift p 256#64 232#64 24#64 rfl, bv64_shift p 264#64 232#64 32#64 rfl, bv64_shift p 265#64 232#64 33#64 rfl, bv64_shift p 272#64 232#64 40#64 rfl]; prog_reclaim

private theorem otr_blk20 {pqBuf : BitVec 64} {pqCap : Nat} (locPk : PublicKey) (c : OtrMid ab sretPtr pqBuf sd pqCap)
    (pad7 : List (BitVec 8)) (hab : OtrAbPred ab) (hpad7 : pad7.length = 7) (hloc : PublicKey.deserialize sd.localIdentityPublic = .ok locPk)
    {ab_159_216 : SepProp} (h159_216 : ab_159_216 ⊢ |==> ptsToUninit (ab 0 + 159#64) 57) :
    (ptsTo sretPtr .full c.sret0 ∗ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗
      PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ m.Heap pa sa ∗ cst120 pl ∗
      ptsToUninit (ab 0) 72 ∗ AbCk72_112 (ab 0) sd c.ckData c.ck ∗ ptsToU64 (ab 0 + 112#64) .full pqBuf ∗
      ptsToU64 (ab 0 + 120#64) .full (BitVec.ofNat 64 pqCap) ∗ AbSr128_159 (ab 0) c.srPk c.sk ∗ ab_159_216 ∗ AbCk216_232 (ab 0) c.ck ∗ AbLoc232_288 (ab 0) locPk pad7) ⊢
    otrBlk m ab sretPtr statePtr sd pa sa 20
      [.int .w64 sretPtr, .int .w64 (ab 0 + 288#64), .int .w64 statePtr, .int .w64 (w64 c.srPk.bytes.get 15), .int .w64 (w64 c.srPk.bytes.get 7),
       .int .w64 (BitVec.zeroExtend 64 (c.sk 31)), .int .w64 (BitVec.zeroExtend 64 (c.sk 0)), .int .w64 (w64 c.sk 7), .int .w64 (w64 c.sk 15),
       .int .w64 (w64 c.sk 23), .int .w64 (BitVec.zeroExtend 64 (locPk.bytes.get 8)), .int .w64 (w64 c.ck 7)] := by
  have hrem_after : (otrSessionAfter sd).remoteIdentityPublic = sd.remoteIdentityPublic := by rw [c.hafter]
  refine Entails.trans (show _ ⊢ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗ _ by sep_perm)
    (Entails.trans (AtomSep.sepConj_mono_left _ TripleRatchetV1Common.sessionStructureOwn_remIk_len_lt) ?_)
  rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun hrem_len63 => ?_
  dsimp only [AbLoc232_288]; prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 4, 4, 4, 4, 8, 8]; prog_steps_block
  refine wpOps_demote h159_216 (by sep_perm) ?_
  prog_alloca_split (ab 0 + 159#64) into [1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 2, 6, 4, 2, 2]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret_bupd (P := otrProg) (ext := otrExt m statePtr sd) (cfg := { tlsBase := 0#64 }) (onExit := onExit)
    (sym := 9) (cc := 2) (sretPtr := ab 0 + 232#64) (xs := [statePtr])
    (preFn := fun s xs => ⌜s = ab 0 + 232#64 ∧ xs = [statePtr] ∧ (ab 0 + 232#64).toNat % 8 = 0 ∧ (ab 0 + 232#64).toNat + 56 ≤ 2 ^ 64 ∧ (otrSessionAfter sd).remoteIdentityPublic.length < 2 ^ 63⌝ ∗ ptsToUninit (ab 0 + 232#64) 56 ∗ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd))
    (postFn := fun _ _ => RemoteIkExactResultOwn pl (ab 0 + 232#64) .full (protoRemoteIkDecode (otrSessionAfter sd).remoteIdentityPublic) ∗ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd))
    (F := OtrPost20Frame m ab sretPtr sd pa sa locPk c)
    rfl ⟨ab 0 + 232#64, rfl⟩ (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl ?_ ?_
  · rw [pure_eq_emp ⟨rfl, rfl, ab0_232_align8 hab c.hbnd, ab0_off_bound_of c.hbnd (by omega), hrem_len63⟩, emp_sepConj]
    simp only [ptsTo_val64, ptsTo_val32, ptsTo_val8]; dsimp only [OtrPost20Frame, AbLoc0_72, AbLoc159_176, Ab20Uninit]
    exact bupd_pull (abLoc232_288_uninit (ab 0) locPk pad7 hpad7) (by dsimp only [AbLoc232_288]; sep_perm) (Entails.trans (by sep_perm) (AtomSep.bupd_intro _))
  · rw [hrem_after]; cases hrem : protoRemoteIkDecode sd.remoteIdentityPublic with
    | error eRem =>
      have hextr : otrExtract sd = .error (.invalidSessionStructure .missingRemoteIdentity) := by simp [otrExtract, c.hsc_some, c.hver, decodeIdentityKey, hloc, Except.map, hrem]
      refine Entails.trans (show _ ⊢ RemoteIkExactResultOwn pl (ab 0 + 232#64) .full (.error eRem) ∗ _ by sep_perm) ?_
      dsimp only [RemoteIkExactResultOwn, OtrPost20Frame, Ab20Uninit]; refine sep_unpack fun pad7r => sep_unpack_pure fun tail32 ⟨_, hpad7r, htail32⟩ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [sret_split_16_16_24 sretPtr c.sret0 c.hsret0]
      prog_steps_block; prog_steps_block; rw [symAddr_cst120]; dsimp only [cst120]; prog_steps 2
      refine wpOps_demote (demote_full (sretPtr + 16#64) ((c.sret0.drop 16).take 16) 16 (by simp [c.hsret0])) (by sep_perm) ?_
      prog_alloca_split (sretPtr + 16#64) into [8, 8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block; prog_steps_block
      set out40 := leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) ++ leBytes64 27#64 ++ (c.sret0.drop 32).take 24
      have hjoin := TripleRatchetV1Common.ptsTo_join_pair64_pad24 (sretPtr + 16#64) (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) 27#64 ((c.sret0.drop 32).take 24) (by simp [c.hsret0])
      refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsTo_val64] at hjoin ⊢; dsimp only [cst120, out40]; sep_rw [hjoin]; sep_perm)
        (otr_blk32 .missingRemoteIdentity c.hbnd c.hsret200 c.hpq hextr (c.sret0.take 16) out40 (c.sret0.drop 56) (by simp [c.hsret0]) (by simp [out40, c.hsret0]) (by simp [c.hsret0]) ?_)
      exact bupd_pull (ab0_common_uninit locPk c) (by sep_perm) (by prog_reclaim)
    | ok optRem =>
      cases optRem with
      | none =>
        refine Entails.trans (show _ ⊢ RemoteIkExactResultOwn pl (ab 0 + 232#64) .full (.ok none) ∗ _ by sep_perm) ?_
        dsimp only [RemoteIkExactResultOwn]; refine sep_unpack_pure fun pad54 ⟨_, hpad54⟩ => ?_
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps 3; prog_term
        exact Entails.trans (by sep_perm) (otr_blk34 locPk c pad54 hpad54 hloc hrem)
      | some remIk =>
        refine Entails.trans (show _ ⊢ RemoteIkExactResultOwn pl (ab 0 + 232#64) .full (.ok (some remIk)) ∗ _ by sep_perm) ?_
        dsimp only [RemoteIkExactResultOwn, IdentityKeyAt, PublicKeyAt]; refine sep_unpack_pure fun pad22 ⟨_, hpad22⟩ => ?_
        rw [pure_eq_emp (by simpa [BitVec.add_assoc, BitVec.reduceAdd] using ab0_off_bound_of c.hbnd (off := 234) (len := 32) (by omega)), emp_sepConj]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps 3; prog_term
        exact Entails.trans (by sep_perm) (otr_blk24 locPk remIk c pad22 hpad22 hloc hrem)

private theorem otr_blk16 {pqBuf : BitVec 64} {pqCap : Nat} (c : OtrMid ab sretPtr pqBuf sd pqCap) (hab : OtrAbPred ab)
    {sessNoLoc ab_159_216 ab_232_272 : SepProp}
    (hsessClose : (RustVecU8Own m.Block statePtr .full sd.localIdentityPublic ∗ sessNoLoc) ⊢ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd))
    (h159_216 : ab_159_216 ⊢ |==> ptsToUninit (ab 0 + 159#64) 57) (h232_40 : ab_232_272 ⊢ |==> ptsToUninit (ab 0 + 232#64) 40) :
    (ptsTo sretPtr .full c.sret0 ∗ RustVecU8Own m.Block statePtr .full sd.localIdentityPublic ∗ sessNoLoc ∗
      PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ m.Heap pa sa ∗ cst120 pl ∗
      ptsToUninit (ab 0) 128 ∗ AbSr128_159 (ab 0) c.srPk c.sk ∗ ab_159_216 ∗ AbCk216_232 (ab 0) c.ck ∗ ab_232_272 ∗ ptsToUninit (ab 0 + 272#64) 16) ⊢
    otrBlk m ab sretPtr statePtr sd pa sa 16
      [.int .w64 pqBuf, .int .w64 sretPtr, .int .w64 (ab 0 + 288#64), .int .w64 (BitVec.zeroExtend 64 (protoSessionVersion sd)), .int .w64 statePtr,
       .int .w64 (w64 c.srPk.bytes.get 15), .int .w64 (w64 c.srPk.bytes.get 7), .int .w64 (BitVec.zeroExtend 64 (c.sk 31)), .int .w64 (BitVec.zeroExtend 64 (c.sk 0)),
       .int .w64 (w64 c.sk 7), .int .w64 (w64 c.sk 15), .int .w64 (w64 c.sk 23), .int .w64 (BitVec.ofNat 64 pqCap), .int .w64 (w64 c.ck 4),
       .int .w64 (BitVec.ofNat 64 sd.pqRatchetState.length), .int .w64 (w64 c.ck 15), .int .w64 (BitVec.zeroExtend 64 c.ckData.index),
       .int .w64 (BitVec.zeroExtend 64 (w32 c.ck 0)), .int .w64 (w64 c.ck 7)] := by
  refine open_vec_pull m.Block statePtr sd.localIdentityPublic (by sep_perm) fun capLoc bufLoc hloc24 hloc_le hloc_cap hloc_nz hloc_bnd => ?_
  prog_alloca_split (ab 0) into [72, 8, 8, 4, 4, 4, 4, 8, 8, 8]; prog_steps_block; simp only [ptsTo_val64, ptsTo_val32]
  refine Entails.trans (show _ ⊢ AbCk72_112 (ab 0) sd c.ckData c.ck ∗ _ by dsimp only [AbCk72_112]; sep_perm) ?_
  refine call_deser (Or.inr rfl) ⟨hloc_le, hloc_cap, hloc_nz, hloc_bnd⟩ (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) c.hbnd h232_40 (by sep_perm) ?_
  sep_apply (TripleRatchetV1Common.vec_open_close (block := m.Block) statePtr capLoc bufLoc sd.localIdentityPublic ⟨hloc24, hloc_le, hloc_cap, hloc_nz, hloc_bnd⟩); sep_apply hsessClose
  cases hloc : PublicKey.deserialize sd.localIdentityPublic with
  | error eLoc =>
    have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by simp [otrExtract, c.hsc_some, c.hver, decodeIdentityKey, hloc, Except.map]
    refine Entails.trans (show _ ⊢ CurvePubKeyResultOwn (ab 0 + 232#64) .full (.error eLoc) ∗ _ by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (curvePubKeyResultOwn_err_split (ab 0 + 232#64) eLoc)) ?_)
    refine sep_unpack fun pad7 => sep_unpack fun b8 => sep_unpack fun b9 => sep_unpack fun tail6 => sep_unpack_pure fun d24 ⟨hpad7, htail6, hd24⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps 5; prog_term; prog_alloca_split (ab 0 + 272#64) into [8, 8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have h232_16 : (ptsToU8 (ab 0 + 240#64) .full b8 ∗ (ptsToU8 (ab 0 + 232#64) .full 1#8 ∗ ptsTo (ab 0 + 233#64) .full pad7 ∗ ptsToU8 (ab 0 + 241#64) .full b9 ∗ ptsTo (ab 0 + 242#64) .full tail6)) ⊢ |==> ptsToUninit (ab 0 + 232#64) 16 := by
      rw [bv64_shift (ab 0) 233#64 232#64 1#64 rfl, bv64_shift (ab 0) 240#64 232#64 8#64 rfl, bv64_shift (ab 0) 241#64 232#64 9#64 rfl, bv64_shift (ab 0) 242#64 232#64 10#64 rfl]; prog_reclaim
    refine Entails.trans (by simp only [ptsTo_le64]; sep_perm) (otr_blk17 .missingSenderChain b8 b9 c.sret0 d24 c.hbnd c.hsret200 c.hsret0 hd24 c.hpq hextr h232_16 ?_)
    exact bupd_pull (abCk72_112_uninit (ab 0) sd c.ckData c.ck) (by sep_perm) (bupd_pull (abSr128_159_uninit (ab 0) c.srPk c.sk) (by sep_perm)
      (bupd_pull h159_216 (by sep_perm) (bupd_pull (abCk216_232_uninit (ab 0) c.ck) (by sep_perm) (by prog_reclaim))))
  | ok locPk =>
    refine open_pk_ok (ab 0 + 232#64) locPk (by simpa [BitVec.add_assoc, BitVec.reduceAdd] using ab0_off_bound_of c.hbnd (off := 233) (len := 32) (by omega)) (by sep_perm) fun pad7 hpad7 => ?_
    rw [TripleRatchetV1Common.ptsTo_split_loc_in (ab 0 + 232#64 + 1#64) .full locPk.bytes.get]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps 5; prog_term
    exact Entails.trans (by dsimp only [AbLoc232_288]; sep_perm) (otr_blk20 locPk c pad7 hab hpad7 hloc h159_216)

private theorem otr_blk7 (ch : DefsLayout.ProtoChainData) (srPk : PublicKey) (ckData : DefsLayout.ProtoChainKeyData)
    (sk : Fin 32 → BitVec 8) (sret0 : List (BitVec 8))
    (hbnd : (ab 0).toNat + 288 ≤ 2 ^ 64) (hab : OtrAbPred ab) (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) (hsret0 : sret0.length = 200)
    (hsender : sd.senderChain = some ch) (hdes : PublicKey.deserialize ch.senderRatchetKey = .ok srPk)
    (hsk_eq : ch.senderRatchetKeyPrivate = List.ofFn sk) (hck : ch.chainKey = some ckData) (hck32 : ckData.key.length = 32)
    (hsd344 : statePtr.toNat + 344 ≤ 2 ^ 64) (capCk : Nat) (bufCk : BitVec 64) (hcapCk_nz : capCk ≠ 0) (scRest : SepProp)
    (hscClose : (ptsToU64 (statePtr + 216#64) .full (BitVec.ofNat 64 capCk) ∗ ptsToU64 (statePtr + 224#64) .full bufCk ∗
        ptsToU64 (statePtr + 232#64) .full 32#64 ∗ PqTail m.Block capCk bufCk ckData.key ∗ ptsToU32 (statePtr + 240#64) .full ckData.index ∗ scRest) ⊢ OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (some ch))
    {ab_192_201 ab_232_288 : SepProp} (h192 : ab_192_201 ⊢ |==> ptsToUninit (ab 0 + 192#64) 9) (h232 : ab_232_288 ⊢ |==> ptsToUninit (ab 0 + 232#64) 56) :
    (ptsTo sretPtr .full sret0 ∗ RustVecU8Own m.Block (statePtr + 0x78#64) .full sd.pqRatchetState ∗
      ptsToU64 (statePtr + 216#64) .full (BitVec.ofNat 64 capCk) ∗ ptsToU64 (statePtr + 224#64) .full bufCk ∗ ptsToU64 (statePtr + 232#64) .full 32#64 ∗
      PqTail m.Block capCk bufCk ckData.key ∗ ptsToU32 (statePtr + 240#64) .full ckData.index ∗ scRest ∗
      ptsToU32 (statePtr + 0x148#64) .full sd.sessionVersion ∗ OtrSessRest m.Block statePtr sd ∗ m.Heap pa sa ∗ cst120 pl ∗
      ptsToUninit (ab 0) 128 ∗ AbSr128_159 (ab 0) srPk sk ∗ ptsToUninit (ab 0 + 159#64) 33 ∗ ptsToUninit (ab 0 + 201#64) 31 ∗ ab_232_288 ∗ ab_192_201) ⊢
    otrBlk m ab sretPtr statePtr sd pa sa 7
      [.int .w64 sretPtr, .int .w64 (ab 0 + 288#64), .int .w64 statePtr, .int .w64 (w64 srPk.bytes.get 15), .int .w64 (w64 srPk.bytes.get 7),
       .int .w64 (BitVec.zeroExtend 64 (sk 31)), .int .w64 (BitVec.zeroExtend 64 (sk 0)), .int .w64 (w64 sk 7), .int .w64 (w64 sk 15), .int .w64 (w64 sk 23)] := by
  have hsk32 : ch.senderRatchetKeyPrivate.length = 32 := by simp [hsk_eq]
  have hsc_some : sd.senderChain.bind protoSenderChainDecode = some ⟨⟨srPk, ⟨⟨clampScalarBytes ch.senderRatchetKeyPrivate, by simp [clampScalarBytes, hsk32]⟩⟩⟩, ⟨CryptoGames.HKDF.bytesToKey32 ckData.key, ckData.index⟩⟩ := by
    simp [protoSenderChainDecode, curveKeyPairDecode, protoChainKeyDecode, hsender, hdes, hsk32, hck, hck32]
  have hafter : otrSessionAfter sd = { sd with pqRatchetState := [] } := by simp [otrSessionAfter, hsc_some]
  refine open_vec_pull m.Block (statePtr + 0x78#64) sd.pqRatchetState (by sep_perm) fun pqCap pqBuf hpq24 hpq_le hpq_cap hpq_nz hpq_bnd => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hck_tail : PqTail m.Block capCk bufCk ckData.key = (ptsTo bufCk .full ckData.key ∗ ptsToUninit (bufCk + 32#64) (capCk - 32) ∗ m.Block bufCk capCk) := by
    dsimp only [PqTail]; simp only [hcapCk_nz, ↓reduceIte, hck32]
  obtain ⟨ck, hck_list⟩ := TripleRatchetV1Common.list_eq_ofFn_32 hck32
  have hck_split := TripleRatchetV1Common.ptsTo_split_loc_out bufCk .full ck; rw [← hck_list] at hck_split
  sep_rw [hck_tail]; sep_rw [hck_split]
  set U : SepProp := ptsTo sretPtr .full sret0 ∗ PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗
    ptsToU64 (statePtr + 216#64) .full (BitVec.ofNat 64 capCk) ∗ ptsToU64 (statePtr + 232#64) .full 32#64 ∗ ptsToUninit (bufCk + 32#64) (capCk - 32) ∗ m.Block bufCk capCk ∗
    scRest ∗ OtrSessRest m.Block statePtr sd ∗ m.Heap pa sa ∗ cst120 pl ∗ ptsToUninit (ab 0) 128 ∗ AbSr128_159 (ab 0) srPk sk ∗ ptsToUninit (ab 0 + 159#64) 33 ∗ ab_192_201
  refine Entails.trans (show _ ⊢ U ∗ _ by dsimp only [U]; sep_perm) ?_; prog_steps_block
  refine wpOps_demote h232 (by sep_perm) ?_
  prog_alloca_split (ab 0 + 232#64) into [2, 1, 8, 29, 16]; prog_alloca_split (ab 0 + 201#64) into [15, 8, 1, 7]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block; simp only [ptsTo_val64, ptsTo_val16, ptsTo_val8]
  have hck11 := TripleRatchetV1Common.ptsTo_reslice_ck11 (ab 0 + 232#64) (ck 4) (ck 5) (ck 6) (ck 7) (ck 8) (ck 9) (ck 10) (ck 11) (ck 12) (ck 13) (ck 14)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hck11
  refine Entails.trans (show _ ⊢ (AtomSep.ptsToU16 (ab 0 + 232#64) .full (word16OfBytesLE [ck 4, ck 5] 0) ∗ ptsToU8 (ab 0 + 234#64) .full (ck 6) ∗ ptsToU64 (ab 0 + 235#64) .full (word64OfBytesLE [ck 7, ck 8, ck 9, ck 10, ck 11, ck 12, ck 13, ck 14] 0)) ∗ _ by sep_perm) ?_
  rw [hck11]; prog_steps_block
  refine wpOps_demote (show (ptsToU64 (statePtr + 120#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (statePtr + 128#64) .full pqBuf) ⊢ |==> ptsToUninit (statePtr + 120#64) 16 by rw [bv64_shift statePtr 128#64 120#64 8#64 rfl]; prog_reclaim) (by sep_perm) ?_
  prog_steps_block; dsimp only [U]; rw [ptsTo_pq_empty16]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsTo_val64, ptsTo_val8]
  rw [show (if (sd.sessionVersion == 0#32) = true then 2#32 else sd.sessionVersion) = protoSessionVersion sd by dsimp only [protoSessionVersion]; by_cases h0 : sd.sessionVersion = 0#32 <;> simp [h0]]
  have hpq_empty := TripleRatchetV1Common.pack_empty_vec_u8 (block := m.Block) (statePtr + 0x78#64) hpq24; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpq_empty
  have hclose_after : (RustVecU8Own m.Block (statePtr + 0x78#64) .full [] ∗ OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (some ch) ∗
      ptsToU32 (statePtr + 0x148#64) .full sd.sessionVersion ∗ OtrSessRest m.Block statePtr sd) ⊢ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) := by
    rw [hafter, ← hsender]; exact session_otr_close m.Block statePtr sd [] hsd344
  sep_rw [hck_split.symm]; sep_rw [hck_tail.symm]; sep_apply hscClose; sep_apply hpq_empty
  by_cases hver : 256 ≤ (protoSessionVersion sd).toNat
  · have hbr_f : BitVec.ule (protoSessionVersion sd) 255#32 = false := by simp only [BitVec.ule, decide_eq_false_iff_not]; bv_omega
    simp only [hbr_f, Bool.false_eq_true, ↓reduceIte]
    have hextr : otrExtract sd = .error (.invalidSessionStructure .versionTooLarge) := by simp [otrExtract, hsc_some, hver]
    sep_rw [sret_split_16_16_24 sretPtr sret0 hsret0]; prog_steps_block
    refine wpOps_demote (demote_full (sretPtr + 16#64) ((sret0.drop 16).take 16) 16 (by simp [hsret0])) (by sep_perm) ?_
    prog_alloca_split (sretPtr + 16#64) into [1, 4, 2, 1, 8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [symAddr_otr m statePtr sd 3]; prog_steps_block; rw [symAddr_cst120]; dsimp only [cst120]; prog_steps 7; prog_term
    have hj8 := ptsTo_join_1_4_2_1 (sretPtr + 16#64) (otrSymAddr pl 3)
    have hpair := TripleRatchetV1Common.ptsTo_join_pair64_pad24 (sretPtr + 16#64) (otrSymAddr pl 3) 26#64 ((sret0.drop 32).take 24) (by simp [hsret0])
    refine Entails.trans (by simp only [ProofLib.V4.Tactics.val_encodeLE_w8, ProofLib.V4.Tactics.val_encodeLE_w32, ProofLib.V4.Tactics.val_encodeLE_w16, ProofLib.V4.Tactics.val_encodeLE_w64, BitVec.add_assoc, BitVec.reduceAdd] at hj8 hpair ⊢; dsimp only [cst120]; rw [ptsTo_le64]; sep_rw [hj8]; sep_rw [hpair]; sep_apply hclose_after; sep_perm)
      (otr_blk32 .versionTooLarge hbnd hsret200 ⟨hpq_le, hpq_cap, hpq_nz, hpq_bnd⟩ hextr (sret0.take 16) (leBytes64 (otrSymAddr pl 3) ++ leBytes64 26#64 ++ (sret0.drop 32).take 24) (sret0.drop 56) (by simp [hsret0]) (by simp [hsret0]) (by simp [hsret0]) ?_)
    exact bupd_pull (abSr128_159_uninit (ab 0) srPk sk) (by sep_perm) (bupd_pull h192 (by sep_perm) (by prog_reclaim))
  · have hbr_t : BitVec.ule (protoSessionVersion sd) 255#32 = true := by simp only [BitVec.ule, decide_eq_true_eq]; bv_omega
    simp only [hbr_t, ↓reduceIte]
    have hsess_nl : (RustVecU8Own m.Block statePtr .full sd.localIdentityPublic ∗ (OtrSessRestNoLoc m.Block statePtr sd ∗ RustVecU8Own m.Block (statePtr + 0x78#64) .full [] ∗
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (some ch) ∗ ptsToU32 (statePtr + 0x148#64) .full sd.sessionVersion)) ⊢ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) :=
      Entails.trans (by dsimp only [OtrSessRest]; sep_perm) hclose_after
    have h159_216 : (ptsToUninit (ab 0 + 159#64) 33 ∗ ab_192_201 ∗ ptsToUninit (ab 0 + 201#64) 15) ⊢ |==> ptsToUninit (ab 0 + 159#64) 57 :=
      bupd_pull h192 (by sep_perm) (by rw [bv64_shift (ab 0) 192#64 159#64 33#64 rfl, bv64_shift (ab 0) 201#64 159#64 42#64 rfl]; prog_reclaim)
    have h232_40 : (ptsToU64 (ab 0 + 232#64) .full (w64 ck 4) ∗ ptsTo (ab 0 + 240#64) .full [ck 12, ck 13, ck 14] ∗ ptsToUninit (ab 0 + 243#64) 29) ⊢ |==> ptsToUninit (ab 0 + 232#64) 40 := by
      rw [bv64_shift (ab 0) 240#64 232#64 8#64 rfl, bv64_shift (ab 0) 243#64 232#64 11#64 rfl]; prog_reclaim
    refine Entails.trans ?_ (otr_blk16 ⟨ch, srPk, ckData, sk, ck, sret0, hbnd, hsret200, hsret0, hsender, hdes, hsk_eq, hck, hck_list, hver, ⟨hpq_le, hpq_cap, hpq_nz, hpq_bnd⟩⟩ hab hsess_nl h159_216 h232_40)
    dsimp only [OtrSessRest, AbCk216_232, w64]; sep_perm

set_option maxHeartbeats 400000 in
private theorem otr_blk5 (ch : DefsLayout.ProtoChainData) (srPk : PublicKey) (sret0 : List (BitVec 8))
    (hbnd : (ab 0).toNat + 288 ≤ 2 ^ 64) (hab : OtrAbPred ab) (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) (hsret0 : sret0.length = 200)
    (hsender : sd.senderChain = some ch) (hdes : PublicKey.deserialize ch.senderRatchetKey = .ok srPk)
    (hsk32 : ch.senderRatchetKeyPrivate.length = 32) (hsd344 : statePtr.toNat + 344 ≤ 2 ^ 64) (hsc104 : (statePtr + 0x90#64).toNat + 104 ≤ 2 ^ 64)
    (capSk : Nat) (bufSk : BitVec 64) (hskVec : (statePtr + 168#64).toNat + 24 ≤ 2 ^ 64 ∧ PqVecOk capSk bufSk ch.senderRatchetKeyPrivate)
    {ab_232_288 : SepProp} (h232 : ab_232_288 ⊢ |==> ptsToUninit (ab 0 + 232#64) 56) :
    (ptsTo sretPtr .full sret0 ∗ RustVecU8Own m.Block (statePtr + 0x78#64) .full sd.pqRatchetState ∗
      RustVecU8Own m.Block (statePtr + 0x90#64) .full ch.senderRatchetKey ∗ ptsToU64 (statePtr + 168#64) .full (BitVec.ofNat 64 capSk) ∗
      ptsToU64 (statePtr + 176#64) .full bufSk ∗ ptsToU64 (statePtr + 184#64) .full 32#64 ∗ PqTail m.Block capSk bufSk ch.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn m.Block (statePtr + 192#64) .full ch.messageKeys ∗ OptProtoChainKeyOwn m.Block (statePtr + 216#64) .full ch.chainKey ∗
      ptsToU32 (statePtr + 0x148#64) .full sd.sessionVersion ∗ OtrSessRest m.Block statePtr sd ∗ m.Heap pa sa ∗ cst120 pl ∗
      ptsToUninit (ab 0) 152 ∗ ptsTo (ab 0 + 152#64) .full (b7 srPk.bytes.get) ∗ ptsToUninit (ab 0 + 159#64) 33 ∗
      ptsToU64 (ab 0 + 192#64) .full (w64 srPk.bytes.get 23) ∗ ptsToU8 (ab 0 + 200#64) .full (srPk.bytes.get 31) ∗ ptsToUninit (ab 0 + 201#64) 31 ∗ ab_232_288) ⊢
    otrBlk m ab sretPtr statePtr sd pa sa 5 [.int .w64 sretPtr, .int .w64 (ab 0 + 288#64), .int .w64 statePtr, .int .w64 (w64 srPk.bytes.get 15), .int .w64 (w64 srPk.bytes.get 7)] := by
  have hcapSk_nz : capSk ≠ 0 := by have := hskVec.2.1; omega
  obtain ⟨skFn, hsk_list⟩ := TripleRatchetV1Common.list_eq_ofFn_32 hsk32
  have hsk_tail : PqTail m.Block capSk bufSk ch.senderRatchetKeyPrivate = (ptsTo bufSk .full ch.senderRatchetKeyPrivate ∗ ptsToUninit (bufSk + 32#64) (capSk - 32) ∗ m.Block bufSk capSk) := by
    dsimp only [PqTail]; simp only [hcapSk_nz, ↓reduceIte, hsk32]
  have hsk_split := TripleRatchetV1Common.ptsTo_split_sk_otr bufSk .full skFn; rw [← hsk_list] at hsk_split
  have hrepack_sk := TripleRatchetV1Common.vec_open_close (block := m.Block) (statePtr + 168#64) capSk bufSk ch.senderRatchetKeyPrivate hskVec
  simp only [hsk32, BitVec.add_assoc, BitVec.reduceAdd] at hrepack_sk
  have hclose_sd := otr_close_sd_of (m := m) (statePtr := statePtr) hsd344 hsender
  have hpack_sc := TripleRatchetV1Common.pack_opt_sc_some (block := m.Block) (statePtr + 0x90#64) ch hsc104; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_sc
  prog_alloca_split (ab 0) into [128, 4, 2, 2, 8, 1, 7]; sep_rw [hsk_tail]; sep_rw [hsk_split]
  cases hck : ch.chainKey with
  | none =>
    have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by simp [otrExtract, protoSenderChainDecode, curveKeyPairDecode, protoChainKeyDecode, hsender, hdes, hsk32, hck]
    have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, protoSenderChainDecode, curveKeyPairDecode, protoChainKeyDecode, hsender, hdes, hsk32, hck]
    refine Entails.trans (show _ ⊢ OptProtoChainKeyOwn m.Block (statePtr + 216#64) .full none ∗ _ by sep_perm) ?_
    dsimp only [OptProtoChainKeyOwn]; refine sep_unpack_pure fun tail24 hck_none => ?_
    prog_steps_block; simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]; prog_steps_block; rw [hck] at hpack_sc
    refine Entails.trans (by
        simp only [ptsTo_val64, ptsTo_val32, ptsTo_val16, ptsTo_val8]
        sep_rw [hsk_split.symm]; sep_rw [hsk_tail.symm]; sep_apply hrepack_sk; sep_apply (TripleRatchetV1Common.pack_opt_ck_none (block := m.Block) (statePtr + 216#64) tail24 hck_none); sep_apply hpack_sc; sep_apply hclose_sd; sep_perm)
      (otr_blk15 .missingSenderChain _ sret0 hbnd hsret200 hsret0 hextr hafter ?_)
    exact bupd_pull h232 (by sep_perm) (by prog_reclaim)
  | some ckData =>
    refine Entails.trans (show _ ⊢ OptProtoChainKeyOwn m.Block (statePtr + 216#64) .full (some ckData) ∗ _ by sep_perm) ?_
    dsimp only [OptProtoChainKeyOwn]; refine sep_unpack_pure fun pad4 hck_pad => ?_
    refine open_vec_pull m.Block (statePtr + 216#64) ckData.key (by sep_perm) fun capCk bufCk hck24 hck_le hck_cap hck_nz hck_bnd => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
    have hck_ne : (BitVec.ofNat 64 capCk + 1#64 == 0#64) = false := by simp only [beq_eq_false_iff_ne]; bv_omega
    simp only [hck_ne, Bool.false_eq_true, ↓reduceIte]; prog_steps_block
    have hck_pack := TripleRatchetV1Common.pack_opt_ck_some (block := m.Block) (statePtr + 216#64) capCk bufCk ckData pad4 hck_pad ⟨hck24, hck_le, hck_cap, hck_nz, hck_bnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hck_pack; rw [hck] at hpack_sc
    by_cases hckLen32 : ckData.key.length = 32
    · simp only [show (BitVec.ofNat 64 ckData.key.length != 32#64) = false by simp [hckLen32], Bool.false_eq_true, ↓reduceIte]
      have hscClose : (ptsToU64 (statePtr + 216#64) .full (BitVec.ofNat 64 capCk) ∗ ptsToU64 (statePtr + 224#64) .full bufCk ∗ ptsToU64 (statePtr + 232#64) .full 32#64 ∗
          PqTail m.Block capCk bufCk ckData.key ∗ ptsToU32 (statePtr + 240#64) .full ckData.index ∗
          (RustVecU8Own m.Block (statePtr + 0x90#64) .full ch.senderRatchetKey ∗ RustVecU8Own m.Block (statePtr + 168#64) .full ch.senderRatchetKeyPrivate ∗
           VecProtoMessageKeyOwn m.Block (statePtr + 192#64) .full ch.messageKeys ∗ ptsTo (statePtr + 244#64) .full pad4)) ⊢ OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (some ch) := by
        simp only [hckLen32] at hck_pack; sep_apply hck_pack; sep_apply hpack_sc; sep_perm
      refine Entails.trans (by simp only [hckLen32, ptsTo_val64, ptsTo_val32, ptsTo_val16, ptsTo_val8]; dsimp only [AbSr128_159]; sep_rw [hsk_split.symm]; sep_rw [hsk_tail.symm]; sep_apply hrepack_sk; sep_perm)
        (otr_blk7 ch srPk ckData skFn sret0 hbnd hab hsret200 hsret0 hsender hdes hsk_list hck hckLen32 hsd344 capCk bufCk (by omega) _ hscClose ?_ h232)
      rw [bv64_shift (ab 0) 200#64 192#64 8#64 rfl]; prog_reclaim
    · have hckLen_ne : (BitVec.ofNat 64 ckData.key.length != 32#64) = true := by simp only [bne_iff_ne, ne_eq]; bv_omega
      simp only [hckLen_ne, ↓reduceIte]
      have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by simp [otrExtract, protoSenderChainDecode, curveKeyPairDecode, protoChainKeyDecode, hsender, hdes, hsk32, hck, hckLen32]
      have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, protoSenderChainDecode, curveKeyPairDecode, protoChainKeyDecode, hsender, hdes, hsk32, hck, hckLen32]
      prog_steps_block
      refine Entails.trans (by simp only [ptsTo_val64, ptsTo_val32, ptsTo_val16, ptsTo_val8]; sep_rw [hsk_split.symm]; sep_rw [hsk_tail.symm]; sep_apply hrepack_sk; sep_apply hck_pack; sep_apply hpack_sc; sep_apply hclose_sd; sep_perm)
        (otr_blk15 .missingSenderChain _ sret0 hbnd hsret200 hsret0 hextr hafter ?_)
      exact bupd_pull h232 (by sep_perm) (by prog_reclaim)

end Stages

private theorem otr_wp_entry {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) (args : List Val) :
    (otrEntryV4Spec m sretPtr statePtr sd pa sa).pre args ⊢
      wpProgCall arm64V4Arch .erased otrProg (otrExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o) otrSymId 0 args ((otrEntryV4Spec m sretPtr statePtr sd pa sa).post args) := by
  dsimp only [otrEntryV4Spec, v4SpecExact]; refine AtomSep.pure_sepConj_elim_left fun hArgs => ?_; subst hArgs; refine AtomSep.pure_sepConj_elim_left fun hsret200 => ?_
  refine Entails.trans (show _ ⊢ ptsToUninit sretPtr 200 ∗ _ by sep_perm)
    (@AtomSep.IPM.ElimUninit.elim_uninit _ _ _ (ProofLib.Arm64.V5.instElimUninitArm64WpProgCall .erased otrProg (otrExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o) otrSymId 0 _ _) sretPtr 200 _ fun sret0 hsret0 => ?_)
  change (ptsTo sretPtr .full sret0 ∗ _) ⊢ _; prog_inline; intro ab hab; dsimp only [otrMidFn] at hab ⊢
  have hma : ProofLib.Core.V5.midAllocaResAux AtomSep.IPM.instIpmLogicAtomSep 0 outgoingTripleRatchetFromSess_l2.allocas ab = (⌜(ab 0).toNat + 288 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 288) := by
    change ⌜(ab 0).toNat + 288 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 288 ∗ emp) = _; rw [AtomSep.sepConj_emp]
  refine Entails.trans (AtomSep.sepConj_mono_right _ (Entails.of_eq hma)) ?_; rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun hbnd => ?_
  refine Entails.trans (show _ ⊢ SessionStructureOwn m.Block statePtr .full sd ∗ _ by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (session_otr_open m.Block statePtr sd)) ?_)
  rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun hsd344 => ?_
  cases hsender : sd.senderChain with
  | none =>
    have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by simp [otrExtract, hsender]
    have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, hsender]
    refine Entails.trans (show _ ⊢ OptProtoChainOwn m.Block (statePtr + 0x90#64) .full none ∗ _ by sep_perm) ?_
    dsimp only [OptProtoChainOwn]; refine sep_unpack_pure fun tail96 hsc => ?_; prog_steps_block
    simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]; prog_steps_block
    refine Entails.trans ?_ (otr_blk10 .missingSenderChain _ _ sret0 hbnd hsret200 hsret0 hextr hafter (AtomSep.bupd_intro _))
    sep_apply (TripleRatchetV1Common.pack_opt_sc_none (block := m.Block) (statePtr + 0x90#64) tail96 hsc)
    sep_apply (otr_close_sd_of (m := m) (statePtr := statePtr) hsd344 hsender); sep_perm
  | some ch =>
    refine Entails.trans (show _ ⊢ OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (some ch) ∗ _ by sep_perm) ?_
    dsimp only [OptProtoChainOwn, ProtoChainOwn]; rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun hsc104 => ?_
    refine open_vec_pull m.Block (statePtr + 0x90#64) ch.senderRatchetKey (by sep_perm) fun capPub bufPub hpub24 hpub_le hpub_cap hpub_nz hpub_bnd => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
    have hpub_ne : (BitVec.ofNat 64 capPub + 1#64 == 0#64) = false := by simp only [beq_eq_false_iff_ne]; bv_omega
    simp only [hpub_ne, Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_alloca_split (ab 0) into [232, 40, 16]
    refine call_deser (Or.inl rfl) ⟨hpub_le, hpub_cap, hpub_nz, hpub_bnd⟩ (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) hbnd
      (AtomSep.bupd_intro _ : ptsToUninit (ab 0 + 232#64) 40 ⊢ |==> ptsToUninit (ab 0 + 232#64) 40) (by sep_perm) ?_
    have hrepack_pub := TripleRatchetV1Common.vec_open_close (block := m.Block) (statePtr + 0x90#64) capPub bufPub ch.senderRatchetKey ⟨hpub24, hpub_le, hpub_cap, hpub_nz, hpub_bnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepack_pub; sep_apply hrepack_pub
    have hclose_sd := otr_close_sd_of (m := m) (statePtr := statePtr) hsd344 hsender
    have hpack_sc := TripleRatchetV1Common.pack_opt_sc_some (block := m.Block) (statePtr + 0x90#64) ch hsc104; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_sc
    cases hdes : PublicKey.deserialize ch.senderRatchetKey with
    | error eSr =>
      have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by simp [otrExtract, protoSenderChainDecode, curveKeyPairDecode, hsender, hdes]
      have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, protoSenderChainDecode, curveKeyPairDecode, hsender, hdes]
      refine Entails.trans (show _ ⊢ CurvePubKeyResultOwn (ab 0 + 232#64) .full (.error eSr) ∗ _ by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (TripleRatchetV1Common.curvePubKeyResultOwn_forget_err (ab 0 + 232#64) eSr)) ?_)
      prog_steps_block; prog_steps_block
      refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_apply hpack_sc; sep_apply hclose_sd; sep_perm)
        (otr_blk10 .missingSenderChain _ _ sret0 hbnd hsret200 hsret0 hextr hafter ?_)
      exact bupd_pull (Entails.rfl : (|==> ptsToUninit (ab 0 + 233#64) 39) ⊢ |==> ptsToUninit (ab 0 + 233#64) 39) (by sep_perm) (by prog_reclaim)
    | ok srPk =>
      refine open_pk_ok (ab 0 + 232#64) srPk (by simpa [BitVec.add_assoc, BitVec.reduceAdd] using ab0_off_bound_of hbnd (off := 233) (len := 32) (by omega)) (by sep_perm) fun pad7 hpad7 => ?_
      prog_steps_block
      refine open_vec_pull m.Block (statePtr + 168#64) ch.senderRatchetKeyPrivate (by sep_perm) fun capSk bufSk hsk24 hsk_le hsk_cap hsk_nz hsk_bnd => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [TripleRatchetV1Common.ptsTo_split_rk (ab 0 + 233#64) .full srPk.bytes.get]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_alloca_split (ab 0) into [152, 4, 3, 33, 8, 1, 31]; dsimp only [b7]; rw [TripleRatchetV1Common.ptsTo_split_7b_lo]; prog_steps_block
      rw [← TripleRatchetV1Common.ptsTo_split_7b_lo, TripleRatchetV1Common.ptsTo_split_7b_hi]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
      simp only [ProofLib.V4.Tactics.val_encodeLE_w32]
      sep_rw [(by rw [TripleRatchetV1Common.le32_eq]; exact (TripleRatchetV1Common.ptsTo_join_off (p := ab 0) (o1 := 152#64) (o2 := 155#64) (a := [srPk.bytes.get 0, srPk.bytes.get 1, srPk.bytes.get 2]) (b := [srPk.bytes.get 3]) (by simp) (by simp)).symm : ptsTo (ab 0 + 152#64) .full (leBytes32 (word32OfBytesLE [srPk.bytes.get 0, srPk.bytes.get 1, srPk.bytes.get 2, srPk.bytes.get 3] 0)) = ptsTo (ab 0 + 152#64) .full [srPk.bytes.get 0, srPk.bytes.get 1, srPk.bytes.get 2] ∗ ptsTo (ab 0 + 155#64) .full [srPk.bytes.get 3])]
      refine wpOps_demote (show (ptsTo (ab 0 + 155#64) .full [srPk.bytes.get 3] ∗ ptsToUninit (ab 0 + 156#64) 3) ⊢ |==> ptsToUninit (ab 0 + 155#64) 4 by rw [bv64_shift (ab 0) 156#64 155#64 1#64 rfl]; prog_reclaim) (by sep_perm) ?_
      prog_steps_block; simp only [ProofLib.V4.Tactics.val_encodeLE_w32]
      sep_rw [(by rw [TripleRatchetV1Common.le32_eq]; exact TripleRatchetV1Common.ptsTo_join_off (p := ab 0) (o1 := 152#64) (o2 := 155#64) (a := [srPk.bytes.get 0, srPk.bytes.get 1, srPk.bytes.get 2]) (b := [srPk.bytes.get 3, srPk.bytes.get 4, srPk.bytes.get 5, srPk.bytes.get 6]) (by simp) (by simp) : ptsTo (ab 0 + 152#64) .full [srPk.bytes.get 0, srPk.bytes.get 1, srPk.bytes.get 2] ∗ ptsTo (ab 0 + 155#64) .full (leBytes32 (word32OfBytesLE [srPk.bytes.get 3, srPk.bytes.get 4, srPk.bytes.get 5, srPk.bytes.get 6] 0)) = ptsTo (ab 0 + 152#64) .full (b7 srPk.bytes.get))]
      by_cases hsk32 : ch.senderRatchetKeyPrivate.length = 32
      · simp only [show (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length != 32#64) = false by simp [hsk32], Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (by simp only [hsk32, ptsTo_val64, ptsTo_val8]; sep_perm)
          (otr_blk5 ch srPk sret0 hbnd hab hsret200 hsret0 hsender hdes hsk32 hsd344 hsc104 capSk bufSk ⟨hsk24, hsk_le, hsk_cap, hsk_nz, hsk_bnd⟩ ?_)
        rw [bv64_shift (ab 0) 233#64 232#64 1#64 rfl, bv64_shift (ab 0) 236#64 232#64 4#64 rfl, bv64_shift (ab 0) 240#64 232#64 8#64 rfl, bv64_shift (ab 0) 248#64 232#64 16#64 rfl,
          bv64_shift (ab 0) 256#64 232#64 24#64 rfl, bv64_shift (ab 0) 264#64 232#64 32#64 rfl, bv64_shift (ab 0) 265#64 232#64 33#64 rfl, bv64_shift (ab 0) 272#64 232#64 40#64 rfl]; prog_reclaim
      · have hsk_ne : (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length != 32#64) = true := by simp only [bne_iff_ne, ne_eq]; bv_omega
        simp only [hsk_ne, ↓reduceIte]
        have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by simp [otrExtract, protoSenderChainDecode, curveKeyPairDecode, hsender, hdes, hsk32]
        have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, protoSenderChainDecode, curveKeyPairDecode, hsender, hdes, hsk32]
        prog_steps_block; simp only [ptsTo_val64, ptsTo_val8]
        have hrepack_sk := TripleRatchetV1Common.vec_open_close (block := m.Block) (statePtr + 168#64) capSk bufSk ch.senderRatchetKeyPrivate ⟨hsk24, hsk_le, hsk_cap, hsk_nz, hsk_bnd⟩
        refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepack_sk; sep_apply hrepack_sk; sep_apply hpack_sc; sep_apply hclose_sd; sep_perm)
          (otr_blk10 .missingSenderChain _ _ sret0 hbnd hsret200 hsret0 hextr hafter ?_)
        prog_reclaim

/-! ## 3. Top-Level `AbiCallOk` Contracts (`P118`) -/

/-- Entry `+0x000 ..` & full `AbiCallOk` parameterized by exact `remote_identity_key`. -/
public theorem otr_from_session_state_of_exact_remote_ik_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (otrSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : otrFromPhysNeed ≤ physNeed := by omega)
    (hslots : otrFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : otrFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr otrFromSessionStateAtom.id) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have _ := hphys; have _ := hslots
  have hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl := Entails.trans hrat (by unfold ProtocolRatchetCoreCtx; sep_cancel)
  have hcst120 : ctx ⊢ cst120 pl := Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (cst16_off120_extract pl))
  have hmcs_176 : 176 ≤ stackNeed - 384 := by unfold otrFromStackNeed at hstack; omega
  have hmcs_free : m.freeStackNeed ≤ stackNeed - 384 := by unfold otrFromStackNeed at hstack; omega
  have hExt := otrExt_sound m statePtr sd (stackNeed - 384) hpl hcore hdrop hlog hrt hm hRemoteIk hlog_align hlog_bnd hmcs_free hmcs_176
  have hAbiV4 := abiCallOk_of_wpProgCall_noTpidr (otrProg_linked m statePtr sd (stackNeed - 384) hpl hcode hExt) (sym := otrSymId) (ccId := 0)
    (cc := outgoingTripleRatchetFromSess_cc) (spec := otrEntryV4Spec m sretPtr statePtr sd physAvail slotsAvail) rfl rfl (otr_wp_entry m sretPtr statePtr sd physAvail slotsAvail)
  refine abiCallOk_absorb_pers hcst120 (AtomSep.AbiCallOk.conseq
    (by simp [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, AtomSep.AbiSpec.frame, otrFromSessionStateSpec, otrStackOf, otrSymId]; unfold otrFromStackNeed at hstack; omega)
    (fun rb => ?_) (fun rb rb' => ?_) hAbiV4)
  · dsimp [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, otrEntryV4Spec, v4SpecExact, AtomSep.AbiSpec.frame, otrFromSessionStateSpec, readCallConvArgs, outgoingTripleRatchetFromSess_cc]
    rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨hx8, hx0, _, hsret200, _, _⟩ => ?_
    rw [pure_eq_emp (by dsimp [ProofLib.Arm64.V4.Arm64Loc.readMachineRegs, ProofLib.Arm64.V4.Arm64Loc.x8, ProofLib.Arm64.V4.Arm64Loc.x0]; exact congrArg₂ (fun a b => [Val.int .w64 a, Val.int .w64 b]) hx8 hx0),
        pure_eq_emp hsret200, emp_sepConj, emp_sepConj]; sep_perm
  · dsimp [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, otrEntryV4Spec, v4SpecExact, AtomSep.AbiSpec.frame, otrFromSessionStateSpec, otrPostRes]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun pa' => ∃ₛ sa', _) physAvail))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
    rw [pure_eq_emp ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩, emp_sepConj]; sep_perm

/-- Self-contained `AbiCallOk` for `P118` (`otrFromSessionStateAtom`) discharging
`SessionState::remote_identity_key` via `Protocol.SessionBuild3`. -/
public theorem otr_from_session_state_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : otrFromPhysNeed ≤ physNeed := by omega)
    (hslots : otrFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : otrFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr otrFromSessionStateAtom.id) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  otr_from_session_state_of_exact_remote_ik_atom_ok m sretPtr statePtr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl hcore hrat hdrop hro hlog hrt hm
    (fun remSret => session_state_remote_ik_exact_sym_ok m.Block remSret statePtr .full
      (otrSessionAfter sd) 176 hpl hcore hsess hdrop hlog (by omega) hlog_align hlog_bnd)
    hlog_align hlog_bnd hphys hslots hstack

/-- Symbol-level `AbiCallOk` for `P118` (`otrFromSessionStateSym`, `hpl.sym_02`). -/
public theorem otr_from_session_state_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : otrFromPhysNeed ≤ physNeed := by omega)
    (hslots : otrFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : otrFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr otrFromSessionStateSym) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr otrFromSessionStateSym = _ from hpl.sym_02]
  exact otr_from_session_state_atom_ok m sretPtr statePtr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed
    hpl hcore hsess hrat hdrop hro hlog hrt hm hlog_align hlog_bnd hphys hslots hstack

/-- Lifts `DefsSpecsHkdf.sessionStateRemoteIkSpec` (when `sd.remoteIdentityPublic` is valid or
empty) to `otrFromSessionStateSpec` without requiring `ProtocolSessionCoreCtx`. -/
public theorem otr_from_session_state_of_remote_ik_spec_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hok : sd.remoteIdentityPublic.isEmpty = true ∨ ∃ ik, decodeIdentityKey sd.remoteIdentityPublic = .ok ik)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIkSpec : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkSpec m.Block remSret statePtr .full (otrSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : otrFromPhysNeed ≤ physNeed := by omega)
    (hslots : otrFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : otrFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr otrFromSessionStateSym) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr otrFromSessionStateSym = _ from hpl.sym_02]
  have hrem_eq : (otrSessionAfter sd).remoteIdentityPublic = sd.remoteIdentityPublic := by
    rcases TripleRatchet4.otr_session_after_eq sd with h | h <;> rw [h]
  exact otr_from_session_state_of_exact_remote_ik_atom_ok m sretPtr statePtr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl hcore hrat hdrop hro hlog hrt hm
    (fun remSret => remote_ik_spec_lift_exact hrem_eq hok (hRemoteIkSpec remSret))
    hlog_align hlog_bnd hphys hslots hstack

end LibsignalBinary.Proofs.Protocol.TripleRatchet9
