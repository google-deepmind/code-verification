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
import ProofLib.Arm64.V5
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5SessionLocalIkDecomp
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Common.FastSep

/-! # `SessionState::local_identity_key` ProofLib V5 Proof (`Protocol.SessionBuild2`, `P069`) -/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionBuild2
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk Reaches CodeAtomLoaded
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add sepExists_intro bupd_intro
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig FnSpecAt fnSpecAt_of_abiCallOk atomVeneersLoaded_of_noVeneers)
open CryptoGames.LibsignalSession (SignalProtocolError PublicKey)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx ProtocolSessionCoreCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord isSpeCopyTag RustVecU8Own PublicKeyAt IdentityKeyAt ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey LocalIkResultOwn)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  publicKeyTryFromSym CurvePubKeyResultOwn publicKeyDeserializeSpec public_key_try_from_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  sessionLocalIkAtom sessionStateLocalIkSym sessionStateLocalIkSpec
  LocalIkExactResultOwn sessionStateLocalIkExactSpec
  deser_cases vec_slice_borrow dropGlueSpeAtom dropGlueSpeCopySpec drop_glue_spe_copy_le27_atom_ok
)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_308Atom)
open GeneratedLean.VDec.ProtoV5SessionLocalIkDecomp (
  protoSessionLocalIk_cc protoSessionLocalIk_ccTable protoSessionLocalIk_hints
  protoSessionLocalIk_l2 protoSessionLocalIk_lowerSoundWith
)
open ProofLib.V4 (Val AllocaId SymId V4CallSpec wpOps wpTerm wpBlockTerm)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx arm64V4Arch aapcs64Sret aapcs64CallConv readCallConvArgs readCallConvRets
  FrameChunksAbLayout allocaRes allocaResAux
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList matchGprList_elim2)
open ProofLib.Core.V5 (MidFn MidProg progArch wpProgCall wpProgCall_enter)
open ProofLib.Arm64.V5 (
  Arm64ExtSound arm64ExtSound_empty arm64ExtSound_withCall
  Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall mkV4SretSpec wpProgOps_call_ext_gpr1
)

private theorem take1_drop_eq_getD {bs : List (BitVec 8)} {k : Nat} (hk : k < bs.length) :
    (bs.drop k).take 1 = [bs.getD k 0#8] := by
  cases h0 : bs.drop k with
  | nil => have := congrArg List.length h0; simp at this; omega
  | cons x xs =>
    have hget : bs[k]? = some x := by
      have := List.getElem?_drop (i := k) (j := 0) (xs := bs)
      simp only [Nat.add_zero, h0, List.getElem?_cons_zero] at this; exact this.symm
    simp [List.getD_eq_getElem?_getD, hget]

private theorem ptsTo_join {a b : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (h : a + BitVec.ofNat 64 bs1.length = b) (hbnd : bs1.length + bs2.length ≤ 2 ^ 64 := by simp_all) :
    (ptsTo a .full bs1 ∗ ptsTo b .full bs2) = ptsTo a .full (bs1 ++ bs2) := by
  subst h; exact (ptsTo_append hbnd).symm

private theorem split32_pk (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsToU8 (p + 8#64) .full (bs.getD 8 0#8) ∗
       ptsToU32 (p + 9#64) .full (word32OfBytesLE bs 9) ∗ ptsToU16 (p + 13#64) .full (word16OfBytesLE bs 13) ∗
       ptsToU64 (p + 15#64) .full (word64OfBytesLE bs 15) ∗ ptsToU64 (p + 23#64) .full (word64OfBytesLE bs 23) ∗
       ptsToU8 (p + 31#64) .full (bs.getD 31 0#8)) := by
  have step : ∀ k m : Nat, bs.drop k = (bs.drop k).take m ++ bs.drop (k + m) := fun k m => by
    conv_lhs => rw [← List.take_append_drop m (bs.drop k), List.drop_drop]
  have hcat : bs = bs.take 8 ++ ((bs.drop 8).take 1 ++ ((bs.drop 9).take 4 ++
      ((bs.drop 13).take 2 ++ ((bs.drop 15).take 8 ++ ((bs.drop 23).take 8 ++ bs.drop 31))))) := by
    rw [← step 23 8, ← step 15 8, ← step 13 2, ← step 9 4, ← step 8 1, List.take_append_drop]
  have h8 : bs.take 8 = leBytes64 (word64OfBytesLE bs 0) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  have h4 : (bs.drop 9).take 4 = leBytes32 (word32OfBytesLE bs 9) := (AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)).symm
  have h2 : (bs.drop 13).take 2 = leBytes16 (word16OfBytesLE bs 13) := (AtomSep.Pure.leBytes16_word16OfBytesLE (by omega)).symm
  have h8b : (bs.drop 15).take 8 = leBytes64 (word64OfBytesLE bs 15) := (AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)).symm
  have h8c : (bs.drop 23).take 8 = leBytes64 (word64OfBytesLE bs 23) := (AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)).symm
  have h1b : bs.drop 31 = [bs.getD 31 0#8] := by
    rw [← List.take_of_length_le (show (bs.drop 31).length ≤ 1 by simp [h])]; exact take1_drop_eq_getD (by omega)
  conv_lhs => rw [hcat, h8, take1_drop_eq_getD (k := 8) (by omega), h4, h2, h8b, h8c, h1b]
  rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
      ptsTo_append (by simp), List.length_singleton,
      ptsTo_append (by simp), AtomSep.Pure.leBytes32_length,
      ptsTo_append (by simp), AtomSep.Pure.leBytes16_length,
      ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
      ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU8, ptsToU16, ptsToU32, ptsToU64]

private theorem ptsToU64_small_split (a : BitVec 64) (b : BitVec 8)
    (hb : leBytes64 (BitVec.zeroExtend 64 b) = [b] ++ ([0#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8])) :
    ptsToU64 a .full (BitVec.zeroExtend 64 b) =
      (ptsToU8 a .full b ∗ ptsToU8 (a + 1#64) .full 0#8 ∗ ptsTo (a + 2#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
  dsimp only [ptsToU64, ptsToU8]
  rw [hb, ptsTo_append (by simp), List.length_singleton, ptsTo_append (by simp), List.length_singleton]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ab1_eq_ab0_add72 {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout protoSessionLocalIk_hints.frameSize protoSessionLocalIk_hints.chunks ab) :
    ab 1 = ab 0 + 72#64 := by
  rcases h with ⟨entrySp, _, rfl⟩
  change entrySp + (-8#64) = (entrySp + (-80#64)) + 72#64; bv_solve

private def localIkSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr publicKeyTryFromSym | 1 => pl.atomAddr dropGlueSpeAtom.id
  | 2 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_308Atom.id
  | 3 => pl.atomAddr sessionLocalIkAtom.id | _ => 0#64

private def localIkStackOf : SymId → Nat | 0 | 1 => 32 | 3 => 112 | _ => 0

private def pkTryFromV4Spec (dq : Dfrac) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4SretSpec 1 2
    (fun sretPtr => fun
      | [slicePtr, len] =>
          ⌜len = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 63 ∧
           sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          ptsToUninit sretPtr 40 ∗ ptsTo slicePtr dq bs
      | _ => ⌜False⌝)
    (fun sretPtr => fun
      | [slicePtr, _] => CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs) ∗ ptsTo slicePtr dq bs
      | _ => ⌜False⌝)

private def dropGlueSpeV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 1
    (fun
      | [selfPtr] =>
          ∃ₛ tag : Nat, ∃ₛ payload40 : List (BitVec 8),
            ⌜selfPtr.toNat + 48 ≤ 2 ^ 64 ∧ tag ≤ 27 ∧ isSpeCopyTag tag = true ∧ payload40.length = 40⌝ ∗
            ptsToU64 selfPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (selfPtr + 8#64) .full payload40
      | _ => ⌜False⌝)
    (fun args _ => match args with | [selfPtr] => ptsToUninit selfPtr 48 | _ => ⌜False⌝)

private def localIkExt (pl : LinkPlacement) (dq : Dfrac) (bs : List (BitVec 8)) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty (localIkSymAddr pl) protoSessionLocalIk_ccTable)
    |>.withCall 0 1 (pkTryFromV4Spec dq bs)) |>.withCall 1 2 dropGlueSpeV4Spec

private def localIkMidFn : MidFn :=
  { fn := protoSessionLocalIk_l2, cc := 0,
    abPred := FrameChunksAbLayout protoSessionLocalIk_hints.frameSize protoSessionLocalIk_hints.chunks }

private def localIkProg : MidProg := MidProg.empty.add 3 localIkMidFn

private def localIkEntryV4Spec (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : V4CallSpec SepProp :=
  mkV4GprSpec 0 2 0
    (fun
      | [sret, self] =>
          ⌜sret = sretPtr ∧ self = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧
           sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ sd.localIdentityPublic.length < 2 ^ 63⌝ ∗
          ptsToUninit sretPtr 56 ∗ SessionStructureOwn block selfPtr dq sd
      | _ => ⌜False⌝)
    (fun _ _ =>
      LocalIkExactResultOwn pl sretPtr .full (decodeIdentityKey sd.localIdentityPublic) ∗
      SessionStructureOwn block selfPtr dq sd)

private theorem localIkExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    Arm64ExtSound onExit ctx (localIkExt pl dq bs) localIkStackOf .sysv := by
  let sig0 : CallSig := { argLocs := [.x ⟨0, by decide⟩, .x ⟨1, by decide⟩, .sret], retLocs := [], stackNeed := 32, flavor := .sysv }
  have hCall0 : Arm64ExtSound onExit ctx
      ((Arm64EnvCtx.empty (localIkSymAddr pl) protoSessionLocalIk_ccTable).withCall 0 1 (pkTryFromV4Spec dq bs))
      localIkStackOf .sysv := by
    refine arm64ExtSound_withCall (arm64ExtSound_empty _ _ _) (cc := aapcs64Sret 2) (sig := sig0) rfl rfl ?_
    apply fnSpecAt_of_abiCallOk
    change AbiCallOk onExit (pl.symAddr publicKeyTryFromSym) ctx _ .sysv
    rw [ProofLib.Arm64.V4.V4CallSpec.toCallSpec_toAbiSpec_eq (cc := aapcs64Sret 2) (stackNeed := 32) (flavor := .sysv) (sig := sig0) rfl]
    intro rb cap hsp hcap
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_
      (public_key_try_from_sym_ok (onExit := onExit) rb.x8 rb.x0 dq bs hpl hcore hlog hlog_align hlog_bnd
        rb cap hsp (by dsimp [publicKeyDeserializeSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec] at hcap ⊢; omega)))
    · dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, publicKeyDeserializeSpec]
      rw [show readCallConvArgs (aapcs64Sret 2) rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x8] from rfl]
      dsimp only [pkTryFromV4Spec, mkV4SretSpec, mkV4GprSpec, matchGprList, List.reverse, List.reverseAux]
      sep_cancel
    · intro pc'
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, publicKeyDeserializeSpec]
      rw [show readCallConvArgs (aapcs64Sret 2) rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x8] from rfl]
      refine AtomSep.sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
      rw [show readCallConvRets (aapcs64Sret 2) rb' = [] from rfl]
      dsimp only [pkTryFromV4Spec, mkV4SretSpec, mkV4GprSpec, matchGprList, List.reverse, List.reverseAux]
      sep_perm
  refine arm64ExtSound_withCall hCall0 (cc := aapcs64CallConv 1 1 0 0 false) (sig := CallSig.c 1 1 32 .sysv) rfl rfl ?_
  apply fnSpecAt_of_abiCallOk
  change AbiCallOk onExit (pl.atomAddr dropGlueSpeAtom.id) ctx _ .sysv
  rw [ProofLib.Arm64.V4.V4CallSpec.toCallSpec_toAbiSpec_eq (cc := aapcs64CallConv 1 1 0 0 false) (stackNeed := 32) (flavor := .sysv) (sig := CallSig.c 1 1 32 .sysv) rfl]
  intro rb cap hsp hcap
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec]
  rw [show readCallConvArgs (aapcs64CallConv 1 1 0 0 false) rb = [.int .w64 rb.x0] from rfl]
  dsimp only [dropGlueSpeV4Spec, mkV4GprSpec, matchGprList]
  rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]
  refine AtomSep.Reaches.exists_left fun tag => ?_
  rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]
  refine AtomSep.Reaches.exists_left fun payload40 => ?_
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_
    (drop_glue_spe_copy_le27_atom_ok (onExit := onExit) rb.x0 tag payload40 hdrop
      rb cap hsp (by dsimp [dropGlueSpeCopySpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec] at hcap ⊢; omega)))
  · dsimp only [dropGlueSpeCopySpec]; sep_cancel
  · intro pc'; dsimp only [dropGlueSpeCopySpec]
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
    rw [show readCallConvRets (aapcs64CallConv 1 1 0 0 false) rb' = [.int .w64 rb'.x0] from rfl]
    dsimp only [matchGprList]; exact Entails.rfl

private theorem localIkProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    Arm64ProgLinked onExit ctx localIkProg (localIkExt pl dq bs) localIkStackOf .sysv := by
  refine arm64ProgLinked_add
    (arm64ProgLinked_empty (localIkExt_sound (onExit := onExit) dq bs hpl hcore hdrop hlog hlog_align hlog_bnd))
    (cc := protoSessionLocalIk_cc) rfl ?_
  intro envCtx hSymAddr _ _ hCalls
  have hCode : ctx ⊢ CodeAtomLoaded sessionLocalIkAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded sessionLocalIkAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers sessionLocalIkAtom.id))
  have hRes0 : ∀ t, pl.resolveTarget t 0 = pl.targetBase t := fun t => by
    simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine protoSessionLocalIk_lowerSoundWith onExit pl ctx envCtx 32 (fun _ => 32)
    hCode hVen (fun _ _ => Nat.le_refl 32) ?_ ?_
  · intro desc calleeCc sig spec hMem hLookup hSig hCall
    simp only [protoSessionLocalIk_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · refine ⟨rfl, ?_⟩
      have hFn := hCalls 0 1 calleeCc sig spec hLookup hSig hCall
      simpa only [hRes0, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero,
        localIkExt, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, localIkSymAddr, publicKeyTryFromSym] using hFn
    · refine ⟨rfl, ?_⟩
      have hFn := hCalls 1 2 calleeCc sig spec hLookup hSig hCall
      change ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.atom dropGlueSpeAtom.id 0) 0) _
      simpa only [hRes0, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero,
        localIkExt, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, localIkSymAddr] using hFn
  · intro desc hMem
    simp only [protoSessionLocalIk_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    subst hMem
    change envCtx.symAddr 2 = pl.resolveTarget (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_308Atom.id 0) 0
    simp only [hSymAddr, hRes0, localIkExt, Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
      localIkSymAddr, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]

private theorem session_borrow_local (block : BitVec 64 → Nat → SepProp) (self : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) :
    SessionStructureOwn block self dq sd ⊢
      ∃ₛ bufL : BitVec 64, ⌜bufL.toNat + sd.localIdentityPublic.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 (self + 8#64) dq bufL ∗
        ptsToU64 (self + 16#64) dq (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsTo bufL dq sd.localIdentityPublic ∗
        (ptsToU64 (self + 8#64) dq bufL -∗
         ptsToU64 (self + 16#64) dq (BitVec.ofNat 64 sd.localIdentityPublic.length) -∗
         ptsTo bufL dq sd.localIdentityPublic -∗
         SessionStructureOwn block self dq sd) := by
  conv_lhs => dsimp only [SessionStructureOwn]
  ipm enter as [pure hself344, hLocalVec, hRest]
  ipm have exists capL, exists bufL, [pure hVecP, hCap, hPtr, hLen, hBuf] consuming hLocalVec by
    (Entails.rfl : RustVecU8Own block self dq sd.localIdentityPublic ⊢ _)
  rcases hVecP with ⟨hh24, hleL, hc63L, hneL, hbndL⟩
  obtain ⟨hbuf_eq, hslice_bnd⟩ := vec_slice_borrow (block := block) (dq := dq) hleL hbndL
  ipm have [hSlice, hTail] consuming hBuf by hbuf_eq
  ipm goal exists bufL
  ipm goal split; · exact hslice_bnd
  ipm frame [hPtr, hLen, hSlice]
  ipm intro hPtr', hLen', hSlice'
  dsimp only [SessionStructureOwn]
  ipm goal split; · exact hself344
  ipm frame [hRest]
  dsimp only [RustVecU8Own]
  ipm goal exists capL, bufL
  ipm goal split; · exact ⟨hh24, hleL, hc63L, hneL, hbndL⟩
  rw [hbuf_eq]
  ipm frame!

private abbrev localIkRetPost (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (sret self : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (ab : AllocaId → BitVec 64) :
    List Val → SepProp :=
  fun rets => |==> ((⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗
      ⌜(ab (0 + 1)).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab (0 + 1)) 8 ∗ emp) ∗
    (localIkEntryV4Spec pl block sret self dq sd).post [.int .w64 sret, .int .w64 self] rets)

private theorem localIk_err9_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp) (sret self : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (ab : AllocaId → BitVec 64) (pad23 : List (BitVec 8))
    (hsret56 : sret.toNat + 56 ≤ 2 ^ 64) (hab0_48 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hab1_8 : (ab (0 + 1)).toNat + 8 ≤ 2 ^ 64) (hpad23 : pad23.length = 23)
    (err : SignalProtocolError) (tag : Nat) (payloadW : BitVec 64) (mid24 : List (BitVec 8))
    (v0 v1 v2 v3 v5 v6 v7 v8 v10 : Val)
    (hdec : decodeIdentityKey sd.localIdentityPublic = .error err)
    (hle : tag ≤ 27) (hcp : isSpeCopyTag tag = true) (hmid24 : mid24.length = 24) :
    let onExit' : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop := fun o _ => onExit o
    let ext := localIkExt pl dq sd.localIdentityPublic
    let arch := progArch arm64V4Arch .erased localIkProg ext { tlsBase := 0#64 } onExit'
    let post := localIkRetPost pl block sret self dq sd ab
    (ptsTo (ab 0) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) ∗
     ptsTo (ab 0 + 8#64) .full (leBytes64 payloadW) ∗
     ptsTo (ab 0 + 16#64) .full mid24 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
     ptsToUninit (ab (0 + 1)) 8 ∗ ptsToUninit sret 33 ∗
     ptsTo (sret + 33#64) .full pad23 ∗ SessionStructureOwn block self dq sd) ⊢
    wpOps arch .erased ext { tlsBase := 0#64 } ab onExit'
      [.call 1 2 [4], .pure (.symAddr 2 0) [], .pure (.const .w64 26#64) [],
       .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [13, 0], .store .w64 0 3,
       .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [1, 0], .store .w64 0 4,
       .pure (.const .w8 1#8) [], .store .w8 17 0]
      [v0, v1, v2, v3, .int .w64 (ab 0), v5, v6, v7, v8, .int .w64 sret, v10]
      (fun env' => wpTerm arch .erased ext 9
        (wpBlockTerm arch .erased ext { tlsBase := 0#64 } protoSessionLocalIk_l2 ab post post onExit')
        post post (.ret []) env') := by
  intro onExit' ext arch post
  ipm enter as [hA0, hA8, hMid, hA40, hA1, hSr, hPad23, hSe]
  have hsp_err : ptsToUninit sret 33 = (ptsToUninit sret 1 ∗ ptsToUninit (sret + 1#64) 7 ∗
      ptsToUninit (sret + 8#64) 8 ∗ ptsToUninit (sret + 16#64) 8 ∗ ptsToUninit (sret + 24#64) 9) := by
    rw [ptsToUninit_add (addr := sret) (m := 1) (n := 32) (by decide),
      ptsToUninit_add (addr := sret + 1#64) (m := 7) (n := 25) (by decide),
      ptsToUninit_add (addr := sret + 1#64 + 7#64) (m := 8) (n := 17) (by decide),
      ptsToUninit_add (addr := sret + 1#64 + 7#64 + 8#64) (m := 8) (n := 9) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ipm have [hSr0, hSr1, hSr8, hSr16, hSr24] consuming hSr by hsp_err
  ipm update exists tail8, [pure htail8, hTail8] from hyp hA40
  ipm update exists outPad7, [pure houtPad7, hOutPad7] from hyp hSr1
  ipm update exists outMid9, [pure houtMid9, hOutMid9] from hyp hSr24
  ipm have hOutTail32 consuming [hOutMid9, hPad23] by
    ptsTo_join (a := sret + 24#64) (b := sret + 33#64) (bs1 := outMid9) (bs2 := pad23)
      (by rw [houtMid9]; bv_solve) (by simp [houtMid9, hpad23])
  ipm have hTail32A consuming [hMid, hTail8] by
    ptsTo_join (a := ab 0 + 16#64) (b := ab 0 + 40#64) (bs1 := mid24) (bs2 := tail8)
      (by rw [hmid24]; bv_solve) (by simp [hmid24, htail8])
  ipm have hPl40 consuming [hA8, hTail32A] by
    ptsTo_join (a := ab 0 + 8#64) (b := ab 0 + 16#64) (bs1 := leBytes64 payloadW) (bs2 := mid24 ++ tail8)
      (by rw [AtomSep.Pure.leBytes64_length]; bv_solve) (by simp [hmid24, htail8])
  ipm have hDropPre consuming [hA0, hPl40] by
    (show (ptsTo (ab 0) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 payloadW ++ (mid24 ++ tail8))) ⊢
        (∃ₛ tag' : Nat, ∃ₛ payload40 : List (BitVec 8),
          ⌜(ab 0).toNat + 48 ≤ 2 ^ 64 ∧ tag' ≤ 27 ∧ isSpeCopyTag tag' = true ∧ payload40.length = 40⌝ ∗
          ptsToU64 (ab 0) .full (speTagBaseWord + BitVec.ofNat 64 tag') ∗ ptsTo (ab 0 + 8#64) .full payload40) by
      refine Entails.trans ?_ (sepExists_intro _ tag)
      refine Entails.trans ?_ (sepExists_intro _ (leBytes64 payloadW ++ (mid24 ++ tail8)))
      rw [pure_eq_emp ⟨hab0_48, hle, hcp, by simp [hmid24, htail8]⟩, AtomSep.emp_sepConj]
      dsimp only [ptsToU64]; exact Entails.rfl)
  ipm exit
  refine wpProgOps_call_ext_gpr1 (xs := [ab 0])
    (F := ptsToUninit (ab (0 + 1)) 8 ∗ SessionStructureOwn block self dq sd ∗
      ptsToUninit sret 1 ∗ ptsToUninit (sret + 8#64) 8 ∗ ptsToUninit (sret + 16#64) 8 ∗
      ptsTo (sret + 1#64) .full outPad7 ∗ ptsTo (sret + 24#64) .full (outMid9 ++ pad23))
    rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl
    (by dsimp only []; rw [AtomSep.pers_emp, AtomSep.emp_sepConj]; sep_perm) fun _ => ?_
  prog_steps
  dsimp only [post, localIkRetPost, localIkEntryV4Spec, mkV4GprSpec, matchGprList,
    ext, localIkExt, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, localIkSymAddr]
  rw [hdec]; dsimp only [LocalIkExactResultOwn, ptsToU8, ptsToU64]
  ipm enter as [hSr0, hSr16, hSr8, hAb0, hA1, hSe, hOutPad7, hOutTail32]
  ipm update intro
  ipm goal split left [hAb0, hA1]
  · ipm goal split; · exact hab0_48
    ipm frame [hAb0]; ipm goal split; · exact hab1_8
    ipm frame!
  · ipm frame [hSe]; ipm goal exists outPad7, (outMid9 ++ pad23)
    ipm goal split; · exact ⟨hsret56, houtPad7, by simp [houtMid9, hpad23]⟩
    ipm frame!

private theorem localIk_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (args : List Val) :
    (localIkEntryV4Spec pl block sretPtr selfPtr dq sd).pre args ⊢
      wpProgCall arm64V4Arch .erased localIkProg (localIkExt pl dq sd.localIdentityPublic)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 args
        ((localIkEntryV4Spec pl block sretPtr selfPtr dq sd).post args) := by
  dsimp only [localIkEntryV4Spec, mkV4GprSpec]
  refine matchGprList_elim2
    (Q := fun a => wpProgCall arm64V4Arch .erased localIkProg (localIkExt pl dq sd.localIdentityPublic)
      { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 a
      ((localIkEntryV4Spec pl block sretPtr selfPtr dq sd).post a)) fun sret self => ?_
  refine wpProgCall_enter (A := arm64V4Arch) rfl rfl fun ab hab => ?_
  have hab1 : ab 1 = ab 0 + 72#64 := ab1_eq_ab0_add72 hab
  dsimp only [localIkMidFn]
  rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq,
    show protoSessionLocalIk_l2.allocas = [{ size := 48, align := 16 }, { size := 8, align := 8 }] from rfl]
  dsimp only [allocaRes, allocaResAux]
  ipm enter as [[pure hPre, hSret, hSess], [pure hab0_48, hAb0, pure hab1_8, hAb1, _]]
  rcases hPre with ⟨rfl, rfl, hsretAl, hsret56, hlen63⟩
  ipm have exists bufL, [pure hslice_bnd, hPtr, hLen, hSlice, hSessWand] consuming hSess by
    session_borrow_local block self dq sd
  ipm have [hAb0_40, hAb0_8] consuming hAb0 by ptsToUninit_add (addr := ab 0) (m := 40) (n := 8) (by decide)
  ipm have [hSr33, hSrTail23] consuming hSret by ptsToUninit_add (addr := sret) (m := 33) (n := 23) (by decide)
  v5_ipm_do (prog_enter; prog_steps)
  ipm update exists pad23, [pure hpad23, hOutPad23] from hyp hSrTail23
  v5_ipm_do (prog_ext_call! => _)
  · exact ⟨rfl, hlen63, by omega, hslice_bnd⟩
  ipm have hSess from hyp hSessWand with [hyp hPtr, hyp hLen, hyp hSlice]
  rcases deser_cases sd.localIdentityPublic with ⟨pk, hdes⟩ | hdes | ⟨t, hdes⟩ | ⟨n, hdes⟩
  · have hdec : decodeIdentityKey sd.localIdentityPublic = .ok ⟨pk⟩ := by simp [decodeIdentityKey, hdes]; rfl
    ipm have [exists pad7, [pure hOkP, hTag0, hPk, hPad7]] consuming H by
      (show CurvePubKeyResultOwn (ab 0) .full (PublicKey.deserialize sd.localIdentityPublic) ⊢ _ by
        rw [hdes]; dsimp only [CurvePubKeyResultOwn, PublicKeyAt]; exact Entails.rfl)
    rcases hOkP with ⟨_, hpad7⟩
    ipm have [pure _, hPkBytes] from hyp hPk
    have hPkSplit := split32_pk (ab 0 + 1#64) pk.bytes.toList pk.bytes.toList_length
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hPkSplit
    ipm have [hP0, hP8, hP9, hP13, hP15, hP23, hP31] consuming hPkBytes by hPkSplit
    have hsp_ab1 : ptsToUninit (ab (0 + 1)) 8 =
        (ptsToUninit (ab 0 + 72#64) 4 ∗ ptsToUninit (ab 0 + 76#64) 2 ∗ ptsToUninit (ab 0 + 78#64) 2) := by
      change ptsToUninit (ab 1) 8 = _
      rw [hab1, ptsToUninit_add (addr := ab 0 + 72#64) (m := 4) (n := 4) (by decide),
        ptsToUninit_add (addr := ab 0 + 72#64 + 4#64) (m := 2) (n := 2) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hsp_ok : ptsToUninit sret 33 = (ptsToUninit sret 1 ∗ ptsToUninit (sret + 1#64) 8 ∗
        ptsToUninit (sret + 9#64) 1 ∗ ptsToUninit (sret + 10#64) 4 ∗ ptsToUninit (sret + 14#64) 2 ∗
        ptsToUninit (sret + 16#64) 8 ∗ ptsToUninit (sret + 24#64) 8 ∗ ptsToUninit (sret + 32#64) 1) := by
      rw [ptsToUninit_add (addr := sret) (m := 1) (n := 32) (by decide),
        ptsToUninit_add (addr := sret + 1#64) (m := 8) (n := 24) (by decide),
        ptsToUninit_add (addr := sret + 1#64 + 8#64) (m := 1) (n := 23) (by decide),
        ptsToUninit_add (addr := sret + 1#64 + 8#64 + 1#64) (m := 4) (n := 19) (by decide),
        ptsToUninit_add (addr := sret + 1#64 + 8#64 + 1#64 + 4#64) (m := 2) (n := 17) (by decide),
        ptsToUninit_add (addr := sret + 1#64 + 8#64 + 1#64 + 4#64 + 2#64) (m := 8) (n := 9) (by decide),
        ptsToUninit_add (addr := sret + 1#64 + 8#64 + 1#64 + 4#64 + 2#64 + 8#64) (m := 8) (n := 1) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm have [hAb1_0, hAb1_4, hAb1_6] consuming hAb1 by hsp_ab1
    ipm have [hSr0, hSr1, hSr9, hSr10, hSr14, hSr16, hSr24, hSr32] consuming hSr33 by hsp_ok
    v5_ipm_do prog_steps
    have hOutSplit := (split32_pk (sret + 1#64) pk.bytes.toList pk.bytes.toList_length).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hOutSplit
    ipm have hOutPk' consuming [H111, H111111111, H111111, H11, H1, H, H1111] by hOutSplit
    ipm have hPkBytes' consuming [hP0, hP8, hP9, hP13, hP15, hP23, hP31] by hPkSplit.symm
    ipm update hAb0' consuming [hTag0, hPkBytes', hPad7, hAb0_8] by
      (show (ptsToU8 (ab 0) .full 0#8 ∗ ptsTo (ab 0 + 1#64) .full pk.bytes.toList ∗
          ptsTo (ab 0 + 33#64) .full pad7 ∗ ptsToUninit (ab 0 + 40#64) 8) ⊢ |==> ptsToUninit (ab 0) 48 by
        dsimp only [ptsToU8]
        sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0) [0#8],
          AtomSep.ptsTo_uninit_of_full (ab 0 + 1#64) pk.bytes.toList, AtomSep.ptsTo_uninit_of_full (ab 0 + 33#64) pad7]
        simp only [List.length_singleton, pk.bytes.toList_length, hpad7]
        rw [ptsToUninit_add (addr := ab 0) (m := 1) (n := 47) (by decide),
          ptsToUninit_add (addr := ab 0 + 1#64) (m := 32) (n := 15) (by decide),
          ptsToUninit_add (addr := ab 0 + 1#64 + 32#64) (m := 7) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (bupd_intro _))
    ipm update hAb1' consuming [H1111111, H11111, hAb1_6] by
      (show (ptsTo (ab 0 + 72#64) .full (leBytes32 (word32OfBytesLE pk.bytes.toList 9)) ∗
          ptsTo (ab 0 + 76#64) .full (Val.encodeLE .w16 (.int .w16 (word16OfBytesLE pk.bytes.toList 13))) ∗
          ptsToUninit (ab 0 + 78#64) 2) ⊢ |==> ptsToUninit (ab (0 + 1)) 8 by
        dsimp only [Val.encodeLE]
        sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 72#64) (leBytes32 (word32OfBytesLE pk.bytes.toList 9)),
          AtomSep.ptsTo_uninit_of_full (ab 0 + 76#64) (leBytes16 (word16OfBytesLE pk.bytes.toList 13))]
        simp only [AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes16_length]
        rw [hsp_ab1]; exact Entails.trans (by sep_perm) (bupd_intro _))
    dsimp only [localIkEntryV4Spec, mkV4GprSpec, matchGprList]
    rw [hdec]; dsimp only [LocalIkExactResultOwn, IdentityKeyAt, PublicKeyAt, ptsToU8]
    ipm update intro
    ipm goal split left [hAb0', hAb1']
    · ipm goal split; · exact hab0_48
      ipm frame [hAb0']; ipm goal split; · exact hab1_8
      ipm frame!
    · ipm frame [hSess]; ipm goal exists pad23
      ipm goal split; · exact ⟨hsret56, hpad23⟩
      simp only [Val.encodeLE, Val.asInt, ↓reduceDIte]
      ipm frame [H11111111, hOutPad23]
      ipm goal split; · bv_solve
      ipm frame!
  · have hdec : decodeIdentityKey sd.localIdentityPublic = .error .noKeyTypeIdentifier := by simp [decodeIdentityKey, hdes]; rfl
    ipm have [exists pad7, exists tail24, [pure hErrP, hTag1, hPad7, hW8, hTail24]] consuming H by
      (show CurvePubKeyResultOwn (ab 0) .full (PublicKey.deserialize sd.localIdentityPublic) ⊢ _ by
        rw [hdes]; dsimp only [CurvePubKeyResultOwn]; exact Entails.rfl)
    rcases hErrP with ⟨_, _, htail24⟩
    have h0s := ptsToU64_small_split (ab 0 + 8#64) 0#8 (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h0s
    ipm have [hB8, hB9, hP6] consuming hW8 by h0s
    v5_ipm_do prog_steps
    ipm have hW8' consuming [hB8, hB9, hP6] by h0s.symm
    v5_ipm_do prog_steps
    ipm goal apply by (localIk_err9_wp block sret self dq sd ab pad23 hsret56 hab0_48 hab1_8 hpad23
      .noKeyTypeIdentifier 7 0#64 tail24 _ _ _ _ _ _ _ _ _ hdec (by decide) (by decide) htail24)
    ipm frame!
  · have hdec : decodeIdentityKey sd.localIdentityPublic = .error (.badKeyType t) := by simp [decodeIdentityKey, hdes]; rfl
    ipm have [exists pad7, exists tail30, [pure hErrP, hTag1, hPad7, hB89, hTail30]] consuming H by
      (show CurvePubKeyResultOwn (ab 0) .full (PublicKey.deserialize sd.localIdentityPublic) ⊢ _ by
        rw [hdes]; dsimp only [CurvePubKeyResultOwn]; exact Entails.rfl)
    rcases hErrP with ⟨_, _, htail30⟩
    have h89 : ptsTo (ab 0 + 8#64) .full [1#8, t] = (ptsToU8 (ab 0 + 8#64) .full 1#8 ∗ ptsToU8 (ab 0 + 9#64) .full t) := by
      change ptsTo _ .full ([1#8] ++ [t]) = _; rw [ptsTo_append (by simp)]; simp only [BitVec.add_assoc]; rfl
    have h30 : ptsTo (ab 0 + 10#64) .full tail30 =
        (ptsTo (ab 0 + 10#64) .full (tail30.take 6) ∗ ptsTo (ab 0 + 16#64) .full (tail30.drop 6)) := by
      conv_lhs => rw [← List.take_append_drop 6 tail30]
      exact (ptsTo_join (a := ab 0 + 10#64) (b := ab 0 + 16#64) (bs1 := tail30.take 6) (bs2 := tail30.drop 6)
        (by rw [show (tail30.take 6).length = 6 by simp [htail30]]; bv_solve) (by simp [htail30])).symm
    have hJoin8 : (ptsToU8 (ab 0 + 8#64) .full 1#8 ∗ ptsToU8 (ab 0 + 9#64) .full t ∗
        ptsTo (ab 0 + 10#64) .full (tail30.take 6)) =
        ptsToU64 (ab 0 + 8#64) .full (word64OfBytesLE ([1#8, t] ++ tail30.take 6) 0) := by
      rw [← AtomSep.sepConj_assoc, ← h89,
        ptsTo_join (a := ab 0 + 8#64) (b := ab 0 + 10#64) (bs1 := [1#8, t]) (bs2 := tail30.take 6)
          (by change (ab 0 + 8#64) + 2#64 = ab 0 + 10#64; bv_solve) (by simp [htail30])]
      dsimp only [ptsToU64]
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [htail30]), List.drop_zero,
        List.take_of_length_le (show ([1#8, t] ++ tail30.take 6).length ≤ 8 by simp [htail30])]
    ipm have [hB8, hB9] consuming hB89 by h89
    ipm have [hP6, hMid24] consuming hTail30 by h30
    v5_ipm_do prog_steps
    ipm have hW8' consuming [hB8, hB9, hP6] by hJoin8
    v5_ipm_do prog_steps
    ipm goal apply by (localIk_err9_wp block sret self dq sd ab pad23 hsret56 hab0_48 hab1_8 hpad23
      (.badKeyType t) 8 _ (tail30.drop 6) _ _ _ _ _ _ _ _ _ hdec (by decide) (by decide) (by simp [htail30]))
    ipm frame!
  · have hdec : decodeIdentityKey sd.localIdentityPublic = .error (.badKeyLength n) := by simp [decodeIdentityKey, hdes]; rfl
    ipm have [exists pad7, exists tail16, [pure hErrP, hTag1, hPad7, hW8, hN, hTail16]] consuming H by
      (show CurvePubKeyResultOwn (ab 0) .full (PublicKey.deserialize sd.localIdentityPublic) ⊢ _ by
        rw [hdes]; dsimp only [CurvePubKeyResultOwn]; exact Entails.rfl)
    rcases hErrP with ⟨_, _, htail16⟩
    have h2s := ptsToU64_small_split (ab 0 + 8#64) 2#8 (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2s
    ipm have [hB8, hB9, hP6] consuming hW8 by h2s
    v5_ipm_do prog_steps
    ipm have hW8' consuming [hB8, hB9, hP6] by h2s.symm
    v5_ipm_do prog_steps
    ipm have hMid24 consuming [hN, hTail16] by
      ptsTo_join (a := ab 0 + 16#64) (b := ab 0 + 24#64) (bs1 := leBytes64 (BitVec.ofNat 64 n)) (bs2 := tail16)
        (by rw [AtomSep.Pure.leBytes64_length]; bv_solve) (by simp [htail16])
    ipm goal apply by (localIk_err9_wp block sret self dq sd ab pad23 hsret56 hab0_48 hab1_8 hpad23
      (.badKeyLength n) 9 _ (leBytes64 (BitVec.ofNat 64 n) ++ tail16) _ _ _ _ _ _ _ _ _ hdec (by decide) (by decide) (by simp [htail16]))
    ipm frame!

public section

theorem session_state_local_ik_exact_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 112 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionLocalIkAtom.id) ctx
      (sessionStateLocalIkExactSpec pl block sretPtr selfPtr dq sd stackNeed) := by
  have hV4Ok := abiCallOk_of_wpProgCall
    (localIkProg_linked (onExit := onExit) dq sd.localIdentityPublic hpl hcore hsess hdrop hlog hlog_align hlog_bnd)
    (sym := 3) (ccId := 0) (cc := protoSessionLocalIk_cc) (sig := CallSig.sret 1 112 .sysv)
    (spec := localIkEntryV4Spec pl block sretPtr selfPtr dq sd) rfl rfl (localIk_wp block sretPtr selfPtr dq sd)
  refine AbiCallOk.conseq (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec protoSessionLocalIk_cc 112
      (localIkEntryV4Spec pl block sretPtr selfPtr dq sd)) hsn ?_ ?_ hV4Ok
  · intro rb
    dsimp only [sessionStateLocalIkExactSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, localIkEntryV4Spec,
      mkV4GprSpec, matchGprList, readCallConvArgs, protoSessionLocalIk_cc, List.map, Arm64Loc.readMachineRegs]
    exact Entails.rfl
  · intro rb rb'
    dsimp only [sessionStateLocalIkExactSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, localIkEntryV4Spec,
      mkV4GprSpec, matchGprList, readCallConvArgs, readCallConvRets, protoSessionLocalIk_cc, List.map,
      Arm64Loc.readMachineRegs]
    exact Entails.rfl

theorem session_state_local_ik_exact_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 112 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateLocalIkSym) ctx
      (sessionStateLocalIkExactSpec pl block sretPtr selfPtr dq sd stackNeed) := by
  rw [show pl.symAddr sessionStateLocalIkSym = _ from hpl.sym_08]
  exact session_state_local_ik_exact_atom_ok block sretPtr selfPtr dq sd stackNeed
    hpl hcore hsess hdrop hlog hsn hlog_align hlog_bnd

theorem session_state_local_ik_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hok : ∃ ik, decodeIdentityKey sd.localIdentityPublic = .ok ik)
    (hsretAl : sretPtr.toNat % 8 = 0)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 112 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionLocalIkAtom.id) ctx
      (sessionStateLocalIkSpec block sretPtr selfPtr dq sd stackNeed) := by
  rcases hok with ⟨ik, hik⟩
  have hex := session_state_local_ik_exact_atom_ok (onExit := onExit) block sretPtr selfPtr dq sd stackNeed
    hpl hcore hsess hdrop hlog hsn hlog_align hlog_bnd
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hex rb cap hsp hcap))
  · dsimp only [sessionStateLocalIkSpec, sessionStateLocalIkExactSpec]
    sep_cancel; rcases ‹_ ∧ _› with ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, hsretAl, h3, h4⟩
  · intro pc'; dsimp only [sessionStateLocalIkSpec, sessionStateLocalIkExactSpec]
    rw [hik]; dsimp only [LocalIkExactResultOwn, LocalIkResultOwn]; exact Entails.rfl

theorem session_state_local_ik_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hok : ∃ ik, decodeIdentityKey sd.localIdentityPublic = .ok ik)
    (hsretAl : sretPtr.toNat % 8 = 0)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 112 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateLocalIkSym) ctx
      (sessionStateLocalIkSpec block sretPtr selfPtr dq sd stackNeed) := by
  rw [show pl.symAddr sessionStateLocalIkSym = _ from hpl.sym_08]
  exact session_state_local_ik_atom_ok block sretPtr selfPtr dq sd stackNeed
    hok hsretAl hpl hcore hsess hdrop hlog hsn hlog_align hlog_bnd

end

end LibsignalBinary.Proofs.Protocol.SessionBuild2
