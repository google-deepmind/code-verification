/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDropBase

import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5DropStates1Decomp
import GeneratedLean.VDec.SpqrV5DropStates2Decomp
import GeneratedLean.VDec.SpqrV5DropStates3Decomp
import GeneratedLean.VDec.SpqrV5DropStates4Decomp
import GeneratedLean.VDec.SpqrV5DropStates5Decomp

/-!
# SPQR v1.6.0 Array, `PolyEncoder`, & Runtime `Unchunked` Drop Glues (`ProtoDropStates`)

Proves `0-sorry` `AbiCallOk` contracts (`StatesDefs.dropGlueSpec`) via ProofLib V5
(`MidProg` + `Arm64ProgLinked`) and shared runtime helpers in `LibsignalBinary`:
1. `[Poly; 16]` (`PolySliceOwn` & `PointSliceOwn`), `[SortedSet<Pt>; 16]` (`SortedSetSliceOwn`),
   and `PolyEncoder` (`PolyEncoderOwn` & `PolyEncoderTag64Own`),
2. `unchunked::send_ek::EkSent` (`0x50` B) and `unchunked::send_ct::{Ct1Sent, Ct1SentEkReceived}` (`0x80` B),
3. Shared `bvec*_to_slice` and slot-join combinators for `ProtoDrop`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDropStates

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim sepExists_sepConj_left
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded TargetRef)
open AtomSep.ABI.V2 (CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open ProofLib.V4 (Val Op Term V4Block V4Fn CallConv CallConvTable V4CallSpec
  wpOps wpTerm wpBlockTerm wpFnTerm wpBlockTerm_unfold)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64CallCfg Arm64AtomHints Arm64AtomCalleeDesc
  Arm64AbiLowerSoundTermNoTpidrWith FrameChunksAbLayout arm64V4Arch aapcs64CallConv callConvToCallSig?)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidFn MidProg progArch wpProgCall wpProgCall_bupd)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ExtSound_empty arm64ExtSound_withCall
  arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr
  aapcs64GprVals wpProgOps_call_ext_gpr0_bupd wpProgTerm_tailCall_ext_gpr0_bupd)
open CryptoGames.LibsignalSession (ShaCompress)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (Poly Point SortedSetPt PolyEncoder PolyDecoder spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSent)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent Ct1SentEkReceived)
open LibsignalBinary.Proofs.Spqr.Defs (gf16ListLeBytes ptListLeBytes SpqrByteVecOwn SpqrByteVecSliceOwn
  AuthenticatorOwn PolySliceOwn PointSliceOwn PolyEncoderOwn SortedSetSliceOwn PolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderTag64Own polyEncoderTag64Own_entails_polyEncoderOwn
  UnchunkedEkSentOwn UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.ProtoDropBase (dropGlueSortedSet16Atom dropGluePoly16Atom
  dropGluePolyEncoderAtom dropGlueUnchunkedCt1SentAtom dropGlueUnchunkedEkSentAtom ProtoDropPlacement
  ProtoDropCodeCtx dealloc_no_refund_ok dropGlueFixedSpec dropGlue_of_fixed FlatVecSliceOwn
  polySliceOwn_eq_flatVecSliceOwn pointSliceOwn_eq_flatVecSliceOwn sortedSetSliceOwn_eq_flatVecSliceOwn
  DropSlotReady DropSliceReady flatVecSliceOwn_to_dropSliceReady byteVecSliceOwn_to_dropSliceReady
  merge_slot_uninit pair_u32_pad4_to_uninit8 decoder_tail16_to_uninit)
open GeneratedLean.VDec.SpqrV5DropStates1Decomp (spqrDropStates1_ccTable spqrDropStates1_hints
  spqrDropStates1_l2 spqrDropStates1_lowerSoundWith)
open GeneratedLean.VDec.SpqrV5DropStates2Decomp (spqrDropStates2_ccTable spqrDropStates2_hints
  spqrDropStates2_l2 spqrDropStates2_lowerSoundWith)
open GeneratedLean.VDec.SpqrV5DropStates3Decomp (spqrDropStates3_ccTable spqrDropStates3_hints
  spqrDropStates3_l2 spqrDropStates3_lowerSoundWith)
open GeneratedLean.VDec.SpqrV5DropStates4Decomp (spqrDropStates4_ccTable spqrDropStates4_hints
  spqrDropStates4_l2 spqrDropStates4_lowerSoundWith)
open GeneratedLean.VDec.SpqrV5DropStates5Decomp (spqrDropStates5_ccTable spqrDropStates5_hints
  spqrDropStates5_l2 spqrDropStates5_lowerSoundWith)

/-! ## 1. Preserved Public Combinators -/

theorem fold_stackSlots4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R0 S1 S2 S3 S4 U D H : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (C ∗ R0 ∗ (S3 ∗ S1 ∗ S2 ∗ S4) ∗ U ∗ D ∗ H) post) :
    Reaches onExit pc (C ∗ R0 ∗ S1 ∗ S2 ∗ S3 ∗ S4 ∗ U ∗ D ∗ H) post :=
  Reaches.mono_pre (by sep_perm) h

theorem join_slot_bupd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_frame rb_cur : MachineRegs} {P_rest Q_rest : SepProp}
    {post : BitVec 64 → SepProp} (hcs : CalleeSavedPreserved rb_frame rb_cur)
    (hnext : ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
      Reaches onExit pc (ctx ∗ regsOwn rb_next ∗ Q_rest) post)
    (hbupd : P_rest ⊢ |==> Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ P_rest) post := by
  refine Reaches.bupd_left (Q := ctx ∗ regsOwn rb_cur ∗ Q_rest) ?_ (hnext rb_cur hcs)
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hbupd))
    (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))

theorem bupd_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_cur : MachineRegs} {P_rest : SepProp} (Q_rest : SepProp)
    {post : BitVec 64 → SepProp} (hbupd : P_rest ⊢ |==> Q_rest)
    (hreach : Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ Q_rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ P_rest) post := by
  refine Reaches.bupd_left (Q := ctx ∗ regsOwn rb_cur ∗ Q_rest) ?_ hreach
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hbupd))
    (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))

theorem add_ofNat_bound {p : BitVec 64} {a b : Nat} (hb : 0 < b) (h : p.toNat + (a + b) ≤ 2 ^ 64) :
    (p + BitVec.ofNat 64 a).toNat + b ≤ 2 ^ 64 := by
  have ha : a < 2 ^ 64 := by omega
  have hp : p.toNat + a < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hp]; omega

/-! ## 2. ProofLib V5 Shared Infrastructure: Single-Callee Linker & Generic `DropSliceReady` Dropper -/

private def freeAnyNoRefundSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := deallocSN
  pre rb := ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 rb.x1.toNat ∗
    m.Block rb.x0 rb.x1.toNat ∗ m.Heap physAvail slotsAvail
  post _ _ := m.Heap physAvail slotsAvail

private def deallocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 0
    (fun | [ptr, req, _] => ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req.toNat ∗
             m.Block ptr req.toNat ∗ m.Heap physAvail slotsAvail
         | _ => ⌜False⌝)
    (fun _ _ => m.Heap physAvail slotsAvail)

private theorem dealloc_v4_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (physAvail slotsAvail deallocSN : Nat)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 3 0 deallocSN .sysv)
        (deallocV4Spec m physAvail slotsAvail)) := by
  have hAny : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeAnyNoRefundSpec m physAvail slotsAvail deallocSN) := by
    apply AbiCallOk.of_exact_stack; intro rb hsp
    have h1 := dealloc_no_refund_ok m rb.x0 rb.x1.toNat physAvail slotsAvail deallocSN hdealloc_ok
    refine Reaches.mono_pre ?_ (h1 rb deallocSN hsp (Nat.le_refl _))
    dsimp only [freeAnyNoRefundSpec, ProtoDropBase.freeBlockNoRefundSpec]; sep_cancel
  exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hAny (by decide) (by decide)

private theorem ctx_entails_veneers {ctx : SepProp} {atom : CodeAtom} {pl : LinkPlacement}
    (hno : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.veneerAt atom.id r.offset = none) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_relocs hno)

/-- Shared single-callee V5 `MidProg` linker exporting `dropGlueFixedSpec`. -/
private theorem abiCallOk_single_ext_dropGlue
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (atom : CodeAtom) (fn : V4Fn)
    (hints : Arm64AtomHints) (ccTable : CallConvTable Arm64Loc)
    (calleeTarget : TargetRef) (calleeAddr : BitVec 64)
    (calleeArgs calleeSN totalSN : Nat) (calleeSpec : V4CallSpec SepProp)
    (ptr : BitVec 64) (totalSize physAvail slotsAvail : Nat) (ownPred : SepProp)
    (hCc0 : ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false))
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv calleeArgs 0 0 0 false))
    (hSig1 : callConvToCallSig? (aapcs64CallConv calleeArgs 0 0 0 false) calleeSN .sysv =
      some (CallSig.c calleeArgs 0 calleeSN .sysv))
    (hStackEq : hints.frameSize + calleeSN = totalSN)
    (hCallees : hints.callees = [
      { sym := 0, target := calleeTarget, addend := 0, ccId := 1,
        stackNeed := 0, flavor := .sysv, preserveDRegs := [] }])
    (hWeak : pl.isUndefWeakTarget calleeTarget = false)
    (hResolve : pl.resolveTarget calleeTarget 0 = calleeAddr)
    (hCalleeFn : ctx ⊢ FnSpecAt onExit calleeAddr
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c calleeArgs 0 calleeSN .sysv) calleeSpec))
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      (∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc) (sig : CallSig)
          (spec : V4CallSpec SepProp),
        desc ∈ hints.callees → ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc calleeSN desc.flavor = some sig →
        envCtx.calls desc.sym desc.ccId spec →
        pl.isUndefWeakTarget desc.target = false ∧
          ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
            (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (hints.frameSize + calleeSN) .sysv
        (FrameChunksAbLayout hints.frameSize hints.chunks) fn)
    (hWp :
      let symAddr : ProofLib.V4.SymId → BitVec 64 := fun s => if s = 0 then calleeAddr else pl.atomAddr atom.id
      let ext : Arm64EnvCtx := (Arm64EnvCtx.empty symAddr ccTable).withCall 0 1 calleeSpec
      let P : MidProg := MidProg.empty.add 1
        { cc := 0, abPred := FrameChunksAbLayout hints.frameSize hints.chunks, fn := fn }
      ptr.toNat + totalSize ≤ 2 ^ 64 →
      (ownPred ∗ m.Heap physAvail slotsAvail) ⊢
        wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) 1 0
          ([ptr].map (Val.int .w64)) fun rets =>
          ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
            ptsToUninit ptr totalSize ∗ m.Heap physAvail slotsAvail) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (dropGlueFixedSpec m.Heap ptr totalSize ownPred physAvail slotsAvail totalSN) := by
  let stackOf : ProofLib.V4.SymId → Nat := fun s => if s = 0 then calleeSN else totalSN
  let symAddr : ProofLib.V4.SymId → BitVec 64 := fun s => if s = 0 then calleeAddr else pl.atomAddr atom.id
  let ext : Arm64EnvCtx := (Arm64EnvCtx.empty symAddr ccTable).withCall 0 1 calleeSpec
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall (sig := CallSig.c calleeArgs 0 calleeSN .sysv)
      (arm64ExtSound_empty symAddr ccTable stackOf) hCc1 hSig1 hCalleeFn
  let mf : MidFn := { cc := 0, abPred := FrameChunksAbLayout hints.frameSize hints.chunks, fn := fn }
  let P : MidProg := MidProg.empty.add 1 mf
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) hCc0 ?_
    intro envCtx _ _ _ hCalls
    have hL := hLower envCtx (fun desc calleeCc sig spec hMem hCcLookup hSig hCall => by
      rw [hCallees, List.mem_singleton] at hMem; subst hMem
      exact ⟨hWeak, by rw [hResolve]; exact hCalls 0 1 calleeCc sig spec hCcLookup hSig hCall⟩)
    change Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx
      (aapcs64CallConv 1 0 0 0 false) totalSN .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn
    rw [← hStackEq]; exact hL
  exact abiCallOk_of_wpProgCall_gpr (P := P) (ext := ext) (tp := 0#64) (sym := 1) (ccId := 0)
    (nArgs := 1) (nRets := 0)
    (abiSpec := dropGlueFixedSpec m.Heap ptr totalSize ownPred physAvail slotsAvail totalSN)
    hLinked hCc0 (Nat.le_refl _)
    (fun xs => ⌜xs = [ptr] ∧ ptr.toNat + totalSize ≤ 2 ^ 64⌝ ∗ ownPred ∗ m.Heap physAvail slotsAvail)
    (fun _ _ => ptsToUninit ptr totalSize ∗ m.Heap physAvail slotsAvail)
    (fun rb => by
      dsimp only [dropGlueFixedSpec, dropGlueSpec, aapcs64GprVals]
      refine pure_sepConj_elim_left fun ⟨hx0, hbnd⟩ => ?_
      subst hx0; exact pure_sepConj_intro_left ⟨rfl, hbnd⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun xs _ => by
      refine Entails.trans (Q := ⌜xs = [ptr] ∧ ptr.toNat + totalSize ≤ 2 ^ 64⌝ ∗
          ownPred ∗ m.Heap physAvail slotsAvail) (by sep_cancel) ?_
      apply pure_sepConj_elim_left; intro ⟨hxs, hbnd⟩; subst hxs; exact hWp hbnd)

private theorem shl_cap_toNat {cap sh : Nat} (hsh : sh ≤ 2) (hreq : cap * 2 ^ sh < 2 ^ 63) :
    (BitVec.ofNat 64 cap <<< ((BitVec.ofNat 64 sh).toNat % 64)).toNat = cap * 2 ^ sh := by
  have hcap64 : cap < 2 ^ 64 := by
    have : 1 ≤ 2 ^ sh := Nat.one_le_two_pow
    have : cap ≤ cap * 2 ^ sh := Nat.le_mul_of_pos_right cap (by omega); omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt (by omega : sh < 64),
    Nat.mod_eq_of_lt hcap64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

private theorem cap_ofNat64_eq_zero_iff' {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap = 0#64 ↔ cap = 0 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  · rintro rfl; rfl

/-- Canonical V5 L2 block shapes shared by all four unrolled `DropSliceReady` drop glues. -/
private def expectedEvenBlock (N i : Nat) : V4Block :=
  let ops := if i == 0 then
      [Op.load .w64 0, Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 2],
        Op.pure (.const .w64 0#64) [], Op.pure (.cmp .eq .w64) [3, 0]]
    else
      [Op.pure (.const .w64 (BitVec.ofNat 64 (24 * i))) [], Op.pure (.bin .add .w64) [1, 0],
        Op.load .w64 0, Op.pure (.const .w64 0#64) [], Op.pure (.cmp .eq .w64) [1, 0]]
  let term := if i + 1 == N then
      if i == 0 then Term.condBr 0 (2 * N) [] 1 [2, 4] else Term.condBr 0 (2 * N) [] (2 * i + 1) [5, 2]
    else
      if i == 0 then Term.condBr 0 2 [2] 1 [2, 4] else Term.condBr 0 (2 * i + 2) [5] (2 * i + 1) [5, 2]
  { params := [.int .w64], ops := ops, term := term }

private def expectedOddBlock (N i elemShift align : Nat) : V4Block :=
  let isLast := i + 1 == N
  let pfx := [Op.pure (.const .w64 (BitVec.ofNat 64 (24 * i + 8))) [],
    Op.pure (.bin .add .w64) [2, 0], Op.load .w64 0]
  let shl := if elemShift == 0 then [] else
    [Op.pure (.const .w64 (BitVec.ofNat 64 elemShift)) [], Op.pure (.bin .shl .w64) [4, 0]]
  let tail := if isLast then [Op.pure (.const .w64 (BitVec.ofNat 64 align)) []] else
    [Op.pure (.const .w32 (BitVec.ofNat 32 align)) [],
      Op.pure (.const .w64 (BitVec.ofNat 64 align)) [],
      Op.call 0 1 (if elemShift == 0 then [2, 5, 0] else [4, 2, 0])]
  let term := if isLast then Term.tailCall 0 1 (if elemShift == 0 then [1, 4, 0] else [3, 1, 0])
    else Term.br (2 * i + 2) [if elemShift == 0 then 6 else 8]
  { params := [.int .w64, .int .w64], ops := pfx ++ shl ++ tail, term := term }

private def expectedRetBlock : V4Block := { params := [], ops := [], term := Term.ret [] }

private def checkDropSliceFn (fn : V4Fn) (N elemShift align : Nat) : Bool :=
  decide (fn.entry = 0) && decide (fn.allocas = []) &&
  ((List.range N).all fun i =>
    decide (fn.blocks[2 * i]? = some (expectedEvenBlock N i)) &&
    decide (fn.blocks[2 * i + 1]? = some (expectedOddBlock N i elemShift align))) &&
  decide (fn.blocks[2 * N]? = some expectedRetBlock)

private theorem checkDropSliceFn_elim {fn : V4Fn} {N elemShift align : Nat}
    (h : checkDropSliceFn fn N elemShift align = true) :
    fn.entry = 0 ∧ fn.allocas = [] ∧
    (∀ i < N, fn.blocks[2 * i]? = some (expectedEvenBlock N i)) ∧
    (∀ i < N, fn.blocks[2 * i + 1]? = some (expectedOddBlock N i elemShift align)) ∧
    fn.blocks[2 * N]? = some expectedRetBlock := by
  unfold checkDropSliceFn at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨he, ha⟩, hloop⟩, hret⟩ := h
  exact ⟨he, ha, fun i hi => (hloop i hi).1, fun i hi => (hloop i hi).2, hret⟩

private theorem wpTerm_condBr_prog {onExit : ProcessOutcome → Prop} {P : MidProg}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {blkId : ProofLib.V4.BlockId}
    {jump : ProofLib.V4.BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cond : ProofLib.V4.VarId} {tBlk eBlk : ProofLib.V4.BlockId}
    {tArgs eArgs : List ProofLib.V4.VarId} {env : List Val} {Pre : SepProp}
    (h : Pre ⊢ if (ProofLib.V4.envGet env cond).asBool
               then jump tBlk (ProofLib.V4.envGetList env tArgs)
               else jump eBlk (ProofLib.V4.envGetList env eArgs)) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
      ext blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env := by
  dsimp only [wpTerm]
  cases hb : (ProofLib.V4.envGet env cond).asBool
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢; change Pre ⊢ (emp ∗ _); rw [emp_sepConj]; exact h
  · simp only [hb, ↓reduceIte] at h ⊢; change Pre ⊢ (emp ∗ _); rw [emp_sepConj]; exact h

private theorem wpBlockTerm_enter_prog {onExit : ProcessOutcome → Prop} {P : MidProg}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {blkId : ProofLib.V4.BlockId} {args : List Val}
    {blk : V4Block} {Pre : SepProp} (hBlk : fn.blocks[blkId]? = some blk)
    (hBody : Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
      ext cfg ab (fun o _ => onExit o) blk.ops args.reverse fun env' =>
      wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId
        (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg fn ab post tailPost (fun o _ => onExit o))
        post tailPost blk.term env') :
    Pre ⊢ wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
      ext cfg fn ab post tailPost (fun o _ => onExit o) blkId args := by
  refine Entails.trans ?_ (wpBlockTerm_unfold (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
    .erased ext cfg fn ab post tailPost (fun o _ => onExit o) blkId args)
  dsimp only [ProofLib.V4.wpBlockStep]; rw [hBlk]; change Pre ⊢ (emp ∗ _); rw [emp_sepConj]; exact hBody

private theorem wpBlockTerm_dropSlice_aux
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fn : V4Fn) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (basePtr : BitVec 64) (N elemShift align physAvail slotsAvail : Nat) (tailFixed : SepProp)
    (hsh : elemShift ≤ 2) (hBnd : basePtr.toNat + 24 * N ≤ 2 ^ 64)
    (hEven : ∀ i < N, fn.blocks[2 * i]? = some (expectedEvenBlock N i))
    (hOdd : ∀ i < N, fn.blocks[2 * i + 1]? = some (expectedOddBlock N i elemShift align))
    (hRet : fn.blocks[2 * N]? = some expectedRetBlock)
    (hExtNone : P.fns 0 = none) (hDealloc : ext.calls 0 1 (deallocV4Spec m physAvail slotsAvail)) :
    let post : List Val → SepProp := fun rs =>
      ⌜rs = []⌝ ∗ |==> (ptsToUninit basePtr (24 * N) ∗ tailFixed ∗ m.Heap physAvail slotsAvail)
    let tailPost : List Val → SepProp := fun rs =>
      ⌜rs = []⌝ ∗ ptsToUninit basePtr (24 * N) ∗ tailFixed ∗ m.Heap physAvail slotsAvail
    ∀ rem i (P_done : SepProp), i + rem = N → (P_done ⊢ |==> ptsToUninit basePtr (24 * i)) →
      (P_done ∗ DropSliceReady m.Block (2 ^ elemShift) (basePtr + BitVec.ofNat 64 (24 * i)) rem ∗
        tailFixed ∗ m.Heap physAvail slotsAvail) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg fn ab post tailPost (fun o _ => onExit o) (2 * i)
        (if rem = 0 then [] else [Val.int .w64 basePtr]) := by
  intro post tailPost rem
  induction rem with
  | zero =>
    intro i P_done hi hDone
    have hiN : i = N := by omega
    subst hiN; simp only [↓reduceIte, DropSliceReady, emp_sepConj]
    refine wpBlockTerm_enter_prog hRet ?_; dsimp only [expectedRetBlock, wpOps, wpTerm, post]
    refine pure_sepConj_intro_left rfl ?_; sep_rw [hDone]; sep_frame
  | succ rem ih =>
    intro i P_done hi hDone
    have hiLt : i < N := by omega
    have hNextEq : 2 * (i + 1) = 2 * i + 2 := by omega
    have hBndNext : basePtr.toNat + 24 * (i + 1) ≤ 2 ^ 64 := by omega
    have hAddr24 : (basePtr + BitVec.ofNat 64 (24 * i)) + 24#64 = basePtr + BitVec.ofNat 64 (24 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]; congr 1
    have hAddr8 : basePtr + BitVec.ofNat 64 (24 * i + 8) = (basePtr + BitVec.ofNat 64 (24 * i)) + 8#64 := by
      rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]
    simp only [Nat.succ_ne_zero, ↓reduceIte, DropSliceReady, DropSlotReady]; rw [hAddr24]
    refine Entails.trans (Q := (∃ₛ (cap : Nat) (bufPtr lenWord : BitVec 64),
        ⌜(basePtr + BitVec.ofNat 64 (24 * i)).toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧
          cap * 2 ^ elemShift < 2 ^ 63 ∧ bufPtr ≠ 0#64⌝ ∗
        ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i) + 8#64) .full bufPtr ∗
        ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i) + 16#64) .full lenWord ∗
        (if cap = 0 then emp else ptsToUninit bufPtr (cap * 2 ^ elemShift) ∗ m.Block bufPtr (cap * 2 ^ elemShift))) ∗
      (P_done ∗ DropSliceReady m.Block (2 ^ elemShift) (basePtr + BitVec.ofNat 64 (24 * (i + 1))) rem ∗
        tailFixed ∗ m.Heap physAvail slotsAvail)) (by sep_perm) ?_
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro lenWord
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro ⟨_h24, hcap63, hreq63, hne⟩
    have hMerge (w0 : BitVec 64) :
        (P_done ∗ ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i)) .full w0 ∗
          ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i) + 8#64) .full bufPtr ∗
          ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i) + 16#64) .full lenWord) ⊢
        |==> ptsToUninit basePtr (24 * (i + 1)) := by
      sep_rw [hDone, merge_slot_uninit basePtr (basePtr + BitVec.ofNat 64 (24 * i)) w0
        bufPtr lenWord (24 * i) (24 * (i + 1)) rfl (by omega) hBndNext]
      exact bupd_intro _
    have hPreDealloc (szW : BitVec 64) (hSz : szW.toNat = cap * 2 ^ elemShift) (R : SepProp) :
        (ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i) + 8#64) .full bufPtr ∗
          ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i) + 16#64) .full lenWord ∗
          ptsToUninit bufPtr (cap * 2 ^ elemShift) ∗ m.Block bufPtr (cap * 2 ^ elemShift) ∗
          P_done ∗ R ∗ m.Heap physAvail slotsAvail) ⊢
        |==> ((⌜bufPtr ≠ 0#64⌝ ∗ ptsToUninit bufPtr szW.toNat ∗
          m.Block bufPtr szW.toNat ∗ m.Heap physAvail slotsAvail) ∗
          (ptsToUninit basePtr (24 * (i + 1)) ∗ R)) := by
      rw [hSz]; sep_rw [hMerge (BitVec.ofNat 64 cap)]
      exact Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hne Entails.rfl)) (bupd_intro _))
    have hOddStep :
        (ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i) + 8#64) .full bufPtr ∗
          ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i) + 16#64) .full lenWord ∗
          ptsToUninit bufPtr (cap * 2 ^ elemShift) ∗ m.Block bufPtr (cap * 2 ^ elemShift) ∗
          P_done ∗ DropSliceReady m.Block (2 ^ elemShift) (basePtr + BitVec.ofNat 64 (24 * (i + 1))) rem ∗
          tailFixed ∗ m.Heap physAvail slotsAvail) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg fn ab post tailPost (fun o _ => onExit o) (2 * i + 1)
          [Val.int .w64 basePtr, Val.int .w64 (BitVec.ofNat 64 cap)] := by
      refine wpBlockTerm_enter_prog (hOdd i hiLt) ?_; dsimp only [expectedOddBlock]
      have hIH_clean := ih (i + 1) (ptsToUninit basePtr (24 * (i + 1))) (by omega) (bupd_intro _)
      rw [hNextEq] at hIH_clean
      by_cases hsh0 : elemShift = 0
      · subst hsh0
        have hcapToNat : (BitVec.ofNat 64 cap).toNat = cap * 2 ^ 0 := by
          rw [BitVec.toNat_ofNat]; simp only [Nat.pow_zero, Nat.mul_one]; omega
        by_cases hlast : i + 1 = N
        · have hrem0 : rem = 0 := by omega
          subst hrem0
          simp only [beq_self_eq_true, ↓reduceIte, hlast, DropSliceReady, emp_sepConj, List.append_nil, List.nil_append, List.cons_append]
          prog_pure_n 2; rw [hAddr8]; prog_load; prog_pure_n 1; dsimp only [wpOps]
          refine wpProgTerm_tailCall_ext_gpr0_bupd (xs := [bufPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 align])
            (F := ptsToUninit basePtr (24 * (i + 1)) ∗ tailFixed) hExtNone hDealloc rfl rfl
            (Entails.trans (by sep_perm) (hPreDealloc _ hcapToNat tailFixed))
            (by rw [hlast]; dsimp only [tailPost]; exact pure_sepConj_intro_left rfl (by sep_perm))
        · have hlastB : (i + 1 == N) = false := beq_false_of_ne hlast
          have hremNe : rem ≠ 0 := by omega
          simp only [beq_self_eq_true, hlastB, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append, List.cons_append]
          prog_pure_n 2; rw [hAddr8]; prog_load; prog_pure_n 2
          refine wpProgOps_call_ext_gpr0_bupd (xs := [bufPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 align])
            (F := ptsToUninit basePtr (24 * (i + 1)) ∗
              (DropSliceReady m.Block (2 ^ 0) (basePtr + BitVec.ofNat 64 (24 * (i + 1))) rem ∗ tailFixed))
            hExtNone hDealloc rfl rfl (Entails.trans (by sep_perm) (hPreDealloc _ hcapToNat _)) ?_
          dsimp only [wpOps, wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
          simp only [hremNe, ↓reduceIte] at hIH_clean; exact Entails.trans (by sep_perm) hIH_clean
      · have hshB : (elemShift == 0) = false := beq_false_of_ne hsh0
        have hshToNat := shl_cap_toNat hsh hreq63
        by_cases hlast : i + 1 = N
        · have hrem0 : rem = 0 := by omega
          subst hrem0
          simp only [hshB, hlast, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            DropSliceReady, emp_sepConj, List.cons_append, List.nil_append]
          prog_pure_n 2; rw [hAddr8]; prog_load; prog_pure_n 3; dsimp only [wpOps]
          refine wpProgTerm_tailCall_ext_gpr0_bupd (xs := [bufPtr, _, BitVec.ofNat 64 align])
            (F := ptsToUninit basePtr (24 * (i + 1)) ∗ tailFixed) hExtNone hDealloc rfl rfl
            (Entails.trans (by sep_perm) (hPreDealloc _ hshToNat tailFixed))
            (by rw [hlast]; dsimp only [tailPost]; exact pure_sepConj_intro_left rfl (by sep_perm))
        · have hlastB : (i + 1 == N) = false := beq_false_of_ne hlast
          have hremNe : rem ≠ 0 := by omega
          simp only [hshB, hlastB, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
          prog_pure_n 2; rw [hAddr8]; prog_load; prog_pure_n 4
          refine wpProgOps_call_ext_gpr0_bupd (xs := [bufPtr, _, BitVec.ofNat 64 align])
            (F := ptsToUninit basePtr (24 * (i + 1)) ∗
              (DropSliceReady m.Block (2 ^ elemShift) (basePtr + BitVec.ofNat 64 (24 * (i + 1))) rem ∗ tailFixed))
            hExtNone hDealloc rfl rfl (Entails.trans (by sep_perm) (hPreDealloc _ hshToNat _)) ?_
          dsimp only [wpOps, wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
          simp only [hremNe, ↓reduceIte] at hIH_clean; exact Entails.trans (by sep_perm) hIH_clean
    have hBranch :
        (ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i) + 8#64) .full bufPtr ∗
          ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i) + 16#64) .full lenWord ∗
          (if cap = 0 then emp else ptsToUninit bufPtr (cap * 2 ^ elemShift) ∗ m.Block bufPtr (cap * 2 ^ elemShift)) ∗
          P_done ∗ DropSliceReady m.Block (2 ^ elemShift) (basePtr + BitVec.ofNat 64 (24 * (i + 1))) rem ∗
          tailFixed ∗ m.Heap physAvail slotsAvail) ⊢
        if (BitVec.ofNat 64 cap == 0#64) = true then
          wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
            ext cfg fn ab post tailPost (fun o _ => onExit o) (2 * i + 2)
            (if rem = 0 then [] else [Val.int .w64 basePtr])
        else
          wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
            ext cfg fn ab post tailPost (fun o _ => onExit o) (2 * i + 1)
            [Val.int .w64 basePtr, Val.int .w64 (BitVec.ofNat 64 cap)] := by
      by_cases hc0 : cap = 0
      · subst hc0
        simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte, emp_sepConj]
        let P_next : SepProp := P_done ∗
          ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i)) .full 0#64 ∗
          ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i) + 8#64) .full bufPtr ∗
          ptsToU64 (basePtr + BitVec.ofNat 64 (24 * i) + 16#64) .full lenWord
        have hIH_zero := ih (i + 1) P_next (by omega) (hMerge 0#64)
        rw [hNextEq] at hIH_zero; exact Entails.trans (by dsimp only [P_next]; sep_perm) hIH_zero
      · have hne0 : (BitVec.ofNat 64 cap == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h; exact hc0 ((cap_ofNat64_eq_zero_iff' hcap63).mp h)
        simp only [hne0, Bool.false_eq_true, hc0, ↓reduceIte]; exact Entails.trans (by sep_perm) hOddStep
    refine wpBlockTerm_enter_prog (hEven i hiLt) ?_; dsimp only [expectedEvenBlock]
    by_cases hi0 : i = 0
    · subst hi0
      have hBase0 : basePtr + BitVec.ofNat 64 (24 * 0) = basePtr := by simp
      simp only [beq_self_eq_true, ↓reduceIte]; rw [hBase0]; prog_load; prog_pure_n 4; dsimp only [wpOps]
      by_cases hlast : 0 + 1 = N
      · have hrem0 : rem = 0 := by omega
        subst hrem0; simp only [hlast, beq_self_eq_true, ↓reduceIte]; refine wpTerm_condBr_prog ?_
        dsimp only [ProofLib.V4.envGet, ProofLib.V4.Val.asBool, ProofLib.V4.envGetList,
          List.getD, List.getElem?_cons_zero, Option.getD_some]
        rw [show 2 * N = 2 * 0 + 2 by omega]; rw [hBase0] at hBranch
        simp only [DropSliceReady, emp_sepConj, ↓reduceIte] at hBranch ⊢
        exact Entails.trans (by sep_perm) hBranch
      · have hremNe : rem ≠ 0 := by omega
        simp only [beq_false_of_ne hlast, Bool.false_eq_true, ↓reduceIte]; refine wpTerm_condBr_prog ?_
        dsimp only [ProofLib.V4.envGet, ProofLib.V4.Val.asBool, ProofLib.V4.envGetList,
          List.getD, List.getElem?_cons_zero, Option.getD_some]
        rw [hBase0] at hBranch; simp only [hremNe, ↓reduceIte] at hBranch
        exact Entails.trans (by sep_perm) hBranch
    · simp only [beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte]
      prog_pure_n 2; prog_load; prog_pure_n 2; dsimp only [wpOps]
      by_cases hlast : i + 1 = N
      · have hrem0 : rem = 0 := by omega
        subst hrem0; simp only [hlast, beq_self_eq_true, ↓reduceIte]; refine wpTerm_condBr_prog ?_
        dsimp only [ProofLib.V4.envGet, ProofLib.V4.Val.asBool, ProofLib.V4.envGetList,
          List.getD, List.getElem?_cons_zero, Option.getD_some]
        rw [show 2 * N = 2 * i + 2 by omega]
        simp only [DropSliceReady, emp_sepConj, ↓reduceIte] at hBranch ⊢
        exact Entails.trans (by sep_perm) hBranch
      · have hremNe : rem ≠ 0 := by omega
        simp only [beq_false_of_ne hlast, Bool.false_eq_true, ↓reduceIte]; refine wpTerm_condBr_prog ?_
        dsimp only [ProofLib.V4.envGet, ProofLib.V4.Val.asBool, ProofLib.V4.envGetList,
          List.getD, List.getElem?_cons_zero, Option.getD_some]
        simp only [hremNe, ↓reduceIte] at hBranch; exact Entails.trans (by sep_perm) hBranch

/-- Generic V5 proof exporting `dropGlueFixedSpec` for any unrolled `DropSliceReady` drop glue. -/
private theorem drop_slice_v5_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (atom : CodeAtom) (fn : V4Fn)
    (hints : Arm64AtomHints) (ccTable : CallConvTable Arm64Loc)
    (basePtr : BitVec 64) (totalSize N elemShift align physAvail slotsAvail deallocSN : Nat)
    (ownPred tailFixed : SepProp)
    (hN : 1 ≤ N) (hsh : elemShift ≤ 2) (hSz : 24 * N ≤ totalSize)
    (hCheck : checkDropSliceFn fn N elemShift align = true)
    (hCc0 : ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false))
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false))
    (hFrame : hints.frameSize = 32)
    (hCallees : hints.callees = [
      { sym := 0, target := TargetRef.sym rustDeallocSym false,
        addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv, preserveDRegs := [] }])
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      (∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc) (sig : CallSig)
          (spec : V4CallSpec SepProp),
        desc ∈ hints.callees → ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc deallocSN desc.flavor = some sig →
        envCtx.calls desc.sym desc.ccId spec →
        pl.isUndefWeakTarget desc.target = false ∧
          ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
            (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (hints.frameSize + deallocSN) .sysv
        (FrameChunksAbLayout hints.frameSize hints.chunks) fn)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN))
    (hToSlice : ownPred ⊢ |==> (DropSliceReady m.Block (2 ^ elemShift) basePtr N ∗ tailFixed))
    (hPostMerge : (ptsToUninit basePtr (24 * N) ∗ tailFixed) ⊢ ptsToUninit basePtr totalSize) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (dropGlueFixedSpec m.Heap basePtr totalSize ownPred physAvail slotsAvail (32 + deallocSN)) := by
  obtain ⟨hEntry, hAllocas, hEven, hOdd, hRet⟩ := checkDropSliceFn_elim hCheck
  refine abiCallOk_single_ext_dropGlue m atom fn hints ccTable
    (TargetRef.sym rustDeallocSym false) (pl.symAddr rustDeallocSym) 3 deallocSN (32 + deallocSN)
    (deallocV4Spec m physAvail slotsAvail) basePtr totalSize physAvail slotsAvail ownPred
    hCc0 hCc1 rfl (by omega) hCallees rfl (by simp [LinkPlacement.resolveTarget])
    (dealloc_v4_fnSpecAt m physAvail slotsAvail deallocSN hdealloc_ok) hLower fun hbndTotal => ?_
  refine wpProgCall_bupd (A := arm64V4Arch)
    (Q := DropSliceReady m.Block (2 ^ elemShift) basePtr N ∗ tailFixed ∗ m.Heap physAvail slotsAvail)
    (Entails.trans (sepConj_mono_left _ hToSlice) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))) ?_
  prog_inline; intro ab _
  rw [hAllocas]; dsimp only [ProofLib.Core.V5.midAllocaRes, ProofLib.Core.V5.midAllocaResAux, List.map, wpFnTerm]
  change (_ ∗ emp) ⊢ _; rw [sepConj_emp, hEntry]
  let P0 : MidProg := MidProg.empty.add 1
    { cc := 0, abPred := FrameChunksAbLayout hints.frameSize hints.chunks, fn := fn }
  let ext0 : Arm64EnvCtx :=
    (Arm64EnvCtx.empty (fun s => if s = 0 then pl.symAddr rustDeallocSym else pl.atomAddr atom.id) ccTable).withCall
      0 1 (deallocV4Spec m physAvail slotsAvail)
  let cfg0 : Arm64CallCfg := { tlsBase := 0#64 }
  let A0 := progArch arm64V4Arch .erased P0 ext0 cfg0 (fun o _ => onExit o)
  have hMain := wpBlockTerm_dropSlice_aux m P0 ext0 cfg0 fn ab basePtr N
    elemShift align physAvail slotsAvail tailFixed hsh (by omega) hEven hOdd hRet
    rfl (Or.inl ⟨rfl, rfl, rfl⟩) N 0 emp (by omega)
    (by rw [Nat.mul_zero, ptsToUninit_zero]; exact bupd_intro _)
  have hNne : N ≠ 0 := by omega
  have hBase0 : basePtr + BitVec.ofNat 64 (24 * 0) = basePtr := by simp
  simp only [hNne, ↓reduceIte, emp_sepConj, hBase0] at hMain
  refine Entails.trans hMain (ProofLib.V4.wpBlockTerm_mono A0 .erased ext0 cfg0 fn ab
    ?_ ?_ (fun _ _ h => h) 0 [Val.int .w64 basePtr])
  · intro rs; apply pure_sepConj_elim_left; rintro rfl
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; change (|==> _) ⊢ (|==> (emp ∗ _))
    rw [emp_sepConj]; exact bupd_mono (by sep_rw [hPostMerge]; sep_perm)
  · intro rs; apply pure_sepConj_elim_left; rintro rfl
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; change _ ⊢ (|==> (emp ∗ _))
    rw [emp_sepConj]
    exact Entails.trans (by sep_perm : _ ⊢ (ptsToUninit basePtr (24 * N) ∗ tailFixed) ∗ m.Heap physAvail slotsAvail)
      (Entails.trans (sepConj_mono_left _ hPostMerge) (bupd_intro _))

/-! ## 3. 16-Way Array Drop Glues (`[Poly; 16]` & `[SortedSet<Pt>; 16]`) -/

theorem drop_glue_poly16_flat_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat) (hlen16 : bss.length = 16)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
      (dropGlueFixedSpec m.Heap basePtr 0x180
        (FlatVecSliceOwn m.Block 2 2 basePtr bss) physAvail slotsAvail (32 + deallocSN)) :=
  drop_slice_v5_ok m dropGluePoly16Atom spqrDropStates2_l2 spqrDropStates2_hints
    spqrDropStates2_ccTable basePtr 0x180 16 1 2 physAvail slotsAvail deallocSN
    (FlatVecSliceOwn m.Block 2 2 basePtr bss) emp
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun envCtx hCalls => spqrDropStates2_lowerSoundWith onExit pl ctx envCtx deallocSN
      (fun _ => deallocSN) (Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel))
      (ctx_entails_veneers fun r hr hk => hpl.ven_poly16 r.offset (by revert r hr hk; decide))
      (fun _ _ => Nat.le_refl _) hCalls)
    hdealloc_ok
    (by rw [← hlen16]; exact Entails.trans (flatVecSliceOwn_to_dropSliceReady m basePtr bss)
          (bupd_mono (by rw [sepConj_emp]; exact Entails.rfl)))
    (by rw [sepConj_emp]; exact Entails.rfl)

theorem drop_glue_sorted_set16_flat_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat) (hlen16 : bss.length = 16)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueSortedSet16Atom.id) ctx
      (dropGlueFixedSpec m.Heap basePtr 0x180
        (FlatVecSliceOwn m.Block 4 2 basePtr bss) physAvail slotsAvail (32 + deallocSN)) :=
  drop_slice_v5_ok m dropGlueSortedSet16Atom spqrDropStates1_l2 spqrDropStates1_hints
    spqrDropStates1_ccTable basePtr 0x180 16 2 2 physAvail slotsAvail deallocSN
    (FlatVecSliceOwn m.Block 4 2 basePtr bss) emp
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun envCtx hCalls => spqrDropStates1_lowerSoundWith onExit pl ctx envCtx deallocSN
      (fun _ => deallocSN) (Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel))
      (ctx_entails_veneers fun r hr hk => hpl.ven_sorted16 r.offset (by revert r hr hk; decide))
      (fun _ _ => Nat.le_refl _) hCalls)
    hdealloc_ok
    (by rw [← hlen16]; exact Entails.trans (flatVecSliceOwn_to_dropSliceReady m basePtr bss)
          (bupd_mono (by rw [sepConj_emp]; exact Entails.rfl)))
    (by rw [sepConj_emp]; exact Entails.rfl)

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `core::ptr::drop_glue<[Poly; 16]>` on `PolySliceOwn`. -/
theorem drop_glue_poly16_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (polys : List Poly) (physAvail slotsAvail deallocSN : Nat) (hlen : polys.length = 16)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
      (dropGlueSpec m.Heap ptr 0x180
        (PolySliceOwn m.Block ptr .full polys) physAvail slotsAvail (32 + deallocSN)) := by
  rw [polySliceOwn_eq_flatVecSliceOwn]
  exact dropGlue_of_fixed (drop_glue_poly16_flat_fixed_ok m ptr _ physAvail slotsAvail deallocSN
    (by simp [hlen]) hpl hctx hdealloc_ok)

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `core::ptr::drop_glue<[Poly; 16]>` on `PointSliceOwn`. -/
theorem drop_glue_point16_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (pts : List Point) (physAvail slotsAvail deallocSN : Nat) (hlen : pts.length = 16)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
      (dropGlueSpec m.Heap ptr 0x180
        (PointSliceOwn m.Block ptr .full pts) physAvail slotsAvail (32 + deallocSN)) := by
  rw [pointSliceOwn_eq_flatVecSliceOwn]
  exact dropGlue_of_fixed (drop_glue_poly16_flat_fixed_ok m ptr _ physAvail slotsAvail deallocSN
    (by simp [hlen]) hpl hctx hdealloc_ok)

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `core::ptr::drop_glue<[SortedSet<Pt>; 16]>`. -/
theorem drop_glue_sorted_set16_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (pts : List SortedSetPt) (physAvail slotsAvail deallocSN : Nat) (hlen : pts.length = 16)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueSortedSet16Atom.id) ctx
      (dropGlueSpec m.Heap ptr 0x180
        (SortedSetSliceOwn m.Block ptr .full pts) physAvail slotsAvail (32 + deallocSN)) := by
  rw [sortedSetSliceOwn_eq_flatVecSliceOwn]
  exact dropGlue_of_fixed (drop_glue_sorted_set16_flat_fixed_ok m ptr _ physAvail slotsAvail deallocSN
    (by simp [hlen]) hpl hctx hdealloc_ok)

/-! ## 4. `PolyEncoder` & `PolyDecoder` Decomposition & `PolyEncoder` Drop Glue -/

private theorem enc_arm_to_flat16 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (tag idx : BitVec 32) {pad0 pad1 : List (BitVec 8)} (hp0 : pad0.length = 4) (hp1 : pad1.length = 4)
    (bss : List (List (BitVec 8))) :
    (ptsTo (ptr + 4#64) .full pad0 ∗ ptsToU32 (ptr + 0x188#64) .full idx ∗
      ptsTo (ptr + 0x18c#64) .full pad1 ∗ ⌜bss.length = 16⌝ ∗
      ptsToU32 ptr .full tag ∗ FlatVecSliceOwn block 2 2 (ptr + 8#64) bss) ⊢
      |==> ∃ₛ bss' : List (List (BitVec 8)), ⌜bss'.length = 16⌝ ∗ ptsToUninit ptr 8 ∗
        FlatVecSliceOwn block 2 2 (ptr + 8#64) bss' ∗ ptsToUninit (ptr + 0x188#64) 8 := by
  have h18c : ptr + 0x18c#64 = (ptr + 0x188#64) + 4#64 := by rw [BitVec.add_assoc]; rfl
  have hhi := pair_u32_pad4_to_uninit8 (ptr + 0x188#64) idx pad1 hp1; rw [← h18c] at hhi
  sep_rw [pair_u32_pad4_to_uninit8 ptr tag pad0 hp0, hhi]
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜bss.length = 16⌝ ∗
    (ptsToUninit ptr 8 ∗ FlatVecSliceOwn block 2 2 (ptr + 8#64) bss ∗ ptsToUninit (ptr + 0x188#64) 8)) ?_
  refine pure_sepConj_elim_left fun hlen =>
    Entails.trans (pure_sepConj_intro_left hlen Entails.rfl)
      (sepExists_intro (fun bss' => ⌜bss'.length = 16⌝ ∗ ptsToUninit ptr 8 ∗
        FlatVecSliceOwn block 2 2 (ptr + 8#64) bss' ∗ ptsToUninit (ptr + 0x188#64) 8) bss)

theorem polyEncoderOwn_to_flat16 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderOwn block ptr .full enc ⊢
      |==> ∃ₛ bss : List (List (BitVec 8)), ⌜bss.length = 16⌝ ∗ ptsToUninit ptr 8 ∗
        FlatVecSliceOwn block 2 2 (ptr + 8#64) bss ∗ ptsToUninit (ptr + 0x188#64) 8 := by
  unfold PolyEncoderOwn
  apply sepExists_elim; intro pad0; apply sepExists_elim; intro pad1
  apply pure_sepConj_elim_left; intro ⟨_, hp0, hp1⟩
  cases enc.s with
  | points pts =>
    dsimp only; rw [pointSliceOwn_eq_flatVecSliceOwn, ← List.length_map (fun p : Point => gf16ListLeBytes p.value)]
    exact enc_arm_to_flat16 block ptr 0#32 enc.idx hp0 hp1 _
  | polys polys =>
    dsimp only; rw [polySliceOwn_eq_flatVecSliceOwn, ← List.length_map (fun p : Poly => gf16ListLeBytes p.coefficients)]
    exact enc_arm_to_flat16 block ptr 1#32 enc.idx hp0 hp1 _

theorem polyDecoderOwn_to_flat16 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderOwn block ptr .full dec ⊢
      |==> ∃ₛ bss : List (List (BitVec 8)), ⌜bss.length = 16⌝ ∗
        FlatVecSliceOwn block 4 2 ptr bss ∗ ptsToUninit (ptr + 0x180#64) 16 := by
  unfold PolyDecoderOwn
  apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; intro ⟨_, hlen, _, hpad⟩
  rw [sortedSetSliceOwn_eq_flatVecSliceOwn]
  have h188 : ptr + 0x188#64 = (ptr + 0x180#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  have h189 : ptr + 0x189#64 = (ptr + 0x180#64) + 9#64 := by rw [BitVec.add_assoc]; rfl
  have htail := decoder_tail16_to_uninit (ptr + 0x180#64)
    (BitVec.ofNat 64 dec.ptsNeeded) (if dec.isComplete then 1#8 else 0#8) pad hpad
  rw [← h188, ← h189] at htail
  sep_rw [htail]
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_
    (sepExists_intro (fun bss' => ⌜bss'.length = 16⌝ ∗
      FlatVecSliceOwn block 4 2 ptr bss' ∗ ptsToUninit (ptr + 0x180#64) 16)
      (dec.pts.map fun s => ptListLeBytes s.vec))
  exact pure_sepConj_intro_left (by simp [hlen]) (by sep_perm)

private def poly16DropAnySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := 32 + deallocSN
  pre rb := ∃ₛ bss : List (List (BitVec 8)), ⌜bss.length = 16 ∧ rb.x0.toNat + 0x180 ≤ 2 ^ 64⌝ ∗
    FlatVecSliceOwn m.Block 2 2 rb.x0 bss ∗ m.Heap physAvail slotsAvail
  post rb _ := ptsToUninit rb.x0 0x180 ∗ m.Heap physAvail slotsAvail

private def poly16DropV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 0
    (fun | [p] => ∃ₛ bss : List (List (BitVec 8)), ⌜bss.length = 16 ∧ p.toNat + 0x180 ≤ 2 ^ 64⌝ ∗
             FlatVecSliceOwn m.Block 2 2 p bss ∗ m.Heap physAvail slotsAvail
         | _ => ⌜False⌝)
    (fun | [p], _ => ptsToUninit p 0x180 ∗ m.Heap physAvail slotsAvail | _, _ => ⌜False⌝)

private theorem poly16_drop_v4_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr dropGluePoly16Atom.id)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 1 0 (32 + deallocSN) .sysv)
        (poly16DropV4Spec m physAvail slotsAvail)) := by
  have hAny : AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
      (poly16DropAnySpec m physAvail slotsAvail deallocSN) := by
    apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [poly16DropAnySpec]
    refine Reaches.mono_pre (P' := (∃ₛ bss : List (List (BitVec 8)),
      ⌜bss.length = 16 ∧ rb.x0.toNat + 0x180 ≤ 2 ^ 64⌝ ∗
      FlatVecSliceOwn m.Block 2 2 rb.x0 bss ∗ m.Heap physAvail slotsAvail) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN))) (by sep_perm) ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bss => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hbss16, _⟩ => ?_
    have h1 := drop_glue_poly16_flat_fixed_ok m rb.x0 bss physAvail slotsAvail deallocSN
      hbss16 hpl hctx hdealloc_ok
    refine Reaches.mono_pre ?_ (h1 rb (32 + deallocSN) hsp (Nat.le_refl _))
    dsimp only [dropGlueFixedSpec, dropGlueSpec]; sep_cancel
  exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hAny (by decide) (by decide)

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `core::ptr::drop_glue<PolyEncoder>` (`0x190 = 400` B). -/
theorem drop_glue_poly_encoder_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePolyEncoderAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x190
        (PolyEncoderOwn m.Block ptr .full enc) physAvail slotsAvail (32 + deallocSN)) := by
  apply dropGlue_of_fixed
  refine abiCallOk_single_ext_dropGlue m dropGluePolyEncoderAtom spqrDropStates3_l2
    spqrDropStates3_hints spqrDropStates3_ccTable (TargetRef.atom dropGluePoly16Atom.id 0)
    (pl.atomAddr dropGluePoly16Atom.id) 1 (32 + deallocSN) (32 + deallocSN)
    (poly16DropV4Spec m physAvail slotsAvail) ptr 0x190 physAvail slotsAvail
    (PolyEncoderOwn m.Block ptr .full enc) rfl rfl rfl (by change 0 + _ = _; omega) rfl rfl
    (by simp [LinkPlacement.resolveTarget])
    (poly16_drop_v4_fnSpecAt m physAvail slotsAvail deallocSN hpl hctx hdealloc_ok)
    (fun envCtx hCalls => spqrDropStates3_lowerSoundWith onExit pl ctx envCtx (32 + deallocSN)
      (fun _ => 32 + deallocSN) (Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel))
      (ctx_entails_veneers fun r hr hk => by
        rw [show r.offset = 4 by revert r hr hk; decide]; exact hpl.ven_poly_enc)
      (fun _ _ => Nat.le_refl _) hCalls) fun hbnd400 => ?_
  have hsplit_post : ptsToUninit ptr 0x190 =
      (ptsToUninit ptr 8 ∗ (ptsToUninit (ptr + 8#64) 0x180 ∗ ptsToUninit (ptr + 0x188#64) 8)) := by
    have ha392 : ptr + 0x188#64 = (ptr + 8#64) + BitVec.ofNat 64 0x180 := by rw [BitVec.add_assoc]; rfl
    rw [ha392, ← ptsToUninit_add (by decide : 0x180 + 8 ≤ 2 ^ 64),
      show ptr + 8#64 = ptr + BitVec.ofNat 64 8 from rfl,
      ← ptsToUninit_add (by decide : 8 + (0x180 + 8) ≤ 2 ^ 64)]
  have hbnd384 : (ptr + 8#64).toNat + 0x180 ≤ 2 ^ 64 :=
    add_ofNat_bound (a := 8) (b := 0x180) (by decide) (by omega)
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter; prog_pure_n 2; dsimp only [wpOps]
  refine wpProgTerm_tailCall_ext_gpr0_bupd (xs := [ptr + 8#64])
    (F := ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 0x188#64) 8)
    rfl (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl ?_ ?_
  · dsimp only
    refine Entails.trans (sepConj_mono_left _ (polyEncoderOwn_to_flat16 m.Block ptr enc)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro bss
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hbss16
    refine Entails.trans ?_
      (sepConj_mono_left _ (sepExists_intro (fun bss' =>
        ⌜bss'.length = 16 ∧ (ptr + 8#64).toNat + 0x180 ≤ 2 ^ 64⌝ ∗
        FlatVecSliceOwn m.Block 2 2 (ptr + 8#64) bss' ∗ m.Heap physAvail slotsAvail) bss))
    refine Entails.trans (by sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hbss16, hbnd384⟩ Entails.rfl))
  · dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; rw [hsplit_post]; sep_perm

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `core::ptr::drop_glue<PolyEncoder>` on `PolyEncoderTag64Own`. -/
theorem drop_glue_poly_encoder_tag64_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePolyEncoderAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x190
        (PolyEncoderTag64Own m.Block ptr .full enc) physAvail slotsAvail (32 + deallocSN)) := by
  refine AbiCallOk.conseq
    (spec := dropGlueSpec m.Heap ptr 0x190
      (PolyEncoderOwn m.Block ptr .full enc) physAvail slotsAvail (32 + deallocSN))
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.rfl)
    (drop_glue_poly_encoder_ok m ptr enc physAvail slotsAvail deallocSN hpl hctx hdealloc_ok)
  exact sepConj_mono_right _
    (sepConj_mono_left _ (polyEncoderTag64Own_entails_polyEncoderOwn m.Block ptr .full enc))

/-! ## 5. Shared `DropSliceReady m.Block 1` Helpers & Runtime `Unchunked` Drop Glues -/

theorem bvec2_to_slice {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (p : BitVec 64) (v0 v1 : List (BitVec 8)) :
    (SpqrByteVecOwn m.Block p .full v0 ∗ SpqrByteVecOwn m.Block (p + 24#64) .full v1) ⊢
      |==> DropSliceReady m.Block 1 p 2 := by
  simpa [SpqrByteVecSliceOwn, sepConj_emp] using byteVecSliceOwn_to_dropSliceReady m p [v0, v1]

theorem bvec3_to_slice {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (p : BitVec 64) (v0 v1 v2 : List (BitVec 8)) :
    (SpqrByteVecOwn m.Block p .full v0 ∗ SpqrByteVecOwn m.Block (p + 24#64) .full v1 ∗
      SpqrByteVecOwn m.Block (p + 48#64) .full v2) ⊢ |==> DropSliceReady m.Block 1 p 3 := by
  have ha48 : (p + 24#64) + 24#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  simpa [SpqrByteVecSliceOwn, ha48, sepConj_emp, sepConj_assoc] using
    byteVecSliceOwn_to_dropSliceReady m p [v0, v1, v2]

theorem bvec4_to_slice {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (p : BitVec 64) (v0 v1 v2 v3 : List (BitVec 8)) :
    (SpqrByteVecOwn m.Block p .full v0 ∗ SpqrByteVecOwn m.Block (p + 24#64) .full v1 ∗
      SpqrByteVecOwn m.Block (p + 48#64) .full v2 ∗ SpqrByteVecOwn m.Block (p + 72#64) .full v3) ⊢
      |==> DropSliceReady m.Block 1 p 4 := by
  have ha48 : (p + 24#64) + 24#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  have ha72 : (p + 48#64) + 24#64 = p + 72#64 := by rw [BitVec.add_assoc]; rfl
  simpa [SpqrByteVecSliceOwn, ha48, ha72, sepConj_emp, sepConj_assoc] using
    byteVecSliceOwn_to_dropSliceReady m p [v0, v1, v2, v3]

theorem bvec5_to_slice {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (p : BitVec 64) (v0 v1 v2 v3 v4 : List (BitVec 8)) :
    (SpqrByteVecOwn m.Block p .full v0 ∗ SpqrByteVecOwn m.Block (p + 24#64) .full v1 ∗
      SpqrByteVecOwn m.Block (p + 48#64) .full v2 ∗ SpqrByteVecOwn m.Block (p + 72#64) .full v3 ∗
      SpqrByteVecOwn m.Block (p + 96#64) .full v4) ⊢ |==> DropSliceReady m.Block 1 p 5 := by
  have ha48 : (p + 24#64) + 24#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  have ha72 : (p + 48#64) + 24#64 = p + 72#64 := by rw [BitVec.add_assoc]; rfl
  have ha96 : (p + 72#64) + 24#64 = p + 96#64 := by rw [BitVec.add_assoc]; rfl
  simpa [SpqrByteVecSliceOwn, ha48, ha72, ha96, sepConj_emp, sepConj_assoc] using
    byteVecSliceOwn_to_dropSliceReady m p [v0, v1, v2, v3, v4]

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `unchunked::send_ek::EkSent` (`0x50 = 80` B). -/
theorem drop_glue_unchunked_ek_sent_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (u : EkSent (spqrAuthApi F))
    (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueUnchunkedEkSentAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x50
        (UnchunkedEkSentOwn m.Block ptr .full u) physAvail slotsAvail (32 + deallocSN)) :=
  dropGlue_of_fixed <|
    drop_slice_v5_ok m dropGlueUnchunkedEkSentAtom spqrDropStates5_l2 spqrDropStates5_hints
      spqrDropStates5_ccTable ptr 0x50 3 0 1 physAvail slotsAvail deallocSN
      (UnchunkedEkSentOwn m.Block ptr .full u) (ptsToUninit (ptr + 72#64) 8)
      (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
      (fun envCtx hCalls => spqrDropStates5_lowerSoundWith onExit pl ctx envCtx deallocSN
        (fun _ => deallocSN) (Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel))
        (ctx_entails_veneers fun r hr hk => hpl.ven_uc_ek_sent r.offset (by revert r hr hk; decide))
        (fun _ _ => Nat.le_refl _) hCalls)
      hdealloc_ok
      (by
        dsimp only [UnchunkedEkSentOwn, AuthenticatorOwn]
        apply pure_sepConj_elim_left; intro _; rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro _
        sep_rw [bvec3_to_slice m ptr u.auth.rootKey u.auth.macKey u.dk,
          ptsTo_uninit_of_full (ptr + 72#64) (leBytes64 u.epoch)]
        rw [ProofLib.Core.V5.leBytes64_len]; sep_frame)
      (by rw [show ptr + 72#64 = ptr + BitVec.ofNat 64 72 from rfl,
            ← ptsToUninit_add (by decide : 72 + 8 ≤ 2 ^ 64)]; exact Entails.rfl)

/-- Shared 5-`Vec<u8>` + `u64` contract (`0x80 = 128` B) for `dropGlueUnchunkedCt1SentAtom`. -/
theorem drop_glue_unchunked_5vec_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (v0 v1 v2 v3 v4 : List (BitVec 8)) (epoch : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueUnchunkedCt1SentAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x80
        (SpqrByteVecOwn m.Block ptr .full v0 ∗ SpqrByteVecOwn m.Block (ptr + 24#64) .full v1 ∗
          SpqrByteVecOwn m.Block (ptr + 0x30#64) .full v2 ∗
          SpqrByteVecOwn m.Block (ptr + 0x48#64) .full v3 ∗
          SpqrByteVecOwn m.Block (ptr + 0x60#64) .full v4 ∗
          ptsToU64 (ptr + 0x78#64) .full epoch)
        physAvail slotsAvail (32 + deallocSN)) :=
  drop_slice_v5_ok m dropGlueUnchunkedCt1SentAtom spqrDropStates4_l2 spqrDropStates4_hints
    spqrDropStates4_ccTable ptr 0x80 5 0 1 physAvail slotsAvail deallocSN
    (SpqrByteVecOwn m.Block ptr .full v0 ∗ SpqrByteVecOwn m.Block (ptr + 24#64) .full v1 ∗
      SpqrByteVecOwn m.Block (ptr + 0x30#64) .full v2 ∗ SpqrByteVecOwn m.Block (ptr + 0x48#64) .full v3 ∗
      SpqrByteVecOwn m.Block (ptr + 0x60#64) .full v4 ∗ ptsToU64 (ptr + 0x78#64) .full epoch)
    (ptsToUninit (ptr + 120#64) 8)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun envCtx hCalls => spqrDropStates4_lowerSoundWith onExit pl ctx envCtx deallocSN
      (fun _ => deallocSN) (Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel))
      (ctx_entails_veneers fun r hr hk => hpl.ven_uc_ct1_sent r.offset (by revert r hr hk; decide))
      (fun _ _ => Nat.le_refl _) hCalls)
    hdealloc_ok
    (by sep_rw [bvec5_to_slice m ptr v0 v1 v2 v3 v4,
          ptsTo_uninit_of_full (ptr + 120#64) (leBytes64 epoch)]
        rw [ProofLib.Core.V5.leBytes64_len]; sep_frame)
    (by rw [show ptr + 120#64 = ptr + BitVec.ofNat 64 120 from rfl,
          ← ptsToUninit_add (by decide : 120 + 8 ≤ 2 ^ 64)]; exact Entails.rfl)

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `unchunked::send_ct::Ct1Sent` (`0x80 = 128` B). -/
theorem drop_glue_unchunked_ct1_sent_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (u : Ct1Sent (spqrAuthApi F))
    (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueUnchunkedCt1SentAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x80
        (UnchunkedCt1SentOwn m.Block ptr .full u) physAvail slotsAvail (32 + deallocSN)) := by
  have h5 := drop_glue_unchunked_5vec_fixed_ok m ptr u.auth.rootKey u.auth.macKey u.hdr u.es u.ct1
    u.epoch physAvail slotsAvail deallocSN hpl hctx hdealloc_ok
  apply dropGlue_of_fixed
  refine AbiCallOk.conseq (spec := dropGlueFixedSpec m.Heap ptr 0x80
    (SpqrByteVecOwn m.Block ptr .full u.auth.rootKey ∗ SpqrByteVecOwn m.Block (ptr + 24#64) .full u.auth.macKey ∗
      SpqrByteVecOwn m.Block (ptr + 0x30#64) .full u.hdr ∗ SpqrByteVecOwn m.Block (ptr + 0x48#64) .full u.es ∗
      SpqrByteVecOwn m.Block (ptr + 0x60#64) .full u.ct1 ∗ ptsToU64 (ptr + 0x78#64) .full u.epoch)
    physAvail slotsAvail (32 + deallocSN)) (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.rfl) h5
  dsimp only [dropGlueFixedSpec, dropGlueSpec, UnchunkedCt1SentOwn, AuthenticatorOwn]
  refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
  apply pure_sepConj_elim_left; intro _; rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro _; sep_perm

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `unchunked::send_ct::Ct1SentEkReceived` (`0x80 = 128` B). -/
theorem drop_glue_unchunked_ct1_sent_ek_received_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (u : Ct1SentEkReceived (spqrAuthApi F))
    (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueUnchunkedCt1SentAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x80
        (UnchunkedCt1SentEkReceivedOwn m.Block ptr .full u) physAvail slotsAvail (32 + deallocSN)) := by
  have h5 := drop_glue_unchunked_5vec_fixed_ok m ptr u.auth.rootKey u.auth.macKey u.es u.ek u.ct1
    u.epoch physAvail slotsAvail deallocSN hpl hctx hdealloc_ok
  apply dropGlue_of_fixed
  refine AbiCallOk.conseq (spec := dropGlueFixedSpec m.Heap ptr 0x80
    (SpqrByteVecOwn m.Block ptr .full u.auth.rootKey ∗ SpqrByteVecOwn m.Block (ptr + 24#64) .full u.auth.macKey ∗
      SpqrByteVecOwn m.Block (ptr + 0x30#64) .full u.es ∗ SpqrByteVecOwn m.Block (ptr + 0x48#64) .full u.ek ∗
      SpqrByteVecOwn m.Block (ptr + 0x60#64) .full u.ct1 ∗ ptsToU64 (ptr + 0x78#64) .full u.epoch)
    physAvail slotsAvail (32 + deallocSN)) (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.rfl) h5
  dsimp only [dropGlueFixedSpec, dropGlueSpec, UnchunkedCt1SentEkReceivedOwn, AuthenticatorOwn]
  refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
  apply pure_sepConj_elim_left; intro _; rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro _; sep_perm

end LibsignalBinary.Proofs.Spqr.ProtoDropStates
