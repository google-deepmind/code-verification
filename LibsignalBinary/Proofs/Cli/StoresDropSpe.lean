/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5DropGlueSpeDecomp

/-!
# `libsignal_cli` & `libsignal_cli_handshake` `drop_glue<SignalProtocolError>` (`Cli.StoresDropSpe`)

Proves `0-sorry` `AbiCallOk` contracts (`_val_atom_ok`, `_any_atom_ok`, `_atom_ok`) for
`cliDropGlueSpeAtom` via ProofLib V5 (`CliV5DropGlueSpeDecomp`) and transfers them to
`handshakeDropGlueSpeAtom` (`46i` + `.rodata` jump tables) via `AutoCliTransfer` (`rfl_kernel`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDropSpe

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails Reaches
  ptsTo ptsToU64 ptsToUninit ptsToUninit_add sepConj_assoc sepConj_comm
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup bupd_intro bupd_mono bupd_trans
  roDataAtomLoaded_extract_slice stackFrame_ptsTo_to_uninit_len
)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.LibsignalSession (SignalProtocolError)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord RustVecU8Own
  isSpeStringTag isSpeCopyTag SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement CliStoresDropLoadedCtx freeBlockNoRefundSpec dealloc_no_refund_in_runtime_ctx
  cliDropGlueSpeAtom cliDropGlueSpeJtAtom handshakeDropGlueSpeAtom handshakeDropGlueSpeJtAtom
  pure_eq_true ofNat64_eq_zero_iff
)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap ctx_codeAtomLoaded_of_checkTwin ctx_roDataAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)

private theorem spe_tag_facts {tag : Nat} (hle : tag ≤ 34) :
    (speTagBaseWord + BitVec.ofNat 64 tag) ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 tag ∧
    (BitVec.ofNat 64 tag).ult 35#64 = true ∧
    (27#64).ult (BitVec.ofNat 64 tag) = decide (27 < tag) := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => decide
  | n + 35 => omega

private theorem cli_spe_jt_copy_byte {tag : Nat} (hle : tag ≤ 27) (hcopy : isSpeCopyTag tag = true) :
    cliDropGlueSpeJtAtom.bytes.getD tag 0#8 = 27#8 := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => revert hcopy; decide
  | n + 28 => omega

private theorem cli_spe_jt_string_byte {tag : Nat} (hstr : isSpeStringTag tag = true) :
    tag ≤ 27 ∧ cliDropGlueSpeJtAtom.bytes.getD tag 0#8 = 0#8 := by
  have hle : tag ≤ 27 := by simp only [isSpeStringTag, Bool.or_eq_true, beq_iff_eq] at hstr; omega
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => revert hstr; decide

private theorem cli_spe_jt_19_byte : cliDropGlueSpeJtAtom.bytes.getD 19 0#8 = 19#8 := by decide

private theorem cli_spe_jt_slice_eq {idx : Nat} (hle : idx ≤ 27) :
    idx + 1 ≤ cliDropGlueSpeJtAtom.size ∧
    (cliDropGlueSpeJtAtom.bytes.drop idx).take 1 = [cliDropGlueSpeJtAtom.bytes.getD idx 0#8] := by
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => decide
  | n + 28 => omega

private theorem ctx_cli_jt_byte {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hro : ctx ⊢ RODataAtomLoaded cliDropGlueSpeJtAtom pl) (idx : Nat) (hle : idx ≤ 27) :
    ctx ⊢ ptsTo (pl.atomAddr cliDropGlueSpeJtAtom.id + BitVec.ofNat 64 idx) .discarded
      [cliDropGlueSpeJtAtom.bytes.getD idx 0#8] := by
  obtain ⟨hsub, htake⟩ := cli_spe_jt_slice_eq hle
  refine hro.trans ?_
  rw [← htake]
  exact roDataAtomLoaded_extract_slice hsub

private theorem bupd_forget_niche_tail (p w : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 40) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full bs) ⊢ |==> ptsToUninit p 48 := by
  refine Entails.trans (ProofLib.Arm64.V5.bupd_pair (ProofLib.Arm64.V5.ptsToU64_to_uninit p w)
    (stackFrame_ptsTo_to_uninit_len hlen)) (bupd_mono ?_)
  rw [← ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)]
  exact Entails.rfl

private theorem bupd_forget_vecHdr24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  have h12 : (ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢ |==> ptsToUninit (p + 8#64) 16 := by
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair (ProofLib.Arm64.V5.ptsToU64_to_uninit _ w1)
      (ProofLib.Arm64.V5.ptsToU64_to_uninit _ w2)) (bupd_mono ?_)
    rw [show p + 16#64 = (p + 8#64) + BitVec.ofNat 64 8 by bv_omega,
      ← ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)]
    exact Entails.rfl
  refine Entails.trans (ProofLib.Arm64.V5.bupd_pair (ProofLib.Arm64.V5.ptsToU64_to_uninit p w0) h12) (bupd_mono ?_)
  rw [← ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)]
  exact Entails.rfl

private theorem bupd_forget_string_48 (p wTag w0 w1 w2 : BitVec 64) (tail16 : List (BitVec 8))
    (htail : tail16.length = 16) :
    (ptsToU64 p .full wTag ∗
      (ptsToU64 (p + 8#64) .full w0 ∗ ptsToU64 ((p + 8#64) + 8#64) .full w1 ∗ ptsToU64 ((p + 8#64) + 16#64) .full w2) ∗
      ptsTo (p + 32#64) .full tail16) ⊢ |==> ptsToUninit p 48 := by
  have h32 : (ptsToU64 p .full wTag ∗
      (ptsToU64 (p + 8#64) .full w0 ∗ ptsToU64 ((p + 8#64) + 8#64) .full w1 ∗ ptsToU64 ((p + 8#64) + 16#64) .full w2)) ⊢
      |==> ptsToUninit p 32 := by
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair (ProofLib.Arm64.V5.ptsToU64_to_uninit p wTag)
      (bupd_forget_vecHdr24 (p + 8#64) w0 w1 w2)) (bupd_mono ?_)
    rw [← ptsToUninit_add (addr := p) (m := 8) (n := 24) (by decide)]
    exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 p .full wTag ∗
        (ptsToU64 (p + 8#64) .full w0 ∗ ptsToU64 ((p + 8#64) + 8#64) .full w1 ∗ ptsToU64 ((p + 8#64) + 16#64) .full w2)) ∗
      ptsTo (p + 32#64) .full tail16) ?_
  refine Entails.trans (ProofLib.Arm64.V5.bupd_pair h32 (stackFrame_ptsTo_to_uninit_len htail)) (bupd_mono ?_)
  rw [← ptsToUninit_add (addr := p) (m := 32) (n := 16) (by decide)]
  exact Entails.rfl

private theorem bupd_forget_snf_48 (p w0 w1 w2 : BitVec 64) (tail24 : List (BitVec 8))
    (htail : tail24.length = 24) :
    ((ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗
      ptsTo (p + 24#64) .full tail24) ⊢ |==> ptsToUninit p 48 := by
  refine Entails.trans (ProofLib.Arm64.V5.bupd_pair (bupd_forget_vecHdr24 p w0 w1 w2)
    (stackFrame_ptsTo_to_uninit_len htail)) (bupd_mono ?_)
  rw [← ptsToUninit_add (addr := p) (m := 24) (n := 24) (by decide)]
  exact Entails.rfl

private theorem bupd_forget_vec_data (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit bufPtr cap := by
  refine Entails.trans (ProofLib.Arm64.V5.bupd_pair (stackFrame_ptsTo_to_uninit_len (len := bs.length) rfl)
    (bupd_intro _)) (bupd_mono ?_)
  rw [← ptsToUninit_add (addr := bufPtr) (m := bs.length) (n := cap - bs.length) (by omega),
    Nat.add_sub_cancel' hle]
  exact Entails.rfl

@[expose] def dropGlueSpeValSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (rv : SpeRuntimeVal) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ SignalProtocolErrorValOwn block selfPtr .full rv ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 48 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueSpeValSpec

section DropGlueSpeV5

open ProofLib.V4 (SymId CallConvTable V4CallSpec)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx arm64V4Arch aapcs64CallConv FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr wpProgTerm_tailCall_ext_gpr1_bupd)
open GeneratedLean.VDec.CliV5DropGlueSpeDecomp (
  cliDropGlueSpe_cc cliDropGlueSpe_ccTable cliDropGlueSpe_hints cliDropGlueSpe_l2
  cliDropGlueSpe_lowerSoundWith
)

private abbrev dropSpeEntrySym : SymId := 3

private def dropSpeStackOf (freeStackNeed : Nat) : SymId → Nat
  | 2 => freeStackNeed
  | 3 => 32 + freeStackNeed
  | _ => 0

private def deallocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun xs => match xs with
      | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ => m.Heap pa sa)

private def dropSpeExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) : Arm64EnvCtx where
  symAddr
    | 0 => pl.atomAddr cliDropGlueSpeJtAtom.id
    | 1 => pl.atomAddr cliDropGlueSpeAtom.id
    | 2 => pl.symAddr rustDeallocSym
    | _ => pl.atomAddr cliDropGlueSpeAtom.id
  callConvs := cliDropGlueSpe_ccTable
  calls s cId sp := s = 2 ∧ cId = 1 ∧ ∃ ptr req, sp = deallocV4Spec m ptr req pa sa
  callsInd := fun _ _ _ => False

private def dropSpeProg : MidProg :=
  MidProg.empty.add dropSpeEntrySym
    { fn := cliDropGlueSpe_l2
      cc := 0
      abPred := FrameChunksAbLayout cliDropGlueSpe_hints.frameSize cliDropGlueSpe_hints.chunks }

private theorem spe_snf_some_not_lt35 {cap : Nat} (h63 : cap < 2 ^ 63) :
    ((BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).ult 35#64) = false := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmsb : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).msb = true := by
    rw [BitVec.msb_xor, BitVec.msb_eq_toNat, htn, decide_eq_false (by omega)]; rfl
  have hx9_ge : 2 ^ 63 ≤ (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat := by
    rw [BitVec.msb_eq_toNat, decide_eq_true_eq] at hmsb; exact hmsb
  rw [BitVec.ult, show (35#64 : BitVec 64).toNat = 35 from rfl]
  exact decide_eq_false (by omega)

private theorem spe_snf_some_not_hi {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 cap - 1#64) 3#64 = false := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by
    rw [BitVec.toNat_sub, htn, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  dsimp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits]
  rw [hsub, show (3#64 : BitVec 64).toNat = 3 from rfl]
  exact decide_eq_false (by omega)

private abbrev speSwitchArms : List (ProofLib.V4.BlockId × List ProofLib.V4.VarId) :=
  [(2, [120]), (2, [120]), (10, [120]), (10, [120]), (10, [120]), (10, [120]), (10, [120]), (10, [120]),
   (10, [120]), (10, [120]), (10, [120]), (10, [120]), (2, [120]), (10, [120]), (10, [120]), (10, [120]),
   (10, [120]), (10, [120]), (2, [120]), (8, [120, 119]), (10, [120]), (10, [120]), (2, [120]), (10, [120]),
   (2, [120]), (2, [120]), (4, [120]), (2, [120])]

private theorem spe_switch_copy {tag : Nat} (hle : tag ≤ 27) (hcopy : isSpeCopyTag tag = true) :
    (speSwitchArms[tag]? <|> none) = some (10, [120]) := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => revert hcopy; decide
  | n + 28 => omega

private theorem spe_switch_string {tag : Nat} (hstr : isSpeStringTag tag = true) :
    (speSwitchArms[tag]? <|> none) = some (2, [120]) := by
  have hle : tag ≤ 27 := by simp only [isSpeStringTag, Bool.or_eq_true, beq_iff_eq] at hstr; omega
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => revert hstr; decide

private theorem abiCallOk_bupd_post_local {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec}
    (h : AbiCallOk onExit entry ctx { spec with post := fun rb rb' => |==> spec.post rb rb' }) :
    AbiCallOk onExit entry ctx spec := by
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  refine Reaches.bupd_post (Reaches.mono_post (fun pc' => ?_) (h rb cap hsp hcap))
  refine ProofLib.Arm64.V5.bupd_pair (bupd_intro _) (sepExists_elim fun rb' => ?_)
  refine Entails.trans (ProofLib.Arm64.V5.bupd_pair (bupd_intro _)
    (ProofLib.Arm64.V5.bupd_pair (bupd_intro _)
      (ProofLib.Arm64.V5.bupd_pair (bupd_intro _) Entails.rfl))) ?_
  exact bupd_mono (AtomSep.sepExists_intro
    (fun rb' => ⌜AtomSep.CalleeSavedPreservedFor AtomSep.AbiFlavor.sysv rb rb'⌝ ∗
      AtomSep.regsOwn rb' ∗ AtomSep.StackBelow rb.sp cap ∗ spec.post rb rb') rb')

/-- Context-generic `drop_glue<SignalProtocolError>` contract for `cliDropGlueSpeAtom`. -/
public theorem cli_drop_glue_spe_val_raw_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (rv : SpeRuntimeVal) (physAvail slotsAvail : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded cliDropGlueSpeAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded cliDropGlueSpeJtAtom pl)
    (hdealloc : ∀ ptr req, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv physAvail slotsAvail m.freeStackNeed) := by
  let ext := dropSpeExt m physAvail slotsAvail
  have hven : ctx ⊢ AtomVeneersLoaded cliDropGlueSpeAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hno_ven cliDropGlueSpeAtom.id))
  have hExt : Arm64ExtSound onExit ctx ext (dropSpeStackOf m.freeStackNeed) .sysv := by
    intro s cId c sig sp hcall hcc hsig
    rcases hcall with ⟨rfl, rfl, ptr, req, rfl⟩
    have hlu : cliDropGlueSpe_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
    have hc : c = aapcs64CallConv 3 1 0 0 false := Option.some.inj (hcc.symm.trans hlu)
    subst hc
    have hs : sig = AtomSep.ABI.V2.CallSig.c 3 1 m.freeStackNeed .sysv := Option.some.inj (hsig.symm.trans rfl)
    subst hs
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (hdealloc ptr req)
  have hLinked : Arm64ProgLinked onExit ctx dropSpeProg ext (dropSpeStackOf m.freeStackNeed) .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := cliDropGlueSpe_cc)
      (show cliDropGlueSpe_ccTable.lookup 0 = some cliDropGlueSpe_cc by decide) ?_
    intro envCtx hSym hInd _ hCalls
    refine cliDropGlueSpe_lowerSoundWith onExit pl ctx envCtx m.freeStackNeed
      (fun d => dropSpeStackOf m.freeStackNeed d.sym) hcode hven ?_ ?_ ?_ ?_ ?_
    · intro d hd; simp [cliDropGlueSpe_hints] at hd; rcases hd with rfl; exact Nat.le_refl _
    · intro desc calleeCc sig spec hmem hcc hsig hcall
      simp [cliDropGlueSpe_hints] at hmem; rcases hmem with rfl
      refine ⟨rfl, ?_⟩
      change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget (.sym rustDeallocSym false) 0) _
      rw [LinkPlacement.resolveTarget_sym_zero]
      exact hCalls 2 1 calleeCc sig spec hcc hsig hcall
    · intro desc hmem; simp [cliDropGlueSpe_hints] at hmem; rcases hmem with rfl
      rw [hSym]; change pl.atomAddr cliDropGlueSpeJtAtom.id = pl.resolveTarget (.atom cliDropGlueSpeJtAtom.id 0) 0
      simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
    · intro desc hmem; simp [cliDropGlueSpe_hints] at hmem; rcases hmem with rfl
      rw [hSym]; change pl.atomAddr cliDropGlueSpeAtom.id + 0#64 = pl.resolveTarget (.atom cliDropGlueSpeAtom.id 0) 0
      simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
    · intro _ _ _ _ _ _ hcall; rw [hInd] at hcall; exact hcall.elim
  refine abiCallOk_bupd_post_local ?_
  refine abiCallOk_of_wpProgCall_gpr (P := dropSpeProg) (ext := ext) (tp := 0#64)
    (stackOf := dropSpeStackOf m.freeStackNeed) (flavor := .sysv) (sym := dropSpeEntrySym) (ccId := 0)
    (nArgs := 1) (nRets := 1) hLinked
    (show cliDropGlueSpe_ccTable.lookup 0 = some (aapcs64CallConv 1 1 0 0 false) by decide)
    (Nat.le_refl _)
    (fun xs => match xs with
      | [x0] => ⌜x0 = selfPtr⌝ ∗ SignalProtocolErrorValOwn m.Block selfPtr .full rv ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit selfPtr 48 ∗ m.Heap physAvail slotsAvail))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hLen
  rw [sepConj_comm ctx, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro rfl
  cases rv with
  | copy tag payload40 =>
    dsimp only [SignalProtocolErrorValOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜x0.toNat + 48 ≤ 2 ^ 64 ∧ isSpeCopyTag tag = true ∧ payload40.length = 40⌝ ∗ _) ?_
    apply pure_sepConj_elim_left; rintro ⟨_, hcopy, hpl40⟩
    have htag34 : tag ≤ 34 := by
      simp only [isSpeCopyTag, Bool.and_eq_true, decide_eq_true_eq] at hcopy; exact hcopy.1.1.1
    obtain ⟨hxor, hlt35, hgt27⟩ := spe_tag_facts htag34
    by_cases hle27 : tag ≤ 27
    · have hbyte := cli_spe_jt_copy_byte hle27 hcopy
      have hjt := ctx_cli_jt_byte hro tag hle27; rw [hbyte] at hjt
      have hgt_f : decide (27 < tag) = false := decide_eq_false (by omega)
      refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hjt))) ?_
      prog_inline; intro ab _; wp_erased_enter_l2; prog_steps
      prog_branch_false by
        simp [hxor, hlt35, hgt27, hgt_f]
      simp only [hxor, hlt35, ↓reduceIte]
      prog_enter; prog_pure_n 3; prog_load; prog_pure_n 114
      apply ProofLib.V4.Tactics.wpOps_assert_erased
        (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dropSpeProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
      · change (_ == _) = true
        rw [beq_iff_eq]
        revert hcopy
        match tag with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
        | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 =>
            intro hcopy; first
            | (exfalso; revert hcopy; decide)
            | simp
        | n + 28 => omega
      prog_steps
      apply ProofLib.Core.V5.wpTerm_switch_erased
        (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dropSpeProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        (idx := tag) (tgt := 10) (argVars := [120]) (vals := [.int .w64 x0])
      · change (BitVec.ofNat 64 tag).toNat = tag
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · exact spe_switch_copy hle27 hcopy
      · rfl
      prog_steps
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      refine Entails.trans (by sep_cancel : _ ⊢ (ptsToU64 x0 .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (x0 + 8#64) .full payload40) ∗ m.Heap physAvail slotsAvail) ?_
      exact ProofLib.Arm64.V5.bupd_pair (bupd_forget_niche_tail x0 _ payload40 hpl40) (bupd_intro _)
    · have hgt_t : decide (27 < tag) = true := decide_eq_true (by omega)
      prog_inline; intro ab _; wp_erased_enter_l2; prog_steps
      prog_branch_true by
        simp [hxor, hlt35, hgt27, hgt_t]
      prog_steps
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      refine Entails.trans (by sep_cancel : _ ⊢ (ptsToU64 x0 .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (x0 + 8#64) .full payload40) ∗ m.Heap physAvail slotsAvail) ?_
      exact ProofLib.Arm64.V5.bupd_pair (bupd_forget_niche_tail x0 _ payload40 hpl40) (bupd_intro _)
  | withString tag strBytes tail16 =>
    dsimp only [SignalProtocolErrorValOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜x0.toNat + 48 ≤ 2 ^ 64 ∧ isSpeStringTag tag = true ∧ tail16.length = 16⌝ ∗ _) ?_
    apply pure_sepConj_elim_left; rintro ⟨_, hstr, htail16⟩
    obtain ⟨hle27, hbyte⟩ := cli_spe_jt_string_byte hstr
    obtain ⟨hxor, hlt35, hgt27⟩ := spe_tag_facts (tag := tag) (by omega)
    have hgt_f : decide (27 < tag) = false := decide_eq_false (by omega)
    have hjt := ctx_cli_jt_byte hro tag hle27; rw [hbyte] at hjt
    refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own m.Block (x0 + 8#64) .full strBytes ∗ _) ?_
    unfold RustVecU8Own
    refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun cap => ?_)
    refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun bufPtr => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(x0 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ strBytes.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ _) ?_
    apply pure_sepConj_elim_left; rintro ⟨_, hlen_le, hcap63, hbuf_nz, hbuf_bnd⟩
    refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hjt))) ?_
    prog_inline; intro ab _; wp_erased_enter_l2; prog_steps
    prog_branch_false by
      simp [hxor, hlt35, hgt27, hgt_f]
    simp only [hxor, hlt35, ↓reduceIte]
    prog_enter; prog_pure_n 3; prog_load; prog_pure_n 114
    apply ProofLib.V4.Tactics.wpOps_assert_erased
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dropSpeProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    · change (_ == _) = true
      rw [beq_iff_eq]
      revert hstr
      match tag with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
      | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 =>
          intro hstr; first
          | (exfalso; revert hstr; decide)
          | simp
      | n + 28 => omega
    prog_steps
    apply ProofLib.Core.V5.wpTerm_switch_erased
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dropSpeProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
      (idx := tag) (tgt := 2) (argVars := [120]) (vals := [.int .w64 x0])
    · change (BitVec.ofNat 64 tag).toNat = tag
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · exact spe_switch_string hstr
    · rfl
    prog_steps
    by_cases hc0 : cap = 0
    · subst hc0; simp only [↓reduceIte]
      prog_branch_true by decide
      prog_steps
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      refine Entails.trans (by sep_cancel : _ ⊢ (ptsToU64 x0 .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
          (ptsToU64 (x0 + 8#64) .full (BitVec.ofNat 64 0) ∗ ptsToU64 ((x0 + 8#64) + 8#64) .full bufPtr ∗
            ptsToU64 ((x0 + 8#64) + 16#64) .full (BitVec.ofNat 64 strBytes.length)) ∗
          ptsTo (x0 + 32#64) .full tail16) ∗ m.Heap physAvail slotsAvail) ?_
      exact ProofLib.Arm64.V5.bupd_pair (bupd_forget_string_48 x0 _ _ _ _ tail16 htail16) (bupd_intro _)
    · simp only [hc0, ↓reduceIte]
      have hcap_ne : (BitVec.ofNat 64 cap == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro h; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp h))
      prog_branch_false by exact hcap_ne
      prog_steps
      refine wpProgTerm_tailCall_ext_gpr1_bupd (P := dropSpeProg) (ext := ext)
        (preFn := fun xs => match xs with
          | [x0, _, _] => ⌜x0 = bufPtr ∧ bufPtr ≠ 0#64⌝ ∗ ptsToUninit bufPtr cap ∗ m.Block bufPtr cap ∗ m.Heap physAvail slotsAvail
          | _ => ⌜False⌝)
        (postFn := fun _ _ => m.Heap physAvail slotsAvail)
        (xs := [bufPtr, BitVec.ofNat 64 cap, 1#64])
        (F := ptsToUninit x0 48)
        rfl ⟨rfl, rfl, bufPtr, cap, rfl⟩ ?_ rfl ?_ ?_
      · rfl
      · refine Entails.trans (by sep_cancel : _ ⊢
            (ptsTo bufPtr .full strBytes ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 strBytes.length) (cap - strBytes.length)) ∗
            (ptsToU64 x0 .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
              (ptsToU64 (x0 + 8#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 ((x0 + 8#64) + 8#64) .full bufPtr ∗
                ptsToU64 ((x0 + 8#64) + 16#64) .full (BitVec.ofNat 64 strBytes.length)) ∗
              ptsTo (x0 + 32#64) .full tail16) ∗
            (m.Block bufPtr cap ∗ m.Heap physAvail slotsAvail)) ?_
        refine Entails.trans (ProofLib.Arm64.V5.bupd_pair (bupd_forget_vec_data bufPtr cap strBytes hlen_le (by omega))
          (ProofLib.Arm64.V5.bupd_pair (bupd_forget_string_48 x0 _ _ _ _ tail16 htail16) (bupd_intro _))) (bupd_mono ?_)
        refine Entails.trans (pure_sepConj_intro_left (P := _) (φ := bufPtr = bufPtr ∧ bufPtr ≠ 0#64) ⟨rfl, hbuf_nz⟩ Entails.rfl) ?_
        dsimp only; sep_perm
      · intro r0; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
        refine Entails.trans ?_ (bupd_intro _); sep_perm
  | sessionNotFound addrName tail =>
    have hjt19 := ctx_cli_jt_byte hro 19 (by decide); rw [cli_spe_jt_19_byte] at hjt19
    cases addrName with
    | none =>
      dsimp only [SignalProtocolErrorValOwn, vecNoneNicheWord]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜x0.toNat + 48 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗ _) ?_
      apply pure_sepConj_elim_left; rintro ⟨_, htail40⟩
      refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hjt19))) ?_
      prog_inline; intro ab _; wp_erased_enter_l2; prog_steps
      prog_branch_false by decide
      rw [show (if (9223372036854775807#64 : BitVec 64).ult 35#64 = true then 9223372036854775807#64 else 19#64) = 19#64 by decide]
      prog_steps
      prog_branch_true by decide
      prog_steps
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      refine Entails.trans (by sep_cancel : _ ⊢ (ptsToU64 x0 .full vecNoneNicheWord ∗ ptsTo (x0 + 8#64) .full tail) ∗ m.Heap physAvail slotsAvail) ?_
      exact ProofLib.Arm64.V5.bupd_pair (bupd_forget_niche_tail x0 vecNoneNicheWord tail htail40) (bupd_intro _)
    | some nameBytes =>
      dsimp only [SignalProtocolErrorValOwn]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜x0.toNat + 48 ≤ 2 ^ 64 ∧ tail.length = 24⌝ ∗ _) ?_
      apply pure_sepConj_elim_left; rintro ⟨_, htail24⟩
      refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own m.Block x0 .full nameBytes ∗ _) ?_
      unfold RustVecU8Own
      refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun cap => ?_)
      refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun bufPtr => ?_)
      refine Entails.trans (by sep_perm : _ ⊢ ⌜x0.toNat + 24 ≤ 2 ^ 64 ∧ nameBytes.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ _) ?_
      apply pure_sepConj_elim_left; rintro ⟨_, hlen_le, hcap63, hbuf_nz, hbuf_bnd⟩
      refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hjt19))) ?_
      by_cases hc0 : cap = 0
      · subst hc0; simp only [↓reduceIte]
        prog_inline; intro ab _; wp_erased_enter_l2; prog_steps
        prog_branch_false by decide
        rw [show (if (9223372036854775808#64 : BitVec 64).ult 35#64 = true then 9223372036854775808#64 else 19#64) = 19#64 by decide]
        prog_steps
        prog_branch_true by decide
        prog_steps
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
        refine Entails.trans (by sep_cancel : _ ⊢
            ((ptsToU64 x0 .full 0#64 ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
              ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 nameBytes.length)) ∗
              ptsTo (x0 + 24#64) .full tail) ∗ m.Heap physAvail slotsAvail) ?_
        exact ProofLib.Arm64.V5.bupd_pair (bupd_forget_snf_48 x0 _ _ _ tail htail24) (bupd_intro _)
      · simp only [hc0, ↓reduceIte]
        have hlt35 := spe_snf_some_not_lt35 hcap63
        have hhi := spe_snf_some_not_hi (by omega) hcap63
        prog_inline; intro ab _; wp_erased_enter_l2; prog_steps
        prog_branch_false by
          simp [hlt35]
        simp only [hlt35, Bool.false_eq_true, ↓reduceIte]
        prog_steps
        prog_branch_false by
          simp [hhi]
        prog_steps
        refine wpProgTerm_tailCall_ext_gpr1_bupd (P := dropSpeProg) (ext := ext)
          (preFn := fun xs => match xs with
            | [x0, _, _] => ⌜x0 = bufPtr ∧ bufPtr ≠ 0#64⌝ ∗ ptsToUninit bufPtr cap ∗ m.Block bufPtr cap ∗ m.Heap physAvail slotsAvail
            | _ => ⌜False⌝)
          (postFn := fun _ _ => m.Heap physAvail slotsAvail)
          (xs := [bufPtr, BitVec.ofNat 64 cap, 1#64])
          (F := ptsToUninit x0 48)
          rfl ⟨rfl, rfl, bufPtr, cap, rfl⟩ ?_ rfl ?_ ?_
        · rfl
        · refine Entails.trans (by sep_cancel : _ ⊢
              (ptsTo bufPtr .full nameBytes ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 nameBytes.length) (cap - nameBytes.length)) ∗
              ((ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
                ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 nameBytes.length)) ∗
                ptsTo (x0 + 24#64) .full tail) ∗
              (m.Block bufPtr cap ∗ m.Heap physAvail slotsAvail)) ?_
          refine Entails.trans (ProofLib.Arm64.V5.bupd_pair (bupd_forget_vec_data bufPtr cap nameBytes hlen_le (by omega))
            (ProofLib.Arm64.V5.bupd_pair (bupd_forget_snf_48 x0 _ _ _ tail htail24) (bupd_intro _))) (bupd_mono ?_)
          refine Entails.trans (pure_sepConj_intro_left (P := _) (φ := bufPtr = bufPtr ∧ bufPtr ≠ 0#64) ⟨rfl, hbuf_nz⟩ Entails.rfl) ?_
          dsimp only; sep_perm
        · intro r0; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          refine Entails.trans ?_ (bupd_intro _); sep_perm

end DropGlueSpeV5

private def hsDropSpeRemap : PlRemap where
  atoms := [
    (cliDropGlueSpeAtom.id, .atom handshakeDropGlueSpeAtom.id 0),
    (cliDropGlueSpeJtAtom.id, .atom handshakeDropGlueSpeJtAtom.id 0)
  ]

/-- Context-generic `drop_glue<SignalProtocolError>` contract for `handshakeDropGlueSpeAtom`,
transferred from `cli_drop_glue_spe_val_raw_ok` via `AutoCliTransfer` (`rfl_kernel`). -/
theorem handshake_drop_glue_spe_val_raw_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (rv : SpeRuntimeVal) (physAvail slotsAvail : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeDropGlueSpeAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded handshakeDropGlueSpeJtAtom pl)
    (hdealloc : ∀ ptr req, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv physAvail slotsAvail m.freeStackNeed) :=
  abiCallOk_of_twin_entry (m := hsDropSpeRemap) (aSrc := handshakeDropGlueSpeAtom)
    (aDst := cliDropGlueSpeAtom) (by rfl_kernel)
    (cli_drop_glue_spe_val_raw_ok (pl := hsDropSpeRemap.apply pl) (hsDropSpeRemap.liftMallocng m)
      selfPtr rv physAvail slotsAvail
      (hsDropSpeRemap.apply_no_veneers hno_ven)
      (ctx_codeAtomLoaded_of_checkTwin hcode (by rfl_kernel))
      (ctx_roDataAtomLoaded_of_checkTwin hro (by rfl_kernel))
      hdealloc)

theorem cli_drop_glue_spe_val_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (rv : SpeRuntimeVal) (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv physAvail slotsAvail m.freeStackNeed) :=
  cli_drop_glue_spe_val_raw_ok m selfPtr rv physAvail slotsAvail hpl.no_veneers
    (Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel))
    (fun ptr req => dealloc_no_refund_in_runtime_ctx m ptr req physAvail slotsAvail hpl hrt hm)

theorem handshake_drop_glue_spe_val_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (rv : SpeRuntimeVal) (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv physAvail slotsAvail m.freeStackNeed) :=
  handshake_drop_glue_spe_val_raw_ok m selfPtr rv physAvail slotsAvail hpl.no_veneers
    (Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel))
    (fun ptr req => dealloc_no_refund_in_runtime_ctx m ptr req physAvail slotsAvail hpl hrt hm)

@[expose] def dropGlueSpeAnySpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ SignalProtocolErrorAnyOwn block selfPtr .full ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 48 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueSpeAnySpec

private theorem drop_glue_spe_any_of_val {onExit : ProcessOutcome → Prop} {entry selfPtr : BitVec 64}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {pa sa fn : Nat}
    (hval : ∀ rv, AbiCallOk onExit entry ctx (dropGlueSpeValSpec heap block selfPtr rv pa sa fn)) :
    AbiCallOk onExit entry ctx (dropGlueSpeAnySpec heap block selfPtr pa sa fn) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueSpeAnySpec]
  refine Reaches.mono_pre (by unfold SignalProtocolErrorAnyOwn; sep_perm :
      _ ⊢ (∃ₛ rv, SignalProtocolErrorValOwn block selfPtr .full rv) ∗
          (⌜rb0.x0 = selfPtr⌝ ∗ ctx ∗ AtomSep.regsOwn rb0 ∗ AtomSep.StackBelow rb0.sp (32 + fn) ∗ heap pa sa)) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine Reaches.exists_left fun rv => ?_
  have hcall := hval rv rb0 (32 + fn) hsp0 (Nat.le_refl _)
  dsimp only [dropGlueSpeValSpec] at hcall
  exact Reaches.mono_pre (by sep_perm) hcall

theorem cli_drop_glue_spe_any_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueSpeAtom.id) ctx
      (dropGlueSpeAnySpec m.Heap m.Block selfPtr physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_spe_any_of_val fun rv =>
    cli_drop_glue_spe_val_atom_ok m selfPtr rv physAvail slotsAvail hpl hctx hrt hm

theorem handshake_drop_glue_spe_any_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeAnySpec m.Heap m.Block selfPtr physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_spe_any_of_val fun rv =>
    handshake_drop_glue_spe_val_atom_ok m selfPtr rv physAvail slotsAvail hpl hctx hrt hm

@[expose] def dropGlueSpeSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (err : SignalProtocolError) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ SignalProtocolErrorOwn block selfPtr .full err ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 48 ∗ heap physAvail slotsAvail

private theorem drop_glue_spe_of_val {onExit : ProcessOutcome → Prop} {entry selfPtr : BitVec 64}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {err : SignalProtocolError} {pa sa fn : Nat}
    (hval : ∀ rv, AbiCallOk onExit entry ctx (dropGlueSpeValSpec heap block selfPtr rv pa sa fn)) :
    AbiCallOk onExit entry ctx (dropGlueSpeSpec heap block selfPtr err pa sa fn) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueSpeSpec]
  refine Reaches.mono_pre (by unfold SignalProtocolErrorOwn; sep_perm :
      _ ⊢ (∃ₛ rv, ⌜LibsignalBinary.Proofs.Protocol.DefsLayout.SpeMatchesModel rv err⌝ ∗ SignalProtocolErrorValOwn block selfPtr .full rv) ∗
          (⌜rb0.x0 = selfPtr⌝ ∗ ctx ∗ AtomSep.regsOwn rb0 ∗ AtomSep.StackBelow rb0.sp (32 + fn) ∗ heap pa sa)) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine Reaches.exists_left fun rv => ?_
  have hcall := hval rv rb0 (32 + fn) hsp0 (Nat.le_refl _)
  dsimp only [dropGlueSpeValSpec] at hcall
  exact Reaches.mono_pre (by sep_cancel) hcall

theorem cli_drop_glue_spe_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (err : SignalProtocolError) (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueSpeAtom.id) ctx
      (dropGlueSpeSpec m.Heap m.Block selfPtr err physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_spe_of_val fun rv =>
    cli_drop_glue_spe_val_atom_ok m selfPtr rv physAvail slotsAvail hpl hctx hrt hm

theorem handshake_drop_glue_spe_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (err : SignalProtocolError) (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeSpec m.Heap m.Block selfPtr err physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_spe_of_val fun rv =>
    handshake_drop_glue_spe_val_atom_ok m selfPtr rv physAvail slotsAvail hpl hctx hrt hm

end LibsignalBinary.Proofs.Cli.StoresDropSpe
