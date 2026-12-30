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
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain4 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug37Decrypt -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.LinkBase
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.Utf8Time
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.MainRunEpilogue1
import LibsignalBinary.Proofs.Cli.MainRunEpilogue
import LibsignalBinary.Proofs.Cli.MainRun1a
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Cli.MainRun1
import LibsignalBinary.Proofs.Cli.MainRunRecv
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliV5MainRunDecompShards.Meta

/-!
# Panic-Only `libsignal_cli::run` `Call::Recv` Whisper Proof (`NatTail.Bug37RunRecv`)

Proves `bug37_cli_run_ok` along `Natural/Bug37`'s whisper-`recv` panic path via ProofLib V5
(`MainRun1a` / `MainRun1` / `MainRunRecv`):
`Dir::get("address")` → `from_utf8` → `address` → `.recv` dispatch →
`wireWhisper` (`2#8 :: body`) → `SignalMessage::try_from` → `Bug37Decrypt` → `SIGABRT`,
producing `cliRunSpec` directly for stock `MainExec.cli_exec_main_ok` with zero
`CliExtProtocol` and zero `CliExtStoresSpqr`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug37RunRecv

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append fdCredit fsTreeOwn emp_sepConj sepConj_assoc
  sepConj_elim_left pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left
  pers_dup sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 (Val AllocaId V4CallSpec wpOps wpTerm)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  listNatSum UninitSegments ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Runtime.Defs (
  utf8Validate FromUtf8ResultOwn openatCap
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Utf8Time (from_utf8_sym_ok)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DIR_GET_PHYS DIR_GET_SLOTS DirValidRead dirGetOpt dirGetSpec
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress CliAddressOwn CliOptAddressOwn DirEntrySliceOwn DirOwn
  StoresState StoresOwn CliCallVal CliCallOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (signalMessageTryFromSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (signalMessageTryFromSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (ratchetDecryptSignalSym)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmModelOps HrmEval CliAllPlacement CliAllLoadedCtx cliRunSpec cliRunAtom
  ratchetDecryptSignalSpec
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  addressFileBytes optAllocSlotsCost_le_32 optAllocPhysCost_le_bound
  cliAddressAllocLen cliAddressSpec VecU8Tail rustVecU8Own_open_slice
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  rawHeapBuf_zero rawHeapBuf_ne_zero bupd_vecTail_to_raw
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (run_call_dealloc)
open LibsignalBinary.Proofs.Cli.MainRun1a (
  cliRunHintsSplit runSymAddr runWpBlock runWpOps RunAbOk abiCallOk_of_run_wpBlock
  runRegsOfGprs runRegsOfSret run_wp_abi_0 run_wp_abi_sret
)
open LibsignalBinary.Proofs.Cli.MainRun1b (
  sepExists_l pure_l bupd_forget_bytes bupd_forget_u64 bupd_forget_u32
  elimBupd_runWpBlock_of_head_ok
)
open LibsignalBinary.Proofs.Cli.MainRun1 (
  cliAddressAllocLen_le_40 extract_ro_pts_bnd hrm_ro_54 run_b22_dispatch_recv_ok
)
open LibsignalBinary.Proofs.Cli.MainRunRecv (run_b62_recv_some_ok)
open LibsignalBinary.Proofs.Cli.MainExecMain4 (BoundedRunDom)
open GeneratedLean.VDec.CliV5MainRunDecomp (cliRun_cc)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_003f00a79e91920624d59726495b7b90_53Atom
  lanon_003f00a79e91920624d59726495b7b90_54Atom
  rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom
  rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom
)
open BugInjection.Proofs.Computational.NatTail.Bug37Decrypt (
  Bug37DecryptDom bug37DecPhys bug37DecSlots bug37DecStack
  bug37DecryptSignalSpec
)

attribute [local irreducible] CliHwStorageInv DIR_GET_PHYS DIR_GET_SLOTS

/-! ## 1. Domain, Constant-`.panic` Evaluation, Budgets, & Minimal Leaf Deps -/

/-- Minimal 4-contract dependency bundle for `Bug37`'s whisper-`recv` panic path through
`libsignal_cli::run` (zero `CliExtProtocol`, zero `CliExtStoresSpqr`, zero `CliHrmContracts`). -/
structure Bug37RunDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortEnv : SepProp) : Prop where
  dir_get_ok :
    ∀ sretPtr dirPtr pathPtr namePtr dqDir dqPath dqName dqFs tree dirBytes changed nameBytes pa sa,
      AbiCallOk onExit
        (pl.atomAddr rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id) ctx
        (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqDir dqPath dqName dqFs
          tree dirBytes changed nameBytes pa sa)
  cli_address_ok :
    ∀ sretPtr strPtr dqStr bs pa sa,
      AbiCallOk onExit
        (pl.atomAddr rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom.id) ctx
        (cliAddressSpec m sretPtr strPtr dqStr bs pa sa)
  signal_msg_try_from_ok :
    ∀ sretPtr slicePtr dqSlice bs pa sa,
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
        (signalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs pa sa
          pops.tryFromPhys pops.tryFromSlots pops.callStack)
  decrypt_signal_ok :
    ∀ sretPtr smPtr remotePtr localPtr sessPtr idPtr dqSm dqR dqL tree sm smAddrs
      rName rDev lName lDev chSess pa sa,
      AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
        (bug37DecryptSignalSpec m pops sops abortEnv sretPtr smPtr remotePtr localPtr
          sessPtr idPtr dqSm dqR dqL tree sm smAddrs rName rDev lName lDev chSess pa sa)

/-- Narrow whisper-`recv` domain selecting `Natural/Bug37`'s checked-underflow panic path. -/
@[expose] def Bug37RunDom (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (tree : FsTree) (call : CliCallVal) (st : StoresState)
    (input _tape : List (BitVec 8)) : Prop :=
  DirValidRead tree [] st.identityOwn addressFileBytes ∧
  ∃ rName rDev lName lDev addrBs body sm,
    call = .recv rName rDev ∧
    input = 2#8 :: body ∧
    body.length ≤ 2097152 ∧
    dirGetOpt tree.entries [] st.identityOwn addressFileBytes = some addrBs ∧
    utf8Validate addrBs = none ∧
    parseCliAddress uuidTryParse addrBs = some (lName, lDev) ∧
    SignalMessage.tryFrom protoSignalCodec body = .ok sm ∧
    Bug37DecryptDom pops sops tree sm rName rDev lName st.sessions

/-- Constant `.panic` evaluation paired with `Bug37RunDom`. -/
@[expose] def bug37RunEval :
    (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)) :=
  fun _ _ _ _ _ => .panic

@[expose] def bug37RunPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (_n : Nat) : Nat :=
  DIR_GET_PHYS + 1200040 + pops.tryFromPhys + bug37DecPhys pops sops

@[expose] def bug37RunSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (_n : Nat) : Nat :=
  DIR_GET_SLOTS + 32 + pops.tryFromSlots + bug37DecSlots pops sops

@[expose] def bug37RunStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  10832 + (16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
    pops.callStack + bug37DecStack m.mallocStackNeed m.freeStackNeed pops sops)

/-! ## 2. V5 Helper Lemmas & Block 0 → `run_b62_recv_some_ok` Panic Proof -/

private theorem dirEntrySliceOwn_to_drop (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (dq : Dfrac) :
    ∀ entries, DirEntrySliceOwn block basePtr dq entries =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn block basePtr dq entries
  | [] => rfl
  | (_, _) :: rest => by
    dsimp only [DirEntrySliceOwn, LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn]
    rw [dirEntrySliceOwn_to_drop block (basePtr + 48#64) dq rest]

private theorem dirOwn_to_drop (block : BitVec 64 → Nat → SepProp)
    (ptr pathPtr : BitVec 64) (pathLen : Nat) (dq : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) :
    DirOwn block ptr pathPtr pathLen dq changed =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn block ptr pathPtr pathLen dq changed := by
  unfold DirOwn LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn; congr 1; ext cap; congr 1; ext bufPtr
  by_cases hc : cap = 0 <;> simp [hc, dirEntrySliceOwn_to_drop]

private theorem uninit_seg (a : BitVec 64) (ns : List Nat) {N : Nat}
    (hsum : listNatSum ns = N := by decide) (h64 : listNatSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit a N = UninitSegments a ns := by
  rw [← hsum]; exact ptsToUninit_eq_segments ns a h64

private theorem ptsTo16_eq_u128 (p : BitVec 64) {bs : List (BitVec 8)} (h16 : bs.length = 16) :
    ptsTo p .full bs = ptsToU128 p .full (word128OfBytesLE bs 0) := by
  dsimp only [ptsToU128]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [Nat.zero_add, h16]),
      List.drop_zero, List.take_of_length_le (Nat.le_of_eq h16)]

private theorem ab_off_bnd (a : BitVec 64) (off len : Nat)
    (hBnd : a.toNat + 10736 ≤ 2 ^ 64) (hSum : off + len ≤ 10736) (hPos : 0 < len := by decide) :
    (a + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hlt : a.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt hlt]
  omega

private theorem ab_off_al8 (a : BitVec 64) (off : Nat)
    (hAl : a.toNat % 16 = 0) (hBnd : a.toNat + 10736 ≤ 2 ^ 64)
    (hLe : off < 10736) (hMod : off % 8 = 0) :
    (a + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have hlt : a.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt hlt]
  omega

private theorem run_condBr_false {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {bid : ProofLib.V4.BlockId} {jump : ProofLib.V4.BlockId → List Val → SepProp}
    {retPost tailPost : List Val → SepProp} {c : ProofLib.V4.VarId}
    {tBlk eBlk : ProofLib.V4.BlockId} {tArgs eArgs : List ProofLib.V4.VarId}
    {env : List Val} {P : SepProp}
    (hFalse : (ProofLib.V4.envGet env c).asBool = false)
    (h : P ⊢ jump eBlk (ProofLib.V4.envGetList env eArgs)) :
    P ⊢ wpTerm (LibsignalBinary.Proofs.Cli.MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
      .erased (LibsignalBinary.Proofs.Cli.MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab)
      bid jump retPost tailPost (.condBr c tBlk tArgs eBlk eArgs) env := by
  dsimp only [wpTerm]; rw [hFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
  change P ⊢ emp ∗ _; rw [emp_sepConj]; exact h

private theorem run_condBr_true {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {bid : ProofLib.V4.BlockId} {jump : ProofLib.V4.BlockId → List Val → SepProp}
    {retPost tailPost : List Val → SepProp} {c : ProofLib.V4.VarId}
    {tBlk eBlk : ProofLib.V4.BlockId} {tArgs eArgs : List ProofLib.V4.VarId}
    {env : List Val} {P : SepProp}
    (hTrue : (ProofLib.V4.envGet env c).asBool = true)
    (h : P ⊢ jump tBlk (ProofLib.V4.envGetList env tArgs)) :
    P ⊢ wpTerm (LibsignalBinary.Proofs.Cli.MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
      .erased (LibsignalBinary.Proofs.Cli.MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab)
      bid jump retPost tailPost (.condBr c tBlk tArgs eBlk eArgs) env := by
  dsimp only [wpTerm]; rw [hTrue]; simp only [↓reduceIte]
  change P ⊢ emp ∗ _; rw [emp_sepConj]; exact h

private theorem abiCallOk_absorb_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (h : AbiCallOk onExit entry ctx { spec with pre := fun rb => ctx ∗ spec.pre rb }) :
    AbiCallOk onExit entry ctx spec := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  have h1 := h rb0 spec.stackNeed hsp (Nat.le_refl _)
  dsimp only at h1
  exact AtomSep.Reaches.mono_pre
    (by
      have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
      exact Entails.trans (sepConj_mono_left _ hdup) (by sep_perm))
    h1

private theorem bupd_apply {P A B R Q : SepProp} [hE : AtomSep.IPM.ElimBupd Q]
    (hperm : P ⊢ A ∗ R) (h : A ⊢ |==> B) (hk : (B ∗ R) ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm
    (Entails.trans (sepConj_mono_left R h)
      (Entails.trans (AtomSep.bupd_frame_r B R)
        (Entails.trans (AtomSep.bupd_mono hk)
          (show |==> Q ⊢ Q from hE.elim_bupd))))

private theorem split_wand_pure {H Pre Post F K : SepProp} {φ : Prop}
    (hφ : φ) (hPre : H ⊢ Pre ∗ F) (hPost : (Post ∗ F) ⊢ K) :
    H ⊢ ((⌜φ⌝ ∗ Pre) ∗ (Post -∗ K)) :=
  Entails.trans hPre
    (Entails.trans (sepConj_mono_left F (pure_sepConj_intro_left hφ Entails.rfl))
      (sepConj_mono_right (⌜φ⌝ ∗ Pre)
        (AtomSep.sepImp_intro (Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) hPost))))

private theorem drop_pure (φ : Prop) : ⌜φ⌝ ⊢ emp :=
  pure_elim fun _ => Entails.rfl

private theorem ptsToU64_eq_u32_pair (p : BitVec 64) (dq : Dfrac) (w : BitVec 64) :
    ptsToU64 p dq w = (ptsToU32 p dq (w.truncate 32) ∗ ptsToU32 (p + 4#64) dq ((w >>> 32).truncate 32)) := by
  have hbs : leBytes64 w = leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) := by
    simp only [leBytes64, leBytes32, List.cons.injEq, List.cons_append,
      List.nil_append, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_solve
  dsimp only [ptsToU64, ptsToU32]
  rw [hbs, ptsTo_append (addr := p) (dq := dq) (by simp)]
  simp only [AtomSep.length_leBytes32]

private theorem ctx_extract_pers_pure {ctx Q R G : SepProp} {φ : Prop} [SepPersistent ctx]
    (h : ctx ⊢ ⌜φ⌝ ∗ Q) (hk : φ → (ctx ∗ Q ∗ R) ⊢ G) : (ctx ∗ R) ⊢ G :=
  Entails.trans
    (sepConj_mono_left R (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx h)))
    (Entails.trans (by sep_perm : (ctx ∗ ⌜φ⌝ ∗ Q) ∗ R ⊢ ⌜φ⌝ ∗ (ctx ∗ Q ∗ R))
      (pure_sepConj_elim_left hk))

private theorem runSymAddr_0 (pl : LinkPlacement) :
    runSymAddr pl 0 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id := by
  dsimp only [runSymAddr, cliRunHintsSplit, GeneratedLean.VDec.CliV5MainRunDecomp.cliRun_hints]
  simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]; rfl

private theorem bug37_b0_entry_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (deps : Bug37RunDeps onExit pl ctx m pops sops abortEnv)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqTape : Dfrac) (tree : FsTree)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (addrBs body tape : List (BitVec 8)) (sm : SignalMessage)
    (physAvail slotsAvail : Nat)
    (hAb : RunAbOk maxCallee ab)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0)
    (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + (2#8 :: body).length ≤ 2 ^ 64)
    (hin_le : (2#8 :: body).length ≤ 2097152)
    (hvr_id : DirValidRead tree [] st.identityOwn addressFileBytes)
    (hdg : dirGetOpt tree.entries [] st.identityOwn addressFileBytes = some addrBs)
    (hutf : utf8Validate addrBs = none)
    (haddr : parseCliAddress uuidTryParse addrBs = some (lName, lDev))
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok sm)
    (hdec_dom : Bug37DecryptDom pops sops tree sm rName rDev lName st.sessions)
    (hphys_req : bug37RunPhys pops sops (2#8 :: body).length ≤ physAvail)
    (hslots_req : bug37RunSlots pops sops (2#8 :: body).length ≤ slotsAvail)
    (hStack : 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
      pops.callStack + bug37DecStack m.mallocStackNeed m.freeStackNeed pops sops ≤ maxCallee) :
    (ctx ∗ ptsToUninit (ab 0) 10736 ∗ ptsToUninit sretPtr 344 ∗
      CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
      StoresOwn pl m.Block storesPtr .full st ∗
      ptsTo inputPtr dqIn (2#8 :: body) ∗
      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
      openatCap ∗ fsTreeOwn .full tree ∗ m.Heap physAvail slotsAvail ∗ abortEnv) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 0
        [Val.int .w64 sretPtr, Val.int .w64 callPtr, Val.int .w64 storesPtr,
         Val.int .w64 inputPtr, Val.int .w64 (BitVec.ofNat 64 (2#8 :: body).length)] := by
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have h1232Bnd48 : (ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 := ab_off_bnd (ab 0) 1232 48 hAbBnd (by decide)
  have h1232Bnd24 : (ab 0 + 1232#64).toNat + 24 ≤ 2 ^ 64 := by omega
  have h5968Bnd32 : (ab 0 + 5968#64).toNat + 32 ≤ 2 ^ 64 := ab_off_bnd (ab 0) 5968 32 hAbBnd (by decide)
  refine ctx_extract_pers_pure (extract_ro_pts_bnd (hrm_ro_54 hctx)) fun h54_bnd => ?_
  rw [show lanon_003f00a79e91920624d59726495b7b90_54Atom.bytes = addressFileBytes from rfl] at h54_bnd ⊢
  have hSplit0 : ptsToUninit (ab 0) 10736 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 1224 ∗
       ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 1264 ∗
       ptsToUninit (ab 0 + 2544#64) 8 ∗ ptsToUninit (ab 0 + 2552#64) 4088 ∗
       ptsToUninit (ab 0 + 6640#64) 8 ∗ ptsToUninit (ab 0 + 6648#64) 4088) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (ab 0) [8, 1224, 48, 1264, 8, 4088, 8, 4088] (N := 10736)
  rw [hSplit0]
  -- B0: stack probes + call `Dir::get` (`sym = 1, cc = 1, nA = 4, nR = 0`)
  dsimp only [runWpBlock]; prog_enter
  repeat (first | prog_pure | prog_store)
  dsimp only [StoresOwn]
  refine Entails.trans (by sep_rw [drop_pure (storesPtr.toNat + 320 ≤ 2 ^ 64)]; exact Entails.rfl) ?_
  rw [dirOwn_to_drop m.Block storesPtr 1#64 0 .full st.identityOwn,
      ← emp_sepConj (LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block storesPtr 1#64 0 .full st.identityOwn),
      ← ptsTo_nil 1#64 .discarded]
  have hdg_p : DIR_GET_PHYS ≤ physAvail := by
    dsimp only [bug37RunPhys] at hphys_req; generalize DIR_GET_PHYS = dgp at *; omega
  have hdg_s : DIR_GET_SLOTS ≤ slotsAvail := by
    dsimp only [bug37RunSlots] at hslots_req; generalize DIR_GET_SLOTS = dgs at *; omega
  have hdg_stk : (dirGetSpec m (ab 0 + 1232#64) storesPtr 1#64
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      .full .discarded .discarded .full tree [] st.identityOwn addressFileBytes physAvail slotsAvail).stackNeed ≤
      maxCallee := by
    dsimp only [dirGetSpec]; clear * - hStack
    simp only [Nat.max_def]; split_ifs <;> omega
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab)
    (xs := [ab 0 + 1232#64, storesPtr, pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id, 7#64])
    1 1 4
    (abi := dirGetSpec m (ab 0 + 1232#64) storesPtr 1#64
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      .full .discarded .discarded .full tree [] st.identityOwn addressFileBytes physAvail slotsAvail)
    hdg_stk
    (deps.dir_get_ok (ab 0 + 1232#64) storesPtr 1#64
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      .full .discarded .discarded .full tree [] st.identityOwn addressFileBytes physAvail slotsAvail)
    (by dsimp only [runSymAddr, cliRunHintsSplit, GeneratedLean.VDec.CliV5MainRunDecomp.cliRun_hints]
        simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]; rfl) (by decide)
    (by simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        exact congrArg (fun a => [Val.int .w64 (ab 0 + 1232#64), Val.int .w64 storesPtr,
          Val.int .w64 a, Val.int .w64 7#64]) (runSymAddr_0 pl)) rfl
    (fun rb => by rfl) (fun _ _ => by rfl))
  dsimp only [dirGetSpec, runRegsOfGprs]
  have h1_le : (1#64 : BitVec 64).toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 := by decide
  refine split_wand_pure
    ⟨rfl, rfl, rfl, rfl, h1232Bnd48, h1_le, h54_bnd, hvr_id, hdg_p, hdg_s⟩
    (by sep_frame; exact Entails.rfl) ?_
  set pa1 := physAvail - DIR_GET_PHYS; set sa1 := slotsAvail - DIR_GET_SLOTS
  rw [hdg]; dsimp only [ResultNeg2AnyErrOwn]
  rw [sepConj_assoc]
  refine sepExists_l fun tail16 => pure_l fun ⟨_, _, htail16⟩ => ?_
  rw [ptsTo_nil 1#64 .discarded, List.length_nil, ← dirOwn_to_drop m.Block storesPtr 1#64 0 .full st.identityOwn]
  have hfold_st : (DirOwn m.Block storesPtr 1#64 0 .full st.identityOwn ∗
      DirOwn m.Block (storesPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers ∗
      DirOwn m.Block (storesPtr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
      DirOwn m.Block (storesPtr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
      DirOwn m.Block (storesPtr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
      DirOwn m.Block (storesPtr + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
      DirOwn m.Block (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full st.sessions ∗
      DirOwn m.Block (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ⊢
      StoresOwn pl m.Block storesPtr .full st := pure_sepConj_intro_left hstores (by sep_cancel)
  refine Entails.trans (by sep_rw [hfold_st]; exact Entails.rfl) ?_
  refine Entails.trans (by sep_rw [rustVecU8Own_open_slice m.Block ((ab 0 + 1232#64) + 8#64) .full addrBs]; exact Entails.rfl) ?_
  refine sepExists_l fun aCap => sepExists_l fun aPtr => pure_l fun ⟨_, ha_le, ha63, ha_ne, ha_bnd, ha_sl_bnd⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd,
    show resultOkNeg2Word = 0xfffffffffffffffe#64 from rfl]
  dsimp only [runWpOps]
  repeat (first | prog_pure | prog_load)
  dsimp only [wpOps]
  apply run_condBr_false
  · rfl
  simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- B1: forget `ab 0 + 1232..1280`, call `from_utf8` (`sym = 2, cc = 2, nA = 2`, sret)
  have : ∀ args, AtomSep.IPM.ElimBupd (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 1 args) :=
    elimBupd_runWpBlock_of_head_ok 1 (by decide)
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 1232#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 1240#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 1248#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 1256#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_bytes (ab 0 + 1264#64) tail16 htail16) ?_
  have hM1232 : (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
      ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
      ptsToUninit (ab 0 + 1264#64) 16) =
      (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 24) := by
    have h1 : (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
        ptsToUninit (ab 0 + 1248#64) 8) = ptsToUninit (ab 0 + 1232#64) 24 := by
      simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
        (uninit_seg (ab 0 + 1232#64) [8, 8, 8] (N := 24)).symm
    have h2 : (ptsToUninit (ab 0 + 1256#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 16) =
        ptsToUninit (ab 0 + 1256#64) 24 := by
      simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
        (uninit_seg (ab 0 + 1256#64) [8, 16] (N := 24)).symm
    rw [← h1, ← h2]; sep_perm
  refine Entails.trans (by sep_rw [Entails.of_eq hM1232]; exact Entails.rfl) ?_
  prog_enter
  repeat prog_pure
  refine Entails.trans ?_ (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sretPtr := ab 0 + 1232#64)
    (xs := [aPtr, BitVec.ofNat 64 addrBs.length]) 2 2 2
    (abi := LibsignalBinary.Proofs.Runtime.Defs.fromUtf8Spec aPtr (ab 0 + 1232#64) .full addrBs)
    (by dsimp only [LibsignalBinary.Proofs.Runtime.Defs.fromUtf8Spec]; omega)
    (from_utf8_sym_ok aPtr (ab 0 + 1232#64) .full addrBs hpl.hrm.runtime hrt)
    (by dsimp only [runSymAddr, cliRunHintsSplit, GeneratedLean.VDec.CliV5MainRunDecomp.cliRun_hints]
        simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_sym, LibsignalBinary.Proofs.Runtime.Defs.fromUtf8Sym]) (by decide)
    (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
    (fun rb => by rfl) (fun _ _ => by rfl))
  dsimp only [LibsignalBinary.Proofs.Runtime.Defs.fromUtf8Spec, runRegsOfSret]
  refine split_wand_pure
    ⟨rfl, rfl, rfl, ha_ne, ha_sl_bnd,
      LibsignalBinary.Proofs.Cli.MainRun1a.run_ab0_add_ne_zero hAb (by omega) 1232#64 (by decide),
      ab_off_al8 (ab 0) 1232 hAb.2.2.1 hAbBnd (by decide) (by decide),
      h1232Bnd24, by omega⟩
    (by sep_frame; exact Entails.rfl) ?_
  rw [hutf]; dsimp only [FromUtf8ResultOwn]
  rw [ptsToU64_eq_u32_pair (ab 0 + 1232#64) .full 0#64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl]
  dsimp only [runWpOps]
  repeat (first | prog_pure | prog_load)
  dsimp only [wpOps]
  apply run_condBr_true
  · rfl
  simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- B19: reclaim whole 10736 frame, resplit for `ab 0 + 464` (16 B) & `ab 0 + 5968` (32 B)
  have : ∀ args, AtomSep.IPM.ElimBupd (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 19 args) :=
    elimBupd_runWpBlock_of_head_ok 19 (by decide)
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 2544#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 6640#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u32 (ab 0 + 1232#64) 0#32) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u32 (ab 0 + 1236#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 1240#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 1248#64) _) ?_
  have hResplit19 : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 1224 ∗
      ptsToUninit (ab 0 + 1232#64) 4 ∗ ptsToUninit (ab 0 + 1236#64) 4 ∗
      ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8 ∗
      ptsToUninit (ab 0 + 1256#64) 24 ∗ ptsToUninit (ab 0 + 1280#64) 1264 ∗
      ptsToUninit (ab 0 + 2544#64) 8 ∗ ptsToUninit (ab 0 + 2552#64) 4088 ∗
      ptsToUninit (ab 0 + 6640#64) 8 ∗ ptsToUninit (ab 0 + 6648#64) 4088) =
      (ptsToUninit (ab 0) 464 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
       ptsToUninit (ab 0 + 480#64) 5488 ∗ ptsToUninit (ab 0 + 5968#64) 32 ∗
       ptsToUninit (ab 0 + 6000#64) 4736) := by
    have hL := uninit_seg (ab 0) [8, 1224, 4, 4, 8, 8, 24, 1264, 8, 4088, 8, 4088] (N := 10736)
    have hR := uninit_seg (ab 0) [464, 16, 5488, 32, 4736] (N := 10736)
    simp only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at hL hR
    exact hL.symm.trans hR
  refine Entails.trans (by sep_rw [Entails.of_eq hResplit19]; exact Entails.rfl) ?_
  prog_enter
  repeat prog_pure
  have hal_p := optAllocPhysCost_le_bound (cliAddressAllocLen_le_40 addrBs)
  have hal_s := optAllocSlotsCost_le_32 (cliAddressAllocLen addrBs)
  have hca_p : optAllocPhysCost (cliAddressAllocLen addrBs) ≤ pa1 ∧
      pops.tryFromPhys + bug37DecPhys pops sops ≤
        pa1 - optAllocPhysCost (cliAddressAllocLen addrBs) := by
    dsimp only [pa1, bug37RunPhys] at hphys_req ⊢
    generalize DIR_GET_PHYS = dgp at *; omega
  have hca_s : optAllocSlotsCost (cliAddressAllocLen addrBs) ≤ sa1 ∧
      pops.tryFromSlots + bug37DecSlots pops sops ≤
        sa1 - optAllocSlotsCost (cliAddressAllocLen addrBs) := by
    dsimp only [sa1, bug37RunSlots] at hslots_req ⊢
    generalize DIR_GET_SLOTS = dgs at *; omega
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab)
    (xs := [ab 0 + 5968#64, aPtr, BitVec.ofNat 64 addrBs.length]) 9 5 3
    (abi := cliAddressSpec m (ab 0 + 5968#64) aPtr .full addrBs pa1 sa1)
    (by dsimp only [cliAddressSpec]; omega)
    (deps.cli_address_ok (ab 0 + 5968#64) aPtr .full addrBs pa1 sa1)
    (by dsimp only [runSymAddr, cliRunHintsSplit, GeneratedLean.VDec.CliV5MainRunDecomp.cliRun_hints]
        simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]; rfl) (by decide)
    (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
    (fun rb => by rfl) (fun _ _ => by rfl))
  dsimp only [cliAddressSpec, runRegsOfGprs]
  refine split_wand_pure
    ⟨rfl, rfl, rfl, Nat.lt_of_le_of_lt ha_le ha63, h5968Bnd32,
      ha_sl_bnd, hca_p.1, hca_s.1⟩
    (by sep_frame; exact Entails.rfl) ?_
  set pa2 := pa1 - optAllocPhysCost (cliAddressAllocLen addrBs)
  set sa2 := sa1 - optAllocSlotsCost (cliAddressAllocLen addrBs)
  rw [haddr]
  dsimp only [CliOptAddressOwn, CliAddressOwn]
  rw [sepConj_assoc]
  refine sepExists_l fun padMe7 => pure_l fun ⟨_, hpadMe7⟩ => ?_
  refine Entails.trans (by sep_rw [rustVecU8Own_open_slice m.Block (ab 0 + 5968#64) .full lName]; exact Entails.rfl) ?_
  refine sepExists_l fun lCap => sepExists_l fun lPtr => pure_l fun ⟨_, hl_le, hl63, hl_ne, hl_bnd, _⟩ => ?_
  have hL16 : (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7).length = 16 := by
    simp [hpadMe7]
  have h5984_eq : (ptsToU64 ((ab 0 + 5968#64) + 16#64) .full (BitVec.ofNat 64 lName.length) ∗
      ptsToU8 ((ab 0 + 5968#64) + 24#64) .full lDev ∗
      ptsTo ((ab 0 + 5968#64) + 25#64) .full padMe7) =
      ptsToU128 (ab 0 + 5984#64) .full
        (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) 0) := by
    rw [← ptsTo16_eq_u128 (ab 0 + 5984#64) hL16]
    dsimp only [ptsToU64, ptsToU8]
    symm
    rw [List.append_assoc,
        ptsTo_append (addr := ab 0 + 5984#64) (by simp [hpadMe7]),
        ptsTo_append (addr := (ab 0 + 5984#64) + BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 lName.length)).length) (by simp [hpadMe7])]
    simp only [AtomSep.length_leBytes64, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_rw [Entails.of_eq h5984_eq]; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [runWpOps]
  repeat (first | prog_pure | prog_load)
  dsimp only [wpOps]
  have hlCapNe : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by bv_omega
  have hBr19 : (BitVec.ofNat 64 lCap + 1#64 == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro h; exact hlCapNe (beq_iff_eq.mp h)
  apply run_condBr_false
  · exact hBr19
  simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- B20: load `w128` at `5984`, `w64` at `5976`, store `w128` at `464`, branch on `aCap == 0`
  have : ∀ args, AtomSep.IPM.ElimBupd (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 20 args) :=
    elimBupd_runWpBlock_of_head_ok 20 (by decide)
  refine bupd_apply (by sep_frame; exact Entails.rfl)
    (bupd_vecTail_to_raw m.Block aCap aPtr addrBs ha_le ha_ne) ?_
  prog_enter
  repeat (first | prog_pure | prog_load | prog_store)
  dsimp only [wpOps]
  have hB22 : (ctx ∗
      ptsToUninit (ab 0) 464 ∗
      ptsTo (ab 0 + 464#64) .full (Val.encodeLE .w128 (Val.v128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) 0))) ∗
      ptsToUninit (ab 0 + 480#64) 5488 ∗
      ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 lCap) ∗
      ptsToU64 (ab 0 + 5976#64) .full lPtr ∗
      ptsToU128 (ab 0 + 5984#64) .full (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) 0) ∗
      ptsToUninit (ab 0 + 6000#64) 4736 ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
      StoresOwn pl m.Block storesPtr .full st ∗
      ptsTo inputPtr dqIn (2#8 :: body) ∗
      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
      openatCap ∗ fsTreeOwn .full tree ∗ m.Heap pa2 sa2 ∗ abortEnv) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 22
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 callPtr, Val.int .w64 inputPtr, Val.int .w64 (BitVec.ofNat 64 (2#8 :: body).length),
         Val.int .w64 (ab 0 + 10736#64), Val.int .w64 lPtr] := by
    have : ∀ args, AtomSep.IPM.ElimBupd (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 22 args) :=
      elimBupd_runWpBlock_of_head_ok 22 (by decide)
    refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 5968#64) _) ?_
    refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 5976#64) _) ?_
    refine bupd_apply (by sep_frame; exact Entails.rfl)
      (bupd_forget_bytes (ab 0 + 5984#64) _ (AtomSep.length_leBytes128 _)) ?_
    have hM480 : (ptsToUninit (ab 0 + 480#64) 5488 ∗ ptsToUninit (ab 0 + 5968#64) 8 ∗
        ptsToUninit (ab 0 + 5976#64) 8 ∗ ptsToUninit (ab 0 + 5984#64) 16 ∗
        ptsToUninit (ab 0 + 6000#64) 4736) = ptsToUninit (ab 0 + 480#64) 10256 := by
      simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
        (uninit_seg (ab 0 + 480#64) [5488, 8, 8, 16, 4736] (N := 10256)).symm
    have hEnc464 : Val.encodeLE .w128 (Val.v128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) 0)) =
        leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7 := by
      dsimp only [Val.encodeLE]
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [Nat.zero_add, hL16]),
          List.drop_zero, List.take_of_length_le (Nat.le_of_eq hL16)]
    rw [hEnc464]
    refine Entails.trans (by sep_rw [Entails.of_eq hM480]; sep_frame; exact Entails.rfl :
        _ ⊢ CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗ _) ?_
    refine run_b22_dispatch_recv_ok m.Block storesPtr sretPtr (BitVec.ofNat 64 lCap)
      callPtr inputPtr (BitVec.ofNat 64 (2#8 :: body).length) lPtr rName rDev _ ?_
    intro tail16c hcall56 htail16c
    -- Split `ab 0` (464) and `ab 0 + 480` (10256) into the slots expected by `run_b62_recv_some_ok`
    have hS0 : ptsToUninit (ab 0) 464 = (ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 40#64) 424) := by
      simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
        uninit_seg (ab 0) [40, 424] (N := 464)
    have hS480 : ptsToUninit (ab 0 + 480#64) 10256 =
        (ptsToUninit (ab 0 + 480#64) 40 ∗ ptsToUninit (ab 0 + 520#64) 24 ∗
         ptsToUninit (ab 0 + 544#64) 32 ∗ ptsToUninit (ab 0 + 576#64) 32 ∗
         ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 640#64) 32 ∗
         ptsToUninit (ab 0 + 672#64) 40 ∗ ptsToUninit (ab 0 + 712#64) 88 ∗
         ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 848#64) 48 ∗
         ptsToUninit (ab 0 + 896#64) 16 ∗ ptsToUninit (ab 0 + 912#64) 80 ∗
         ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
         ptsToUninit (ab 0 + 1576#64) 4392 ∗ ptsToUninit (ab 0 + 5968#64) 232 ∗
         ptsToUninit (ab 0 + 6200#64) 2936 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗
         ptsToUninit (ab 0 + 9184#64) 1552) := by
      simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
        uninit_seg (ab 0 + 480#64)
          [40, 24, 32, 32, 32, 32, 40, 88, 48, 48, 16, 80, 240, 344, 4392, 232, 2936, 48, 1552]
          (N := 10256)
    let ops37 : CliProtocolModelOps :=
      { pops with
        signalMsgTryFromDom := fun _ => True
        signalMsgTryFromEval := SignalMessage.tryFrom protoSignalCodec
        signalMsgTryFrom_ser_len := fun _ _ _ h =>
          LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.signalMessageTryFrom_ser_len h
        allowPksmTryFrom := False }
    let hops37 : CliHrmModelOps :=
      { initDom := fun _ _ _ _ _ _ _ _ _ _ => False
        initEval := fun _ _ _ _ _ _ _ _ _ _ => .err
        decPrekeyDom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
        decPrekeyEval := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .err
        encDom := fun _ _ _ _ _ _ _ _ _ _ => False
        encEval := fun _ _ _ _ _ _ _ _ _ _ => .err
        decSignalDom := fun tr sm0 rN rD lN _ _ _ chS _ =>
          Bug37DecryptDom pops sops tr sm0 rN rD lN chS
        decSignalEval := fun _ _ _ _ _ _ _ _ _ _ => .panic
        initPhys := 0, initSlots := 0
        hrmPhys := fun _ => bug37DecPhys pops sops
        hrmSlots := fun _ => bug37DecSlots pops sops
        hrmStack := bug37DecStack m.mallocStackNeed m.freeStackNeed pops sops }
    have hDecSig : ∀ sr smP rP lP sP iP nP dSm dR dL dFs dTp tr sm0 smA rN rD lN lD c1 c2 c3 tp pa sa,
        AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
          (ratchetDecryptSignalSpec m hops37 abortEnv sr smP rP lP sP iP nP dSm dR dL dFs dTp tr
            sm0 smA rN rD lN lD c1 c2 c3 tp pa sa) := by
      intro sr smP rP lP sP iP nP dSm dR dL dFs dTp tr sm0 smA rN rD lN lD c1 c2 c3 tp pa sa
      by_cases hdq : dFs = .full
      · subst hdq
        refine (deps.decrypt_signal_ok sr smP rP lP sP iP dSm dR dL tr sm0 smA rN rD lN lD c3 pa sa).conseq
          (by dsimp only [bug37DecryptSignalSpec, ratchetDecryptSignalSpec, hops37]; exact Nat.le_refl _)
          (fun rb => by
            dsimp only [ratchetDecryptSignalSpec, bug37DecryptSignalSpec, hops37, HrmEval.isPanic]
            simp only [↓reduceIte]
            refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6,
              _, hsr_al, hsr_48, hsm_ne, hsm_al, hr_ne, hr_al, hl_ne, hl_al,
              _, _, _, _, _, _, _, hdom, hpa, hsa⟩ => ?_
            exact pure_sepConj_intro_left
              ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hsr_al, hsr_48, hsm_ne, hsm_al,
               hr_ne, hr_al, hl_ne, hl_al, hdom, hpa, hsa⟩ (by sep_cancel))
          (fun _ _ => by
            dsimp only [ratchetDecryptSignalSpec, bug37DecryptSignalSpec, hops37]
            exact Entails.rfl)
      · exact LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ => by
          dsimp only [ratchetDecryptSignalSpec, hops37, HrmEval.isPanic]
          exact (sepConj_elim_left _ _).trans (pure_elim fun h => pure_intro (by
            simp only [forall_const, hdq, and_false, false_and] at h))
    have hDecPk : ∀ sr ctP rP lP sP iP oP spkP kpkP nP dCt dR dL dSpk dFs dTp dSp tr pm ia rN rD lN lD
        c1 c2 c3 c4 c5 c6 c7 tp pa sa,
        AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsPlacement.handshakeDecryptPrekeySym) ctx
          (LibsignalBinary.Proofs.Cli.HrmSpecs.handshakeDecryptPrekeySpec m hops37 abortEnv
            sr ctP rP lP sP iP oP spkP kpkP nP dCt dR dL dSpk dFs dTp dSp tr pm ia rN rD lN lD
            c1 c2 c3 c4 c5 c6 c7 tp pa sa) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ => by
        dsimp only [LibsignalBinary.Proofs.Cli.HrmSpecs.handshakeDecryptPrekeySpec, hops37]
        exact (sepConj_elim_left _ _).trans (pure_elim fun h => pure_intro (by
          simp only [and_false, false_and] at h))
    refine Entails.trans (by
        rw [hS0, hS480]; dsimp only [ops37, hops37]; simp only [htry, HrmEval.isPanic, ↓reduceIte]
        sep_cancel; exact Entails.rfl)
      (run_b62_recv_some_ok (onExit := onExit) (pl := pl) (ctx := ctx) (abortEnv := abortEnv)
        (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
        m ops37 hops37
        (fun sr sl dq bs pa sa _ => deps.signal_msg_try_from_ok sr sl dq bs pa sa)
        (fun h => False.elim h) hDecSig hDecPk
        sretPtr callPtr storesPtr inputPtr nextPtr lPtr lCap pa2 sa2 padMe7
        dqIn .full dqTape tree rName rDev lName lDev st (2#8 :: body) tape _
        hpl hctx hrt hm hAb hsret hstores_nz hstores_al hstores hin_bnd hin_le
        hl_le hl63 hl_ne hl_bnd hpadMe7
        (by dsimp only [ops37, hops37]; omega)
        (by dsimp only [ops37, hops37]; simp only [↓reduceIte]
            exact ⟨trivial, fun sm' hsm' => by rw [htry] at hsm'; cases hsm'; exact hdec_dom⟩)
        (fun _ => rfl) hca_p.2 hca_s.2
        (by dsimp only [ops37, hops37]; simp only [↓reduceIte, htry]))
  by_cases ha0 : aCap = 0
  · subst ha0
    apply run_condBr_true
    · rfl
    simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    rw [rawHeapBuf_zero]
    exact Entails.trans (by sep_cancel) hB22
  · have ha64 : aCap < 2 ^ 64 := Nat.lt_trans ha63 (by decide)
    have hBr20 : (BitVec.ofNat 64 aCap == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro h; exact ha0 ((ofNat64_eq_zero_iff ha64).mp (beq_iff_eq.mp h))
    apply run_condBr_false
    · exact hBr20
    simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    rw [rawHeapBuf_ne_zero m.Block aPtr ha0]
    refine Entails.trans (by sep_rw [drop_pure (aPtr ≠ 0#64)]; exact Entails.rfl) ?_
    prog_enter
    repeat prog_pure
    refine Entails.trans (by sep_frame; exact Entails.rfl)
      (run_call_dealloc m aPtr aCap pa2 sa2 _ hpl.storesDrop hrt hm (by omega) ha_ne
        (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) ?_)
    dsimp only [runWpOps, wpOps]; prog_term
    exact Entails.trans (by sep_cancel) hB22

/-! ## 3. Top-Level `libsignal_cli::run` Contract (`bug37_cli_run_ok`) -/

set_option maxHeartbeats 500000 in
/-- Headline `AbiCallOk` contract for `libsignal_cli::run` (`cliRunAtom`) on `Bug37RunDom`,
ready to plug directly into stock `MainExec.cli_exec_main_ok`. -/
theorem bug37_cli_run_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (deps : Bug37RunDeps onExit pl ctx m pops sops abortEnv)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m (BoundedRunDom (Bug37RunDom pops sops)) bug37RunEval
        (bug37RunPhys pops sops) (bug37RunSlots pops sops) (bug37RunStack m pops sops) abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
        tree call st input tape physAvail slotsAvail) := by
  let maxCallee := 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
    pops.callStack + bug37DecStack m.mallocStackNeed m.freeStackNeed pops sops
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        ⌜args = [Val.int .w64 sretPtr, Val.int .w64 callPtr, Val.int .w64 storesPtr,
          Val.int .w64 inputPtr, Val.int .w64 (BitVec.ofNat 64 input.length)] ∧
          sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
          callPtr ≠ 0#64 ∧ callPtr.toNat % 8 = 0 ∧ callPtr.toNat + 56 ≤ 2 ^ 64 ∧
          storesPtr ≠ 0#64 ∧ storesPtr.toNat % 8 = 0 ∧ storesPtr.toNat + 320 ≤ 2 ^ 64 ∧
          inputPtr.toNat + input.length ≤ 2 ^ 64 ∧ input.length < 2 ^ 30 ∧
          dqFs = .full ∧
          BoundedRunDom (Bug37RunDom pops sops) tree call st input tape ∧
          bug37RunPhys pops sops input.length ≤ physAvail ∧
          bug37RunSlots pops sops input.length ≤ slotsAvail⌝ ∗
        ctx ∗ ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full call ∗
        StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail ∗ abortEnv
      post := fun _ _ => ⌜False⌝ }
  have hCode : ctx ⊢ CodeAtomLoaded cliRunAtom pl :=
    Entails.trans (LibsignalBinary.Proofs.LinkBase.cliAllLoadedCtx_to_mainCore hctx)
      (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx
                 LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCodeCtx; sep_cancel)
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliRunAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (fun off => hpl.hrm.no_veneers cliRunAtom.id off))
  have hRun := abiCallOk_of_run_wpBlock (onExit := onExit) (pl := pl) (ctx := ctx)
    maxCallee v4Spec hCode hVen (fun args ab hAb => by
      dsimp only [v4Spec]
      refine pure_l fun ⟨hargs, _, _, hsret, _, _, _, hstores_nz, hstores_al, hstores,
        hin_bnd, _, hdqFs, hdom_b, hphys_req, hslots_req⟩ => ?_
      subst hargs hdqFs
      rcases hdom_b with ⟨hin_le, hvr_id, rName, rDev, lName, lDev, addrBs, body, sm,
        rfl, rfl, _, hdg, hutf, haddr, htry, hdec_dom⟩
      refine Entails.trans (by sep_perm)
        (bug37_b0_entry_ok m pops sops deps hpl hctx hrt hm
          sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqTape tree
          rName rDev lName lDev st addrBs body tape sm physAvail slotsAvail hAb
          hsret hstores_nz hstores_al hstores hin_bnd hin_le
          hvr_id hdg hutf haddr htry hdec_dom hphys_req hslots_req (Nat.le_refl _)))
  refine abiCallOk_absorb_ctx (hRun.conseq
    (by dsimp only [cliRunSpec, bug37RunStack, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, cliRunHintsSplit,
          GeneratedLean.VDec.CliV5MainRunDecomp.cliRun_hints, maxCallee]; omega)
    (fun rb => by
      dsimp only [cliRunSpec, bug37RunEval, HrmEval.isPanic,
        ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, ProofLib.Arm64.V4.readCallConvArgs, cliRun_cc]
      simp only [↓reduceIte]
      rw [← sepConj_assoc, AtomSep.sepConj_comm ctx, sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4,
        hs1, hs2, hs3, hc1, hc2, hc3, hst1, hst2, hst3, hin1, hin2, hdq, hdom, hp, hs⟩ => ?_
      refine pure_sepConj_intro_left ⟨?_, hs1, hs2, hs3, hc1, hc2, hc3, hst1, hst2, hst3,
        hin1, hin2, hdq trivial, hdom, hp, hs⟩ (by sep_perm)
      change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2,
        Val.int .w64 rb.x3, Val.int .w64 rb.x4] = _
      rw [hx0, hx1, hx2, hx3, hx4])
    (fun _ _ => by
      dsimp only [cliRunSpec, bug37RunEval, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec]
      exact Entails.rfl))

end BugInjection.Proofs.Computational.NatTail.Bug37RunRecv
