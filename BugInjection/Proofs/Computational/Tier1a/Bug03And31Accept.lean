/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.Placement2
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.AllocGrow
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a
public import LibsignalBinary.Proofs.Protocol.Pqxdh2
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a
public import GeneratedLean.ProtocolAtoms
public import GeneratedLean.VDec.PqxdhAcceptDecomp
public import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
public import BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
public import BugInjection.Proofs.Computational.Tier1a.VDecPatch
import LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase
import LibsignalBinary.Proofs.Protocol.Pqxdh4a
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# VDec 1-Byte-Patch Proofs for `Natural/Bug03` & `Natural/Bug31` (`Bug03And31Accept`)

Both `Natural/Bug03` and `Natural/Bug31` differ from clean
`<Pqxdh as Handshake>::accept` (`pqxdhAcceptAtom`, 1724 B) by a SINGLE byte:
- `Bug03`: byte `41` (`0x80 → 0x00` in `blk_0`: checks `is_canonical(theirIk)`
  instead of `theirEk`).
- `Bug31`: byte `709` (`0x82 → 0x02` in `blk_31`: computes DH4 with `theirIk`
  instead of `theirEk`).

Both atoms are certified against `VDec.Lift.checkFnDecompiled` in milliseconds
via `VDecPatch.checkFnDecompiled_patch_block`, and both terminating (`AbiCallOk`)
and diverging (`SampleNttStuckPost`) contracts are proved uniformly with zero
`ProtocolPlacementCore` / `Protocol*Ctx` dependencies.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails MachineRegs Reaches SepPersistent SepProp
  StackBelow emp emp_sepConj pers_dup ptsTo ptsToU32 ptsToU64 ptsToU8
  ptsToUninit ptsTo_append pure_sepConj_elim_left pure_sepConj_intro_left
  regsOwn sepConj_assoc sepConj_emp sepConj_mono sepConj_mono_left
  sepConj_mono_right sepExists_elim sepExists_intro
)
open AtomSep.ObjLink (
  AtomId CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded RelocSite
  TargetRef
)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey ShaCompress
  SignalProtocolError
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.RFC7748 (x25519Ref)
open GeneratedLean.VDec.PqxdhAcceptDecomp (
  pqxdhAcceptHints pqxdhAcceptIR pqxdhAcceptMachCFG pqxdhAccept_all64
  pqxdhAccept_blk_0 pqxdhAccept_blk_31 pqxdhAccept_blk_41 pqxdhAccept_decompiled
  pqxdhAccept_ir_0 pqxdhAccept_ir_31
)
open LibsignalBinary.Generated.Protocol (
  cst16_off4d0Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  RustVecU8CapOwn VecAppendBudgetOk vecAppendCapAfter vecAppendElementsAtom
  vecAppendElementsSpec vecAppendPhysAfter vecAppendSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurveAgreementResultOwn privateKeyCalculateAgreementSpec
  privateKeyCalculateAgreementSym
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractAtom hkdfExtractSpec
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt IdentityKeyPairAt KemKeyPairOwn KeyPairAt PrivateKeyAt
  PublicKeyAt RustBoxSliceOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec kyberDecapsTermCallSpec
  publicKeyIsCanonicalPure publicKeyIsCanonicalSpec
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.Placement (kyber1024DecapsulateSym)
open LibsignalBinary.Proofs.Protocol.Placement2 (SampleNttStuckPost)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  OptKeyPairAt RecipientParamsOwn pqxdhAcceptSym pqxdhDeriveKeys
  publicKeyIsCanonicalSym
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  PqxdhAcceptResultOwn pqxdhAcceptAtom
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase (
  ff32_eq_qpair forget_ptsTo forget_u64 orr_one_of_align16 pqxdhAcceptCallees
  split_dh_err_pad15 uninit_merge uninit_merge_off uninit_split
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (step_atom_call26_enter)
open VDec.IR (BasicBlock IRCallSpec IRFn IRReachesExit Val)
open VDec.Lift (
  FnAbiBridgeSp FnMachBlock FnMachCFG abiCallSpec abiCallSpecSret
  allBlockIn64_withMaxCalleeStack calleeEntryOk_abi_atom calleeEntryOk_abi_sret
  calleeEntryOk_data checkFnDecompiled checkFnDecompiledGotAt
  checkFnDecompiled_withMaxCalleeStack checkFnMachAtom_mono_got
  checkFnMachAtom_noGot gotSlotsOk_of_noGot
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
  liftFnAtom_reaches_core_sp
)
open VerifiedLibraries.Common (edSmul fpInv recoverXEven)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant (
  pqxdhAcceptSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail (
  PqxdhMutEnv PqxdhMutReaches pqxdhMutDp pqxdhMutEp pqxdhMutXp
  pqxdhPatchAcceptEval pqxdhPatchCallees_ok pqxdhPatchPreDecapsOk
  pqxdh_mut_b15_dh_err pqxdh_mut_b32_dh4_err pqxdh_mut_b37_ct_stage
  pqxdh_mut_b41_to_ret pqxdh_mut_b6_not_canonical
)
open BugInjection.Proofs.Computational.Tier1a.VDecPatch (
  checkFnDecompiled_patch_block deadBlock irReachesExit_bind_map
  irReachesExit_map_fn termSuccs
)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. Canonical Patched `CodeAtom`s, CFGs, IRs, & Certificates -/

/-- Canonical `Natural/Bug03` `Pqxdh::accept` `CodeAtom` (byte 41: `0x80→0x00`). -/
def bug03AcceptAtom : CodeAtom :=
  { id := ⟨"tier1a_canon", 3⟩
    bytes := pqxdhAcceptAtom.bytes.set 41 0x00#8
    relocs := pqxdhAcceptAtom.relocs
    align := pqxdhAcceptAtom.align }

/-- Canonical `Natural/Bug31` `Pqxdh::accept` `CodeAtom` (byte 709: `0x82→0x02`). -/
def bug31AcceptAtom : CodeAtom :=
  { id := ⟨"tier1a_canon", 31⟩
    bytes := pqxdhAcceptAtom.bytes.set 709 0x02#8
    relocs := pqxdhAcceptAtom.relocs
    align := pqxdhAcceptAtom.align }

/-- Patched `blk_0` for `Bug03`: `add x0, x0, #128` (`theirIk`) instead of `#160`. -/
def bug03_blk_0 : FnMachBlock :=
  { pqxdhAccept_blk_0 with
    insts := pqxdhAccept_blk_0.insts.set 10
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 128#12 false } }

/-- Patched `ir_0` for `Bug03`: `0x80#64` instead of `0xa0#64`. -/
def bug03_ir_0 : BasicBlock :=
  { pqxdhAccept_ir_0 with
    ops := pqxdhAccept_ir_0.ops.set 5 (.pure (.const64 0x80#64) []) }

def bug03MachCFG : FnMachCFG :=
  { pqxdhAcceptMachCFG with blocks := pqxdhAcceptMachCFG.blocks.set 0 bug03_blk_0 }

def bug03IR : IRFn :=
  { pqxdhAcceptIR with blocks := pqxdhAcceptIR.blocks.set 0 bug03_ir_0 }

/-- Patched `blk_31` for `Bug31`: `add x1, x20, #128` (`theirIk`) instead of `#160`. -/
def bug31_blk_31 : FnMachBlock :=
  { pqxdhAccept_blk_31 with
    insts := pqxdhAccept_blk_31.insts.set 2
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 128#12 false } }

/-- Patched `ir_31` for `Bug31`: `0x80#64` instead of `0xa0#64`. -/
def bug31_ir_31 : BasicBlock :=
  { pqxdhAccept_ir_31 with
    ops := pqxdhAccept_ir_31.ops.set 2 (.pure (.const64 0x80#64) []) }

def bug31MachCFG : FnMachCFG :=
  { pqxdhAcceptMachCFG with blocks := pqxdhAcceptMachCFG.blocks.set 31 bug31_blk_31 }

def bug31IR : IRFn :=
  { pqxdhAcceptIR with blocks := pqxdhAcceptIR.blocks.set 31 bug31_ir_31 }

/-- `pqxdhAcceptIR` with block `31` stubbed by `deadBlock`, used to prove
`B1..B30` once and splice in either clean or `Bug31` block `31`. -/
def pqxdhNo31IR : IRFn :=
  { pqxdhAcceptIR with blocks := pqxdhAcceptIR.blocks.set 31 deadBlock }

/-- Variant selector for the two single-byte `Pqxdh::accept` patches. -/
inductive PatchKind where
  | bug03
  | bug31
  deriving DecidableEq

def PatchKind.checkIk : PatchKind → Bool | .bug03 => true | .bug31 => false
def PatchKind.dh4Ik : PatchKind → Bool | .bug03 => false | .bug31 => true

def PatchKind.atom : PatchKind → CodeAtom
  | .bug03 => bug03AcceptAtom
  | .bug31 => bug31AcceptAtom

def PatchKind.cfg : PatchKind → FnMachCFG
  | .bug03 => bug03MachCFG
  | .bug31 => bug31MachCFG

def PatchKind.ir : PatchKind → IRFn
  | .bug03 => bug03IR
  | .bug31 => bug31IR

private theorem set_getElem?_outside {α : Type} (xs : List α) (idx i : Nat)
    (v : α) (hne : i ≠ idx) : (xs.set idx v)[i]? = xs[i]? :=
  List.getElem?_set_ne (Ne.symm hne)

theorem bug03_decompiled :
    checkFnDecompiled bug03AcceptAtom bug03MachCFG pqxdhAcceptHints bug03IR =
      true := by
  refine checkFnDecompiled_patch_block 0 0 56 bug03_blk_0 bug03_ir_0
    pqxdhAccept_decompiled rfl
    (by simp [bug03AcceptAtom]) rfl
    (fun i hi => by
      dsimp only [bug03AcceptAtom]
      exact (set_getElem?_outside _ 41 i 0x00#8 (by omega)).symm)
    (fun mb hmb => by
      have : mb = pqxdhAccept_blk_0 := Option.some.inj (hmb.symm.trans rfl)
      subst this; rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem bug31_decompiled :
    checkFnDecompiled bug31AcceptAtom bug31MachCFG pqxdhAcceptHints bug31IR =
      true := by
  refine checkFnDecompiled_patch_block 31 700 728 bug31_blk_31 bug31_ir_31
    pqxdhAccept_decompiled rfl
    (by simp [bug31AcceptAtom]) rfl
    (fun i hi => by
      dsimp only [bug31AcceptAtom]
      exact (set_getElem?_outside _ 709 i 0x02#8 (by omega)).symm)
    (fun mb hmb => by
      have : mb = pqxdhAccept_blk_31 := Option.some.inj (hmb.symm.trans rfl)
      subst this; rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem PatchKind.decompiled : ∀ k : PatchKind,
    checkFnDecompiled k.atom k.cfg pqxdhAcceptHints k.ir = true
  | .bug03 => bug03_decompiled
  | .bug31 => bug31_decompiled

/-! ## 2. Closed Block-Graph Transfer Lemmas -/

/-- Closed tail block region containing `6, 15, 32, 37, 41` and disjoint from
both patched blocks `0` (`Bug03`) and `31` (`Bug31`). -/
def isTailBlock (b : Nat) : Bool :=
  b == 6 || b == 7 || (15 ≤ b && b ≤ 25) || (32 ≤ b && b ≤ 34) ||
    (37 ≤ b && b ≤ 60) || b == 64 || b == 66 || b == 67

private theorem isTailBlock_closed_check :
    pqxdhAcceptIR.blocks.zipIdx.all (fun p =>
      if isTailBlock p.2 then (termSuccs p.1.term).all isTailBlock else true) =
      true := by
  decide +kernel

private theorem isTailBlock_closed (b : Nat) (blk : BasicBlock)
    (hb : isTailBlock b = true) (hblk : pqxdhAcceptIR.blocks[b]? = some blk)
    (b' : Nat) (hsucc : b' ∈ termSuccs blk.term) :
    isTailBlock b' = true := by
  have hmem : (blk, b) ∈ pqxdhAcceptIR.blocks.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simpa using hblk
  have hok := List.all_eq_true.mp isTailBlock_closed_check (blk, b) hmem
  simp only [hb, ↓reduceIte] at hok
  exact List.all_eq_true.mp hok b' hsucc

private theorem no_jump_to_zero_check :
    pqxdhAcceptIR.blocks.zipIdx.all (fun p =>
      (termSuccs p.1.term).all (fun s => s != 0)) = true := by
  decide +kernel

private theorem tail_transfer_to_no31 {callees : VDec.IR.CalleeEnv}
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {exitHook : Nat → List Val → SepProp → Prop}
    {bid : Nat} {args : List Val} {P : SepProp}
    (hTail : isTailBlock bid = true)
    (h : IRReachesExit pqxdhAcceptIR callees ab post tailPost exitHook
      bid args P) :
    IRReachesExit pqxdhNo31IR callees ab post tailPost exitHook bid args P := by
  refine irReachesExit_map_fn (fn1 := pqxdhAcceptIR) (fn2 := pqxdhNo31IR)
    (fun b => isTailBlock b = true) rfl ?_ isTailBlock_closed hTail h
  intro b hb
  have hne31 : b ≠ 31 := by intro h31; subst h31; simp [isTailBlock] at hb
  dsimp only [pqxdhNo31IR]
  exact (List.getElem?_set_ne (Ne.symm hne31)).symm

private theorem tail_transfer_to_patch (k : PatchKind)
    {callees : VDec.IR.CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {exitHook : Nat → List Val → SepProp → Prop}
    {bid : Nat} {args : List Val} {P : SepProp}
    (hTail : isTailBlock bid = true)
    (h : IRReachesExit pqxdhAcceptIR callees ab post tailPost exitHook
      bid args P) :
    IRReachesExit k.ir callees ab post tailPost exitHook bid args P := by
  refine irReachesExit_map_fn (fun b => isTailBlock b = true)
    (by cases k <;> rfl) ?_ isTailBlock_closed hTail h
  intro b hb
  have hne0 : b ≠ 0 := by intro h0; subst h0; simp [isTailBlock] at hb
  have hne31 : b ≠ 31 := by intro h31; subst h31; simp [isTailBlock] at hb
  cases k with
  | bug03 => exact (List.getElem?_set_ne (Ne.symm hne0)).symm
  | bug31 => exact (List.getElem?_set_ne (Ne.symm hne31)).symm

private theorem no31_bind_to_patch (k : PatchKind)
    {callees : VDec.IR.CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {exitHook1 exitHook2 : Nat → List Val → SepProp → Prop}
    (hHook : ∀ bid args P, exitHook1 bid args P →
      IRReachesExit k.ir callees ab post tailPost exitHook2 bid args P)
    {bid : Nat} {args : List Val} {P : SepProp} (hne0 : bid ≠ 0)
    (h : IRReachesExit pqxdhNo31IR callees ab post tailPost exitHook1
      bid args P) :
    IRReachesExit k.ir callees ab post tailPost exitHook2 bid args P := by
  refine irReachesExit_bind_map (fun b => b ≠ 0) (by cases k <;> rfl) ?_ ?_
    hHook hne0 h
  · intro b blk hb0 hblk hnd
    have hne31 : b ≠ 31 := by
      intro h31; subst h31
      have h31get : pqxdhNo31IR.blocks[31]? = some deadBlock := by
        dsimp only [pqxdhNo31IR]
        rw [List.getElem?_set_self (by decide : 31 < pqxdhAcceptIR.blocks.length)]
      exact hnd (Option.some.inj (hblk.symm.trans h31get))
    have hclean : pqxdhAcceptIR.blocks[b]? = some blk := by
      dsimp only [pqxdhNo31IR] at hblk
      rwa [List.getElem?_set_ne (Ne.symm hne31)] at hblk
    cases k with
    | bug03 =>
      dsimp only [PatchKind.ir, bug03IR]
      rw [List.getElem?_set_ne (Ne.symm hb0), hclean]
    | bug31 =>
      dsimp only [PatchKind.ir, bug31IR]
      rw [List.getElem?_set_ne (Ne.symm hne31), hclean]
  · intro b blk _ hblk hnd b' hsucc
    have hne31 : b ≠ 31 := by
      intro h31; subst h31
      have h31get : pqxdhNo31IR.blocks[31]? = some deadBlock := by
        dsimp only [pqxdhNo31IR]
        rw [List.getElem?_set_self (by decide : 31 < pqxdhAcceptIR.blocks.length)]
      exact hnd (Option.some.inj (hblk.symm.trans h31get))
    have hclean : pqxdhAcceptIR.blocks[b]? = some blk := by
      dsimp only [pqxdhNo31IR] at hblk
      rwa [List.getElem?_set_ne (Ne.symm hne31)] at hblk
    have hmem : (blk, b) ∈ pqxdhAcceptIR.blocks.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]; simpa using hclean
    have hok := List.all_eq_true.mp no_jump_to_zero_check (blk, b) hmem
    have hnz := List.all_eq_true.mp hok b' hsucc
    simpa [bne_iff_ne] using hnz

/-! ## 3. Pure Eval Lemmas & Shared `B1..B30` Proof (`pqxdhNo31IR`) -/

private theorem forget_ff32 (secBuf : BitVec 64) :
    (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
      ptsTo (secBuf + 16#64) .full
        (leBytes128 0xffffffffffffffffffffffffffffffff#128)) ⊢
    |==> ptsToUninit secBuf 32 := by
  have h1 := forget_ptsTo secBuf
    (leBytes128 0xffffffffffffffffffffffffffffffff#128) 16 (by decide)
  have h2 := forget_ptsTo (secBuf + 16#64)
    (leBytes128 0xffffffffffffffffffffffffffffffff#128) 16 (by decide)
  refine Entails.trans (sepConj_mono h1 h2) ?_
  refine Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_)
  exact uninit_merge secBuf 16 16 (by decide)

private theorem ct_eval_eq (k : PatchKind) {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {kpkSec ctBs secPre : List (BitVec 8)} {ourOpkKp : Option KeyPair}
    (hcan : publicKeyIsCanonicalPure
      (if k.checkIk then theirIk.publicKey else theirEk) = true)
    (hdh1f : ((x25519Ref ourSpkKp.privateKey.bytes
        theirIk.publicKey.bytes).toList == List.replicate 32 0#8) = false)
    (hdh2f : ((x25519Ref ourIdSk.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hdh3f : ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hsec : match ourOpkKp with
      | none =>
        secPre = List.replicate 32 0xff#8 ++
          (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ++
          (x25519Ref ourIdSk.bytes theirEk.bytes).toList ++
          (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
      | some opk =>
        secPre = List.replicate 32 0xff#8 ++
          (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ++
          (x25519Ref ourIdSk.bytes theirEk.bytes).toList ++
          (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ++
          (x25519Ref opk.privateKey.bytes
            (if k.dh4Ik then theirIk.publicKey else theirEk).bytes).toList ∧
        ((x25519Ref opk.privateKey.bytes
            (if k.dh4Ik then theirIk.publicKey else theirEk).bytes).toList ==
            List.replicate 32 0#8) = false) :
    pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps ourIdSk ourSpkKp
      theirIk theirEk kpkSec ctBs ourOpkKp =
      match ctBs with
      | [] => .error .noKeyTypeIdentifier
      | b0 :: ctRest =>
        if b0 != 8#8 then .error (.badKeyType b0)
        else if ctBs.length != 1569 then .error (.badKeyLength ctBs.length)
        else .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps kpkSec ctRest)) := by
  unfold pqxdhPatchAcceptEval; dsimp only
  rw [hcan, hdh1f, hdh2f, hdh3f]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases ourOpkKp with
  | none =>
    dsimp only at hsec ⊢
    cases ctBs <;> simp [hsec, List.append_assoc]
  | some opk =>
    dsimp only at hsec ⊢; rw [hsec.2]
    cases ctBs <;> simp [hsec.1, List.append_assoc]

private theorem preDecapsOk_of_ct (k : PatchKind)
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {ctBs ctRest : List (BitVec 8)} {ourOpkKp : Option KeyPair}
    (hcan : publicKeyIsCanonicalPure
      (if k.checkIk then theirIk.publicKey else theirEk) = true)
    (hdh1f : ((x25519Ref ourSpkKp.privateKey.bytes
        theirIk.publicKey.bytes).toList == List.replicate 32 0#8) = false)
    (hdh2f : ((x25519Ref ourIdSk.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hdh3f : ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hdh4 : match ourOpkKp with
      | none => True
      | some opk =>
        ((x25519Ref opk.privateKey.bytes
            (if k.dh4Ik then theirIk.publicKey else theirEk).bytes).toList ==
            List.replicate 32 0#8) = false)
    (hct : ctBs = 8#8 :: ctRest) (hct1568 : ctRest.length = 1568) :
    pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik ourIk ourIdSk ourSpkKp theirIk
      theirEk ctBs ourOpkKp = true := by
  unfold pqxdhPatchPreDecapsOk
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨hcan, beq_eq_false_iff_ne.mp hdh1f⟩,
    beq_eq_false_iff_ne.mp hdh2f⟩, beq_eq_false_iff_ne.mp hdh3f⟩, ?_⟩, ?_⟩, ?_⟩
  · cases ourOpkKp with
    | none => rfl
    | some opk => exact bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hdh4)
  · rw [hct]; rfl
  · rw [hct, List.length_cons, hct1568]

private theorem pqxdhPatchAcceptEval_ne_err_of_preDecapsOk (k : PatchKind)
    (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair)
    (hpre : pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik ourIk ourIdSk ourSpkKp
      theirIk theirEk ctBs ourOpkKp = true)
    (err : SignalProtocolError) :
    pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps ourIdSk ourSpkKp
      theirIk theirEk kpkSec ctBs ourOpkKp ≠ .error err := by
  unfold pqxdhPatchPreDecapsOk at hpre
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hpre
  rcases hpre with ⟨⟨⟨⟨⟨⟨hcan, h1⟩, h2⟩, h3⟩, h4⟩, hhead⟩, hlen⟩
  have h1f := beq_eq_false_iff_ne.mpr h1
  have h2f := beq_eq_false_iff_ne.mpr h2
  have h3f := beq_eq_false_iff_ne.mpr h3
  unfold pqxdhPatchAcceptEval; dsimp only
  rw [hcan, h1f, h2f, h3f]
  cases ctBs with
  | nil => simp at hhead
  | cons b0 rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases ourOpkKp with
    | none => simp [hlen]
    | some opk =>
      simp only [bne_iff_ne, ne_eq] at h4
      have h4f := beq_eq_false_iff_ne.mpr h4
      dsimp only; rw [h4f]; simp [hlen]

/-- State handed from `B1..B30` (`pqxdhNo31IR`) into block `31` (`DH4`) when
`e.ourOpkKp = some opk`. -/
private def B31PreState
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {acceptRes :
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
    {dp ep xp : IRCallSpec → Prop}
    {post tailPost : List Val → SepProp}
    {exitHook : Nat → List Val → SepProp → Prop}
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (opk : KeyPair) (secBuf : BitVec 64) (sec128 pad6 : List (BitVec 8))
    (pa4 sa4 : Nat) : SepProp :=
  ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗
  ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
  ptsToU64 (e.ab 0 + 16#64) .full 128#64 ∗
  ptsToUninit (e.ab 0 + 24#64) 24 ∗
  ptsToUninit (e.ab 0 + 48#64) 4808 ∗
  ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf .full sec128 ∗
  ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗
  IdentityKeyAt e.paramsPtr e.dqP e.ourIk ∗
  PrivateKeyAt (e.paramsPtr + 0x20#64) e.dqP e.ourIdSk ∗
  PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
  PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP e.ourSpkKp.privateKey ∗
  PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ∗
  PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
  KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
  ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
  ptsToU8 (e.paramsPtr + 0xe8#64) e.dqP 1#8 ∗
  PublicKeyAt ((e.paramsPtr + 0xe8#64) + 1#64) e.dqP opk.publicKey ∗
  PrivateKeyAt (((e.paramsPtr + 0xe8#64) + 1#64) + 32#64) e.dqP opk.privateKey ∗
  ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
  ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
  RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ m.Heap pa4 sa4

set_option maxHeartbeats 800000 in
/-- Proves `B1..B30` ONCE over `pqxdhNo31IR`, dispatching `DH1..DH3` errors to
`B15`, `ourOpkKp = none` to `B37..B40 → hb41`, and `ourOpkKp = some opk` to
`exitHook1` at `B31`. -/
private theorem pqxdh_mut_b1_to_b31
    (k : PatchKind) {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} {dp ep xp : IRCallSpec → Prop}
    {post tailPost : List Val → SepProp}
    {exitHook : Nat → List Val → SepProp → Prop}
    {acceptRes : Except SignalProtocolError
      (List (BitVec 8) × ChainKey × List (BitVec 8))}
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (hcap : e.secCap = 192)
    (hres : acceptRes = pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
      e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp)
    (hcan : publicKeyIsCanonicalPure
      (if k.checkIk then e.theirIk.publicKey else e.theirEk) = true)
    (b31Hook : Nat → List Val → SepProp → Prop)
    (hb31_ok : ∀ (opk : KeyPair) (secBuf : BitVec 64)
      (sec128 pad6 : List (BitVec 8)) (pa4 sa4 : Nat),
      e.ourOpkKp = some opk →
      e.paramsPtr.toNat + 304 ≤ 2 ^ 64 → pad6.length = 6 →
      secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
      ((x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList ==
        List.replicate 32 0#8) = false →
      ((x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList ==
        List.replicate 32 0#8) = false →
      ((x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList ==
        List.replicate 32 0#8) = false →
      sec128 = List.replicate 32 0xff#8 ++
        (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList ++
        (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList ++
        (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList →
      sec128.length = 128 →
      pa4 = e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 -
        mallocPhysCost 32 - mallocPhysCost 32 →
      sa4 = e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 -
        mallocSlotsCost 32 - mallocSlotsCost 32 →
      b31Hook 31 [.i64 e.paramsPtr, .i64 e.sretPtr]
        (B31PreState e opk secBuf sec128 pad6 pa4 sa4))
    (hb41 : ∀ (secBuf ctPtr : BitVec 64) (pa sa : Nat)
      (secPre ctRest : List (BitVec 8)),
      secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
      e.ctBs = 8#8 :: ctRest → ctRest.length = 1568 →
      e.ctBoxPtr.toNat + 16 ≤ 2 ^ 64 →
      ctPtr ≠ 0#64 → ctPtr.toNat + 1569 ≤ 2 ^ 64 →
      (secPre.length = 128 ∨ secPre.length = 160) →
      pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
        e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
        .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps e.kpkSec ctRest)) →
      pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik e.ourIk e.ourIdSk e.ourSpkKp
        e.theirIk e.theirEk e.ctBs e.ourOpkKp = true →
      mallocPhysCost 32 ≤ pa → mallocSlotsCost 32 ≤ sa →
      e.physAvail - pqxdhAcceptPhysNeed ≤ pa - mallocPhysCost 32 →
      e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa - mallocSlotsCost 32 →
      PqxdhMutReaches e 41 [.i64 e.paramsPtr, .i64 ctPtr, .i64 e.sretPtr]
        (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
          ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 secPre.length) ∗
          ptsToUninit (e.ab 0 + 24#64) 4832 ∗
          ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf .full secPre ∗
          ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length)
            (192 - secPre.length) ∗
          m.Block secBuf 192 ∗
          RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
            e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
            e.ourOpkKp e.selfSess ∗
          ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗
          ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
          ptsTo ctPtr e.dqCt (8#8 :: ctRest) ∗
          (if e.dqCt = .full then m.Block ctPtr 1569 else emp) ∗
          m.Heap pa sa)) :
    IRReachesExit pqxdhNo31IR (pqxdhAcceptCallees pl m dp ep xp) e.ab
      post tailPost (fun b a P => b31Hook b a P ∨ exitHook b a P)
      1 [.i64 e.paramsPtr, .i64 e.sretPtr]
      (ctx ∗ ptsToUninit (e.ab 0) 4856 ∗ ptsToUninit e.sretPtr 104 ∗
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
          e.ourOpkKp e.selfSess ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗
        m.Heap e.physAvail e.slotsAvail) := by
  let liftTail : ∀ {bid args P}, isTailBlock bid = true →
      PqxdhMutReaches e bid args P →
      IRReachesExit pqxdhNo31IR (pqxdhAcceptCallees pl m dp ep xp) e.ab
        post tailPost (fun b a P => b31Hook b a P ∨ exitHook b a P) bid args P :=
    fun ht h =>
      IRReachesExit.mono_exitHook (fun _ _ _ hx => Or.inr hx)
        (tail_transfer_to_no31 ht h)
  dsimp only [RecipientParamsOwn]
  ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
  have hrepackParams :
      (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
        KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
        IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
        PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
        KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
        ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
        OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
        ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
        ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ⊢
      RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
        e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
        e.ourOpkKp e.selfSess := by
    dsimp only [RecipientParamsOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad6)
    exact pure_sepConj_intro_left ⟨hpar304, hpad6⟩ Entails.rfl
  ir_enter
  ir_call rustNoAllocShimSpec
  ir_steps
  have h192_le : mallocPhysCost 192 ≤ e.physAvail ∧
      mallocSlotsCost 192 ≤ e.slotsAvail := by
    have := e.hpa0; have := e.hsa0
    unfold pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed at *; omega
  ir_call (rdlAllocSpec m.Heap m.Block e.physAvail e.slotsAvail
    m.mallocStackNeed) with secBuf
  · ir_pure_left ⟨hsecNe, _, _, hsecBnd⟩
    ir_steps
    ir_branch hoom
    · exfalso; simp [hsecNe] at hoom
    · set pa1 := e.physAvail - mallocPhysCost 192
      set sa1 := e.slotsAvail - mallocSlotsCost 192
      have hpa1_32 : mallocPhysCost 32 ≤ pa1 := by
        have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega
      have hsa1_32 : mallocSlotsCost 32 ≤ sa1 := by
        have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega
      ir_enter
      ir_sep_apply (uninit_split (e.ab 0) 24 4832 (by decide))
      ir_sep_apply (uninit_split (e.ab 0) 16 8 (by decide))
      ir_sep_apply (uninit_split (e.ab 0 + 24#64) 24 4808 (by decide))
      ir_sep_apply (uninit_split secBuf 32 160 (by decide))
      dsimp only [KeyPairAt, IdentityKeyAt]
      simp only [BitVec.add_assoc]
      ir_steps
      ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m
        (e.ab 0 + 24#64) (e.paramsPtr + 0x60#64) (e.paramsPtr + 0x80#64)
        e.dqP e.dqP e.ourSpkKp.privateKey e.theirIk.publicKey pa1 sa1))
      · dsimp only [CurveAgreementResultOwn]
        set dh1 :=
          (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList
        have hdh1_len : dh1.length = 32 := (x25519Ref _ _).toList_length
        by_cases hdh1z : (dh1 == List.replicate 32 0#8) = true
        · simp only [hdh1z, ↓reduceIte]
          ir_exists pad15; ir_pure_left ⟨_, hpad15⟩
          ir_sep_apply (split_dh_err_pad15 (e.ab 0) pad15 hpad15)
          ir_steps
          ir_branch heq1
          · ir_sep_apply (forget_u64 (e.ab 0 + 16#64) 32#64)
            ir_sep_apply (forget_u64 (e.ab 0 + 24#64) 1#64)
            ir_sep_apply (forget_u64 (e.ab 0 + 32#64)
              (word64OfBytesLE (3#8 :: pad15.take 7) 0))
            ir_sep_apply (forget_u64 (e.ab 0 + 40#64)
              (word64OfBytesLE (pad15.drop 7) 0))
            ir_sep_apply (forget_ff32 secBuf)
            ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 8 (by decide))
            ir_sep_apply (uninit_merge_off (e.ab 0) 16 16 8 (by decide))
            ir_sep_apply (uninit_merge_off (e.ab 0) 16 24 8 (by decide))
            ir_sep_apply (uninit_merge_off (e.ab 0) 16 32 4808 (by decide))
            ir_sep_apply (uninit_merge secBuf 32 160 (by decide))
            ir_sep_apply (show (PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP
                e.ourSpkKp.publicKey ∗
                PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP e.ourSpkKp.privateKey) ⊢
                KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp from by
              dsimp only [KeyPairAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
              exact pure_sepConj_intro_left (by bv_omega) Entails.rfl)
            ir_sep_apply (show PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP
                e.theirIk.publicKey ⊢
                IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk from Entails.rfl)
            ir_sep_apply hrepackParams
            have heval : pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
                e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs
                e.ourOpkKp = .error .invalidKeyAgreement := by
              unfold pqxdhPatchAcceptEval; dsimp only; rw [hcan]
              dsimp only [dh1] at hdh1z; rw [hdh1z]; rfl
            exact IRReachesExit.conseq (by
                rw [hcap]
                simp only [show BitVec.zeroExtend 64 192#32 = 192#64 from rfl]
                sep_cancel)
              (liftTail (by decide) (pqxdh_mut_b15_dh_err e (by simp [hpad15])
                hsecNe (hres.trans heval)
                (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
                (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega)))
          · exfalso; revert heq1; decide
        · have hdh1f : (dh1 == List.replicate 32 0#8) = false :=
            Bool.eq_false_iff.mpr hdh1z
          simp only [hdh1f, Bool.false_eq_true, ↓reduceIte]
          ir_pure_left _
          dsimp only [RustBoxSliceOwn]
          ir_exists dh1Buf; ir_pure_left ⟨_, _, hdh1Ne, hdh1Bnd⟩
          simp only [hdh1_len, show ¬(32 = 0) by decide, ↓reduceIte,
            BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps
          ir_branch heq1
          · exfalso; revert heq1; decide
          · ir_enter
            ir_branch hcs1
            · exfalso; revert hcs1; decide
            · ir_enter
              ir_branch hdh1z'
              · exfalso; simp at hdh1z'
              · ir_enter
                ir_sep_apply (uninit_split (secBuf + 32#64) 32 128 (by decide))
                simp only [BitVec.add_assoc]
                ir_call (memcpyUninitSpec .full dh1)
                · ir_pure_left _; ir_steps
                  ir_sep_apply (forget_ptsTo dh1Buf dh1 32 hdh1_len)
                  set pa2 := pa1 - mallocPhysCost 32
                  set sa2 := sa1 - mallocSlotsCost 32
                  ir_call (freeBlockNoRefundSpec m.Heap m.Block dh1Buf 32
                    pa2 sa2 m.freeStackNeed)
                  · ir_steps
                    have hpa2_32 : mallocPhysCost 32 ≤ pa2 := by
                      have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega
                    have hsa2_32 : mallocSlotsCost 32 ≤ sa2 := by
                      have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega
                    ir_enter
                    ir_sep_apply (forget_u64 (e.ab 0 + 24#64) 0#64)
                    ir_sep_apply (forget_u64 (e.ab 0 + 32#64) dh1Buf)
                    ir_sep_apply (forget_u64 (e.ab 0 + 40#64) 32#64)
                    ir_sep_apply (uninit_merge_off (e.ab 0) 24 8 8 (by decide))
                    ir_sep_apply (uninit_merge_off (e.ab 0) 24 16 8 (by decide))
                    dsimp only [IdentityKeyPairAt]
                    ir_call (abiCallSpecSret 2 0
                      (privateKeyCalculateAgreementSpec m (e.ab 0 + 24#64)
                        (e.paramsPtr + 0x20#64) (e.paramsPtr + 0xa0#64)
                        e.dqP e.dqP e.ourIdSk e.theirEk pa2 sa2))
                    · dsimp only [CurveAgreementResultOwn]
                      set dh2 := (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList
                      have hdh2_len : dh2.length = 32 := (x25519Ref _ _).toList_length
                      by_cases hdh2z : (dh2 == List.replicate 32 0#8) = true
                      · simp only [hdh2z, ↓reduceIte]
                        ir_exists pad15; ir_pure_left ⟨_, hpad15⟩
                        ir_sep_apply (split_dh_err_pad15 (e.ab 0) pad15 hpad15)
                        ir_steps
                        ir_branch heq2
                        · ir_sep_apply (forget_u64 (e.ab 0 + 16#64) 64#64)
                          ir_sep_apply (forget_u64 (e.ab 0 + 24#64) 1#64)
                          ir_sep_apply (forget_u64 (e.ab 0 + 32#64)
                            (word64OfBytesLE (3#8 :: pad15.take 7) 0))
                          ir_sep_apply (forget_u64 (e.ab 0 + 40#64)
                            (word64OfBytesLE (pad15.drop 7) 0))
                          ir_sep_apply (forget_ff32 secBuf)
                          ir_sep_apply (forget_ptsTo (secBuf + 32#64) dh1 32 hdh1_len)
                          ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 8 (by decide))
                          ir_sep_apply (uninit_merge_off (e.ab 0) 16 16 8 (by decide))
                          ir_sep_apply (uninit_merge_off (e.ab 0) 16 24 8 (by decide))
                          ir_sep_apply (uninit_merge_off (e.ab 0) 16 32 4808 (by decide))
                          ir_sep_apply (uninit_merge secBuf 32 32 (by decide))
                          ir_sep_apply (uninit_merge secBuf 64 128 (by decide))
                          ir_sep_apply (show (IdentityKeyAt e.paramsPtr e.dqP e.ourIk ∗
                              PrivateKeyAt (e.paramsPtr + 0x20#64) e.dqP e.ourIdSk) ⊢
                              IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk from by
                            dsimp only [IdentityKeyPairAt]
                            exact pure_sepConj_intro_left (by bv_omega) Entails.rfl)
                          ir_sep_apply (show (PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP
                              e.ourSpkKp.publicKey ∗
                              PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP
                                e.ourSpkKp.privateKey) ⊢
                              KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp from by
                            dsimp only [KeyPairAt]
                            simp only [BitVec.add_assoc, BitVec.reduceAdd]
                            exact pure_sepConj_intro_left (by bv_omega) Entails.rfl)
                          ir_sep_apply (show PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP
                              e.theirIk.publicKey ⊢
                              IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk
                              from Entails.rfl)
                          ir_sep_apply hrepackParams
                          have heval : pqxdhPatchAcceptEval k.checkIk k.dh4Ik F
                              kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk
                              e.kpkSec e.ctBs e.ourOpkKp = .error .invalidKeyAgreement := by
                            unfold pqxdhPatchAcceptEval; dsimp only; rw [hcan]
                            dsimp only [dh1] at hdh1f; dsimp only [dh2] at hdh2z
                            rw [hdh1f, hdh2z]; rfl
                          exact IRReachesExit.conseq (by
                              rw [hcap]
                              simp only [show BitVec.zeroExtend 64 192#32 = 192#64 from rfl]
                              dsimp only [RustBoxSliceOwn]; sep_cancel)
                            (liftTail (by decide) (pqxdh_mut_b15_dh_err e
                              (by simp [hpad15]) hsecNe (hres.trans heval)
                              (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
                              (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega)))
                        · exfalso; revert heq2; decide
                      · have hdh2f : (dh2 == List.replicate 32 0#8) = false :=
                          Bool.eq_false_iff.mpr hdh2z
                        simp only [hdh2f, Bool.false_eq_true, ↓reduceIte]
                        ir_pure_left _
                        dsimp only [RustBoxSliceOwn]
                        ir_exists dh2Buf; ir_pure_left ⟨_, _, hdh2Ne, hdh2Bnd⟩
                        simp only [hdh2_len, show ¬(32 = 0) by decide, ↓reduceIte,
                          BitVec.add_assoc, BitVec.reduceAdd]
                        ir_steps
                        ir_branch heq2
                        · exfalso; revert heq2; decide
                        · ir_enter; ir_steps
                          ir_branch hhi2
                          · exfalso; revert hhi2; decide
                          · ir_enter
                            ir_branch hdh2z'
                            · exfalso; simp at hdh2z'
                            · ir_enter
                              ir_sep_apply (uninit_split (secBuf + 64#64) 32 96
                                (by decide))
                              simp only [BitVec.add_assoc]
                              ir_call (memcpyUninitSpec .full dh2)
                              · ir_pure_left _; ir_steps
                                ir_sep_apply (forget_ptsTo dh2Buf dh2 32 hdh2_len)
                                set pa3 := pa2 - mallocPhysCost 32
                                set sa3 := sa2 - mallocSlotsCost 32
                                ir_call (freeBlockNoRefundSpec m.Heap m.Block
                                  dh2Buf 32 pa3 sa3 m.freeStackNeed)
                                · ir_steps
                                  have hpa3_32 : mallocPhysCost 32 ≤ pa3 := by
                                    have := e.hpa0
                                    unfold pqxdhAcceptPhysNeed at *; omega
                                  have hsa3_32 : mallocSlotsCost 32 ≤ sa3 := by
                                    have := e.hsa0
                                    unfold pqxdhAcceptSlotsNeed at *; omega
                                  ir_enter
                                  ir_sep_apply (forget_u64 (e.ab 0 + 24#64) 0#64)
                                  ir_sep_apply (forget_u64 (e.ab 0 + 32#64) dh2Buf)
                                  ir_sep_apply (forget_u64 (e.ab 0 + 40#64) 32#64)
                                  ir_sep_apply (uninit_merge_off (e.ab 0) 24 8 8
                                    (by decide))
                                  ir_sep_apply (uninit_merge_off (e.ab 0) 24 16 8
                                    (by decide))
                                  ir_call (abiCallSpecSret 2 0
                                    (privateKeyCalculateAgreementSpec m
                                      (e.ab 0 + 24#64) (e.paramsPtr + 0x60#64)
                                      (e.paramsPtr + 0xa0#64) e.dqP e.dqP
                                      e.ourSpkKp.privateKey e.theirEk pa3 sa3))
                                  · dsimp only [CurveAgreementResultOwn]
                                    set dh3 := (x25519Ref e.ourSpkKp.privateKey.bytes
                                      e.theirEk.bytes).toList
                                    have hdh3_len : dh3.length = 32 :=
                                      (x25519Ref _ _).toList_length
                                    by_cases hdh3z :
                                        (dh3 == List.replicate 32 0#8) = true
                                    · simp only [hdh3z, ↓reduceIte]
                                      ir_exists pad15; ir_pure_left ⟨_, hpad15⟩
                                      ir_sep_apply (split_dh_err_pad15 (e.ab 0)
                                        pad15 hpad15)
                                      ir_steps
                                      ir_branch hne3
                                      · exfalso; revert hne3; decide
                                      · ir_sep_apply (forget_u64 (e.ab 0 + 16#64) 96#64)
                                        ir_sep_apply (forget_u64 (e.ab 0 + 24#64) 1#64)
                                        ir_sep_apply (forget_u64 (e.ab 0 + 32#64)
                                          (word64OfBytesLE (3#8 :: pad15.take 7) 0))
                                        ir_sep_apply (forget_u64 (e.ab 0 + 40#64)
                                          (word64OfBytesLE (pad15.drop 7) 0))
                                        ir_sep_apply (forget_ff32 secBuf)
                                        ir_sep_apply (forget_ptsTo (secBuf + 32#64) dh1
                                          32 hdh1_len)
                                        ir_sep_apply (forget_ptsTo (secBuf + 64#64) dh2
                                          32 hdh2_len)
                                        ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 8
                                          (by decide))
                                        ir_sep_apply (uninit_merge_off (e.ab 0) 16 16 8
                                          (by decide))
                                        ir_sep_apply (uninit_merge_off (e.ab 0) 16 24 8
                                          (by decide))
                                        ir_sep_apply (uninit_merge_off (e.ab 0) 16 32
                                          4808 (by decide))
                                        ir_sep_apply (uninit_merge secBuf 32 32
                                          (by decide))
                                        ir_sep_apply (uninit_merge secBuf 64 32
                                          (by decide))
                                        ir_sep_apply (uninit_merge secBuf 96 96
                                          (by decide))
                                        ir_sep_apply (show (IdentityKeyAt e.paramsPtr
                                            e.dqP e.ourIk ∗
                                            PrivateKeyAt (e.paramsPtr + 0x20#64) e.dqP
                                              e.ourIdSk) ⊢
                                            IdentityKeyPairAt e.paramsPtr e.dqP
                                              e.ourIk e.ourIdSk from by
                                          dsimp only [IdentityKeyPairAt]
                                          exact pure_sepConj_intro_left (by bv_omega)
                                            Entails.rfl)
                                        ir_sep_apply (show (PublicKeyAt
                                            (e.paramsPtr + 0x40#64) e.dqP
                                              e.ourSpkKp.publicKey ∗
                                            PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP
                                              e.ourSpkKp.privateKey) ⊢
                                            KeyPairAt (e.paramsPtr + 0x40#64) e.dqP
                                              e.ourSpkKp from by
                                          dsimp only [KeyPairAt]
                                          simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                          exact pure_sepConj_intro_left (by bv_omega)
                                            Entails.rfl)
                                        ir_sep_apply (show PublicKeyAt
                                            (e.paramsPtr + 0x80#64) e.dqP
                                              e.theirIk.publicKey ⊢
                                            IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP
                                              e.theirIk from Entails.rfl)
                                        ir_sep_apply hrepackParams
                                        have heval : pqxdhPatchAcceptEval k.checkIk
                                            k.dh4Ik F kyberDecaps e.ourIdSk e.ourSpkKp
                                            e.theirIk e.theirEk e.kpkSec e.ctBs
                                            e.ourOpkKp = .error .invalidKeyAgreement := by
                                          unfold pqxdhPatchAcceptEval; dsimp only; rw [hcan]
                                          dsimp only [dh1] at hdh1f
                                          dsimp only [dh2] at hdh2f
                                          dsimp only [dh3] at hdh3z
                                          rw [hdh1f, hdh2f, hdh3z]; rfl
                                        exact IRReachesExit.conseq
                                          (by rw [hcap]
                                              simp only [show BitVec.zeroExtend 64 192#32 = 192#64 from rfl]
                                              dsimp only [RustBoxSliceOwn]; sep_cancel)
                                          (liftTail (by decide) (pqxdh_mut_b15_dh_err e
                                            (by simp [hpad15]) hsecNe (hres.trans heval)
                                            (by have := e.hpa0
                                                unfold pqxdhAcceptPhysNeed at *; omega)
                                            (by have := e.hsa0
                                                unfold pqxdhAcceptSlotsNeed at *; omega)))
                                    · have hdh3f : (dh3 == List.replicate 32 0#8) = false :=
                                        Bool.eq_false_iff.mpr hdh3z
                                      simp only [hdh3f, Bool.false_eq_true, ↓reduceIte]
                                      ir_pure_left _
                                      dsimp only [RustBoxSliceOwn]
                                      ir_exists dh3Buf
                                      ir_pure_left ⟨_, _, hdh3Ne, hdh3Bnd⟩
                                      simp only [hdh3_len, show ¬(32 = 0) by decide,
                                        ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
                                      ir_steps
                                      ir_branch hne3
                                      · ir_enter; ir_steps
                                        ir_branch hhi3
                                        · exfalso; revert hhi3; decide
                                        · ir_enter
                                          ir_branch hdh3z'
                                          · exfalso; simp at hdh3z'
                                          · ir_enter
                                            ir_sep_apply (uninit_split (secBuf + 96#64)
                                              32 64 (by decide))
                                            simp only [BitVec.add_assoc]
                                            ir_call (memcpyUninitSpec .full dh3)
                                            · ir_pure_left _; ir_steps
                                              ir_sep_apply (forget_ptsTo dh3Buf dh3 32
                                                hdh3_len)
                                              set pa4 := pa3 - mallocPhysCost 32
                                              set sa4 := sa3 - mallocSlotsCost 32
                                              ir_call (freeBlockNoRefundSpec m.Heap
                                                m.Block dh3Buf 32 pa4 sa4 m.freeStackNeed)
                                              · ir_sep_apply (forget_u64 (e.ab 0 + 24#64) 0#64)
                                                ir_sep_apply (forget_u64 (e.ab 0 + 32#64) dh3Buf)
                                                ir_sep_apply (forget_u64 (e.ab 0 + 40#64) 32#64)
                                                ir_sep_apply (uninit_merge_off (e.ab 0) 24 8 8
                                                  (by decide))
                                                ir_sep_apply (uninit_merge_off (e.ab 0) 24 16 8
                                                  (by decide))
                                                set sec128 :=
                                                  List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
                                                have hsec128_len : sec128.length = 128 := by
                                                  simp [sec128, hdh1_len, hdh2_len, hdh3_len]
                                                have hmerge128 :
                                                    (ptsTo secBuf .full
                                                        (leBytes128
                                                          0xffffffffffffffffffffffffffffffff#128) ∗
                                                      ptsTo (secBuf + 16#64) .full
                                                        (leBytes128
                                                          0xffffffffffffffffffffffffffffffff#128) ∗
                                                      ptsTo (secBuf + 32#64) .full dh1 ∗
                                                      ptsTo (secBuf + 64#64) .full dh2 ∗
                                                      ptsTo (secBuf + 96#64) .full dh3) ⊢
                                                    ptsTo secBuf .full sec128 := by
                                                  have h0 :
                                                      (ptsTo secBuf .full
                                                          (leBytes128
                                                            0xffffffffffffffffffffffffffffffff#128) ∗
                                                        ptsTo (secBuf + 16#64) .full
                                                          (leBytes128
                                                            0xffffffffffffffffffffffffffffffff#128)) =
                                                      ptsTo secBuf .full
                                                        (List.replicate 32 0xff#8) := by
                                                    rw [← ff32_eq_qpair,
                                                        ptsTo_append (addr := secBuf)
                                                          (by decide)]
                                                    rfl
                                                  have h1 := (ptsTo_append (addr := secBuf)
                                                    (dq := .full)
                                                    (bs1 := List.replicate 32 0xff#8)
                                                    (bs2 := dh1) (by simp [hdh1_len])).symm
                                                  have h2 := (ptsTo_append (addr := secBuf)
                                                    (dq := .full)
                                                    (bs1 := List.replicate 32 0xff#8 ++ dh1)
                                                    (bs2 := dh2)
                                                    (by simp [hdh1_len, hdh2_len])).symm
                                                  have h3 := (ptsTo_append (addr := secBuf)
                                                    (dq := .full)
                                                    (bs1 := List.replicate 32 0xff#8 ++ dh1 ++ dh2)
                                                    (bs2 := dh3)
                                                    (by simp [hdh1_len, hdh2_len, hdh3_len])).symm
                                                  simp only [List.length_replicate,
                                                    List.length_append, hdh1_len,
                                                    hdh2_len] at h1 h2 h3
                                                  sep_rw [h0]; sep_rw [h1]; sep_rw [h2]; sep_rw [h3]
                                                  exact Entails.rfl
                                                ir_sep_apply hmerge128
                                                cases hopk : e.ourOpkKp with
                                                | none =>
                                                  dsimp only [OptKeyPairAt]
                                                  ir_exists pad64; ir_pure_left hpad64
                                                  ir_steps
                                                  ir_branch hopk_eq
                                                  · exfalso; revert hopk_eq; decide
                                                  · ir_enter
                                                    ir_sep_apply (show (ptsToU8
                                                        (e.paramsPtr + 0xe8#64) e.dqP 0#8 ∗
                                                        ptsTo ((e.paramsPtr + 0xe8#64) + 1#64)
                                                          e.dqP pad64) ⊢
                                                        OptKeyPairAt (e.paramsPtr + 0xe8#64)
                                                          e.dqP none by
                                                      dsimp only [OptKeyPairAt]
                                                      refine Entails.trans ?_
                                                        (sepExists_intro _ pad64)
                                                      exact pure_sepConj_intro_left hpad64
                                                        Entails.rfl)
                                                    ir_sep_apply (show (IdentityKeyAt e.paramsPtr
                                                        e.dqP e.ourIk ∗
                                                        PrivateKeyAt (e.paramsPtr + 0x20#64) e.dqP
                                                          e.ourIdSk) ⊢
                                                        IdentityKeyPairAt e.paramsPtr e.dqP
                                                          e.ourIk e.ourIdSk from by
                                                      dsimp only [IdentityKeyPairAt]
                                                      exact pure_sepConj_intro_left (by bv_omega)
                                                        Entails.rfl)
                                                    ir_sep_apply (show (PublicKeyAt
                                                        (e.paramsPtr + 0x40#64) e.dqP
                                                          e.ourSpkKp.publicKey ∗
                                                        PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP
                                                          e.ourSpkKp.privateKey) ⊢
                                                        KeyPairAt (e.paramsPtr + 0x40#64) e.dqP
                                                          e.ourSpkKp from by
                                                      dsimp only [KeyPairAt]
                                                      simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                                      exact pure_sepConj_intro_left (by bv_omega)
                                                        Entails.rfl)
                                                    ir_sep_apply (show PublicKeyAt
                                                        (e.paramsPtr + 0x80#64) e.dqP
                                                          e.theirIk.publicKey ⊢
                                                        IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP
                                                          e.theirIk from Entails.rfl)
                                                    rw [← hopk]
                                                    ir_sep_apply hrepackParams
                                                    ir_sep_apply (uninit_merge_off (e.ab 0) 24 24
                                                      4808 (by decide))
                                                    have hctEq := ct_eval_eq k hcan hdh1f hdh2f hdh3f
                                                      (F := F) (kyberDecaps := kyberDecaps)
                                                      (ourOpkKp := e.ourOpkKp) (secPre := sec128)
                                                      (kpkSec := e.kpkSec) (ctBs := e.ctBs)
                                                      (by rw [hopk])
                                                    exact IRReachesExit.conseq
                                                      (by rw [hcap, hsec128_len]
                                                          dsimp only [RustBoxSliceOwn]; sep_frame)
                                                      (liftTail (by decide)
                                                        (pqxdh_mut_b37_ct_stage e hsecNe
                                                          (by omega)
                                                          (fun hn => hres.trans (hctEq.trans (by
                                                            rw [hn])))
                                                          (fun b0 r hc hb => hres.trans
                                                            (hctEq.trans (by rw [hc]; simp [hb])))
                                                          (fun r hc hl => hres.trans (hctEq.trans (by
                                                            conv_lhs => rw [hc]
                                                            simp only [bne_self_eq_false,
                                                              Bool.false_eq_true, ↓reduceIte]
                                                            rw [← hc]
                                                            have : (e.ctBs.length != 1569) = true := by
                                                              rw [hc, bne_iff_ne]; exact hl
                                                            rw [this]; rfl)))
                                                          (by have := e.hpa0
                                                              unfold pqxdhAcceptPhysNeed at *; omega)
                                                          (by have := e.hsa0
                                                              unfold pqxdhAcceptSlotsNeed at *; omega)
                                                          fun ctPtr ctRest hct hct1568 hctBox16 hctNe
                                                              hctBnd =>
                                                            IRReachesExit.conseq
                                                              (by rw [hcap]; sep_frame)
                                                              (hb41 secBuf ctPtr pa4 sa4 sec128 ctRest
                                                                hsecNe hsecBnd hct hct1568 hctBox16
                                                                hctNe hctBnd (Or.inl hsec128_len)
                                                                (by rw [hctEq, hct]
                                                                    simp [hct1568])
                                                                (preDecapsOk_of_ct k hcan hdh1f hdh2f
                                                                  hdh3f (by rw [hopk]; trivial) hct
                                                                  hct1568)
                                                                (by have := e.hpa0
                                                                    unfold pqxdhAcceptPhysNeed at *
                                                                    omega)
                                                                (by have := e.hsa0
                                                                    unfold pqxdhAcceptSlotsNeed at *
                                                                    omega)
                                                                (by have := e.hpa0
                                                                    unfold pqxdhAcceptPhysNeed at *
                                                                    omega)
                                                                (by have := e.hsa0
                                                                    unfold pqxdhAcceptSlotsNeed at *
                                                                    omega))))
                                                | some opk =>
                                                  dsimp only [OptKeyPairAt, KeyPairAt]
                                                  ir_steps
                                                  ir_branch hopk_eq
                                                  · exact IRReachesExit.conseq
                                                      (by dsimp only [B31PreState, RustBoxSliceOwn]
                                                          sep_frame)
                                                      (IRReachesExit.exit_hook (Or.inl
                                                        (hb31_ok opk secBuf sec128 pad6 pa4 sa4
                                                          hopk hpar304 hpad6 hsecNe hsecBnd
                                                          hdh1f hdh2f hdh3f rfl hsec128_len
                                                          rfl rfl)))
                                                  · exfalso; revert hopk_eq; decide
                                            · exact ⟨by rw [hdh3_len]; rfl, by bv_omega,
                                                by rw [hdh3_len] at hdh3Bnd; exact hdh3Bnd⟩
                                      · exfalso; revert hne3; decide
                                  · exact ⟨rfl, rfl, rfl, e.ab0_bnd 24 24 (by decide),
                                      hpa3_32, hsa3_32⟩
                              · exact ⟨by rw [hdh2_len]; rfl, by bv_omega,
                                  by rw [hdh2_len] at hdh2Bnd; exact hdh2Bnd⟩
                    · exact ⟨rfl, rfl, rfl, e.ab0_bnd 24 24 (by decide), hpa2_32, hsa2_32⟩
                · exact ⟨by rw [hdh1_len]; rfl, by bv_omega,
                    by rw [hdh1_len] at hdh1Bnd; exact hdh1Bnd⟩
      · exact ⟨rfl, rfl, rfl, e.ab0_bnd 24 24 (by decide), hpa1_32, hsa1_32⟩
  · exact ⟨by decide, by decide, by decide, by decide, h192_le.1, h192_le.2⟩

/-! ## 4. Patched `B31..B36` (`DH4`) and Complete `B0..B40` Assembly -/

set_option maxHeartbeats 600000 in
/-- Steps `B31..B36` on `k.ir` (`Bug03` uses `theirEk`, `Bug31` uses `theirIk`),
dispatching DH4 zero errors to `B32` and DH4 ok to `B37..B40 → hb41`. -/
private theorem pqxdh_patch_b31_to_b41
    (k : PatchKind) {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} {dp ep xp : IRCallSpec → Prop}
    {post tailPost : List Val → SepProp}
    {exitHook : Nat → List Val → SepProp → Prop}
    {acceptRes : Except SignalProtocolError
      (List (BitVec 8) × ChainKey × List (BitVec 8))}
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (hcap : e.secCap = 192)
    (hres : acceptRes = pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
      e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp)
    (opk : KeyPair) (secBuf : BitVec 64) (sec128 pad6 : List (BitVec 8))
    (pa4 sa4 : Nat)
    (hopk : e.ourOpkKp = some opk)
    (hpar304 : e.paramsPtr.toNat + 304 ≤ 2 ^ 64) (hpad6 : pad6.length = 6)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hcan : publicKeyIsCanonicalPure
      (if k.checkIk then e.theirIk.publicKey else e.theirEk) = true)
    (hdh1f : ((x25519Ref e.ourSpkKp.privateKey.bytes
        e.theirIk.publicKey.bytes).toList == List.replicate 32 0#8) = false)
    (hdh2f : ((x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hdh3f : ((x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hsec128_eq : sec128 = List.replicate 32 0xff#8 ++
      (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList ++
      (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList ++
      (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList)
    (hsec128_len : sec128.length = 128)
    (hpa4_eq : pa4 = e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 -
      mallocPhysCost 32 - mallocPhysCost 32)
    (hsa4_eq : sa4 = e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 -
      mallocSlotsCost 32 - mallocSlotsCost 32)
    (hb41 : ∀ (secBuf' ctPtr : BitVec 64) (pa sa : Nat)
      (secPre ctRest : List (BitVec 8)),
      secBuf' ≠ 0#64 → secBuf'.toNat + 192 ≤ 2 ^ 64 →
      e.ctBs = 8#8 :: ctRest → ctRest.length = 1568 →
      e.ctBoxPtr.toNat + 16 ≤ 2 ^ 64 →
      ctPtr ≠ 0#64 → ctPtr.toNat + 1569 ≤ 2 ^ 64 →
      (secPre.length = 128 ∨ secPre.length = 160) →
      pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
        e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
        .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps e.kpkSec ctRest)) →
      pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik e.ourIk e.ourIdSk e.ourSpkKp
        e.theirIk e.theirEk e.ctBs e.ourOpkKp = true →
      mallocPhysCost 32 ≤ pa → mallocSlotsCost 32 ≤ sa →
      e.physAvail - pqxdhAcceptPhysNeed ≤ pa - mallocPhysCost 32 →
      e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa - mallocSlotsCost 32 →
      PqxdhMutReaches e 41 [.i64 e.paramsPtr, .i64 ctPtr, .i64 e.sretPtr]
        (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 8#64) .full secBuf' ∗
          ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 secPre.length) ∗
          ptsToUninit (e.ab 0 + 24#64) 4832 ∗
          ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf' .full secPre ∗
          ptsToUninit (secBuf' + BitVec.ofNat 64 secPre.length)
            (192 - secPre.length) ∗
          m.Block secBuf' 192 ∗
          RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
            e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
            e.ourOpkKp e.selfSess ∗
          ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗
          ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
          ptsTo ctPtr e.dqCt (8#8 :: ctRest) ∗
          (if e.dqCt = .full then m.Block ctPtr 1569 else emp) ∗
          m.Heap pa sa)) :
    IRReachesExit k.ir (pqxdhAcceptCallees pl m dp ep xp) e.ab
      post tailPost exitHook 31 [.i64 e.paramsPtr, .i64 e.sretPtr]
      (B31PreState e opk secBuf sec128 pad6 pa4 sa4) := by
  have hpa4_32 : mallocPhysCost 32 ≤ pa4 := by
    have := e.hpa0; rw [hpa4_eq]; unfold pqxdhAcceptPhysNeed at *; omega
  have hsa4_32 : mallocSlotsCost 32 ≤ sa4 := by
    have := e.hsa0; rw [hsa4_eq]; unfold pqxdhAcceptSlotsNeed at *; omega
  have ha109 : ((e.paramsPtr + 232#64) + 1#64) + 32#64 =
      e.paramsPtr + 265#64 := by bv_omega
  have hrepackAll :
      (IdentityKeyAt e.paramsPtr e.dqP e.ourIk ∗
        PrivateKeyAt (e.paramsPtr + 0x20#64) e.dqP e.ourIdSk ∗
        PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
        PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP e.ourSpkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ∗
        PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
        KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
        ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
        ptsToU8 (e.paramsPtr + 0xe8#64) e.dqP 1#8 ∗
        PublicKeyAt (e.paramsPtr + 0xe9#64) e.dqP opk.publicKey ∗
        PrivateKeyAt (e.paramsPtr + 0x109#64) e.dqP opk.privateKey ∗
        ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
        ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ⊢
      RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
        e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
        e.ourOpkKp e.selfSess := by
    have h1 : (IdentityKeyAt e.paramsPtr e.dqP e.ourIk ∗
        PrivateKeyAt (e.paramsPtr + 0x20#64) e.dqP e.ourIdSk) ⊢
        IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk := by
      dsimp only [IdentityKeyPairAt]
      exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
    have h2 : (PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
        PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP e.ourSpkKp.privateKey) ⊢
        KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp := by
      dsimp only [KeyPairAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
    have h3 : (ptsToU8 (e.paramsPtr + 0xe8#64) e.dqP 1#8 ∗
        PublicKeyAt (e.paramsPtr + 0xe9#64) e.dqP opk.publicKey ∗
        PrivateKeyAt (e.paramsPtr + 0x109#64) e.dqP opk.privateKey) ⊢
        OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP (some opk) := by
      dsimp only [OptKeyPairAt, KeyPairAt]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine pure_sepConj_intro_left (by bv_omega)
        (sepConj_mono Entails.rfl ?_)
      exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
    have h4 : PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ⊢
        IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk := Entails.rfl
    rw [hopk]
    dsimp only [RecipientParamsOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad6)
    refine pure_sepConj_intro_left ⟨hpar304, hpad6⟩ ?_
    sep_rw [h1, h2, h3, h4]; sep_perm
  -- Shared post-DH4 continuation at `B35` (blocks `35, 36` + tail `37..67` all
  -- match `pqxdhAcceptIR` on both `bug03IR` and `bug31IR`).
  have hB35 : ∀ (dh4Pk : PublicKey) (dh4Buf : BitVec 64)
      (hdh4Pk : dh4Pk = if k.dh4Ik then e.theirIk.publicKey else e.theirEk)
      (hdh4f : ((x25519Ref opk.privateKey.bytes dh4Pk.bytes).toList ==
        List.replicate 32 0#8) = false)
      (hdh4Ne : dh4Buf ≠ 0#64) (hdh4Bnd : dh4Buf.toNat + 32 ≤ 2 ^ 64),
      let dh4 := (x25519Ref opk.privateKey.bytes dh4Pk.bytes).toList
      let pa5 := pa4 - mallocPhysCost 32
      let sa5 := sa4 - mallocSlotsCost 32
      IRReachesExit k.ir (pqxdhAcceptCallees pl m dp ep xp) e.ab
        post tailPost exitHook 35
        [.i64 dh4Buf, .i64 32#64, .i64 e.paramsPtr, .i64 e.sretPtr]
        (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
          ptsToU64 (e.ab 0 + 16#64) .full 128#64 ∗
          ptsToU32 (e.ab 0 + 24#64) .full 0#32 ∗
          ptsToU32 (e.ab 0 + 28#64) .full 0#32 ∗
          ptsToU64 (e.ab 0 + 32#64) .full dh4Buf ∗
          ptsToU64 (e.ab 0 + 40#64) .full 32#64 ∗
          ptsToUninit (e.ab 0 + 48#64) 4808 ∗
          ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf .full sec128 ∗
          ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗
          ptsTo dh4Buf .full dh4 ∗ m.Block dh4Buf 32 ∗
          RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
            e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
            e.ourOpkKp e.selfSess ∗
          RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗
          m.Heap pa5 sa5) := by
    intro dh4Pk dh4Buf hdh4Pk hdh4f hdh4Ne hdh4Bnd dh4 pa5 sa5
    have hdh4_len : dh4.length = 32 := (x25519Ref _ _).toList_length
    -- Step `B35 → B36 → B37` over `pqxdhNo31IR`, then transfer to `k.ir`.
    refine no31_bind_to_patch k (fun _ _ _ hx => IRReachesExit.exit_hook hx)
      (by decide) ?_
    ir_enter
    have hpackVec :
        (ptsToU64 (e.ab 0) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
          ptsToU64 (e.ab 0 + 16#64) .full 128#64 ∗
          ptsTo secBuf .full sec128 ∗
          ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192) ⊢
        RustVecU8CapOwn m.Block (e.ab 0) .full 192 sec128 := by
      dsimp only [RustVecU8CapOwn]
      refine Entails.trans ?_ (sepExists_intro _ secBuf)
      simp only [hsec128_len, show ¬(192 = 0) by decide, ↓reduceIte]
      exact pure_sepConj_intro_left
        ⟨by simpa using e.ab0_bnd 0 24 (by decide), by decide, by decide,
         hsecNe, hsecBnd⟩ (by sep_frame)
    ir_sep_apply hpackVec
    ir_call (vecAppendElementsSpec m.Heap m.Block (e.ab 0) dh4Buf .full 192
      sec128 dh4 pa5 sa5
      (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)))
    · simp only [vecAppendCapAfter, vecAppendPhysAfter, vecAppendSlotsAfter,
        hsec128_len, hdh4_len, show 128 + 32 ≤ 192 by decide, ↓reduceIte]
      ir_steps
      ir_branch hdh4z'
      · exfalso; simp at hdh4z'
      · ir_enter
        ir_sep_apply (forget_ptsTo dh4Buf dh4 32 hdh4_len)
        ir_call (freeBlockNoRefundSpec m.Heap m.Block dh4Buf 32 pa5 sa5
          m.freeStackNeed)
        · ir_steps
          dsimp only [RustVecU8CapOwn]
          ir_exists secBuf'; ir_pure_left ⟨_, _, _, hsecNe', hsecBnd'⟩
          simp only [show ¬(192 = 0) by decide, ↓reduceIte]
          ir_sep_apply (forget_ptsTo (e.ab 0 + 24#64) (leBytes32 0#32) 4
            (by simp))
          ir_sep_apply (forget_ptsTo (e.ab 0 + 28#64) (leBytes32 0#32) 4
            (by simp))
          ir_sep_apply (forget_u64 (e.ab 0 + 32#64) dh4Buf)
          ir_sep_apply (forget_u64 (e.ab 0 + 40#64) 32#64)
          ir_sep_apply (uninit_merge_off (e.ab 0) 24 4 4 (by decide))
          ir_sep_apply (uninit_merge_off (e.ab 0) 24 8 8 (by decide))
          ir_sep_apply (uninit_merge_off (e.ab 0) 24 16 8 (by decide))
          ir_sep_apply (uninit_merge_off (e.ab 0) 24 24 4808 (by decide))
          have hsec160_len : (sec128 ++ dh4).length = 160 := by
            rw [List.length_append, hsec128_len, hdh4_len]
          have hctEq := ct_eval_eq k hcan hdh1f hdh2f hdh3f
            (F := F) (kyberDecaps := kyberDecaps)
            (ourOpkKp := e.ourOpkKp) (secPre := sec128 ++ dh4)
            (kpkSec := e.kpkSec) (ctBs := e.ctBs)
            (by rw [hopk]; exact ⟨by dsimp only [dh4]; rw [hsec128_eq, hdh4Pk],
              by rw [← hdh4Pk]; exact hdh4f⟩)
          exact IRReachesExit.conseq
            (by rw [hcap]; dsimp only [RustBoxSliceOwn]; sep_frame)
            (tail_transfer_to_no31 (by decide)
              (pqxdh_mut_b37_ct_stage e hsecNe' (by omega)
                (fun hn => hres.trans (hctEq.trans (by rw [hn])))
                (fun b0 r hc hb => hres.trans (hctEq.trans (by rw [hc]; simp [hb])))
                (fun r hc hl => hres.trans (hctEq.trans (by
                  conv_lhs => rw [hc]
                  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                  rw [← hc]
                  have : (e.ctBs.length != 1569) = true := by
                    rw [hc, bne_iff_ne]; exact hl
                  rw [this]; rfl)))
                (by have := e.hpa0
                    rw [show pa5 = pa4 - mallocPhysCost 32 from rfl, hpa4_eq]
                    unfold pqxdhAcceptPhysNeed at *; omega)
                (by have := e.hsa0
                    rw [show sa5 = sa4 - mallocSlotsCost 32 from rfl, hsa4_eq]
                    unfold pqxdhAcceptSlotsNeed at *; omega)
                fun ctPtr ctRest hct hct1568 hctBox16 hctNe hctBnd =>
                  IRReachesExit.conseq (by rw [hcap]; sep_frame)
                    (hb41 secBuf' ctPtr pa5 sa5 (sec128 ++ dh4) ctRest hsecNe'
                      hsecBnd' hct hct1568 hctBox16 hctNe hctBnd
                      (Or.inr hsec160_len)
                      (by rw [hctEq, hct]; simp [hct1568])
                      (preDecapsOk_of_ct k hcan hdh1f hdh2f hdh3f
                        (by rw [hopk, ← hdh4Pk]; exact hdh4f) hct hct1568)
                      (by have := e.hpa0
                          rw [show pa5 = pa4 - mallocPhysCost 32 from rfl, hpa4_eq]
                          unfold pqxdhAcceptPhysNeed at *; omega)
                      (by have := e.hsa0
                          rw [show sa5 = sa4 - mallocSlotsCost 32 from rfl, hsa4_eq]
                          unfold pqxdhAcceptSlotsNeed at *; omega)
                      (by have := e.hpa0
                          rw [show pa5 = pa4 - mallocPhysCost 32 from rfl, hpa4_eq]
                          unfold pqxdhAcceptPhysNeed at *; omega)
                      (by have := e.hsa0
                          rw [show sa5 = sa4 - mallocSlotsCost 32 from rfl, hsa4_eq]
                          unfold pqxdhAcceptSlotsNeed at *; omega))))
    · exact ⟨rfl, rfl, by simp [hdh4_len], by simp [hdh4_len], by omega,
        by dsimp only [VecAppendBudgetOk]; simp [hsec128_len, hdh4_len]⟩
  -- Shared DH4 error exit to `B32`
  have hB32_err : ∀ (dh4Pk : PublicKey) (pad15 : List (BitVec 8))
      (hdh4Pk : dh4Pk = if k.dh4Ik then e.theirIk.publicKey else e.theirEk)
      (hpad15 : pad15.length = 15)
      (hdh4z : ((x25519Ref opk.privateKey.bytes dh4Pk.bytes).toList ==
        List.replicate 32 0#8) = true),
      IRReachesExit k.ir (pqxdhAcceptCallees pl m dp ep xp) e.ab
        post tailPost exitHook 32
        [.i64 (word64OfBytesLE (3#8 :: pad15.take 7) 0),
         .i64 (word64OfBytesLE (pad15.drop 7) 0), .i64 e.sretPtr]
        (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
          ptsToUninit (e.ab 0 + 16#64) 4840 ∗
          ptsToUninit e.sretPtr 104 ∗ ptsToUninit secBuf 192 ∗
          m.Block secBuf 192 ∗
          RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
            e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
            e.ourOpkKp e.selfSess ∗
          RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗
          m.Heap pa4 sa4) := by
    intro dh4Pk pad15 hdh4Pk hpad15 hdh4z
    have heval : pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
        e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
        .error .invalidKeyAgreement := by
      unfold pqxdhPatchAcceptEval; dsimp only; rw [hcan, hdh1f, hdh2f, hdh3f, hopk]
      dsimp only; rw [← hdh4Pk, hdh4z]; rfl
    exact IRReachesExit.conseq (by rw [hcap]; exact Entails.rfl)
      (tail_transfer_to_patch k (by decide)
        (pqxdh_mut_b32_dh4_err e (w2 := word64OfBytesLE (pad15.drop 7) 0)
          (pa := pa4) (sa := sa4) (p7 := pad15.take 7)
          (by simp [hpad15]) hsecNe (hres.trans heval)
          (by have := e.hpa0; rw [hpa4_eq]; unfold pqxdhAcceptPhysNeed at *; omega)
          (by have := e.hsa0; rw [hsa4_eq]; unfold pqxdhAcceptSlotsNeed at *; omega)))
  -- Step `B31` for `bug03` (uses `theirEk` at `+0xa0`) vs `bug31` (uses `theirIk` at `+0x80`).
  dsimp only [B31PreState]
  rw [ha109]
  cases k with
  | bug03 =>
    ir_enter
    ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m
      (e.ab 0 + 24#64) (e.paramsPtr + 0x109#64) (e.paramsPtr + 0xa0#64)
      e.dqP e.dqP opk.privateKey e.theirEk pa4 sa4))
    · dsimp only [CurveAgreementResultOwn]
      set dh4 := (x25519Ref opk.privateKey.bytes e.theirEk.bytes).toList
      have hdh4_len : dh4.length = 32 := (x25519Ref _ _).toList_length
      by_cases hdh4z : (dh4 == List.replicate 32 0#8) = true
      · simp only [hdh4z, ↓reduceIte]
        ir_exists pad15; ir_pure_left ⟨_, hpad15⟩
        have hsp_tag : ptsToU64 (e.ab 0 + 24#64) .full 1#64 =
            (ptsToU32 (e.ab 0 + 24#64) .full 1#32 ∗
              ptsToU32 (e.ab 0 + 28#64) .full 0#32) := by
          unfold ptsToU64 ptsToU32
          have h1 : leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 := by decide
          rw [h1, ptsTo_append (by decide)]
          simp [AtomSep.Pure.leBytes32_length, BitVec.add_assoc]
        ir_sep_apply (split_dh_err_pad15 (e.ab 0) pad15 hpad15)
        ir_sep_rw [hsp_tag]
        ir_steps
        ir_branch hbz4
        · exfalso; revert hbz4; decide
        · ir_sep_apply (forget_u64 (e.ab 0 + 16#64) 128#64)
          ir_sep_apply (forget_ptsTo (e.ab 0 + 24#64) (leBytes32 1#32) 4 (by simp))
          ir_sep_apply (forget_ptsTo (e.ab 0 + 28#64) (leBytes32 0#32) 4 (by simp))
          ir_sep_apply (forget_u64 (e.ab 0 + 32#64)
            (word64OfBytesLE (3#8 :: pad15.take 7) 0))
          ir_sep_apply (forget_u64 (e.ab 0 + 40#64)
            (word64OfBytesLE (pad15.drop 7) 0))
          ir_sep_apply (forget_ptsTo secBuf sec128 128 hsec128_len)
          ir_sep_apply (uninit_merge_off (e.ab 0) 24 4 4 (by decide))
          ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 8 (by decide))
          ir_sep_apply (uninit_merge_off (e.ab 0) 16 16 8 (by decide))
          ir_sep_apply (uninit_merge_off (e.ab 0) 16 24 8 (by decide))
          ir_sep_apply (uninit_merge_off (e.ab 0) 16 32 4808 (by decide))
          ir_sep_apply (uninit_merge secBuf 128 64 (by decide))
          simp only [BitVec.add_assoc]
          ir_sep_apply hrepackAll
          exact IRReachesExit.conseq (by dsimp only [RustBoxSliceOwn]; sep_frame)
            (hB32_err e.theirEk pad15 rfl hpad15 hdh4z)
      · have hdh4f : (dh4 == List.replicate 32 0#8) = false :=
          Bool.eq_false_iff.mpr hdh4z
        simp only [hdh4f, Bool.false_eq_true, ↓reduceIte]
        ir_pure_left _
        dsimp only [RustBoxSliceOwn]
        ir_exists dh4Buf; ir_pure_left ⟨_, _, hdh4Ne, hdh4Bnd⟩
        simp only [hdh4_len, show ¬(32 = 0) by decide, ↓reduceIte,
          BitVec.add_assoc, BitVec.reduceAdd]
        have hsp_tag0 : ptsToU64 (e.ab 0 + 24#64) .full 0#64 =
            (ptsToU32 (e.ab 0 + 24#64) .full 0#32 ∗
              ptsToU32 (e.ab 0 + 28#64) .full 0#32) := by
          unfold ptsToU64 ptsToU32
          have h1 : leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 := by decide
          rw [h1, ptsTo_append (by decide)]
          simp [AtomSep.Pure.leBytes32_length, BitVec.add_assoc]
        ir_sep_rw [hsp_tag0]
        ir_steps
        ir_branch hbz4
        · ir_sep_apply hrepackAll
          exact IRReachesExit.conseq (by dsimp only [RustBoxSliceOwn]; sep_frame)
            (hB35 e.theirEk dh4Buf rfl hdh4f hdh4Ne hdh4Bnd)
        · exfalso; revert hbz4; decide
    · exact ⟨rfl, rfl, rfl, e.ab0_bnd 24 24 (by decide), hpa4_32, hsa4_32⟩
  | bug31 =>
    ir_enter
    ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m
      (e.ab 0 + 24#64) (e.paramsPtr + 0x109#64) (e.paramsPtr + 0x80#64)
      e.dqP e.dqP opk.privateKey e.theirIk.publicKey pa4 sa4))
    · dsimp only [CurveAgreementResultOwn]
      set dh4 := (x25519Ref opk.privateKey.bytes e.theirIk.publicKey.bytes).toList
      have hdh4_len : dh4.length = 32 := (x25519Ref _ _).toList_length
      by_cases hdh4z : (dh4 == List.replicate 32 0#8) = true
      · simp only [hdh4z, ↓reduceIte]
        ir_exists pad15; ir_pure_left ⟨_, hpad15⟩
        have hsp_tag : ptsToU64 (e.ab 0 + 24#64) .full 1#64 =
            (ptsToU32 (e.ab 0 + 24#64) .full 1#32 ∗
              ptsToU32 (e.ab 0 + 28#64) .full 0#32) := by
          unfold ptsToU64 ptsToU32
          have h1 : leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 := by decide
          rw [h1, ptsTo_append (by decide)]
          simp [AtomSep.Pure.leBytes32_length, BitVec.add_assoc]
        ir_sep_apply (split_dh_err_pad15 (e.ab 0) pad15 hpad15)
        ir_sep_rw [hsp_tag]
        ir_steps
        ir_branch hbz4
        · exfalso; revert hbz4; decide
        · ir_sep_apply (forget_u64 (e.ab 0 + 16#64) 128#64)
          ir_sep_apply (forget_ptsTo (e.ab 0 + 24#64) (leBytes32 1#32) 4 (by simp))
          ir_sep_apply (forget_ptsTo (e.ab 0 + 28#64) (leBytes32 0#32) 4 (by simp))
          ir_sep_apply (forget_u64 (e.ab 0 + 32#64)
            (word64OfBytesLE (3#8 :: pad15.take 7) 0))
          ir_sep_apply (forget_u64 (e.ab 0 + 40#64)
            (word64OfBytesLE (pad15.drop 7) 0))
          ir_sep_apply (forget_ptsTo secBuf sec128 128 hsec128_len)
          ir_sep_apply (uninit_merge_off (e.ab 0) 24 4 4 (by decide))
          ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 8 (by decide))
          ir_sep_apply (uninit_merge_off (e.ab 0) 16 16 8 (by decide))
          ir_sep_apply (uninit_merge_off (e.ab 0) 16 24 8 (by decide))
          ir_sep_apply (uninit_merge_off (e.ab 0) 16 32 4808 (by decide))
          ir_sep_apply (uninit_merge secBuf 128 64 (by decide))
          simp only [BitVec.add_assoc]
          ir_sep_apply hrepackAll
          exact IRReachesExit.conseq (by dsimp only [RustBoxSliceOwn]; sep_frame)
            (hB32_err e.theirIk.publicKey pad15 rfl hpad15 hdh4z)
      · have hdh4f : (dh4 == List.replicate 32 0#8) = false :=
          Bool.eq_false_iff.mpr hdh4z
        simp only [hdh4f, Bool.false_eq_true, ↓reduceIte]
        ir_pure_left _
        dsimp only [RustBoxSliceOwn]
        ir_exists dh4Buf; ir_pure_left ⟨_, _, hdh4Ne, hdh4Bnd⟩
        simp only [hdh4_len, show ¬(32 = 0) by decide, ↓reduceIte,
          BitVec.add_assoc, BitVec.reduceAdd]
        have hsp_tag0 : ptsToU64 (e.ab 0 + 24#64) .full 0#64 =
            (ptsToU32 (e.ab 0 + 24#64) .full 0#32 ∗
              ptsToU32 (e.ab 0 + 28#64) .full 0#32) := by
          unfold ptsToU64 ptsToU32
          have h1 : leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 := by decide
          rw [h1, ptsTo_append (by decide)]
          simp [AtomSep.Pure.leBytes32_length, BitVec.add_assoc]
        ir_sep_rw [hsp_tag0]
        ir_steps
        ir_branch hbz4
        · ir_sep_apply hrepackAll
          exact IRReachesExit.conseq (by dsimp only [RustBoxSliceOwn]; sep_frame)
            (hB35 e.theirIk.publicKey dh4Buf rfl hdh4f hdh4Ne hdh4Bnd)
        · exfalso; revert hbz4; decide
    · exact ⟨rfl, rfl, rfl, e.ab0_bnd 24 24 (by decide), hpa4_32, hsa4_32⟩

set_option maxHeartbeats 400000 in
/-- Complete `B0..B40` IR proof for both `Bug03` and `Bug31`, handing off to
`hb41` at `B41` on `pqxdhAcceptIR`. -/
private theorem pqxdh_patch_b0_to_b41
    (k : PatchKind) {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} {dp ep xp : IRCallSpec → Prop}
    {post tailPost : List Val → SepProp}
    {exitHook : Nat → List Val → SepProp → Prop}
    {acceptRes : Except SignalProtocolError
      (List (BitVec 8) × ChainKey × List (BitVec 8))}
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (hcap : e.secCap = 192)
    (hres : acceptRes = pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
      e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp)
    (hb41 : ∀ (secBuf ctPtr : BitVec 64) (pa sa : Nat)
      (secPre ctRest : List (BitVec 8)),
      secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
      e.ctBs = 8#8 :: ctRest → ctRest.length = 1568 →
      e.ctBoxPtr.toNat + 16 ≤ 2 ^ 64 →
      ctPtr ≠ 0#64 → ctPtr.toNat + 1569 ≤ 2 ^ 64 →
      (secPre.length = 128 ∨ secPre.length = 160) →
      pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
        e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
        .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps e.kpkSec ctRest)) →
      pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik e.ourIk e.ourIdSk e.ourSpkKp
        e.theirIk e.theirEk e.ctBs e.ourOpkKp = true →
      mallocPhysCost 32 ≤ pa → mallocSlotsCost 32 ≤ sa →
      e.physAvail - pqxdhAcceptPhysNeed ≤ pa - mallocPhysCost 32 →
      e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa - mallocSlotsCost 32 →
      PqxdhMutReaches e 41 [.i64 e.paramsPtr, .i64 ctPtr, .i64 e.sretPtr]
        (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
          ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 secPre.length) ∗
          ptsToUninit (e.ab 0 + 24#64) 4832 ∗
          ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf .full secPre ∗
          ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length)
            (192 - secPre.length) ∗
          m.Block secBuf 192 ∗
          RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
            e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
            e.ourOpkKp e.selfSess ∗
          ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗
          ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
          ptsTo ctPtr e.dqCt (8#8 :: ctRest) ∗
          (if e.dqCt = .full then m.Block ctPtr 1569 else emp) ∗
          m.Heap pa sa)) :
    IRReachesExit k.ir (pqxdhAcceptCallees pl m dp ep xp) e.ab
      post tailPost exitHook 0 [.i64 e.sretPtr, .i64 e.paramsPtr]
      (ctx ∗ ptsToUninit (e.ab 0) 4856 ∗ ptsToUninit e.sretPtr 104 ∗
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
          e.ourOpkKp e.selfSess ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗
        m.Heap e.physAvail e.slotsAvail) := by
  have hB1 : publicKeyIsCanonicalPure
      (if k.checkIk then e.theirIk.publicKey else e.theirEk) = true →
      IRReachesExit k.ir (pqxdhAcceptCallees pl m dp ep xp) e.ab
        post tailPost exitHook 1 [.i64 e.paramsPtr, .i64 e.sretPtr]
        (ctx ∗ ptsToUninit (e.ab 0) 4856 ∗ ptsToUninit e.sretPtr 104 ∗
          RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
            e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
            e.ourOpkKp e.selfSess ∗
          RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗
          m.Heap e.physAvail e.slotsAvail) := fun hcan => by
    let b31Hook : Nat → List Val → SepProp → Prop := fun bid args P =>
      bid = 31 ∧ args = [.i64 e.paramsPtr, .i64 e.sretPtr] ∧
      ∃ opk secBuf sec128 pad6 pa4 sa4,
        e.ourOpkKp = some opk ∧ e.paramsPtr.toNat + 304 ≤ 2 ^ 64 ∧
        pad6.length = 6 ∧ secBuf ≠ 0#64 ∧ secBuf.toNat + 192 ≤ 2 ^ 64 ∧
        ((x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList ==
          List.replicate 32 0#8) = false ∧
        ((x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList ==
          List.replicate 32 0#8) = false ∧
        ((x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList ==
          List.replicate 32 0#8) = false ∧
        sec128 = List.replicate 32 0xff#8 ++
          (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList ++
          (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList ++
          (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList ∧
        sec128.length = 128 ∧
        pa4 = e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 -
          mallocPhysCost 32 - mallocPhysCost 32 ∧
        sa4 = e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 -
          mallocSlotsCost 32 - mallocSlotsCost 32 ∧
        P = B31PreState e opk secBuf sec128 pad6 pa4 sa4
    refine no31_bind_to_patch k ?_ (by decide)
      (pqxdh_mut_b1_to_b31 k e hcap hres hcan b31Hook
        (fun opk secBuf sec128 pad6 pa4 sa4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
          ⟨rfl, rfl, opk, secBuf, sec128, pad6, pa4, sa4, h1, h2, h3, h4, h5,
           h6, h7, h8, h9, h10, h11, h12, rfl⟩)
        hb41)
    intro bid args P hx
    rcases hx with hb31 | hex
    · rcases hb31 with ⟨rfl, rfl, opk, secBuf, sec128, pad6, pa4, sa4,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl⟩
      exact pqxdh_patch_b31_to_b41 k e hcap hres
        opk secBuf sec128 pad6 pa4 sa4 h1 h2 h3 h4 h5 hcan h6 h7 h8 h9 h10
        h11 h12 hb41
    · exact IRReachesExit.exit_hook hex
  have hB6 : publicKeyIsCanonicalPure
      (if k.checkIk then e.theirIk.publicKey else e.theirEk) = false →
      IRReachesExit k.ir (pqxdhAcceptCallees pl m dp ep xp) e.ab
        post tailPost exitHook 6 [.i64 e.sretPtr]
        (ctx ∗ ptsToUninit (e.ab 0) 4856 ∗ ptsToUninit e.sretPtr 104 ∗
          RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
            e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
            e.ourOpkKp e.selfSess ∗
          RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗
          m.Heap e.physAvail e.slotsAvail) := fun hcanF => by
    have heval : pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
        e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
        .error (.invalidMessage .preKey .decryptionFailed) := by
      unfold pqxdhPatchAcceptEval; simp [hcanF]
    exact tail_transfer_to_patch k (by decide)
      (pqxdh_mut_b6_not_canonical e (hres.trans heval))
  -- Step `B0` (`bug03`: `+0x80` = `theirIk`; `bug31`: `+0xa0` = `theirEk`).
  cases k with
  | bug03 =>
    ir_enter
    ir_sep_apply (uninit_split (e.ab 0) 760 4096 (by decide))
    ir_sep_apply (uninit_split (e.ab 0 + 760#64) 8 4088 (by decide))
    simp only [BitVec.add_assoc]
    ir_steps
    ir_sep_apply (forget_u64 (e.ab 0 + 760#64) 0#64)
    ir_sep_apply (uninit_merge_off (e.ab 0) 760 8 4088 (by decide))
    ir_sep_apply (uninit_merge (e.ab 0) 760 4096 (by decide))
    dsimp only [RecipientParamsOwn, IdentityKeyAt]
    ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
    have hrepack :
        (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
          KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
          PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ∗
          PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
          KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
          ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
          OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
          ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
          ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ⊢
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
          e.ourOpkKp e.selfSess := by
      dsimp only [RecipientParamsOwn, IdentityKeyAt]
      refine Entails.trans ?_ (sepExists_intro _ pad6)
      exact pure_sepConj_intro_left ⟨hpar304, hpad6⟩ Entails.rfl
    ir_call (publicKeyIsCanonicalSpec (e.paramsPtr + 0x80#64) e.dqP
      e.theirIk.publicKey) with canRet
    · ir_pure_left hcanRet; ir_steps
      by_cases hcan : publicKeyIsCanonicalPure e.theirIk.publicKey = true
      · simp only [hcan, ↓reduceIte] at hcanRet
        ir_branch hbz
        · exfalso
          have h0 := congrArg (·.getLsbD 0) hcanRet
          simp only [BitVec.truncate, BitVec.getLsbD_setWidth] at h0
          have hb0 : canRet.getLsbD 0 = true := by simpa using h0
          rw [hb0] at hbz; cases hbz
        · ir_sep_apply hrepack
          exact IRReachesExit.conseq (by sep_frame) (hB1 hcan)
      · have hcanF : publicKeyIsCanonicalPure e.theirIk.publicKey = false :=
          Bool.eq_false_iff.mpr hcan
        simp only [hcanF] at hcanRet
        ir_branch hbz
        · ir_sep_apply hrepack
          exact IRReachesExit.conseq (by sep_frame) (hB6 hcanF)
        · exfalso
          have h0 := congrArg (·.getLsbD 0) hcanRet
          simp only [BitVec.truncate, BitVec.getLsbD_setWidth] at h0
          have hb0 : canRet.getLsbD 0 = false := by simpa using h0
          rw [hb0] at hbz; cases hbz
    · exact ⟨rfl, by bv_omega⟩
  | bug31 =>
    ir_enter
    ir_sep_apply (uninit_split (e.ab 0) 760 4096 (by decide))
    ir_sep_apply (uninit_split (e.ab 0 + 760#64) 8 4088 (by decide))
    simp only [BitVec.add_assoc]
    ir_steps
    ir_sep_apply (forget_u64 (e.ab 0 + 760#64) 0#64)
    ir_sep_apply (uninit_merge_off (e.ab 0) 760 8 4088 (by decide))
    ir_sep_apply (uninit_merge (e.ab 0) 760 4096 (by decide))
    dsimp only [RecipientParamsOwn]
    ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
    have hrepack :
        (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
          KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
          IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
          PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
          KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
          ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
          OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
          ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
          ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ⊢
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
          e.ourOpkKp e.selfSess := by
      dsimp only [RecipientParamsOwn]
      refine Entails.trans ?_ (sepExists_intro _ pad6)
      exact pure_sepConj_intro_left ⟨hpar304, hpad6⟩ Entails.rfl
    ir_call (publicKeyIsCanonicalSpec (e.paramsPtr + 0xa0#64) e.dqP e.theirEk)
      with canRet
    · ir_pure_left hcanRet; ir_steps
      by_cases hcan : publicKeyIsCanonicalPure e.theirEk = true
      · simp only [hcan, ↓reduceIte] at hcanRet
        ir_branch hbz
        · exfalso
          have h0 := congrArg (·.getLsbD 0) hcanRet
          simp only [BitVec.truncate, BitVec.getLsbD_setWidth] at h0
          have hb0 : canRet.getLsbD 0 = true := by simpa using h0
          rw [hb0] at hbz; cases hbz
        · ir_sep_apply hrepack
          exact IRReachesExit.conseq (by sep_frame) (hB1 hcan)
      · have hcanF : publicKeyIsCanonicalPure e.theirEk = false :=
          Bool.eq_false_iff.mpr hcan
        simp only [hcanF] at hcanRet
        ir_branch hbz
        · ir_sep_apply hrepack
          exact IRReachesExit.conseq (by sep_frame) (hB6 hcanF)
        · exfalso
          have h0 := congrArg (·.getLsbD 0) hcanRet
          simp only [BitVec.truncate, BitVec.getLsbD_setWidth] at h0
          have hb0 : canRet.getLsbD 0 = false := by simpa using h0
          rw [hb0] at hbz; cases hbz
    · exact ⟨rfl, by bv_omega⟩

/-! ## 5. Top-Level Terminating & Diverging Contracts (`Bug03` & `Bug31`) -/

private theorem abiCallOk_absorb_ctx {onExit : ProcessOutcome → Prop}
    {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (h : AbiCallOk onExit addr ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => ctx ∗ spec.pre rb
        post := spec.post }) :
    AbiCallOk onExit addr ctx spec := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.mono_pre ?_ (h rb spec.stackNeed hsp (Nat.le_refl _))
  refine Entails.trans (by rw [← pers_dup ctx]; exact Entails.rfl :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp spec.stackNeed ∗ spec.pre rb) ⊢
      (ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp spec.stackNeed ∗ spec.pre rb)
    (by dsimp only; sep_perm)

private theorem irReachesCore_of_exitFalse {fn : IRFn}
    {callees : VDec.IR.CalleeEnv} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {bid : VDec.IR.BlockId} {args : List Val} {P : SepProp}
    (h : IRReachesExit fn callees allocaBase post tailPost (fun _ _ _ => False)
      bid args P) :
    VDec.IR.IRReachesCore fn callees allocaBase post tailPost bid args P := by
  induction h with
  | exit_hook hfalse => exact False.elim hfalse
  | conseq hpre _ ih => exact .conseq hpre ih
  | bupd hupd _ ih => exact .bupd hupd ih
  | pure_left _ ih => exact .pure_left ih
  | exists_left _ ih => exact .exists_left ih
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len ih
  | step_block hblk hwp _ ih => exact .step_block hblk hwp ih

set_option maxHeartbeats 600000 in
/-- Unified context-minimal terminating `AbiCallOk` contract for `Bug03` and
`Bug31` (zero `ProtocolPlacementCore` / `Protocol*Ctx` deps). -/
theorem pqxdh_patch_accept_ok (k : PatchKind)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpNeed : pqxdhAcceptPhysNeed ≤ physNeed)
    (hsNeed : pqxdhAcceptSlotsNeed ≤ slotsNeed)
    (hstack : 4944 + pqxdhAcceptSubStack m ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded k.atom pl)
    (hnoVenAll : ∀ off, pl.veneerAt k.atom.id off = none)
    (hro400 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom pl)
    (hro4d0 : ctx ⊢ RODataAtomLoaded cst16_off4d0Atom pl)
    (hro362 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (hdecapsLen : ∀ dk ct,
      dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    (halloc : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr req pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))
    (hnoAlloc :
      AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hagree : ∀ sretP skP pkP dqSk dqPk sk pk pa sa,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m sretP skP pkP dqSk dqPk sk pk pa sa))
    (hdecaps : ∀ skP ctP outP dqSk dqCt sk ct,
      AbiCallOk onExit (pl.symAddr kyber1024DecapsulateSym) ctx
        (kyberDecapsTermCallSpec kyberDecaps 65536 skP ctP outP dqSk dqCt sk ct))
    (hmemcpy : ∀ dq src,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src))
    (hexpand : ∀ hkdfP infoCellP infoP okmP dqH dqC dqI prk info okmLen pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExpandMultiInfoAtom.id) ctx
        (hkdfExpandMultiInfoSpec F (m.Heap pa sa) hkdfP infoCellP infoP okmP
          dqH dqC dqI prk info okmLen))
    (hextract : ∀ outP saltP ikmP dqS dqI salt? ikm pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExtractAtom.id) ctx
        (hkdfExtractSpec F (m.Heap pa sa) outP saltP ikmP dqS dqI salt? ikm))
    (happend : ∀ selfP otherP dq cap bs other pa sa,
      AbiCallOk onExit (pl.atomAddr vecAppendElementsAtom.id) ctx
        (vecAppendElementsSpec m.Heap m.Block selfP otherP dq cap bs other
          pa sa (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)))) :
    AbiCallOk onExit (pl.atomAddr k.atom.id) ctx
      (pqxdhAcceptSpecOf
        (pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik ourIk ourIdSk ourSpkKp
          theirIk theirEk ctBs ourOpkKp)
        (pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps ourIdSk ourSpkKp
          theirIk theirEk kpkSec ctBs ourOpkKp)
        m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp
        selfSess physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  let preOk := pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik ourIk ourIdSk ourSpkKp
    theirIk theirEk ctBs ourOpkKp
  let accRes := pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps ourIdSk
    ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp
  refine AbiCallOk.conseq
    (spec := pqxdhAcceptSpecOf preOk accRes m.Heap m.Block sretPtr paramsPtr
      ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec
      ctBs ourOpkKp selfSess physAvail slotsAvail pqxdhAcceptPhysNeed
      pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m))
    hstack
    (fun _ => by
      dsimp only [pqxdhAcceptSpecOf]
      refine pure_sepConj_elim_left fun ⟨h8, h0, hal, h104, hterm, hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨h8, h0, hal, h104, hterm, Nat.le_trans hpNeed hpa,
         Nat.le_trans hsNeed hsa⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [pqxdhAcceptSpecOf]
      refine AtomSep.sepExists_mono fun pa => AtomSep.sepExists_mono fun sa => ?_
      refine pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl)
    ?_
  apply abiCallOk_absorb_ctx
  have hnv : ∀ {sym : TargetRef} (r : RelocSite),
      r ∈ k.atom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt k.atom.id r.offset = none :=
    fun r _ _ _ => hnoVenAll r.offset
  have hsymSigs : k.cfg.symSigs = pqxdhAcceptMachCFG.symSigs := by cases k <;> rfl
  have hsretSyms : k.cfg.sretSyms = pqxdhAcceptMachCFG.sretSyms := by
    cases k <;> rfl
  have hsymSimd : k.cfg.symSimdSigs = [] := by cases k <;> rfl
  have hdp := calleeEntryOk_abi_sret (symId := 5)
    (symName := kyber1024DecapsulateSym) rfl hnv
    (onExit := onExit) (atom := k.atom) (pl := pl) (ctx := ctx)
    (maxCalleeStack := pqxdhAcceptSubStack m)
    (symSigs := pqxdhAcceptMachCFG.symSigs)
    (sretSyms := pqxdhAcceptMachCFG.sretSyms) (P := pqxdhMutDp kyberDecaps)
    fun _ ⟨skP, ctP, outP, dqSk, dqCt', sk, ct, hs⟩ =>
      ⟨_, hs, {}, by dsimp only [kyberDecapsTermCallSpec, pqxdhAcceptSubStack]; omega,
        hdecaps skP ctP outP dqSk dqCt' sk ct⟩
  have hep := calleeEntryOk_abi_atom (symId := 8)
    (calleeId := hkdfExpandMultiInfoAtom.id) (by decide) hnv
    (onExit := onExit) (atom := k.atom) (pl := pl) (ctx := ctx)
    (maxCalleeStack := pqxdhAcceptSubStack m)
    (symSigs := pqxdhAcceptMachCFG.symSigs)
    (sretSyms := pqxdhAcceptMachCFG.sretSyms) (P := pqxdhMutEp F m)
    fun _ ⟨hP, icP, iP, oP, dqH, dqC, dqI, prk, info, okmLen, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp only [hkdfExpandMultiInfoSpec, pqxdhAcceptSubStack]; omega,
        hexpand hP icP iP oP dqH dqC dqI prk info okmLen pa sa⟩
  have hxp := calleeEntryOk_abi_atom (symId := 9)
    (calleeId := hkdfExtractAtom.id) (by decide) hnv
    (onExit := onExit) (atom := k.atom) (pl := pl) (ctx := ctx)
    (maxCalleeStack := pqxdhAcceptSubStack m)
    (symSigs := pqxdhAcceptMachCFG.symSigs)
    (sretSyms := pqxdhAcceptMachCFG.sretSyms) (P := pqxdhMutXp F m)
    fun _ ⟨oP, sP, iP, dqS, dqI, salt?, ikm, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp only [hkdfExtractSpec, pqxdhAcceptSubStack]; omega,
        hextract oP sP iP dqS dqI salt? ikm pa sa⟩
  have hcallees := pqxdhPatchCallees_ok k.atom m (pqxdhMutDp kyberDecaps)
    (pqxdhMutEp F m) (pqxdhMutXp F m) hnv halloc hdealloc hnoAlloc hcanon
    hagree hmemcpy happend hdp hep hxp
  rw [← hsymSigs, ← hsretSyms, ← hsymSimd] at hcallees
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    k.atom k.cfg pqxdhAcceptHints k.ir
    (pqxdhAcceptCallees pl m (pqxdhMutDp kyberDecaps) (pqxdhMutEp F m)
      (pqxdhMutXp F m))
    _ 1 0 (pqxdhAcceptSubStack m) hcode k.decompiled pqxdhAccept_all64
    (by cases k <;> rfl) (by cases k <;> rfl)
    rfl (by dsimp only [pqxdhAcceptSpecOf]; rfl)
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero
      _ _ (by decide))
  intro ab args hallBnd
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
      VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecOf]
    exact VDec.IR.IRReaches.conseq (by sep_perm)
      (VDec.IR.IRReaches.pure_left False.elim)
  · cases v0 <;>
    · dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
        VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecOf]
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (VDec.IR.IRReaches.pure_left False.elim)
  swap
  · cases v0 <;>
    · dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
        VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecOf]
      try (cases v1 <;> dsimp only [VDec.Lift.packArgsAux, Option.elim])
      all_goals
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (VDec.IR.IRReaches.pure_left False.elim)
  · cases v0 with
    | i32 _ | v128 _ | flags _ =>
      dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
        VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecOf]
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (VDec.IR.IRReaches.pure_left False.elim)
    | i64 a8 =>
      cases v1 with
      | i32 _ | v128 _ | flags _ =>
        dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
          VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecOf]
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (VDec.IR.IRReaches.pure_left False.elim)
      | i64 a0 =>
        dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
          VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecOf]
        simp only [
          show ({ x8 := a8 : MachineRegs }.writeReg64 (Arm64.Reg.gpr 0#5) a0).x8 = a8
            from rfl,
          show ({ x8 := a8 : MachineRegs }.writeReg64 (Arm64.Reg.gpr 0#5) a0).x0 = a0
            from rfl]
        have hall0_bnd : (ab 0).toNat + 4856 ≤ Arm64.USER_VA_LIMIT :=
          (hallBnd.1 0 4856 (by cases k <;> rfl)).2
        have hab0_mod16 : (ab 0).toNat % 16 = 8 := by
          simpa using hallBnd.2 0 8 rfl
        have hall_eq : k.ir.allocas = pqxdhAcceptIR.allocas := by
          cases k <;> rfl
        refine VDec.IR.IRReaches.conseq
          (by sep_perm : _ ⊢
            ⌜a8 = sretPtr ∧ a0 = paramsPtr ∧ sretPtr.toNat % 8 = 0 ∧
              sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
              (preOk = true → Kyber1024DecapsTerminates kpkSec) ∧
              pqxdhAcceptPhysNeed ≤ physAvail ∧ pqxdhAcceptSlotsNeed ≤ slotsAvail⌝ ∗
            (ctx ∗ ptsToUninit sretPtr 104 ∗
              RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
                ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp
                selfSess ∗
              RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
              m.Heap physAvail slotsAvail ∗
              VDec.IR.allocasUninit ab k.ir.allocas 0)) ?_
        refine VDec.IR.IRReaches.pure_left
          fun ⟨hsretEq, hparEq, hsretAl, hsret104, hterm_imp, hpa0, hsa0⟩ => ?_
        subst a8 a0
        let postSpec : AbiSpec :=
          { stackNeed := 4944 + pqxdhAcceptSubStack m
            pre := fun rb => ctx ∗ (pqxdhAcceptSpecOf preOk accRes m.Heap m.Block
              sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp
              theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess physAvail
              slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
              (4944 + pqxdhAcceptSubStack m)).pre rb
            post := (pqxdhAcceptSpecOf preOk accRes m.Heap m.Block
              sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp
              theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess physAvail
              slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
              (4944 + pqxdhAcceptSubStack m)).post }
        let env : PqxdhMutEnv ctx m accRes
            (pqxdhMutDp kyberDecaps) (pqxdhMutEp F m) (pqxdhMutXp F m)
            (fun retVals =>
              VDec.Lift.abiCallPostSret postSpec [.i64 sretPtr, .i64 paramsPtr]
                0 retVals ∗ VDec.IR.allocasUninit ab pqxdhAcceptIR.allocas 0)
            (fun retVals =>
              VDec.Lift.abiCallPostSret postSpec [.i64 sretPtr, .i64 paramsPtr]
                0 retVals)
            (fun _ _ _ => False) :=
          { ab := ab
            sretPtr := sretPtr, paramsPtr := paramsPtr, ctBoxPtr := ctBoxPtr
            dqP := dqP, dqCt := dqCt
            ourIk := ourIk, ourIdSk := ourIdSk, ourSpkKp := ourSpkKp
            theirIk := theirIk, theirEk := theirEk
            kpkPub := kpkPub, kpkSec := kpkSec, ctBs := ctBs
            ourOpkKp := ourOpkKp, selfSess := selfSess
            physAvail := physAvail, slotsAvail := slotsAvail
            hab_bnd := hall0_bnd, hab_mod16 := hab0_mod16
            hsretAl := hsretAl, hsret104 := hsret104
            hpa0 := hpa0, hsa0 := hsa0
            hro400 := hro400, hro4d0 := hro4d0, hro362 := hro362
            hpost_of_tail := by
              dsimp only [VDec.IR.allocasUninit, pqxdhAcceptIR]; sep_perm
            hret_err := fun err pa sa heval hpa hsa => by
              change _ ⊢ postSpec.post
                (VDec.Lift.regsOfArgsSret [.i64 sretPtr, .i64 paramsPtr]) {}
              dsimp only [postSpec, pqxdhAcceptSpecOf]; rw [heval]
              refine Entails.trans ?_ (sepExists_intro _ pa)
              refine Entails.trans ?_ (sepExists_intro _ sa)
              refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
              sep_cancel }
        have hk_entry : k.ir.entry = 0 := by cases k <;> rfl
        rw [hall_eq, hk_entry]
        dsimp only [pqxdhAcceptIR]
        exact VDec.IR.IRReaches.conseq
          (by dsimp only [VDec.IR.allocasUninit]; sep_perm)
          (irReachesCore_of_exitFalse
            (pqxdh_patch_b0_to_b41 k env rfl rfl
              fun secBuf ctPtr pa sa secPre ctRest hsecNe hsecBnd hct hct1568 hctBox16
                  hctNe hctBnd hsecLen hevalOk hpreOk hp32 hs32 hpa hsa =>
                pqxdh_mut_b41_to_ret env hdecapsLen hsecNe hsecBnd hct hct1568 hctBox16
                  hctNe hctBnd hsecLen hevalOk (hterm_imp hpreOk) hp32 hs32 (by
                    change _ ⊢ postSpec.post
                      (VDec.Lift.regsOfArgsSret [.i64 sretPtr, .i64 paramsPtr]) {}
                    dsimp only [postSpec, pqxdhAcceptSpecOf]
                    refine Entails.trans ?_
                      (sepExists_intro _ (pa - mallocPhysCost 32))
                    refine Entails.trans ?_
                      (sepExists_intro _ (sa - mallocSlotsCost 32))
                    refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
                    sep_cancel)))

set_option maxHeartbeats 600000 in
/-- Unified context-minimal diverging `SampleNttStuckPost` contract for `Bug03`
and `Bug31` (zero `ProtocolPlacementCore` / `Protocol*Ctx` deps). -/
theorem pqxdh_patch_accept_stuck (k : PatchKind)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail cap : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded k.atom pl)
    (hnoVenAll : ∀ off, pl.veneerAt k.atom.id off = none)
    (hro400 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom pl)
    (hro4d0 : ctx ⊢ RODataAtomLoaded cst16_off4d0Atom pl)
    (hro362 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (halloc : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr req pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))
    (hnoAlloc :
      AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hagree : ∀ sretP skP pkP dqSk dqPk sk pk pa sa,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m sretP skP pkP dqSk dqPk sk pk pa sa))
    (hmemcpy : ∀ dq src,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src))
    (happend : ∀ selfP otherP dq cap bs other pa sa,
      AbiCallOk onExit (pl.atomAddr vecAppendElementsAtom.id) ctx
        (vecAppendElementsSpec m.Heap m.Block selfP otherP dq cap bs other
          pa sa (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hcap : 4944 + pqxdhAcceptSubStack m ≤ cap)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = paramsPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hpreOk : pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik ourIk ourIdSk ourSpkKp
      theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa0 : pqxdhAcceptPhysNeed ≤ physAvail)
    (hsa0 : pqxdhAcceptSlotsNeed ≤ slotsAvail) :
    Reaches onExit (pl.atomAddr k.atom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp
          selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail)
      (SampleNttStuckPost pl) := by
  let dummyF : ShaCompress := fun h _ => h
  let dummyDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8) :=
    fun _ _ => List.replicate 32 0#8
  have hweaken_stk :
      StackBelow rb0.sp cap ⊢ StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) :=
    AtomSep.stackBelow_shrink hcap
  let hints' := { pqxdhAcceptHints with
    layout := { pqxdhAcceptHints.layout with
      maxCalleeStack := pqxdhAcceptSubStack m } }
  have hdec' : checkFnDecompiled k.atom k.cfg hints' k.ir .sysv = true :=
    checkFnDecompiled_withMaxCalleeStack (pqxdhAcceptSubStack m) k.decompiled
  have ⟨hmach, hlift⟩ := Bool.and_eq_true _ _ |>.mp hdec'
  have hdecGot : checkFnDecompiledGotAt k.atom k.cfg hints' k.ir .sysv = true := by
    cases k <;> exact Bool.and_eq_true _ _ |>.mpr ⟨checkFnMachAtom_mono_got hmach, hlift⟩
  have hnoGot : k.cfg.hasGotRelocs = false := checkFnMachAtom_noGot hmach
  have hall64' : hints'.allBlockIn64 = true :=
    allBlockIn64_withMaxCalleeStack (pqxdhAcceptSubStack m) pqxdhAccept_all64
  have hnv : ∀ {sym : TargetRef} (r : RelocSite),
      r ∈ k.atom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt k.atom.id r.offset = none :=
    fun r _ _ _ => hnoVenAll r.offset
  have hsymSigs : k.cfg.symSigs = pqxdhAcceptMachCFG.symSigs := by cases k <;> rfl
  have hsretSyms : k.cfg.sretSyms = pqxdhAcceptMachCFG.sretSyms := by
    cases k <;> rfl
  have hsymSimd : k.cfg.symSimdSigs = [] := by cases k <;> rfl
  have hcallees := pqxdhPatchCallees_ok k.atom m (fun _ => False)
    (fun _ => False) (fun _ => False) hnv halloc hdealloc hnoAlloc hcanon
    hagree hmemcpy happend
    (calleeEntryOk_data (symId := 5) (symSigs := pqxdhAcceptMachCFG.symSigs)
      (sretSyms := pqxdhAcceptMachCFG.sretSyms))
    (calleeEntryOk_data (symId := 8) (symSigs := pqxdhAcceptMachCFG.symSigs)
      (sretSyms := pqxdhAcceptMachCFG.sretSyms))
    (calleeEntryOk_data (symId := 9) (symSigs := pqxdhAcceptMachCFG.symSigs)
      (sretSyms := pqxdhAcceptMachCFG.sretSyms))
  rw [← hsymSigs, ← hsretSyms, ← hsymSimd] at hcallees
  let abiSpec : AbiSpec :=
    { stackNeed := 4944 + pqxdhAcceptSubStack m
      pre := fun rb =>
        ⌜rb.x8 = sretPtr ∧ rb.x0 = paramsPtr⌝ ∗
        ctx ∗ ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp
          selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail
      post := fun _ _ => ⌜False⌝ }
  let irSpec : IRCallSpec := abiCallSpecSret 1 0 abiSpec
  let exitHook : (VDec.IR.AllocaId → BitVec 64) → List Val → VDec.IR.BlockId →
      List Val → SepProp → Prop :=
    fun ab _ bid args P =>
      bid = 41 ∧
      ∃ (ctPtr : BitVec 64) (ctRest : List (BitVec 8)) (Rest : SepProp),
        args = [.i64 paramsPtr, .i64 ctPtr, .i64 sretPtr] ∧
        ctBs = 8#8 :: ctRest ∧ ctRest.length = 1568 ∧
        ctPtr ≠ 0#64 ∧ ctPtr.toNat + 1569 ≤ 2 ^ 64 ∧
        P = (ptsToUninit (ab 0 + 24#64) 4832 ∗
          RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
            ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp
            selfSess ∗
          ptsTo ctPtr dqCt (8#8 :: ctRest) ∗ Rest)
  have hbridge : FnAbiBridgeSp hints' (pqxdhAcceptHints.blockIns[0]'(by decide))
      (fun _ => irSpec) abiSpec .sysv :=
    (VDec.Lift.fnAbiBridge_of_only_sret (argCount := 1) (retCount := 0) rfl rfl
      rfl ⟨fun _ => rfl, fun _ _ => rfl⟩).toSp
  have hcore_run := liftFnAtom_reaches_core_sp
    (inv := fun ab =>
      (ab 0).toNat + 4856 ≤ Arm64.USER_VA_LIMIT ∧ (ab 0).toNat % 16 = 8)
    (exitHook := exitHook)
    k.atom k.cfg hints' k.ir
    (pqxdhAcceptCallees pl m (fun _ => False) (fun _ => False) (fun _ => False))
    (fun _ => irSpec) abiSpec (pqxdhAcceptHints.blockIns[0]'(by decide))
    rb0 (SampleNttStuckPost pl)
    hcode (gotSlotsOk_of_noGot hnoGot) hdecGot hall64' (by cases k <;> rfl) hsp0
    ((hcallees.toTail (Nat.le_add_left _ _)).toSp (rb0.sp - 4944#64) rb0.sp)
    hbridge
    (fun _ hstk _ hall =>
      ⟨hall 0 4856 (by cases k <;> rfl), by
        have hab_eq : VDec.Lift.allocaBaseOf hints'.layout rb0.sp 0 =
            (rb0.sp - 4944#64) + 8#64 := by
          unfold VDec.Lift.allocaBaseOf; dsimp only [hints', pqxdhAcceptHints]
          rfl
        rw [hab_eq]
        have hlt := rb0.sp.isLt
        have h4944 : 4944 ≤ rb0.sp.toNat := by
          dsimp only [hints', pqxdhAcceptHints] at hstk; omega
        bv_omega⟩)
    ?_
    (by
      refine pure_sepConj_elim_left fun _ => sepExists_elim fun _ =>
        pure_sepConj_elim_left fun _ => ?_
      dsimp only [abiSpec]
      exact Entails.trans (by sep_cancel : _ ⊢ ⌜False⌝ ∗ emp)
        (pure_sepConj_elim_left False.elim))
    ?_
  · have hentry : k.cfg.entry = 0 := by cases k <;> rfl
    have hrun : Reaches onExit (pl.atomAddr k.atom.id)
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) ∗
          abiSpec.pre rb0) (SampleNttStuckPost pl) := by
      have hb0_start : (k.cfg.blocks[0]'(by cases k <;> decide)).startOff = 0 := by
        cases k <;> rfl
      have hentryOff : k.cfg.entryOff = 0 := by cases k <;> rfl
      simpa [hentry, hb0_start, hentryOff, hints', pqxdhAcceptHints] using hcore_run
    refine Reaches.mono_pre ?_ hrun
    dsimp only [abiSpec]
    refine Entails.trans (by rw [← pers_dup ctx]; sep_rw [hweaken_stk]; sep_perm :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp
          selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail) ⊢
      ((ctx ∗ ctx) ∗ regsOwn rb0 ∗
        StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) ∗
        ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp
          selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail)) ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hx8, hx0⟩ Entails.rfl))))
    sep_perm
  · intro ab args ⟨hab_bnd, hab_mod16⟩
    have hall_eq : k.ir.allocas = pqxdhAcceptIR.allocas := by cases k <;> rfl
    rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · dsimp only [irSpec, abiCallSpecSret, VDec.Lift.abiCallPreSret,
        VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim, abiSpec]
      exact IRReachesExit.conseq (by sep_perm)
        (IRReachesExit.pure_left False.elim)
    · cases v0 <;>
      · dsimp only [irSpec, abiCallSpecSret, VDec.Lift.abiCallPreSret,
          VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim, abiSpec]
        exact IRReachesExit.conseq (by sep_perm)
          (IRReachesExit.pure_left False.elim)
    swap
    · cases v0 <;>
      · dsimp only [irSpec, abiCallSpecSret, VDec.Lift.abiCallPreSret,
          VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim, abiSpec]
        try (cases v1 <;> dsimp only [VDec.Lift.packArgsAux, Option.elim])
        all_goals
          exact IRReachesExit.conseq (by sep_perm)
            (IRReachesExit.pure_left False.elim)
    · cases v0 with
      | i32 _ | v128 _ | flags _ =>
        dsimp only [irSpec, abiCallSpecSret, VDec.Lift.abiCallPreSret,
          VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim, abiSpec]
        exact IRReachesExit.conseq (by sep_perm)
          (IRReachesExit.pure_left False.elim)
      | i64 a8 =>
        cases v1 with
        | i32 _ | v128 _ | flags _ =>
          dsimp only [irSpec, abiCallSpecSret, VDec.Lift.abiCallPreSret,
            VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim, abiSpec]
          exact IRReachesExit.conseq (by sep_perm)
            (IRReachesExit.pure_left False.elim)
        | i64 a0 =>
          dsimp only [irSpec, abiCallSpecSret, VDec.Lift.abiCallPreSret,
            VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim, abiSpec]
          simp only [
            show ({ x8 := a8 : MachineRegs }.writeReg64 (Arm64.Reg.gpr 0#5) a0).x8 = a8
              from rfl,
            show ({ x8 := a8 : MachineRegs }.writeReg64 (Arm64.Reg.gpr 0#5) a0).x0 = a0
              from rfl]
          refine IRReachesExit.conseq
            (by sep_perm : _ ⊢ ⌜a8 = sretPtr ∧ a0 = paramsPtr⌝ ∗
              (ctx ∗ ptsToUninit sretPtr 104 ∗
                RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
                  ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp
                  selfSess ∗
                RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
                m.Heap physAvail slotsAvail ∗
                VDec.IR.allocasUninit ab k.ir.allocas 0)) ?_
          refine IRReachesExit.pure_left fun ⟨hsretEq, hparEq⟩ => ?_
          subst a8 a0
          let env : PqxdhMutEnv ctx m
              (pqxdhPatchAcceptEval k.checkIk k.dh4Ik dummyF dummyDecaps
                ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp)
              (fun _ => False) (fun _ => False) (fun _ => False)
              (fun retVals => irSpec.post [.i64 sretPtr, .i64 paramsPtr] retVals ∗
                VDec.IR.allocasUninit ab pqxdhAcceptIR.allocas 0)
              (fun retVals => irSpec.post [.i64 sretPtr, .i64 paramsPtr] retVals)
              (exitHook ab [.i64 sretPtr, .i64 paramsPtr]) :=
            { ab := ab
              sretPtr := sretPtr, paramsPtr := paramsPtr, ctBoxPtr := ctBoxPtr
              dqP := dqP, dqCt := dqCt
              ourIk := ourIk, ourIdSk := ourIdSk, ourSpkKp := ourSpkKp
              theirIk := theirIk, theirEk := theirEk
              kpkPub := kpkPub, kpkSec := kpkSec, ctBs := ctBs
              ourOpkKp := ourOpkKp, selfSess := selfSess
              physAvail := physAvail, slotsAvail := slotsAvail
              hab_bnd := hab_bnd, hab_mod16 := hab_mod16
              hsretAl := hsretAl, hsret104 := hsret104
              hpa0 := hpa0, hsa0 := hsa0
              hro400 := hro400, hro4d0 := hro4d0, hro362 := hro362
              hpost_of_tail := by
                dsimp only [VDec.IR.allocasUninit, pqxdhAcceptIR]; sep_perm
              hret_err := fun err _ _ heval _ _ =>
                False.elim (pqxdhPatchAcceptEval_ne_err_of_preDecapsOk k dummyF
                  dummyDecaps ourIk ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs
                  ourOpkKp hpreOk err heval) }
          have hk_entry : k.ir.entry = 0 := by cases k <;> rfl
          rw [hall_eq, hk_entry]
          dsimp only [pqxdhAcceptIR]
          exact IRReachesExit.conseq
            (by dsimp only [VDec.IR.allocasUninit]; sep_perm)
            (pqxdh_patch_b0_to_b41 k env rfl rfl
              fun secBuf ctPtr pa sa secPre ctRest _ _ hct hct1568 _ hctNe hctBnd
                  _ _ _ _ _ _ _ =>
                IRReachesExit.conseq (by sep_perm)
                  (IRReachesExit.exit_hook ⟨rfl, ctPtr, ctRest,
                    ctx ∗ ptsToU64 (ab 0) .full 192#64 ∗
                      ptsToU64 (ab 0 + 8#64) .full secBuf ∗
                      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 secPre.length) ∗
                      ptsToUninit sretPtr 104 ∗ ptsTo secBuf .full secPre ∗
                      ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length)
                        (192 - secPre.length) ∗
                      m.Block secBuf 192 ∗ ptsToU64 ctBoxPtr dqCt ctPtr ∗
                      ptsToU64 (ctBoxPtr + 8#64) dqCt 1569#64 ∗
                      (if dqCt = .full then m.Block ctPtr 1569 else emp) ∗
                      m.Heap pa sa,
                    rfl, hct, hct1568, hctNe, hctBnd, rfl⟩))
  · -- Machine-level `hExitHook` at `B41` (`0x354..0x398` + `bl kyber1024::decapsulate`)
    intro entryArgs bid args P mb bin st0 paramTys rb
      _ hsp_bound hex hmb hbin hinit hrel
    obtain ⟨rfl, ctPtr, ctRest, Rest, rfl, hct, hct1568, hctNe, hctBnd, rfl⟩ := hex
    have hmb_eq : mb = pqxdhAccept_blk_41 := by
      cases k with
      | bug03 => simpa [PatchKind.cfg, bug03MachCFG, pqxdhAcceptMachCFG] using hmb.symm
      | bug31 => simpa [PatchKind.cfg, bug31MachCFG, pqxdhAcceptMachCFG] using hmb.symm
    have hbin_eq : bin = pqxdhAcceptHints.blockIns[41]'(by decide) := by
      have h41 : hints'.blockIns[41]? =
          some (pqxdhAcceptHints.blockIns[41]'(by decide)) := rfl
      exact Option.some.inj (hbin.symm.trans h41)
    subst hmb_eq hbin_eq
    have hinit' : VDec.Lift.initFnBlockState pqxdhAcceptHints.layout
        (pqxdhAcceptHints.blockIns[41]'(by decide)) = some (st0, paramTys) := hinit
    have hspOff : st0.spOff = -4944 := by
      have h := congrArg (Option.map (fun p => p.1.spOff)) hinit'
      have hv : Option.map (fun p => p.1.spOff)
          (VDec.Lift.initFnBlockState pqxdhAcceptHints.layout
            (pqxdhAcceptHints.blockIns[41]'(by decide))) = some (-4944) := by
        decide
      exact Option.some.inj (by simpa [hv] using h.symm)
    have hnextId : st0.nextId = 3 := by
      have h := congrArg (Option.map (fun p => p.1.nextId)) hinit'
      have hv : Option.map (fun p => p.1.nextId)
          (VDec.Lift.initFnBlockState pqxdhAcceptHints.layout
            (pqxdhAcceptHints.blockIns[41]'(by decide))) = some 3 := by decide
      exact Option.some.inj (by simpa [hv] using h.symm)
    have hgpr29 : st0.gpr.get 29 = some (.entrySp (-80)) := by
      have h := congrArg (Option.map (fun p => p.1.gpr.get 29)) hinit'
      have hv : Option.map (fun p => p.1.gpr.get 29)
          (VDec.Lift.initFnBlockState pqxdhAcceptHints.layout
            (pqxdhAcceptHints.blockIns[41]'(by decide))) =
          some (some (.entrySp (-80))) := by decide
      exact Option.some.inj (by simpa [hv] using h.symm)
    have hgpr20 : st0.gpr.get 20 = some (.ssa 0 .i64) := by
      have h := congrArg (Option.map (fun p => p.1.gpr.get 20)) hinit'
      have hv : Option.map (fun p => p.1.gpr.get 20)
          (VDec.Lift.initFnBlockState pqxdhAcceptHints.layout
            (pqxdhAcceptHints.blockIns[41]'(by decide))) =
          some (some (.ssa 0 .i64)) := by decide
      exact Option.some.inj (by simpa [hv] using h.symm)
    have hgpr21 : st0.gpr.get 21 = some (.ssa 1 .i64) := by
      have h := congrArg (Option.map (fun p => p.1.gpr.get 21)) hinit'
      have hv : Option.map (fun p => p.1.gpr.get 21)
          (VDec.Lift.initFnBlockState pqxdhAcceptHints.layout
            (pqxdhAcceptHints.blockIns[41]'(by decide))) =
          some (some (.ssa 1 .i64)) := by decide
      exact Option.some.inj (by simpa [hv] using h.symm)
    have hsp_rb : rb.sp = rb0.sp - 4944#64 := by
      have h := hrel.sp_eq; rw [hspOff] at h; rw [h]; bv_omega
    have hx29_rb : rb.x29 = (rb0.sp - 4944#64) + 4864#64 := by
      have h := (hrel.gpr_ok 29#5 (.entrySp (-80)) (by decide) hgpr29).2
      dsimp only [VDec.Lift.symValDenotes64] at h
      have h' : rb.x29 = rb0.sp + BitVec.ofInt 64 (-80) := h
      rw [h']; bv_omega
    have hx20_rb : rb.x20 = paramsPtr := by
      have h := (hrel.gpr_ok 20#5 (.ssa 0 .i64) (by decide) hgpr20).2
      rw [hnextId] at h
      dsimp only [VDec.Lift.symValDenotes64, VDec.IR.envGet,
        VDec.Lift.toDeBruijn] at h
      injection h.symm
    have hx21_rb : rb.x21 = ctPtr := by
      have h := (hrel.gpr_ok 21#5 (.ssa 1 .i64) (by decide) hgpr21).2
      rw [hnextId] at h
      dsimp only [VDec.Lift.symValDenotes64, VDec.IR.envGet,
        VDec.Lift.toDeBruijn] at h
      injection h.symm
    have hab0_eq : VDec.Lift.allocaBaseOf hints'.layout rb0.sp 0 =
        (rb0.sp - 4944#64) + 8#64 := by
      unfold VDec.Lift.allocaBaseOf; dsimp only [hints', pqxdhAcceptHints]; rfl
    rw [hab0_eq,
        show ((rb0.sp - 4944#64) + 8#64) + 24#64 = (rb0.sp - 4944#64) + 0x20#64
          by bv_omega]
    dsimp only [pqxdhAccept_blk_41]
    have hsp_lt := rb0.sp.isLt
    have hsp4944 : 4944 ≤ rb0.sp.toNat := by
      dsimp only [hints', pqxdhAcceptHints] at hsp_bound; omega
    have hr_eq : rb = { rb with
        sp := rb0.sp - 4944#64, x20 := paramsPtr, x21 := ctPtr,
        x29 := (rb0.sp - 4944#64) + 4864#64 } := by
      cases rb; subst hsp_rb hx20_rb hx21_rb hx29_rb; rfl
    rw [hr_eq]; clear hr_eq
    dsimp only [RecipientParamsOwn, KemKeyPairOwn]
    sym_open_inv as ⟨_pad6, _hpar304, _hpad6, _hkem, _hkpkPub, hkpkSec3168⟩
    conv in RustBoxSliceOwn m.Block ((paramsPtr + 0xc0#64) + 16#64) _ _ =>
      dsimp only [RustBoxSliceOwn]
    sym_open_inv as ⟨kpkSecPtr, _, _, _, hkSecPtrBnd⟩
    rcases hk_eq : kpkSec with _ | ⟨k0, kTail⟩
    · simp [hk_eq] at hkpkSec3168
    rcases hct_eq : ctRest with _ | ⟨c0, cTail⟩
    · simp [hct_eq] at hct1568
    have hkTail3167 : kTail.length = 3167 := by
      rw [hk_eq] at hkpkSec3168; simpa using hkpkSec3168
    have hcTail1567 : cTail.length = 1567 := by
      rw [hct_eq] at hct1568; simpa using hct1568
    simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte]
    have hsp_kpk : ptsTo kpkSecPtr dqP (k0 :: kTail) =
        (ptsTo kpkSecPtr dqP [k0] ∗ ptsTo (kpkSecPtr + 1#64) dqP kTail) := by
      rw [show (k0 :: kTail) = [k0] ++ kTail from rfl,
          ptsTo_append (by simp [hkTail3167])]; rfl
    have hsp_ct : ptsTo ctPtr dqCt (8#8 :: c0 :: cTail) =
        (ptsTo ctPtr dqCt [8#8] ∗ ptsTo (ctPtr + 1#64) dqCt [c0] ∗
          ptsTo (ctPtr + 2#64) dqCt cTail) := by
      rw [show (8#8 :: c0 :: cTail) = [8#8] ++ (c0 :: cTail) from rfl,
          ptsTo_append (by simp [hcTail1567]),
          show ([8#8] : List (BitVec 8)).length = 1 from rfl,
          show (c0 :: cTail) = [c0] ++ cTail from rfl,
          ptsTo_append (by simp [hcTail1567]),
          show ([c0] : List (BitVec 8)).length = 1 from rfl,
          show (ctPtr + 1#64) + 1#64 = ctPtr + 2#64 by bv_omega]
    have hsp_stk : ptsToUninit ((rb0.sp - 4944#64) + 0x20#64) 4832 =
        (ptsToUninit ((rb0.sp - 4944#64) + 0x20#64) 1 ∗
          ptsToUninit ((rb0.sp - 4944#64) + 33#64) 3167 ∗
          ptsToUninit ((rb0.sp - 4944#64) + 0xc80#64) 1 ∗
          ptsToUninit ((rb0.sp - 4944#64) + 3201#64) 1567 ∗
          ptsToUninit ((rb0.sp - 4944#64) + 0x12a0#64) 32 ∗
          ptsToUninit ((rb0.sp - 4944#64) + 0x12c0#64) 64) := by
      rw [AtomSep.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 0x20#64) (m := 1)
            (n := 4831) (by decide),
          AtomSep.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 0x20#64 + 1#64)
            (m := 3167) (n := 1664) (by decide),
          AtomSep.ptsToUninit_add (addr := (rb0.sp - 4944#64) + 0x20#64 + 1#64 + 3167#64)
            (m := 1) (n := 1663) (by decide),
          AtomSep.ptsToUninit_add
            (addr := (rb0.sp - 4944#64) + 0x20#64 + 1#64 + 3167#64 + 1#64)
            (m := 1567) (n := 96) (by decide),
          AtomSep.ptsToUninit_add
            (addr := (rb0.sp - 4944#64) + 0x20#64 + 1#64 + 3167#64 + 1#64 + 1567#64)
            (m := 32) (n := 64) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    dsimp only [hints', pqxdhAcceptHints]
    rw [hsp_kpk, hsp_ct, hsp_stk,
        show (paramsPtr + 0xc0#64) + 16#64 = paramsPtr + 0xd0#64 by bv_omega,
        show (BitVec.ofNat 64 852 : BitVec 64) = 0x354#64 from rfl]
    have hmc_kpk := hmemcpy dqP kTail
    have hmc_ct := hmemcpy dqCt cTail
    have v36c := hnoVenAll 0x36c
    have v388 := hnoVenAll 0x388
    have v398 := hnoVenAll 0x398
    have hal_sp20 : ((rb0.sp - 4944#64) + 0x20#64).toNat % 16 = 0 := by bv_omega
    have hal_spc80 : ((rb0.sp - 4944#64) + 0xc80#64).toNat % 16 = 0 := by bv_omega
    have hk0_tr : BitVec.truncate 8 (BitVec.zeroExtend 64 k0) = k0 := by
      ext i hi; simp
    have hc0_tr : BitVec.truncate 8 (BitVec.zeroExtend 64 c0) = c0 := by
      ext i hi; simp
    have hmerge_kpk : (ptsTo ((rb0.sp - 4944#64) + 0x20#64) .full [k0] ∗
        ptsTo ((rb0.sp - 4944#64) + 33#64) .full kTail) =
        ptsTo ((rb0.sp - 4944#64) + 0x20#64) .full (k0 :: kTail) := by
      rw [show (k0 :: kTail) = [k0] ++ kTail from rfl,
          ptsTo_append (by simp [hkTail3167]),
          show ([k0] : List (BitVec 8)).length = 1 from rfl,
          show ((rb0.sp - 4944#64) + 0x20#64) + 1#64 = (rb0.sp - 4944#64) + 33#64
            by bv_omega]
    have hmerge_ct : (ptsTo ((rb0.sp - 4944#64) + 0xc80#64) .full [c0] ∗
        ptsTo ((rb0.sp - 4944#64) + 3201#64) .full cTail) =
        ptsTo ((rb0.sp - 4944#64) + 0xc80#64) .full (c0 :: cTail) := by
      rw [show (c0 :: cTail) = [c0] ++ cTail from rfl,
          ptsTo_append (by simp [hcTail1567]),
          show ([c0] : List (BitVec 8)).length = 1 from rfl,
          show ((rb0.sp - 4944#64) + 0xc80#64) + 1#64 =
            (rb0.sp - 4944#64) + 3201#64 by bv_omega]
    -- Both `bug03AcceptAtom` and `bug31AcceptAtom` have identical bytes on `0x354..0x39c`.
    cases k with
    | bug03 =>
      sym_steps to 0x36c
      rw [orr_one_of_align16 ((rb0.sp - 4944#64) + 0x20#64) hal_sp20,
          show ((rb0.sp - 4944#64) + 0x20#64) + 1#64 = (rb0.sp - 4944#64) + 33#64
            by bv_omega,
          show BitVec.zeroExtend 64 (BitVec.truncate 32 3167#64) =
            BitVec.ofNat 64 kTail.length by rw [hkTail3167]; rfl,
          show (3167 : Nat) = (BitVec.ofNat 64 kTail.length).toNat by
            rw [hkTail3167]; rfl]
      sym_call hmc_kpk
      sym_steps to 0x388
      rw [orr_one_of_align16 ((rb0.sp - 4944#64) + 0xc80#64) hal_spc80,
          show ((rb0.sp - 4944#64) + 0xc80#64) + 1#64 = (rb0.sp - 4944#64) + 3201#64
            by bv_omega,
          show BitVec.zeroExtend 64 (BitVec.truncate 32 1567#64) =
            BitVec.ofNat 64 cTail.length by rw [hcTail1567]; rfl,
          show (1567 : Nat) = (BitVec.ofNat 64 cTail.length).toNat by
            rw [hcTail1567]; rfl]
      sym_call hmc_ct
      sym_steps to 0x398
      rw [hk0_tr, hc0_tr]; sep_rw [hmerge_kpk]; sep_rw [hmerge_ct]
      sym_bind_regs rbPreCall
      change Reaches onExit
        (pl.atomAddr bug03AcceptAtom.id + BitVec.ofNat 64 0x398) _ _
      refine Reaches.mono_pre (by sep_cancel)
        (step_atom_call26_enter (rb := rbPreCall)
          (R := StackBelow (rb0.sp - 4944#64) (pqxdhAcceptSubStack m) ∗
            ptsTo ((rb0.sp - 4944#64) + 0x20#64) .full (k0 :: kTail) ∗
            ptsTo ((rb0.sp - 4944#64) + 0xc80#64) .full (c0 :: cTail) ∗
            ptsToUninit ((rb0.sp - 4944#64) + 0x12a0#64) 32)
          (atom := bug03AcceptAtom) (off := 0x398)
          (r := { offset := 0x398, kind := .call26,
                  target := .sym kyber1024DecapsulateSym false, addend := 0 })
          hcode (by decide +kernel) rfl rfl rfl v398 (by decide +kernel)
          (by decide) ?_)
      have htb : pl.targetBase (.sym kyber1024DecapsulateSym false) =
          pl.symAddr kyber1024DecapsulateSym := rfl
      rw [htb]
      refine Reaches.mono_pre ?_
        (Reaches.refl_post onExit (pl.symAddr kyber1024DecapsulateSym)
          (SampleNttStuckPost pl))
      unfold SampleNttStuckPost
      refine Entails.trans ?_
        (sepExists_intro _ { rbPreCall with
          x30 := (pl.atomAddr bug03AcceptAtom.id + BitVec.ofNat 64 0x398) + 4#64 })
      refine Entails.trans ?_ (sepExists_intro _ Dfrac.full)
      refine Entails.trans ?_ (sepExists_intro _ kpkSec)
      refine Entails.trans ?_ (sepExists_intro _ emp)
      refine pure_sepConj_intro_left (Or.inr (Or.inl ⟨rfl, hkpkSec3168, hdiv⟩)) ?_
      dsimp only [rbPreCall]; rw [hk_eq]; sep_cancel
    | bug31 =>
      sym_steps to 0x36c
      rw [orr_one_of_align16 ((rb0.sp - 4944#64) + 0x20#64) hal_sp20,
          show ((rb0.sp - 4944#64) + 0x20#64) + 1#64 = (rb0.sp - 4944#64) + 33#64
            by bv_omega,
          show BitVec.zeroExtend 64 (BitVec.truncate 32 3167#64) =
            BitVec.ofNat 64 kTail.length by rw [hkTail3167]; rfl,
          show (3167 : Nat) = (BitVec.ofNat 64 kTail.length).toNat by
            rw [hkTail3167]; rfl]
      sym_call hmc_kpk
      sym_steps to 0x388
      rw [orr_one_of_align16 ((rb0.sp - 4944#64) + 0xc80#64) hal_spc80,
          show ((rb0.sp - 4944#64) + 0xc80#64) + 1#64 = (rb0.sp - 4944#64) + 3201#64
            by bv_omega,
          show BitVec.zeroExtend 64 (BitVec.truncate 32 1567#64) =
            BitVec.ofNat 64 cTail.length by rw [hcTail1567]; rfl,
          show (1567 : Nat) = (BitVec.ofNat 64 cTail.length).toNat by
            rw [hcTail1567]; rfl]
      sym_call hmc_ct
      sym_steps to 0x398
      rw [hk0_tr, hc0_tr]; sep_rw [hmerge_kpk]; sep_rw [hmerge_ct]
      sym_bind_regs rbPreCall
      change Reaches onExit
        (pl.atomAddr bug31AcceptAtom.id + BitVec.ofNat 64 0x398) _ _
      refine Reaches.mono_pre (by sep_cancel)
        (step_atom_call26_enter (rb := rbPreCall)
          (R := StackBelow (rb0.sp - 4944#64) (pqxdhAcceptSubStack m) ∗
            ptsTo ((rb0.sp - 4944#64) + 0x20#64) .full (k0 :: kTail) ∗
            ptsTo ((rb0.sp - 4944#64) + 0xc80#64) .full (c0 :: cTail) ∗
            ptsToUninit ((rb0.sp - 4944#64) + 0x12a0#64) 32)
          (atom := bug31AcceptAtom) (off := 0x398)
          (r := { offset := 0x398, kind := .call26,
                  target := .sym kyber1024DecapsulateSym false, addend := 0 })
          hcode (by decide +kernel) rfl rfl rfl v398 (by decide +kernel)
          (by decide) ?_)
      have htb : pl.targetBase (.sym kyber1024DecapsulateSym false) =
          pl.symAddr kyber1024DecapsulateSym := rfl
      rw [htb]
      refine Reaches.mono_pre ?_
        (Reaches.refl_post onExit (pl.symAddr kyber1024DecapsulateSym)
          (SampleNttStuckPost pl))
      unfold SampleNttStuckPost
      refine Entails.trans ?_
        (sepExists_intro _ { rbPreCall with
          x30 := (pl.atomAddr bug31AcceptAtom.id + BitVec.ofNat 64 0x398) + 4#64 })
      refine Entails.trans ?_ (sepExists_intro _ Dfrac.full)
      refine Entails.trans ?_ (sepExists_intro _ kpkSec)
      refine Entails.trans ?_ (sepExists_intro _ emp)
      refine pure_sepConj_intro_left (Or.inr (Or.inl ⟨rfl, hkpkSec3168, hdiv⟩)) ?_
      dsimp only [rbPreCall]; rw [hk_eq]; sep_cancel

end BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept
