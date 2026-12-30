/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone1 -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.VDec
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneFullDecomp

/-!
# General `<session_structure::chain::MessageKey as Clone>::clone` for `Bug15` (`SynSkipKey.Bug15MkCloneFull`)

Proves the unified cost-parameterized AAPCS64 contract `bug15_mk_clone_unified_ok` for `Bug15`'s
outlined `MessageKey::clone` atom (`404 B`, frame `112 B`), mirroring `Protocol.SessionClone1`'s
inlined inner loop and composing directly into `Bug15ChainClone`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneFull

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add sepExists_intro emp_sepConj
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp ofNat64_toNat ofNat64_eq_zero_iff ProtoMessageKeyCloneBounded
  ClonedVecParts max_malloc_req_lt_pow63 clonedVecParts_empty clonedVecParts_nonempty
  pack_clonedVecParts pack_rustVecU8Src memcpy_u8_pure ze64_trunc32
)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (vecU8Cost mkCost)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneFullDecomp (
  bug15MkCloneFullMachCFG bug15MkCloneFullHints bug15MkCloneFullIR
  bug15MkCloneFull_decompiled bug15MkCloneFull_all64
)
open VDec.Lift (
  abiCallSpec calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi
  liftFnAtom_abi_sound_withMaxCalleeStack
)

attribute [local simp] unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30

abbrev bug15MkCloneFullAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

/-- Cost-parameterized AAPCS64 contract for Bug15's outlined `MessageKey::clone` (`112 B` frame). -/
@[expose] def bug15MkCloneCostSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (innerPhys innerSlots : Nat → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  { stackNeed := 112 + allocStackNeed
    pre := fun rb =>
      ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
        ProtoMessageKeyCloneBounded mk ∧
        mkCost innerPhys mk ≤ physAvail ∧ mkCost innerSlots mk ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 104 ∗ ProtoMessageKeyOwn srcBlock srcPtr dq mk ∗ heap physAvail slotsAvail
    post := fun _ _ =>
      ProtoMessageKeyOwn dstBlock sretPtr .full mk ∗
      ProtoMessageKeyOwn srcBlock srcPtr dq mk ∗
      heap (physAvail - mkCost innerPhys mk) (slotsAvail - mkCost innerSlots mk) }

#derive_abi_frames bug15MkCloneCostSpec

private theorem split_uninit_104 (p : BitVec 64) :
    ptsToUninit p 104 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
       ptsToUninit (p + 96#64) 4 ∗ ptsToUninit (p + 100#64) 4) := by
  rw [ptsToUninit_add (addr := p) (m := 16) (n := 88) (by decide),
      ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 72) (by decide),
      ptsToUninit_add (addr := p + 16#64 + 16#64) (m := 16) (n := 56) (by decide),
      ptsToUninit_add (addr := p + 16#64 + 16#64 + 16#64) (m := 16) (n := 40) (by decide),
      ptsToUninit_add (addr := p + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 24) (by decide),
      ptsToUninit_add (addr := p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 8) (by decide),
      ptsToUninit_add (addr := p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 4) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem alloc_u8_pure_ir (fP fS : Nat → Nat) {n pa sa : Nat}
    (hpos : 1 ≤ n) (hmax : n ≤ MAX_MALLOC_REQ) (hpa : fP n ≤ pa) (hsa : fS n ≤ sa) :
    1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ MAX_MALLOC_REQ ∧
    (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
    (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
    fP (BitVec.ofNat 64 n).toNat ≤ pa ∧ fS (BitVec.ofNat 64 n).toNat ≤ sa := by
  have hlt := max_malloc_req_lt_pow63
  rw [ofNat64_toNat (by omega)]
  exact ⟨hpos, hmax, by decide, hpos, hpa, hsa⟩

set_option maxHeartbeats 600000 in
theorem bug15_mk_clone_unified_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block srcBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (innerPhys innerSlots : Nat → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (physAvail slotsAvail : Nat)
    (hrtPl : RuntimePlacement pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hno_ven : ∀ off, pl.veneerAt bug15MkCloneFullAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded bug15MkCloneFullAtom pl)
    (hcode_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bug15MkCloneFullAtom.id) ctx
      (bug15MkCloneCostSpec heap block srcBlock innerPhys innerSlots sretPtr srcPtr dq mk
        physAvail slotsAvail allocStackNeed) := by
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hrtPl hrt
  have hlt63 := max_malloc_req_lt_pow63
  let spec0 := bug15MkCloneCostSpec heap block srcBlock innerPhys innerSlots sretPtr srcPtr dq mk
    physAvail slotsAvail allocStackNeed
  let callees := calleeEnvOfList pl bug15MkCloneFullMachCFG.symSigs
    [ fun s => ∃ pa sa, s = abiCallSpec 2 1
        (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots pa sa allocStackNeed),
      fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
      fun s => ∃ bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs) ]
  refine liftFnAtom_abi_sound_withMaxCalleeStack bug15MkCloneFullAtom bug15MkCloneFullMachCFG
    bug15MkCloneFullHints bug15MkCloneFullIR callees spec0 2 1 allocStackNeed
    hcode bug15MkCloneFull_decompiled bug15MkCloneFull_all64
    rfl rfl rfl (hstack := rfl) ⟨fun _ => rfl, fun _ _ => rfl⟩
    (calleeAbiEnv_ofList fun i _ h => match i with
      | 0 => by
          cases h
          exact calleeEntryOk_abi rfl (fun r _ _ _ => hno_ven r.offset) fun _ ⟨pa, sa, hs⟩ =>
            ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.le_refl _, halloc pa sa⟩
      | 1 => by
          cases h
          exact calleeEntryOk_abi rfl (fun r _ _ _ => hno_ven r.offset) fun _ hs =>
            ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.zero_le _, hshim⟩
      | 2 => by
          cases h
          exact calleeEntryOk_abi rfl (fun r _ _ _ => hno_ven r.offset) fun _ ⟨bs, hs⟩ =>
            ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.zero_le _,
              AbiCallOk.mono_ctx hcode_mc (memcpy_uninit_sym_ok dq bs hsym_mc)⟩
      | _ + 3 => by cases h) ?_
  intro ab args
  rcases hpack : VDec.Lift.packArgsAux {} 0 2 args with _ | rb0
  · change VDec.IR.IRReaches _ _ _ _ _ _
      (Option.elim (VDec.Lift.packArgsAux {} 0 2 args) ⌜False⌝ _ ∗ _) _
    rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
  rcases args with _ | ⟨v0, r0⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r0 with _ | ⟨v1, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r1 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
  rename_i x0Val x1Val
  change VDec.IR.IRReaches _ _ _ _ _ _ (spec0.pre { x0 := x0Val, x1 := x1Val } ∗ emp) _
  let post := fun rv : List VDec.IR.Val =>
    (abiCallSpec 2 1 spec0).post [.i64 x0Val, .i64 x1Val] rv ∗
    VDec.IR.allocasUninit ab bug15MkCloneFullIR.allocas 0
  let tPost := post
  change VDec.IR.IRReaches bug15MkCloneFullIR callees ab post 0 [.i64 x0Val, .i64 x1Val] _ (tailPost := tPost)
  dsimp only [spec0, bug15MkCloneCostSpec]
  ir_pure_left ⟨hx0, hx1, hsret104, ⟨hmcMax, hmmMax, hmiMax, hmsMax⟩, hpa0, hsa0⟩
  subst x0Val x1Val
  dsimp only [mkCost] at hpa0 hsa0
  let pa1 := physAvail - vecU8Cost innerPhys mk.cipherKey
  let sa1 := slotsAvail - vecU8Cost innerSlots mk.cipherKey
  let pa2 := pa1 - vecU8Cost innerPhys mk.macKey
  let sa2 := sa1 - vecU8Cost innerSlots mk.macKey
  let pa3 := pa2 - vecU8Cost innerPhys mk.iv
  let sa3 := sa2 - vecU8Cost innerSlots mk.iv
  let paFin := physAvail - (vecU8Cost innerPhys mk.cipherKey + vecU8Cost innerPhys mk.macKey +
    vecU8Cost innerPhys mk.iv + vecU8Cost innerPhys mk.seed)
  let saFin := slotsAvail - (vecU8Cost innerSlots mk.cipherKey + vecU8Cost innerSlots mk.macKey +
    vecU8Cost innerSlots mk.iv + vecU8Cost innerSlots mk.seed)
  dsimp only [ProtoMessageKeyOwn, RustVecU8Own]
  ir_exists mkPad4; ir_pure_left ⟨hsrc104, hmkPad4⟩
  ir_exists cc; ir_exists bc; ir_pure_left ⟨hsc24, hlec, hcc63, hnec, hbndc⟩
  ir_exists cm; ir_exists bm; ir_pure_left ⟨hsm24, hlem, hcm63, hnem, hbndm⟩
  ir_exists ci; ir_exists bi; ir_pure_left ⟨hsi24, hlei, hci63, hnei, hbndi⟩
  ir_exists cs; ir_exists bs; ir_pure_left ⟨hss24, hles, hcs63, hnes, hbnds⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let SrcMk : SepProp :=
    ptsToU64 srcPtr dq (BitVec.ofNat 64 cc) ∗ ptsToU64 (srcPtr + 8#64) dq bc ∗
    ptsToU64 (srcPtr + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗
    (if cc = 0 then emp else ptsTo bc dq mk.cipherKey ∗
      if dq = .full then ptsToUninit (bc + BitVec.ofNat 64 mk.cipherKey.length)
        (cc - mk.cipherKey.length) ∗ srcBlock bc cc else emp) ∗
    ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 cm) ∗ ptsToU64 (srcPtr + 32#64) dq bm ∗
    ptsToU64 (srcPtr + 40#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗
    (if cm = 0 then emp else ptsTo bm dq mk.macKey ∗
      if dq = .full then ptsToUninit (bm + BitVec.ofNat 64 mk.macKey.length)
        (cm - mk.macKey.length) ∗ srcBlock bm cm else emp) ∗
    ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 ci) ∗ ptsToU64 (srcPtr + 56#64) dq bi ∗
    ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
    (if ci = 0 then emp else ptsTo bi dq mk.iv ∗
      if dq = .full then ptsToUninit (bi + BitVec.ofNat 64 mk.iv.length)
        (ci - mk.iv.length) ∗ srcBlock bi ci else emp) ∗
    ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 cs) ∗ ptsToU64 (srcPtr + 80#64) dq bs ∗
    ptsToU64 (srcPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
    (if cs = 0 then emp else ptsTo bs dq mk.seed ∗
      if dq = .full then ptsToUninit (bs + BitVec.ofNat 64 mk.seed.length)
        (cs - mk.seed.length) ∗ srcBlock bs cs else emp) ∗
    ptsToU32 (srcPtr + 96#64) dq mk.index ∗ ptsTo (srcPtr + 100#64) dq mkPad4
  have hpackSrc : SrcMk ⊢ ProtoMessageKeyOwn srcBlock srcPtr dq mk := by
    dsimp only [SrcMk, ProtoMessageKeyOwn]
    refine Entails.trans ?_ (sepExists_intro _ mkPad4)
    rw [pure_eq_emp ⟨hsrc104, hmkPad4⟩, emp_sepConj]
    have p1 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr) (bufPtr := bc)
      (dq := dq) (cap := cc) (bs := mk.cipherKey) ⟨hsc24, hlec, hcc63, hnec, hbndc⟩
    have p2 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 24#64) (bufPtr := bm)
      (dq := dq) (cap := cm) (bs := mk.macKey) ⟨hsm24, hlem, hcm63, hnem, hbndm⟩
    have p3 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 48#64) (bufPtr := bi)
      (dq := dq) (cap := ci) (bs := mk.iv) ⟨hsi24, hlei, hci63, hnei, hbndi⟩
    have p4 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 72#64) (bufPtr := bs)
      (dq := dq) (cap := cs) (bs := mk.seed) ⟨hss24, hles, hcs63, hnes, hbnds⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at p1 p2 p3 p4
    sep_rw [p1, p2, p3, p4]; sep_perm
  -- Block 13: epilogue writing all 104 bytes to sretPtr and returning
  have hblk13 : ∀ (idx64 oC oM oI oS x0_13 : BitVec 64), idx64.truncate 32 = mk.index →
      VDec.IR.IRReaches bug15MkCloneFullIR callees ab post 13
        [.i64 sretPtr, .i64 idx64, .i64 (BitVec.ofNat 64 mk.cipherKey.length), .i64 oC,
         .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 oM,
         .i64 (BitVec.ofNat 64 mk.iv.length), .i64 oI,
         .i64 (BitVec.ofNat 64 mk.seed.length), .i64 oS, .i64 x0_13]
        (ptsToUninit sretPtr 104 ∗ ClonedVecParts block oC mk.cipherKey ∗
         ClonedVecParts block oM mk.macKey ∗ ClonedVecParts block oI mk.iv ∗
         ClonedVecParts block oS mk.seed ∗ SrcMk ∗ heap paFin saFin) (tailPost := tPost) := by
    intro idx64 oC oM oI oS x0_13 hidx
    ir_sep_apply (Entails.of_eq (split_uninit_104 sretPtr))
    ir_materialize_uninit (sretPtr + 100#64) outPad4 houtPad4
    ir_enter; repeat ir_step_mem
    rw [hidx]
    have hc1 := pack_clonedVecParts (block := block) (hdrPtr := sretPtr) (outBuf := oC)
      (bs := mk.cipherKey) (by omega)
    have hc2 := pack_clonedVecParts (block := block) (hdrPtr := sretPtr + 24#64) (outBuf := oM)
      (bs := mk.macKey) (by bv_omega)
    have hc3 := pack_clonedVecParts (block := block) (hdrPtr := sretPtr + 48#64) (outBuf := oI)
      (bs := mk.iv) (by bv_omega)
    have hc4 := pack_clonedVecParts (block := block) (hdrPtr := sretPtr + 72#64) (outBuf := oS)
      (bs := mk.seed) (by bv_omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hc1 hc2 hc3 hc4
    ir_sep_apply hc1; ir_sep_apply hc2; ir_sep_apply hc3; ir_sep_apply hc4
    have hmk_out : (RustVecU8Own block sretPtr .full mk.cipherKey ∗
        RustVecU8Own block (sretPtr + 24#64) .full mk.macKey ∗
        RustVecU8Own block (sretPtr + 48#64) .full mk.iv ∗
        RustVecU8Own block (sretPtr + 72#64) .full mk.seed ∗
        ptsToU32 (sretPtr + 96#64) .full mk.index ∗ ptsTo (sretPtr + 100#64) .full outPad4) ⊢
        ProtoMessageKeyOwn block sretPtr .full mk := by
      dsimp only [ProtoMessageKeyOwn]
      refine Entails.trans ?_ (sepExists_intro _ outPad4)
      rw [pure_eq_emp ⟨hsret104, houtPad4⟩, emp_sepConj]; sep_perm
    ir_sep_apply hmk_out; ir_sep_apply hpackSrc; ir_steps
    dsimp only [post, abiCallSpec, VDec.Lift.abiCallPost, spec0, bug15MkCloneCostSpec, mkCost,
      VDec.IR.allocasUninit, bug15MkCloneFullIR]
    change _ ⊢ (ProtoMessageKeyOwn block sretPtr .full mk ∗
      ProtoMessageKeyOwn srcBlock srcPtr dq mk ∗ heap paFin saFin) ∗ emp
    sep_cancel
  -- Stage 4: seed (Block 12 if empty, Block 7 -> 8 if nonempty)
  have hblk_seed : ∀ (oC oM oI x0s : BitVec 64),
      VDec.IR.IRReaches bug15MkCloneFullIR callees ab post (if mk.seed.length = 0 then 12 else 7)
        (if mk.seed.length = 0 then
          [.i64 sretPtr, .i64 (BitVec.zeroExtend 64 mk.index),
           .i64 (BitVec.ofNat 64 mk.cipherKey.length), .i64 oC,
           .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 oM,
           .i64 (BitVec.ofNat 64 mk.iv.length), .i64 oI,
           .i64 (BitVec.ofNat 64 mk.seed.length), .i64 x0s]
         else
          [.i64 oC, .i64 (BitVec.zeroExtend 64 mk.index), .i64 srcPtr,
           .i64 (BitVec.ofNat 64 mk.seed.length), .i64 sretPtr,
           .i64 (BitVec.ofNat 64 mk.cipherKey.length),
           .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 oM,
           .i64 (BitVec.ofNat 64 mk.iv.length), .i64 oI])
        (ptsToUninit sretPtr 104 ∗ ClonedVecParts block oC mk.cipherKey ∗
         ClonedVecParts block oM mk.macKey ∗ ClonedVecParts block oI mk.iv ∗
         SrcMk ∗ heap pa3 sa3) (tailPost := tPost) := by
    intro oC oM oI x0s
    by_cases hs0 : mk.seed.length = 0
    · simp only [hs0, ↓reduceIte]
      have hsnil : mk.seed = [] := List.eq_nil_of_length_eq_zero hs0
      have hpf : paFin = pa3 := by simp [paFin, pa3, pa2, pa1, vecU8Cost, hs0]; omega
      have hsf : saFin = sa3 := by simp [saFin, sa3, sa2, sa1, vecU8Cost, hs0]; omega
      have hce : emp ⊢ ClonedVecParts block 1#64 mk.seed := hsnil ▸ clonedVecParts_empty block
      ir_enter
      rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
      have hk := hblk13 (BitVec.zeroExtend 64 mk.index) oC oM oI 1#64 x0s (by bv_omega)
      simp only [hs0] at hk
      refine hk.conseq ?_
      rw [hpf, hsf, ← emp_sepConj (heap pa3 sa3)]; sep_rw [hce]; sep_perm
    · simp only [hs0, ↓reduceIte]
      have hcs_ne : cs ≠ 0 := by omega
      dsimp only [SrcMk]; simp only [hcs_ne, ↓reduceIte]
      ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
      · ir_steps; ir_call (abiCallSpec 2 1
          (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots pa3 sa3 allocStackNeed))
        · let oS := r0; ir_pure_left ⟨hosNe, _, _, hosBnd⟩; ir_steps
          ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact hosNe hoom
          ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq mk.seed))
          · ir_pure_left _; rw [ofNat64_toNat (by omega)] at hosBnd ⊢; ir_steps
            have hpf : paFin = pa3 - innerPhys mk.seed.length := by
              simp [paFin, pa3, pa2, pa1, vecU8Cost, hs0]; omega
            have hsf : saFin = sa3 - innerSlots mk.seed.length := by
              simp [saFin, sa3, sa2, sa1, vecU8Cost, hs0]; omega
            have hcp := clonedVecParts_nonempty (block := block) (outBuf := oS) hs0 (by omega) hosNe hosBnd
            refine (hblk13 _ oC oM oI oS r0 (by bv_omega)).conseq ?_
            dsimp only [SrcMk]; simp only [hcs_ne, ↓reduceIte, hpf, hsf]; sep_rw [hcp]; sep_perm
          · exact ⟨mk.seed, rfl⟩
          · rw [ofNat64_toNat (by omega)] at hosBnd; exact memcpy_u8_pure hmsMax hosBnd (by omega)
        · exact ⟨pa3, sa3, rfl⟩
        · exact alloc_u8_pure_ir innerPhys innerSlots (by omega) hmsMax
            (by dsimp only [pa3, pa2, pa1, vecU8Cost] at hpa0 ⊢; simp only [hs0, ↓reduceIte] at hpa0 ⊢; omega)
            (by dsimp only [sa3, sa2, sa1, vecU8Cost] at hsa0 ⊢; simp only [hs0, ↓reduceIte] at hsa0 ⊢; omega)
      · rfl
  -- Stage 3: iv (Block 11 if empty, Block 5 -> 6 if nonempty)
  have hblk_iv : ∀ (oC oM x0i : BitVec 64),
      VDec.IR.IRReaches bug15MkCloneFullIR callees ab post (if mk.iv.length = 0 then 11 else 5)
        (if mk.iv.length = 0 then
          [.i64 srcPtr, .i64 oC, .i64 (BitVec.zeroExtend 64 mk.index), .i64 sretPtr,
           .i64 (BitVec.ofNat 64 mk.cipherKey.length), .i64 (BitVec.ofNat 64 mk.macKey.length),
           .i64 oM, .i64 (BitVec.ofNat 64 mk.iv.length), .i64 x0i]
         else
          [.i64 srcPtr, .i64 (BitVec.ofNat 64 mk.iv.length), .i64 oC,
           .i64 (BitVec.zeroExtend 64 mk.index), .i64 sretPtr,
           .i64 (BitVec.ofNat 64 mk.cipherKey.length),
           .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 oM])
        (ptsToUninit sretPtr 104 ∗ ClonedVecParts block oC mk.cipherKey ∗
         ClonedVecParts block oM mk.macKey ∗ SrcMk ∗ heap pa2 sa2) (tailPost := tPost) := by
    intro oC oM x0i
    by_cases hi0 : mk.iv.length = 0
    · simp only [hi0, ↓reduceIte]
      have hinil : mk.iv = [] := List.eq_nil_of_length_eq_zero hi0
      have hp3 : pa3 = pa2 := by simp [pa3, vecU8Cost, hi0]
      have hs3 : sa3 = sa2 := by simp [sa3, vecU8Cost, hi0]
      have hce : emp ⊢ ClonedVecParts block 1#64 mk.iv := hinil ▸ clonedVecParts_empty block
      dsimp only [SrcMk]; ir_enter; ir_steps
      rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
      by_cases hs0 : mk.seed.length = 0
      · ir_branch hbr; · exfalso; simp [hs0] at hbr
        have hk := hblk_seed oC oM 1#64 x0i; simp only [hs0, hi0, ↓reduceIte] at hk ⊢
        refine hk.conseq ?_; dsimp only [SrcMk]; rw [hp3, hs3, ← emp_sepConj (heap pa2 sa2)]
        simp only [hi0, hs0]; sep_rw [hce]; sep_perm
      · ir_branch hbr; swap
        · exfalso; simp only [bne_eq_false_iff_eq] at hbr
          exact hs0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr))
        have hk := hblk_seed oC oM 1#64 x0i; simp only [hs0, hi0, ↓reduceIte] at hk ⊢
        refine hk.conseq ?_; dsimp only [SrcMk]; rw [hp3, hs3, ← emp_sepConj (heap pa2 sa2)]
        simp only [hi0]; sep_rw [hce]; sep_perm
    · simp only [hi0, ↓reduceIte]
      have hci_ne : ci ≠ 0 := by omega
      dsimp only [SrcMk]; simp only [hci_ne, ↓reduceIte]
      ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
      · ir_steps; ir_call (abiCallSpec 2 1
          (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots pa2 sa2 allocStackNeed))
        · let oI := r0; ir_pure_left ⟨hoiNe, _, _, hoiBnd⟩; ir_steps
          ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact hoiNe hoom
          ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq mk.iv))
          · ir_pure_left _; rw [ofNat64_toNat (by omega)] at hoiBnd ⊢; ir_steps
            have hp3 : pa3 = pa2 - innerPhys mk.iv.length := by simp [pa3, vecU8Cost, hi0]
            have hs3 : sa3 = sa2 - innerSlots mk.iv.length := by simp [sa3, vecU8Cost, hi0]
            have hcp := clonedVecParts_nonempty (block := block) (outBuf := oI) hi0 (by omega) hoiNe hoiBnd
            by_cases hs0 : mk.seed.length = 0
            · ir_branch hbr; swap; · exfalso; simp [hs0] at hbr
              have hk := hblk_seed oC oM oI r0; simp only [hs0, ↓reduceIte] at hk ⊢
              refine hk.conseq ?_; dsimp only [SrcMk]
              simp only [hci_ne, hs0, ↓reduceIte, hp3, hs3]; sep_rw [hcp]; sep_perm
            · ir_branch hbr; · exfalso; exact hs0 ((ofNat64_eq_zero_iff (by omega)).mp hbr)
              have hk := hblk_seed oC oM oI r0; simp only [hs0, ↓reduceIte] at hk ⊢
              refine hk.conseq ?_; dsimp only [SrcMk]
              simp only [hci_ne, ↓reduceIte, hp3, hs3]; sep_rw [hcp]; sep_perm
          · exact ⟨mk.iv, rfl⟩
          · rw [ofNat64_toNat (by omega)] at hoiBnd; exact memcpy_u8_pure hmiMax hoiBnd (by omega)
        · exact ⟨pa2, sa2, rfl⟩
        · exact alloc_u8_pure_ir innerPhys innerSlots (by omega) hmiMax
            (by dsimp only [pa2, pa1, vecU8Cost] at hpa0 ⊢; simp only [hi0, ↓reduceIte] at hpa0 ⊢; omega)
            (by dsimp only [sa2, sa1, vecU8Cost] at hsa0 ⊢; simp only [hi0, ↓reduceIte] at hsa0 ⊢; omega)
      · rfl
  -- Stage 2: macKey (Block 10 if empty, Block 3 -> 4 if nonempty)
  have hblk_mac : ∀ (oC x0m : BitVec 64),
      VDec.IR.IRReaches bug15MkCloneFullIR callees ab post (if mk.macKey.length = 0 then 10 else 3)
        (if mk.macKey.length = 0 then
          [.i64 srcPtr, .i64 oC, .i64 (BitVec.zeroExtend 64 mk.index), .i64 sretPtr,
           .i64 (BitVec.ofNat 64 mk.cipherKey.length), .i64 (BitVec.ofNat 64 mk.macKey.length),
           .i64 x0m]
         else
          [.i64 srcPtr, .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 oC,
           .i64 (BitVec.zeroExtend 64 mk.index), .i64 sretPtr,
           .i64 (BitVec.ofNat 64 mk.cipherKey.length)])
        (ptsToUninit sretPtr 104 ∗ ClonedVecParts block oC mk.cipherKey ∗
         SrcMk ∗ heap pa1 sa1) (tailPost := tPost) := by
    intro oC x0m
    by_cases hm0 : mk.macKey.length = 0
    · simp only [hm0, ↓reduceIte]
      have hmnil : mk.macKey = [] := List.eq_nil_of_length_eq_zero hm0
      have hp2 : pa2 = pa1 := by simp [pa2, vecU8Cost, hm0]
      have hs2 : sa2 = sa1 := by simp [sa2, vecU8Cost, hm0]
      have hce : emp ⊢ ClonedVecParts block 1#64 mk.macKey := hmnil ▸ clonedVecParts_empty block
      dsimp only [SrcMk]; ir_enter; ir_steps
      rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
      by_cases hi0 : mk.iv.length = 0
      · ir_branch hbr; · exfalso; simp [hi0] at hbr
        have hk := hblk_iv oC 1#64 x0m; simp only [hi0, hm0, ↓reduceIte] at hk ⊢
        refine hk.conseq ?_; dsimp only [SrcMk]; rw [hp2, hs2, ← emp_sepConj (heap pa1 sa1)]
        simp only [hm0, hi0]; sep_rw [hce]; sep_perm
      · ir_branch hbr; swap
        · exfalso; simp only [bne_eq_false_iff_eq] at hbr
          exact hi0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr))
        have hk := hblk_iv oC 1#64 x0m; simp only [hi0, hm0, ↓reduceIte] at hk ⊢
        refine hk.conseq ?_; dsimp only [SrcMk]; rw [hp2, hs2, ← emp_sepConj (heap pa1 sa1)]
        simp only [hm0]; sep_rw [hce]; sep_perm
    · simp only [hm0, ↓reduceIte]
      have hcm_ne : cm ≠ 0 := by omega
      dsimp only [SrcMk]; simp only [hcm_ne, ↓reduceIte]
      ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
      · ir_steps; ir_call (abiCallSpec 2 1
          (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots pa1 sa1 allocStackNeed))
        · let oM := r0; ir_pure_left ⟨homNe, _, _, homBnd⟩; ir_steps
          ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact homNe hoom
          ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq mk.macKey))
          · ir_pure_left _; rw [ofNat64_toNat (by omega)] at homBnd ⊢; ir_steps
            have hp2 : pa2 = pa1 - innerPhys mk.macKey.length := by simp [pa2, vecU8Cost, hm0]
            have hs2 : sa2 = sa1 - innerSlots mk.macKey.length := by simp [sa2, vecU8Cost, hm0]
            have hcp := clonedVecParts_nonempty (block := block) (outBuf := oM) hm0 (by omega) homNe homBnd
            by_cases hi0 : mk.iv.length = 0
            · ir_branch hbr; swap; · exfalso; simp [hi0] at hbr
              have hk := hblk_iv oC oM r0; simp only [hi0, ↓reduceIte] at hk ⊢
              refine hk.conseq ?_; dsimp only [SrcMk]
              simp only [hcm_ne, hi0, ↓reduceIte, hp2, hs2]; sep_rw [hcp]; sep_perm
            · ir_branch hbr; · exfalso; exact hi0 ((ofNat64_eq_zero_iff (by omega)).mp hbr)
              have hk := hblk_iv oC oM r0; simp only [hi0, ↓reduceIte] at hk ⊢
              refine hk.conseq ?_; dsimp only [SrcMk]
              simp only [hcm_ne, ↓reduceIte, hp2, hs2]; sep_rw [hcp]; sep_perm
          · exact ⟨mk.macKey, rfl⟩
          · rw [ofNat64_toNat (by omega)] at homBnd; exact memcpy_u8_pure hmmMax homBnd (by omega)
        · exact ⟨pa1, sa1, rfl⟩
        · exact alloc_u8_pure_ir innerPhys innerSlots (by omega) hmmMax
            (by dsimp only [pa1, vecU8Cost] at hpa0 ⊢; simp only [hm0, ↓reduceIte] at hpa0 ⊢; omega)
            (by dsimp only [sa1, vecU8Cost] at hsa0 ⊢; simp only [hm0, ↓reduceIte] at hsa0 ⊢; omega)
      · rfl
  -- Stage 1: cipherKey (Block 0 -> Block 9 if empty, Block 1 -> 2 if nonempty)
  ir_enter; ir_steps
  by_cases hc0 : mk.cipherKey.length = 0
  · ir_branch hbr; swap; · exfalso; simp [hc0] at hbr
    have hcnil : mk.cipherKey = [] := List.eq_nil_of_length_eq_zero hc0
    have hp1 : pa1 = physAvail := by simp [pa1, vecU8Cost, hc0]
    have hs1 : sa1 = slotsAvail := by simp [sa1, vecU8Cost, hc0]
    have hce : emp ⊢ ClonedVecParts block 1#64 mk.cipherKey := hcnil ▸ clonedVecParts_empty block
    ir_enter; ir_steps
    rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
    by_cases hm0 : mk.macKey.length = 0
    · ir_branch hbr2; · exfalso; simp [hm0] at hbr2
      have hk := hblk_mac 1#64 sretPtr; simp only [hm0, hc0, ↓reduceIte] at hk ⊢
      refine hk.conseq ?_; dsimp only [SrcMk]; rw [hp1, hs1, ← emp_sepConj (heap physAvail slotsAvail)]
      simp only [hc0, hm0]; sep_rw [hce]; sep_perm
    · ir_branch hbr2; swap
      · exfalso; simp only [bne_eq_false_iff_eq] at hbr2
        exact hm0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr2))
      have hk := hblk_mac 1#64 sretPtr; simp only [hm0, hc0, ↓reduceIte] at hk ⊢
      refine hk.conseq ?_; dsimp only [SrcMk]; rw [hp1, hs1, ← emp_sepConj (heap physAvail slotsAvail)]
      simp only [hc0]; sep_rw [hce]; sep_perm
  · ir_branch hbr; · exfalso; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp hbr)
    have hcc_ne : cc ≠ 0 := by omega
    simp only [hcc_ne, ↓reduceIte]
    ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
    · ir_steps; ir_call (abiCallSpec 2 1
        (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots physAvail slotsAvail allocStackNeed))
      · let oC := r0; ir_pure_left ⟨hocNe, _, _, hocBnd⟩; ir_steps
        ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact hocNe hoom
        ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq mk.cipherKey))
        · ir_pure_left _; rw [ofNat64_toNat (by omega)] at hocBnd ⊢; ir_steps
          have hp1 : pa1 = physAvail - innerPhys mk.cipherKey.length := by simp [pa1, vecU8Cost, hc0]
          have hs1 : sa1 = slotsAvail - innerSlots mk.cipherKey.length := by simp [sa1, vecU8Cost, hc0]
          have hcp := clonedVecParts_nonempty (block := block) (outBuf := oC) hc0 (by omega) hocNe hocBnd
          by_cases hm0 : mk.macKey.length = 0
          · ir_branch hbr2; swap; · exfalso; simp [hm0] at hbr2
            have hk := hblk_mac oC r0; simp only [hm0, ↓reduceIte] at hk ⊢
            refine hk.conseq ?_; dsimp only [SrcMk]
            simp only [hcc_ne, hm0, ↓reduceIte, hp1, hs1]; sep_rw [hcp]; sep_perm
          · ir_branch hbr2; · exfalso; exact hm0 ((ofNat64_eq_zero_iff (by omega)).mp hbr2)
            have hk := hblk_mac oC r0; simp only [hm0, ↓reduceIte] at hk ⊢
            refine hk.conseq ?_; dsimp only [SrcMk]
            simp only [hcc_ne, ↓reduceIte, hp1, hs1]; sep_rw [hcp]; sep_perm
        · exact ⟨mk.cipherKey, rfl⟩
        · rw [ofNat64_toNat (by omega)] at hocBnd; exact memcpy_u8_pure hmcMax hocBnd (by omega)
      · exact ⟨physAvail, slotsAvail, rfl⟩
      · exact alloc_u8_pure_ir innerPhys innerSlots (by omega) hmcMax
          (by dsimp only [vecU8Cost] at hpa0; simp only [hc0, ↓reduceIte] at hpa0; omega)
          (by dsimp only [vecU8Cost] at hsa0; simp only [hc0, ↓reduceIte] at hsa0; omega)
    · rfl

end BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneFull
