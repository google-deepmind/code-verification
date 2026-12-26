/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc3a -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneFull
import ProofLib.Arm64.VDec
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
import BugInjection.Proofs.Computational.SynSkipKey.Bug15ChainCloneDecomp

/-!
# `<session_structure::Chain as Clone>::clone` for `Bug15` (`SynSkipKey.Bug15ChainClone`)

Proves the unified cost-parameterized AAPCS64 contract `bug15_chain_clone_unified_ok` for
`Bug15`'s shrunken `Protocol.Chain::clone` atom (`556 B`, frame `240 B`, calling outlined
`Bug15MkCloneFull` with frame `112 B`, total `chainStack = 352 B`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15ChainClone

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac GName SepProp SepPersistent Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append
  ptsToUninit_add ptsToUninit_zero sepExists_intro emp_sepConj
  pure_sepConj_intro_left sepConj_mono sepConj_mono_left sepConj_mono_right
  sepImp_intro sepImp_mp
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngBlock MallocngIface MallocngPlacement mkMallocngIfaceGib2)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30 AllocIface
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn
  VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero
  ProtoMessageKeyCloneBounded ProtoChainCloneBounded ClonedVecParts max_malloc_req_lt_pow63
  clonedVecParts_empty clonedVecParts_nonempty pack_clonedVecParts pack_rustVecU8Src
  memcpy_u8_pure ClonedOptCkParts pack_clonedOptCkParts
  ClonedVecMkParts pack_clonedVecMkParts ze64_trunc32
)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (
  vecU8Cost mkCost mkSliceCost vecMkCost optCkCost chainCost
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  leBytes64_word64_exact leBytes128_word128_exact
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneFull (
  bug15MkCloneFullAtom bug15MkCloneCostSpec bug15_mk_clone_unified_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15ChainCloneDecomp (
  bug15ChainCloneMachCFG bug15ChainCloneHints bug15ChainCloneIR
  bug15ChainClone_decompiled bug15ChainClone_all64
)
open VDec.Lift (
  abiCallSpec calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)

attribute [local simp] unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30

abbrev bug15ChainCloneAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

/-- Cost-parameterized AAPCS64 contract for Bug15's `Protocol.Chain::clone` (`352 = 240 + 112`). -/
@[expose] def bug15ChainCloneCostSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (chPhys chSlots : ProtoChainData → Nat) (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  { stackNeed := 352 + allocStackNeed
    pre := fun rb =>
      ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
        ProtoChainCloneBounded ch ∧ chPhys ch ≤ physAvail ∧ chSlots ch ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail
    post := fun _ _ =>
      ProtoChainOwn dstBlock sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗
      heap (physAvail - chPhys ch) (slotsAvail - chSlots ch) }

#derive_abi_frames bug15ChainCloneCostSpec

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

private theorem split_uninit_104_q (p : BitVec 64) :
    ptsToUninit p 104 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 32 ∗
       ptsToUninit (p + 80#64) 16 ∗ ptsToUninit (p + 96#64) 8) := by
  rw [ptsToUninit_add (addr := p) (m := 32) (n := 72) (by decide),
      ptsToUninit_add (addr := p + 32#64) (m := 16) (n := 56) (by decide),
      ptsToUninit_add (addr := p + 32#64 + 16#64) (m := 32) (n := 24) (by decide),
      ptsToUninit_add (addr := p + 32#64 + 16#64 + 32#64) (m := 16) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_ab0_140 (p : BitVec 64) :
    ptsToUninit p 140 =
      (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 8 ∗ ptsToUninit (p + 12#64) 8 ∗
       ptsToUninit (p + 20#64) 8 ∗ ptsToUninit (p + 28#64) 8 ∗ ptsToUninit (p + 36#64) 104) := by
  rw [ptsToUninit_add (addr := p) (m := 4) (n := 136) (by decide),
      ptsToUninit_add (addr := p + 4#64) (m := 8) (n := 128) (by decide),
      ptsToUninit_add (addr := p + 4#64 + 8#64) (m := 8) (n := 120) (by decide),
      ptsToUninit_add (addr := p + 4#64 + 8#64 + 8#64) (m := 8) (n := 112) (by decide),
      ptsToUninit_add (addr := p + 4#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 104) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem forget_u64 (p a : BitVec 64) : ptsToU64 p .full a ⊢ |==> ptsToUninit p 8 :=
  (show (leBytes64 a).length = 8 by simp) ▸ AtomSep.ptsTo_uninit_of_full p _

private theorem forget_u32 (p : BitVec 64) (a : BitVec 32) : ptsToU32 p .full a ⊢ |==> ptsToUninit p 4 :=
  (show (leBytes32 a).length = 4 by simp) ▸ AtomSep.ptsTo_uninit_of_full p _

private theorem forget_bs (p : BitVec 64) {n : Nat} {bs : List (BitVec 8)} (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
  h ▸ AtomSep.ptsTo_uninit_of_full p bs

private theorem addPState_eq_zero_of_lt63 {n : Nat} (h : n < 2 ^ 63) :
    ((AtomSep.addPState (BitVec.ofNat 64 n) 1#64).z) = false := by
  have h1 := AtomSep.AddWithCarry_add_fst (BitVec.ofNat 64 n) 1#64
  have h2 := ofNat64_add_one_ne_zero h
  dsimp only [AtomSep.addPState, AtomSep.AddWithCarry] at h1 ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢; rw [h1]; exact h2

private theorem mul_104_bv_ir {n : Nat} (h : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * BitVec.zeroExtend 64 104#32 = BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega),
    show (BitVec.zeroExtend 64 104#32).toNat = 104 from rfl,
    Nat.mod_eq_of_lt (by omega), ofNat64_toNat h]; omega

private theorem alloc_u8_pure_ir (fP fS : Nat → Nat) {n pa sa : Nat}
    (hpos : 1 ≤ n) (hmax : n ≤ MAX_MALLOC_REQ) (hpa : fP n ≤ pa) (hsa : fS n ≤ sa) :
    1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ MAX_MALLOC_REQ ∧
    (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
    (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
    fP (BitVec.ofNat 64 n).toNat ≤ pa ∧ fS (BitVec.ofNat 64 n).toNat ≤ sa := by
  have hlt := max_malloc_req_lt_pow63
  rw [ofNat64_toNat (by omega)]
  exact ⟨hpos, hmax, by decide, hpos, hpa, hsa⟩

private theorem ptsTo_join_step {p q : BitVec 64} {a b : List (BitVec 8)}
    (hq : q = p + BitVec.ofNat 64 a.length) (hsum : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo p .full a ∗ ptsTo q .full b) = ptsTo p .full (a ++ b) := by
  subst hq; exact (ptsTo_append (addr := p) (dq := .full) (bs1 := a) (bs2 := b) hsum).symm

private theorem reloc_vecU8 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (src dst : BitVec 64) (hdst : dst.toNat + 24 ≤ 2 ^ 64) :
    RustVecU8Own block src .full bs ⊢
      ∃ₛ bs24 : List (BitVec 8), ⌜bs24.length = 24⌝ ∗ ptsTo src .full bs24 ∗
        (ptsTo dst .full bs24 -∗ RustVecU8Own block dst .full bs) := by
  dsimp only [RustVecU8Own]
  refine AtomSep.sepExists_elim fun cap => AtomSep.sepExists_elim fun buf =>
    AtomSep.pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, hbnd⟩ => ?_
  let bs24 : List (BitVec 8) :=
    leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 buf ++ leBytes64 (BitVec.ofNat 64 bs.length)
  have hbs24 : bs24.length = 24 := by simp [bs24]
  have hjoin : ∀ p : BitVec 64,
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
       ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length)) = ptsTo p .full bs24 := by
    intro p; dsimp only [ptsToU64, bs24]
    rw [← AtomSep.sepConj_assoc,
        ptsTo_join_step (q := p + 8#64) (by simp) (by simp),
        ptsTo_join_step (q := p + 16#64) (by simp) (by simp)]
  refine Entails.trans ?_ (sepExists_intro _ bs24)
  refine pure_sepConj_intro_left hbs24 ?_
  refine Entails.trans (by rw [← hjoin src]; sep_perm : _ ⊢
    ptsTo src .full bs24 ∗
      (if cap = 0 then emp else ptsTo buf .full bs ∗
        (if Dfrac.full = .full then ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block buf cap else emp))) ?_
  refine sepConj_mono_right _ (sepImp_intro ?_)
  refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp ⟨hdst, hle, hc63, hne, hbnd⟩, emp_sepConj, ← hjoin dst]
  sep_perm

private theorem reloc_protoMessageKey (block : BitVec 64 → Nat → SepProp) (mk : ProtoMessageKeyData)
    (src dst : BitVec 64) (hdst : dst.toNat + 104 ≤ 2 ^ 64) :
    ProtoMessageKeyOwn block src .full mk ⊢
      ∃ₛ bs104 : List (BitVec 8), ⌜bs104.length = 104⌝ ∗ ptsTo src .full bs104 ∗
        (ptsTo dst .full bs104 -∗ ProtoMessageKeyOwn block dst .full mk) := by
  dsimp only [ProtoMessageKeyOwn]
  refine AtomSep.sepExists_elim fun pad => AtomSep.pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  have hd0 : dst.toNat + 24 ≤ 2 ^ 64 := by omega
  have hd24 : (dst + 24#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hd48 : (dst + 48#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hd72 : (dst + 72#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  refine Entails.trans (sepConj_mono (reloc_vecU8 block mk.cipherKey src dst hd0)
    (sepConj_mono (reloc_vecU8 block mk.macKey (src + 24#64) (dst + 24#64) hd24)
      (sepConj_mono (reloc_vecU8 block mk.iv (src + 48#64) (dst + 48#64) hd48)
        (sepConj_mono (reloc_vecU8 block mk.seed (src + 72#64) (dst + 72#64) hd72) Entails.rfl)))) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun b0 => ?_
  rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine AtomSep.sepExists_elim fun b1 => ?_
  rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]
  refine AtomSep.sepExists_elim fun b2 => ?_
  rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
      AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]
  refine AtomSep.sepExists_elim fun b3 => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜b0.length = 24⌝ ∗ (⌜b1.length = 24⌝ ∗ (⌜b2.length = 24⌝ ∗ (⌜b3.length = 24⌝ ∗ _)))) ?_
  refine AtomSep.pure_sepConj_elim_left fun hb0 => AtomSep.pure_sepConj_elim_left fun hb1 =>
    AtomSep.pure_sepConj_elim_left fun hb2 => AtomSep.pure_sepConj_elim_left fun hb3 => ?_
  let bs104 : List (BitVec 8) := b0 ++ b1 ++ b2 ++ b3 ++ leBytes32 mk.index ++ pad
  have hbs104 : bs104.length = 104 := by simp [bs104, hb0, hb1, hb2, hb3, hpad]
  have hjoin : ∀ p : BitVec 64,
      (ptsTo p .full b0 ∗ ptsTo (p + 24#64) .full b1 ∗ ptsTo (p + 48#64) .full b2 ∗
       ptsTo (p + 72#64) .full b3 ∗ ptsToU32 (p + 96#64) .full mk.index ∗ ptsTo (p + 100#64) .full pad) =
      ptsTo p .full bs104 := by
    intro p; dsimp only [ptsToU32, bs104]
    rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc,
        ptsTo_join_step (q := p + 24#64) (by simp [hb0]) (by simp [hb0, hb1]),
        ptsTo_join_step (q := p + 48#64) (by simp [hb0, hb1]) (by simp [hb0, hb1, hb2]),
        ptsTo_join_step (q := p + 72#64) (by simp [hb0, hb1, hb2]) (by simp [hb0, hb1, hb2, hb3]),
        ptsTo_join_step (q := p + 96#64) (by simp [hb0, hb1, hb2, hb3]) (by simp [hb0, hb1, hb2, hb3]),
        ptsTo_join_step (q := p + 100#64) (by simp [hb0, hb1, hb2, hb3]) (by simp [hb0, hb1, hb2, hb3, hpad])]
  refine Entails.trans ?_ (sepExists_intro _ bs104)
  refine pure_sepConj_intro_left hbs104 ?_
  refine Entails.trans (by rw [← hjoin src]; sep_perm : _ ⊢
    ptsTo src .full bs104 ∗
      ((ptsTo dst .full b0 -∗ RustVecU8Own block dst .full mk.cipherKey) ∗
       (ptsTo (dst + 24#64) .full b1 -∗ RustVecU8Own block (dst + 24#64) .full mk.macKey) ∗
       (ptsTo (dst + 48#64) .full b2 -∗ RustVecU8Own block (dst + 48#64) .full mk.iv) ∗
       (ptsTo (dst + 72#64) .full b3 -∗ RustVecU8Own block (dst + 72#64) .full mk.seed))) ?_
  refine sepConj_mono_right _ (sepImp_intro ?_)
  rw [← hjoin dst]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  rw [pure_eq_emp ⟨hdst, hpad⟩, emp_sepConj]
  refine Entails.trans (by sep_perm : _ ⊢
    (((ptsTo dst .full b0 -∗ RustVecU8Own block dst .full mk.cipherKey) ∗ ptsTo dst .full b0) ∗
     ((ptsTo (dst + 24#64) .full b1 -∗ RustVecU8Own block (dst + 24#64) .full mk.macKey) ∗ ptsTo (dst + 24#64) .full b1) ∗
     ((ptsTo (dst + 48#64) .full b2 -∗ RustVecU8Own block (dst + 48#64) .full mk.iv) ∗ ptsTo (dst + 48#64) .full b2) ∗
     ((ptsTo (dst + 72#64) .full b3 -∗ RustVecU8Own block (dst + 72#64) .full mk.seed) ∗ ptsTo (dst + 72#64) .full b3)) ∗
    (ptsToU32 (dst + 96#64) .full mk.index ∗ ptsTo (dst + 100#64) .full pad)) ?_
  refine Entails.trans (sepConj_mono_left _
    (sepConj_mono (sepImp_mp _ _) (sepConj_mono (sepImp_mp _ _)
      (sepConj_mono (sepImp_mp _ _) (sepImp_mp _ _))))) ?_
  sep_perm

private theorem ptsTo_take_drop (a : BitVec 64) (l : List (BitVec 8)) (k : Nat)
    (hk : k ≤ l.length) (hl : l.length ≤ 2 ^ 64) :
    ptsTo a .full l =
      (ptsTo a .full (l.take k) ∗ ptsTo (a + BitVec.ofNat 64 k) .full (l.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k l]
  rw [ptsTo_append (by simp; omega), List.length_take_of_le hk]

private theorem split_bs104_q (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 104) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗
       ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 64#64) .full ((bs.drop 64).take 16) ∗
       ptsTo (p + 80#64) .full ((bs.drop 80).take 16) ∗
       ptsToU64 (p + 96#64) .full (word64OfBytesLE (bs.drop 96) 0)) := by
  rw [ptsTo_take_drop p bs 16 (by omega) (by omega),
      ptsTo_take_drop (p + 16#64) (bs.drop 16) 16 (by simp [hbs]) (by simp [hbs]),
      ptsTo_take_drop (p + 16#64 + 16#64) ((bs.drop 16).drop 16) 16 (by simp [hbs]) (by simp [hbs]),
      ptsTo_take_drop (p + 16#64 + 16#64 + 16#64) (((bs.drop 16).drop 16).drop 16) 16
        (by simp [hbs]) (by simp [hbs]),
      ptsTo_take_drop (p + 16#64 + 16#64 + 16#64 + 16#64) ((((bs.drop 16).drop 16).drop 16).drop 16)
        16 (by simp [hbs]) (by simp [hbs]),
      ptsTo_take_drop (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64)
        (((((bs.drop 16).drop 16).drop 16).drop 16).drop 16) 16 (by simp [hbs]) (by simp [hbs])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.ptsToU64]
  rw [leBytes64_word64_exact (by simp [hbs] : (bs.drop 96).length = 8)]

set_option maxHeartbeats 800000 in
theorem bug15_chain_clone_unified_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block srcBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (outerPhys outerSlots innerPhys innerSlots : Nat → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail : Nat)
    (hrtPl : RuntimePlacement pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hno_ven_ch : ∀ off, pl.veneerAt bug15ChainCloneAtom.id off = none)
    (hno_ven_mk : ∀ off, pl.veneerAt bug15MkCloneFullAtom.id off = none)
    (hcode_ch : ctx ⊢ CodeAtomLoaded bug15ChainCloneAtom pl)
    (hcode_mk : ctx ⊢ CodeAtomLoaded bug15MkCloneFullAtom pl)
    (hcode_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hallocOuter : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots pa sa allocStackNeed))
    (hallocInner : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bug15ChainCloneAtom.id) ctx
      (bug15ChainCloneCostSpec heap block srcBlock (chainCost outerPhys innerPhys)
        (chainCost outerSlots innerSlots) sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed) := by
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hrtPl hrt
  have hlt63 := max_malloc_req_lt_pow63
  let spec0 := bug15ChainCloneCostSpec heap block srcBlock (chainCost outerPhys innerPhys)
    (chainCost outerSlots innerSlots) sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed
  let callees := calleeEnvOfList pl bug15ChainCloneMachCFG.symSigs
    [ fun s => ∃ pa sa, s = abiCallSpec 2 1
        (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots pa sa allocStackNeed),
      fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
      fun s => ∃ bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
      fun s => ∃ dstP srcP mk pa sa, s = abiCallSpec 2 1
        (bug15MkCloneCostSpec heap block srcBlock innerPhys innerSlots dstP srcP dq mk pa sa allocStackNeed) ]
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    bug15ChainCloneAtom bug15ChainCloneMachCFG bug15ChainCloneHints bug15ChainCloneIR
    callees spec0 2 1 (112 + allocStackNeed)
    hcode_ch bug15ChainClone_decompiled bug15ChainClone_all64
    rfl rfl rfl (by dsimp [spec0, bug15ChainCloneCostSpec, bug15ChainCloneHints]; omega)
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (calleeAbiEnv_ofList fun i _ h => match i with
      | 0 => by
          cases h
          exact calleeEntryOk_abi rfl (fun r _ _ _ => hno_ven_ch r.offset) fun _ ⟨pa, sa, hs⟩ =>
            ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [unifiedRdlAllocSpec]; omega, hallocOuter pa sa⟩
      | 1 => by
          cases h
          exact calleeEntryOk_abi rfl (fun r _ _ _ => hno_ven_ch r.offset) fun _ hs =>
            ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.zero_le _, hshim⟩
      | 2 => by
          cases h
          exact calleeEntryOk_abi rfl (fun r _ _ _ => hno_ven_ch r.offset) fun _ ⟨bs, hs⟩ =>
            ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.zero_le _,
              AbiCallOk.mono_ctx hcode_mc (memcpy_uninit_sym_ok dq bs hsym_mc)⟩
      | 3 => by
          cases h
          exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hno_ven_ch r.offset)
            fun _ ⟨dstP, srcP, mk, pa, sa, hs⟩ =>
              ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.le_refl _,
                bug15_mk_clone_unified_ok heap block srcBlock allocStackNeed innerPhys innerSlots
                  dstP srcP dq mk pa sa hrtPl hsym_mc hno_ven_mk hcode_mk hcode_mc hrt hallocInner⟩
      | _ + 4 => by cases h) ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  intro ab args hab
  have hab0_140 : (ab 0).toNat + 140 ≤ 2 ^ 64 :=
    Nat.le_trans (hab.toBoundsOk 0 140 rfl).2 (by decide)
  have hab0_36_104 : (ab 0 + 36#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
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
  change VDec.IR.IRReaches _ _ _ _ _ _ (spec0.pre { x0 := x0Val, x1 := x1Val } ∗ ptsToUninit (ab 0) 140 ∗ emp) _
  let post := fun rv : List VDec.IR.Val =>
    (abiCallSpec 2 1 spec0).post [.i64 x0Val, .i64 x1Val] rv ∗
    VDec.IR.allocasUninit ab bug15ChainCloneIR.allocas 0
  let tPost := VDec.Lift.abiCallPost spec0 [.i64 x0Val, .i64 x1Val] 1
  change VDec.IR.IRReaches bug15ChainCloneIR callees ab post 0 [.i64 x0Val, .i64 x1Val] _ (tailPost := tPost)
  dsimp only [spec0, bug15ChainCloneCostSpec]
  ir_pure_left ⟨hx0, hx1, hsret104, ⟨hsrkMax, hsrkPrivMax, hckMax, hmks104Max, hmksAll⟩, hpa0, hsa0⟩
  subst x0Val x1Val
  dsimp only [chainCost] at hpa0 hsa0
  let pa1 := physAvail - vecU8Cost outerPhys ch.senderRatchetKey
  let sa1 := slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey
  let pa2 := pa1 - vecU8Cost outerPhys ch.senderRatchetKeyPrivate
  let sa2 := sa1 - vecU8Cost outerSlots ch.senderRatchetKeyPrivate
  let pa3 := pa2 - optCkCost outerPhys ch.chainKey
  let sa3 := sa2 - optCkCost outerSlots ch.chainKey
  let paFin := physAvail - (vecU8Cost outerPhys ch.senderRatchetKey +
    vecU8Cost outerPhys ch.senderRatchetKeyPrivate + optCkCost outerPhys ch.chainKey +
    vecMkCost outerPhys innerPhys ch.messageKeys)
  let saFin := slotsAvail - (vecU8Cost outerSlots ch.senderRatchetKey +
    vecU8Cost outerSlots ch.senderRatchetKeyPrivate + optCkCost outerSlots ch.chainKey +
    vecMkCost outerSlots innerSlots ch.messageKeys)
  dsimp only [ProtoChainOwn, RustVecU8Own, VecProtoMessageKeyOwn]
  ir_pure_left hsrc104
  ir_exists c1; ir_exists b1; ir_pure_left ⟨hs1_24, hle1, hc1_63, hne1, hbnd1⟩
  ir_exists c2; ir_exists b2; ir_pure_left ⟨hs2_24, hle2, hc2_63, hne2, hbnd2⟩
  ir_exists c3; ir_exists b3; ir_pure_left ⟨hs3_24, hle3, hc3_63, h104_3, hne3, hal3, hbnd3⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let Src12 : SepProp :=
    ptsToU64 srcPtr dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (srcPtr + 8#64) dq b1 ∗
    ptsToU64 (srcPtr + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
    (if c1 = 0 then emp else ptsTo b1 dq ch.senderRatchetKey ∗
      if dq = .full then ptsToUninit (b1 + BitVec.ofNat 64 ch.senderRatchetKey.length)
        (c1 - ch.senderRatchetKey.length) ∗ srcBlock b1 c1 else emp) ∗
    ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (srcPtr + 32#64) dq b2 ∗
    ptsToU64 (srcPtr + 40#64) dq (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
    (if c2 = 0 then emp else ptsTo b2 dq ch.senderRatchetKeyPrivate ∗
      if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
        (c2 - ch.senderRatchetKeyPrivate.length) ∗ srcBlock b2 c2 else emp)
  let SrcAll : SepProp :=
    Src12 ∗ ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
    ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
    (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
      if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length))
        (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗
    OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey
  have hpackSrc : SrcAll ⊢ ProtoChainOwn srcBlock srcPtr dq ch := by
    dsimp only [SrcAll, Src12, ProtoChainOwn]; rw [pure_eq_emp hsrc104, emp_sepConj]
    have p1 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr) (bufPtr := b1)
      (dq := dq) (cap := c1) (bs := ch.senderRatchetKey) ⟨hs1_24, hle1, hc1_63, hne1, hbnd1⟩
    have p2 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 24#64) (bufPtr := b2)
      (dq := dq) (cap := c2) (bs := ch.senderRatchetKeyPrivate) ⟨hs2_24, hle2, hc2_63, hne2, hbnd2⟩
    have p3 : (ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
        ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
        if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
          if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length))
            (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ⊢
        VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys := by
      dsimp only [VecProtoMessageKeyOwn]
      refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) c3)
      refine Entails.trans ?_ (sepExists_intro _ b3)
      rw [pure_eq_emp ⟨hs3_24, hle3, hc3_63, h104_3, hne3, hal3, hbnd3⟩, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at p1 p2; sep_rw [p1, p2, p3]; sep_perm
  -- Block 19: epilogue writing all 104 bytes to sretPtr and reclaiming alloca 0
  have hblk19 : ∀ (o1 o2 oCk wCap wIdx oMks x0d : BitVec 64),
      VDec.IR.IRReaches bug15ChainCloneIR callees ab post 19
        [.i64 sretPtr, .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .i64 o1,
         .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .i64 o2,
         .i64 wCap, .i64 wIdx, .i64 (BitVec.ofNat 64 ch.messageKeys.length), .i64 oMks, .i64 x0d]
        (ptsToUninit sretPtr 104 ∗
         ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 8 ∗ ptsToUninit (ab 0 + 12#64) 8 ∗
         ptsToUninit (ab 0 + 20#64) 8 ∗ ptsToU64 (ab 0 + 28#64) .full oCk ∗
         ptsToUninit (ab 0 + 36#64) 104 ∗
         ClonedVecParts block o1 ch.senderRatchetKey ∗
         ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
         ClonedOptCkParts block wCap oCk (wIdx.truncate 32) ch.chainKey ∗
         ClonedVecMkParts block oMks ch.messageKeys ∗
         ProtoChainOwn srcBlock srcPtr dq ch ∗ heap paFin saFin) (tailPost := tPost) := by
    intro o1 o2 oCk wCap wIdx oMks x0d
    ir_sep_apply (Entails.of_eq (split_uninit_104 sretPtr))
    ir_materialize_uninit (sretPtr + 100#64) pad4 hpad4
    ir_enter; repeat ir_step_mem
    ir_sep_rw [forget_u64 (ab 0 + 28#64) oCk]
    ir_sep_apply (Entails.of_eq (split_ab0_140 (ab 0)).symm)
    simp only [BitVec.add_assoc]
    have hp1 := pack_clonedVecParts (block := block) (hdrPtr := sretPtr) (outBuf := o1)
      (bs := ch.senderRatchetKey) (by omega)
    have hp2 := pack_clonedVecParts (block := block) (hdrPtr := sretPtr + 24#64) (outBuf := o2)
      (bs := ch.senderRatchetKeyPrivate) (by bv_omega)
    have hp3 := pack_clonedVecMkParts (block := block) (hdrPtr := sretPtr + 48#64) (outBuf := oMks)
      (mks := ch.messageKeys) (by bv_omega)
    have hp4 := pack_clonedOptCkParts (block := block) (hdrPtr := sretPtr + 72#64)
      (wCap := wCap) (wBuf := oCk) (wIdx := wIdx.truncate 32) (pad := pad4)
      (opt := ch.chainKey) (by bv_omega) hpad4
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1 hp2 hp3 hp4
    ir_sep_apply hp1; ir_sep_apply hp2; ir_sep_apply hp3; ir_sep_apply hp4
    have hpackOut : (RustVecU8Own block sretPtr .full ch.senderRatchetKey ∗
        RustVecU8Own block (sretPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn block (sretPtr + 48#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn block (sretPtr + 72#64) .full ch.chainKey) ⊢
        ProtoChainOwn block sretPtr .full ch := by
      dsimp only [ProtoChainOwn]; rw [pure_eq_emp hsret104, emp_sepConj]; sep_perm
    ir_sep_apply hpackOut; ir_steps
    dsimp only [post, abiCallSpec, VDec.Lift.abiCallPost, spec0, bug15ChainCloneCostSpec, chainCost,
      VDec.IR.allocasUninit, bug15ChainCloneIR]
    change _ ⊢ (ProtoChainOwn block sretPtr .full ch ∗
      ProtoChainOwn srcBlock srcPtr dq ch ∗ heap paFin saFin) ∗ (ptsToUninit (ab 0) 140 ∗ emp)
    sep_cancel
  -- Stage 4: messageKeys (Block 18 if empty, Block 12 -> 13 -> 14/15 loop -> 16 if nonempty)
  have hblk_mks : ∀ (o1 o2 oCk wCap wIdx x0d : BitVec 64),
      VDec.IR.IRReaches bug15ChainCloneIR callees ab post (if ch.messageKeys.length = 0 then 18 else 12)
        (if ch.messageKeys.length = 0 then
          [.i64 sretPtr, .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .i64 o1,
           .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .i64 o2,
           .i64 wCap, .i64 wIdx, .i64 (BitVec.ofNat 64 ch.messageKeys.length), .i64 x0d]
         else
          [.i64 o2, .i64 o1, .i64 srcPtr, .i64 wIdx, .i64 (BitVec.ofNat 64 ch.messageKeys.length),
           .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .i64 sretPtr,
           .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .i64 wCap])
        (ptsToUninit sretPtr 104 ∗
         ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 8 ∗ ptsToUninit (ab 0 + 12#64) 8 ∗
         ptsToUninit (ab 0 + 20#64) 8 ∗ ptsToU64 (ab 0 + 28#64) .full oCk ∗
         ptsToUninit (ab 0 + 36#64) 104 ∗
         ClonedVecParts block o1 ch.senderRatchetKey ∗
         ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
         ClonedOptCkParts block wCap oCk (wIdx.truncate 32) ch.chainKey ∗
         SrcAll ∗ heap pa3 sa3) (tailPost := tPost) := by
    intro o1 o2 oCk wCap wIdx x0d
    by_cases hm0 : ch.messageKeys.length = 0
    · simp only [hm0, ↓reduceIte]
      have hmnil : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero hm0
      ir_enter
      have hpf : paFin = pa3 := by dsimp only [paFin, pa3, pa2, pa1, vecMkCost]; simp only [hm0, ↓reduceIte]; omega
      have hsf : saFin = sa3 := by dsimp only [saFin, sa3, sa2, sa1, vecMkCost]; simp only [hm0, ↓reduceIte]; omega
      have hcm : emp ⊢ ClonedVecMkParts block 8#64 ch.messageKeys := by
        rw [hmnil]; dsimp only [ClonedVecMkParts]
        rw [pure_eq_emp ⟨by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]
        simp only [List.length_nil, ↓reduceIte]; exact Entails.rfl
      ir_sep_apply hpackSrc
      rw [show (BitVec.zeroExtend 64 8#32 : BitVec 64) = 8#64 from rfl]
      have hk19 := hblk19 o1 o2 oCk wCap wIdx 8#64 x0d; simp only [hm0] at hk19
      refine hk19.conseq ?_
      rw [hpf, hsf, ← emp_sepConj (heap pa3 sa3)]; sep_rw [hcm]; sep_perm
    · simp only [hm0, ↓reduceIte]
      have hc3_ne : c3 ≠ 0 := by omega
      dsimp only [SrcAll]; simp only [hc3_ne, ↓reduceIte]
      ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
      · ir_steps; ir_call (abiCallSpec 2 1
          (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots pa3 sa3 allocStackNeed))
        · let outMksBuf := r0
          rw [mul_104_bv_ir (by omega), ofNat64_toNat (by omega)]
          ir_pure_left ⟨homNe, homAl16, _, homBnd⟩; ir_steps
          ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact homNe hoom
          ir_enter; ir_steps; rw [mul_104_bv_ir (by omega)]
          have homAl8 : outMksBuf.toNat % 8 = 0 := by dsimp only [outMksBuf]; omega
          let Spill : SepProp :=
            ptsToUninit sretPtr 104 ∗
            ptsToU32 (ab 0) .full (wIdx.truncate 32) ∗
            ptsToU64 (ab 0 + 4#64) .full o2 ∗ ptsToU64 (ab 0 + 12#64) .full o1 ∗
            ptsToU64 (ab 0 + 20#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
            ptsToU64 (ab 0 + 28#64) .full oCk ∗
            ClonedVecParts block o1 ch.senderRatchetKey ∗
            ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
            ClonedOptCkParts block wCap oCk (wIdx.truncate 32) ch.chainKey ∗
            block outMksBuf (104 * ch.messageKeys.length) ∗
            Src12 ∗ ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗
            ptsToU64 (srcPtr + 56#64) dq b3 ∗
            ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
            (if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length))
              (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗
            OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey
          have hblk16 : ∀ x0e : BitVec 64,
              VDec.IR.IRReaches bug15ChainCloneIR callees ab post 16
                [.i64 sretPtr, .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
                 .i64 wCap, .i64 (BitVec.ofNat 64 ch.messageKeys.length), .i64 outMksBuf, .i64 x0e]
                (ptsToUninit (ab 0 + 36#64) 104 ∗
                 ProtoMessageKeySliceOwn block outMksBuf .full ch.messageKeys ∗
                 ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
                 heap paFin saFin ∗ Spill) (tailPost := tPost) := by
            intro x0e; dsimp only [Spill]; ir_enter; ir_steps
            ir_sep_rw [forget_u32 (ab 0) (wIdx.truncate 32), forget_u64 (ab 0 + 4#64) o2,
              forget_u64 (ab 0 + 12#64) o1,
              forget_u64 (ab 0 + 20#64) (BitVec.ofNat 64 ch.senderRatchetKey.length)]
            have hcm : (ProtoMessageKeySliceOwn block outMksBuf .full ch.messageKeys ∗
                block outMksBuf (104 * ch.messageKeys.length)) ⊢
                ClonedVecMkParts block outMksBuf ch.messageKeys := by
              dsimp only [ClonedVecMkParts]
              rw [pure_eq_emp ⟨by omega, by omega, homNe, homAl8, homBnd⟩, emp_sepConj]
              simp only [hm0, ↓reduceIte]; exact Entails.rfl
            have hsrc_re : (Src12 ∗ ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗
                ptsToU64 (srcPtr + 56#64) dq b3 ∗
                ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
                ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
                (if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length))
                  (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗
                OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey) ⊢
                ProtoChainOwn srcBlock srcPtr dq ch := by
              refine Entails.trans ?_ hpackSrc; dsimp only [SrcAll]; simp only [hc3_ne, ↓reduceIte]; sep_perm
            ir_sep_apply hcm; ir_sep_apply hsrc_re
            refine (hblk19 o1 o2 oCk wCap (BitVec.zeroExtend 64 (wIdx.truncate 32)) outMksBuf x0e).conseq ?_
            rw [ze64_trunc32]; sep_perm
          have hloop : ∀ (rem : List ProtoMessageKeyData) (done paL saL : Nat)
              (x0L : BitVec 64) (Frame : SepProp),
              done + rem.length = ch.messageKeys.length →
              (∀ mk ∈ rem, ProtoMessageKeyCloneBounded mk) →
              mkSliceCost innerPhys rem ≤ paL → mkSliceCost innerSlots rem ≤ saL →
              paL - mkSliceCost innerPhys rem = paFin → saL - mkSliceCost innerSlots rem = saFin →
              (∀ x0e, VDec.IR.IRReaches bug15ChainCloneIR callees ab post 16
                [.i64 sretPtr, .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
                 .i64 wCap, .i64 (BitVec.ofNat 64 ch.messageKeys.length), .i64 outMksBuf, .i64 x0e]
                (ptsToUninit (ab 0 + 36#64) 104 ∗
                 ProtoMessageKeySliceOwn block (outMksBuf + BitVec.ofNat 64 (104 * done)) .full rem ∗
                 ProtoMessageKeySliceOwn srcBlock (b3 + BitVec.ofNat 64 (104 * done)) dq rem ∗
                 heap paFin saFin ∗ Frame) (tailPost := tPost)) →
              VDec.IR.IRReaches bug15ChainCloneIR callees ab post 14
                [.i64 (BitVec.ofNat 64 (104 * ch.messageKeys.length)),
                 .i64 (BitVec.ofNat 64 (104 * done)),
                 .i64 (BitVec.ofNat 64 rem.length),
                 .i64 (b3 + BitVec.ofNat 64 (104 * done)),
                 .i64 outMksBuf, .i64 sretPtr,
                 .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
                 .i64 wCap, .i64 (BitVec.ofNat 64 ch.messageKeys.length), .i64 x0L]
                (ptsToUninit (ab 0 + 36#64) 104 ∗
                 ptsToUninit (outMksBuf + BitVec.ofNat 64 (104 * done)) (104 * rem.length) ∗
                 ProtoMessageKeySliceOwn srcBlock (b3 + BitVec.ofNat 64 (104 * done)) dq rem ∗
                 heap paL saL ∗ Frame) (tailPost := tPost) := by
            intro rem; induction rem with
            | nil =>
              intro done paL saL x0L Frame hsum _ _ _ hpF hsF hcont
              simp only [List.length_nil, Nat.add_zero, Nat.mul_zero, mkSliceCost, Nat.sub_zero,
                ProtoMessageKeySliceOwn, ptsToUninit_zero] at hsum hpF hsF hcont ⊢
              subst hpF hsF; ir_enter; ir_steps
              ir_branch heq; · exact (hcont x0L).conseq (by sep_perm)
              · exfalso; rw [hsum] at heq; simp at heq
            | cons mk tl ih =>
              intro done paL saL x0L Frame hsum hmkBnd hpaL hsaL hpF hsF hcont
              have hmkB := hmkBnd mk List.mem_cons_self
              have htlBnd : ∀ m ∈ tl, ProtoMessageKeyCloneBounded m :=
                fun m hm => hmkBnd m (List.mem_cons_of_mem _ hm)
              dsimp only [mkSliceCost] at hpaL hsaL hpF hsF
              have hstep_off : ∀ p : BitVec 64,
                  (p + BitVec.ofNat 64 (104 * done)) + 104#64 = p + BitVec.ofNat 64 (104 * (done + 1)) := by
                intro p; rw [BitVec.add_assoc]; congr 1
                apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, Nat.add_comm]
              let srcElem := b3 + BitVec.ofNat 64 (104 * done)
              let outElem := outMksBuf + BitVec.ofNat 64 (104 * done)
              have houtElem104 : outElem.toNat + 104 ≤ 2 ^ 64 := by
                dsimp only [outElem, outMksBuf]
                rw [BitVec.toNat_add, ofNat64_toNat (by omega),
                  Nat.mod_eq_of_lt (by simp at hsum; omega)]
                simp at hsum; omega
              have hsplit_out : ptsToUninit outElem (104 * (mk :: tl).length) =
                  (ptsToUninit outElem 104 ∗
                   ptsToUninit (outMksBuf + BitVec.ofNat 64 (104 * (done + 1))) (104 * tl.length)) := by
                rw [show 104 * (mk :: tl).length = 104 + 104 * tl.length by simp [Nat.mul_add, Nat.add_comm],
                    ptsToUninit_add (by simp at hsum; omega), hstep_off]
              ir_enter; ir_steps
              ir_branch heq
              · exfalso; simp only [beq_iff_eq] at heq
                have := congrArg BitVec.toNat heq
                rw [ofNat64_toNat (by omega), ofNat64_toNat (by simp at hsum; omega)] at this
                simp at hsum; omega
              dsimp only [ProtoMessageKeySliceOwn]
              ir_sep_apply (Entails.of_eq hsplit_out)
              ir_sep_apply (Entails.of_eq (split_uninit_104_q outElem))
              ir_enter; ir_steps
              ir_call (abiCallSpec 2 1 (bug15MkCloneCostSpec heap block srcBlock innerPhys innerSlots
                (ab 0 + 36#64) srcElem dq mk paL saL allocStackNeed))
              · ir_open_inv (reloc_protoMessageKey block mk (ab 0 + 36#64) outElem houtElem104)
                  as ⟨bs104, hbs104⟩
                ir_sep_rw [split_bs104_q (ab 0 + 36#64) bs104 hbs104]
                simp only [BitVec.add_assoc]
                ir_steps
                have hl0 : (bs104.take 16).length = 16 := by simp [hbs104]
                have hl1 : ((bs104.drop 16).take 16).length = 16 := by simp [hbs104]
                have hl2 : ((bs104.drop 32).take 16).length = 16 := by simp [hbs104]
                have hl3 : ((bs104.drop 48).take 16).length = 16 := by simp [hbs104]
                have hl4 : ((bs104.drop 64).take 16).length = 16 := by simp [hbs104]
                have hl5 : ((bs104.drop 80).take 16).length = 16 := by simp [hbs104]
                rw [leBytes128_word128_exact hl0, leBytes128_word128_exact hl1,
                    leBytes128_word128_exact hl2, leBytes128_word128_exact hl3,
                    leBytes128_word128_exact hl4, leBytes128_word128_exact hl5]
                simp only [BitVec.add_assoc]
                rw [show (OfNat.ofNat 48 : BitVec 64) + 16#64 = 64#64 from rfl]
                have hre_src := (split_bs104_q (ab 0 + 36#64) bs104 hbs104).symm
                simp only [BitVec.add_assoc] at hre_src
                have hre_dst := (split_bs104_q outElem bs104 hbs104).symm
                have hlen_lt : (mk :: tl).length < 2 ^ 64 := by simp only [List.length_cons] at hsum ⊢; omega
                have htl_lt : tl.length < 2 ^ 64 := by simp only [List.length_cons] at hsum ⊢; omega
                have hsub1 : BitVec.ofNat 64 (mk :: tl).length - 1#64 = BitVec.ofNat 64 tl.length := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ofNat64_toNat hlen_lt]; simp),
                      ofNat64_toNat hlen_lt, ofNat64_toNat htl_lt]; simp
                rw [hsub1]
                cases htl : tl with
                | nil =>
                  subst htl
                  ir_branch hdone; · exfalso; revert hdone; decide
                  ir_sep_rw [hre_src]; ir_sep_rw [forget_bs (ab 0 + 36#64) hbs104]
                  ir_sep_rw [hre_dst]
                  ir_sep_rw [sepImp_mp (ptsTo outElem .full bs104) (ProtoMessageKeyOwn block outElem .full mk)]
                  have hpF' : paL - mkCost innerPhys mk = paFin := by
                    simp [mkSliceCost] at hpF ⊢; omega
                  have hsF' : saL - mkCost innerSlots mk = saFin := by
                    simp [mkSliceCost] at hsF ⊢; omega
                  refine (hcont r0).conseq ?_
                  dsimp only [ProtoMessageKeySliceOwn, outElem, srcElem]
                  rw [hpF', hsF']; simp only [List.length_nil, Nat.mul_zero, ptsToUninit_zero]; sep_perm
                | cons mk2 tl2 =>
                  ir_branch hdone; swap
                  · exfalso; simp only [bne_eq_false_iff_eq] at hdone
                    exact absurd ((ofNat64_eq_zero_iff (by rw [← htl]; exact htl_lt)).mp (beq_iff_eq.mpr hdone)) (by simp)
                  ir_sep_rw [hre_src]; ir_sep_rw [forget_bs (ab 0 + 36#64) hbs104]
                  ir_sep_rw [hre_dst]
                  ir_sep_rw [sepImp_mp (ptsTo outElem .full bs104) (ProtoMessageKeyOwn block outElem .full mk)]
                  rw [← htl]
                  have hdone_add : BitVec.ofNat 64 (104 * done) + 104#64 = BitVec.ofNat 64 (104 * (done + 1)) := by
                    apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, Nat.add_comm]
                  rw [hdone_add]
                  refine (ih (done + 1) (paL - mkCost innerPhys mk) (saL - mkCost innerSlots mk) r0
                    (ProtoMessageKeyOwn block outElem .full mk ∗ ProtoMessageKeyOwn srcBlock srcElem dq mk ∗ Frame)
                    (by simp at hsum; omega) htlBnd (by omega) (by omega) (by omega) (by omega)
                    (fun x0e => (hcont x0e).conseq (by
                      dsimp only [ProtoMessageKeySliceOwn, outElem, srcElem]
                      rw [hstep_off outMksBuf, hstep_off b3]; sep_perm))).conseq ?_
                  dsimp only [srcElem]; rw [show (OfNat.ofNat 104 : BitVec 64) = 104#64 from rfl, ← BitVec.add_assoc, hstep_off b3]; sep_perm
              · exact ⟨ab 0 + 36#64, srcElem, mk, paL, saL, rfl⟩
              · exact ⟨rfl, rfl, hab0_36_104, hmkB, by omega, by omega⟩
          rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (104 * 0) from rfl,
              show b3 = b3 + BitVec.ofNat 64 (104 * 0) by simp]
          refine (hloop ch.messageKeys 0 (pa3 - outerPhys (104 * ch.messageKeys.length))
            (sa3 - outerSlots (104 * ch.messageKeys.length)) outMksBuf Spill
            (Nat.zero_add _) hmksAll
            (by dsimp only [pa3, pa2, pa1, vecMkCost] at hpa0 ⊢; simp only [hm0, ↓reduceIte] at hpa0 ⊢; omega)
            (by dsimp only [sa3, sa2, sa1, vecMkCost] at hsa0 ⊢; simp only [hm0, ↓reduceIte] at hsa0 ⊢; omega)
            (by dsimp only [paFin, pa3, pa2, pa1, vecMkCost]; simp only [hm0, ↓reduceIte]; omega)
            (by dsimp only [saFin, sa3, sa2, sa1, vecMkCost]; simp only [hm0, ↓reduceIte]; omega)
            (fun x0e => (hblk16 x0e).conseq (by simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm))).conseq ?_
          dsimp only [Spill]; simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm
        · exact ⟨pa3, sa3, rfl⟩
        · rw [mul_104_bv_ir (by omega), ofNat64_toNat (by omega)]
          exact ⟨by omega, hmks104Max, by decide, by change 8 ≤ _; omega,
            by dsimp only [pa3, pa2, pa1, vecMkCost] at hpa0 ⊢; simp only [hm0, ↓reduceIte] at hpa0 ⊢; omega,
            by dsimp only [sa3, sa2, sa1, vecMkCost] at hsa0 ⊢; simp only [hm0, ↓reduceIte] at hsa0 ⊢; omega⟩
      · rfl
  -- Stage 3: chainKey (Block 11 if none, Block 5 -> 6/7/8 or 17 if some)
  have hblk_ck : ∀ o1 o2 x0c,
      VDec.IR.IRReaches bug15ChainCloneIR callees ab post (match ch.chainKey with | none => 11 | some _ => 5)
        [.i64 srcPtr, .i64 o2, .i64 o1, .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length),
         .i64 sretPtr, .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .i64 x0c]
        (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 140 ∗
         ClonedVecParts block o1 ch.senderRatchetKey ∗
         ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗ SrcAll ∗ heap pa2 sa2) (tailPost := tPost) := by
    intro o1 o2 x0c
    ir_sep_apply (Entails.of_eq (split_ab0_140 (ab 0))); dsimp only [SrcAll]
    cases hck : ch.chainKey with
    | none =>
      have hp3 : pa3 = pa2 := by simp [pa3, optCkCost, hck]
      have hs3 : sa3 = sa2 := by simp [sa3, optCkCost, hck]
      have hck_e : ∀ oCk wIdx, emp ⊢ ClonedOptCkParts block vecNoneNicheWord oCk wIdx ch.chainKey :=
        fun _ _ => by rw [hck]; dsimp only [ClonedOptCkParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
      ir_materialize_uninit (ab 0 + 28#64) uCkBs huCkBs
      have huCk_eq : ptsTo (ab 0 + 28#64) .full uCkBs =
          ptsToU64 (ab 0 + 28#64) .full (word64OfBytesLE uCkBs 0) := by
        dsimp only [AtomSep.ptsToU64]; rw [leBytes64_word64_exact huCkBs]
      ir_sep_rw [huCk_eq]
      ir_enter; ir_steps
      ir_undef u1; ir_undef u2
      by_cases hm0 : ch.messageKeys.length = 0
      · ir_branch hbr; swap; · exfalso; simp [hm0] at hbr
        have hk := hblk_mks o1 o2 (word64OfBytesLE uCkBs 0) vecNoneNicheWord u1 x0c
        simp only [hm0, ↓reduceIte, vecNoneNicheWord] at hk ⊢
        refine hk.conseq ?_; dsimp only [SrcAll]
        rw [hck, hp3, hs3, ← emp_sepConj (heap pa2 sa2)]
        sep_rw [hck_e (word64OfBytesLE uCkBs 0) (u1.truncate 32)]; simp only [hck, hm0]; sep_perm
      · ir_branch hbr; · exfalso; exact hm0 ((ofNat64_eq_zero_iff (by omega)).mp hbr)
        have hk := hblk_mks o1 o2 (word64OfBytesLE uCkBs 0) vecNoneNicheWord u2 x0c
        simp only [hm0, ↓reduceIte, vecNoneNicheWord] at hk ⊢
        refine hk.conseq ?_; dsimp only [SrcAll]
        rw [hck, hp3, hs3, ← emp_sepConj (heap pa2 sa2)]
        sep_rw [hck_e (word64OfBytesLE uCkBs 0) (u2.truncate 32)]; simp only [hck]; sep_perm
    | some ck =>
      dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
      ir_exists ckPad4; ir_pure_left ⟨hsCk32, hckPad4⟩
      ir_exists cCk; ir_exists bCk; ir_pure_left ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hpackCk : (ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 cCk) ∗
          ptsToU64 (srcPtr + 80#64) dq bCk ∗
          ptsToU64 (srcPtr + 88#64) dq (BitVec.ofNat 64 ck.key.length) ∗
          (if cCk = 0 then emp else ptsTo bCk dq ck.key ∗
            if dq = .full then ptsToUninit (bCk + BitVec.ofNat 64 ck.key.length) (cCk - ck.key.length) ∗
              srcBlock bCk cCk else emp) ∗
          ptsToU32 (srcPtr + 96#64) dq ck.index ∗ ptsTo (srcPtr + 100#64) dq ckPad4) ⊢
          OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq (some ck) := by
        dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckPad4)
        rw [pure_eq_emp ⟨hsCk32, hckPad4⟩, emp_sepConj]
        have pk := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 72#64) (bufPtr := bCk)
          (dq := dq) (cap := cCk) (bs := ck.key) ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at pk; sep_rw [pk]; sep_perm
      rw [hck] at hckMax; ir_enter; ir_steps
      by_cases hck0 : ck.key.length = 0
      · ir_branch hbr; swap; · exfalso; simp [hck0] at hbr
        have hknil : ck.key = [] := List.eq_nil_of_length_eq_zero hck0
        have hp3 : pa3 = pa2 := by simp [pa3, optCkCost, vecU8Cost, hck, hck0]
        have hs3 : sa3 = sa2 := by simp [sa3, optCkCost, vecU8Cost, hck, hck0]
        have hck_e : emp ⊢ ClonedOptCkParts block (BitVec.ofNat 64 ck.key.length) 1#64 ck.index ch.chainKey := by
          rw [hck]; dsimp only [ClonedOptCkParts]
          rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj, hknil]; exact clonedVecParts_empty block
        ir_enter; ir_steps
        rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
        by_cases hm0 : ch.messageKeys.length = 0
        · ir_branch hbr2; · exfalso; simp [hm0] at hbr2
          have hk := hblk_mks o1 o2 1#64 (BitVec.ofNat 64 ck.key.length)
            (BitVec.zeroExtend 64 ck.index) x0c
          simp only [hm0, ↓reduceIte, ze64_trunc32] at hk ⊢
          refine hk.conseq ?_; dsimp only [SrcAll]; rw [hck, hp3, hs3, ← emp_sepConj (heap pa2 sa2)]
          sep_rw [hpackCk, hck_e]; simp only [hck, hm0, hck0]; sep_perm
        · ir_branch hbr2; swap
          · exfalso; simp only [bne_eq_false_iff_eq] at hbr2
            exact hm0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr2))
          have hk := hblk_mks o1 o2 1#64 (BitVec.ofNat 64 ck.key.length)
            (BitVec.zeroExtend 64 ck.index) x0c
          simp only [hm0, ↓reduceIte, ze64_trunc32] at hk ⊢
          refine hk.conseq ?_; dsimp only [SrcAll]; rw [hck, hp3, hs3, ← emp_sepConj (heap pa2 sa2)]
          sep_rw [hpackCk, hck_e]; simp only [hck, hck0]; sep_perm
      · ir_branch hbr; · exfalso; exact hck0 ((ofNat64_eq_zero_iff (by omega)).mp hbr)
        have hcCk_ne : cCk ≠ 0 := by omega
        simp only [hcCk_ne, ↓reduceIte] at hpackCk ⊢
        ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
        · ir_steps; ir_call (abiCallSpec 2 1
            (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots pa2 sa2 allocStackNeed))
          · let oCk := r0; ir_pure_left ⟨hockNe, _, _, hockBnd⟩; ir_steps
            ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact hockNe hoom
            ir_enter; ir_steps; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq ck.key))
            · ir_pure_left _; rw [ofNat64_toNat (by omega)] at hockBnd ⊢; ir_steps
              have hp3 : pa3 = pa2 - outerPhys ck.key.length := by simp [pa3, optCkCost, vecU8Cost, hck, hck0]
              have hs3 : sa3 = sa2 - outerSlots ck.key.length := by simp [sa3, optCkCost, vecU8Cost, hck, hck0]
              have hck_p : (ptsTo oCk .full ck.key ∗ block oCk ck.key.length) ⊢
                  ClonedOptCkParts block (BitVec.ofNat 64 ck.key.length) oCk ck.index ch.chainKey := by
                rw [hck]; dsimp only [ClonedOptCkParts]; rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]
                exact clonedVecParts_nonempty hck0 (by omega) hockNe hockBnd
              by_cases hm0 : ch.messageKeys.length = 0
              · ir_branch hbr2; · exfalso; simp [hm0] at hbr2
                ir_enter
                have hk := hblk_mks o1 o2 oCk (BitVec.ofNat 64 ck.key.length)
                  (BitVec.zeroExtend 64 ck.index) r0
                simp only [hm0, ↓reduceIte, ze64_trunc32] at hk ⊢
                refine hk.conseq ?_; dsimp only [SrcAll]; simp only [hck, hp3, hs3]
                sep_rw [hpackCk, hck_p]; simp only [hck, hm0]; sep_perm
              · ir_branch hbr2; swap
                · exfalso; simp only [bne_eq_false_iff_eq] at hbr2
                  exact hm0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr2))
                have hk := hblk_mks o1 o2 oCk (BitVec.ofNat 64 ck.key.length)
                  (BitVec.zeroExtend 64 ck.index) r0
                simp only [hm0, ↓reduceIte, ze64_trunc32] at hk ⊢
                refine hk.conseq ?_; dsimp only [SrcAll]; simp only [hck, hp3, hs3]
                sep_rw [hpackCk, hck_p]; simp only [hck]; sep_perm
            · exact ⟨ck.key, rfl⟩
            · rw [ofNat64_toNat (by omega)] at hockBnd; exact memcpy_u8_pure hckMax hockBnd (by omega)
          · exact ⟨pa2, sa2, rfl⟩
          · exact alloc_u8_pure_ir outerPhys outerSlots (by omega) hckMax
              (by dsimp only [pa2, pa1, optCkCost, vecU8Cost] at hpa0 ⊢; simp only [hck, hck0, ↓reduceIte] at hpa0 ⊢; omega)
              (by dsimp only [sa2, sa1, optCkCost, vecU8Cost] at hsa0 ⊢; simp only [hck, hck0, ↓reduceIte] at hsa0 ⊢; omega)
        · rfl
  -- Stage 2: senderRatchetKeyPrivate (Block 10 if empty, Block 3 -> 4 if nonempty)
  have hblk_srkPriv : ∀ o1 x0p,
      VDec.IR.IRReaches bug15ChainCloneIR callees ab post
        (if ch.senderRatchetKeyPrivate.length = 0 then 10 else 3)
        (if ch.senderRatchetKeyPrivate.length = 0 then
          [.i64 srcPtr, .i64 o1, .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length),
           .i64 sretPtr, .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .i64 x0p]
         else
          [.i64 srcPtr, .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
           .i64 o1, .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .i64 sretPtr])
        (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 140 ∗
         ClonedVecParts block o1 ch.senderRatchetKey ∗ SrcAll ∗ heap pa1 sa1) (tailPost := tPost) := by
    intro o1 x0p
    by_cases hp0 : ch.senderRatchetKeyPrivate.length = 0
    · simp only [hp0, ↓reduceIte]
      have hpnil : ch.senderRatchetKeyPrivate = [] := List.eq_nil_of_length_eq_zero hp0
      have hp2 : pa2 = pa1 := by simp [pa2, vecU8Cost, hp0]
      have hs2 : sa2 = sa1 := by simp [sa2, vecU8Cost, hp0]
      have hce : emp ⊢ ClonedVecParts block 1#64 ch.senderRatchetKeyPrivate :=
        hpnil ▸ clonedVecParts_empty block
      dsimp only [SrcAll]; cases hck : ch.chainKey with
      | none =>
        dsimp only [OptProtoChainKeyOwn]; ir_exists ckTail; ir_pure_left ⟨hsCk32, hckTail⟩
        ir_enter; ir_steps; ir_branch hbr; · exfalso; revert hbr; decide
        have hpk : (ptsToU64 (srcPtr + 72#64) dq vecNoneNicheWord ∗
            ptsTo (srcPtr + 72#64 + 8#64) dq ckTail) ⊢
            OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq none := by
          dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckTail)
          rw [pure_eq_emp ⟨hsCk32, hckTail⟩, emp_sepConj]; sep_perm
        rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
        have hk := hblk_ck o1 1#64 x0p; simp only [hck, hp0] at hk
        refine hk.conseq ?_; dsimp only [SrcAll]; rw [hck, hp2, hs2, ← emp_sepConj (heap pa1 sa1)]
        sep_rw [hpk, hce]; sep_perm
      | some ck =>
        dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
        ir_exists ckPad4; ir_pure_left ⟨hsCk32, hckPad4⟩
        ir_exists cCk; ir_exists bCk; ir_pure_left ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
        ir_enter; ir_steps; ir_branch hbr; swap
        · exfalso; rw [addPState_eq_zero_of_lt63 hcCk63] at hbr; exact Bool.noConfusion hbr
        have hpk : (ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 cCk) ∗
            ptsToU64 ((srcPtr + 72#64) + 8#64) dq bCk ∗
            ptsToU64 ((srcPtr + 72#64) + 16#64) dq (BitVec.ofNat 64 ck.key.length) ∗
            (if cCk = 0 then emp else ptsTo bCk dq ck.key ∗
              if dq = .full then ptsToUninit (bCk + BitVec.ofNat 64 ck.key.length) (cCk - ck.key.length) ∗
                srcBlock bCk cCk else emp) ∗
            ptsToU32 ((srcPtr + 72#64) + 24#64) dq ck.index ∗
            ptsTo ((srcPtr + 72#64) + 28#64) dq ckPad4) ⊢
            OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq (some ck) := by
          dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckPad4)
          rw [pure_eq_emp ⟨hsCk32, hckPad4⟩, emp_sepConj]
          sep_rw [pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 72#64) (bufPtr := bCk)
            (dq := dq) (cap := cCk) (bs := ck.key) ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩]; sep_perm
        rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
        have hk := hblk_ck o1 1#64 x0p; simp only [hck, hp0] at hk
        refine hk.conseq ?_; dsimp only [SrcAll]; rw [hck, hp2, hs2, ← emp_sepConj (heap pa1 sa1)]
        sep_rw [hpk, hce]; sep_perm
    · simp only [hp0, ↓reduceIte]
      have hc2_ne : c2 ≠ 0 := by omega
      dsimp only [SrcAll, Src12]; simp only [hc2_ne, ↓reduceIte]
      ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
      · ir_steps; ir_call (abiCallSpec 2 1
          (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots pa1 sa1 allocStackNeed))
        · let o2 := r0; ir_pure_left ⟨ho2Ne, _, _, ho2Bnd⟩; ir_steps
          ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact ho2Ne hoom
          ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq ch.senderRatchetKeyPrivate))
          · ir_pure_left _; rw [ofNat64_toNat (by omega)] at ho2Bnd ⊢
            have hp2 : pa2 = pa1 - outerPhys ch.senderRatchetKeyPrivate.length := by simp [pa2, vecU8Cost, hp0]
            have hs2 : sa2 = sa1 - outerSlots ch.senderRatchetKeyPrivate.length := by simp [sa2, vecU8Cost, hp0]
            have hcp := clonedVecParts_nonempty (block := block) (outBuf := o2) hp0 (by omega) ho2Ne ho2Bnd
            cases hck : ch.chainKey with
            | none =>
              dsimp only [OptProtoChainKeyOwn]; ir_exists ckTail; ir_pure_left ⟨hsCk32, hckTail⟩
              ir_steps; ir_branch hbr; swap; · exfalso; revert hbr; decide
              have hpk : (ptsToU64 (srcPtr + 72#64) dq vecNoneNicheWord ∗
                  ptsTo (srcPtr + 72#64 + 8#64) dq ckTail) ⊢
                  OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq none := by
                dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckTail)
                rw [pure_eq_emp ⟨hsCk32, hckTail⟩, emp_sepConj]; sep_perm
              have hk := hblk_ck o1 o2 r0; rw [hck] at hk; refine hk.conseq ?_
              dsimp only [SrcAll, Src12]; simp only [hck, hc2_ne, ↓reduceIte, hp2, hs2]
              sep_rw [hpk, hcp]; sep_perm
            | some ck =>
              dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
              ir_exists ckPad4; ir_pure_left ⟨hsCk32, hckPad4⟩
              ir_exists cCk; ir_exists bCk; ir_pure_left ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
              ir_steps; ir_branch hbr
              · exfalso; rw [addPState_eq_zero_of_lt63 hcCk63] at hbr; exact Bool.noConfusion hbr
              have hpk : (ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 cCk) ∗
                  ptsToU64 ((srcPtr + 72#64) + 8#64) dq bCk ∗
                  ptsToU64 ((srcPtr + 72#64) + 16#64) dq (BitVec.ofNat 64 ck.key.length) ∗
                  (if cCk = 0 then emp else ptsTo bCk dq ck.key ∗
                    if dq = .full then ptsToUninit (bCk + BitVec.ofNat 64 ck.key.length) (cCk - ck.key.length) ∗
                      srcBlock bCk cCk else emp) ∗
                  ptsToU32 ((srcPtr + 72#64) + 24#64) dq ck.index ∗
                  ptsTo ((srcPtr + 72#64) + 28#64) dq ckPad4) ⊢
                  OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq (some ck) := by
                dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckPad4)
                rw [pure_eq_emp ⟨hsCk32, hckPad4⟩, emp_sepConj]
                sep_rw [pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 72#64) (bufPtr := bCk)
                  (dq := dq) (cap := cCk) (bs := ck.key) ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩]; sep_perm
              have hk := hblk_ck o1 o2 r0; rw [hck] at hk; refine hk.conseq ?_
              dsimp only [SrcAll, Src12]; simp only [hck, hc2_ne, ↓reduceIte, hp2, hs2]
              sep_rw [hpk, hcp]; sep_perm
          · exact ⟨ch.senderRatchetKeyPrivate, rfl⟩
          · rw [ofNat64_toNat (by omega)] at ho2Bnd; exact memcpy_u8_pure hsrkPrivMax ho2Bnd (by omega)
        · exact ⟨pa1, sa1, rfl⟩
        · exact alloc_u8_pure_ir outerPhys outerSlots (by omega) hsrkPrivMax
            (by dsimp only [pa1, vecU8Cost] at hpa0 ⊢; simp only [hp0, ↓reduceIte] at hpa0 ⊢; omega)
            (by dsimp only [sa1, vecU8Cost] at hsa0 ⊢; simp only [hp0, ↓reduceIte] at hsa0 ⊢; omega)
      · rfl
  -- Stage 1: senderRatchetKey (Block 0 -> Block 9 if empty, Block 1 -> 2 if nonempty)
  ir_enter; ir_steps
  by_cases hs0 : ch.senderRatchetKey.length = 0
  · ir_branch hbr; swap; · exfalso; simp [hs0] at hbr
    have hsnil : ch.senderRatchetKey = [] := List.eq_nil_of_length_eq_zero hs0
    have hp1 : pa1 = physAvail := by simp [pa1, vecU8Cost, hs0]
    have hs1 : sa1 = slotsAvail := by simp [sa1, vecU8Cost, hs0]
    have hce : emp ⊢ ClonedVecParts block 1#64 ch.senderRatchetKey :=
      hsnil ▸ clonedVecParts_empty block
    ir_enter; ir_steps
    rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
    by_cases hp0 : ch.senderRatchetKeyPrivate.length = 0
    · ir_branch hbr2; · exfalso; simp [hp0] at hbr2
      have hk := hblk_srkPriv 1#64 sretPtr; simp only [hp0, hs0, ↓reduceIte] at hk ⊢
      refine hk.conseq ?_; dsimp only [SrcAll, Src12]
      rw [hp1, hs1, ← emp_sepConj (heap physAvail slotsAvail)]; simp only [hs0, hp0]; sep_rw [hce]; sep_perm
    · ir_branch hbr2; swap
      · exfalso; simp only [bne_eq_false_iff_eq] at hbr2
        exact hp0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr2))
      have hk := hblk_srkPriv 1#64 sretPtr; simp only [hp0, hs0, ↓reduceIte] at hk ⊢
      refine hk.conseq ?_; dsimp only [SrcAll, Src12]
      rw [hp1, hs1, ← emp_sepConj (heap physAvail slotsAvail)]; simp only [hs0]; sep_rw [hce]; sep_perm
  · ir_branch hbr; · exfalso; exact hs0 ((ofNat64_eq_zero_iff (by omega)).mp hbr)
    have hc1_ne : c1 ≠ 0 := by omega
    simp only [hc1_ne, ↓reduceIte]
    ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
    · ir_steps; ir_call (abiCallSpec 2 1
        (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots physAvail slotsAvail allocStackNeed))
      · let o1 := r0; ir_pure_left ⟨ho1Ne, _, _, ho1Bnd⟩; ir_steps
        ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact ho1Ne hoom
        ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq ch.senderRatchetKey))
        · ir_pure_left _; rw [ofNat64_toNat (by omega)] at ho1Bnd ⊢; ir_steps
          have hp1 : pa1 = physAvail - outerPhys ch.senderRatchetKey.length := by simp [pa1, vecU8Cost, hs0]
          have hs1 : sa1 = slotsAvail - outerSlots ch.senderRatchetKey.length := by simp [sa1, vecU8Cost, hs0]
          have hcp := clonedVecParts_nonempty (block := block) (outBuf := o1) hs0 (by omega) ho1Ne ho1Bnd
          by_cases hp0 : ch.senderRatchetKeyPrivate.length = 0
          · ir_branch hbr2; swap; · exfalso; simp [hp0] at hbr2
            have hk := hblk_srkPriv o1 r0; simp only [hp0, ↓reduceIte] at hk ⊢
            refine hk.conseq ?_; dsimp only [SrcAll, Src12]
            simp only [hc1_ne, hp0, ↓reduceIte, hp1, hs1]; sep_rw [hcp]; sep_perm
          · ir_branch hbr2; · exfalso; exact hp0 ((ofNat64_eq_zero_iff (by omega)).mp hbr2)
            have hk := hblk_srkPriv o1 r0; simp only [hp0, ↓reduceIte] at hk ⊢
            refine hk.conseq ?_; dsimp only [SrcAll, Src12]
            simp only [hc1_ne, ↓reduceIte, hp1, hs1]; sep_rw [hcp]; sep_perm
        · exact ⟨ch.senderRatchetKey, rfl⟩
        · rw [ofNat64_toNat (by omega)] at ho1Bnd; exact memcpy_u8_pure hsrkMax ho1Bnd (by omega)
      · exact ⟨physAvail, slotsAvail, rfl⟩
      · exact alloc_u8_pure_ir outerPhys outerSlots (by omega) hsrkMax
          (by dsimp only [vecU8Cost] at hpa0; simp only [hs0, ↓reduceIte] at hpa0; omega)
          (by dsimp only [vecU8Cost] at hsa0; simp only [hs0, ↓reduceIte] at hsa0; omega)
    · rfl

private theorem bug15_vecU8Cost_amortizedPhys (bs : List (BitVec 8)) :
    vecU8Cost LibsignalBinary.Proofs.Protocol.PoolAlloc1.amortizedAllocPhys bs =
      LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedVecClonePhys bs := by
  by_cases h0 : bs.length = 0 <;>
    simp [vecU8Cost, LibsignalBinary.Proofs.Common.PoolPotentialCoreClone.amortizedAllocPhys,
      LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedVecClonePhys, h0]

private theorem bug15_mkSliceCost_amortizedPhys : ∀ mks,
    mkSliceCost LibsignalBinary.Proofs.Protocol.PoolAlloc1.amortizedAllocPhys mks =
      LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedMkSliceClonePhys mks
  | [] => rfl
  | mk :: mks => by
    simp only [mkSliceCost, LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedMkSliceClonePhys,
      mkCost, LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedMkClonePhys,
      bug15_vecU8Cost_amortizedPhys, bug15_mkSliceCost_amortizedPhys mks]

private theorem bug15_vecU8Cost_std64 (bs : List (BitVec 8)) :
    vecU8Cost (fun n => 64 * mallocSlotsCost n) bs =
      64 * LibsignalBinary.Proofs.Protocol.SessionClone0.vecU8CloneSlotsCost bs := by
  by_cases h0 : bs.length = 0 <;>
    simp [vecU8Cost, LibsignalBinary.Proofs.Protocol.SessionClone0.vecU8CloneSlotsCost, h0]

private theorem bug15_vecU8Cost_amortizedSlots64 (bs : List (BitVec 8)) :
    vecU8Cost LibsignalBinary.Proofs.Protocol.PoolAlloc2a.amortizedAllocSlots64 bs =
      LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedVecCloneSlots64 bs := by
  by_cases h0 : bs.length = 0 <;>
    simp [vecU8Cost, LibsignalBinary.Proofs.Common.PoolPotentialCoreClone.amortizedAllocSlots64,
      LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedVecCloneSlots64, h0]

private theorem bug15_mkSliceCost_amortizedSlots64 : ∀ mks,
    mkSliceCost LibsignalBinary.Proofs.Protocol.PoolAlloc2a.amortizedAllocSlots64 mks =
      LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedMkSliceCloneSlots64 mks
  | [] => rfl
  | mk :: mks => by
    simp only [mkSliceCost, LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedMkSliceCloneSlots64,
      mkCost, LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedMkCloneSlots64,
      bug15_vecU8Cost_amortizedSlots64, bug15_mkSliceCost_amortizedSlots64 mks]

private theorem bug15_chainCost_amortizedPhys (ch : ProtoChainData) :
    chainCost mallocPhysCost LibsignalBinary.Proofs.Protocol.PoolAlloc1.amortizedAllocPhys ch =
      LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedProtoChainClonePhys ch := by
  dsimp only [chainCost, LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedProtoChainClonePhys,
    vecMkCost, LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedVecMkClonePhys,
    optCkCost, LibsignalBinary.Proofs.Protocol.SessionClone0.optChainKeyClonePhysCost]
  cases ch.chainKey <;>
    simp [vecU8Cost, LibsignalBinary.Proofs.Protocol.SessionClone0.vecU8ClonePhysCost,
      bug15_mkSliceCost_amortizedPhys]

private theorem bug15_chainCost_amortizedSlots64 (ch : ProtoChainData) :
    chainCost (fun n => 64 * mallocSlotsCost n)
        LibsignalBinary.Proofs.Protocol.PoolAlloc2a.amortizedAllocSlots64 ch =
      LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedProtoChainCloneSlots64 ch := by
  dsimp only [chainCost, LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedProtoChainCloneSlots64,
    vecMkCost, LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedVecMkCloneSlots64,
    optCkCost, LibsignalBinary.Proofs.Protocol.SessionClone0.optChainKeyCloneSlotsCost]
  cases ch.chainKey <;> simp [bug15_vecU8Cost_std64, bug15_mkSliceCost_amortizedSlots64]

/-- `CodecCloneHeap64`-instantiated amortized `Chain::clone` contract (`chainStack := 352`)
matching `LinkExtProtocol.cli_session_record_serialize_of_chain`'s `hchain` callback. -/
theorem bug15_chain_clone_cloneHeap_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (paFloor saFloor : Nat) (srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (remPhys remSlots64 : Nat)
    (hrtPl : RuntimePlacement pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hno_ven_ch : ∀ off, pl.veneerAt bug15ChainCloneAtom.id off = none)
    (hno_ven_mk : ∀ off, pl.veneerAt bug15MkCloneFullAtom.id off = none)
    (hcode_ch : ctx ⊢ CodeAtomLoaded bug15ChainCloneAtom pl)
    (hcode_mk : ctx ⊢ CodeAtomLoaded bug15MkCloneFullAtom pl)
    (hcode_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.atomAddr bug15ChainCloneAtom.id) ctx
      (LibsignalBinary.Proofs.Protocol.SessionClone1.protoChainCloneCostSpec
        (LibsignalBinary.Proofs.Protocol.PoolAlloc2.CodecCloneHeap64 γ pl paFloor saFloor)
        (MallocngBlock γ) srcBlock
        LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedProtoChainClonePhys
        LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedProtoChainCloneSlots64
        sretPtr srcPtr dq ch remPhys remSlots64 4880 352) := by
  have halloc_am := LibsignalBinary.Proofs.Protocol.PoolAlloc2.rust_alloc_amortized64_cloneHeap_in_runtime_ctx
    hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hrtPl hrt hm paFloor saFloor
  have h := bug15_chain_clone_unified_ok
    (LibsignalBinary.Proofs.Protocol.PoolAlloc2.CodecCloneHeap64 γ pl paFloor saFloor)
    (MallocngBlock γ) srcBlock 4880 mallocPhysCost (fun n => 64 * mallocSlotsCost n)
    LibsignalBinary.Proofs.Protocol.PoolAlloc1.amortizedAllocPhys
    LibsignalBinary.Proofs.Protocol.PoolAlloc2a.amortizedAllocSlots64
    sretPtr srcPtr dq ch remPhys remSlots64
    hrtPl hsym_mc hno_ven_ch hno_ven_mk hcode_ch hcode_mk hcode_mc hrt
    (fun pa sa => LibsignalBinary.Proofs.Common.PoolPotentialCoreClone.rdl_alloc_std64_of_amortized64
      (fun hp hs => LibsignalBinary.Proofs.Protocol.PoolAlloc2.codecCloneHeap64_mono γ pl
        (Nat.le_refl _) (Nat.le_refl _) hp hs)
      (halloc_am pa sa))
    halloc_am
  have heq : bug15ChainCloneCostSpec
      (LibsignalBinary.Proofs.Protocol.PoolAlloc2.CodecCloneHeap64 γ pl paFloor saFloor)
      (MallocngBlock γ) srcBlock
      (chainCost mallocPhysCost LibsignalBinary.Proofs.Protocol.PoolAlloc1.amortizedAllocPhys)
      (chainCost (fun n => 64 * mallocSlotsCost n)
        LibsignalBinary.Proofs.Protocol.PoolAlloc2a.amortizedAllocSlots64)
      sretPtr srcPtr dq ch remPhys remSlots64 4880 =
      LibsignalBinary.Proofs.Protocol.SessionClone1.protoChainCloneCostSpec
        (LibsignalBinary.Proofs.Protocol.PoolAlloc2.CodecCloneHeap64 γ pl paFloor saFloor)
        (MallocngBlock γ) srcBlock
        LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedProtoChainClonePhys
        LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedProtoChainCloneSlots64
        sretPtr srcPtr dq ch remPhys remSlots64 4880 352 := by
    dsimp only [bug15ChainCloneCostSpec,
      LibsignalBinary.Proofs.Protocol.SessionClone1.protoChainCloneCostSpec]
    rw [bug15_chainCost_amortizedPhys, bug15_chainCost_amortizedSlots64]
  exact heq ▸ h

end BugInjection.Proofs.Computational.SynSkipKey.Bug15ChainClone
