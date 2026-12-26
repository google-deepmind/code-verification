/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import

public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import

/-!
# Shared Byte-Relocation, Clone Cost/Packer Helpers, & `protoChainCloneSpec` (`Cli.HandshakeClone0`)

Provides `RelocAt`, exact `ProtoChainData` / `ProtoSessionData` clone allocation cost models,
cloned-part packers, and `protoChainCloneSpec` for `Cli.Handshake*` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeClone0

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec Dfrac MachineRegs CalleeSavedPreserved SepProp Entails Reaches
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsToUninit_zero
  ptsTo_uninit_of_full sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left
  sepExists_sepConj_right sepImp_intro sepImp_mp pure_true pure_sepConj_elim_left sepConj_assoc
  emp_sepConj sepConj_emp sepConj_elim_left sepConj_mono_left sepConj_mono_right bupd_frame_r
  false_elim
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own ProtoMessageKeyData ProtoMessageKeySliceOwn
  VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn
  ProtoPendingKyberData OptPendingKyberOwn ProtoSessionData SessionStructureOwn
)

/-! ## 1. Shared Pure, Uninit, SIMD, & Byte-Relocation Helpers -/

export RatchetClone0 (SimdCsEq RelocAt ClonedVecParts)

theorem pure_eq_emp {P : Prop} (h : P) : (⌜P⌝ : SepProp) = emp := RatchetClone0.pure_eq_emp h
theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) : Reaches onExit pc R post := RatchetClone0.reaches_contradict_false hf
theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp} (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) : Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := RatchetClone0.reaches_pure_4th hk
theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp} (hperm : P ⊢ ptsToUninit addr len ∗ R) (hk : ∀ pad : List (BitVec 8), pad.length = len → Reaches onExit pc (ptsTo addr .full pad ∗ R) post) : Reaches onExit pc P post := RatchetClone0.reaches_mat_uninit addr len hperm hk
theorem reaches_forget_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {bs : List (BitVec 8)} (p : BitVec 64) (n : Nat) (hperm : P ⊢ ptsTo p .full bs ∗ R) (hlen : bs.length = n) {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) : Reaches onExit pc P post := RatchetClone0.reaches_forget_ptsTo p n hperm hlen hk
theorem reaches_merge_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) {post : BitVec 64 → SepProp} (hperm : P ⊢ (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R) (hk : Reaches onExit pc (ptsToUninit addr (m + n) ∗ R) post) : Reaches onExit pc P post := RatchetClone0.reaches_merge_uninit addr m n h hperm hk
theorem ptsToU64_pair_eq (addr v0 v1 : BitVec 64) : (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) = ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) := RatchetClone0.ptsToU64_pair_eq addr v0 v1
theorem ofNat64_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := RatchetClone0.ofNat64_toNat h
theorem ofNat64_eq_zero_iff {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := RatchetClone0.ofNat64_eq_zero_iff h
theorem ofNat64_add_one_ne_zero {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofNat 64 n + 1#64 == 0#64) = false := RatchetClone0.ofNat64_add_one_ne_zero h
theorem reaches_strip_alloc_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {o : BitVec 64} {n : Nat} {post : BitVec 64 → SepProp} (hperm : P ⊢ ⌜o ≠ 0#64 ∧ o.toNat % 16 = 0 ∧ o.toNat + n ≤ USER_VA_LIMIT ∧ o.toNat + n ≤ 2 ^ 64⌝ ∗ R) (hk : o ≠ 0#64 → o.toNat % 16 = 0 → o.toNat + n ≤ 2 ^ 64 → Reaches onExit pc R post) : Reaches onExit pc P post := RatchetClone0.reaches_strip_alloc_pure hperm hk
theorem simdCsEq_refl (r : MachineRegs) : SimdCsEq r r := RatchetClone0.simdCsEq_refl r
theorem simdCsEq_upd {r0 r1 r2 : MachineRegs} (h1 : SimdCsEq r0 r1) (hs : r1.simd = r2.simd) : SimdCsEq r0 r2 := RatchetClone0.simdCsEq_upd h1 hs
theorem simdCsEq_v8_15 {r0 r1 r2 : MachineRegs} (h1 : SimdCsEq r0 r1) (h8 : r2.simd.v8 = r1.simd.v8 := by rfl) (h9 : r2.simd.v9 = r1.simd.v9 := by rfl) (h10 : r2.simd.v10 = r1.simd.v10 := by rfl) (h11 : r2.simd.v11 = r1.simd.v11 := by rfl) (h12 : r2.simd.v12 = r1.simd.v12 := by rfl) (h13 : r2.simd.v13 = r1.simd.v13 := by rfl) (h14 : r2.simd.v14 = r1.simd.v14 := by rfl) (h15 : r2.simd.v15 = r1.simd.v15 := by rfl) : SimdCsEq r0 r2 := RatchetClone0.simdCsEq_v8_15 h1 h8 h9 h10 h11 h12 h13 h14 h15
theorem simdCsEq_step {r0 r1 r1' r2 : MachineRegs} (h1 : SimdCsEq r0 r1) (h2 : CalleeSavedPreserved r1' r2) (hs : r1.simd = r1'.simd := by rfl) : SimdCsEq r0 r2 := RatchetClone0.simdCsEq_step h1 h2 hs
theorem reloc_ptsTo (dq : Dfrac) (bs : List (BitVec 8)) : RelocAt (fun p => ptsTo p dq bs) dq bs.length := RatchetClone0.reloc_ptsTo dq bs
theorem reloc_pure {dq : Dfrac} {n : Nat} {P : BitVec 64 → SepProp} (h : RelocAt P dq n) : RelocAt (fun p => ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ P p) dq n := RatchetClone0.reloc_pure h
theorem reloc_exists {dq : Dfrac} {α : Sort _} {n : Nat} {F : α → BitVec 64 → SepProp} (h : ∀ x, RelocAt (F x) dq n) : RelocAt (fun p => ∃ₛ x, F x p) dq n := RatchetClone0.reloc_exists h
theorem reloc_pair {dq : Dfrac} {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp} (h1 : RelocAt P1 dq n1) (h2 : RelocAt P2 dq n2) : RelocAt (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) dq (n1 + n2) := RatchetClone0.reloc_pair h1 h2
theorem reloc_congr {dq : Dfrac} {n : Nat} {P Q : BitVec 64 → SepProp} (heq : ∀ p, P p = Q p) (h : RelocAt P dq n) : RelocAt Q dq n := RatchetClone0.reloc_congr heq h
theorem reloc_vecU8 (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs : List (BitVec 8)) : RelocAt (fun p => RustVecU8Own block p dq bs) dq 24 := RatchetClone0.reloc_vecU8 block dq bs
theorem reloc_vecMk (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (mks : List ProtoMessageKeyData) : RelocAt (fun p => VecProtoMessageKeyOwn block p dq mks) dq 24 := RatchetClone0.reloc_vecMk block dq mks
theorem reloc_vecChain (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (chs : List ProtoChainData) : RelocAt (fun p => VecProtoChainOwn block p dq chs) dq 24 := RatchetClone0.reloc_vecChain block dq chs
theorem reloc_niche (dq : Dfrac) (nTail : Nat) : RelocAt (fun p => ∃ₛ tail : List (BitVec 8), ⌜p.toNat + (8 + nTail) ≤ 2 ^ 64 ∧ tail.length = nTail⌝ ∗ ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail) dq (8 + nTail) := RatchetClone0.reloc_niche dq nTail
theorem reloc_optChainKey (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (opt : Option ProtoChainKeyData) : RelocAt (fun p => OptProtoChainKeyOwn block p dq opt) dq 32 := RatchetClone0.reloc_optChainKey block dq opt
theorem reloc_protoChain (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (ch : ProtoChainData) : RelocAt (fun p => ProtoChainOwn block p dq ch) dq 104 := RatchetClone0.reloc_protoChain block dq ch
theorem reloc_optChain (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (opt : Option ProtoChainData) : RelocAt (fun p => OptProtoChainOwn block p dq opt) dq 104 := RatchetClone0.reloc_optChain block dq opt
theorem reloc_optPendingPreKey (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (opt : Option ProtoPendingPreKeyData) : RelocAt (fun p => OptPendingPreKeyOwn block p dq opt) dq 48 := RatchetClone0.reloc_optPendingPreKey block dq opt
theorem reloc_optPendingKyber (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (opt : Option ProtoPendingKyberData) : RelocAt (fun p => OptPendingKyberOwn block p dq opt) dq 32 := RatchetClone0.reloc_optPendingKyber block dq opt
theorem uninit_of_reloc {n : Nat} {P : BitVec 64 → SepProp} (h : RelocAt P .full n) (p : BitVec 64) (hbnd : p.toNat + n ≤ 2 ^ 64) : P p ⊢ |==> ptsToUninit p n := RatchetClone0.uninit_of_reloc h p hbnd
theorem reaches_forget_reloc {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {Q R : SepProp} {n : Nat} {P : BitVec 64 → SepProp} (h : RelocAt P .full n) (p : BitVec 64) (hbnd : p.toNat + n ≤ 2 ^ 64) {post : BitVec 64 → SepProp} (hperm : Q ⊢ P p ∗ R) (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) : Reaches onExit pc Q post := RatchetClone0.reaches_forget_reloc h p hbnd hperm hk
theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := RatchetClone0.max_malloc_req_lt_pow63
theorem clonedVecParts_empty (block : BitVec 64 → Nat → SepProp) : emp ⊢ ClonedVecParts block 1#64 [] := RatchetClone0.clonedVecParts_empty block
theorem clonedVecParts_nonempty {block : BitVec 64 → Nat → SepProp} {outBuf : BitVec 64} {bs : List (BitVec 8)} (hne0 : bs.length ≠ 0) (h63 : bs.length < 2 ^ 63) (hne : outBuf ≠ 0#64) (hbnd : outBuf.toNat + bs.length ≤ 2 ^ 64) : (ptsTo outBuf .full bs ∗ block outBuf bs.length) ⊢ ClonedVecParts block outBuf bs := RatchetClone0.clonedVecParts_nonempty hne0 h63 hne hbnd
theorem pack_clonedVecParts {block : BitVec 64 → Nat → SepProp} {hdrPtr outBuf : BitVec 64} {bs : List (BitVec 8)} (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) : (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗ ptsToU64 (hdrPtr + 8#64) .full outBuf ∗ ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ClonedVecParts block outBuf bs) ⊢ RustVecU8Own block hdrPtr .full bs := RatchetClone0.pack_clonedVecParts hhdr
theorem pack_rustVecU8Src {block : BitVec 64 → Nat → SepProp} {ptr bufPtr : BitVec 64} {dq : Dfrac} {cap : Nat} {bs : List (BitVec 8)} (hp : ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) : (ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) dq bufPtr ∗ ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ if cap = 0 then emp else ptsTo bufPtr dq bs ∗ if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) ⊢ RustVecU8Own block ptr dq bs := RatchetClone0.pack_rustVecU8Src hp
theorem alloc_u8_pure {n pa sa : Nat} (hpos : 1 ≤ n) (hmax : n ≤ MAX_MALLOC_REQ) (hpa : mallocPhysCost n ≤ pa) (hsa : mallocSlotsCost n ≤ sa) : 1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ MAX_MALLOC_REQ ∧ (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧ (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 n).toNat ∧ mallocPhysCost (BitVec.ofNat 64 n).toNat ≤ pa ∧ mallocSlotsCost (BitVec.ofNat 64 n).toNat ≤ sa := RatchetClone0.alloc_u8_pure hpos hmax hpa hsa
theorem memcpy_u8_pure {n : Nat} {dst src : BitVec 64} (hmax : n ≤ MAX_MALLOC_REQ) (hdst : dst.toNat + n ≤ 2 ^ 64) (hsrc : src.toNat + n ≤ 2 ^ 64) : n = (BitVec.ofNat 64 n).toNat ∧ dst.toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 ∧ src.toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 := RatchetClone0.memcpy_u8_pure hmax hdst hsrc
theorem ite_true_of {c : Prop} [Decidable c] {α : Sort _} {t e : α} (h : c) : (if c then t else e) = t := RatchetClone0.ite_true_of h

@[expose] def vecU8ClonePhysCost (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else mallocPhysCost bs.length


@[expose] def vecU8CloneSlotsCost (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else mallocSlotsCost bs.length


@[expose] def mkClonePhysCost (mk : ProtoMessageKeyData) : Nat :=
  vecU8ClonePhysCost mk.cipherKey + vecU8ClonePhysCost mk.macKey +
  vecU8ClonePhysCost mk.iv + vecU8ClonePhysCost mk.seed


@[expose] def mkCloneSlotsCost (mk : ProtoMessageKeyData) : Nat :=
  vecU8CloneSlotsCost mk.cipherKey + vecU8CloneSlotsCost mk.macKey +
  vecU8CloneSlotsCost mk.iv + vecU8CloneSlotsCost mk.seed


@[expose] def mkSliceClonePhysCost : List ProtoMessageKeyData → Nat
  | [] => 0
  | mk :: mks => mkClonePhysCost mk + mkSliceClonePhysCost mks


@[expose] def mkSliceCloneSlotsCost : List ProtoMessageKeyData → Nat
  | [] => 0
  | mk :: mks => mkCloneSlotsCost mk + mkSliceCloneSlotsCost mks


@[expose] def vecMkClonePhysCost (mks : List ProtoMessageKeyData) : Nat :=
  if mks.length = 0 then 0 else mallocPhysCost (104 * mks.length) + mkSliceClonePhysCost mks


@[expose] def vecMkCloneSlotsCost (mks : List ProtoMessageKeyData) : Nat :=
  if mks.length = 0 then 0 else mallocSlotsCost (104 * mks.length) + mkSliceCloneSlotsCost mks


@[expose] def optChainKeyClonePhysCost : Option ProtoChainKeyData → Nat
  | none => 0
  | some ck => vecU8ClonePhysCost ck.key


@[expose] def optChainKeyCloneSlotsCost : Option ProtoChainKeyData → Nat
  | none => 0
  | some ck => vecU8CloneSlotsCost ck.key


@[expose] def protoChainClonePhysCost (ch : ProtoChainData) : Nat :=
  vecU8ClonePhysCost ch.senderRatchetKey + vecU8ClonePhysCost ch.senderRatchetKeyPrivate +
  optChainKeyClonePhysCost ch.chainKey + vecMkClonePhysCost ch.messageKeys


@[expose] def protoChainCloneSlotsCost (ch : ProtoChainData) : Nat :=
  vecU8CloneSlotsCost ch.senderRatchetKey + vecU8CloneSlotsCost ch.senderRatchetKeyPrivate +
  optChainKeyCloneSlotsCost ch.chainKey + vecMkCloneSlotsCost ch.messageKeys


@[expose] def ProtoMessageKeyCloneBounded (mk : ProtoMessageKeyData) : Prop :=
  mk.cipherKey.length ≤ MAX_MALLOC_REQ ∧ mk.macKey.length ≤ MAX_MALLOC_REQ ∧
  mk.iv.length ≤ MAX_MALLOC_REQ ∧ mk.seed.length ≤ MAX_MALLOC_REQ


@[expose] def ProtoChainCloneBounded (ch : ProtoChainData) : Prop :=
  ch.senderRatchetKey.length ≤ MAX_MALLOC_REQ ∧ ch.senderRatchetKeyPrivate.length ≤ MAX_MALLOC_REQ ∧
  (match ch.chainKey with | none => True | some ck => ck.key.length ≤ MAX_MALLOC_REQ) ∧
  104 * ch.messageKeys.length ≤ MAX_MALLOC_REQ ∧ (∀ mk ∈ ch.messageKeys, ProtoMessageKeyCloneBounded mk)


@[expose] def optChainClonePhysCost : Option ProtoChainData → Nat
  | none => 0
  | some ch => protoChainClonePhysCost ch


@[expose] def optChainCloneSlotsCost : Option ProtoChainData → Nat
  | none => 0
  | some ch => protoChainCloneSlotsCost ch


@[expose] def chainSliceClonePhysCost : List ProtoChainData → Nat
  | [] => 0
  | ch :: chs => protoChainClonePhysCost ch + chainSliceClonePhysCost chs


@[expose] def chainSliceCloneSlotsCost : List ProtoChainData → Nat
  | [] => 0
  | ch :: chs => protoChainCloneSlotsCost ch + chainSliceCloneSlotsCost chs


@[expose] def vecChainClonePhysCost (chs : List ProtoChainData) : Nat :=
  if chs.length = 0 then 0 else mallocPhysCost (104 * chs.length) + chainSliceClonePhysCost chs


@[expose] def vecChainCloneSlotsCost (chs : List ProtoChainData) : Nat :=
  if chs.length = 0 then 0 else mallocSlotsCost (104 * chs.length) + chainSliceCloneSlotsCost chs


@[expose] def optPendingPreKeyClonePhysCost : Option ProtoPendingPreKeyData → Nat
  | none => 0
  | some p => vecU8ClonePhysCost p.baseKey


@[expose] def optPendingPreKeyCloneSlotsCost : Option ProtoPendingPreKeyData → Nat
  | none => 0
  | some p => vecU8CloneSlotsCost p.baseKey


@[expose] def optPendingKyberClonePhysCost : Option ProtoPendingKyberData → Nat
  | none => 0
  | some p => vecU8ClonePhysCost p.ciphertext


@[expose] def optPendingKyberCloneSlotsCost : Option ProtoPendingKyberData → Nat
  | none => 0
  | some p => vecU8CloneSlotsCost p.ciphertext


@[expose] def sessionStructureClonePhysCost (sd : ProtoSessionData) : Nat :=
  vecU8ClonePhysCost sd.localIdentityPublic + vecU8ClonePhysCost sd.remoteIdentityPublic +
  vecU8ClonePhysCost sd.rootKey + optChainClonePhysCost sd.senderChain +
  vecChainClonePhysCost sd.receiverChains + optPendingPreKeyClonePhysCost sd.pendingPreKey +
  optPendingKyberClonePhysCost sd.pendingKyberPreKey + vecU8ClonePhysCost sd.aliceBaseKey +
  vecU8ClonePhysCost sd.pqRatchetState


@[expose] def sessionStructureCloneSlotsCost (sd : ProtoSessionData) : Nat :=
  vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic +
  vecU8CloneSlotsCost sd.rootKey + optChainCloneSlotsCost sd.senderChain +
  vecChainCloneSlotsCost sd.receiverChains + optPendingPreKeyCloneSlotsCost sd.pendingPreKey +
  optPendingKyberCloneSlotsCost sd.pendingKyberPreKey + vecU8CloneSlotsCost sd.aliceBaseKey +
  vecU8CloneSlotsCost sd.pqRatchetState


@[expose] def SessionStructureCloneBounded (sd : ProtoSessionData) : Prop :=
  sd.localIdentityPublic.length ≤ MAX_MALLOC_REQ ∧ sd.remoteIdentityPublic.length ≤ MAX_MALLOC_REQ ∧
  sd.rootKey.length ≤ MAX_MALLOC_REQ ∧
  (match sd.senderChain with | none => True | some ch => ProtoChainCloneBounded ch) ∧
  104 * sd.receiverChains.length ≤ MAX_MALLOC_REQ ∧ (∀ ch ∈ sd.receiverChains, ProtoChainCloneBounded ch) ∧
  (match sd.pendingPreKey with | none => True | some p => p.baseKey.length ≤ MAX_MALLOC_REQ) ∧
  (match sd.pendingKyberPreKey with | none => True | some p => p.ciphertext.length ≤ MAX_MALLOC_REQ) ∧
  sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ ∧ sd.pqRatchetState.length ≤ MAX_MALLOC_REQ


@[expose] def protoChainCloneSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 208 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      ProtoChainCloneBounded ch ∧ protoChainClonePhysCost ch ≤ physAvail ∧
      protoChainCloneSlotsCost ch ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoChainOwn dstBlock sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗
    heap (physAvail - protoChainClonePhysCost ch) (slotsAvail - protoChainCloneSlotsCost ch)


#derive_abi_frames protoChainCloneSpec


end LibsignalBinary.Proofs.Cli.HandshakeClone0
