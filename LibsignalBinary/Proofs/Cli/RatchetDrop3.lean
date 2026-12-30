/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDrop1 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5RatchetDrop31Decomp
import GeneratedLean.VDec.CliV5RatchetDrop32Decomp
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# CLI Ratchet Drop Glue Proofs (Part 3: `ProtoChain` and `SessionStructure`)

ProofLib V5 (`v0.92.0`) machine-code proofs for the Rust compiler-generated drop glues
`drop_in_place<Chain>` (`dropChainAtom`, via `CliV5RatchetDrop32Decomp`) and
`drop_in_place<SessionStructure>` (`dropSessionStructureAtom`, via `CliV5RatchetDrop31Decomp`).
-/

namespace LibsignalBinary.Proofs.Cli.RatchetDrop3

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own
  ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn
  ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn OptProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn
  ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliRatchetDecryptLoadedCtx
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  dropChainAtom dropSessionStructureAtom
  ctx_drop_chain_code ctx_drop_ss_code rd_ctx_drop_chain_code rd_ctx_drop_ss_code
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec dealloc_no_refund_in_hrm_ctx
)

public section

/-- Bundled runtime dependencies for the drop-glue code proofs (no veneers + dealloc). -/
structure DropDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (freeStackNeed : Nat) : Prop where
  no_veneers : ∀ id off, pl.veneerAt id off = none
  dealloc : ∀ ptr req pa sa,
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec heap block ptr req pa sa freeStackNeed)

@[expose] def dropGlueChainSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (ch : ProtoChainData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ ProtoChainOwn block selfPtr .full ch ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 104 ∗ heap physAvail slotsAvail

@[expose] def dropGlueSessionStructureSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (sd : ProtoSessionData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ SessionStructureOwn block selfPtr .full sd ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 344 ∗ heap physAvail slotsAvail

end

/-! ### Private `|==>` / `ptsToUninit` & Arithmetic Helpers -/

private theorem abiCallOk_bupd_post {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AtomSep.AbiFlavor}
    (h : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := spec.pre
        post := fun rb0 rb' => |==> spec.post rb0 rb' } flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  refine AtomSep.Reaches.bupd_post ?_
  refine AtomSep.Reaches.conseq (Entails.refl _) (fun _ => ?_) (h rb cap hsp hcap)
  ipm enter as [pure hpc, exists rb', [pure hcs, hregs, hstk, hpost]]
  ipm update hp from hyp hpost
  ipm update intro
  ipm goal split
  · exact hpc
  · ipm goal exists rb'
    ipm goal split
    · exact hcs
    · ipm frame!

private theorem bupd_uninit_u64 (p : BitVec 64) (v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 :=
  ProofLib.Arm64.V5.ptsToU64_to_uninit p v

private theorem bupd_uninit_u32 (p : BitVec 64) (v : BitVec 32) :
    ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 :=
  ProofLib.Arm64.V5.ptsToU32_to_uninit p v

private theorem bupd_uninit_bytes {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
  AtomSep.stackFrame_ptsTo_to_uninit_len hlen

private theorem bupd_uninit_triple64 (p a b c : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ ptsToU64 (p + 16#64) .full c) ⊢
      |==> ptsToUninit p 24 := by
  ipm enter as [h0, h1, h2]
  ipm update u0 consuming h0 by (bupd_uninit_u64 p a)
  ipm update u1 consuming h1 by (bupd_uninit_u64 (p + 8#64) b)
  ipm update u2 consuming h2 by (bupd_uninit_u64 (p + 16#64) c)
  ipm have u01 := combine [u0, u1]
  ipm have u := combine [u01, u2]
  ipm update intro
  ipm goal exact u

private theorem bupd_uninit_vec_for_dealloc (block : BitVec 64 → Nat → SepProp)
    (buf : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hlt : cap < 2 ^ 64) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
      block buf cap) ⊢
      |==> (ptsToUninit buf (BitVec.ofNat 64 cap).toNat ∗
        block buf (BitVec.ofNat 64 cap).toNat) := by
  have hcapEq : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  rw [hcapEq]
  ipm enter as [h0, h1, h2]
  ipm update u0 consuming h0 by (bupd_uninit_bytes rfl)
  ipm have u := combine [u0, h1]
  have hadd : bs.length + (cap - bs.length) = cap := Nat.add_sub_of_le hle
  rw [hadd]
  ipm update intro
  ipm frame!

private theorem rustVecU8Own_unfold (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢
      AtomSep.sepExists fun cap => AtomSep.sepExists fun bufPtr =>
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
            bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
          ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (p + 8#64) .full bufPtr ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          if cap = 0 then emp
          else ptsTo bufPtr .full bs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
            block bufPtr cap := by
  dsimp only [RustVecU8Own]; simp only [↓reduceIte]; exact Entails.rfl

private theorem bupd_uninit_u32_pad4 (p : BitVec 64) (v : BitVec 32) {pad : List (BitVec 8)}
    (hpad : pad.length = 4) :
    (ptsToU32 p .full v ∗ ptsTo (p + 4#64) .full pad) ⊢ |==> ptsToUninit p 8 := by
  ipm enter as [h0, h1]
  ipm update u0 consuming h0 by (bupd_uninit_u32 p v)
  ipm update u1 consuming h1 by (bupd_uninit_bytes hpad)
  ipm have u := combine [u0, u1]
  ipm update intro
  ipm goal exact u

private theorem bupd_uninit_four_u32 (p : BitVec 64) (v0 v1 v2 v3 : BitVec 32) :
    (ptsToU32 p .full v0 ∗ ptsToU32 (p + 4#64) .full v1 ∗
      ptsToU32 (p + 8#64) .full v2 ∗ ptsToU32 (p + 12#64) .full v3) ⊢ |==> ptsToUninit p 16 := by
  ipm enter as [h0, h1, h2, h3]
  ipm update u0 consuming h0 by (bupd_uninit_u32 p v0)
  ipm update u1 consuming h1 by (bupd_uninit_u32 (p + 4#64) v1)
  ipm update u2 consuming h2 by (bupd_uninit_u32 (p + 8#64) v2)
  ipm update u3 consuming h3 by (bupd_uninit_u32 (p + 12#64) v3)
  ipm have u01 := combine [u0, u1]
  ipm have u012 := combine [u01, u2]
  ipm have u := combine [u012, u3]
  ipm update intro
  ipm goal exact u

private theorem bupd_uninit_niche (p : BitVec 64) {tail : List (BitVec 8)} {n : Nat}
    (ht : tail.length = n) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> ptsToUninit p (8 + n) := by
  ipm enter as [h0, h1]
  ipm update u0 consuming h0 by (bupd_uninit_u64 p vecNoneNicheWord)
  ipm update u1 consuming h1 by (bupd_uninit_bytes ht)
  ipm have u := combine [u0, u1]
  ipm update intro
  ipm goal exact u

private theorem bupd_uninit_ppk_tail (p : BitVec 64) (optId : Option (BitVec 32))
    (ts : BitVec 64) (spkId : BitVec 32) {padEnd : List (BitVec 8)} (hpadEnd : padEnd.length = 4) :
    ((match optId with
      | none =>
        ∃ₛ padId : List (BitVec 8),
          ⌜padId.length = 4⌝ ∗ ptsToU32 (p + 24#64) .full 0#32 ∗ ptsTo (p + 28#64) .full padId
      | some id =>
        ptsToU32 (p + 24#64) .full 1#32 ∗ ptsToU32 (p + 28#64) .full id) ∗
      ptsToU64 (p + 32#64) .full ts ∗ ptsToU32 (p + 40#64) .full spkId ∗
      ptsTo (p + 44#64) .full padEnd) ⊢ |==> ptsToUninit (p + 24#64) 24 := by
  have ha28 : p + 24#64 + 4#64 = p + 28#64 := by bv_omega
  have ha32 : p + 24#64 + 8#64 = p + 32#64 := by bv_omega
  have ha40 : p + 24#64 + 16#64 = p + 40#64 := by bv_omega
  have ha44 : p + 24#64 + 20#64 = p + 44#64 := by bv_omega
  cases optId with
  | none =>
    ipm enter as [[exists padId, [pure hp, h0, h1]], h2, h3, h4]
    ipm update u0 consuming h0 by (bupd_uninit_u32 (p + 24#64) 0#32)
    ipm update u1 consuming h1 by (bupd_uninit_bytes hp)
    ipm update u2 consuming h2 by (bupd_uninit_u64 (p + 32#64) ts)
    ipm update u3 consuming h3 by (bupd_uninit_u32 (p + 40#64) spkId)
    ipm update u4 consuming h4 by (bupd_uninit_bytes hpadEnd)
    rw [← ha28, ← ha32, ← ha40, ← ha44]
    ipm have u01 := combine [u0, u1]
    ipm have u012 := combine [u01, u2]
    ipm have u0123 := combine [u012, u3]
    ipm have u := combine [u0123, u4]
    ipm update intro
    ipm goal exact u
  | some id =>
    ipm enter as [[h0, h1], h2, h3, h4]
    ipm update u0 consuming h0 by (bupd_uninit_u32 (p + 24#64) 1#32)
    ipm update u1 consuming h1 by (bupd_uninit_u32 (p + 28#64) id)
    ipm update u2 consuming h2 by (bupd_uninit_u64 (p + 32#64) ts)
    ipm update u3 consuming h3 by (bupd_uninit_u32 (p + 40#64) spkId)
    ipm update u4 consuming h4 by (bupd_uninit_bytes hpadEnd)
    rw [← ha28, ← ha32, ← ha40, ← ha44]
    ipm have u01 := combine [u0, u1]
    ipm have u012 := combine [u01, u2]
    ipm have u0123 := combine [u012, u3]
    ipm have u := combine [u0123, u4]
    ipm update intro
    ipm goal exact u

private theorem bupd_combine_two (p : BitVec 64) (n1 n2 : Nat) :
    ((|==> ptsToUninit p n1) ∗ (|==> ptsToUninit (p + BitVec.ofNat 64 n1) n2)) ⊢
      |==> ptsToUninit p (n1 + n2) := by
  ipm enter as [b0, b1]
  ipm update u0 from hyp b0
  ipm update u1 from hyp b1
  ipm have u := combine [u0, u1]
  ipm update intro
  ipm goal exact u

private theorem bupd_uninit_mk_merge (p : BitVec 64) :
    ((|==> ptsToUninit p 24) ∗ (|==> ptsToUninit (p + 24#64) 24) ∗
      (|==> ptsToUninit (p + 48#64) 24) ∗ (|==> ptsToUninit (p + 72#64) 24) ∗
      (|==> ptsToUninit (p + 96#64) 8)) ⊢ |==> ptsToUninit p 104 := by
  ipm enter as [b0, b1, b2, b3, b4]
  ipm update u0 from hyp b0
  ipm update u1 from hyp b1
  ipm update u2 from hyp b2
  ipm update u3 from hyp b3
  ipm update u4 from hyp b4
  ipm have u01 := combine [u0, u1]
  ipm have u012 := combine [u01, u2]
  ipm have u0123 := combine [u012, u3]
  ipm have u := combine [u0123, u4]
  ipm update intro
  ipm goal exact u

private theorem bupd_uninit_chain_merge (p : BitVec 64) :
    ((|==> ptsToUninit p 24) ∗ (|==> ptsToUninit (p + 24#64) 24) ∗
      (|==> ptsToUninit (p + 48#64) 24) ∗ (|==> ptsToUninit (p + 72#64) 32)) ⊢
      |==> ptsToUninit p 104 := by
  ipm enter as [b0, b1, b2, b3]
  ipm update u0 from hyp b0
  ipm update u1 from hyp b1
  ipm update u2 from hyp b2
  ipm update u3 from hyp b3
  ipm have u01 := combine [u0, u1]
  ipm have u012 := combine [u01, u2]
  ipm have u := combine [u012, u3]
  ipm update intro
  ipm goal exact u

private theorem bupd_uninit_ss_merge (p : BitVec 64) :
    ((|==> ptsToUninit p 24) ∗ (|==> ptsToUninit (p + 0x18#64) 24) ∗
      (|==> ptsToUninit (p + 0x30#64) 24) ∗ (|==> ptsToUninit (p + 0x48#64) 24) ∗
      (|==> ptsToUninit (p + 0x60#64) 24) ∗ (|==> ptsToUninit (p + 0x78#64) 24) ∗
      (|==> ptsToUninit (p + 0x90#64) 104) ∗ (|==> ptsToUninit (p + 0xf8#64) 48) ∗
      (|==> ptsToUninit (p + 0x128#64) 32) ∗ (|==> ptsToUninit (p + 0x148#64) 16)) ⊢
      |==> ptsToUninit p 344 := by
  ipm enter as [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]
  ipm update u0 from hyp b0
  ipm update u1 from hyp b1
  ipm update u2 from hyp b2
  ipm update u3 from hyp b3
  ipm update u4 from hyp b4
  ipm update u5 from hyp b5
  ipm update u6 from hyp b6
  ipm update u7 from hyp b7
  ipm update u8 from hyp b8
  ipm update u9 from hyp b9
  ipm have a0 := combine [u0, u1]
  ipm have a1 := combine [a0, u2]
  ipm have a2 := combine [a1, u3]
  ipm have a3 := combine [a2, u4]
  ipm have a4 := combine [a3, u5]
  ipm have a5 := combine [a4, u6]
  ipm have a6 := combine [a5, u7]
  ipm have a7 := combine [a6, u8]
  ipm have a8 := combine [a7, u9]
  ipm update intro
  ipm goal exact a8

private theorem ofNat64_beq_zero_iff {n : Nat} (h63 : n < 2 ^ 63) :
    (BitVec.ofNat 64 n == 0#64) = decide (n = 0) := by
  cases h : decide (n = 0) with
  | true =>
    have hn : n = 0 := of_decide_eq_true h
    subst hn; rfl
  | false =>
    have hn : n ≠ 0 := of_decide_eq_false h
    simp only [beq_eq_false_iff_ne]
    intro heq
    have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at hto
    have : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
    omega

private theorem slt_one_of_lt_pow63 {cap : Nat} (h63 : cap < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 cap) 1#64 = decide (cap = 0) := by
  have hto : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h1 : (BitVec.ofNat 64 cap).toInt = (cap : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hto]; split <;> omega
  rw [BitVec.slt, h1]
  have h1i : (1#64 : BitVec 64).toInt = 1 := by decide +kernel
  rw [h1i]
  by_cases hc : cap = 0
  · subst hc; decide +kernel
  · simp [hc]

private theorem slt_one_niche : BitVec.slt vecNoneNicheWord 1#64 = true := by decide +kernel

private theorem niche_add_one_eq_zero : (vecNoneNicheWord + 1#64 == 0#64) = true := by decide +kernel

private theorem add_one_beq_zero_of_lt_pow63 {n : Nat} (h63 : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  simp only [beq_eq_false_iff_ne]
  intro heq
  have hto := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hto
  have hm1 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  omega

private theorem ofNat64_mul104_toNat {cap : Nat} (h104 : 104 * cap < 2 ^ 63) :
    (0x68#64 * BitVec.ofNat 64 cap).toNat = 104 * cap := by
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  have hm1 : cap % 2 ^ 64 = cap := Nat.mod_eq_of_lt (by omega)
  rw [hm1]
  exact Nat.mod_eq_of_lt (by omega)

private theorem ofNat64_succ2_ne_one {k : Nat} (h63 : k + 2 < 2 ^ 63) :
    (BitVec.ofNat 64 (k + 2) == 1#64) = false := by
  simp only [beq_eq_false_iff_ne]
  intro heq
  have hto := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at hto
  have hm : (k + 2) % 2 ^ 64 = k + 2 := Nat.mod_eq_of_lt (by omega)
  omega

private theorem ofNat64_succ2_sub_one {k : Nat} :
    BitVec.ofNat 64 (k + 2) - 1#64 = BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem dealloc_poly_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : DropDeps onExit pl ctx m.Heap m.Block m.freeStackNeed) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      { stackNeed := m.freeStackNeed
        pre := fun rb =>
          ⌜rb.x0 = rb.x0 ∧ rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 rb.x1.toNat ∗
          m.Block rb.x0 rb.x1.toNat ∗ m.Heap pa sa
        post := fun _ _ => m.Heap pa sa } :=
  fun rb0 hsp => hpl.dealloc rb0.x0 rb0.x1.toNat pa sa rb0 hsp

private def drop3DeallocCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {ccTable : ProofLib.V4.CallConvTable ProofLib.Arm64.V4.Arm64Loc}
    (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : DropDeps onExit pl ctx m.Heap m.Block m.freeStackNeed)
    (hCc : ccTable.lookup 1 = some (ProofLib.Arm64.V4.aapcs64CallConv 3 0 0 0 false) := by decide +kernel) :
    ProofLib.Arm64.V5.Arm64ExtCallee onExit ctx ccTable .sysv :=
  ProofLib.Arm64.V5.Arm64ExtCallee.ofAbiCallOk 0 1 3 0
    (pl.symAddr rustDeallocSym)
    (fun xs => match xs with
      | [ptr, sz, _] =>
        ⌜ptr = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr sz.toNat ∗
        m.Block ptr sz.toNat ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ => m.Heap pa sa)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (dealloc_poly_ok m pa sa hpl)
    hCc

/-! ### Part 1: `drop_in_place<Chain>` (`CliV5RatchetDrop32Decomp`) -/

private theorem drop_chain_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (x0 : BitVec 64) (ch : ProtoChainData) (pa sa : Nat)
    (hpl : DropDeps onExit pl ctx m.Heap m.Block m.freeStackNeed) :
    open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5 in
    (ctx ∗ ProtoChainOwn m.Block x0 .full ch ∗ m.Heap pa sa) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf 1 0
          GeneratedLean.VDec.CliV5RatchetDrop32Decomp.cliRatchetDrop32_l2
          (FrameChunksAbLayout
            GeneratedLean.VDec.CliV5RatchetDrop32Decomp.cliRatchetDrop32_hints.frameSize
            GeneratedLean.VDec.CliV5RatchetDrop32Decomp.cliRatchetDrop32_hints.chunks))
        (Arm64ExtCallee.envCtxOf 1 (pl.atomAddr dropChainAtom.id)
          [drop3DeallocCallee (ccTable := GeneratedLean.VDec.CliV5RatchetDrop32Decomp.cliRatchetDrop32_ccTable)
            m pa sa hpl])
        { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 [Val.int .w64 x0]
        (fun rets => matchGprList 0 rets fun _ => |==> (ptsToUninit x0 104 ∗ m.Heap pa sa)) := by
  open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5 in
  prog_inline
  intro ab _
  let cDealloc := drop3DeallocCallee
    (ccTable := GeneratedLean.VDec.CliV5RatchetDrop32Decomp.cliRatchetDrop32_ccTable) m pa sa hpl
  let bctx : MidBlockCtx arm64V4Arch .erased :=
    { prog := Arm64ExtCallee.progOf 1 0
        GeneratedLean.VDec.CliV5RatchetDrop32Decomp.cliRatchetDrop32_l2
        (FrameChunksAbLayout
          GeneratedLean.VDec.CliV5RatchetDrop32Decomp.cliRatchetDrop32_hints.frameSize
          GeneratedLean.VDec.CliV5RatchetDrop32Decomp.cliRatchetDrop32_hints.chunks)
      ext := Arm64ExtCallee.envCtxOf 1 (pl.atomAddr dropChainAtom.id) [cDealloc]
      cfg := { tlsBase := 0#64 }
      onExit := fun o _ => onExit o
      fn := GeneratedLean.VDec.CliV5RatchetDrop32Decomp.cliRatchetDrop32_l2
      ab := ab
      post := fun rets => matchGprList 0 rets fun _ => |==> (ptsToUninit x0 104 ∗ m.Heap pa sa) }
  -- Block 17: dealloc backing buffer of ch.messageKeys (if cap ≠ 0) -> Block 19
  have hblk17 : ∀ (cap : Nat) (bufPtr : BitVec 64),
      ch.messageKeys.length ≤ cap → cap < 2 ^ 63 → 104 * cap < 2 ^ 63 → bufPtr ≠ 0#64 →
      (ctx ∗ (|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 24#64) 24) ∗
        ptsToU64 (x0 + 48#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (x0 + 56#64) .full bufPtr ∗
        ptsToU64 (x0 + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        (if cap = 0 then emp
         else (|==> ptsToUninit bufPtr (104 * ch.messageKeys.length)) ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * ch.messageKeys.length))
             (104 * (cap - ch.messageKeys.length)) ∗
           m.Block bufPtr (104 * cap)) ∗
        (|==> ptsToUninit (x0 + 72#64) 32) ∗ m.Heap pa sa) ⊢
        bctx.wpBlk 17 [Val.int .w64 x0, Val.int .w64 bufPtr] := by
    intro cap bufPtr hle h63 h104 hnz
    have ha38 : x0 + 48#64 + 8#64 = x0 + 56#64 := by bv_omega
    have ha40 : x0 + 48#64 + 16#64 = x0 + 64#64 := by bv_omega
    by_cases hcap0 : cap = 0
    · simp only [hcap0, ↓reduceIte]
      ipm enter as [hC, b0, b1, hCap, hPtr, hLen, _, b3, hH]
      v5_ipm_do (prog_enter; prog_steps_block; prog_enter; prog_steps_block)
      dsimp only [bctx, matchGprList]
      rw [← ha38, ← ha40]
      ipm have b2 consuming [hCap, hPtr, hLen] by
        (bupd_uninit_triple64 (x0 + 48#64) 0#64 bufPtr (BitVec.ofNat 64 ch.messageKeys.length))
      ipm update uAll consuming [b0, b1, b2, b3] by (bupd_uninit_chain_merge x0)
      ipm update intro
      ipm frame!
    · simp only [hcap0, ↓reduceIte]
      have hne : (BitVec.ofNat 64 cap == 0#64) = false := by
        rw [ofNat64_beq_zero_iff h63]; simp [hcap0]
      ipm enter as [hC, b0, b1, hCap, hPtr, hLen, hBuf, b3, hH]
      ipm have [bElems, uRem, hBlk] from hyp hBuf
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      have hszEq : (BitVec.ofNat 64 cap * 0x68#64).toNat = 104 * cap := by
        rw [BitVec.mul_comm]; exact ofNat64_mul104_toNat h104
      ipm update uElems from hyp bElems
      ipm have uBuf := combine [uElems, uRem]
      have hlenSum : 104 * ch.messageKeys.length + 104 * (cap - ch.messageKeys.length) = 104 * cap := by
        omega
      rw [hlenSum]
      rw [← hszEq]
      rw [← ha38, ← ha40]
      ipm have b2 consuming [hCap, hPtr, hLen] by
        (bupd_uninit_triple64 (x0 + 48#64) (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 ch.messageKeys.length))
      v5_ipm_do (prog_ext_call! => _)
      dsimp only [bctx, matchGprList]
      ipm update uAll consuming [b0, b1, b2, b3] by (bupd_uninit_chain_merge x0)
      ipm update intro
      ipm frame!
  -- Loop B9..B16 -> B8: drop non-empty slice of ProtoMessageKeyOwn
  have hblk9 : ∀ (mks : List ProtoMessageKeyData) (elemPtr bufPtr : BitVec 64) (Frame : SepProp),
      mks ≠ [] → mks.length < 2 ^ 63 →
      ((ctx ∗ Frame ∗ (|==> ptsToUninit elemPtr (104 * mks.length)) ∗ m.Heap pa sa) ⊢
        bctx.wpBlk 17 [Val.int .w64 x0, Val.int .w64 bufPtr]) →
      (ctx ∗ Frame ∗ ProtoMessageKeySliceOwn m.Block elemPtr .full mks ∗ m.Heap pa sa) ⊢
        bctx.wpBlk 9 [Val.int .w64 x0, Val.int .w64 bufPtr,
          Val.int .w64 (BitVec.ofNat 64 mks.length), Val.int .w64 (elemPtr + 0x30#64)] := by
    intro mks
    induction mks with
    | nil => intro _ _ _ hne; exact absurd rfl hne
    | cons mk rest ih =>
      intro elemPtr bufPtr Frame _ hlen hcont
      -- Cutpoints for the 4 vecs inside mk at elemPtr (cur = elemPtr + 0x30)
      let cur := elemPtr + 0x30#64
      have hblk8 :
          (ctx ∗ Frame ∗ (|==> ptsToUninit elemPtr 104) ∗
            ProtoMessageKeySliceOwn m.Block (elemPtr + 104#64) .full rest ∗ m.Heap pa sa) ⊢
            bctx.wpBlk 8 [Val.int .w64 x0, Val.int .w64 bufPtr,
              Val.int .w64 (BitVec.ofNat 64 (mk :: rest).length), Val.int .w64 cur] := by
        cases rest with
        | nil =>
          ipm enter as [hC, hF, bMk, _, hH]
          v5_ipm_do (prog_enter; prog_steps_block)
          simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one] at hcont ⊢
          v5_ipm_apply hcont
        | cons mk' rest' =>
          ipm enter as [hC, hF, bMk, hRest, hH]
          v5_ipm_do (prog_enter; prog_steps_block)
          have hne1 : (BitVec.ofNat 64 (rest'.length + 2) == 1#64) = false :=
            ofNat64_succ2_ne_one (by simpa using hlen)
          simp only [List.length_cons] at hne1 ⊢
          rw [hne1]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hsub : BitVec.ofNat 64 (rest'.length + 2) - 1#64 = BitVec.ofNat 64 (rest'.length + 1) :=
            ofNat64_succ2_sub_one
          have hcur' : cur + 0x68#64 = (elemPtr + 104#64) + 0x30#64 := by dsimp [cur]; bv_omega
          rw [hsub, hcur']
          have hih := ih (elemPtr + 104#64) bufPtr (Frame ∗ (|==> ptsToUninit elemPtr 104))
            (List.cons_ne_nil _ _) (by simp at hlen ⊢; omega) (by
              ipm enter as [hC', [hF', bMk'], bRest', hH']
              have he104 : elemPtr + BitVec.ofNat 64 104 = elemPtr + 104#64 := rfl
              rw [← he104]
              ipm have bAll consuming [bMk', bRest'] by
                (bupd_combine_two elemPtr 104 (104 * (mk' :: rest').length))
              have hmul : 104 + 104 * (mk' :: rest').length = 104 * (mk :: mk' :: rest').length := by
                simp; omega
              rw [hmul]
              v5_ipm_apply hcont)
          simp only [List.length_cons] at hih
          v5_ipm_apply hih
      -- B15: drop mk.seed at elemPtr + 72 (cur + 0x18) -> B8
      have hblk15 :
          (ctx ∗ Frame ∗ (|==> ptsToUninit elemPtr 24) ∗ (|==> ptsToUninit (elemPtr + 24#64) 24) ∗
            (|==> ptsToUninit (elemPtr + 48#64) 24) ∗
            RustVecU8Own m.Block (elemPtr + 72#64) .full mk.seed ∗
            (|==> ptsToUninit (elemPtr + 96#64) 8) ∗
            ProtoMessageKeySliceOwn m.Block (elemPtr + 104#64) .full rest ∗ m.Heap pa sa) ⊢
            bctx.wpBlk 15 [Val.int .w64 x0, Val.int .w64 bufPtr,
              Val.int .w64 (BitVec.ofNat 64 (mk :: rest).length), Val.int .w64 cur] := by
        ipm enter as [hC, hF, b0, b1, b2, hSeed, b4, hRest, hH]
        ipm have [exists c, [exists p, [pure hp, hCap, hPtr, hLen, hBuf]]] consuming hSeed by
          (rustVecU8Own_unfold m.Block (elemPtr + 72#64) mk.seed)
        have hcur18 : cur + 0x18#64 = elemPtr + 72#64 := by dsimp [cur]; bv_omega
        have hcur20 : cur + 0x20#64 = elemPtr + 72#64 + 8#64 := by dsimp [cur]; bv_omega
        by_cases hc0 : c = 0
        · simp only [hc0, ↓reduceIte]
          v5_ipm_do (prog_enter; prog_steps_block)
          ipm have b3 consuming [hCap, hPtr, hLen] by
            (bupd_uninit_triple64 (elemPtr + 72#64) 0#64 p (BitVec.ofNat 64 mk.seed.length))
          ipm have bMk consuming [b0, b1, b2, b3, b4] by (bupd_uninit_mk_merge elemPtr)
          v5_ipm_apply hblk8
        · simp only [hc0, ↓reduceIte]
          ipm have [hBs, hRem, hBlk] from hyp hBuf
          have hne : (BitVec.ofNat 64 c == 0#64) = false := by
            rw [ofNat64_beq_zero_iff hp.2.2.1]; simp [hc0]
          v5_ipm_do (prog_enter; prog_steps_block)
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
          v5_ipm_do (prog_enter; prog_steps_block)
          ipm update [uBs, hBlk'] consuming [hBs, hRem, hBlk] by
            (bupd_uninit_vec_for_dealloc m.Block p mk.seed c hp.2.1 (by omega))
          ipm have b3 consuming [hCap, hPtr, hLen] by
            (bupd_uninit_triple64 (elemPtr + 72#64) (BitVec.ofNat 64 c) p (BitVec.ofNat 64 mk.seed.length))
          v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hp.2.2.2.1⟩)
          v5_ipm_do prog_term
          ipm have bMk consuming [b0, b1, b2, b3, b4] by (bupd_uninit_mk_merge elemPtr)
          v5_ipm_apply hblk8
      -- B13: drop mk.iv at elemPtr + 48 (cur) -> B15
      have hblk13 :
          (ctx ∗ Frame ∗ (|==> ptsToUninit elemPtr 24) ∗ (|==> ptsToUninit (elemPtr + 24#64) 24) ∗
            RustVecU8Own m.Block (elemPtr + 48#64) .full mk.iv ∗
            RustVecU8Own m.Block (elemPtr + 72#64) .full mk.seed ∗
            (|==> ptsToUninit (elemPtr + 96#64) 8) ∗
            ProtoMessageKeySliceOwn m.Block (elemPtr + 104#64) .full rest ∗ m.Heap pa sa) ⊢
            bctx.wpBlk 13 [Val.int .w64 x0, Val.int .w64 bufPtr,
              Val.int .w64 (BitVec.ofNat 64 (mk :: rest).length), Val.int .w64 cur] := by
        ipm enter as [hC, hF, b0, b1, hIv, hSeed, b4, hRest, hH]
        ipm have [exists c, [exists p, [pure hp, hCap, hPtr, hLen, hBuf]]] consuming hIv by
          (rustVecU8Own_unfold m.Block (elemPtr + 48#64) mk.iv)
        by_cases hc0 : c = 0
        · simp only [hc0, ↓reduceIte]
          v5_ipm_do (prog_enter; prog_steps_block)
          ipm have b2 consuming [hCap, hPtr, hLen] by
            (bupd_uninit_triple64 (elemPtr + 48#64) 0#64 p (BitVec.ofNat 64 mk.iv.length))
          v5_ipm_apply hblk15
        · simp only [hc0, ↓reduceIte]
          ipm have [hBs, hRem, hBlk] from hyp hBuf
          have hne : (BitVec.ofNat 64 c == 0#64) = false := by
            rw [ofNat64_beq_zero_iff hp.2.2.1]; simp [hc0]
          v5_ipm_do (prog_enter; prog_steps_block)
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
          v5_ipm_do (prog_enter; prog_steps_block)
          ipm update [uBs, hBlk'] consuming [hBs, hRem, hBlk] by
            (bupd_uninit_vec_for_dealloc m.Block p mk.iv c hp.2.1 (by omega))
          ipm have b2 consuming [hCap, hPtr, hLen] by
            (bupd_uninit_triple64 (elemPtr + 48#64) (BitVec.ofNat 64 c) p (BitVec.ofNat 64 mk.iv.length))
          v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hp.2.2.2.1⟩)
          v5_ipm_do prog_term
          v5_ipm_apply hblk15
      -- B11: drop mk.macKey at elemPtr + 24 (cur - 0x18) -> B13
      have hblk11 :
          (ctx ∗ Frame ∗ (|==> ptsToUninit elemPtr 24) ∗
            RustVecU8Own m.Block (elemPtr + 24#64) .full mk.macKey ∗
            RustVecU8Own m.Block (elemPtr + 48#64) .full mk.iv ∗
            RustVecU8Own m.Block (elemPtr + 72#64) .full mk.seed ∗
            (|==> ptsToUninit (elemPtr + 96#64) 8) ∗
            ProtoMessageKeySliceOwn m.Block (elemPtr + 104#64) .full rest ∗ m.Heap pa sa) ⊢
            bctx.wpBlk 11 [Val.int .w64 x0, Val.int .w64 bufPtr,
              Val.int .w64 (BitVec.ofNat 64 (mk :: rest).length), Val.int .w64 cur] := by
        ipm enter as [hC, hF, b0, hMac, hIv, hSeed, b4, hRest, hH]
        ipm have [exists c, [exists p, [pure hp, hCap, hPtr, hLen, hBuf]]] consuming hMac by
          (rustVecU8Own_unfold m.Block (elemPtr + 24#64) mk.macKey)
        have hcurm18 : cur + 0xffffffffffffffe8#64 = elemPtr + 24#64 := by dsimp [cur]; bv_omega
        have hcurm10 : cur + 0xfffffffffffffff0#64 = elemPtr + 24#64 + 8#64 := by dsimp [cur]; bv_omega
        by_cases hc0 : c = 0
        · simp only [hc0, ↓reduceIte]
          v5_ipm_do (prog_enter; prog_steps_block)
          ipm have b1 consuming [hCap, hPtr, hLen] by
            (bupd_uninit_triple64 (elemPtr + 24#64) 0#64 p (BitVec.ofNat 64 mk.macKey.length))
          v5_ipm_apply hblk13
        · simp only [hc0, ↓reduceIte]
          ipm have [hBs, hRem, hBlk] from hyp hBuf
          have hne : (BitVec.ofNat 64 c == 0#64) = false := by
            rw [ofNat64_beq_zero_iff hp.2.2.1]; simp [hc0]
          v5_ipm_do (prog_enter; prog_steps_block)
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
          v5_ipm_do (prog_enter; prog_steps_block)
          ipm update [uBs, hBlk'] consuming [hBs, hRem, hBlk] by
            (bupd_uninit_vec_for_dealloc m.Block p mk.macKey c hp.2.1 (by omega))
          ipm have b1 consuming [hCap, hPtr, hLen] by
            (bupd_uninit_triple64 (elemPtr + 24#64) (BitVec.ofNat 64 c) p (BitVec.ofNat 64 mk.macKey.length))
          v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hp.2.2.2.1⟩)
          v5_ipm_do prog_term
          v5_ipm_apply hblk13
      -- B9: drop mk.cipherKey at elemPtr (cur - 0x30) -> B11
      dsimp only [ProtoMessageKeySliceOwn, ProtoMessageKeyOwn]
      ipm enter as [hC, hF, [[exists pad4, [pure hpad, hCk, hMac, hIv, hSeed, hIdx, hPad]], hRest], hH]
      have h96_4 : elemPtr + 96#64 + 4#64 = elemPtr + 100#64 := by bv_omega
      rw [← h96_4]
      ipm have b4 consuming [hIdx, hPad] by (bupd_uninit_u32_pad4 (elemPtr + 96#64) mk.index hpad.2)
      ipm have [exists c, [exists p, [pure hp, hCap, hPtr, hLen, hBuf]]] consuming hCk by
        (rustVecU8Own_unfold m.Block elemPtr mk.cipherKey)
      have hcurm30 : cur + 0xffffffffffffffd0#64 = elemPtr := by dsimp [cur]; bv_omega
      have hcurm28 : cur + 0xffffffffffffffd8#64 = elemPtr + 8#64 := by dsimp [cur]; bv_omega
      by_cases hc0 : c = 0
      · simp only [hc0, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        ipm have b0 consuming [hCap, hPtr, hLen] by
          (bupd_uninit_triple64 elemPtr 0#64 p (BitVec.ofNat 64 mk.cipherKey.length))
        v5_ipm_apply hblk11
      · simp only [hc0, ↓reduceIte]
        ipm have [hBs, hRem, hBlk] from hyp hBuf
        have hne : (BitVec.ofNat 64 c == 0#64) = false := by
          rw [ofNat64_beq_zero_iff hp.2.2.1]; simp [hc0]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        ipm update [uBs, hBlk'] consuming [hBs, hRem, hBlk] by
          (bupd_uninit_vec_for_dealloc m.Block p mk.cipherKey c hp.2.1 (by omega))
        ipm have b0 consuming [hCap, hPtr, hLen] by
          (bupd_uninit_triple64 elemPtr (BitVec.ofNat 64 c) p (BitVec.ofNat 64 mk.cipherKey.length))
        v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hp.2.2.2.1⟩)
        v5_ipm_do prog_term
        v5_ipm_apply hblk11
  -- Block 6: drop ch.messageKeys (at x0 + 48) -> B17 or B7 -> B9
  have hblk6 :
      (ctx ∗ (|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 24#64) 24) ∗
        VecProtoMessageKeyOwn m.Block (x0 + 48#64) .full ch.messageKeys ∗
        (|==> ptsToUninit (x0 + 72#64) 32) ∗ m.Heap pa sa) ⊢
        bctx.wpBlk 6 [Val.int .w64 x0] := by
    dsimp only [VecProtoMessageKeyOwn]; simp only [↓reduceIte]
    ipm enter as [hC, b0, b1, [exists cap, [exists bufPtr, [pure hp, hCap, hPtr, hLen, hBuf]]], b3, hH]
    have ha38 : x0 + 48#64 + 8#64 = x0 + 0x38#64 := by bv_omega
    have ha40 : x0 + 48#64 + 16#64 = (x0 + 0x38#64) + 8#64 := by bv_omega
    rw [ha38, ha40]
    by_cases hlen0 : ch.messageKeys.length = 0
    · v5_ipm_do (prog_enter; prog_steps_block)
      have heq0 : BitVec.ofNat 64 ch.messageKeys.length = 0#64 := by rw [hlen0]
      rw [heq0]; simp only [beq_self_eq_true, ↓reduceIte]
      have ha40' : (x0 + 0x38#64) + 8#64 = x0 + 64#64 := by bv_omega
      rw [ha40']
      have hEmpty : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero hlen0
      have hBuf' : (if cap = 0 then emp
          else ProtoMessageKeySliceOwn m.Block bufPtr .full ch.messageKeys ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * ch.messageKeys.length))
              (104 * (cap - ch.messageKeys.length)) ∗ m.Block bufPtr (104 * cap)) ⊢
          (if cap = 0 then emp
           else (|==> ptsToUninit bufPtr (104 * ch.messageKeys.length)) ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * ch.messageKeys.length))
               (104 * (cap - ch.messageKeys.length)) ∗ m.Block bufPtr (104 * cap)) := by
        split
        · exact Entails.rfl
        · rw [hEmpty]; dsimp only [ProtoMessageKeySliceOwn]; simp only [List.length_nil, Nat.mul_zero]
          ipm enter as [hEmp, uRem, hBlk]
          ipm have bEmpty consuming hEmp by
            (Entails.trans (Entails.of_eq (AtomSep.ptsToUninit_zero bufPtr).symm)
              (AtomSep.bupd_intro (ptsToUninit bufPtr 0)))
          ipm frame!
      ipm have hBuf2 consuming hBuf by hBuf'
      rw [← heq0]
      v5_ipm_apply (hblk17 cap bufPtr hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1)
    · have hcap_ne : cap ≠ 0 := by omega
      simp only [hcap_ne, ↓reduceIte]
      ipm have [hSlice, uRem, hBlk] from hyp hBuf
      have hne0 : (BitVec.ofNat 64 ch.messageKeys.length == 0#64) = false := by
        rw [ofNat64_beq_zero_iff (by omega)]; simp [hlen0]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      have ha40' : (x0 + 0x38#64) + 8#64 = x0 + 64#64 := by bv_omega
      rw [ha40']
      have hmksNe : ch.messageKeys ≠ [] := fun h => hlen0 (by simp [h])
      have hloop := hblk9 ch.messageKeys bufPtr bufPtr
        ((|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 24#64) 24) ∗
          ptsToU64 (x0 + 48#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (x0 + 56#64) .full bufPtr ∗
          ptsToU64 (x0 + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * ch.messageKeys.length))
            (104 * (cap - ch.messageKeys.length)) ∗
          m.Block bufPtr (104 * cap) ∗ (|==> ptsToUninit (x0 + 72#64) 32))
        hmksNe (by omega) (by
          ipm enter as [hC', [b0', b1', hCap', hPtr', hLen', uRem', hBlk', b3'], bElems', hH']
          have h17 := hblk17 cap bufPtr hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
          simp only [hcap_ne, ↓reduceIte] at h17
          v5_ipm_apply h17)
      v5_ipm_apply hloop
  -- Block 4: drop ch.chainKey (at x0 + 72) -> Block 6
  have hblk4 :
      (ctx ∗ (|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 24#64) 24) ∗
        VecProtoMessageKeyOwn m.Block (x0 + 48#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn m.Block (x0 + 72#64) .full ch.chainKey ∗ m.Heap pa sa) ⊢
        bctx.wpBlk 4 [Val.int .w64 x0] := by
    cases hck : ch.chainKey with
    | none =>
      dsimp only [OptProtoChainKeyOwn]
      ipm enter as [hC, b0, b1, hMks, [exists tail, [pure ht, hTag, hTail]], hH]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [slt_one_niche]; simp only [↓reduceIte]
      ipm have b3 consuming [hTag, hTail] by (bupd_uninit_niche (x0 + 72#64) ht.2)
      v5_ipm_apply hblk6
    | some ck =>
      dsimp only [OptProtoChainKeyOwn]
      ipm enter as [hC, b0, b1, hMks, [exists pad4, [pure hpad, hKey, hIdx, hPad]], hH]
      ipm have [exists c, [exists p, [pure hp, hCap, hPtr, hLen, hBuf]]] consuming hKey by
        (rustVecU8Own_unfold m.Block (x0 + 72#64) ck.key)
      have ha50 : x0 + 72#64 + 8#64 = x0 + 0x50#64 := by bv_omega
      have ha60 : x0 + 72#64 + 24#64 + 4#64 = x0 + 72#64 + 28#64 := by bv_omega
      rw [← ha60]
      ipm have b3t consuming [hIdx, hPad] by (bupd_uninit_u32_pad4 (x0 + 72#64 + 24#64) ck.index hpad.2)
      by_cases hc0 : c = 0
      · simp only [hc0, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        ipm have b3v consuming [hCap, hPtr, hLen] by
          (bupd_uninit_triple64 (x0 + 72#64) 0#64 p (BitVec.ofNat 64 ck.key.length))
        ipm have b3 consuming [b3v, b3t] by (bupd_combine_two (x0 + 72#64) 24 8)
        v5_ipm_apply hblk6
      · simp only [hc0, ↓reduceIte]
        ipm have [hBs, hRem, hBlk] from hyp hBuf
        have hslt : BitVec.slt (BitVec.ofNat 64 c) 1#64 = false := by
          rw [slt_one_of_lt_pow63 hp.2.2.1]; simp [hc0]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [hslt]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ha50]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [← ha50]
        ipm update [uBs, hBlk'] consuming [hBs, hRem, hBlk] by
          (bupd_uninit_vec_for_dealloc m.Block p ck.key c hp.2.1 (by omega))
        ipm have b3v consuming [hCap, hPtr, hLen] by
          (bupd_uninit_triple64 (x0 + 72#64) (BitVec.ofNat 64 c) p (BitVec.ofNat 64 ck.key.length))
        ipm have b3 consuming [b3v, b3t] by (bupd_combine_two (x0 + 72#64) 24 8)
        v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hp.2.2.2.1⟩)
        v5_ipm_do prog_term
        v5_ipm_apply hblk6
  -- Block 2: drop ch.senderRatchetKeyPrivate (at x0 + 24) -> Block 4
  have hblk2 :
      (ctx ∗ (|==> ptsToUninit x0 24) ∗
        RustVecU8Own m.Block (x0 + 24#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn m.Block (x0 + 48#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn m.Block (x0 + 72#64) .full ch.chainKey ∗ m.Heap pa sa) ⊢
        bctx.wpBlk 2 [Val.int .w64 x0] := by
    ipm enter as [hC, b0, hSrkp, hMks, hCk, hH]
    ipm have [exists c, [exists p, [pure hp, hCap, hPtr, hLen, hBuf]]] consuming hSrkp by
      (rustVecU8Own_unfold m.Block (x0 + 24#64) ch.senderRatchetKeyPrivate)
    have ha20 : x0 + 24#64 + 8#64 = x0 + 0x20#64 := by bv_omega
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm have b1 consuming [hCap, hPtr, hLen] by
        (bupd_uninit_triple64 (x0 + 24#64) 0#64 p (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length))
      v5_ipm_apply hblk4
    · simp only [hc0, ↓reduceIte]
      ipm have [hBs, hRem, hBlk] from hyp hBuf
      have hne : (BitVec.ofNat 64 c == 0#64) = false := by
        rw [ofNat64_beq_zero_iff hp.2.2.1]; simp [hc0]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ha20]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [← ha20]
      ipm update [uBs, hBlk'] consuming [hBs, hRem, hBlk] by
        (bupd_uninit_vec_for_dealloc m.Block p ch.senderRatchetKeyPrivate c hp.2.1 (by omega))
      ipm have b1 consuming [hCap, hPtr, hLen] by
        (bupd_uninit_triple64 (x0 + 24#64) (BitVec.ofNat 64 c) p (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length))
      v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hp.2.2.2.1⟩)
      v5_ipm_do prog_term
      v5_ipm_apply hblk4
  -- Entry Block 0: drop ch.senderRatchetKey (at x0) -> Block 2
  dsimp only [ProtoChainOwn]
  ipm enter as [hC, [pure _, hSrk, hSrkp, hMks, hCk], hH]
  ipm have [exists c, [exists p, [pure hp, hCap, hPtr, hLen, hBuf]]] consuming hSrk by
    (rustVecU8Own_unfold m.Block x0 ch.senderRatchetKey)
  by_cases hc0 : c = 0
  · simp only [hc0, ↓reduceIte]
    v5_ipm_do prog_steps_block
    ipm have b0 consuming [hCap, hPtr, hLen] by
      (bupd_uninit_triple64 x0 0#64 p (BitVec.ofNat 64 ch.senderRatchetKey.length))
    v5_ipm_apply hblk2
  · simp only [hc0, ↓reduceIte]
    ipm have [hBs, hRem, hBlk] from hyp hBuf
    have hne : (BitVec.ofNat 64 c == 0#64) = false := by
      rw [ofNat64_beq_zero_iff hp.2.2.1]; simp [hc0]
    v5_ipm_do prog_steps_block
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm update [uBs, hBlk'] consuming [hBs, hRem, hBlk] by
      (bupd_uninit_vec_for_dealloc m.Block p ch.senderRatchetKey c hp.2.1 (by omega))
    ipm have b0 consuming [hCap, hPtr, hLen] by
      (bupd_uninit_triple64 x0 (BitVec.ofNat 64 c) p (BitVec.ofNat 64 ch.senderRatchetKey.length))
    v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hp.2.2.2.1⟩)
    v5_ipm_do prog_term
    v5_ipm_apply hblk2

public section

theorem drop_glue_chain_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : DropDeps onExit pl ctx m.Heap m.Block m.freeStackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded dropChainAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropChainAtom.id) ctx
      (dropGlueChainSpec m.Heap m.Block selfPtr ch physAvail slotsAvail m.freeStackNeed) := by
  open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5 in
  refine abiCallOk_bupd_post ?_
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded dropChainAtom pl :=
    Entails.trans (Entails.of_eq (AtomSep.sepConj_emp ctx).symm)
      (Entails.trans (AtomSep.sepConj_elim_right ctx emp)
        (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers dropChainAtom.id)))
  let callees := [drop3DeallocCallee
    (ccTable := GeneratedLean.VDec.CliV5RatchetDrop32Decomp.cliRatchetDrop32_ccTable)
    m physAvail slotsAvail hpl]
  refine abiCallOk_of_midFn_ext (onExit := onExit) (ctx := ctx)
    (ccTable := GeneratedLean.VDec.CliV5RatchetDrop32Decomp.cliRatchetDrop32_ccTable)
    (flavor := .sysv) (entryAddr := pl.atomAddr dropChainAtom.id)
    1 0 1 0 GeneratedLean.VDec.CliV5RatchetDrop32Decomp.cliRatchetDrop32_l2 callees
    (48 + m.freeStackNeed)
    (fun xs => match xs with
      | [x0] => ⌜x0 = selfPtr⌝ ∗ ProtoChainOwn m.Block selfPtr .full ch ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit selfPtr 104 ∗ m.Heap physAvail slotsAvail))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      GeneratedLean.VDec.CliV5RatchetDrop32Decomp.cliRatchetDrop32_lowerSoundWith
        onExit pl ctx envCtx m.freeStackNeed
        (fun d => Arm64ExtCallee.stackOf 1 (48 + m.freeStackNeed) callees d.sym)
        hcode hven
        (by
          intro d hd
          simp only [GeneratedLean.VDec.CliV5RatchetDrop32Decomp.cliRatchetDrop32_hints,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          simp [callees, drop3DeallocCallee, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [GeneratedLean.VDec.CliV5RatchetDrop32Decomp.cliRatchetDrop32_hints,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by
            simp [callees, drop3DeallocCallee, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              LinkPlacement.resolveTarget, rustDeallocSym]⟩)))
    (by
      intro args hargs
      match args, hargs with
      | [x0], _ =>
        ipm enter as [hC, [pure hx0, hCh, hH]]
        subst hx0
        v5_ipm_apply (drop_chain_wp m x0 ch physAvail slotsAvail hpl))
    (hEntryCc := by decide +kernel)
    (hNodup := by simp [callees, drop3DeallocCallee, Arm64ExtCallee.ofAbiCallOk])
    (hSelfNotIn := by simp [callees, drop3DeallocCallee, Arm64ExtCallee.ofAbiCallOk])

theorem drop_glue_chain_rd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr dropChainAtom.id) ctx
      (dropGlueChainSpec m.Heap m.Block selfPtr ch physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_chain_code_ok m selfPtr ch physAvail slotsAvail
    ⟨hpl.no_veneers, fun ptr req pa sa => dealloc_no_refund_in_hrm_ctx m ptr req pa sa hpl hrt hm⟩
    (rd_ctx_drop_chain_code hctx)

theorem drop_glue_chain_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr dropChainAtom.id) ctx
      (dropGlueChainSpec m.Heap m.Block selfPtr ch physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_chain_code_ok m selfPtr ch physAvail slotsAvail
    ⟨hpl.no_veneers, fun ptr req pa sa => dealloc_no_refund_in_hrm_ctx m ptr req pa sa hpl hrt hm⟩
    (ctx_drop_chain_code hctx)

end

/-! ### Part 2: `drop_in_place<SessionStructure>` (`CliV5RatchetDrop31Decomp`) -/

private def AnyProtoChainOwn (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) : SepProp :=
  ∃ₛ ch : ProtoChainData, ProtoChainOwn block p .full ch

private theorem drop_chain_poly_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : DropDeps onExit pl ctx m.Heap m.Block m.freeStackNeed)
    (hcode_ch : ctx ⊢ CodeAtomLoaded dropChainAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropChainAtom.id) ctx
      { stackNeed := 48 + m.freeStackNeed
        pre := fun rb => AnyProtoChainOwn m.Block rb.x0 ∗ m.Heap pa sa
        post := fun rb _ => ptsToUninit rb.x0 104 ∗ m.Heap pa sa } := by
  rw [AbiCallOk.def_iff]
  intro rb0 cap hsp hcap
  have h0 : ∀ ch : ProtoChainData,
      AtomSep.Reaches onExit (pl.atomAddr dropChainAtom.id)
        (ctx ∗ AtomSep.regsOwn rb0 ∗ AtomSep.StackBelow rb0.sp cap ∗
          ProtoChainOwn m.Block rb0.x0 .full ch ∗ m.Heap pa sa)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜AtomSep.CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
          AtomSep.regsOwn rb' ∗ AtomSep.StackBelow rb0.sp cap ∗
          (ptsToUninit rb0.x0 104 ∗ m.Heap pa sa)) := by
    intro ch
    have hch := drop_glue_chain_code_ok m rb0.x0 ch pa sa hpl hcode_ch
    rw [AbiCallOk.def_iff] at hch
    refine AtomSep.Reaches.mono_pre ?_ (hch rb0 cap hsp hcap)
    dsimp only [dropGlueChainSpec]
    ipm enter as [hC, hR, hS, hCh, hH]
    ipm frame!
  refine AtomSep.Reaches.mono_pre ?_ (AtomSep.Reaches.exists_left h0)
  dsimp only [AnyProtoChainOwn]
  ipm enter as [hC, hR, hS, [[exists ch, hCh], hH]]
  ipm goal exists ch
  ipm frame!

private def drop3ChainCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : DropDeps onExit pl ctx m.Heap m.Block m.freeStackNeed)
    (hcode_ch : ctx ⊢ CodeAtomLoaded dropChainAtom pl) :
    ProofLib.Arm64.V5.Arm64ExtCallee onExit ctx
      GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_ccTable .sysv :=
  ProofLib.Arm64.V5.Arm64ExtCallee.ofAbiCallOk 1 2 1 0
    (pl.atomAddr dropChainAtom.id)
    (fun xs => match xs with
      | [ptr] => AnyProtoChainOwn m.Block ptr ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun xs _ => match xs with
      | [ptr] => ptsToUninit ptr 104 ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (drop_chain_poly_ok m pa sa hpl hcode_ch)
    (by decide +kernel)

private theorem pack_exists_chain (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (ch : ProtoChainData) :
    ProtoChainOwn block p .full ch ⊢ AnyProtoChainOwn block p :=
  AtomSep.sepExists_intro _ ch

private theorem drop_ss_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (x0 : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat)
    (hpl : DropDeps onExit pl ctx m.Heap m.Block m.freeStackNeed)
    (hcode_ch : ctx ⊢ CodeAtomLoaded dropChainAtom pl) :
    open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5 in
    (ctx ∗ SessionStructureOwn m.Block x0 .full sd ∗ m.Heap pa sa) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf 2 0
          GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_l2
          (FrameChunksAbLayout
            GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_hints.frameSize
            GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_hints.chunks))
        (Arm64ExtCallee.envCtxOf 2 (pl.atomAddr dropSessionStructureAtom.id)
          [drop3DeallocCallee (ccTable := GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_ccTable)
            m pa sa hpl,
           drop3ChainCallee m pa sa hpl hcode_ch])
        { tlsBase := 0#64 } (fun o _ => onExit o) 2 0 [Val.int .w64 x0]
        (fun rets => matchGprList 0 rets fun _ => |==> (ptsToUninit x0 344 ∗ m.Heap pa sa)) := by
  open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5 in
  prog_inline
  intro ab _
  let callees :=
    [drop3DeallocCallee (ccTable := GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_ccTable)
      m pa sa hpl,
     drop3ChainCallee m pa sa hpl hcode_ch]
  let bctx : MidBlockCtx arm64V4Arch .erased :=
    { prog := Arm64ExtCallee.progOf 2 0
        GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_l2
        (FrameChunksAbLayout
          GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_hints.frameSize
          GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_hints.chunks)
      ext := Arm64ExtCallee.envCtxOf 2 (pl.atomAddr dropSessionStructureAtom.id) callees
      cfg := { tlsBase := 0#64 }
      onExit := fun o _ => onExit o
      fn := GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_l2
      ab := ab
      post := fun rets => matchGprList 0 rets fun _ => |==> (ptsToUninit x0 344 ∗ m.Heap pa sa) }
  -- Block 19: drop sd.pqRatchetState (at x0 + 0x78) -> Block 21 / tailCall
  have hblk19 :
      (ctx ∗ (|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 0x18#64) 24) ∗
        (|==> ptsToUninit (x0 + 0x30#64) 24) ∗ (|==> ptsToUninit (x0 + 0x48#64) 24) ∗
        (|==> ptsToUninit (x0 + 0x60#64) 24) ∗
        RustVecU8Own m.Block (x0 + 0x78#64) .full sd.pqRatchetState ∗
        (|==> ptsToUninit (x0 + 0x90#64) 104) ∗ (|==> ptsToUninit (x0 + 0xf8#64) 48) ∗
        (|==> ptsToUninit (x0 + 0x128#64) 32) ∗ (|==> ptsToUninit (x0 + 0x148#64) 16) ∗
        m.Heap pa sa) ⊢ bctx.wpBlk 19 [Val.int .w64 x0] := by
    ipm enter as [hC, b0, b1, b2, b3, b4, hPq, b6, b7, b8, b9, hH]
    ipm have [exists c, [exists p, [pure hp, hCap, hPtr, hLen, hBuf]]] consuming hPq by
      (rustVecU8Own_unfold m.Block (x0 + 0x78#64) sd.pqRatchetState)
    have ha80 : x0 + 0x78#64 + 8#64 = x0 + 0x80#64 := by bv_omega
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block; prog_enter; prog_steps_block)
      dsimp only [bctx, matchGprList]
      ipm have b5 consuming [hCap, hPtr, hLen] by
        (bupd_uninit_triple64 (x0 + 0x78#64) 0#64 p (BitVec.ofNat 64 sd.pqRatchetState.length))
      ipm update uAll consuming [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] by (bupd_uninit_ss_merge x0)
      ipm update intro
      ipm frame!
    · simp only [hc0, ↓reduceIte]
      ipm have [hBs, hRem, hBlk] from hyp hBuf
      have hne : (BitVec.ofNat 64 c == 0#64) = false := by
        rw [ofNat64_beq_zero_iff hp.2.2.1]; simp [hc0]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ha80]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [← ha80]
      ipm update [uBs, hBlk'] consuming [hBs, hRem, hBlk] by
        (bupd_uninit_vec_for_dealloc m.Block p sd.pqRatchetState c hp.2.1 (by omega))
      ipm have b5 consuming [hCap, hPtr, hLen] by
        (bupd_uninit_triple64 (x0 + 0x78#64) (BitVec.ofNat 64 c) p (BitVec.ofNat 64 sd.pqRatchetState.length))
      v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hp.2.2.2.1⟩)
      dsimp only [bctx, matchGprList]
      ipm update uAll consuming [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] by (bupd_uninit_ss_merge x0)
      ipm update intro
      ipm frame!
  -- Block 17: drop sd.aliceBaseKey (at x0 + 0x60) -> Block 19
  have hblk17 :
      (ctx ∗ (|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 0x18#64) 24) ∗
        (|==> ptsToUninit (x0 + 0x30#64) 24) ∗ (|==> ptsToUninit (x0 + 0x48#64) 24) ∗
        RustVecU8Own m.Block (x0 + 0x60#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (x0 + 0x78#64) .full sd.pqRatchetState ∗
        (|==> ptsToUninit (x0 + 0x90#64) 104) ∗ (|==> ptsToUninit (x0 + 0xf8#64) 48) ∗
        (|==> ptsToUninit (x0 + 0x128#64) 32) ∗ (|==> ptsToUninit (x0 + 0x148#64) 16) ∗
        m.Heap pa sa) ⊢ bctx.wpBlk 17 [Val.int .w64 x0] := by
    ipm enter as [hC, b0, b1, b2, b3, hAbk, hPq, b6, b7, b8, b9, hH]
    ipm have [exists c, [exists p, [pure hp, hCap, hPtr, hLen, hBuf]]] consuming hAbk by
      (rustVecU8Own_unfold m.Block (x0 + 0x60#64) sd.aliceBaseKey)
    have ha68 : x0 + 0x60#64 + 8#64 = x0 + 0x68#64 := by bv_omega
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm have b4 consuming [hCap, hPtr, hLen] by
        (bupd_uninit_triple64 (x0 + 0x60#64) 0#64 p (BitVec.ofNat 64 sd.aliceBaseKey.length))
      v5_ipm_apply hblk19
    · simp only [hc0, ↓reduceIte]
      ipm have [hBs, hRem, hBlk] from hyp hBuf
      have hne : (BitVec.ofNat 64 c == 0#64) = false := by
        rw [ofNat64_beq_zero_iff hp.2.2.1]; simp [hc0]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ha68]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [← ha68]
      ipm update [uBs, hBlk'] consuming [hBs, hRem, hBlk] by
        (bupd_uninit_vec_for_dealloc m.Block p sd.aliceBaseKey c hp.2.1 (by omega))
      ipm have b4 consuming [hCap, hPtr, hLen] by
        (bupd_uninit_triple64 (x0 + 0x60#64) (BitVec.ofNat 64 c) p (BitVec.ofNat 64 sd.aliceBaseKey.length))
      v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hp.2.2.2.1⟩)
      v5_ipm_do prog_term
      v5_ipm_apply hblk19
  -- Block 15: drop sd.pendingKyberPreKey (at x0 + 0x128) -> Block 17
  have hblk15 :
      (ctx ∗ (|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 0x18#64) 24) ∗
        (|==> ptsToUninit (x0 + 0x30#64) 24) ∗ (|==> ptsToUninit (x0 + 0x48#64) 24) ∗
        RustVecU8Own m.Block (x0 + 0x60#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (x0 + 0x78#64) .full sd.pqRatchetState ∗
        (|==> ptsToUninit (x0 + 0x90#64) 104) ∗ (|==> ptsToUninit (x0 + 0xf8#64) 48) ∗
        OptPendingKyberOwn m.Block (x0 + 0x128#64) .full sd.pendingKyberPreKey ∗
        (|==> ptsToUninit (x0 + 0x148#64) 16) ∗ m.Heap pa sa) ⊢ bctx.wpBlk 15 [Val.int .w64 x0] := by
    cases hpk : sd.pendingKyberPreKey with
    | none =>
      dsimp only [OptPendingKyberOwn]
      ipm enter as [hC, b0, b1, b2, b3, hAbk, hPq, b6, b7, [exists tail, [pure ht, hTag, hTail]], b9, hH]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [slt_one_niche]; simp only [↓reduceIte]
      ipm have b8 consuming [hTag, hTail] by (bupd_uninit_niche (x0 + 0x128#64) ht.2)
      v5_ipm_apply hblk17
    | some pk =>
      dsimp only [OptPendingKyberOwn]
      ipm enter as [hC, b0, b1, b2, b3, hAbk, hPq, b6, b7, [exists pad4, [pure hpad, hCt, hId, hPad]], b9, hH]
      ipm have [exists c, [exists p, [pure hp, hCap, hPtr, hLen, hBuf]]] consuming hCt by
        (rustVecU8Own_unfold m.Block (x0 + 0x128#64) pk.ciphertext)
      have ha130 : x0 + 0x128#64 + 8#64 = x0 + 0x130#64 := by bv_omega
      have ha140 : x0 + 0x128#64 + 24#64 + 4#64 = x0 + 0x128#64 + 28#64 := by bv_omega
      rw [← ha140]
      ipm have b8t consuming [hId, hPad] by (bupd_uninit_u32_pad4 (x0 + 0x128#64 + 24#64) pk.preKeyId hpad.2)
      by_cases hc0 : c = 0
      · simp only [hc0, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        ipm have b8v consuming [hCap, hPtr, hLen] by
          (bupd_uninit_triple64 (x0 + 0x128#64) 0#64 p (BitVec.ofNat 64 pk.ciphertext.length))
        ipm have b8 consuming [b8v, b8t] by (bupd_combine_two (x0 + 0x128#64) 24 8)
        v5_ipm_apply hblk17
      · simp only [hc0, ↓reduceIte]
        ipm have [hBs, hRem, hBlk] from hyp hBuf
        have hslt : BitVec.slt (BitVec.ofNat 64 c) 1#64 = false := by
          rw [slt_one_of_lt_pow63 hp.2.2.1]; simp [hc0]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [hslt]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ha130]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [← ha130]
        ipm update [uBs, hBlk'] consuming [hBs, hRem, hBlk] by
          (bupd_uninit_vec_for_dealloc m.Block p pk.ciphertext c hp.2.1 (by omega))
        ipm have b8v consuming [hCap, hPtr, hLen] by
          (bupd_uninit_triple64 (x0 + 0x128#64) (BitVec.ofNat 64 c) p (BitVec.ofNat 64 pk.ciphertext.length))
        ipm have b8 consuming [b8v, b8t] by (bupd_combine_two (x0 + 0x128#64) 24 8)
        v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hp.2.2.2.1⟩)
        v5_ipm_do prog_term
        v5_ipm_apply hblk17
  -- Block 13: drop sd.pendingPreKey (at x0 + 0xf8) -> Block 15
  have hblk13 :
      (ctx ∗ (|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 0x18#64) 24) ∗
        (|==> ptsToUninit (x0 + 0x30#64) 24) ∗ (|==> ptsToUninit (x0 + 0x48#64) 24) ∗
        RustVecU8Own m.Block (x0 + 0x60#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (x0 + 0x78#64) .full sd.pqRatchetState ∗
        (|==> ptsToUninit (x0 + 0x90#64) 104) ∗
        OptPendingPreKeyOwn m.Block (x0 + 0xf8#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (x0 + 0x128#64) .full sd.pendingKyberPreKey ∗
        (|==> ptsToUninit (x0 + 0x148#64) 16) ∗ m.Heap pa sa) ⊢ bctx.wpBlk 13 [Val.int .w64 x0] := by
    cases hppk : sd.pendingPreKey with
    | none =>
      dsimp only [OptPendingPreKeyOwn]
      ipm enter as [hC, b0, b1, b2, b3, hAbk, hPq, b6, [exists tail, [pure ht, hTag, hTail]], hPkyb, b9, hH]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [slt_one_niche]; simp only [↓reduceIte]
      ipm have b7 consuming [hTag, hTail] by (bupd_uninit_niche (x0 + 0xf8#64) ht.2)
      v5_ipm_apply hblk15
    | some ppk =>
      dsimp only [OptPendingPreKeyOwn]
      ipm enter as [hC, b0, b1, b2, b3, hAbk, hPq, b6,
        [exists padEnd, [pure hpe, hBk, hOptId, hTs, hSpkId, hPadEnd]], hPkyb, b9, hH]
      ipm have [exists c, [exists p, [pure hp, hCap, hPtr, hLen, hBuf]]] consuming hBk by
        (rustVecU8Own_unfold m.Block (x0 + 0xf8#64) ppk.baseKey)
      have ha100 : x0 + 0xf8#64 + 8#64 = x0 + 0x100#64 := by bv_omega
      ipm have b7t consuming [hOptId, hTs, hSpkId, hPadEnd] by
        (bupd_uninit_ppk_tail (x0 + 0xf8#64) ppk.preKeyId ppk.timestamp ppk.signedPreKeyId hpe.2)
      by_cases hc0 : c = 0
      · simp only [hc0, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        ipm have b7v consuming [hCap, hPtr, hLen] by
          (bupd_uninit_triple64 (x0 + 0xf8#64) 0#64 p (BitVec.ofNat 64 ppk.baseKey.length))
        ipm have b7 consuming [b7v, b7t] by (bupd_combine_two (x0 + 0xf8#64) 24 24)
        v5_ipm_apply hblk15
      · simp only [hc0, ↓reduceIte]
        ipm have [hBs, hRem, hBlk] from hyp hBuf
        have hslt : BitVec.slt (BitVec.ofNat 64 c) 1#64 = false := by
          rw [slt_one_of_lt_pow63 hp.2.2.1]; simp [hc0]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [hslt]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ha100]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [← ha100]
        ipm update [uBs, hBlk'] consuming [hBs, hRem, hBlk] by
          (bupd_uninit_vec_for_dealloc m.Block p ppk.baseKey c hp.2.1 (by omega))
        ipm have b7v consuming [hCap, hPtr, hLen] by
          (bupd_uninit_triple64 (x0 + 0xf8#64) (BitVec.ofNat 64 c) p (BitVec.ofNat 64 ppk.baseKey.length))
        ipm have b7 consuming [b7v, b7t] by (bupd_combine_two (x0 + 0xf8#64) 24 24)
        v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hp.2.2.2.1⟩)
        v5_ipm_do prog_term
        v5_ipm_apply hblk15
  -- Block 11: dealloc backing buffer of sd.receiverChains (if cap ≠ 0) -> Block 13
  have hblk11 : ∀ (cap : Nat) (bufPtr : BitVec 64),
      sd.receiverChains.length ≤ cap → cap < 2 ^ 63 → 104 * cap < 2 ^ 63 → bufPtr ≠ 0#64 →
      (ctx ∗ (|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 0x18#64) 24) ∗
        (|==> ptsToUninit (x0 + 0x30#64) 24) ∗
        ptsToU64 (x0 + 0x48#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (x0 + 0x50#64) .full bufPtr ∗
        ptsToU64 (x0 + 0x58#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
        (if cap = 0 then emp
         else ptsToUninit bufPtr (104 * sd.receiverChains.length) ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * sd.receiverChains.length))
             (104 * (cap - sd.receiverChains.length)) ∗
           m.Block bufPtr (104 * cap)) ∗
        RustVecU8Own m.Block (x0 + 0x60#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (x0 + 0x78#64) .full sd.pqRatchetState ∗
        (|==> ptsToUninit (x0 + 0x90#64) 104) ∗
        OptPendingPreKeyOwn m.Block (x0 + 0xf8#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (x0 + 0x128#64) .full sd.pendingKyberPreKey ∗
        (|==> ptsToUninit (x0 + 0x148#64) 16) ∗ m.Heap pa sa) ⊢
        bctx.wpBlk 11 [Val.int .w64 x0, Val.int .w64 bufPtr] := by
    intro cap bufPtr hle h63 h104 hnz
    have ha50 : x0 + 0x48#64 + 8#64 = x0 + 0x50#64 := by bv_omega
    have ha58 : x0 + 0x48#64 + 16#64 = x0 + 0x58#64 := by bv_omega
    by_cases hcap0 : cap = 0
    · simp only [hcap0, ↓reduceIte]
      ipm enter as [hC, b0, b1, b2, hCap, hPtr, hLen, _, hAbk, hPq, b6, hPpk, hPkyb, b9, hH]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [← ha50, ← ha58]
      ipm have b3 consuming [hCap, hPtr, hLen] by
        (bupd_uninit_triple64 (x0 + 0x48#64) 0#64 bufPtr (BitVec.ofNat 64 sd.receiverChains.length))
      v5_ipm_apply hblk13
    · simp only [hcap0, ↓reduceIte]
      have hne : (BitVec.ofNat 64 cap == 0#64) = false := by
        rw [ofNat64_beq_zero_iff h63]; simp [hcap0]
      ipm enter as [hC, b0, b1, b2, hCap, hPtr, hLen, hBuf, hAbk, hPq, b6, hPpk, hPkyb, b9, hH]
      ipm have [uElems, uRem, hBlk] from hyp hBuf
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      have hszEq : (BitVec.ofNat 64 cap * 0x68#64).toNat = 104 * cap := by
        rw [BitVec.mul_comm]; exact ofNat64_mul104_toNat h104
      ipm have uBuf := combine [uElems, uRem]
      have hlenSum : 104 * sd.receiverChains.length + 104 * (cap - sd.receiverChains.length) = 104 * cap := by
        omega
      rw [hlenSum, ← hszEq]
      rw [← ha50, ← ha58]
      ipm have b3 consuming [hCap, hPtr, hLen] by
        (bupd_uninit_triple64 (x0 + 0x48#64) (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 sd.receiverChains.length))
      v5_ipm_do (prog_ext_call! => _)
      v5_ipm_do prog_term
      v5_ipm_apply hblk13
  -- Loop Block 10: drop non-empty slice of ProtoChainOwn via dropChainAtom
  have hblk10 : ∀ (chs : List ProtoChainData) (elemPtr bufPtr : BitVec 64) (Frame : SepProp),
      chs ≠ [] → chs.length < 2 ^ 63 →
      ((ctx ∗ Frame ∗ ptsToUninit elemPtr (104 * chs.length) ∗ m.Heap pa sa) ⊢
        bctx.wpBlk 11 [Val.int .w64 x0, Val.int .w64 bufPtr]) →
      (ctx ∗ Frame ∗ ProtoChainSliceOwn m.Block elemPtr .full chs ∗ m.Heap pa sa) ⊢
        bctx.wpBlk 10 [Val.int .w64 x0, Val.int .w64 bufPtr,
          Val.int .w64 (BitVec.ofNat 64 chs.length), Val.int .w64 elemPtr] := by
    intro chs
    induction chs with
    | nil => intro _ _ _ hne; exact absurd rfl hne
    | cons ch rest ih =>
      intro elemPtr bufPtr Frame _ hlen hcont
      dsimp only [ProtoChainSliceOwn]
      ipm enter as [hC, hF, [hCh, hRest], hH]
      ipm have hChEx consuming hCh by (pack_exists_chain m.Block elemPtr ch)
      v5_ipm_do (prog_enter; prog_steps_block)
      v5_ipm_do (prog_ext_call! => _)
      v5_ipm_do prog_steps_block
      cases rest with
      | nil =>
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one] at hcont ⊢
        v5_ipm_apply hcont
      | cons ch' rest' =>
        have hne1 : (BitVec.ofNat 64 (rest'.length + 2) != 1#64) = true := by
          simp only [bne_iff_ne, ne_eq]
          have h := ofNat64_succ2_ne_one (k := rest'.length) (by simpa using hlen)
          exact beq_eq_false_iff_ne.mp h
        simp only [List.length_cons] at hne1 ⊢
        rw [hne1]; simp only [↓reduceIte]
        have hsub : BitVec.ofNat 64 (rest'.length + 2) - 1#64 = BitVec.ofNat 64 (rest'.length + 1) :=
          ofNat64_succ2_sub_one
        rw [hsub]
        have hih := ih (elemPtr + 104#64) bufPtr (Frame ∗ ptsToUninit elemPtr 104)
          (List.cons_ne_nil _ _) (by simp at hlen ⊢; omega) (by
            ipm enter as [hC', [hF', uCh'], uRest', hH']
            have he104 : elemPtr + BitVec.ofNat 64 104 = elemPtr + 104#64 := rfl
            rw [← he104]
            ipm have uAll := combine [uCh', uRest']
            have hmul : 104 + 104 * (ch' :: rest').length = 104 * (ch :: ch' :: rest').length := by
              simp [Nat.mul_add, Nat.add_comm]
            rw [hmul]
            v5_ipm_apply hcont)
        simp only [List.length_cons] at hih
        v5_ipm_apply hih
  -- Block 8: drop sd.receiverChains (at x0 + 0x48) -> B11 or B9 -> B10
  have hblk8 :
      (ctx ∗ (|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 0x18#64) 24) ∗
        (|==> ptsToUninit (x0 + 0x30#64) 24) ∗
        VecProtoChainOwn m.Block (x0 + 0x48#64) .full sd.receiverChains ∗
        RustVecU8Own m.Block (x0 + 0x60#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (x0 + 0x78#64) .full sd.pqRatchetState ∗
        (|==> ptsToUninit (x0 + 0x90#64) 104) ∗
        OptPendingPreKeyOwn m.Block (x0 + 0xf8#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (x0 + 0x128#64) .full sd.pendingKyberPreKey ∗
        (|==> ptsToUninit (x0 + 0x148#64) 16) ∗ m.Heap pa sa) ⊢ bctx.wpBlk 8 [Val.int .w64 x0] := by
    dsimp only [VecProtoChainOwn]; simp only [↓reduceIte]
    ipm enter as [hC, b0, b1, b2, [exists cap, [exists bufPtr, [pure hp, hCap, hPtr, hLen, hBuf]]],
      hAbk, hPq, b6, hPpk, hPkyb, b9, hH]
    have ha50 : x0 + 0x48#64 + 8#64 = x0 + 0x50#64 := by bv_omega
    have ha58 : x0 + 0x48#64 + 16#64 = (x0 + 0x50#64) + 8#64 := by bv_omega
    rw [ha50, ha58]
    by_cases hlen0 : sd.receiverChains.length = 0
    · v5_ipm_do (prog_enter; prog_steps_block)
      have heq0 : BitVec.ofNat 64 sd.receiverChains.length = 0#64 := by rw [hlen0]
      rw [heq0]; simp only [beq_self_eq_true, ↓reduceIte]
      have ha58' : (x0 + 0x50#64) + 8#64 = x0 + 0x58#64 := by bv_omega
      rw [ha58']
      have hEmpty : sd.receiverChains = [] := List.eq_nil_of_length_eq_zero hlen0
      have hBuf' : (if cap = 0 then emp
          else ProtoChainSliceOwn m.Block bufPtr .full sd.receiverChains ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * sd.receiverChains.length))
              (104 * (cap - sd.receiverChains.length)) ∗ m.Block bufPtr (104 * cap)) ⊢
          (if cap = 0 then emp
           else ptsToUninit bufPtr (104 * sd.receiverChains.length) ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * sd.receiverChains.length))
               (104 * (cap - sd.receiverChains.length)) ∗ m.Block bufPtr (104 * cap)) := by
        split
        · exact Entails.rfl
        · rw [hEmpty]; dsimp only [ProtoChainSliceOwn]; simp only [List.length_nil, Nat.mul_zero]
          ipm enter as [hEmp, uRem, hBlk]
          ipm have uEmpty consuming hEmp by
            (Entails.of_eq (AtomSep.ptsToUninit_zero bufPtr).symm)
          ipm frame!
      ipm have hBuf2 consuming hBuf by hBuf'
      rw [← heq0]
      v5_ipm_apply (hblk11 cap bufPtr hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1)
    · have hcap_ne : cap ≠ 0 := by omega
      simp only [hcap_ne, ↓reduceIte]
      ipm have [hSlice, uRem, hBlk] from hyp hBuf
      have hne0 : (BitVec.ofNat 64 sd.receiverChains.length == 0#64) = false := by
        rw [ofNat64_beq_zero_iff (by omega)]; simp [hlen0]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      have ha58' : (x0 + 0x50#64) + 8#64 = x0 + 0x58#64 := by bv_omega
      rw [ha58']
      have hchsNe : sd.receiverChains ≠ [] := fun h => hlen0 (by simp [h])
      have hloop := hblk10 sd.receiverChains bufPtr bufPtr
        ((|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 0x18#64) 24) ∗
          (|==> ptsToUninit (x0 + 0x30#64) 24) ∗
          ptsToU64 (x0 + 0x48#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (x0 + 0x50#64) .full bufPtr ∗
          ptsToU64 (x0 + 0x58#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * sd.receiverChains.length))
            (104 * (cap - sd.receiverChains.length)) ∗
          m.Block bufPtr (104 * cap) ∗
          RustVecU8Own m.Block (x0 + 0x60#64) .full sd.aliceBaseKey ∗
          RustVecU8Own m.Block (x0 + 0x78#64) .full sd.pqRatchetState ∗
          (|==> ptsToUninit (x0 + 0x90#64) 104) ∗
          OptPendingPreKeyOwn m.Block (x0 + 0xf8#64) .full sd.pendingPreKey ∗
          OptPendingKyberOwn m.Block (x0 + 0x128#64) .full sd.pendingKyberPreKey ∗
          (|==> ptsToUninit (x0 + 0x148#64) 16))
        hchsNe (by omega) (by
          ipm enter as [hC', [b0', b1', b2', hCap', hPtr', hLen', uRem', hBlk',
            hAbk', hPq', b6', hPpk', hPkyb', b9'], uElems', hH']
          have h11 := hblk11 cap bufPtr hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
          simp only [hcap_ne, ↓reduceIte] at h11
          v5_ipm_apply h11)
      v5_ipm_apply hloop
  -- Block 6: drop sd.senderChain (at x0 + 0x90) -> Block 8
  have hblk6 :
      (ctx ∗ (|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 0x18#64) 24) ∗
        (|==> ptsToUninit (x0 + 0x30#64) 24) ∗
        VecProtoChainOwn m.Block (x0 + 0x48#64) .full sd.receiverChains ∗
        RustVecU8Own m.Block (x0 + 0x60#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (x0 + 0x78#64) .full sd.pqRatchetState ∗
        OptProtoChainOwn m.Block (x0 + 0x90#64) .full sd.senderChain ∗
        OptPendingPreKeyOwn m.Block (x0 + 0xf8#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (x0 + 0x128#64) .full sd.pendingKyberPreKey ∗
        (|==> ptsToUninit (x0 + 0x148#64) 16) ∗ m.Heap pa sa) ⊢ bctx.wpBlk 6 [Val.int .w64 x0] := by
    cases hsc : sd.senderChain with
    | none =>
      dsimp only [OptProtoChainOwn]
      ipm enter as [hC, b0, b1, b2, hRchs, hAbk, hPq, [exists tail, [pure ht, hTag, hTail]], hPpk, hPkyb, b9, hH]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [niche_add_one_eq_zero]; simp only [↓reduceIte]
      ipm have b6 consuming [hTag, hTail] by (bupd_uninit_niche (x0 + 0x90#64) ht.2)
      v5_ipm_apply hblk8
    | some sc =>
      dsimp only [OptProtoChainOwn, ProtoChainOwn]
      ipm enter as [hC, b0, b1, b2, hRchs, hAbk, hPq,
        [pure hsc104, hSrk, hSrkp, hMks, hCk], hPpk, hPkyb, b9, hH]
      ipm have [exists scCap, [exists scPtr, [pure hscP, hCap, hPtr, hLen, hBuf]]] consuming hSrk by
        (rustVecU8Own_unfold m.Block (x0 + 0x90#64) sc.senderRatchetKey)
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [add_one_beq_zero_of_lt_pow63 hscP.2.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Repack ProtoChainOwn for dropChainAtom call in Block 7
      have hrepack :
          (ptsToU64 (x0 + 0x90#64) .full (BitVec.ofNat 64 scCap) ∗
            ptsToU64 (x0 + 0x90#64 + 8#64) .full scPtr ∗
            ptsToU64 (x0 + 0x90#64 + 16#64) .full (BitVec.ofNat 64 sc.senderRatchetKey.length) ∗
            (if scCap = 0 then emp
             else ptsTo scPtr .full sc.senderRatchetKey ∗
               ptsToUninit (scPtr + BitVec.ofNat 64 sc.senderRatchetKey.length)
                 (scCap - sc.senderRatchetKey.length) ∗ m.Block scPtr scCap) ∗
            RustVecU8Own m.Block (x0 + 0x90#64 + 24#64) .full sc.senderRatchetKeyPrivate ∗
            VecProtoMessageKeyOwn m.Block (x0 + 0x90#64 + 48#64) .full sc.messageKeys ∗
            OptProtoChainKeyOwn m.Block (x0 + 0x90#64 + 72#64) .full sc.chainKey) ⊢
          AnyProtoChainOwn m.Block (x0 + 0x90#64) := by
        ipm enter as [hCap', hPtr', hLen', hBuf', hSrkp', hMks', hCk']
        dsimp only [AnyProtoChainOwn]
        ipm goal exists sc
        dsimp only [ProtoChainOwn, RustVecU8Own]; simp only [↓reduceIte]
        ipm goal split; · exact hsc104
        ipm goal split left [hCap', hPtr', hLen', hBuf']
        · ipm goal exists scCap
          ipm goal exists scPtr
          ipm goal split; · exact hscP
          ipm frame!
        · ipm frame!
      ipm have hScEx consuming [hCap, hPtr, hLen, hBuf, hSrkp, hMks, hCk] by hrepack
      v5_ipm_do (prog_enter; prog_ext_call! => _)
      v5_ipm_do prog_term
      ipm have b6 by (AtomSep.bupd_intro (ptsToUninit (x0 + 0x90#64) 104))
      v5_ipm_apply hblk8
  -- Block 4: drop sd.rootKey (at x0 + 0x30) -> Block 6
  have hblk4 :
      (ctx ∗ (|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 0x18#64) 24) ∗
        RustVecU8Own m.Block (x0 + 0x30#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (x0 + 0x48#64) .full sd.receiverChains ∗
        RustVecU8Own m.Block (x0 + 0x60#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (x0 + 0x78#64) .full sd.pqRatchetState ∗
        OptProtoChainOwn m.Block (x0 + 0x90#64) .full sd.senderChain ∗
        OptPendingPreKeyOwn m.Block (x0 + 0xf8#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (x0 + 0x128#64) .full sd.pendingKyberPreKey ∗
        (|==> ptsToUninit (x0 + 0x148#64) 16) ∗ m.Heap pa sa) ⊢ bctx.wpBlk 4 [Val.int .w64 x0] := by
    ipm enter as [hC, b0, b1, hRk, hRchs, hAbk, hPq, hSc, hPpk, hPkyb, b9, hH]
    ipm have [exists c, [exists p, [pure hp, hCap, hPtr, hLen, hBuf]]] consuming hRk by
      (rustVecU8Own_unfold m.Block (x0 + 0x30#64) sd.rootKey)
    have ha38 : x0 + 0x30#64 + 8#64 = x0 + 0x38#64 := by bv_omega
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm have b2 consuming [hCap, hPtr, hLen] by
        (bupd_uninit_triple64 (x0 + 0x30#64) 0#64 p (BitVec.ofNat 64 sd.rootKey.length))
      v5_ipm_apply hblk6
    · simp only [hc0, ↓reduceIte]
      ipm have [hBs, hRem, hBlk] from hyp hBuf
      have hne : (BitVec.ofNat 64 c == 0#64) = false := by
        rw [ofNat64_beq_zero_iff hp.2.2.1]; simp [hc0]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ha38]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [← ha38]
      ipm update [uBs, hBlk'] consuming [hBs, hRem, hBlk] by
        (bupd_uninit_vec_for_dealloc m.Block p sd.rootKey c hp.2.1 (by omega))
      ipm have b2 consuming [hCap, hPtr, hLen] by
        (bupd_uninit_triple64 (x0 + 0x30#64) (BitVec.ofNat 64 c) p (BitVec.ofNat 64 sd.rootKey.length))
      v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hp.2.2.2.1⟩)
      v5_ipm_do prog_term
      v5_ipm_apply hblk6
  -- Block 2: drop sd.remoteIdentityPublic (at x0 + 0x18) -> Block 4
  have hblk2 :
      (ctx ∗ (|==> ptsToUninit x0 24) ∗
        RustVecU8Own m.Block (x0 + 0x18#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (x0 + 0x30#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (x0 + 0x48#64) .full sd.receiverChains ∗
        RustVecU8Own m.Block (x0 + 0x60#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (x0 + 0x78#64) .full sd.pqRatchetState ∗
        OptProtoChainOwn m.Block (x0 + 0x90#64) .full sd.senderChain ∗
        OptPendingPreKeyOwn m.Block (x0 + 0xf8#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (x0 + 0x128#64) .full sd.pendingKyberPreKey ∗
        (|==> ptsToUninit (x0 + 0x148#64) 16) ∗ m.Heap pa sa) ⊢ bctx.wpBlk 2 [Val.int .w64 x0] := by
    ipm enter as [hC, b0, hRip, hRk, hRchs, hAbk, hPq, hSc, hPpk, hPkyb, b9, hH]
    ipm have [exists c, [exists p, [pure hp, hCap, hPtr, hLen, hBuf]]] consuming hRip by
      (rustVecU8Own_unfold m.Block (x0 + 0x18#64) sd.remoteIdentityPublic)
    have ha20 : x0 + 0x18#64 + 8#64 = x0 + 0x20#64 := by bv_omega
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm have b1 consuming [hCap, hPtr, hLen] by
        (bupd_uninit_triple64 (x0 + 0x18#64) 0#64 p (BitVec.ofNat 64 sd.remoteIdentityPublic.length))
      v5_ipm_apply hblk4
    · simp only [hc0, ↓reduceIte]
      ipm have [hBs, hRem, hBlk] from hyp hBuf
      have hne : (BitVec.ofNat 64 c == 0#64) = false := by
        rw [ofNat64_beq_zero_iff hp.2.2.1]; simp [hc0]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ha20]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [← ha20]
      ipm update [uBs, hBlk'] consuming [hBs, hRem, hBlk] by
        (bupd_uninit_vec_for_dealloc m.Block p sd.remoteIdentityPublic c hp.2.1 (by omega))
      ipm have b1 consuming [hCap, hPtr, hLen] by
        (bupd_uninit_triple64 (x0 + 0x18#64) (BitVec.ofNat 64 c) p (BitVec.ofNat 64 sd.remoteIdentityPublic.length))
      v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hp.2.2.2.1⟩)
      v5_ipm_do prog_term
      v5_ipm_apply hblk4
  -- Entry Block 0: drop sd.localIdentityPublic (at x0) -> Block 2
  dsimp only [SessionStructureOwn]
  ipm enter as [hC, [pure _, hLip, hRip, hRk, hRchs, hAbk, hPq, hSc, hPpk, hPkyb, hV, hPc, hRr, hLr], hH]
  have ha14c : x0 + 0x148#64 + 4#64 = x0 + 0x14c#64 := by bv_omega
  have ha150 : x0 + 0x148#64 + 8#64 = x0 + 0x150#64 := by bv_omega
  have ha154 : x0 + 0x148#64 + 12#64 = x0 + 0x154#64 := by bv_omega
  rw [← ha14c, ← ha150, ← ha154]
  ipm have b9 consuming [hV, hPc, hRr, hLr] by
    (bupd_uninit_four_u32 (x0 + 0x148#64) sd.sessionVersion sd.previousCounter
      sd.remoteRegistrationId sd.localRegistrationId)
  ipm have [exists c, [exists p, [pure hp, hCap, hPtr, hLen, hBuf]]] consuming hLip by
    (rustVecU8Own_unfold m.Block x0 sd.localIdentityPublic)
  by_cases hc0 : c = 0
  · simp only [hc0, ↓reduceIte]
    v5_ipm_do prog_steps_block
    ipm have b0 consuming [hCap, hPtr, hLen] by
      (bupd_uninit_triple64 x0 0#64 p (BitVec.ofNat 64 sd.localIdentityPublic.length))
    v5_ipm_apply hblk2
  · simp only [hc0, ↓reduceIte]
    ipm have [hBs, hRem, hBlk] from hyp hBuf
    have hne : (BitVec.ofNat 64 c == 0#64) = false := by
      rw [ofNat64_beq_zero_iff hp.2.2.1]; simp [hc0]
    v5_ipm_do prog_steps_block
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm update [uBs, hBlk'] consuming [hBs, hRem, hBlk] by
      (bupd_uninit_vec_for_dealloc m.Block p sd.localIdentityPublic c hp.2.1 (by omega))
    ipm have b0 consuming [hCap, hPtr, hLen] by
      (bupd_uninit_triple64 x0 (BitVec.ofNat 64 c) p (BitVec.ofNat 64 sd.localIdentityPublic.length))
    v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hp.2.2.2.1⟩)
    v5_ipm_do prog_term
    v5_ipm_apply hblk2

public section

theorem drop_glue_session_structure_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail : Nat)
    (hpl : DropDeps onExit pl ctx m.Heap m.Block m.freeStackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded dropSessionStructureAtom pl)
    (hcode_ch : ctx ⊢ CodeAtomLoaded dropChainAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropSessionStructureAtom.id) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd physAvail slotsAvail m.freeStackNeed) := by
  open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5 in
  refine abiCallOk_bupd_post ?_
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded dropSessionStructureAtom pl :=
    Entails.trans (Entails.of_eq (AtomSep.sepConj_emp ctx).symm)
      (Entails.trans (AtomSep.sepConj_elim_right ctx emp)
        (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers dropSessionStructureAtom.id)))
  let callees :=
    [drop3DeallocCallee (ccTable := GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_ccTable)
      m physAvail slotsAvail hpl,
     drop3ChainCallee m physAvail slotsAvail hpl hcode_ch]
  refine abiCallOk_of_midFn_ext (onExit := onExit) (ctx := ctx)
    (ccTable := GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_ccTable)
    (flavor := .sysv) (entryAddr := pl.atomAddr dropSessionStructureAtom.id)
    2 0 1 0 GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_l2 callees
    (96 + m.freeStackNeed)
    (fun xs => match xs with
      | [x0] => ⌜x0 = selfPtr⌝ ∗ SessionStructureOwn m.Block selfPtr .full sd ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit selfPtr 344 ∗ m.Heap physAvail slotsAvail))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      have hss := GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_lowerSoundWith
        onExit pl ctx envCtx (48 + m.freeStackNeed)
        (fun d => Arm64ExtCallee.stackOf 2 (96 + m.freeStackNeed) callees d.sym)
        hcode hven
        (by
          intro d hd
          simp only [GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_hints,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · simp [callees, drop3DeallocCallee, drop3ChainCallee, Arm64ExtCallee.stackOf,
              Arm64ExtCallee.ofAbiCallOk]
          · simp [callees, drop3DeallocCallee, drop3ChainCallee, Arm64ExtCallee.stackOf,
              Arm64ExtCallee.ofAbiCallOk])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_hints,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact ⟨rfl, rfl, by
              simp [callees, drop3DeallocCallee, drop3ChainCallee, Arm64ExtCallee.symAddrOf,
                Arm64ExtCallee.ofAbiCallOk, LinkPlacement.resolveTarget, rustDeallocSym]⟩
          · exact ⟨rfl, rfl, by
              have hid : dropChainAtom.id = { unit := "libsignal_cli_ratchet", idx := 19 } := rfl
              have h10 : (1 == 0) = false := rfl
              simp only [callees, drop3DeallocCallee, drop3ChainCallee, Arm64ExtCallee.symAddrOf,
                Arm64ExtCallee.ofAbiCallOk, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
                List.foldr, h10, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hid,
                show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
              exact congrArg pl.atomAddr rfl⟩))
      by
        have hst : GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_hints.frameSize +
            (48 + m.freeStackNeed) = 96 + m.freeStackNeed := by
          dsimp [GeneratedLean.VDec.CliV5RatchetDrop31Decomp.cliRatchetDrop31_hints]; omega
        rw [hst] at hss
        exact hss)
    (by
      intro args hargs
      match args, hargs with
      | [x0], _ =>
        ipm enter as [hC, [pure hx0, hSd, hH]]
        subst hx0
        v5_ipm_apply (drop_ss_wp m x0 sd physAvail slotsAvail hpl hcode_ch))
    (hEntryCc := by decide +kernel)
    (hNodup := by simp [callees, drop3DeallocCallee, drop3ChainCallee, Arm64ExtCallee.ofAbiCallOk])
    (hSelfNotIn := by simp [callees, drop3DeallocCallee, drop3ChainCallee, Arm64ExtCallee.ofAbiCallOk])

theorem drop_glue_session_structure_rd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr dropSessionStructureAtom.id) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_session_structure_code_ok m selfPtr sd physAvail slotsAvail
    ⟨hpl.no_veneers, fun ptr req pa sa => dealloc_no_refund_in_hrm_ctx m ptr req pa sa hpl hrt hm⟩
    (rd_ctx_drop_ss_code hctx) (rd_ctx_drop_chain_code hctx)

theorem drop_glue_session_structure_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr dropSessionStructureAtom.id) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_session_structure_code_ok m selfPtr sd physAvail slotsAvail
    ⟨hpl.no_veneers, fun ptr req pa sa => dealloc_no_refund_in_hrm_ctx m ptr req pa sa hpl hrt hm⟩
    (ctx_drop_ss_code hctx) (ctx_drop_chain_code hctx)

end

end LibsignalBinary.Proofs.Cli.RatchetDrop3
