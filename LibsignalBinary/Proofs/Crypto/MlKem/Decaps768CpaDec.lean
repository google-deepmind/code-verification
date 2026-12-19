/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecA
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecB
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0

/-!
# ML-KEM-768 `decapsulate_compressed_key` CPA-Dec, `G`/`J` Hashes, & `t_hat` Unpack (`Decaps768CpaDec`)

Exposes `decapsSaveArea`, `mWord`, and `mSpillSlots` (matching `Decaps768ReencVPrep`), and proves
`step_cpaDec` (`+0x1940 -> +0x3fd0`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDec

open Arm64 (leBytes32 leBytes64 leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepProp StackBelow ptsTo ptsToUninit regsOwn)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RelocSite step_atom_call26_frameX30)
open LibsignalBinary.Generated.Crypto (libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 polyNtt byteDecodeMod decodeAndDecompress indCpaDecrypt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_512List shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (sha3_512List_length shake256List_length)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_72_06Atom keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts keccakSlicePairBytes
  keccak2_72_06SingleSpec keccak2_72_06SingleSpec_frameX30 keccak2_136_1fSingleSpec keccak2_136_1fSingleSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (decapsulateNeonAtom decapsulateNeonAtom_len Decaps768Placement
  Decaps768LoadedCtx decapsCtx_keccak2_72_06_single_ok decapsCtx_keccak2_136_1f_single_ok poly16ToBytes poly16ToBytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure (decapsCtx_neonCode)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (add_off_bv64 ctx_decapsNeon step_decaps_memset_uninit step_decaps_memcpy_uninit)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecA (zeroSlots16 zeroSlots16_to_uninitSlots sp_off_bound word32OfBytesLE_of_slice4 step_tHat_loop0 step_tHat_loop1)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecB (step_cpaDec_mPrime step_tHat_loop2)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (subAtom shiftPl codeAtomLoaded_subslice_noRelocs uninitSlots ptsToUninit_eq_uninitSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (bind_regs with_subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (uninit_split_at ptsTo_merge_at ptsTo_byte_merge reaches_demote_ptsTo
  keccak_desc_merge readSlice1_elem0 zext64_trunc32_eq zext64_trunc8_eq leBytes128_pair_32 leBytes128_slice16_pair_take32 leBytes128_slice16_pair_drop32)

/-! ## 1. Shared Boundary Definitions (`decapsSaveArea`, `mWord`, `mSpillSlots`) -/

@[expose] def decapsSaveArea (sp : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (sp + 0x64c0#64) .full (leBytes64 (rb0.simd.v15.truncate 64) ++ leBytes64 (rb0.simd.v14.truncate 64)) ∗
  ptsTo (sp + 0x64d0#64) .full (leBytes64 (rb0.simd.v13.truncate 64) ++ leBytes64 (rb0.simd.v12.truncate 64)) ∗
  ptsTo (sp + 0x64e0#64) .full (leBytes64 (rb0.simd.v11.truncate 64) ++ leBytes64 (rb0.simd.v10.truncate 64)) ∗
  ptsTo (sp + 0x64f0#64) .full (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
  ptsTo (sp + 0x6500#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp + 0x6510#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (sp + 0x6520#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (sp + 0x6530#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (sp + 0x6540#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (sp + 0x6550#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

@[expose] def mWord (m' : List (BitVec 8)) (i : Nat) : BitVec 32 :=
  (m'.getD i 0#8).zeroExtend 32

@[expose] def mSpillSlots (sp : BitVec 64) (m' : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x08#64) .full (leBytes32 (mWord m' 1) ++ leBytes32 (mWord m' 0)) ∗
  ptsTo (sp + 0x10#64) .full (leBytes32 (mWord m' 3) ++ leBytes32 (mWord m' 2)) ∗
  ptsTo (sp + 0x18#64) .full (leBytes32 (mWord m' 4)) ∗
  ptsTo (sp + 0x1c#64) .full (leBytes32 (mWord m' 5)) ∗
  ptsTo (sp + 0x20#64) .full (leBytes32 (mWord m' 7) ++ leBytes32 (mWord m' 6)) ∗
  ptsTo (sp + 0x28#64) .full (leBytes32 (mWord m' 8) ++ leBytes32 (mWord m' 9)) ∗
  ptsTo (sp + 0x30#64) .full (leBytes32 (mWord m' 11) ++ leBytes32 (mWord m' 10)) ∗
  ptsTo (sp + 0x38#64) .full (leBytes32 (mWord m' 12) ++ leBytes32 (mWord m' 13)) ∗
  ptsTo (sp + 0x40#64) .full (leBytes32 (mWord m' 14) ++ leBytes32 (mWord m' 15)) ∗
  ptsTo (sp + 0x48#64) .full (leBytes32 (mWord m' 17) ++ leBytes32 (mWord m' 16)) ∗
  ptsTo (sp + 0x50#64) .full (leBytes32 (mWord m' 18) ++ leBytes32 (mWord m' 19)) ∗
  ptsTo (sp + 0x58#64) .full (leBytes32 (mWord m' 21) ++ leBytes32 (mWord m' 20)) ∗
  ptsTo (sp + 0x60#64) .full (leBytes32 (mWord m' 22) ++ leBytes32 (mWord m' 23)) ∗
  ptsTo (sp + 0x68#64) .full (leBytes32 (mWord m' 25) ++ leBytes32 (mWord m' 24)) ∗
  ptsTo (sp + 0x70#64) .full (leBytes32 (mWord m' 29)) ∗
  ptsTo (sp + 0x74#64) .full (leBytes32 (mWord m' 26) ++ leBytes32 (mWord m' 27)) ∗
  ptsTo (sp + 0x7c#64) .full (leBytes32 (mWord m' 31) ++ leBytes32 (mWord m' 30)) ∗
  ptsTo (sp + 0x84#64) .full (leBytes32 (mWord m' 28))

/-! ## 2. Call-Site, Sub-Atom, & `dkBs` Split Combinators -/

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true := by rfl) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private theorem fast_subAtom_eq {idx start len : Nat} {bs : List (BitVec 8)}
    (hlen : AtomSep.Process.fastLenBytes bs = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes bs (AtomSep.Process.fastDropBytes start decapsulateNeonAtom.bytes)).isSome = true := by rfl) :
    subAtom idx bs = subAtom idx ((decapsulateNeonAtom.bytes.drop start).take len) :=
  congrArg (subAtom idx) (fast_slice_eq hlen hm)

private theorem fast_call26_word {off : Nat}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off decapsulateNeonAtom.bytes) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    word32OfBytesLE decapsulateNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private theorem reaches_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q : SepProp} {post : BitVec 64 → SepProp} (hreach : Reaches onExit pc Q post) (hPQ : P ⊢ Q) :
    Reaches onExit pc P post := Reaches.mono_pre hPQ hreach

private theorem merge_pair128_eq (sp : BitVec 64) (off off2 : Nat) {w0 w1 : BitVec 128} {bs : List (BitVec 8)}
    (h : leBytes128 w0 ++ leBytes128 w1 = bs) (hoff : off + 16 = off2 := by decide) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 w0) ∗
      ptsTo (sp + BitVec.ofNat 64 off2) .full (leBytes128 w1)) = ptsTo (sp + BitVec.ofNat 64 off) .full bs := by
  subst hoff; simpa only [AtomSep.Pure.leBytes128_length, h] using
    ptsTo_merge_at (base := sp) (off := off) (dq := .full) (bs1 := leBytes128 w0) (bs2 := leBytes128 w1) (by simp)

private theorem call_keccak06_3bac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (hk : KeccakNeonContracts pl) (p : BitVec 64) (msg : List (BitVec 8))
    {rb : MachineRegs} {cap : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 720 ≤ cap) (hlen_lt : msg.length < 72) (hp_bnd : p.toNat + msg.length ≤ 2 ^ 64)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x3bb0)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          ptsTo rb.x0 .full (keccakSlicePairBytes p msg.length p msg.length) ∗
          ptsTo p .full msg ∗ ptsTo rb.x1 .full (sha3_512List msg) ∗ ptsTo rb.x2 .full (sha3_512List msg) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x3bac)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full (keccakSlicePairBytes p msg.length p msg.length) ∗
        ptsTo p .full msg ∗ ptsToUninit rb.x1 64 ∗ ptsToUninit rb.x2 64 ∗ R) post := by
  let r : RelocSite := { offset := 0x3bac, kind := .call26, target := .atom keccak2_72_06Atom.id 0, addend := 0 }
  have hok : AbiCallOk onExit (pl.callTarget decapsulateNeonAtom.id 0x3bac r.target)
      (Decaps768LoadedCtx pl) (keccak2_72_06SingleSpec .full .full p msg) := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ (hpl.veneer_neon 0x3bac (by decide))]
    simpa [r, LinkPlacement.targetBase] using decapsCtx_keccak2_72_06_single_ok hk .full .full p msg
  have hpure : msg.length < 72 ∧ p.toNat + msg.length ≤ 2 ^ 64 := ⟨hlen_lt, hp_bnd⟩
  refine reaches_frame
    (step_atom_call26_frameX30 (r := r) (keccak2_72_06SingleSpec_frameX30 .full .full p msg)
      (ctx_decapsNeon pl) rfl rfl rfl rfl fast_call26_word
      (by decide) hsp hcap hok fun rb' hcs => ?_)
    (by dsimp -zeta only [keccak2_72_06SingleSpec]; rw [eq_true hpure, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_cancel; exact AtomSep.Entails.rfl)
  rw [add_off_bv64 _ 0x3bac 4 0x3bb0 rfl]; dsimp -zeta only [keccak2_72_06SingleSpec]
  exact reaches_frame (hcont rb' hcs) (by sep_cancel)

private theorem call_keccak1f_3c48 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (hk : KeccakNeonContracts pl) (p : BitVec 64) (msg : List (BitVec 8))
    {rb : MachineRegs} {cap : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 1136 ≤ cap) (hx2 : rb.x2 = 32#64) (hx4 : rb.x4 = 32#64)
    (hlen_lt : msg.length < 2 ^ 32) (hp_bnd : p.toNat + msg.length ≤ 2 ^ 64)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x3c4c)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          ptsTo rb.x0 .full (keccakSlicePairBytes p msg.length p msg.length) ∗
          ptsTo p .full msg ∗ ptsTo rb.x1 .full (shake256List 32 msg) ∗ ptsTo rb.x3 .full (shake256List 32 msg) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x3c48)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full (keccakSlicePairBytes p msg.length p msg.length) ∗
        ptsTo p .full msg ∗ ptsToUninit rb.x1 32 ∗ ptsToUninit rb.x3 32 ∗ R) post := by
  let r : RelocSite := { offset := 0x3c48, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 }
  have hok : AbiCallOk onExit (pl.callTarget decapsulateNeonAtom.id 0x3c48 r.target)
      (Decaps768LoadedCtx pl) (keccak2_136_1fSingleSpec 32 .full .full p msg) := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ (hpl.veneer_neon 0x3c48 (by decide))]
    simpa [r, LinkPlacement.targetBase] using decapsCtx_keccak2_136_1f_single_ok hk 32 .full .full p msg
  have hpure : (32 = 32 ∨ 32 = 128) ∧ rb.x2 = BitVec.ofNat 64 32 ∧ rb.x4 = BitVec.ofNat 64 32 ∧
      msg.length < 2 ^ 32 ∧ p.toNat + msg.length ≤ 2 ^ 64 := ⟨Or.inl rfl, hx2, hx4, hlen_lt, hp_bnd⟩
  refine reaches_frame
    (step_atom_call26_frameX30 (r := r) (keccak2_136_1fSingleSpec_frameX30 32 .full .full p msg)
      (ctx_decapsNeon pl) rfl rfl rfl rfl fast_call26_word
      (by decide) hsp hcap hok fun rb' hcs => ?_)
    (by dsimp -zeta only [keccak2_136_1fSingleSpec]; rw [eq_true hpure, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_cancel; exact AtomSep.Entails.rfl)
  rw [add_off_bv64 _ 0x3c48 4 0x3c4c rfl]; dsimp -zeta only [keccak2_136_1fSingleSpec]
  exact reaches_frame (hcont rb' hcs) (by sep_cancel)

private theorem enter_seg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {idx start len : Nat} {seg : CodeAtom} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hseg : seg = subAtom idx ((decapsulateNeonAtom.bytes.drop start).take len))
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide) (hbnd : start + len ≤ 56724 := by decide)
    (hrel : decapsulateNeonAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide)
    (hpre : P ⊢ Decaps768LoadedCtx pl ∗ R)
    (hstep : ∀ pl' : LinkPlacement, pl'.atomAddr seg.id = pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start →
      Reaches onExit (pl'.atomAddr seg.id + 0#64) (CodeAtomLoaded seg pl' ∗ (R ∗ Decaps768LoadedCtx pl)) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start) P post := by
  refine Reaches.mono_pre hpre (with_subAtom (decapsCtx_neonCode pl) ?_
    (reaches_frame (hstep (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)) rfl) (by sep_perm)))
  subst hseg; exact codeAtomLoaded_subslice_noRelocs decapsulateNeonAtom_len (start := start) (len := len) rfl hlen4 hstart4 (by decide) hbnd hrel

private theorem exit_seg {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    {start len endOff : Nat} {seg : CodeAtom} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hpl' : pl'.atomAddr seg.id = pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)
    (hend : start + len = endOff := by decide) (hPQ : P ⊢ Q)
    (hcont : Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff) Q post) :
    Reaches onExit (pl'.atomAddr seg.id + BitVec.ofNat 64 len) (CodeAtomLoaded seg pl' ∗ P) post := by
  rw [hpl', BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  exact Reaches.mono_pre (Entails.trans (AtomSep.sepConj_elim_right _ _) hPQ) hcont

private theorem ptsTo_dk2400_split {dkPtr : BitVec 64} {dq : Dfrac} {dkBs : List (BitVec 8)} (hdk : dkBs.length = 2400) :
    ptsTo dkPtr dq dkBs =
      (ptsTo dkPtr dq (dkBs.take 1152) ∗ ptsTo (dkPtr + 0x480#64) dq ((dkBs.drop 1152).take 384) ∗
       ptsTo (dkPtr + 0x600#64) dq ((dkBs.drop 1536).take 384) ∗ ptsTo (dkPtr + 0x780#64) dq ((dkBs.drop 1920).take 384) ∗
       ptsTo (dkPtr + 0x900#64) dq ((dkBs.drop 2304).take 32) ∗ ptsTo (dkPtr + 0x920#64) dq ((dkBs.drop 2336).take 32) ∗
       ptsTo (dkPtr + 0x940#64) dq ((dkBs.drop 2368).take 32)) := by
  have hsplit : ∀ (a : BitVec 64) (xs : List (BitVec 8)) (m : Nat), m ≤ xs.length → xs.length ≤ 2400 →
      ptsTo a dq xs = (ptsTo a dq (xs.take m) ∗ ptsTo (a + BitVec.ofNat 64 m) dq (xs.drop m)) := by
    intro a xs m hm _; conv_lhs => rw [← List.take_append_drop m xs]
    rw [AtomSep.ptsTo_append (by rw [List.length_take_of_le hm, List.length_drop]; omega), List.length_take_of_le hm]
  rw [hsplit dkPtr dkBs 1152 (by omega) (by omega), hsplit _ (dkBs.drop 1152) 384 (by simp [hdk]) (by simp [hdk]),
      hsplit _ ((dkBs.drop 1152).drop 384) 384 (by simp [hdk]) (by simp [hdk]),
      hsplit _ (((dkBs.drop 1152).drop 384).drop 384) 384 (by simp [hdk]) (by simp [hdk]),
      hsplit _ ((((dkBs.drop 1152).drop 384).drop 384).drop 384) 32 (by simp [hdk]) (by simp [hdk]),
      hsplit _ (((((dkBs.drop 1152).drop 384).drop 384).drop 384).drop 32) 32 (by simp [hdk]) (by simp [hdk])]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, ← BitVec.ofNat_add]
  conv_lhs => rw [show dkBs.drop 2368 = (dkBs.drop 2368).take 32 from (List.take_of_length_le (by rw [List.length_drop, hdk])).symm]

/-! ## 3. `mSpillSlots` & `G(m' || h)` / `J(z || ct)` Pipeline (`+0x3978 -> +0x3c70`) -/

private def mSpillGA (sp : BitVec 64) (m' : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x08#64) .full (leBytes32 (mWord m' 1) ++ leBytes32 (mWord m' 0)) ∗ ptsTo (sp + 0x10#64) .full (leBytes32 (mWord m' 3) ++ leBytes32 (mWord m' 2)) ∗
  ptsTo (sp + 0x18#64) .full (leBytes32 (mWord m' 4)) ∗ ptsTo (sp + 0x1c#64) .full (leBytes32 (mWord m' 5)) ∗
  ptsTo (sp + 0x20#64) .full (leBytes32 (mWord m' 7) ++ leBytes32 (mWord m' 6)) ∗ ptsTo (sp + 0x28#64) .full (leBytes32 (mWord m' 8) ++ leBytes32 (mWord m' 9)) ∗
  ptsTo (sp + 0x30#64) .full (leBytes32 (mWord m' 11) ++ leBytes32 (mWord m' 10)) ∗ ptsTo (sp + 0x38#64) .full (leBytes32 (mWord m' 12) ++ leBytes32 (mWord m' 13)) ∗
  ptsTo (sp + 0x40#64) .full (leBytes32 (mWord m' 14) ++ leBytes32 (mWord m' 15))

private def mSpillGB (sp : BitVec 64) (m' : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x48#64) .full (leBytes32 (mWord m' 17) ++ leBytes32 (mWord m' 16)) ∗ ptsTo (sp + 0x50#64) .full (leBytes32 (mWord m' 18) ++ leBytes32 (mWord m' 19)) ∗
  ptsTo (sp + 0x58#64) .full (leBytes32 (mWord m' 21) ++ leBytes32 (mWord m' 20)) ∗ ptsTo (sp + 0x60#64) .full (leBytes32 (mWord m' 22) ++ leBytes32 (mWord m' 23)) ∗
  ptsTo (sp + 0x68#64) .full (leBytes32 (mWord m' 25) ++ leBytes32 (mWord m' 24)) ∗ ptsTo (sp + 0x70#64) .full (leBytes32 (mWord m' 29)) ∗
  ptsTo (sp + 0x74#64) .full (leBytes32 (mWord m' 26) ++ leBytes32 (mWord m' 27)) ∗ ptsTo (sp + 0x7c#64) .full (leBytes32 (mWord m' 31) ++ leBytes32 (mWord m' 30)) ∗
  ptsTo (sp + 0x84#64) .full (leBytes32 (mWord m' 28))

private theorem mSpill_fold2 (sp : BitVec 64) (m' : List (BitVec 8)) :
    (mSpillGA sp m' ∗ mSpillGB sp m') = mSpillSlots sp m' := by simp only [mSpillSlots, mSpillGA, mSpillGB, AtomSep.sepConj_assoc]
private def decU8GA (m : List (BitVec 8)) : List (BitVec 8) :=
  [m.getD 0 0#8, m.getD 1 0#8, m.getD 2 0#8, m.getD 3 0#8, m.getD 4 0#8, m.getD 5 0#8, m.getD 6 0#8, m.getD 7 0#8,
   m.getD 8 0#8, m.getD 9 0#8, m.getD 10 0#8, m.getD 11 0#8, m.getD 12 0#8, m.getD 13 0#8, m.getD 14 0#8, m.getD 15 0#8]
private def decU8GB (m : List (BitVec 8)) : List (BitVec 8) :=
  [m.getD 16 0#8, m.getD 17 0#8, m.getD 18 0#8, m.getD 19 0#8, m.getD 20 0#8, m.getD 21 0#8, m.getD 22 0#8, m.getD 23 0#8,
   m.getD 24 0#8, m.getD 25 0#8, m.getD 26 0#8, m.getD 27 0#8, m.getD 28 0#8, m.getD 29 0#8, m.getD 30 0#8, m.getD 31 0#8]
private theorem decU8_fold2 (sp : BitVec 64) {m : List (BitVec 8)} (hm : m.length = 32) :
    (ptsTo (sp + 0x11d0#64) .full (decU8GA m) ∗ ptsTo (sp + 0x11e0#64) .full (decU8GB m)) = ptsTo (sp + 0x11d0#64) .full m := by
  have u := ptsTo_merge_at (base := sp) (off := 0x11d0) (dq := .full) (bs1 := decU8GA m) (bs2 := decU8GB m) (by change 16 + 16 ≤ 2 ^ 64; decide)
  have l0 : (decU8GA m).length = 16 := rfl; rw [l0] at u; simp only [Nat.reduceAdd] at u; rw [u]; congr 1
  apply List.ext_getElem (by simp [decU8GA, decU8GB, hm]); intro i _ h2
  dsimp only [decU8GA, decU8GB, List.cons_append, List.nil_append]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals first | omega | simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

private def segGA : CodeAtom := subAtom 440 (kyber_slice_bytes% decapsulateNeonAtom 0x3978 0x120) private def segGB : CodeAtom := subAtom 441 (kyber_slice_bytes% decapsulateNeonAtom 0x3a98 0x114)
private def segPostG : CodeAtom := subAtom 444 (kyber_slice_bytes% decapsulateNeonAtom 0x3bb0 0x2c) private def segPreJ1 : CodeAtom := subAtom 445 (kyber_slice_bytes% decapsulateNeonAtom 0x3be0 0x24)
private def segPreJ2 : CodeAtom := subAtom 446 (kyber_slice_bytes% decapsulateNeonAtom 0x3c08 0x40) private def segTHatInit : CodeAtom := subAtom 447 (kyber_slice_bytes% decapsulateNeonAtom 0x3c4c 0x20)
private theorem lGA : segGA.bytes.length = 0x120 := rfl private theorem rGA : segGA.relocs = [] := rfl private theorem aGA : Nat.max segGA.align 4 % 4 = 0 := rfl
private theorem lGB : segGB.bytes.length = 0x114 := rfl private theorem rGB : segGB.relocs = [] := rfl private theorem aGB : Nat.max segGB.align 4 % 4 = 0 := rfl
private theorem lPG : segPostG.bytes.length = 0x2c := rfl private theorem rPG : segPostG.relocs = [] := rfl private theorem aPG : Nat.max segPostG.align 4 % 4 = 0 := rfl
private theorem lJ1 : segPreJ1.bytes.length = 0x24 := rfl private theorem rJ1 : segPreJ1.relocs = [] := rfl private theorem aJ1 : Nat.max segPreJ1.align 4 % 4 = 0 := rfl
private theorem lJ2 : segPreJ2.bytes.length = 0x40 := rfl private theorem rJ2 : segPreJ2.relocs = [] := rfl private theorem aJ2 : Nat.max segPreJ2.align 4 % 4 = 0 := rfl
private theorem lTI : segTHatInit.bytes.length = 0x20 := rfl private theorem rTI : segTHatInit.relocs = [] := rfl private theorem aTI : Nat.max segTHatInit.align 4 % 4 = 0 := rfl

private abbrev Preserve22_29 (a b : MachineRegs) : Prop :=
  b.x22 = a.x22 ∧ b.x23 = a.x23 ∧ b.x25 = a.x25 ∧ b.x26 = a.x26 ∧ b.x27 = a.x27 ∧ b.x28 = a.x28 ∧ b.x29 = a.x29
private theorem preserve22_29_trans {a b c : MachineRegs} (h1 : Preserve22_29 a b) (h2 : Preserve22_29 b c) : Preserve22_29 a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩
private theorem preserve22_29_of_cs {a b : MachineRegs} (h : CalleeSavedPreserved a b) : Preserve22_29 a b :=
  ⟨h.x22_eq, h.x23_eq, h.x25_eq, h.x26_eq, h.x27_eq, h.x28_eq, h.x29_eq⟩
private theorem preserve22_29_of_eq {a b rhs : MachineRegs} (h : b = rhs)
    (hx : Preserve22_29 a rhs := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) : Preserve22_29 a b := by subst h; exact hx

private theorem step_segGA {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dqDk : Dfrac} {m' h : List (BitVec 8)} {rb : MachineRegs} {sp hPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hm : m'.length = 32) (hh : h.length = 32) (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x0 = sp + 0x5800#64 → rb1.x1 = sp + 0x16b0#64 → rb1.x2 = sp + 0x2ed0#64 →
      rb1.x8 = (m'.getD 16 0#8).zeroExtend 64 → rb1.x10 = sp + 0x4b30#64 → rb1.x12 = (m'.getD 17 0#8).zeroExtend 64 →
      rb1.x19 = sp + 0x16b0#64 → rb1.x20 = sp + 0x2ed0#64 → Preserve22_29 rb rb1 →
      rb1.simd.v0 = word128OfBytesLE h 0 → rb1.simd.v1 = word128OfBytesLE h 16 →
      Reaches onExit (pl.atomAddr segGA.id + 0x120#64)
        (CodeAtomLoaded segGA pl ∗ regsOwn rb1 ∗ ptsTo hPtr dqDk h ∗ ptsToUninit (sp + 0x7f0#64) 8 ∗
          ptsTo (sp + 0x5160#64) .full m' ∗ mSpillGA sp m' ∗ ptsTo (sp + 0x11d0#64) .full (decU8GA m') ∗ R) post) :
    Reaches onExit (pl.atomAddr segGA.id + 0#64)
      (CodeAtomLoaded segGA pl ∗ regsOwn rb ∗ ptsTo hPtr dqDk h ∗ ptsTo (sp + 0x7f0#64) .full (leBytes64 hPtr) ∗
        ptsTo (sp + 0x5160#64) .full m' ∗ uninitSlots sp 0x08 8 8 ∗ uninitSlots sp 0x11d0 1 16 ∗ R) post := by
  subst hsp; simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segGA lGA rGA aGA to 0x120; apply bind_regs; intro rb1 hrb1
  refine reaches_demote_ptsTo (addr := rb.sp + 0x7f0#64) (bs := leBytes64 hPtr) (n := 8)
    (AtomSep.Pure.leBytes64_length hPtr) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  have hs18 := (ptsTo_merge_at (base := rb.sp) (off := 0x18) (dq := .full)
    (bs1 := leBytes32 (mWord m' 4)) (bs2 := leBytes32 (mWord m' 5)) (by simp)).symm
  simp only [AtomSep.Pure.leBytes32_length, Nat.reduceAdd] at hs18
  have hm_u8 :
      (ptsTo (rb.sp + 0x11d0#64) .full [m'.getD 0 0#8] ∗ ptsTo (rb.sp + 0x11d1#64) .full [m'.getD 1 0#8] ∗ ptsTo (rb.sp + 0x11d2#64) .full [m'.getD 2 0#8] ∗ ptsTo (rb.sp + 0x11d3#64) .full [m'.getD 3 0#8] ∗
       ptsTo (rb.sp + 0x11d4#64) .full [m'.getD 4 0#8] ∗ ptsTo (rb.sp + 0x11d5#64) .full [m'.getD 5 0#8] ∗ ptsTo (rb.sp + 0x11d6#64) .full [m'.getD 6 0#8] ∗ ptsTo (rb.sp + 0x11d7#64) .full [m'.getD 7 0#8] ∗
       ptsTo (rb.sp + 0x11d8#64) .full [m'.getD 8 0#8] ∗ ptsTo (rb.sp + 0x11d9#64) .full [m'.getD 9 0#8] ∗ ptsTo (rb.sp + 0x11da#64) .full [m'.getD 10 0#8] ∗ ptsTo (rb.sp + 0x11db#64) .full [m'.getD 11 0#8] ∗
       ptsTo (rb.sp + 0x11dc#64) .full [m'.getD 12 0#8] ∗ ptsTo (rb.sp + 0x11dd#64) .full [m'.getD 13 0#8] ∗ ptsTo (rb.sp + 0x11de#64) .full [m'.getD 14 0#8] ∗ ptsTo (rb.sp + 0x11df#64) .full [m'.getD 15 0#8]) =
      ptsTo (rb.sp + 0x11d0#64) .full (decU8GA m') := by
    rw [ptsTo_byte_merge (base := rb.sp) (off := 0x11de) (off2 := 0x11df), ptsTo_byte_merge (base := rb.sp) (off := 0x11dd) (off2 := 0x11de), ptsTo_byte_merge (base := rb.sp) (off := 0x11dc) (off2 := 0x11dd),
        ptsTo_byte_merge (base := rb.sp) (off := 0x11db) (off2 := 0x11dc), ptsTo_byte_merge (base := rb.sp) (off := 0x11da) (off2 := 0x11db), ptsTo_byte_merge (base := rb.sp) (off := 0x11d9) (off2 := 0x11da),
        ptsTo_byte_merge (base := rb.sp) (off := 0x11d8) (off2 := 0x11d9), ptsTo_byte_merge (base := rb.sp) (off := 0x11d7) (off2 := 0x11d8), ptsTo_byte_merge (base := rb.sp) (off := 0x11d6) (off2 := 0x11d7),
        ptsTo_byte_merge (base := rb.sp) (off := 0x11d5) (off2 := 0x11d6), ptsTo_byte_merge (base := rb.sp) (off := 0x11d4) (off2 := 0x11d5), ptsTo_byte_merge (base := rb.sp) (off := 0x11d3) (off2 := 0x11d4),
        ptsTo_byte_merge (base := rb.sp) (off := 0x11d2) (off2 := 0x11d3), ptsTo_byte_merge (base := rb.sp) (off := 0x11d1) (off2 := 0x11d2), ptsTo_byte_merge (base := rb.sp) (off := 0x11d0) (off2 := 0x11d1)]; rfl
  refine Reaches.mono_pre ?_
    (hcont rb1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
      (by rw [hrb1]; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD]) (by rw [hrb1])
      (by rw [hrb1]; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by rw [hrb1]) (by rw [hrb1]) (preserve22_29_of_eq hrb1) (by rw [hrb1]) (by rw [hrb1]))
  dsimp only [mSpillGA]
  simp +zetaDelta only [readSlice1_elem0, zext64_trunc8_eq, List.getD_eq_getElem?_getD, mWord] at hs18 hm_u8 ⊢
  sep_rw [hs18]; sep_rw [hm_u8]; sep_perm

private theorem step_segGB {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m' h : List (BitVec 8)} {rb : MachineRegs} {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hm : m'.length = 32) (hh : h.length = 32) (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx10 : rb.x10 = sp + 0x4b30#64) (hx8 : rb.x8 = (m'.getD 16 0#8).zeroExtend 64)
    (hx12 : rb.x12 = (m'.getD 17 0#8).zeroExtend 64) (hv0 : rb.simd.v0 = word128OfBytesLE h 0) (hv1 : rb.simd.v1 = word128OfBytesLE h 16)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x0 = rb.x0 → rb1.x1 = rb.x1 → rb1.x2 = rb.x2 → rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → Preserve22_29 rb rb1 →
      Reaches onExit (pl.atomAddr segGB.id + 0x114#64)
        (CodeAtomLoaded segGB pl ∗ regsOwn rb1 ∗ ptsToUninit (sp + 0x5160#64) 32 ∗
          mSpillGB sp m' ∗ ptsTo (sp + 0x11e0#64) .full (decU8GB m') ∗ ptsTo (sp + 0x11f0#64) .full h ∗
          ptsTo (sp + 0x5800#64) .full (keccakSlicePairBytes (sp + 0x11d0#64) 64 (sp + 0x11d0#64) 64) ∗
          ptsToUninit (sp + 0x16b0#64) 64 ∗ R) post) :
    Reaches onExit (pl.atomAddr segGB.id + 0#64)
      (CodeAtomLoaded segGB pl ∗ regsOwn rb ∗ ptsTo (sp + 0x5160#64) .full m' ∗
        uninitSlots sp 0x48 8 5 ∗ ptsToUninit (sp + 0x70#64) 24 ∗ uninitSlots sp 0x11e0 1 16 ∗
        uninitSlots sp 0x11f0 16 2 ∗ uninitSlots sp 0x5800 8 4 ∗ uninitSlots sp 0x16b0 16 4 ∗ R) post := by
  subst hsp
  have h70 : ptsToUninit (rb.sp + 0x70#64) 24 = (ptsToUninit (rb.sp + 0x70#64) 4 ∗
      ptsToUninit (rb.sp + 0x74#64) 8 ∗ ptsToUninit (rb.sp + 0x7c#64) 8 ∗ ptsToUninit (rb.sp + 0x84#64) 4) := by
    rw [uninit_split_at rb.sp 0x70 4 20, uninit_split_at rb.sp 0x74 8 12, uninit_split_at rb.sp 0x7c 8 4]
  sep_rw [h70]; simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segGB lGB rGB aGB to 0x114; apply bind_regs; intro rb1 hrb1; demote_ptsTo (rb.sp + 0x5160#64) 32 hm
  demote_ptsTo (rb.sp + 0x16b0#64) 16 (by simp); demote_ptsTo (rb.sp + 0x16c0#64) 16 (by simp)
  demote_ptsTo (rb.sp + 0x16d0#64) 16 (by simp); demote_ptsTo (rb.sp + 0x16e0#64) 16 (by simp)
  have hm16b0 : (ptsToUninit (rb.sp + 0x16b0#64) 16 ∗ ptsToUninit (rb.sp + 0x16c0#64) 16 ∗
       ptsToUninit (rb.sp + 0x16d0#64) 16 ∗ ptsToUninit (rb.sp + 0x16e0#64) 16) = ptsToUninit (rb.sp + 0x16b0#64) 64 := by
    rw [uninit_split_at rb.sp 0x16b0 16 48, uninit_split_at rb.sp 0x16c0 16 32, uninit_split_at rb.sp 0x16d0 16 16]
  have hdesc := keccak_desc_merge rb.sp 0x5800 (rb.sp + 0x11d0#64) 64 (rb.sp + 0x11d0#64) 64
  simp only [Nat.reduceAdd] at hdesc
  have hm_h := merge_pair128_eq rb.sp 0x11f0 0x1200 (w0 := word128OfBytesLE h 0) (w1 := word128OfBytesLE h 16) (bs := h)
    (by simpa only [AtomSep.readSlice_zero_full hh] using leBytes128_pair_32 hh)
  have hm_u8 :
      (ptsTo (rb.sp + 0x11e0#64) .full [m'.getD 16 0#8] ∗ ptsTo (rb.sp + 0x11e1#64) .full [m'.getD 17 0#8] ∗ ptsTo (rb.sp + 0x11e2#64) .full [m'.getD 18 0#8] ∗ ptsTo (rb.sp + 0x11e3#64) .full [m'.getD 19 0#8] ∗
       ptsTo (rb.sp + 0x11e4#64) .full [m'.getD 20 0#8] ∗ ptsTo (rb.sp + 0x11e5#64) .full [m'.getD 21 0#8] ∗ ptsTo (rb.sp + 0x11e6#64) .full [m'.getD 22 0#8] ∗ ptsTo (rb.sp + 0x11e7#64) .full [m'.getD 23 0#8] ∗
       ptsTo (rb.sp + 0x11e8#64) .full [m'.getD 24 0#8] ∗ ptsTo (rb.sp + 0x11e9#64) .full [m'.getD 25 0#8] ∗ ptsTo (rb.sp + 0x11ea#64) .full [m'.getD 26 0#8] ∗ ptsTo (rb.sp + 0x11eb#64) .full [m'.getD 27 0#8] ∗
       ptsTo (rb.sp + 0x11ec#64) .full [m'.getD 28 0#8] ∗ ptsTo (rb.sp + 0x11ed#64) .full [m'.getD 29 0#8] ∗ ptsTo (rb.sp + 0x11ee#64) .full [m'.getD 30 0#8] ∗ ptsTo (rb.sp + 0x11ef#64) .full [m'.getD 31 0#8]) =
      ptsTo (rb.sp + 0x11e0#64) .full (decU8GB m') := by
    rw [ptsTo_byte_merge (base := rb.sp) (off := 0x11ee) (off2 := 0x11ef), ptsTo_byte_merge (base := rb.sp) (off := 0x11ed) (off2 := 0x11ee), ptsTo_byte_merge (base := rb.sp) (off := 0x11ec) (off2 := 0x11ed),
        ptsTo_byte_merge (base := rb.sp) (off := 0x11eb) (off2 := 0x11ec), ptsTo_byte_merge (base := rb.sp) (off := 0x11ea) (off2 := 0x11eb), ptsTo_byte_merge (base := rb.sp) (off := 0x11e9) (off2 := 0x11ea),
        ptsTo_byte_merge (base := rb.sp) (off := 0x11e8) (off2 := 0x11e9), ptsTo_byte_merge (base := rb.sp) (off := 0x11e7) (off2 := 0x11e8), ptsTo_byte_merge (base := rb.sp) (off := 0x11e6) (off2 := 0x11e7),
        ptsTo_byte_merge (base := rb.sp) (off := 0x11e5) (off2 := 0x11e6), ptsTo_byte_merge (base := rb.sp) (off := 0x11e4) (off2 := 0x11e5), ptsTo_byte_merge (base := rb.sp) (off := 0x11e3) (off2 := 0x11e4),
        ptsTo_byte_merge (base := rb.sp) (off := 0x11e2) (off2 := 0x11e3), ptsTo_byte_merge (base := rb.sp) (off := 0x11e1) (off2 := 0x11e2), ptsTo_byte_merge (base := rb.sp) (off := 0x11e0) (off2 := 0x11e1)]; rfl
  refine Reaches.mono_pre ?_
    (hcont rb1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (preserve22_29_of_eq hrb1))
  dsimp only [mSpillGB]
  simp +zetaDelta only [hx8, hx12, hv0, hv1, readSlice1_elem0, zext64_trunc32_eq, zext64_trunc8_eq, List.getD_eq_getElem?_getD, mWord] at hm_u8 ⊢
  sep_rw [hm16b0]; sep_rw [hdesc]; sep_rw [hm_h]; sep_rw [hm_u8]; sep_perm

section Hashes
attribute [local irreducible] uninitSlots mSpillGA mSpillGB decU8GA decU8GB mSpillSlots sha3_512List shake256List

private theorem step_hashes_and_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (hk : KeccakNeonContracts pl) {dqDk : Dfrac} {m' h z ctBs : List (BitVec 8)}
    {rb : MachineRegs} {sp dkPtr : BitVec 64} {cap : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hcap : 1136 ≤ cap) (hsp_al : sp.toNat % 16 = 0) (hbnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hm : m'.length = 32) (hh : h.length = 32) (hz : z.length = 32) (hct : ctBs.length = 1088)
    (hsp : rb.sp = sp) (hx29 : rb.x29 = sp + 0x6500#64)
    (hcont : ∀ rbOut : MachineRegs, let kr := sha3_512List (m' ++ h)
      rbOut.sp = sp → rbOut.x19 = sp + 0x16b0#64 → Preserve22_29 rb rbOut →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x3c70#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow sp cap ∗
          ptsTo (dkPtr + 0x920#64) dqDk h ∗ ptsTo (dkPtr + 0x940#64) dqDk z ∗ ptsTo (sp + 0xd90#64) .full ctBs ∗
          mSpillSlots sp m' ∗ ptsTo (sp + 0xf0#64) .full (leBytes64 (sp + 0x34d0#64)) ∗
          ptsToUninit (sp + 0x7f0#64) 8 ∗ ptsToUninit (sp + 0x800#64) 8 ∗ ptsToUninit (sp + 0x11d0#64) 64 ∗
          ptsTo (sp + 0x1210#64) .full (kr.take 32) ∗ ptsTo (sp + 0x1230#64) .full ((kr.drop 32).take 32) ∗
          ptsToUninit (sp + 0x1250#64) 0x460 ∗ ptsToUninit (sp + 0x16b0#64) 64 ∗ ptsToUninit (sp + 0x2ed0#64) 0x1800 ∗
          ptsTo (sp + 0x46d0#64) .full (List.replicate 32 0#8) ∗ ptsToUninit (sp + 0x5160#64) 32 ∗
          ptsToUninit (sp + 0x5800#64) 32 ∗ ptsTo (sp + 0x6490#64) .full (shake256List 32 (z ++ ctBs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x3978#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
        ptsTo (dkPtr + 0x920#64) dqDk h ∗ ptsTo (dkPtr + 0x940#64) dqDk z ∗ ptsTo (sp + 0xd90#64) .full ctBs ∗
        ptsToUninit (sp + 0x08#64) 0x80 ∗ ptsToUninit (sp + 0xf0#64) 8 ∗
        ptsTo (sp + 0x7f0#64) .full (leBytes64 (dkPtr + 0x920#64)) ∗ ptsTo (sp + 0x800#64) .full (leBytes64 (dkPtr + 0x940#64)) ∗
        ptsToUninit (sp + 0x11d0#64) 0x4e0 ∗ ptsToUninit (sp + 0x16b0#64) 64 ∗ ptsToUninit (sp + 0x2ed0#64) 0x1800 ∗
        ptsToUninit (sp + 0x46d0#64) 32 ∗ ptsTo (sp + 0x5160#64) .full m' ∗ ptsToUninit (sp + 0x5800#64) 32 ∗
        ptsToUninit (sp + 0x6490#64) 32 ∗ R) post := by
  have hp08 : ptsToUninit (sp + 0x08#64) 0x80 =
      (uninitSlots sp 0x08 8 8 ∗ uninitSlots sp 0x48 8 5 ∗ ptsToUninit (sp + 0x70#64) 24) := by
    rw [uninit_split_at sp 0x08 64 64, uninit_split_at sp 0x48 40 24,
        ptsToUninit_eq_uninitSlots sp 0x08 8 8 (by decide), ptsToUninit_eq_uninitSlots sp 0x48 8 5 (by decide)]
  have hp11d0 : ptsToUninit (sp + 0x11d0#64) 0x4e0 =
      (uninitSlots sp 0x11d0 1 16 ∗ uninitSlots sp 0x11e0 1 16 ∗ uninitSlots sp 0x11f0 16 2 ∗
       ptsToUninit (sp + 0x1210#64) 64 ∗ ptsToUninit (sp + 0x1250#64) 32 ∗ ptsToUninit (sp + 0x1270#64) 0x440) := by
    have u0 := ptsToUninit_eq_uninitSlots sp 0x11d0 1 16 (by decide); have u1 := ptsToUninit_eq_uninitSlots sp 0x11e0 1 16 (by decide)
    dsimp only [Nat.reduceMul] at u0 u1
    rw [uninit_split_at sp 0x11d0 16 0x4d0, uninit_split_at sp 0x11e0 16 0x4c0, uninit_split_at sp 0x11f0 32 0x4a0,
        uninit_split_at sp 0x1210 64 0x460, uninit_split_at sp 0x1250 32 0x440, u0, u1, ptsToUninit_eq_uninitSlots sp 0x11f0 16 2 (by decide)]
  rw [hp08, hp11d0, uninit_split_at sp 0x2ed0 64 0x17c0,
      ptsToUninit_eq_uninitSlots sp 0x16b0 16 4 (by decide), ptsToUninit_eq_uninitSlots sp 0x5800 8 4 (by decide)]
  refine enter_seg (seg := segGA) (start := 0x3978) (len := 0x120) fast_subAtom_eq (by decide) (by decide) (by decide) (by decide)
    (by sep_cancel; exact AtomSep.Entails.rfl) fun plGA hplGA =>
    reaches_frame (step_segGA (dqDk := dqDk) (sp := sp) (hPtr := dkPtr + 0x920#64) hm hh hsp hsp_al
      fun rb1 hsp1 hx0_1 hx1_1 hx2_1 hx8_1 hx10_1 hx12_1 hx19_1 hx20_1 hp1 hv0_1 hv1_1 => ?_)
    (by sep_cancel; exact AtomSep.Entails.rfl)
  refine exit_seg hplGA (endOff := 0x3a98) rfl (Entails.refl _) <|
    enter_seg (seg := segGB) (start := 0x3a98) (len := 0x114) fast_subAtom_eq (by decide) (by decide) (by decide) (by decide)
    (by sep_cancel; exact AtomSep.Entails.rfl) fun plGB hplGB =>
    reaches_frame (step_segGB (sp := sp) hm hh hsp1 hsp_al hx10_1 hx8_1 hx12_1 hv0_1 hv1_1
      fun rb2 hsp2 hx0_2 hx1_2 hx2_2 hx19_2 hx20_2 hp2 => ?_)
    (by sep_cancel; exact AtomSep.Entails.rfl)
  have hm_mh : (ptsTo (sp + 0x11d0#64) .full m' ∗ ptsTo (sp + 0x11f0#64) .full h) = ptsTo (sp + 0x11d0#64) .full (m' ++ h) := by
    have hm1 := ptsTo_merge_at (base := sp) (off := 0x11d0) (dq := .full) (bs1 := m') (bs2 := h) (by rw [hm, hh]; decide); rwa [hm] at hm1
  have hx0_2' := hx0_2.trans hx0_1; have hx1_2' := hx1_2.trans hx1_1; have hx2_2' := hx2_2.trans hx2_1
  have hmh_len : (m' ++ h).length = 64 := by rw [List.length_append, hm, hh]
  refine exit_seg hplGB (endOff := 0x3bac) rfl
    (by sep_rw [mSpill_fold2 sp m']; sep_rw [decU8_fold2 sp hm]; sep_rw [hm_mh]
        rw [hsp2, hx0_2', hx1_2', hx2_2', hmh_len]; sep_cancel; exact AtomSep.Entails.rfl) <|
    call_keccak06_3bac hpl hk (sp + 0x11d0#64) (m' ++ h) (rb := rb2) (cap := cap) (by rw [hsp2]; exact hsp_al) (by omega)
      (by rw [hmh_len]; decide) (by rw [hmh_len]; exact sp_off_bound hbnd 0x11d0 64 (by decide)) fun rb3 hcs3 => ?_
  rw [hsp2, hx0_2', hx1_2', hx2_2']
  have hkr_len : (sha3_512List (m' ++ h)).length = 64 := sha3_512List_length (m' ++ h); generalize hkr_eq : sha3_512List (m' ++ h) = kr at hkr_len ⊢
  refine reaches_demote_ptsTo (addr := sp + 0x5800#64) (n := 32) rfl (by sep_cancel; exact AtomSep.Entails.rfl) <|
    reaches_demote_ptsTo (addr := sp + 0x11d0#64) (bs := m' ++ h) (n := 64) hmh_len (by sep_cancel; exact AtomSep.Entails.rfl) <|
    reaches_demote_ptsTo (addr := sp + 0x2ed0#64) (bs := kr) (n := 64) hkr_len (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  have hsp3 := hcs3.sp_eq.trans hsp2; have hx19_3 := hcs3.x19_eq.trans (hx19_2.trans hx19_1); have hx20_3 := hcs3.x20_eq.trans (hx20_2.trans hx20_1)
  have hp3 := preserve22_29_trans (preserve22_29_trans hp1 hp2) (preserve22_29_of_cs hcs3)
  have h1210_slots : ptsToUninit (sp + 0x1210#64) 64 =
      (ptsToUninit (sp + 0x1210#64) 16 ∗ ptsToUninit (sp + 0x1220#64) 16 ∗ ptsToUninit (sp + 0x1230#64) 16 ∗ ptsToUninit (sp + 0x1240#64) 16) := by
    rw [uninit_split_at sp 0x1210 16 48, uninit_split_at sp 0x1220 16 32, uninit_split_at sp 0x1230 16 16]
  refine enter_seg (seg := segPostG) (start := 0x3bb0) (len := 0x2c) fast_subAtom_eq (by decide) (by decide) (by decide) (by decide)
    (R := regsOwn rb3 ∗ (ptsToUninit (sp + 0x1210#64) 16 ∗ ptsToUninit (sp + 0x1220#64) 16 ∗
      ptsToUninit (sp + 0x1230#64) 16 ∗ ptsToUninit (sp + 0x1240#64) 16) ∗ ptsTo (sp + 0x16b0#64) .full kr ∗ _)
    (by rw [h1210_slots]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  intro plPG hplPG; conv in regsOwn rb3 => rw [show rb3 = { rb3 with sp := sp, x20 := sp + 0x2ed0#64 } by cases rb3; dsimp only at hsp3 hx20_3; subst hsp3 hx20_3; rfl]
  sym_kyber_seg segPostG lPG rPG aPG to 0x2c; apply bind_regs; intro rb4 hrb4; demote_ptsTo (sp + 0x16b0#64) 64 hkr_len
  have hm1210 := merge_pair128_eq sp 0x1210 0x1220 (leBytes128_slice16_pair_take32 hkr_len)
  have hm1230 := merge_pair128_eq sp 0x1230 0x1240 (leBytes128_slice16_pair_drop32 hkr_len)
  have h2ed0_resplit : (ptsToUninit (sp + 0x2ed0#64) 64 ∗ ptsToUninit (sp + 0x2f10#64) 0x17c0) =
      (ptsToUninit (sp + 0x2ed0#64) 32 ∗ ptsToUninit (sp + 0x2ef0#64) 0x440 ∗ ptsToUninit (sp + 0x3330#64) 0x13a0) := by
    rw [← uninit_split_at sp 0x2ed0 64 0x17c0, uninit_split_at sp 0x2ed0 32 0x17e0, uninit_split_at sp 0x2ef0 0x440 0x13a0]
  have hsp4 : rb4.sp = sp := (by rw [hrb4]); have hx0_4 : rb4.x0 = sp + 0x2ef0#64 := by rw [hrb4]
  have hx2_4 : rb4.x2.toNat = 0x440 := by rw [hrb4]; rfl
  refine exit_seg hplPG (endOff := 0x3bdc) rfl
    (by sep_rw [hm1210]; sep_rw [hm1230]; sep_rw [h2ed0_resplit]; rw [hsp4, hx0_4, hx2_4]; sep_cancel; exact AtomSep.Entails.rfl) <|
    step_decaps_memset_uninit hpl (off := 0x3bdc) (nextOff := 0x3be0) (rb := rb4) (cap := cap) (hrel := rfl)
      (hw := fast_call26_word)
      (hsp := by rw [hsp4]; exact hsp_al) (hdst_bnd := by rw [hx0_4, hx2_4]; exact sp_off_bound hbnd 0x2ef0 0x440 (by decide)) (hcont := fun rb5 hcs5 _ => ?_)
  rw [hsp4, hx0_4, hx2_4]
  refine reaches_demote_ptsTo (addr := sp + 0x2ef0#64) (n := 0x440) List.length_replicate (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  have hsp5 := hcs5.sp_eq.trans hsp4; have hx19_5 := hcs5.x19_eq.trans ((by rw [hrb4] : rb4.x19 = rb3.x19).trans hx19_3)
  have hp5 := preserve22_29_trans hp3 (preserve22_29_trans (preserve22_29_of_eq hrb4) (preserve22_29_of_cs hcs5))
  refine enter_seg (seg := segPreJ1) (start := 0x3be0) (len := 0x24) fast_subAtom_eq (by decide) (by decide) (by decide) (by decide)
    (R := regsOwn rb5 ∗ ptsTo (sp + 0x800#64) .full (leBytes64 (dkPtr + 0x940#64)) ∗ ptsTo (dkPtr + 0x940#64) dqDk z ∗
      (ptsToUninit (sp + 0x1250#64) 16 ∗ ptsToUninit (sp + 0x1260#64) 16) ∗ _)
    (by rw [uninit_split_at sp 0x1250 16 16]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  intro plJ1 hplJ1; conv in regsOwn rb5 => rw [show rb5 = { rb5 with sp := sp } by cases rb5; dsimp only at hsp5; subst hsp5; rfl]
  sym_kyber_seg segPreJ1 lJ1 rJ1 aJ1 to 0x24; apply bind_regs; intro rb6 hrb6; demote_ptsTo (sp + 0x800#64) 8 (AtomSep.Pure.leBytes64_length _)
  have hm1250 := merge_pair128_eq sp 0x1250 0x1260 (w0 := word128OfBytesLE z 0) (w1 := word128OfBytesLE z 16) (bs := z)
    (by simpa only [AtomSep.readSlice_zero_full hz] using leBytes128_pair_32 hz)
  have hsp6 : rb6.sp = sp := (by rw [hrb6]); have hx0_6 : rb6.x0 = sp + 0x1270#64 := by rw [hrb6]
  have hx1_6 : rb6.x1 = sp + 0xd90#64 := (by rw [hrb6]); have hx2_6 : rb6.x2.toNat = 1088 := by rw [hrb6]; rfl
  refine exit_seg hplJ1 (endOff := 0x3c04) rfl (by sep_rw [hm1250]; rw [hsp6, hx0_6, hx1_6, hx2_6]; sep_cancel; exact AtomSep.Entails.rfl) <|
    step_decaps_memcpy_uninit hpl .full ctBs (off := 0x3c04) (nextOff := 0x3c08) (rb := rb6) (cap := cap) (hrel := rfl)
      (hw := fast_call26_word)
      (hsp := by rw [hsp6]; exact hsp_al) (hlen := by rw [hx2_6]; exact hct)
      (hdst_bnd := by rw [hx0_6, hx2_6]; exact sp_off_bound hbnd 0x1270 1088 (by decide))
      (hsrc_bnd := by rw [hx1_6, hx2_6]; exact sp_off_bound hbnd 0xd90 1088 (by decide)) (hcont := fun rb7 hcs7 _ => ?_)
  rw [hsp6, hx0_6, hx1_6]
  have hm_zct : (ptsTo (sp + 0x1250#64) .full z ∗ ptsTo (sp + 0x1270#64) .full ctBs) = ptsTo (sp + 0x1250#64) .full (z ++ ctBs) := by
    have hm1 := ptsTo_merge_at (base := sp) (off := 0x1250) (dq := .full) (bs1 := z) (bs2 := ctBs) (by rw [hz, hct]; decide); rwa [hz] at hm1
  have hsp7 := hcs7.sp_eq.trans hsp6; have hx19_7 := hcs7.x19_eq.trans ((by rw [hrb6] : rb6.x19 = rb5.x19).trans hx19_5)
  have hx20_7 : rb7.x20 = sp + 0x1250#64 := hcs7.x20_eq.trans (by rw [hrb6])
  have hp7 := preserve22_29_trans hp5 (preserve22_29_trans (preserve22_29_of_eq hrb6) (preserve22_29_of_cs hcs7))
  have hx29_7 := hp7.2.2.2.2.2.2.trans hx29
  have h2ed0_4 : ptsToUninit (sp + 0x2ed0#64) 32 =
      (ptsToUninit (sp + 0x2ed0#64) 8 ∗ ptsToUninit (sp + 0x2ed8#64) 8 ∗ ptsToUninit (sp + 0x2ee0#64) 8 ∗ ptsToUninit (sp + 0x2ee8#64) 8) := by
    rw [uninit_split_at sp 0x2ed0 8 24, uninit_split_at sp 0x2ed8 8 16, uninit_split_at sp 0x2ee0 8 8]
  refine enter_seg (seg := segPreJ2) (start := 0x3c08) (len := 0x40) fast_subAtom_eq (by decide) (by decide) (by decide) (by decide)
    (R := regsOwn rb7 ∗ (ptsToUninit (sp + 0x2ed0#64) 8 ∗ ptsToUninit (sp + 0x2ed8#64) 8 ∗ ptsToUninit (sp + 0x2ee0#64) 8 ∗ ptsToUninit (sp + 0x2ee8#64) 8) ∗
      ptsToUninit (sp + 0x6490#64) 32 ∗ _)
    (by sep_rw [hm_zct]; rw [h2ed0_4]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  intro plJ2 hplJ2; conv in regsOwn rb7 => rw [show rb7 = { rb7 with sp := sp, x20 := sp + 0x1250#64, x29 := sp + 0x6500#64 } by cases rb7; dsimp only at hsp7 hx20_7 hx29_7; subst hsp7 hx20_7 hx29_7; rfl]
  sym_kyber_seg segPreJ2 lJ2 rJ2 aJ2 to 0x40; apply bind_regs; intro rb8 hrb8; demote_ptsTo (sp + 0x6490#64) 32 (by simp)
  have hdescJ := keccak_desc_merge sp 0x2ed0 (sp + 0x1250#64) 1120 (sp + 0x1250#64) 1120; simp only [Nat.reduceAdd] at hdescJ
  have h16b0_32 := uninit_split_at sp 0x16b0 32 32; have hzct_len : (z ++ ctBs).length = 1120 := by rw [List.length_append, hz, hct]
  have hsp8 : rb8.sp = sp := (by rw [hrb8]); have hx0_8 : rb8.x0 = sp + 0x2ed0#64 := by rw [hrb8]
  have hx1_8 : rb8.x1 = sp + 0x6490#64 := (by rw [hrb8]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl); have hx3_8 : rb8.x3 = sp + 0x16b0#64 := by rw [hrb8]
  refine exit_seg hplJ2 (endOff := 0x3c48) rfl
    (by sep_rw [hdescJ]; rw [h16b0_32, hsp8, hx0_8, hx1_8, hx3_8, hzct_len]; sep_cancel; exact AtomSep.Entails.rfl) <|
    call_keccak1f_3c48 hpl hk (sp + 0x1250#64) (z ++ ctBs) (rb := rb8) (cap := cap) (by rw [hsp8]; exact hsp_al) hcap
      (by rw [hrb8]; rfl) (by rw [hrb8]; rfl) (by rw [hzct_len]; decide)
      (by rw [hzct_len]; exact sp_off_bound hbnd 0x1250 1120 (by decide)) fun rb9 hcs9 => ?_
  rw [hsp8, hx0_8, hx1_8, hx3_8]
  refine reaches_demote_ptsTo (addr := sp + 0x2ed0#64) (n := 32) rfl (by sep_cancel; exact AtomSep.Entails.rfl) <|
    reaches_demote_ptsTo (addr := sp + 0x1250#64) (bs := z ++ ctBs) (n := 0x460) hzct_len (by sep_cancel; exact AtomSep.Entails.rfl) <|
    reaches_demote_ptsTo (addr := sp + 0x16b0#64) (n := 32) (shake256List_length 32 _) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  have hsp9 := hcs9.sp_eq.trans hsp8; have hx19_9 := hcs9.x19_eq.trans ((by rw [hrb8] : rb8.x19 = rb7.x19).trans hx19_7)
  have hx20_9 : rb9.x20 = sp + 0x2ed0#64 := hcs9.x20_eq.trans (by rw [hrb8])
  have hp9 := preserve22_29_trans hp7 (preserve22_29_trans (preserve22_29_of_eq (a := rb7) hrb8 ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx29_7.symm⟩) (preserve22_29_of_cs hcs9))
  refine enter_seg (seg := segTHatInit) (start := 0x3c4c) (len := 0x20) fast_subAtom_eq (by decide) (by decide) (by decide) (by decide)
    (R := regsOwn rb9 ∗ ptsToUninit (sp + 0xf0#64) 8 ∗ (ptsToUninit (sp + 0x46d0#64) 16 ∗ ptsToUninit (sp + 0x46e0#64) 16) ∗ _)
    (by rw [uninit_split_at sp 0x46d0 16 16]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  intro plTI hplTI; conv in regsOwn rb9 => rw [show rb9 = { rb9 with sp := sp, x20 := sp + 0x2ed0#64 } by cases rb9; dsimp only at hsp9 hx20_9; subst hsp9 hx20_9; rfl]
  sym_kyber_seg segTHatInit lTI rTI aTI to 0x20; apply bind_regs; intro rb10 hrb10
  have hm46d0 := merge_pair128_eq sp 0x46d0 0x46e0 (w0 := 0#128) (w1 := 0#128) (bs := List.replicate 32 0#8) (by decide)
  have h2ed0_30d0 : (ptsToUninit (sp + 0x2ed0#64) 32 ∗ ptsToUninit (sp + 0x2ef0#64) 0x440 ∗ ptsToUninit (sp + 0x3330#64) 0x13a0) =
      (ptsToUninit (sp + 0x2ed0#64) 0x200 ∗ ptsToUninit (sp + 0x30d0#64) 0x1600) := by
    rw [← uninit_split_at sp 0x2ef0 0x440 0x13a0, ← uninit_split_at sp 0x2ed0 32 0x17e0, uninit_split_at sp 0x2ed0 0x200 0x1600]
  have hsp10 : rb10.sp = sp := (by rw [hrb10]); have hx0_10 : rb10.x0 = sp + 0x30d0#64 := (by rw [hrb10]); have hx2_10 : rb10.x2.toNat = 0x1600 := by rw [hrb10]; rfl
  refine exit_seg hplTI (endOff := 0x3c6c) rfl
    (by sep_rw [hm46d0]; sep_rw [h2ed0_30d0]; rw [hsp10, hx0_10, hx2_10]; sep_cancel; exact AtomSep.Entails.rfl) <|
    step_decaps_memset_uninit hpl (off := 0x3c6c) (nextOff := 0x3c70) (rb := rb10) (cap := cap) (hrel := rfl)
      (hw := fast_call26_word)
      (hsp := by rw [hsp10]; exact hsp_al) (hdst_bnd := by rw [hx0_10, hx2_10]; exact sp_off_bound hbnd 0x30d0 0x1600 (by decide)) (hcont := fun rb11 hcs11 _ => ?_)
  rw [hsp10, hx0_10, hx2_10]
  refine reaches_demote_ptsTo (addr := sp + 0x30d0#64) (n := 0x1600) List.length_replicate (by sep_cancel; exact AtomSep.Entails.rfl) <|
    reaches_frame (hcont rb11 (hcs11.sp_eq.trans hsp10)
      (hcs11.x19_eq.trans ((by rw [hrb10] : rb10.x19 = rb9.x19).trans hx19_9))
      (preserve22_29_trans hp9 (preserve22_29_trans (preserve22_29_of_eq hrb10) (preserve22_29_of_cs hcs11))))
    (by rw [hkr_eq, h16b0_32, uninit_split_at sp 0x2ed0 0x200 0x1600]; simp only [Nat.reduceAdd]; sep_cancel)
end Hashes

/-! ## 4. `t_hat[0..2]` Unpack (`+0x3c70 -> +0x3fd0`) & Top-Level `step_cpaDec` (`+0x1940 -> +0x3fd0`) -/
section THatUnpack
attribute [local irreducible] Decaps768Defs.uninitSlots poly16ToBytes
private theorem reaches_reclaim_zero32 {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (hperm : P ⊢ zeroSlots16 sp 0x16b0 32 ∗ R)
    (hcont : Reaches onExit pc (ptsToUninit (sp + 0x16b0#64) 512 ∗ R) post) : Reaches onExit pc P post := by
  refine AtomSep.Reaches.bupd_left (Q := Decaps768Defs.uninitSlots sp 0x16b0 16 32 ∗ R)
    (Entails.trans hperm (Entails.trans (AtomSep.sepConj_mono_left R (zeroSlots16_to_uninitSlots sp 0x16b0 32))
      (AtomSep.bupd_frame_r _ R))) ?_
  rwa [← Decaps768Defs.ptsToUninit_eq_uninitSlots sp 0x16b0 16 32 (by decide)]

private def segTHatPre0 : CodeAtom := subAtom 448 (kyber_slice_bytes% decapsulateNeonAtom 0x3c70 0xa4) private def segTHatPost0 : CodeAtom := subAtom 449 (kyber_slice_bytes% decapsulateNeonAtom 0x3d74 0x1c)
private def segTHatPre1 : CodeAtom := subAtom 450 (kyber_slice_bytes% decapsulateNeonAtom 0x3d94 0x9c) private def segTHatPost1 : CodeAtom := subAtom 451 (kyber_slice_bytes% decapsulateNeonAtom 0x3e90 0x20)
private def segTHatPre2 : CodeAtom := subAtom 452 (kyber_slice_bytes% decapsulateNeonAtom 0x3eb4 0x98) private def segTHatPost2 : CodeAtom := subAtom 453 (kyber_slice_bytes% decapsulateNeonAtom 0x3fac 0x20)
private theorem lP0 : segTHatPre0.bytes.length = 0xa4 := rfl private theorem rP0 : segTHatPre0.relocs = [] := rfl private theorem aP0 : Nat.max segTHatPre0.align 4 % 4 = 0 := rfl
private theorem lQ0 : segTHatPost0.bytes.length = 0x1c := rfl private theorem rQ0 : segTHatPost0.relocs = [] := rfl private theorem aQ0 : Nat.max segTHatPost0.align 4 % 4 = 0 := rfl
private theorem lP1 : segTHatPre1.bytes.length = 0x9c := rfl private theorem rP1 : segTHatPre1.relocs = [] := rfl private theorem aP1 : Nat.max segTHatPre1.align 4 % 4 = 0 := rfl
private theorem lQ1 : segTHatPost1.bytes.length = 0x20 := rfl private theorem rQ1 : segTHatPost1.relocs = [] := rfl private theorem aQ1 : Nat.max segTHatPost1.align 4 % 4 = 0 := rfl
private theorem lP2 : segTHatPre2.bytes.length = 0x98 := rfl private theorem rP2 : segTHatPre2.relocs = [] := rfl private theorem aP2 : Nat.max segTHatPre2.align 4 % 4 = 0 := rfl
private theorem lQ2 : segTHatPost2.bytes.length = 0x20 := rfl private theorem rQ2 : segTHatPost2.relocs = [] := rfl private theorem aQ2 : Nat.max segTHatPost2.align 4 % 4 = 0 := rfl
private theorem tHat_mask_eq : (~~~Arm64.advSimdExpandImm true 13#4 3#8 ++ ~~~Arm64.advSimdExpandImm true 13#4 3#8) = 0xfffc0000fffc0000fffc0000fffc0000#128 := by decide
private theorem tHat_dupq_eq : (Arm64.mapSimdLanes true 16 0#128 fun _ => BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.truncate 32 3329#64)) &&& 65535#128) = dup8x16 3329#16 := by dsimp only [Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; decide

private theorem step_unpack_tHat {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) {dqDk : Dfrac} {dkBs : List (BitVec 8)}
    {rb : MachineRegs} {sp dkPtr : BitVec 64} {cap : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hdk : dkBs.length = 2400) (hsp_al : sp.toNat % 16 = 0) (hbnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx19 : rb.x19 = sp + 0x16b0#64) (hx23 : rb.x23 = dkPtr + 0x180#64)
    (hcont : ∀ (tHat0 tHat1 tHat2 : Poly16) (rbOut : MachineRegs),
      PolyBounded16 3328 tHat0 → PolyRepresents tHat0 (byteDecodeMod 12 ((dkBs.drop 1152).take 384)) →
      PolyBounded16 3328 tHat1 → PolyRepresents tHat1 (byteDecodeMod 12 ((dkBs.drop 1536).take 384)) →
      PolyBounded16 3328 tHat2 → PolyRepresents tHat2 (byteDecodeMod 12 ((dkBs.drop 1920).take 384)) →
      rbOut.sp = sp → rbOut.x24 = sp + 0x16b0#64 → Preserve22_29 rb rbOut →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x3fd0#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow sp cap ∗
          ptsTo (dkPtr + 0x480#64) dqDk ((dkBs.drop 1152).take 384) ∗ ptsTo (dkPtr + 0x600#64) dqDk ((dkBs.drop 1536).take 384) ∗
          ptsTo (dkPtr + 0x780#64) dqDk ((dkBs.drop 1920).take 384) ∗ ptsToUninit (sp + 0x830#64) 16 ∗ ptsToUninit (sp + 0x16b0#64) 512 ∗
          ptsTo (sp + 0x2ed0#64) .full (poly16ToBytes tHat0 ++ poly16ToBytes tHat1 ++ poly16ToBytes tHat2) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x3c70#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
        ptsTo (dkPtr + 0x480#64) dqDk ((dkBs.drop 1152).take 384) ∗ ptsTo (dkPtr + 0x600#64) dqDk ((dkBs.drop 1536).take 384) ∗
        ptsTo (dkPtr + 0x780#64) dqDk ((dkBs.drop 1920).take 384) ∗
        ptsTo (sp + 0x830#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
        ptsToUninit (sp + 0x16b0#64) 512 ∗ ptsToUninit (sp + 0x2ed0#64) 1536 ∗ R) post := by
  rw [uninit_split_at sp 0x2ed0 512 1024, uninit_split_at sp 0x30d0 512 512]
  have hu16b0 := ptsToUninit_eq_uninitSlots sp 0x16b0 16 32 (by decide)
  refine enter_seg (seg := segTHatPre0) (start := 0x3c70) (len := 0xa4) fast_subAtom_eq (by decide) (by decide) (by decide) (by decide)
    (R := regsOwn rb ∗ ptsTo (sp + 0x830#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗ uninitSlots sp 0x16b0 16 32 ∗ _)
    (by rw [hu16b0]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  intro plP0 hplP0; simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  conv in regsOwn rb => rw [show rb = { rb with sp := sp, x19 := sp + 0x16b0#64, x23 := dkPtr + 0x180#64 } by cases rb; dsimp only at hsp hx19 hx23; subst hsp hx19 hx23; rfl]
  sym_kyber_seg segTHatPre0 lP0 rP0 aP0 to 0xa4; apply bind_regs; intro rb1 hrb1
  refine exit_seg hplP0 (endOff := 0x3d14) rfl (Entails.refl _) <| reaches_reclaim_zero32 (sp := sp)
    (by dsimp only [zeroSlots16]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]; sep_cancel; exact AtomSep.Entails.rfl) <|
    reaches_frame (step_tHat_loop0 (rb := rb1) (srcPtr := dkPtr + 0x480#64) (dstPtr := sp + 0x16b0#64) (dq := dqDk) (bs := (dkBs.drop 1152).take 384) (by simp [hdk])
      (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]; simp only [BitVec.add_assoc]; rfl)
      (by rw [hrb1]; exact tHat_mask_eq) (by rw [hrb1]; exact tHat_dupq_eq) (by rw [hrb1]) fun tHat0 rb2 ht0B ht0R hsp2 _ hpres2 => ?_)
    (by sep_cancel; exact AtomSep.Entails.rfl)
  have hsp2' : rb2.sp = sp := hsp2.trans (by rw [hrb1])
  have hx20_2 : rb2.x20 = dkPtr + 0x600#64 := hpres2.1.trans (by rw [hrb1])
  have hp2 := preserve22_29_trans (preserve22_29_of_eq (a := rb) hrb1 ⟨rfl, hx23.symm, rfl, rfl, rfl, rfl, rfl⟩)
    ⟨hpres2.2.2.1, hpres2.2.2.2.1, hpres2.2.2.2.2.2.1, hpres2.2.2.2.2.2.2.1, hpres2.2.2.2.2.2.2.2.1, hpres2.2.2.2.2.2.2.2.2.1, hpres2.2.2.2.2.2.2.2.2.2⟩
  refine enter_seg (seg := segTHatPost0) (start := 0x3d74) (len := 0x1c) fast_subAtom_eq (by decide) (by decide) (by decide) (by decide)
    (R := regsOwn rb2 ∗ _) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  intro plQ0 hplQ0; conv in regsOwn rb2 => rw [show rb2 = { rb2 with sp := sp } by cases rb2; dsimp only at hsp2'; subst hsp2'; rfl]
  sym_kyber_seg segTHatPost0 lQ0 rQ0 aQ0 to 0x1c; apply bind_regs; intro rb3 hrb3
  have hsp3 : rb3.sp = sp := (by rw [hrb3]); have hx0_3 : rb3.x0 = sp + 0x2ed0#64 := by rw [hrb3]
  have hx1_3 : rb3.x1 = sp + 0x16b0#64 := (by rw [hrb3]); have hx2_3 : rb3.x2.toNat = 512 := by rw [hrb3]; rfl
  refine exit_seg hplQ0 (endOff := 0x3d90) rfl (by rw [hsp3, hx0_3, hx1_3, hx2_3]; sep_cancel; exact AtomSep.Entails.rfl) <|
    step_decaps_memcpy_uninit hpl .full (poly16ToBytes tHat0) (off := 0x3d90) (nextOff := 0x3d94) (rb := rb3) (cap := cap) (hrel := rfl)
      (hw := fast_call26_word) (hsp := by rw [hsp3]; exact hsp_al)
      (hlen := by rw [hx2_3]; exact poly16ToBytes_length tHat0) (hdst_bnd := by rw [hx0_3, hx2_3]; exact sp_off_bound hbnd 0x2ed0 512 (by decide))
      (hsrc_bnd := by rw [hx1_3, hx2_3]; exact sp_off_bound hbnd 0x16b0 512 (by decide)) (hcont := fun rb4 hcs4 _ => ?_)
  rw [hsp3, hx0_3, hx1_3]
  refine reaches_demote_ptsTo (addr := sp + 0x16b0#64) (n := 512) (poly16ToBytes_length tHat0) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  have hsp4 := hcs4.sp_eq.trans hsp3; have hx20_4 := hcs4.x20_eq.trans ((by rw [hrb3] : rb3.x20 = rb2.x20).trans hx20_2)
  have hx21_4 : rb4.x21 = sp + 0x16b0#64 := hcs4.x21_eq.trans (by rw [hrb3])
  have hp4 := preserve22_29_trans hp2 (preserve22_29_trans (preserve22_29_of_eq hrb3) (preserve22_29_of_cs hcs4))
  have hx23_4 := hp4.2.1.trans hx23
  refine enter_seg (seg := segTHatPre1) (start := 0x3d94) (len := 0x9c) fast_subAtom_eq (by decide) (by decide) (by decide) (by decide)
    (R := regsOwn rb4 ∗ ptsTo (sp + 0x830#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗ uninitSlots sp 0x16b0 16 32 ∗ _)
    (by rw [hu16b0]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  intro plP1 hplP1; simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  conv in regsOwn rb4 => rw [show rb4 = { rb4 with sp := sp, x20 := dkPtr + 0x600#64, x21 := sp + 0x16b0#64, x23 := dkPtr + 0x180#64 } by cases rb4; dsimp only at hsp4 hx20_4 hx21_4 hx23_4; subst hsp4 hx20_4 hx21_4 hx23_4; rfl]
  sym_kyber_seg segTHatPre1 lP1 rP1 aP1 to 0x9c; apply bind_regs; intro rb5 hrb5
  refine exit_seg hplP1 (endOff := 0x3e30) rfl (Entails.refl _) <| reaches_reclaim_zero32 (sp := sp)
    (by dsimp only [zeroSlots16]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]; sep_cancel; exact AtomSep.Entails.rfl) <|
    reaches_frame (step_tHat_loop1 (rb := rb5) (srcPtr := dkPtr + 0x600#64) (dstPtr := sp + 0x16b0#64) (dq := dqDk) (bs := (dkBs.drop 1536).take 384) (by simp [hdk])
      (by rw [hrb5]) (by rw [hrb5]) (by rw [hrb5]) (by rw [hrb5]; exact tHat_dupq_eq) (by rw [hrb5]; exact tHat_mask_eq) (by rw [hrb5])
      fun tHat1 rb6 ht1B ht1R hsp6 hx19_6 _ hpres6 => ?_)
    (by sep_cancel; exact AtomSep.Entails.rfl)
  have hsp6' : rb6.sp = sp := hsp6.trans (by rw [hrb5])
  have hx19_6' : rb6.x19 = dkPtr + 0x780#64 := hx19_6.trans (by rw [hrb5])
  have hp6 := preserve22_29_trans hp4 (preserve22_29_trans (preserve22_29_of_eq (a := rb4) hrb5 ⟨rfl, hx23_4.symm, rfl, rfl, rfl, rfl, rfl⟩)
    ⟨hpres6.1, hpres6.2.1, hpres6.2.2.2.1, hpres6.2.2.2.2.1, hpres6.2.2.2.2.2.1, hpres6.2.2.2.2.2.2.1, hpres6.2.2.2.2.2.2.2⟩)
  refine enter_seg (seg := segTHatPost1) (start := 0x3e90) (len := 0x20) fast_subAtom_eq (by decide) (by decide) (by decide) (by decide)
    (R := regsOwn rb6 ∗ _) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  intro plQ1 hplQ1; conv in regsOwn rb6 => rw [show rb6 = { rb6 with sp := sp } by cases rb6; dsimp only at hsp6'; subst hsp6'; rfl]
  sym_kyber_seg segTHatPost1 lQ1 rQ1 aQ1 to 0x20; apply bind_regs; intro rb7 hrb7
  have hsp7 : rb7.sp = sp := (by rw [hrb7]); have hx0_7 : rb7.x0 = sp + 0x30d0#64 := by rw [hrb7]
  have hx1_7 : rb7.x1 = sp + 0x16b0#64 := (by rw [hrb7]); have hx2_7 : rb7.x2.toNat = 512 := by rw [hrb7]; rfl
  refine exit_seg hplQ1 (endOff := 0x3eb0) rfl (by rw [hsp7, hx0_7, hx1_7, hx2_7]; sep_cancel; exact AtomSep.Entails.rfl) <|
    step_decaps_memcpy_uninit hpl .full (poly16ToBytes tHat1) (off := 0x3eb0) (nextOff := 0x3eb4) (rb := rb7) (cap := cap) (hrel := rfl)
      (hw := fast_call26_word) (hsp := by rw [hsp7]; exact hsp_al)
      (hlen := by rw [hx2_7]; exact poly16ToBytes_length tHat1) (hdst_bnd := by rw [hx0_7, hx2_7]; exact sp_off_bound hbnd 0x30d0 512 (by decide))
      (hsrc_bnd := by rw [hx1_7, hx2_7]; exact sp_off_bound hbnd 0x16b0 512 (by decide)) (hcont := fun rb8 hcs8 _ => ?_)
  rw [hsp7, hx0_7, hx1_7]
  refine reaches_demote_ptsTo (addr := sp + 0x16b0#64) (n := 512) (poly16ToBytes_length tHat1) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  have hsp8 := hcs8.sp_eq.trans hsp7; have hx19_8 := hcs8.x19_eq.trans ((by rw [hrb7] : rb7.x19 = rb6.x19).trans hx19_6')
  have hx20_8 : rb8.x20 = sp + 0x16b0#64 := hcs8.x20_eq.trans (by rw [hrb7])
  have hp8 := preserve22_29_trans hp6 (preserve22_29_trans (preserve22_29_of_eq hrb7) (preserve22_29_of_cs hcs8))
  refine enter_seg (seg := segTHatPre2) (start := 0x3eb4) (len := 0x98) fast_subAtom_eq (by decide) (by decide) (by decide) (by decide)
    (R := regsOwn rb8 ∗ ptsTo (sp + 0x830#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗ uninitSlots sp 0x16b0 16 32 ∗ _)
    (by rw [hu16b0]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  intro plP2 hplP2; simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  conv in regsOwn rb8 => rw [show rb8 = { rb8 with sp := sp, x19 := dkPtr + 0x780#64, x20 := sp + 0x16b0#64 } by cases rb8; dsimp only at hsp8 hx19_8 hx20_8; subst hsp8 hx19_8 hx20_8; rfl]
  sym_kyber_seg segTHatPre2 lP2 rP2 aP2 to 0x98; apply bind_regs; intro rb9 hrb9
  refine exit_seg hplP2 (endOff := 0x3f4c) rfl (Entails.refl _) <|
    reaches_demote_ptsTo (addr := sp + 0x830#64) (n := 16) (AtomSep.Pure.leBytes128_length _) (by sep_cancel; exact AtomSep.Entails.rfl) <|
    reaches_reclaim_zero32 (sp := sp) (by dsimp only [zeroSlots16]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]; sep_cancel; exact AtomSep.Entails.rfl) <|
    reaches_frame (step_tHat_loop2 (rb := rb9) (srcPtr := dkPtr + 0x780#64) (dstPtr := sp + 0x16b0#64) (dq := dqDk) (bs := (dkBs.drop 1920).take 384) (by simp [hdk])
      (by rw [hrb9]) (by rw [hrb9]) (by rw [hrb9]) (by rw [hrb9]; exact tHat_dupq_eq) (by rw [hrb9]; exact tHat_mask_eq) (by rw [hrb9])
      fun tHat2 rb10 ht2B ht2R hsp10 _ hpres10 => ?_)
    (by sep_cancel; exact AtomSep.Entails.rfl)
  have hsp10' : rb10.sp = sp := hsp10.trans (by rw [hrb9])
  have hp10 := preserve22_29_trans hp8 (preserve22_29_trans (preserve22_29_of_eq hrb9)
    ⟨hpres10.2.1, hpres10.2.2.1, hpres10.2.2.2.2.1, hpres10.2.2.2.2.2.1, hpres10.2.2.2.2.2.2.1, hpres10.2.2.2.2.2.2.2.1, hpres10.2.2.2.2.2.2.2.2⟩)
  refine enter_seg (seg := segTHatPost2) (start := 0x3fac) (len := 0x20) fast_subAtom_eq (by decide) (by decide) (by decide) (by decide)
    (R := regsOwn rb10 ∗ _) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  intro plQ2 hplQ2; conv in regsOwn rb10 => rw [show rb10 = { rb10 with sp := sp } by cases rb10; dsimp only at hsp10'; subst hsp10'; rfl]
  sym_kyber_seg segTHatPost2 lQ2 rQ2 aQ2 to 0x20; apply bind_regs; intro rb11 hrb11
  have hsp11 : rb11.sp = sp := (by rw [hrb11]); have hx0_11 : rb11.x0 = sp + 0x32d0#64 := by rw [hrb11]
  have hx1_11 : rb11.x1 = sp + 0x16b0#64 := (by rw [hrb11]); have hx2_11 : rb11.x2.toNat = 512 := by rw [hrb11]; rfl
  refine exit_seg hplQ2 (endOff := 0x3fcc) rfl (by rw [hsp11, hx0_11, hx1_11, hx2_11]; sep_cancel; exact AtomSep.Entails.rfl) <|
    step_decaps_memcpy_uninit hpl .full (poly16ToBytes tHat2) (off := 0x3fcc) (nextOff := 0x3fd0) (rb := rb11) (cap := cap) (hrel := rfl)
      (hw := fast_call26_word) (hsp := by rw [hsp11]; exact hsp_al)
      (hlen := by rw [hx2_11]; exact poly16ToBytes_length tHat2) (hdst_bnd := by rw [hx0_11, hx2_11]; exact sp_off_bound hbnd 0x32d0 512 (by decide))
      (hsrc_bnd := by rw [hx1_11, hx2_11]; exact sp_off_bound hbnd 0x16b0 512 (by decide)) (hcont := fun rbOut hcsOut _ => ?_)
  rw [hsp11, hx0_11, hx1_11]
  refine reaches_demote_ptsTo (addr := sp + 0x16b0#64) (n := 512) (poly16ToBytes_length tHat2) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  have hm_tHat :
      (ptsTo (sp + 0x2ed0#64) .full (poly16ToBytes tHat0) ∗ ptsTo (sp + 0x30d0#64) .full (poly16ToBytes tHat1) ∗
       ptsTo (sp + 0x32d0#64) .full (poly16ToBytes tHat2)) =
      ptsTo (sp + 0x2ed0#64) .full (poly16ToBytes tHat0 ++ poly16ToBytes tHat1 ++ poly16ToBytes tHat2) := by
    have m2 := ptsTo_merge_at (base := sp) (off := 0x30d0) (dq := .full)
      (bs1 := poly16ToBytes tHat1) (bs2 := poly16ToBytes tHat2) (by rw [poly16ToBytes_length, poly16ToBytes_length]; decide)
    rw [poly16ToBytes_length] at m2; simp only [Nat.reduceAdd] at m2
    have m1 := ptsTo_merge_at (base := sp) (off := 0x2ed0) (dq := .full) (bs1 := poly16ToBytes tHat0)
      (bs2 := poly16ToBytes tHat1 ++ poly16ToBytes tHat2)
      (by rw [poly16ToBytes_length, List.length_append, poly16ToBytes_length, poly16ToBytes_length]; decide)
    rw [poly16ToBytes_length] at m1; simp only [Nat.reduceAdd] at m1; rw [m2, m1, List.append_assoc]
  exact reaches_frame
    (hcont tHat0 tHat1 tHat2 rbOut ht0B ht0R ht1B ht1R ht2B ht2R (hcsOut.sp_eq.trans hsp11)
      (hcsOut.x24_eq.trans (by rw [hrb11]))
      (preserve22_29_trans hp10 (preserve22_29_trans (preserve22_29_of_eq hrb11) (preserve22_29_of_cs hcsOut))))
    (by sep_rw [hm_tHat]; sep_cancel)

end THatUnpack

section TopLevel
attribute [local irreducible] Decaps768LoadedCtx poly16ToBytes mSpillSlots indCpaDecrypt

private theorem demote_poly {onExit : ProcessOutcome → Prop} {pc a : BitVec 64} {p : Poly16}
    {P Q : SepProp} {post : BitVec 64 → SepProp} (hP : P ⊢ ptsTo a .full (poly16ToBytes p) ∗ Q)
    (h : Reaches onExit pc (ptsToUninit a 512 ∗ Q) post) : Reaches onExit pc P post :=
  reaches_demote_ptsTo (poly16ToBytes_length p) hP h

/-- Full CPA-Dec + `G(m' || h)` + `J(z || ct)` + `t_hat[0..2]` unpack (`+0x1940 -> +0x3fd0`). -/
theorem step_cpaDec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (hk : KeccakNeonContracts pl) (rb1 : MachineRegs) {sp dkPtr : BitVec 64}
    {cap : Nat} {dqDk : Dfrac} {dkBs ct1Bs ct2Bs : List (BitVec 8)} (s0 s1 s2 u0 u1 u2 vPoly : Poly16)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hcap : 1136 ≤ cap) (hdk : dkBs.length = 2400) (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128)
    (hsp_al : sp.toNat % 16 = 0) (hbnd : sp.toNat + 0x6560 ≤ 2 ^ 64) (hrbSp : rb1.sp = sp) (hx29 : rb1.x29 = sp + 0x6500#64)
    (hs0_b : PolyBounded16 4095 s0) (hs0_r : PolyRepresents s0 (byteDecodeMod 12 ((dkBs.drop 0).take 384)))
    (hs1_b : PolyBounded16 4095 s1) (hs1_r : PolyRepresents s1 (byteDecodeMod 12 ((dkBs.drop 384).take 384)))
    (hs2_b : PolyBounded16 4095 s2) (hs2_r : PolyRepresents s2 (byteDecodeMod 12 ((dkBs.drop 768).take 384)))
    (hu0_b : PolyBounded16 1664 u0) (hu0_r : PolyRepresents u0 (polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 0).take 320))))
    (hu1_b : PolyBounded16 1664 u1) (hu1_r : PolyRepresents u1 (polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 320).take 320))))
    (hu2_b : PolyBounded16 1664 u2) (hu2_r : PolyRepresents u2 (polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 640).take 320))))
    (hv_b : PolyBounded16 3328 vPoly) (hv_r : PolyRepresents vPoly (decodeAndDecompress 4 ct2Bs))
    (hNext : ∀ (tHat0 tHat1 tHat2 : Poly16) (rb2 : MachineRegs),
      let m' := indCpaDecrypt 3 10 4 (dkBs.take 1152) (ct1Bs ++ ct2Bs)
      let kr := sha3_512List (m' ++ (dkBs.drop 2336).take 32)
      let kRej := shake256List 32 ((dkBs.drop 2368).take 32 ++ (ct1Bs ++ ct2Bs))
      m'.length = 32 →
      PolyBounded16 3328 tHat0 → PolyRepresents tHat0 (byteDecodeMod 12 ((dkBs.drop 1152).take 384)) →
      PolyBounded16 3328 tHat1 → PolyRepresents tHat1 (byteDecodeMod 12 ((dkBs.drop 1536).take 384)) →
      PolyBounded16 3328 tHat2 → PolyRepresents tHat2 (byteDecodeMod 12 ((dkBs.drop 1920).take 384)) →
      rb2.sp = sp → rb2.x22 = rb1.x22 → rb2.x24 = sp + 0x16b0#64 → rb2.x25 = rb1.x25 →
      rb2.x26 = rb1.x26 → rb2.x27 = rb1.x27 → rb2.x28 = rb1.x28 → rb2.x29 = sp + 0x6500#64 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x3fd0#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb2 ∗ StackBelow sp cap ∗ ptsTo dkPtr dqDk dkBs ∗
          ptsTo (sp + 0xd90#64) .full (ct1Bs ++ ct2Bs) ∗ ptsToUninit sp 8 ∗ mSpillSlots sp m' ∗
          ptsTo (sp + 0x90#64) .full libcrux_ml_kem_cst16_off400Atom.bytes ∗ ptsTo (sp + 0xa0#64) .full libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
          ptsToUninit (sp + 0xb0#64) 0x40 ∗ ptsTo (sp + 0xf0#64) .full (leBytes64 (sp + 0x34d0#64)) ∗
          ptsToUninit (sp + 0x7f0#64) 0x30 ∗ ptsToUninit (sp + 0x828#64) 0x128 ∗ ptsToUninit (sp + 0x950#64) 0x440 ∗
          ptsToUninit (sp + 0x11d0#64) 0x40 ∗ ptsTo (sp + 0x1210#64) .full (kr.take 32) ∗ ptsTo (sp + 0x1230#64) .full ((kr.drop 32).take 32) ∗
          ptsToUninit (sp + 0x1250#64) 0x460 ∗ ptsToUninit (sp + 0x16b0#64) 0x1820 ∗
          ptsTo (sp + 0x2ed0#64) .full (poly16ToBytes tHat0 ++ poly16ToBytes tHat1 ++ poly16ToBytes tHat2) ∗
          ptsToUninit (sp + 0x34d0#64) 0x1200 ∗ ptsTo (sp + 0x46d0#64) .full (List.replicate 32 0#8) ∗
          ptsToUninit (sp + 0x46f0#64) 0x1710 ∗ ptsToUninit (sp + 0x5e00#64) 0x690 ∗ ptsTo (sp + 0x6490#64) .full kRej ∗ ptsToUninit (sp + 0x64b0#64) 0x10 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1940#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow sp cap ∗ ptsTo dkPtr dqDk dkBs ∗ ptsTo (sp + 0xd90#64) .full (ct1Bs ++ ct2Bs) ∗
        ptsToUninit sp 0x088 ∗ ptsToUninit (sp + 0x090#64) 0x068 ∗
        ptsTo (sp + 0x7f0#64) .full (leBytes64 (dkPtr + 0x920#64)) ∗ ptsToUninit (sp + 0x7f8#64) 8 ∗
        ptsTo (sp + 0x800#64) .full (leBytes64 (dkPtr + 0x940#64)) ∗ ptsToUninit (sp + 0x808#64) 8 ∗
        ptsTo (sp + 0x810#64) .full (leBytes64 (dkPtr + 0x180#64)) ∗ ptsToUninit (sp + 0x818#64) 8 ∗
        ptsToUninit (sp + 0x828#64) 8 ∗ ptsTo (sp + 0x830#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
        ptsToUninit (sp + 0x840#64) 0x550 ∗ ptsToUninit (sp + 0x11d0#64) 0x4e0 ∗
        ptsTo (sp + 0x16b0#64) .full (poly16ToBytes u0) ∗ ptsTo (sp + 0x18b0#64) .full (poly16ToBytes u1) ∗
        ptsTo (sp + 0x1ab0#64) .full (poly16ToBytes u2) ∗ ptsToUninit (sp + 0x1cb0#64) 0x2eb0 ∗
        ptsTo (sp + 0x4b60#64) .full (poly16ToBytes vPoly) ∗ ptsToUninit (sp + 0x4d60#64) 0xaa0 ∗
        ptsTo (sp + 0x5800#64) .full (poly16ToBytes s0) ∗ ptsTo (sp + 0x5a00#64) .full (poly16ToBytes s1) ∗
        ptsTo (sp + 0x5c00#64) .full (poly16ToBytes s2) ∗ ptsToUninit (sp + 0x5e00#64) 0x6c0 ∗ R) post := by
  rw [AtomSep.ptsToUninit_add (addr := sp) (m := 8) (n := 0x80) (by decide), uninit_split_at sp 0x90 16 0x58,
      uninit_split_at sp 0xa0 16 0x48, uninit_split_at sp 0xb0 0x40 8, uninit_split_at sp 0x840 0x40 0x510,
      uninit_split_at sp 0x880 208 0x440, uninit_split_at sp 0x1cb0 0x1220 0x1c90, uninit_split_at sp 0x2ed0 512 0x1a90,
      uninit_split_at sp 0x4d60 0x400 0x6a0, uninit_split_at sp 0x5160 512 0x4a0, uninit_split_at sp 0x5e00 0x690 0x30, uninit_split_at sp 0x6490 32 0x10]
  simp only [Nat.reduceAdd]
  refine reaches_frame (step_cpaDec_mPrime hpl rb1 (sp := sp) (x23Val := dkPtr + 0x180#64) (cap := cap) s0 s1 s2 u0 u1 u2 vPoly
      hct1 hct2 hrbSp hsp_al hbnd hs0_b hs0_r hs1_b hs1_r hs2_b hs2_r hu0_b hu0_r hu1_b hu1_r hu2_b hu2_r hv_b hv_r
      fun rbMp hm_len hspMp _ _ hpresMp => ?_) (by sep_cancel; exact AtomSep.Entails.rfl)
  refine reaches_demote_ptsTo (addr := sp + 0x810#64) (n := 8) (AtomSep.Pure.leBytes64_length _) (by sep_cancel; exact AtomSep.Entails.rfl) <|
    demote_poly (a := sp + 0x16b0#64) (by sep_cancel; exact AtomSep.Entails.rfl) <| demote_poly (a := sp + 0x18b0#64) (by sep_cancel; exact AtomSep.Entails.rfl) <|
    demote_poly (a := sp + 0x1ab0#64) (by sep_cancel; exact AtomSep.Entails.rfl) <| demote_poly (a := sp + 0x4b60#64) (by sep_cancel; exact AtomSep.Entails.rfl) <|
    demote_poly (a := sp + 0x5800#64) (by sep_cancel; exact AtomSep.Entails.rfl) <| demote_poly (a := sp + 0x5a00#64) (by sep_cancel; exact AtomSep.Entails.rfl) <|
    demote_poly (a := sp + 0x5c00#64) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  have hm16b0_pre : (ptsToUninit (sp + 0x16b0#64) 512 ∗ ptsToUninit (sp + 0x18b0#64) 512 ∗ ptsToUninit (sp + 0x1ab0#64) 512 ∗ ptsToUninit (sp + 0x1cb0#64) 0x1220) =
      (ptsToUninit (sp + 0x16b0#64) 64 ∗ ptsToUninit (sp + 0x16f0#64) 0x17e0) := by
    rw [← uninit_split_at sp 0x1ab0 512 0x1220, ← uninit_split_at sp 0x18b0 512 0x1420, ← uninit_split_at sp 0x16b0 512 0x1620, uninit_split_at sp 0x16b0 64 0x17e0]
  have hm2ed0_pre : (ptsToUninit (sp + 0x2ed0#64) 512 ∗ ptsToUninit (sp + 0x30d0#64) 0x1a90) =
      (ptsToUninit (sp + 0x2ed0#64) 0x1800 ∗ ptsToUninit (sp + 0x46d0#64) 32 ∗ ptsToUninit (sp + 0x46f0#64) 0x470) := by
    rw [← uninit_split_at sp 0x2ed0 512 0x1a90, uninit_split_at sp 0x2ed0 0x1800 0x490, uninit_split_at sp 0x46d0 32 0x470]
  rw [ptsTo_dk2400_split hdk]
  refine reaches_frame (step_hashes_and_init hpl hk (dqDk := dqDk) (h := (dkBs.drop 2336).take 32) (z := (dkBs.drop 2368).take 32)
      (ctBs := ct1Bs ++ ct2Bs) (sp := sp) (dkPtr := dkPtr) (cap := cap) hcap hsp_al hbnd hm_len (by simp [hdk]) (by simp [hdk])
      (by rw [List.length_append, hct1, hct2]) hspMp (hpresMp.2.2.2.2.2.2.2.2.trans hx29) fun rbH hspH hx19H hpH => ?_)
    (by sep_rw [hm16b0_pre]; sep_rw [hm2ed0_pre]; rw [uninit_split_at sp 0x5800 32 480]; simp only [Nat.reduceAdd]; sep_cancel; exact AtomSep.Entails.rfl)
  have hm16b0_t : (ptsToUninit (sp + 0x16b0#64) 64 ∗ ptsToUninit (sp + 0x16f0#64) 0x17e0) = (ptsToUninit (sp + 0x16b0#64) 512 ∗ ptsToUninit (sp + 0x18b0#64) 0x1620) := by
    rw [← uninit_split_at sp 0x16b0 64 0x17e0, uninit_split_at sp 0x16b0 512 0x1620]
  refine reaches_frame (step_unpack_tHat hpl (dqDk := dqDk) (sp := sp) (dkPtr := dkPtr) (cap := cap) hdk hsp_al hbnd hspH hx19H (hpH.2.1.trans hpresMp.2.2.1)
      fun tHat0 tHat1 tHat2 rb2 ht0B ht0R ht1B ht1R ht2B ht2R hsp2 hx24_2 hp2 => ?_)
    (by sep_rw [hm16b0_t]; rw [uninit_split_at sp 0x2ed0 1536 0x1200]; simp only [Nat.reduceAdd]; sep_cancel; exact AtomSep.Entails.rfl)
  have hpTot := preserve22_29_trans hpH hp2
  have hm7f0 : (ptsToUninit (sp + 0x7f0#64) 8 ∗ ptsToUninit (sp + 0x7f8#64) 8 ∗ ptsToUninit (sp + 0x800#64) 8 ∗
      ptsToUninit (sp + 0x808#64) 8 ∗ ptsToUninit (sp + 0x810#64) 8 ∗ ptsToUninit (sp + 0x818#64) 8) = ptsToUninit (sp + 0x7f0#64) 0x30 := by
    rw [← uninit_split_at sp 0x810 8 8, ← uninit_split_at sp 0x808 8 16, ← uninit_split_at sp 0x800 8 24, ← uninit_split_at sp 0x7f8 8 32, ← uninit_split_at sp 0x7f0 8 40]
  have hm828 : (ptsToUninit (sp + 0x828#64) 8 ∗ ptsToUninit (sp + 0x830#64) 16 ∗ ptsToUninit (sp + 0x840#64) 0x40 ∗ ptsToUninit (sp + 0x880#64) 208) = ptsToUninit (sp + 0x828#64) 0x128 := by
    rw [← uninit_split_at sp 0x840 0x40 208, ← uninit_split_at sp 0x830 16 0x110, ← uninit_split_at sp 0x828 8 0x120]
  have hm46f0_fin : (ptsToUninit (sp + 0x46f0#64) 0x470 ∗ ptsToUninit (sp + 0x4b60#64) 512 ∗ ptsToUninit (sp + 0x4d60#64) 0x400 ∗
       ptsToUninit (sp + 0x5160#64) 32 ∗ ptsToUninit (sp + 0x5180#64) 480 ∗ ptsToUninit (sp + 0x5360#64) 0x4a0 ∗
       ptsToUninit (sp + 0x5800#64) 32 ∗ ptsToUninit (sp + 0x5820#64) 480 ∗ ptsToUninit (sp + 0x5a00#64) 512 ∗ ptsToUninit (sp + 0x5c00#64) 512) = ptsToUninit (sp + 0x46f0#64) 0x1710 := by
    rw [← uninit_split_at sp 0x5a00 512 512, ← uninit_split_at sp 0x5820 480 1024, ← uninit_split_at sp 0x5800 32 1504,
        ← uninit_split_at sp 0x5360 0x4a0 0x600, ← uninit_split_at sp 0x5180 480 0xaa0, ← uninit_split_at sp 0x5160 32 0xc80,
        ← uninit_split_at sp 0x4d60 0x400 0xca0, ← uninit_split_at sp 0x4b60 512 0x10a0, ← uninit_split_at sp 0x46f0 0x470 0x12a0]
  exact reaches_frame (hNext tHat0 tHat1 tHat2 rb2 hm_len ht0B ht0R ht1B ht1R ht2B ht2R hsp2 (hpTot.1.trans hpresMp.2.1) hx24_2
      (hpTot.2.2.1.trans hpresMp.2.2.2.2.1) (hpTot.2.2.2.1.trans hpresMp.2.2.2.2.2.1)
      (hpTot.2.2.2.2.1.trans hpresMp.2.2.2.2.2.2.1) (hpTot.2.2.2.2.2.1.trans hpresMp.2.2.2.2.2.2.2.1)
      (hpTot.2.2.2.2.2.2.trans (hpresMp.2.2.2.2.2.2.2.2.trans hx29)))
    (by sep_rw [← ptsTo_dk2400_split hdk]; sep_rw [hm7f0]; sep_rw [hm828]; sep_rw [(uninit_split_at sp 0x16b0 512 0x1620).symm]; sep_rw [hm46f0_fin]; sep_cancel)
end TopLevel
end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDec
