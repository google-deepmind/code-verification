/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.Placement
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
public import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
public import BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5PqxdhAcceptDecomp
import BugInjection.Proofs.Computational.Tier1a.V5Patch

/-!
# ProofLib V5 1-Byte-Patch Proofs for `Natural/Bug03` & `Natural/Bug31` (`Bug03And31Accept`)

Both `Natural/Bug03` (canonicality check on `their_identity_key` instead of `their_ephemeral_key`)
and `Natural/Bug31` (DH4 with `their_identity_key` instead of `their_ephemeral_key`) mutate
`<Pqxdh as Handshake>::accept` (`pqxdhAcceptAtom`, 1724 B) by a single byte:
- `Bug03`: byte `41` (`0x80` → `0x00`, changing `ADD X0, X0, #0xa0` to `#0x80` in block `0`).
- `Bug31`: byte `709` (`0x82` → `0x02`, changing `ADD X1, X20, #0xa0` to `#0x80` in block `31`).

Single-block lowering soundness is certified via `V5Patch.checkArm64AtomNoTpidr_patch_block` +
`V5Patch.abiLowerSoundTermNoTpidrWith_raiseFn`, and every unpatched stage (`B1..B28`, `B31..B37`
for `Bug03`, and the entire `B6`/`B15`/`B32`/`B37..ret` tail) is reused directly from
`PqxdhAcceptTail`.
-/

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails Reaches SepPersistent SepProp bupd_frame_l
  bupd_frame_r bupd_mono bupd_sepConj ptsTo ptsToU32 ptsToU64 ptsToU8
  ptsToUninit pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc
  sepConj_elim_right sepConj_mono_left sepConj_mono_right sepExists_intro
  sepExists_mono
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant (
  pqxdhAcceptSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail (
  BlocksMatchClean PqxdhV5MutEnv ab0_mod16_of_pqxdh_layout bv64_add_add
  bv64_and1_of_trunc32 calcAgrV4Spec forget_b0_stack forget_dh_sret24_lo32
  forget_ptsTo intro_ro_invalidBaseKey_atoms intro_ro_pqxdhInfo_atom
  isTailBlock isTailBlock_not_31 isTailBlock_not_zero pqxdhMutExt
  pqxdhMutExt_calls_calcAgr pqxdhMutExt_calls_dealloc pqxdhMutExt_calls_isCanon
  pqxdhMutExt_calls_vecAppend pqxdhMutExt_sound pqxdhMutStackOf
  pqxdhMut_lowerSound_of_check pqxdhPatchAcceptEval pqxdhPatchPreDecapsOk
  pqxdh_v5_b14_to_b28 pqxdh_v5_b15_dh_err pqxdh_v5_b1_to_b2 pqxdh_v5_b2_to_b9
  pqxdh_v5_b31_to_b37 pqxdh_v5_b32_dh4_err pqxdh_v5_b37_to_ret
  pqxdh_v5_b6_not_canon pqxdh_v5_b9_to_b14 pqxdh_v5_lift_accept_ok
  pqxdh_v5_tail_transfer ptsToU64_split_lo32 sepExists_elim_left
  split_dh_err_pad15 trunc32_and_ff_of_head3 uninit_merge uninit_split
  wpBlockTerm_enter_from
)
open BugInjection.Proofs.Computational.Tier1a.V5Patch (
  abiLowerSoundTermNoTpidrWith_raiseFn checkArm64AtomNoTpidr_patch_block
  raiseFn_patch_getElem?_ne raiseFn_set_getElem?_self
)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey ShaCompress
  SignalProtocolError
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.RFC7748 (x25519Ref)
open GeneratedLean.VDec.ProtoV5PqxdhAcceptDecomp (
  pqxdhAccept_atom_no_tpidr_ok pqxdhAccept_cc pqxdhAccept_ccTable
  pqxdhAccept_hints pqxdhAccept_l1 pqxdhAccept_l2
)
open LibsignalBinary.Generated.Protocol (
  cst16_off4d0Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  RustVecU8CapOwn vecAppendCapAfter vecAppendElementsAtom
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
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  OptKeyPairAt RecipientParamsOwn pqxdhDeriveKeys pqxdhInfoBytes
  publicKeyIsCanonicalSym
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (pqxdhAcceptAtom)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open ProofLib.Arm64.V4 (FrameChunksAbLayout arm64V4Arch checkArm64AtomNoTpidr)
open ProofLib.Arm64.V5 (matchGprList)
open ProofLib.Core.V5 (
  MidProg blockAbsorbsBupd progArch wpBlockTerm_bupd_of_absorbs_false
)
open ProofLib.V4 (BlockId V4Block V4Fn Val wpFnTerm)
open ProofLib.V4.L2 (raiseFn raiseFn_meta)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)

/-! ## 1. Public Mutant Atoms & Patch Selector -/

@[expose] public def bug03AcceptAtom : CodeAtom :=
  { id := ⟨"tier1a_canon", 3⟩
    bytes := pqxdhAcceptAtom.bytes.set 41 0x00#8
    relocs := pqxdhAcceptAtom.relocs
    align := pqxdhAcceptAtom.align }

@[expose] public def bug31AcceptAtom : CodeAtom :=
  { id := ⟨"tier1a_canon", 31⟩
    bytes := pqxdhAcceptAtom.bytes.set 709 0x02#8
    relocs := pqxdhAcceptAtom.relocs
    align := pqxdhAcceptAtom.align }

public inductive PatchKind where
  | bug03
  | bug31

@[expose] public def PatchKind.checkIk : PatchKind → Bool
  | .bug03 => true
  | .bug31 => false

@[expose] public def PatchKind.dh4Ik : PatchKind → Bool
  | .bug03 => false
  | .bug31 => true

@[expose] public def PatchKind.atom : PatchKind → CodeAtom
  | .bug03 => bug03AcceptAtom
  | .bug31 => bug31AcceptAtom

/-! ## 2. V5 Patched IR & Single-Block Certification (`V5Patch`) -/

private def bug03_l1_blk_0 : V4Block :=
  { params := [.int .w64, .int .w64]
    ops := [
      .pure (.allocaAddr 0 4864) [],
      .pure (.allocaAddr 0 768) [],
      .pure (.const .w64 0#64) [],
      .store .w64 1 0,
      .pure (.const .w64 0#64) [],
      .pure (.bin .or .w64) [0, 4],
      .pure (.const .w64 0x80#64) [],
      .pure (.bin .add .w64) [6, 0],
      .pure (.const .w64 0#64) [],
      .pure (.bin .or .w64) [0, 9],
      .call 0 1 [2],
      .pure (.const .w64 1#64) [],
      .pure (.bin .and .w64) [1, 0],
      .pure (.const .w64 0#64) [],
      .pure (.cmp .eq .w64) [1, 0]
    ]
    term := .condBr 0 6 [5] 1 [5, 9, 13] }

private def bug31_l1_blk_31 : V4Block :=
  { params := [.int .w64, .int .w64, .int .w64]
    ops := [
      .pure (.allocaAddr 0 32) [],
      .pure (.const .w64 0x109#64) [],
      .pure (.bin .add .w64) [3, 0],
      .pure (.const .w64 0x80#64) [],
      .pure (.bin .add .w64) [5, 0],
      .call 3 4 [2, 0, 4],
      .pure (.allocaAddr 0 40) [],
      .load .w64 0,
      .pure (.const .w64 8#64) [],
      .pure (.bin .add .w64) [2, 0],
      .load .w64 0,
      .pure (.allocaAddr 0 32) [],
      .load .w32 0,
      .pure (.zext .w32 .w64) [0],
      .pure (.const .w64 1#64) [],
      .pure (.bin .and .w64) [1, 0],
      .pure (.const .w64 0#64) [],
      .pure (.cmp .eq .w64) [1, 0]
    ]
    term := .condBr 0 35 [19, 18, 17, 7, 10] 32 [19, 7, 10] }

private def bug03_l1 : V4Fn :=
  { pqxdhAccept_l1 with blocks := pqxdhAccept_l1.blocks.set 0 bug03_l1_blk_0 }

private def bug31_l1 : V4Fn :=
  { pqxdhAccept_l1 with blocks := pqxdhAccept_l1.blocks.set 31 bug31_l1_blk_31 }

private def bug03_l2 : V4Fn := raiseFn .erased bug03_l1 {}
private def bug31_l2 : V4Fn := raiseFn .erased bug31_l1 {}

private def PatchKind.l1 : PatchKind → V4Fn
  | .bug03 => bug03_l1
  | .bug31 => bug31_l1

private def PatchKind.l2 (k : PatchKind) : V4Fn := raiseFn .erased k.l1 {}

private theorem bug03_atom_no_tpidr_ok :
    checkArm64AtomNoTpidr bug03AcceptAtom pqxdhAccept_ccTable pqxdhAccept_hints bug03_l1 = true := by
  refine checkArm64AtomNoTpidr_patch_block 0 41 42 bug03_l1_blk_0
    pqxdhAccept_atom_no_tpidr_ok rfl (by simp [bug03AcceptAtom]) rfl ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro i hi
  dsimp only [bug03AcceptAtom]
  rw [List.getElem?_set_ne (by omega)]

private theorem bug31_atom_no_tpidr_ok :
    checkArm64AtomNoTpidr bug31AcceptAtom pqxdhAccept_ccTable pqxdhAccept_hints bug31_l1 = true := by
  refine checkArm64AtomNoTpidr_patch_block 31 709 710 bug31_l1_blk_31
    pqxdhAccept_atom_no_tpidr_ok rfl (by simp [bug31AcceptAtom]) rfl ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro i hi
  dsimp only [bug31AcceptAtom]
  rw [List.getElem?_set_ne (by omega)]

private theorem PatchKind.atom_no_tpidr_ok : ∀ k : PatchKind,
    checkArm64AtomNoTpidr k.atom pqxdhAccept_ccTable pqxdhAccept_hints k.l1 = true
  | .bug03 => bug03_atom_no_tpidr_ok
  | .bug31 => bug31_atom_no_tpidr_ok

private theorem PatchKind.l1_cc : ∀ k : PatchKind, k.l1.cc = 0
  | .bug03 => rfl
  | .bug31 => rfl

private theorem PatchKind.l2_allocas (k : PatchKind) :
    k.l2.allocas = [{ size := 4864, align := 16 }] := by
  cases k <;> simp only [PatchKind.l2, PatchKind.l1, raiseFn_meta] <;> rfl

private theorem PatchKind.l2_entry (k : PatchKind) : k.l2.entry = 0 := by
  cases k <;> simp only [PatchKind.l2, PatchKind.l1, raiseFn_meta] <;> rfl

private theorem PatchKind.noJump26 : ∀ k : PatchKind,
    k.atom.relocs.all (fun r => r.kind != .jump26) = true
  | .bug03 => by decide +kernel
  | .bug31 => by decide +kernel

private theorem PatchKind.noStoreExcl : ∀ k : PatchKind,
    ProofLib.V4.fnHasNoStoreExcl k.l1 = true
  | .bug03 => by decide +kernel
  | .bug31 => by decide +kernel

private theorem bug03_l2_blocks_ne {j : BlockId} (hne : j ≠ 0) :
    bug03_l2.blocks[j]? = pqxdhAccept_l2.blocks[j]? :=
  raiseFn_patch_getElem?_ne .erased {} (Or.inl rfl) (List.getElem?_set_ne (Ne.symm hne))

private theorem bug31_l2_blocks_ne {j : BlockId} (hne : j ≠ 31) :
    bug31_l2.blocks[j]? = pqxdhAccept_l2.blocks[j]? :=
  raiseFn_patch_getElem?_ne .erased {} (Or.inl rfl) (List.getElem?_set_ne (Ne.symm hne))

private theorem bug03_l2_block_0 : bug03_l2.blocks[0]? = some bug03_l1_blk_0 := by
  have h := raiseFn_set_getElem?_self (fn := pqxdhAccept_l1) (k := 0) (blk' := bug03_l1_blk_0)
    .erased {} (Or.inl rfl) (by decide)
  exact h.trans (by decide +kernel)

private theorem bug31_l2_block_31 : bug31_l2.blocks[31]? = some bug31_l1_blk_31 := by
  have h := raiseFn_set_getElem?_self (fn := pqxdhAccept_l1) (k := 31) (blk' := bug31_l1_blk_31)
    .erased {} (Or.inl rfl) (by decide)
  exact h.trans (by decide +kernel)

private theorem PatchKind.tail_match (k : PatchKind) :
    ∀ b, isTailBlock b = true → k.l2.blocks[b]? = pqxdhAccept_l2.blocks[b]? := by
  intro b hb
  cases k with
  | bug03 =>
    exact bug03_l2_blocks_ne (fun h => by subst h; simp [isTailBlock_not_zero] at hb)
  | bug31 =>
    exact bug31_l2_blocks_ne (fun h => by subst h; simp [isTailBlock_not_31] at hb)

private theorem PatchKind.blocksMatchClean_of_ne (k : PatchKind) (bs : List BlockId)
    (h0 : 0 ∉ bs) (h31 : 31 ∉ bs) : BlocksMatchClean bs k.l2 := by
  intro b hb
  cases k with
  | bug03 => exact bug03_l2_blocks_ne (fun h => h0 (h ▸ hb))
  | bug31 => exact bug31_l2_blocks_ne (fun h => h31 (h ▸ hb))

private theorem blockAbsorbsBupd_1_of_clean (k : PatchKind) :
    blockAbsorbsBupd k.l2 1 1 false = true := by
  have h : k.l2.blocks[1]? = pqxdhAccept_l2.blocks[1]? :=
    k.blocksMatchClean_of_ne [1] (by decide) (by decide) 1 (by decide)
  unfold blockAbsorbsBupd; rw [h]; simp only [blockAbsorbsBupd]; decide +kernel

private theorem blockAbsorbsBupd_9_of_clean (k : PatchKind) :
    blockAbsorbsBupd k.l2 1 9 false = true := by
  have h : k.l2.blocks[9]? = pqxdhAccept_l2.blocks[9]? :=
    k.blocksMatchClean_of_ne [9] (by decide) (by decide) 9 (by decide)
  unfold blockAbsorbsBupd; rw [h]; simp only [blockAbsorbsBupd]; decide +kernel

private theorem blockAbsorbsBupd_14_of_clean (k : PatchKind) :
    blockAbsorbsBupd k.l2 1 14 false = true := by
  have h : k.l2.blocks[14]? = pqxdhAccept_l2.blocks[14]? :=
    k.blocksMatchClean_of_ne [14] (by decide) (by decide) 14 (by decide)
  unfold blockAbsorbsBupd; rw [h]; simp only [blockAbsorbsBupd]; decide +kernel

private theorem blockAbsorbsBupd_clean_6 : blockAbsorbsBupd pqxdhAccept_l2 2 6 false = true := by
  decide +kernel

private theorem blockAbsorbsBupd_clean_15 : blockAbsorbsBupd pqxdhAccept_l2 5 15 false = true := by
  decide +kernel

private theorem blockAbsorbsBupd_clean_32 : blockAbsorbsBupd pqxdhAccept_l2 5 32 false = true := by
  decide +kernel

private theorem wpBlk_elim_bupd
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {acceptRes : Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
    (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes) {fn : V4Fn}
    {fuel : Nat} {bid : BlockId} {args : List Val}
    (hAbs : blockAbsorbsBupd fn fuel bid false = true) :
    (|==> (e.mc fn).wpBlk bid args) ⊢ (e.mc fn).wpBlk bid args :=
  wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) hAbs

/-! ## 3. Pure Evaluation Helpers -/

private theorem ct_eval_eq (k : PatchKind) {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {ourIdSk : PrivateKey} {ourSpkKp : KeyPair} {theirIk : IdentityKey} {theirEk : PublicKey}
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
    pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
      ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp =
    match ctBs with
    | [] => .error .noKeyTypeIdentifier
    | b0 :: ctRest =>
      if b0 != 8#8 then .error (.badKeyType b0)
      else if ctBs.length != 1569 then .error (.badKeyLength ctBs.length)
      else .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps kpkSec ctRest)) := by
  unfold pqxdhPatchAcceptEval
  dsimp only
  cases ourOpkKp with
  | none =>
    dsimp only at hsec
    simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdh1f, hdh2f, hdh3f, hsec]
    cases ctBs <;> rfl
  | some opk =>
    rcases hsec with ⟨hsecEq, hdh4f⟩
    simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdh1f, hdh2f, hdh3f, hdh4f,
      hsecEq]
    cases ctBs <;> rfl

private theorem preDecapsOk_of_ct (k : PatchKind)
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey} {ctBs ctRest : List (BitVec 8)}
    {ourOpkKp : Option KeyPair}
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
    (hct : ctBs = 8#8 :: ctRest) (hrest : ctRest.length = 1568) :
    pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik ourIk ourIdSk ourSpkKp
      theirIk theirEk ctBs ourOpkKp = true := by
  unfold pqxdhPatchPreDecapsOk
  dsimp only
  cases ourOpkKp with
  | none =>
    simp only [hcan, bne, hdh1f, hdh2f, hdh3f, hct, hrest,
      List.head?_cons, List.length_cons, Bool.not_false, Bool.and_self, beq_self_eq_true]
  | some opk =>
    dsimp only at hdh4
    simp only [hcan, bne, hdh1f, hdh2f, hdh3f, hdh4, hct, hrest,
      List.head?_cons, List.length_cons, Bool.not_false, Bool.and_self, beq_self_eq_true]

private theorem ctErrOk_of_match
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {acceptRes : Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
    (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes) {secPre : List (BitVec 8)}
    (hctEq : acceptRes =
      match e.ctBs with
      | [] => .error .noKeyTypeIdentifier
      | b0 :: ctRest =>
        if b0 != 8#8 then .error (.badKeyType b0)
        else if e.ctBs.length != 1569 then .error (.badKeyLength e.ctBs.length)
        else .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps e.kpkSec ctRest))) :
    e.ctErrOk := by
  intro err herr
  rw [hctEq]
  cases hct : e.ctBs with
  | nil =>
    rw [hct] at herr; injection herr with he; rw [he]
  | cons b0 ctRest =>
    rw [hct] at herr
    cases hb0 : (b0 != 8#8) with
    | true => simp only [hb0, ↓reduceIte] at herr ⊢; injection herr with he; rw [he]
    | false =>
      simp only [hb0, Bool.false_eq_true, ↓reduceIte] at herr ⊢
      cases hlen : ((b0 :: ctRest).length != 1569) with
      | true => simp only [hlen, ↓reduceIte] at herr ⊢; injection herr with he; rw [he]
      | false =>
        simp only [hlen, Bool.false_eq_true, ↓reduceIte] at herr
        cases herr

/-! ## 4. Patched Block `B31..B36` for `Bug31` (DH4 with `theirIk`) -/

private theorem pqxdh_bug31_b31_to_b37
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {acceptRes : Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
    (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (fn : V4Fn)
    (hB31 : fn.blocks[31]? = some bug31_l1_blk_31)
    (hMatch : BlocksMatchClean [35, 36] fn)
    (hcap192 : e.secCap = 192)
    (opkKp : KeyPair) (secBuf : BitVec 64) (sec128 : List (BitVec 8))
    (pa sa : Nat) (Frame : SepProp)
    (hsec128Len : sec128.length = 128)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hErr : ((x25519Ref opkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList ==
        List.replicate 32 0#8) = true →
      ∀ (w1 w2 : BitVec 64), (BitVec.truncate 32 w2 &&& 255#32) = 3#32 →
      (|==> (e.stackLive secBuf 128#64 ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
        PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        m.Heap pa sa ∗ Frame)) ⊢
        (e.mc fn).wpBlk 32 [Val.int .w64 e.sretPtr, Val.int .w64 w1, Val.int .w64 w2])
    (hOk : ((x25519Ref opkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList ==
        List.replicate 32 0#8) = false →
      ∀ (secBuf' : BitVec 64), secBuf' ≠ 0#64 → secBuf'.toNat + 192 ≤ 2 ^ 64 →
      (e.stackLive secBuf' 160#64 ∗
        ptsTo secBuf' .full
          (sec128 ++ (x25519Ref opkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList) ∗
        ptsToUninit (secBuf' + 160#64) 32 ∗ m.Block secBuf' 192 ∗
        PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame) ⊢
        (e.mc fn).wpBlk 37
          [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)]) :
    (e.stackLive secBuf 128#64 ∗ ptsTo secBuf .full sec128 ∗
      ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗
      PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
      m.Heap pa sa ∗ Frame) ⊢
    (e.mc fn).wpBlk 31
      [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)] := by
  have hab32_24 : (e.ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 := e.ab0_bnd 32 24 (by omega)
  have hab8_24 : (e.ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := e.ab0_bnd 8 24 (by omega)
  have hCalc : e.ext.calls 3 4 (calcAgrV4Spec 4 m (e.ab 0 + 32#64)
      (e.paramsPtr + 265#64) (e.paramsPtr + 128#64) e.dqP e.dqP
      opkKp.privateKey e.theirIk.publicKey pa sa) :=
    e.hExtCalls (pqxdhMutExt_calls_calcAgr pl F kyberDecaps m (e.ab 0 + 32#64)
      (e.paramsPtr + 265#64) (e.paramsPtr + 128#64) e.dqP e.dqP
      opkKp.privateKey e.theirIk.publicKey pa sa)
  have hsplit32 : ptsToUninit (e.ab 0 + 32#64) 4832 ⊢
      ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808 := by
    refine Entails.trans (uninit_split (e.ab 0 + 32#64) 24 4808 (by omega)) ?_
    rw [bv64_add_add]; exact Entails.rfl
  dsimp only [PqxdhV5MutEnv.stackLive]
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ hsplit32))))) ?_
  refine Entails.trans ?_ (wpBlockTerm_enter_from hB31)
  prog_steps_block
  prog_ext_call! hCalc => _
  dsimp only [CurveAgreementResultOwn]
  set dh4 := (x25519Ref opkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList with hdh4_def
  by_cases hdh4z : (dh4 == List.replicate 32 0#8) = true
  · simp only [hdh4z, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ pad15 : List (BitVec 8),
        ⌜(e.ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 ∧ pad15.length = 15⌝ ∗
        ptsToU64 (e.ab 0 + 32#64) .full 1#64 ∗
        ptsTo (e.ab 0 + 32#64 + 8#64) .full (3#8 :: pad15) ∗ m.Heap pa sa) ∗
      (PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
        ptsToUninit (e.ab 0 + 56#64) 4808 ∗ ptsTo secBuf .full sec128 ∗
        ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗ Frame)) ?_
    refine sepExists_elim_left fun pad15 => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜(e.ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 ∧ pad15.length = 15⌝ ∗
      (ptsToU64 (e.ab 0 + 32#64) .full 1#64 ∗
        ptsTo (e.ab 0 + 32#64 + 8#64) .full (3#8 :: pad15) ∗ m.Heap pa sa ∗
        PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
        ptsToUninit (e.ab 0 + 56#64) 4808 ∗ ptsTo secBuf .full sec128 ∗
        ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗ Frame)) ?_
    apply pure_sepConj_elim_left; intro ⟨_, hpad15⟩
    have hsplitPad := split_dh_err_pad15 (e.ab 0) pad15 hpad15
    have hsplitLo := ptsToU64_split_lo32 (e.ab 0 + 32#64) 1#64
    refine Entails.trans (sepConj_mono_left _ hsplitLo) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hsplitPad)) ?_
    prog_steps_block
    have hcond : ((BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) &&& 1#64) == 0#64) = false := by
      decide
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have htr3 : (BitVec.truncate 32 (word64OfBytesLE (3#8 :: pad15.take 7) 0) &&& 255#32) = 3#32 :=
      trunc32_and_ff_of_head3 (pad15.take 7) (by simp [hpad15])
    have hforget24 : (ptsToU32 (e.ab 0 + 32#64) .full (BitVec.truncate 32 1#64) ∗
        ptsTo (e.ab 0 + 32#64 + 4#64) .full ((leBytes64 1#64).drop 4) ∗
        ptsToU64 (e.ab 0 + 40#64) .full (word64OfBytesLE (3#8 :: pad15.take 7) 0) ∗
        ptsToU64 (e.ab 0 + 48#64) .full (word64OfBytesLE (pad15.drop 7) 0)) ⊢
        |==> ptsToUninit (e.ab 0 + 32#64) 24 :=
      Entails.trans (by rw [bv64_add_add]; sep_perm)
        (forget_dh_sret24_lo32 (e.ab 0 + 32#64) 1#64
          (word64OfBytesLE (3#8 :: pad15.take 7) 0) (word64OfBytesLE (pad15.drop 7) 0))
    have hforgetSec : (ptsTo secBuf .full sec128 ∗ ptsToUninit (secBuf + 128#64) 64) ⊢
        |==> ptsToUninit secBuf 192 := by
      refine Entails.trans (sepConj_mono_left _ (forget_ptsTo secBuf sec128 128 hsec128Len)) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      exact uninit_merge secBuf 128 64 (by omega)
    have hmerge4832 : (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ⊢
        ptsToUninit (e.ab 0 + 32#64) 4832 := by
      have h := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
      rw [bv64_add_add] at h; exact h
    refine Entails.trans ?_ (hErr hdh4z _ _ htr3)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU32 (e.ab 0 + 32#64) .full (BitVec.truncate 32 1#64) ∗
        ptsTo (e.ab 0 + 32#64 + 4#64) .full ((leBytes64 1#64).drop 4) ∗
        ptsToU64 (e.ab 0 + 40#64) .full (word64OfBytesLE (3#8 :: pad15.take 7) 0) ∗
        ptsToU64 (e.ab 0 + 48#64) .full (word64OfBytesLE (pad15.drop 7) 0)) ∗
      ((ptsTo secBuf .full sec128 ∗ ptsToUninit (secBuf + 128#64) 64) ∗
        (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
          ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
          ptsToUninit (e.ab 0 + 56#64) 4808 ∗ m.Block secBuf 192 ∗
          PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
          PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
          m.Heap pa sa ∗ Frame))) ?_
    refine Entails.trans (sepConj_mono_left _ hforget24) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hforgetSec)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ((|==> ptsToUninit (e.ab 0 + 32#64) 24) ∗ (|==> ptsToUninit secBuf 192)) ∗
      (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
        ptsToUninit (e.ab 0 + 56#64) 4808 ∗ m.Block secBuf 192 ∗
        PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        m.Heap pa sa ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_sepConj _ _)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗
      (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
        ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
        PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        m.Heap pa sa ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono_left _ hmerge4832) ?_
    dsimp only [PqxdhV5MutEnv.stackLive]; sep_perm
  · have hdh4f : (dh4 == List.replicate 32 0#8) = false := Bool.eq_false_iff.mpr hdh4z
    have hdh4Len : dh4.length = 32 := by simp [dh4]
    simp only [hdh4f, Bool.false_eq_true, ↓reduceIte]
    dsimp only [RustBoxSliceOwn]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ dh4Ptr : BitVec 64,
        ⌜(e.ab 0 + 32#64 + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ dh4.length < 2 ^ 63 ∧
          dh4Ptr ≠ 0#64 ∧ dh4Ptr.toNat + dh4.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 (e.ab 0 + 32#64 + 8#64) .full dh4Ptr ∗
        ptsToU64 (e.ab 0 + 32#64 + 8#64 + 8#64) .full (BitVec.ofNat 64 dh4.length) ∗
        (if dh4.length = 0 then AtomSep.emp else ptsTo dh4Ptr .full dh4 ∗
          (if Dfrac.full = .full then m.Block dh4Ptr dh4.length else AtomSep.emp))) ∗
      (⌜(e.ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToU64 (e.ab 0 + 32#64) .full 0#64 ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
        PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
        ptsToUninit (e.ab 0 + 56#64) 4808 ∗ ptsTo secBuf .full sec128 ∗
        ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗ Frame)) ?_
    refine sepExists_elim_left fun dh4Ptr => ?_
    simp only [hdh4Len, show (32 : Nat) ≠ 0 by omega, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜(e.ab 0 + 32#64 + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ 32 < 2 ^ 63 ∧
        dh4Ptr ≠ 0#64 ∧ dh4Ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      (⌜(e.ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (e.ab 0 + 32#64) .full 0#64 ∗
        ptsToU64 (e.ab 0 + 32#64 + 8#64) .full dh4Ptr ∗
        ptsToU64 (e.ab 0 + 32#64 + 8#64 + 8#64) .full (BitVec.ofNat 64 32) ∗
        ptsTo dh4Ptr .full dh4 ∗ m.Block dh4Ptr 32 ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
        PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
        ptsToUninit (e.ab 0 + 56#64) 4808 ∗ ptsTo secBuf .full sec128 ∗
        ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗ Frame)) ?_
    apply pure_sepConj_elim_left; intro ⟨_, _, hdh4Ne, hdh4Bnd⟩
    apply pure_sepConj_elim_left; intro _
    have hsplitLo := ptsToU64_split_lo32 (e.ab 0 + 32#64) 0#64
    refine Entails.trans (sepConj_mono_left _ hsplitLo) ?_
    rw [bv64_add_add, bv64_add_add]
    prog_steps_block
    have hcond : ((BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) &&& 1#64) == 0#64) = true := by
      decide
    simp only [hcond, ↓reduceIte]
    have hforget24 : (ptsToU32 (e.ab 0 + 32#64) .full (BitVec.truncate 32 0#64) ∗
        ptsTo (e.ab 0 + 36#64) .full ((leBytes64 0#64).drop 4) ∗
        ptsToU64 (e.ab 0 + 40#64) .full dh4Ptr ∗
        ptsToU64 (e.ab 0 + 48#64) .full (BitVec.ofNat 64 32)) ⊢
        |==> ptsToUninit (e.ab 0 + 32#64) 24 :=
      Entails.trans (by rw [bv64_add_add, bv64_add_add, bv64_add_add]; sep_perm)
        (forget_dh_sret24_lo32 (e.ab 0 + 32#64) 0#64 dh4Ptr (BitVec.ofNat 64 32))
    have hmerge4832 : (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ⊢
        ptsToUninit (e.ab 0 + 32#64) 4832 := by
      have h := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
      rw [bv64_add_add] at h; exact h
    have hB35_blk : fn.blocks[35]? = pqxdhAccept_l2.blocks[35]? := hMatch 35 (by decide)
    have hB36_blk : fn.blocks[36]? = pqxdhAccept_l2.blocks[36]? := hMatch 36 (by decide)
    have hAbs35 : blockAbsorbsBupd fn 1 35 false = true := by
      unfold blockAbsorbsBupd; rw [hB35_blk]; simp only [blockAbsorbsBupd]; decide +kernel
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU32 (e.ab 0 + 32#64) .full (BitVec.truncate 32 0#64) ∗
        ptsTo (e.ab 0 + 36#64) .full ((leBytes64 0#64).drop 4) ∗
        ptsToU64 (e.ab 0 + 40#64) .full dh4Ptr ∗
        ptsToU64 (e.ab 0 + 48#64) .full (BitVec.ofNat 64 32)) ∗
      (ptsTo dh4Ptr .full dh4 ∗ m.Block dh4Ptr 32 ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
        PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
        ptsToUninit (e.ab 0 + 56#64) 4808 ∗ ptsTo secBuf .full sec128 ∗
        ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono_left _ hforget24) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine Entails.trans (bupd_mono ?_) (wpBlk_elim_bupd e hAbs35)
    have hVecPack : (ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
        ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
        ptsTo secBuf .full sec128 ∗ ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192) ⊢
        RustVecU8CapOwn m.Block (e.ab 0 + 8#64) .full 192 sec128 := by
      rw [hcap192]
      refine Entails.trans ?_ (sepExists_intro _ secBuf)
      refine pure_sepConj_intro_left ⟨hab8_24, by omega, by omega, hsecNe, hsecBnd⟩ ?_
      rw [bv64_add_add, bv64_add_add]
      have h128 : BitVec.ofNat 64 sec128.length = 128#64 := by rw [hsec128Len]
      have hsub : 192 - sec128.length = 64 := by omega
      simp only [show (192 : Nat) ≠ 0 by omega, ↓reduceIte, h128, hsub]
      exact Entails.rfl
    have hAppend := e.hExtCalls (pqxdhMutExt_calls_vecAppend pl F kyberDecaps m
      (e.ab 0 + 8#64) dh4Ptr .full 192 sec128 dh4
      (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
    have hB35_eq : fn.blocks[35]? = some {
        params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64]
        ops := [
          .pure (.allocaAddr 0 8) [],
          .pure (.const .w64 0#64) [],
          .pure (.bin .or .w64) [0, 2],
          .pure (.const .w64 0#64) [],
          .pure (.bin .or .w64) [0, 5],
          .call 8 5 [4, 2, 0],
          .pure (.const .w64 0#64) [],
          .pure (.cmp .eq .w64) [8, 0]
        ]
        term := .condBr 0 37 [12, 11, 10] 36 [12, 11, 10, 9, 8] } :=
      hB35_blk.trans (by decide +kernel)
    have hB36_eq : fn.blocks[36]? = some {
        params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64]
        ops := [
          .pure (.const .w64 0#64) [],
          .pure (.bin .or .w64) [0, 1],
          .pure (.const .w64 0#64) [],
          .pure (.bin .or .w64) [0, 4],
          .pure (.const .w32 1#32) [],
          .pure (.const .w64 1#64) [],
          .call 5 6 [4, 2, 0]
        ]
        term := .br 37 [10, 9, 8] } :=
      hB36_blk.trans (by decide +kernel)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗
      (ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
        ptsTo secBuf .full sec128 ∗ ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192) ∗
      (ptsTo dh4Ptr .full dh4 ∗ m.Block dh4Ptr 32 ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
        PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        ptsToUninit (e.ab 0) 8 ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono_left _ hmerge4832) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hVecPack)) ?_
    refine Entails.trans ?_ (wpBlockTerm_enter_from hB35_eq)
    prog_steps_block
    prog_ext_call! hAppend => r0
    · refine ⟨rfl, rfl, by simp [hdh4Len], by omega, by simpa [hdh4Len] using hdh4Bnd, by omega⟩
    have hcapA : vecAppendCapAfter 192 sec128.length dh4.length = 192 := by
      simp [vecAppendCapAfter, hsec128Len, hdh4Len]
    have hpaA : vecAppendPhysAfter 192 sec128.length dh4.length (pa - mallocPhysCost 32) =
        pa - mallocPhysCost 32 := by
      simp [vecAppendPhysAfter, hsec128Len, hdh4Len]
    have hsaA : vecAppendSlotsAfter 192 sec128.length dh4.length (sa - mallocSlotsCost 32) =
        sa - mallocSlotsCost 32 := by
      simp [vecAppendSlotsAfter, hsec128Len, hdh4Len]
    rw [hcapA, hpaA, hsaA]
    dsimp only [RustVecU8CapOwn]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ secBuf' : BitVec 64,
        ⌜(e.ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ (sec128 ++ dh4).length ≤ 192 ∧
          192 < 2 ^ 63 ∧ secBuf' ≠ 0#64 ∧ secBuf'.toNat + 192 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 192) ∗
        ptsToU64 (e.ab 0 + 8#64 + 8#64) .full secBuf' ∗
        ptsToU64 (e.ab 0 + 8#64 + 16#64) .full (BitVec.ofNat 64 (sec128 ++ dh4).length) ∗
        (if (192 : Nat) = 0 then AtomSep.emp else ptsTo secBuf' .full (sec128 ++ dh4) ∗
          (if Dfrac.full = .full then
            ptsToUninit (secBuf' + BitVec.ofNat 64 (sec128 ++ dh4).length)
              (192 - (sec128 ++ dh4).length) ∗ m.Block secBuf' 192
          else AtomSep.emp))) ∗
      (ptsTo dh4Ptr .full dh4 ∗ m.Block dh4Ptr 32 ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
        PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        ptsToUninit (e.ab 0) 8 ∗ ptsToUninit (e.ab 0 + 32#64) 4832 ∗ Frame)) ?_
    refine sepExists_elim_left fun secBuf' => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜(e.ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ (sec128 ++ dh4).length ≤ 192 ∧
        192 < 2 ^ 63 ∧ secBuf' ≠ 0#64 ∧ secBuf'.toNat + 192 ≤ 2 ^ 64⌝ ∗
      (ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 192) ∗
        ptsToU64 (e.ab 0 + 8#64 + 8#64) .full secBuf' ∗
        ptsToU64 (e.ab 0 + 8#64 + 16#64) .full (BitVec.ofNat 64 (sec128 ++ dh4).length) ∗
        (if (192 : Nat) = 0 then AtomSep.emp else ptsTo secBuf' .full (sec128 ++ dh4) ∗
          (if Dfrac.full = .full then
            ptsToUninit (secBuf' + BitVec.ofNat 64 (sec128 ++ dh4).length)
              (192 - (sec128 ++ dh4).length) ∗ m.Block secBuf' 192
          else AtomSep.emp)) ∗
        ptsTo dh4Ptr .full dh4 ∗ m.Block dh4Ptr 32 ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
        PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        ptsToUninit (e.ab 0) 8 ∗ ptsToUninit (e.ab 0 + 32#64) 4832 ∗ Frame)) ?_
    apply pure_sepConj_elim_left; intro ⟨_, _, _, hsecNe', hsecBnd'⟩
    prog_steps_block
    have hforgetDh4 : ptsTo dh4Ptr .full dh4 ⊢ |==> ptsToUninit dh4Ptr 32 :=
      forget_ptsTo dh4Ptr dh4 32 hdh4Len
    have hAbs36 : blockAbsorbsBupd fn 1 36 false = true := by
      unfold blockAbsorbsBupd; rw [hB36_blk]; simp only [blockAbsorbsBupd]; decide +kernel
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo dh4Ptr .full dh4 ∗
      (ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 192) ∗
        ptsToU64 (e.ab 0 + 8#64 + 8#64) .full secBuf' ∗
        ptsToU64 (e.ab 0 + 8#64 + 16#64) .full (BitVec.ofNat 64 (sec128 ++ dh4).length) ∗
        (if (192 : Nat) = 0 then AtomSep.emp else ptsTo secBuf' .full (sec128 ++ dh4) ∗
          (if Dfrac.full = .full then
            ptsToUninit (secBuf' + BitVec.ofNat 64 (sec128 ++ dh4).length)
              (192 - (sec128 ++ dh4).length) ∗ m.Block secBuf' 192
          else AtomSep.emp)) ∗
        m.Block dh4Ptr 32 ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
        PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        ptsToUninit (e.ab 0) 8 ∗ ptsToUninit (e.ab 0 + 32#64) 4832 ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono_left _ hforgetDh4) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine Entails.trans (bupd_mono ?_) (wpBlk_elim_bupd e hAbs36)
    have hDealloc := e.hExtCalls (pqxdhMutExt_calls_dealloc pl F kyberDecaps m
      dh4Ptr 32 (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
    refine Entails.trans ?_ (wpBlockTerm_enter_from hB36_eq)
    prog_steps_block
    prog_ext_call! hDealloc => _
    prog_steps_block
    refine Entails.trans ?_ (hOk hdh4f secBuf' hsecNe' hsecBnd')
    dsimp only [PqxdhV5MutEnv.stackLive]
    rw [hcap192, bv64_add_add, bv64_add_add]
    have h160 : BitVec.ofNat 64 (sec128 ++ dh4).length = 160#64 := by
      simp [hsec128Len, hdh4Len]
    have hsub160 : 192 - (sec128 ++ dh4).length = 32 := by
      simp [hsec128Len, hdh4Len]
    simp only [show (192 : Nat) ≠ 0 by omega, ↓reduceIte, h160, hsub160]
    sep_perm

/-! ## 5. End-to-End Block-0 to Return Proof (`pqxdh_patch_b0_to_ret`) -/

private theorem pqxdh_patch_b1_to_ret (k : PatchKind)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {acceptRes : Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
    (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (hcap192 : e.secCap = 192)
    (hdecapsLen : ∀ dk ct, dk.length = 3168 → ct.length = 1568 →
      (kyberDecaps dk ct).length = 32)
    (hTermImp : pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik e.ourIk e.ourIdSk e.ourSpkKp
      e.theirIk e.theirEk e.ctBs e.ourOpkKp = true → Kyber1024DecapsTerminates e.kpkSec)
    (hres : acceptRes = pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
      e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp)
    (hcan : publicKeyIsCanonicalPure
      (if k.checkIk then e.theirIk.publicKey else e.theirEk) = true)
    (hro362Bnd : (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64)
    (hExtra362 : e.extra ⊢
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded
        pqxdhInfoBytes)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104) :
    (ptsToUninit (e.ab 0) 4864 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap e.physAvail e.slotsAvail ∗ e.paramsAndCt ∗ e.extra) ⊢
    (e.mc k.l2).wpBlk 1
      [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)] := by
  have hTail := k.tail_match
  have hpa0 := e.hpa0
  have hsa0 := e.hsa0
  dsimp only [pqxdhAcceptPhysNeed] at hpa0
  dsimp only [pqxdhAcceptSlotsNeed] at hsa0
  refine pqxdh_v5_b1_to_b2 e k.l2
    (k.blocksMatchClean_of_ne [1] (by decide) (by decide)) sretBs ?_
  intro secBuf hsecNe hsecBnd
  -- Unpack `RecipientParamsOwn` once so DH1/DH2/DH3/DH4 share the same flat frame.
  dsimp only [PqxdhV5MutEnv.paramsAndCt, RecipientParamsOwn]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ pad6 : List (BitVec 8),
      ⌜e.paramsPtr.toNat + 304 ≤ 2 ^ 64 ∧ pad6.length = 6⌝ ∗
      IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
      KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
      IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
      PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
      KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
      ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
      OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
      ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
      ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ∗
    (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
      ptsTo e.sretPtr .full sretBs ∗
      m.Heap (e.physAvail - mallocPhysCost 192) (e.slotsAvail - mallocSlotsCost 192) ∗
      RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ e.extra)) ?_
  refine sepExists_elim_left fun pad6 => ?_
  dsimp only [IdentityKeyPairAt, KeyPairAt, IdentityKeyAt]
  rw [bv64_add_add]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜e.paramsPtr.toNat + 304 ≤ 2 ^ 64 ∧ pad6.length = 6⌝ ∗
    (⌜e.paramsPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
      (⌜(e.paramsPtr + 0x40#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
        (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗
          PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
          PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
          m.Heap (e.physAvail - mallocPhysCost 192) (e.slotsAvail - mallocSlotsCost 192) ∗
          (PublicKeyAt e.paramsPtr e.dqP e.ourIk.publicKey ∗
            PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
            PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
            PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
            KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
            ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
            OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗
            ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
            ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
            m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
            RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ e.extra))))) ?_
  apply pure_sepConj_elim_left; intro ⟨hpar304, hpad6⟩
  apply pure_sepConj_elim_left; intro hpar64
  apply pure_sepConj_elim_left; intro hspk64
  have hrepack :
      (PublicKeyAt e.paramsPtr e.dqP e.ourIk.publicKey ∗
        PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
        PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
        PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
        KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
        ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
        OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗
        ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
        ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs) ⊢ e.paramsAndCt := by
    dsimp only [PqxdhV5MutEnv.paramsAndCt, RecipientParamsOwn, IdentityKeyPairAt, KeyPairAt,
      IdentityKeyAt]
    rw [bv64_add_add]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad6))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpar304, hpad6⟩
      (sepConj_mono_left _ (pure_sepConj_intro_left hpar64
        (Entails.rfl : _ ⊢ _)))))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left hspk64 (Entails.rfl : _ ⊢ _)))))
    sep_perm
  -- Stage 1: `B2..B5` (DH1)
  refine pqxdh_v5_b2_to_b9 e k.l2
    (k.blocksMatchClean_of_ne [2, 3, 4, 5] (by decide) (by decide)) hcap192 secBuf
    (e.physAvail - mallocPhysCost 192) (e.slotsAvail - mallocSlotsCost 192) _
    hsecBnd (by omega) (by omega) ?_ ?_
  · intro hdh1z w1 w2 hw2
    have heval : acceptRes = .error .invalidKeyAgreement := by
      rw [hres]; unfold pqxdhPatchAcceptEval
      simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdh1z]
    refine Entails.trans (bupd_mono ?_)
      (Entails.trans (bupd_mono (pqxdh_v5_b15_dh_err e sretBs hsretBs secBuf 32#64 w1 w2
        (e.physAvail - mallocPhysCost 192) (e.slotsAvail - mallocSlotsCost 192)
        (by dsimp only [pqxdhAcceptPhysNeed]; omega)
        (by dsimp only [pqxdhAcceptSlotsNeed]; omega) hsecNe hw2 heval))
        (Entails.trans (wpBlk_elim_bupd e blockAbsorbsBupd_clean_15)
          (pqxdh_v5_tail_transfer e (by decide +kernel) hTail)))
    rw [hcap192]
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_right
        (e.stackLive secBuf 32#64 ∗ ptsTo e.sretPtr .full sretBs ∗ ptsToUninit secBuf 192 ∗
          m.Block secBuf 192 ∗
          m.Heap (e.physAvail - mallocPhysCost 192) (e.slotsAvail - mallocSlotsCost 192) ∗
          e.extra) hrepack) (by sep_perm))
  · intro hdh1f
    refine Entails.trans (bupd_mono ?_)
      (wpBlk_elim_bupd e (blockAbsorbsBupd_9_of_clean k))
    have h64 : (List.replicate 32 0xff#8 ++ e.dh1).length = 64 := by simp [PqxdhV5MutEnv.dh1]
    have h64bv : (64#64 : BitVec 64) = BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ e.dh1).length := by
      rw [h64]
    rw [h64bv]
    refine Entails.trans (by sep_perm : _ ⊢
      e.stackLive secBuf (BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ e.dh1).length) ∗
      ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1) ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ e.dh1).length) 128 ∗
      PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
      PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
      m.Heap (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32)
        (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32) ∗
      (PublicKeyAt e.paramsPtr e.dqP e.ourIk.publicKey ∗
        PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
        PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
        ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
        OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗
        ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
        ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
        m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ e.extra)) ?_
    -- Stage 2: `B9..B12` (DH2)
    refine pqxdh_v5_b9_to_b14 e k.l2
      (k.blocksMatchClean_of_ne [9, 10, 11, 12] (by decide) (by decide)) secBuf
      (List.replicate 32 0xff#8 ++ e.dh1)
      (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32)
      (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32) _
      (by omega) (by rw [hcap192]; exact hsecBnd) (by omega) (by omega) ?_ ?_
    · intro hdh2z w1 w2 hw2
      have heval : acceptRes = .error .invalidKeyAgreement := by
        rw [hres]; unfold pqxdhPatchAcceptEval
        simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdh1f, hdh2z]
      refine Entails.trans (bupd_mono ?_)
        (Entails.trans (bupd_mono (pqxdh_v5_b15_dh_err e sretBs hsretBs secBuf
          (BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ e.dh1).length) w1 w2
          (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32)
          (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32)
          (by dsimp only [pqxdhAcceptPhysNeed]; omega)
          (by dsimp only [pqxdhAcceptSlotsNeed]; omega) hsecNe hw2 heval))
          (Entails.trans (wpBlk_elim_bupd e blockAbsorbsBupd_clean_15)
            (pqxdh_v5_tail_transfer e (by decide +kernel) hTail)))
      rw [hcap192]
      exact Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_right
          (e.stackLive secBuf (BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ e.dh1).length) ∗
            ptsTo e.sretPtr .full sretBs ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
            m.Heap (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32)
              (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32) ∗
            e.extra) hrepack) (by sep_perm))
    · intro hdh2f
      refine Entails.trans (bupd_mono ?_)
        (wpBlk_elim_bupd e (blockAbsorbsBupd_14_of_clean k))
      have h96 : (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2).length = 96 := by
        simp [PqxdhV5MutEnv.dh1, PqxdhV5MutEnv.dh2]
      refine Entails.trans (by sep_perm : _ ⊢
        e.stackLive secBuf (BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2).length) ∗
        ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2) ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2).length) 96 ∗
        PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
        OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗
        m.Heap (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32)
          (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32) ∗
        (PublicKeyAt e.paramsPtr e.dqP e.ourIk.publicKey ∗
          PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
          PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
          PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
          KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
          ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
          ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
          ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
          m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
          RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ e.extra)) ?_
      -- Stage 3: `B14, B26..B29` (DH3 + OPK branch)
      refine pqxdh_v5_b14_to_b28 e k.l2
        (k.blocksMatchClean_of_ne [14, 26, 27, 28, 29] (by decide) (by decide)) secBuf
        (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2)
        (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32)
        (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32) _
        (by omega) (by rw [hcap192]; exact hsecBnd) (by omega) (by omega) ?_ ?_ ?_
      · intro hdh3z w1 w2 hw2
        have heval : acceptRes = .error .invalidKeyAgreement := by
          rw [hres]; unfold pqxdhPatchAcceptEval
          simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdh1f, hdh2f, hdh3z]
        refine Entails.trans (bupd_mono ?_)
          (Entails.trans (bupd_mono (pqxdh_v5_b15_dh_err e sretBs hsretBs secBuf
            (BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2).length) w1 w2
            (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32)
            (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32)
            (by dsimp only [pqxdhAcceptPhysNeed]; omega)
            (by dsimp only [pqxdhAcceptSlotsNeed]; omega) hsecNe hw2 heval))
            (Entails.trans (wpBlk_elim_bupd e blockAbsorbsBupd_clean_15)
              (pqxdh_v5_tail_transfer e (by decide +kernel) hTail)))
        rw [hcap192]
        exact Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_right
            (e.stackLive secBuf
                (BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2).length) ∗
              ptsTo e.sretPtr .full sretBs ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
              m.Heap (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32)
                (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32) ∗
              e.extra) hrepack) (by sep_perm))
      · intro hdh3f hnone
        set sec128 := List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2 ++ e.dh3
        have hsec128Len : sec128.length = 128 := by
          simp [sec128, PqxdhV5MutEnv.dh1, PqxdhV5MutEnv.dh2, PqxdhV5MutEnv.dh3]
        have hctEq : acceptRes =
            match e.ctBs with
            | [] => .error .noKeyTypeIdentifier
            | b0 :: ctRest =>
              if b0 != 8#8 then .error (.badKeyType b0)
              else if e.ctBs.length != 1569 then .error (.badKeyLength e.ctBs.length)
              else .ok (pqxdhDeriveKeys F (sec128 ++ kyberDecaps e.kpkSec ctRest)) :=
          hres.trans (ct_eval_eq k hcan hdh1f hdh2f hdh3f (by simp [hnone, sec128]))
        have hOkCt : ∀ ctRest : List (BitVec 8), e.ctBs = 8#8 :: ctRest → ctRest.length = 1568 →
            Kyber1024DecapsTerminates e.kpkSec ∧
            acceptRes = .ok (pqxdhDeriveKeys F (sec128 ++ kyberDecaps e.kpkSec ctRest)) := by
          intro ctRest hct hrest
          refine ⟨hTermImp (preDecapsOk_of_ct k hcan hdh1f hdh2f hdh3f (by simp [hnone]) hct hrest), ?_⟩
          refine hctEq.trans ?_
          generalize e.ctBs = ct at hct ⊢; subst hct; simp [hrest]
        refine Entails.trans ?_
          (Entails.trans (pqxdh_v5_b37_to_ret e hdecapsLen sretBs hsretBs secBuf sec128
            (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
            (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32)
            (Or.inl (by omega))
            (by dsimp only [pqxdhAcceptPhysNeed]; omega)
            (by dsimp only [pqxdhAcceptSlotsNeed]; omega)
            (by omega) (by omega) hsecNe (by rw [hcap192]; exact hsecBnd)
            hro362Bnd hExtra362 (ctErrOk_of_match e hctEq) hOkCt)
            (pqxdh_v5_tail_transfer e (by decide +kernel) hTail))
        rw [hcap192, show (192 - sec128.length : Nat) = 64 by omega, ← hnone]
        exact Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_right
            (e.stackLive secBuf (BitVec.ofNat 64 sec128.length) ∗ ptsTo e.sretPtr .full sretBs ∗
              ptsTo secBuf .full sec128 ∗ ptsToUninit (secBuf + BitVec.ofNat 64 sec128.length) 64 ∗
              m.Block secBuf 192 ∗
              m.Heap (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
                (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32) ∗
              e.extra) hrepack) (by sep_perm))
      · -- Stage 4: `B31..B36` (DH4)
        intro hdh3f opkKp hsome
        set sec128 := List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2 ++ e.dh3
        have hsec128Len : sec128.length = 128 := by
          simp [sec128, PqxdhV5MutEnv.dh1, PqxdhV5MutEnv.dh2, PqxdhV5MutEnv.dh3]
        have h128 : BitVec.ofNat 64 sec128.length = 128#64 := by rw [hsec128Len]
        dsimp only [OptKeyPairAt, KeyPairAt]
        rw [bv64_add_add, bv64_add_add]
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜(e.paramsPtr + 232#64).toNat + 65 ≤ 2 ^ 64⌝ ∗
          (⌜(e.paramsPtr + 233#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
            (e.stackLive secBuf (BitVec.ofNat 64 sec128.length) ∗
              ptsTo secBuf .full sec128 ∗
              ptsToUninit (secBuf + BitVec.ofNat 64 sec128.length) 64 ∗
              m.Block secBuf 192 ∗
              PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
              PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
              PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
              m.Heap (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
                (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32) ∗
              (ptsToU8 (e.paramsPtr + 232#64) e.dqP 1#8 ∗
                PublicKeyAt (e.paramsPtr + 233#64) e.dqP opkKp.publicKey ∗
                PublicKeyAt e.paramsPtr e.dqP e.ourIk.publicKey ∗
                PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
                PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
                PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
                KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
                ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
                ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
                ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
                ptsTo e.sretPtr .full sretBs ∗
                RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ e.extra)))) ?_
        apply pure_sepConj_elim_left; intro hopk65
        apply pure_sepConj_elim_left; intro hopk64
        rw [h128]
        have hrepackAll :
            (PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
              PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
              PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
              ptsToU8 (e.paramsPtr + 232#64) e.dqP 1#8 ∗
              PublicKeyAt (e.paramsPtr + 233#64) e.dqP opkKp.publicKey ∗
              PublicKeyAt e.paramsPtr e.dqP e.ourIk.publicKey ∗
              PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
              PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
              PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
              KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
              ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
              ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
              ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
              RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs) ⊢ e.paramsAndCt := by
          have hrepackOpk :
              (ptsToU8 (e.paramsPtr + 232#64) e.dqP 1#8 ∗
                PublicKeyAt (e.paramsPtr + 233#64) e.dqP opkKp.publicKey ∗
                PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey) ⊢
              OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp := by
            rw [hsome]; dsimp only [OptKeyPairAt, KeyPairAt]
            refine pure_sepConj_intro_left hopk65 ?_
            rw [bv64_add_add, bv64_add_add]
            refine sepConj_mono_right _ (pure_sepConj_intro_left hopk64 ?_); sep_perm
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToU8 (e.paramsPtr + 232#64) e.dqP 1#8 ∗
              PublicKeyAt (e.paramsPtr + 233#64) e.dqP opkKp.publicKey ∗
              PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ hrepackOpk) ?_
          refine Entails.trans (by sep_perm) hrepack
        -- Shared DH4 error and success continuations parameterized by `dh4Pk`.
        let dh4Pk : PublicKey := if k.dh4Ik then e.theirIk.publicKey else e.theirEk
        have hDh4Err :
            ((x25519Ref opkKp.privateKey.bytes dh4Pk.bytes).toList ==
              List.replicate 32 0#8) = true →
            ∀ (w1 w2 : BitVec 64), (BitVec.truncate 32 w2 &&& 255#32) = 3#32 →
            (|==> (e.stackLive secBuf 128#64 ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
              PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
              PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
              PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
              m.Heap (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
                (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32) ∗
              ptsToU8 (e.paramsPtr + 232#64) e.dqP 1#8 ∗
              PublicKeyAt (e.paramsPtr + 233#64) e.dqP opkKp.publicKey ∗
              PublicKeyAt e.paramsPtr e.dqP e.ourIk.publicKey ∗
              PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
              PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
              PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
              KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
              ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
              ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
              ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
              ptsTo e.sretPtr .full sretBs ∗
              RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ e.extra)) ⊢
            (e.mc k.l2).wpBlk 32 [Val.int .w64 e.sretPtr, Val.int .w64 w1, Val.int .w64 w2] := by
          intro hdh4z w1 w2 hw2
          have heval : acceptRes = .error .invalidKeyAgreement := by
            rw [hres]; unfold pqxdhPatchAcceptEval
            simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdh1f, hdh2f, hdh3f,
              hsome]
            dsimp only [dh4Pk] at hdh4z
            simp only [hdh4z, ↓reduceIte]
          refine Entails.trans (bupd_mono ?_)
            (Entails.trans (bupd_mono (pqxdh_v5_b32_dh4_err e sretBs hsretBs secBuf 128#64 w1 w2
              (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
              (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32)
              (by dsimp only [pqxdhAcceptPhysNeed]; omega)
              (by dsimp only [pqxdhAcceptSlotsNeed]; omega) hsecNe hw2 heval))
              (Entails.trans (wpBlk_elim_bupd e blockAbsorbsBupd_clean_32)
                (pqxdh_v5_tail_transfer e (by decide +kernel) hTail)))
          rw [hcap192]
          exact Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono_right
              (e.stackLive secBuf 128#64 ∗ ptsTo e.sretPtr .full sretBs ∗ ptsToUninit secBuf 192 ∗
                m.Block secBuf 192 ∗
                m.Heap (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
                  (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32) ∗
                e.extra) hrepackAll) (by sep_perm))
        have hDh4Ok :
            ((x25519Ref opkKp.privateKey.bytes dh4Pk.bytes).toList ==
              List.replicate 32 0#8) = false →
            ∀ (secBuf' : BitVec 64), secBuf' ≠ 0#64 → secBuf'.toNat + 192 ≤ 2 ^ 64 →
            (e.stackLive secBuf' 160#64 ∗
              ptsTo secBuf' .full
                (sec128 ++ (x25519Ref opkKp.privateKey.bytes dh4Pk.bytes).toList) ∗
              ptsToUninit (secBuf' + 160#64) 32 ∗ m.Block secBuf' 192 ∗
              PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
              PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
              PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
              m.Heap (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
                (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32) ∗
              ptsToU8 (e.paramsPtr + 232#64) e.dqP 1#8 ∗
              PublicKeyAt (e.paramsPtr + 233#64) e.dqP opkKp.publicKey ∗
              PublicKeyAt e.paramsPtr e.dqP e.ourIk.publicKey ∗
              PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
              PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
              PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
              KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
              ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
              ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
              ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
              ptsTo e.sretPtr .full sretBs ∗
              RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ e.extra) ⊢
            (e.mc k.l2).wpBlk 37
              [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)] := by
          intro hdh4f secBuf' hsecNe' hsecBnd'
          set sec160 := sec128 ++ (x25519Ref opkKp.privateKey.bytes dh4Pk.bytes).toList
          have hsec160Len : sec160.length = 160 := by simp [sec160, hsec128Len]
          have hctEq : acceptRes =
              match e.ctBs with
              | [] => .error .noKeyTypeIdentifier
              | b0 :: ctRest =>
                if b0 != 8#8 then .error (.badKeyType b0)
                else if e.ctBs.length != 1569 then .error (.badKeyLength e.ctBs.length)
                else .ok (pqxdhDeriveKeys F (sec160 ++ kyberDecaps e.kpkSec ctRest)) :=
            hres.trans (ct_eval_eq k hcan hdh1f hdh2f hdh3f
              (by rw [hsome]; exact ⟨rfl, hdh4f⟩))
          have hOkCt : ∀ ctRest : List (BitVec 8), e.ctBs = 8#8 :: ctRest → ctRest.length = 1568 →
              Kyber1024DecapsTerminates e.kpkSec ∧
              acceptRes = .ok (pqxdhDeriveKeys F (sec160 ++ kyberDecaps e.kpkSec ctRest)) := by
            intro ctRest hct hrest
            refine ⟨hTermImp (preDecapsOk_of_ct k hcan hdh1f hdh2f hdh3f
              (by rw [hsome]; exact hdh4f) hct hrest), ?_⟩
            refine hctEq.trans ?_
            generalize e.ctBs = ct at hct ⊢; subst hct; simp [hrest]
          refine Entails.trans ?_
            (Entails.trans (pqxdh_v5_b37_to_ret e hdecapsLen sretBs hsretBs secBuf' sec160
              (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
              (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32)
              (Or.inr (by omega))
              (by dsimp only [pqxdhAcceptPhysNeed]; omega)
              (by dsimp only [pqxdhAcceptSlotsNeed]; omega)
              (by omega) (by omega) hsecNe' (by rw [hcap192]; exact hsecBnd')
              hro362Bnd hExtra362 (ctErrOk_of_match e hctEq) hOkCt)
              (pqxdh_v5_tail_transfer e (by decide +kernel) hTail))
          rw [hcap192, show BitVec.ofNat 64 sec160.length = 160#64 by rw [hsec160Len],
            show (192 - sec160.length : Nat) = 32 by omega]
          exact Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono_right
              (e.stackLive secBuf' 160#64 ∗ ptsTo e.sretPtr .full sretBs ∗
                ptsTo secBuf' .full sec160 ∗ ptsToUninit (secBuf' + 160#64) 32 ∗
                m.Block secBuf' 192 ∗
                m.Heap (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
                  (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32) ∗
                e.extra) hrepackAll) (by sep_perm))
        cases k with
        | bug03 =>
          refine Entails.trans (by sep_perm : _ ⊢
            e.stackLive secBuf 128#64 ∗ ptsTo secBuf .full sec128 ∗
            ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗
            PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
            PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
            m.Heap (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
              (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32) ∗ _) ?_
          refine pqxdh_v5_b31_to_b37 e bug03_l2
            (by
              intro b hb
              exact bug03_l2_blocks_ne (by
                rcases (by simpa using hb : b = 31 ∨ b = 35 ∨ b = 36) with rfl | rfl | rfl <;>
                  decide))
            hcap192 opkKp secBuf sec128
            (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
            (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32)
            _ hsec128Len hsecNe hsecBnd (by omega) (by omega) ?_ ?_
          · intro hdh4z w1 w2 hw2
            refine Entails.trans (bupd_mono (by sep_perm)) (hDh4Err hdh4z w1 w2 hw2)
          · intro hdh4f secBuf' hsecNe' hsecBnd'
            refine Entails.trans (by sep_perm) (hDh4Ok hdh4f secBuf' hsecNe' hsecBnd')
        | bug31 =>
          refine Entails.trans (by sep_perm : _ ⊢
            e.stackLive secBuf 128#64 ∗ ptsTo secBuf .full sec128 ∗
            ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗
            PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
            PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
            m.Heap (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
              (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32) ∗ _) ?_
          refine pqxdh_bug31_b31_to_b37 e bug31_l2 bug31_l2_block_31
            (by
              intro b hb
              exact bug31_l2_blocks_ne (by
                rcases (by simpa using hb : b = 35 ∨ b = 36) with rfl | rfl <;> decide))
            hcap192 opkKp secBuf sec128
            (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
            (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32)
            _ hsec128Len hsecNe hsecBnd (by omega) (by omega) ?_ ?_
          · intro hdh4z w1 w2 hw2
            refine Entails.trans (bupd_mono (by sep_perm)) (hDh4Err hdh4z w1 w2 hw2)
          · intro hdh4f secBuf' hsecNe' hsecBnd'
            refine Entails.trans (by sep_perm) (hDh4Ok hdh4f secBuf' hsecNe' hsecBnd')

private theorem pqxdh_patch_b0_to_ret (k : PatchKind)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {acceptRes : Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
    (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (hcap192 : e.secCap = 192)
    (hdecapsLen : ∀ dk ct, dk.length = 3168 → ct.length = 1568 →
      (kyberDecaps dk ct).length = 32)
    (hTermImp : pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik e.ourIk e.ourIdSk e.ourSpkKp
      e.theirIk e.theirEk e.ctBs e.ourOpkKp = true → Kyber1024DecapsTerminates e.kpkSec)
    (hres : acceptRes = pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
      e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp)
    (hro362Bnd : (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64)
    (hExtraEq : e.extra =
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
        (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0)) ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded
        pqxdhInfoBytes)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104) :
    (ptsToUninit (e.ab 0) 4864 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap e.physAvail e.slotsAvail ∗ e.paramsAndCt ∗ e.extra) ⊢
    (e.mc k.l2).wpBlk 0 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr] := by
  have hTail := k.tail_match
  have hExtra362 : e.extra ⊢
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded
        pqxdhInfoBytes := by
    rw [hExtraEq]; sep_cancel
  have hExtra400 : e.extra ⊢
      e.extra ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
        (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0)) := by
    rw [hExtraEq]
    have hd1 := AtomSep.pers_dup (ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes)
    have hd2 := AtomSep.pers_dup (ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
      (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0)))
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq hd1)) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (Entails.of_eq hd2))) ?_
    sep_perm
  have hsplitStack : ptsToUninit (e.ab 0) 4864 ⊢
      ptsToUninit (e.ab 0) 768 ∗ ptsToUninit (e.ab 0 + 768#64) 8 ∗
      ptsToUninit (e.ab 0 + 776#64) 4088 := by
    refine Entails.trans (uninit_split (e.ab 0) 768 4096 (by omega)) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans (uninit_split (e.ab 0 + 768#64) 8 4088 (by omega)) ?_
    rw [bv64_add_add]; exact Entails.rfl
  dsimp only [PqxdhV5MutEnv.paramsAndCt, RecipientParamsOwn, IdentityKeyAt]
  refine Entails.trans (sepConj_mono_left _ hsplitStack) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ pad6 : List (BitVec 8),
      ⌜e.paramsPtr.toNat + 304 ≤ 2 ^ 64 ∧ pad6.length = 6⌝ ∗
      IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
      KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
      PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ∗
      PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
      KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
      ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
      OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
      ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
      ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ∗
    (ptsToUninit (e.ab 0) 768 ∗ ptsToUninit (e.ab 0 + 768#64) 8 ∗
      ptsToUninit (e.ab 0 + 776#64) 4088 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap e.physAvail e.slotsAvail ∗
      RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ e.extra)) ?_
  refine sepExists_elim_left fun pad6 => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜e.paramsPtr.toNat + 304 ≤ 2 ^ 64 ∧ pad6.length = 6⌝ ∗
    (ptsToUninit (e.ab 0) 768 ∗ ptsToUninit (e.ab 0 + 768#64) 8 ∗
      ptsToUninit (e.ab 0 + 776#64) 4088 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap e.physAvail e.slotsAvail ∗
      IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
      KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
      PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ∗
      PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
      KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
      ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
      OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
      ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
      ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
      RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ e.extra)) ?_
  apply pure_sepConj_elim_left; intro ⟨hpar304, hpad6⟩
  have hrepack :
      (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
        KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
        PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ∗
        PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
        KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
        ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
        OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
        ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
        ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs) ⊢ e.paramsAndCt := by
    dsimp only [PqxdhV5MutEnv.paramsAndCt, RecipientParamsOwn, IdentityKeyAt]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad6))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpar304, hpad6⟩
      (Entails.rfl : _ ⊢ _)))
    sep_perm
  have hPostBranch : ∀ (can : Bool),
      can = publicKeyIsCanonicalPure (if k.checkIk then e.theirIk.publicKey else e.theirEk) →
      (ptsToUninit (e.ab 0) 768 ∗ ptsTo (e.ab 0 + 768#64) .full (leBytes64 0#64) ∗
        ptsToUninit (e.ab 0 + 776#64) 4088 ∗ ptsTo e.sretPtr .full sretBs ∗
        m.Heap e.physAvail e.slotsAvail ∗
        IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
        KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
        PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ∗
        PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
        KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
        ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
        OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
        ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
        ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ e.extra) ⊢
      (if (!can) = true then (e.mc k.l2).wpBlk 6 [Val.int .w64 e.sretPtr]
       else (e.mc k.l2).wpBlk 1
         [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)]) := by
    intro can hcanEq
    cases can with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      have heval : acceptRes = .error (.invalidMessage .preKey .decryptionFailed) := by
        rw [hres]; simp only [pqxdhPatchAcceptEval, ← hcanEq, Bool.not_false, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (e.ab 0) 768 ∗ ptsTo (e.ab 0 + 768#64) .full (leBytes64 0#64) ∗
          ptsToUninit (e.ab 0 + 776#64) 4088) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (forget_b0_stack (e.ab 0))) ?_
      refine Entails.trans (bupd_frame_r _ _) ?_
      refine Entails.trans (bupd_mono ?_)
        (Entails.trans (wpBlk_elim_bupd e blockAbsorbsBupd_clean_6)
          (pqxdh_v5_tail_transfer e (by decide +kernel) hTail))
      refine Entails.trans ?_ (pqxdh_v5_b6_not_canon e sretBs hsretBs heval)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (e.ab 0) 4864 ∗ ptsTo e.sretPtr .full sretBs ∗
          m.Heap e.physAvail e.slotsAvail) ∗ e.extra ∗ _) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hExtra400)) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hrepack)) ?_
      sep_perm
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (e.ab 0) 768 ∗ ptsTo (e.ab 0 + 768#64) .full (leBytes64 0#64) ∗
          ptsToUninit (e.ab 0 + 776#64) 4088) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (forget_b0_stack (e.ab 0))) ?_
      refine Entails.trans (bupd_frame_r _ _) ?_
      refine Entails.trans (bupd_mono ?_)
        (wpBlk_elim_bupd e (blockAbsorbsBupd_1_of_clean k))
      refine Entails.trans ?_
        (pqxdh_patch_b1_to_ret k e hcap192 hdecapsLen hTermImp hres
          hcanEq.symm hro362Bnd hExtra362 sretBs hsretBs)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (e.ab 0) 4864 ∗ ptsTo e.sretPtr .full sretBs ∗
          m.Heap e.physAvail e.slotsAvail ∗ e.extra) ∗ _) ?_
      refine Entails.trans (sepConj_mono_right _ hrepack) ?_; sep_perm
  have hB0_clean : bug31_l2.blocks[0]? = some {
      params := [.int .w64, .int .w64]
      ops := [
        .pure (.allocaAddr 0 4864) [],
        .pure (.allocaAddr 0 768) [],
        .pure (.const .w64 0#64) [],
        .store .w64 1 0,
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 4],
        .pure (.const .w64 0xa0#64) [],
        .pure (.bin .add .w64) [6, 0],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 9],
        .call 0 1 [2],
        .pure (.const .w64 1#64) [],
        .pure (.bin .and .w64) [1, 0],
        .pure (.const .w64 0#64) [],
        .pure (.cmp .eq .w64) [1, 0]
      ]
      term := .condBr 0 6 [5] 1 [5, 9, 13] } :=
    (bug31_l2_blocks_ne (by decide)).trans (by decide +kernel)
  cases k with
  | bug03 =>
    have hpkBnd : (e.paramsPtr + 0x80#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
    have hCanon := e.hExtCalls (pqxdhMutExt_calls_isCanon pl F kyberDecaps m
      (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey)
    refine Entails.trans ?_ (wpBlockTerm_enter_from bug03_l2_block_0)
    prog_steps_block
    prog_ext_call! hCanon => rv
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hrv
    prog_steps_block
    rw [bv64_and1_of_trunc32 rv (publicKeyIsCanonicalPure e.theirIk.publicKey) hrv]
    exact Entails.trans (by sep_perm) (hPostBranch _ rfl)
  | bug31 =>
    have hpkBnd : (e.paramsPtr + 0xa0#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
    have hCanon := e.hExtCalls (pqxdhMutExt_calls_isCanon pl F kyberDecaps m
      (e.paramsPtr + 0xa0#64) e.dqP e.theirEk)
    refine Entails.trans ?_ (wpBlockTerm_enter_from hB0_clean)
    prog_steps_block
    prog_ext_call! hCanon => rv
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hrv
    prog_steps_block
    rw [bv64_and1_of_trunc32 rv (publicKeyIsCanonicalPure e.theirEk) hrv]
    exact Entails.trans (by sep_perm) (hPostBranch _ rfl)

/-! ## 6. Public Top-Level Theorem (`pqxdh_patch_accept_ok`) -/

public theorem pqxdh_patch_accept_ok (k : PatchKind)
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
    (hdecapsLen : ∀ dk ct, dk.length = 3168 → ct.length = 1568 →
      (kyberDecaps dk ct).length = 32)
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
        (hkdfExpandMultiInfoSpec F (m.Heap pa sa) hkdfP infoCellP infoP okmP dqH dqC dqI
          prk info okmLen))
    (hextract : ∀ outP saltP ikmP dqS dqI salt? ikm pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExtractAtom.id) ctx
        (hkdfExtractSpec F (m.Heap pa sa) outP saltP ikmP dqS dqI salt? ikm))
    (happend : ∀ selfP otherP dq cap bs other pa sa,
      AbiCallOk onExit (pl.atomAddr vecAppendElementsAtom.id) ctx
        (vecAppendElementsSpec m.Heap m.Block selfP otherP dq cap bs other pa sa
          (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)))) :
    AbiCallOk onExit (pl.atomAddr k.atom.id) ctx
      (pqxdhAcceptSpecOf
        (pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik ourIk ourIdSk ourSpkKp
          theirIk theirEk ctBs ourOpkKp)
        (pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps ourIdSk ourSpkKp
          theirIk theirEk kpkSec ctBs ourOpkKp)
        m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hExt := pqxdhMutExt_sound m F kyberDecaps
    halloc hdealloc hnoAlloc hcanon hagree hdecaps hmemcpy hexpand hextract happend
  have hLowerL1 := pqxdhMut_lowerSound_of_check k.atom k.l1 m F kyberDecaps
    (k.l1_cc) hcode hnoVenAll (k.atom_no_tpidr_ok) (k.noJump26) (hNoStxr := k.noStoreExcl)
  have hLowerL2 := abiLowerSoundTermNoTpidrWith_raiseFn hLowerL1
  have hBase : AbiCallOk onExit (pl.atomAddr k.atom.id) ctx
      (pqxdhAcceptSpecOf
        (pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik ourIk ourIdSk ourSpkKp
          theirIk theirEk ctBs ourOpkKp)
        (pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps ourIdSk ourSpkKp
          theirIk theirEk kpkSec ctBs ourOpkKp)
        m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
        (4944 + pqxdhAcceptSubStack m)) := by
    refine pqxdh_v5_lift_accept_ok m (pl.atomAddr k.atom.id) k.l2
      (pqxdhMutExt pl F kyberDecaps m) (pqxdhMutStackOf m) pqxdhAccept_cc
      (FrameChunksAbLayout pqxdhAccept_hints.frameSize pqxdhAccept_hints.chunks)
      (pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik ourIk ourIdSk ourSpkKp
        theirIk theirEk ctBs ourOpkKp)
      (pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps ourIdSk ourSpkKp
        theirIk theirEk kpkSec ctBs ourOpkKp)
      sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail hExt hLowerL2 (k.l2_allocas)
      (fun _ hab => ab0_mod16_of_pqxdh_layout hab) rfl rfl ?_
    intro sretBs ab hsretBs habBnd habMod16 hsretAl hsret104 hTermImp hpa0 hsa0 retPost
    refine Entails.trans (sepConj_mono_left _ (intro_ro_invalidBaseKey_atoms hro400 hro4d0)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id).toNat + 28 ≤ 2 ^ 64 ∧
        (pl.atomAddr cst16_off4d0Atom.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
      (ctx ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
          lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
        ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
          (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0)) ∗
        ptsToUninit (ab 0) 4864 ∗ ptsTo sretPtr .full sretBs ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ m.Heap physAvail slotsAvail)) ?_
    apply pure_sepConj_elim_left; intro ⟨_, _⟩
    refine Entails.trans (sepConj_mono_left _ (intro_ro_pqxdhInfo_atom hro362)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64⌝ ∗
      (ctx ∗
        (ptsToUninit (ab 0) 4864 ∗ ptsTo sretPtr .full sretBs ∗
          m.Heap physAvail slotsAvail ∗
          (RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
            ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
            RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs) ∗
          (ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
              lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
            ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
              (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0)) ∗
            ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded
              pqxdhInfoBytes)))) ?_
    apply pure_sepConj_elim_left; intro hro362Bnd
    let extra : SepProp :=
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
        (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0)) ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded
        pqxdhInfoBytes
    let e : PqxdhV5MutEnv ctx m F kyberDecaps
        (pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps ourIdSk ourSpkKp
          theirIk theirEk kpkSec ctBs ourOpkKp) := {
      ext := pqxdhMutExt pl F kyberDecaps m
      ab := ab
      sretPtr := sretPtr
      paramsPtr := paramsPtr
      ctBoxPtr := ctBoxPtr
      dqP := dqP
      dqCt := dqCt
      ourIk := ourIk
      ourIdSk := ourIdSk
      ourSpkKp := ourSpkKp
      theirIk := theirIk
      theirEk := theirEk
      kpkPub := kpkPub
      kpkSec := kpkSec
      ctBs := ctBs
      ourOpkKp := ourOpkKp
      selfSess := selfSess
      physAvail := physAvail
      slotsAvail := slotsAvail
      secCap := 192
      hsecCap := Or.inl rfl
      retPost := retPost
      extra := extra
      hSymAddr := rfl
      hExtCalls := fun h => h
      hab_bnd := habBnd
      hab_mod16 := habMod16
      hsretAl := hsretAl
      hsret104 := hsret104
      hpa0 := hpa0
      hsa0 := hsa0
      hErrPost := fun err pa sa herr hpa hsa => by
        dsimp only [retPost, matchGprList]
        refine Entails.trans ?_ (sepExists_intro _ pa)
        refine Entails.trans ?_ (sepExists_intro _ sa)
        refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
        rw [herr]; sep_cancel
      hOkPost := fun sec pa sa hok hpa hsa => by
        dsimp only [retPost, matchGprList]
        refine Entails.trans ?_ (sepExists_intro _ pa)
        refine Entails.trans ?_ (sepExists_intro _ sa)
        refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
        rw [hok]; sep_perm
    }
    have hEntry : wpFnTerm
        (progArch arm64V4Arch .erased MidProg.empty e.ext { tlsBase := 0#64 }
          (fun o _ => onExit o))
        .erased e.ext { tlsBase := 0#64 } k.l2 e.ab
        (e.mc k.l2).post (e.mc k.l2).tailPost (fun o _ => onExit o)
        [Val.int .w64 sretPtr, Val.int .w64 paramsPtr] =
        (e.mc k.l2).wpBlk 0 [Val.int .w64 sretPtr, Val.int .w64 paramsPtr] := by
      unfold wpFnTerm
      rw [k.l2_entry]
      rfl
    rw [hEntry]
    refine Entails.trans (sepConj_elim_right _ _) ?_
    exact pqxdh_patch_b0_to_ret k e rfl hdecapsLen hTermImp rfl hro362Bnd rfl sretBs hsretBs
  -- Widen `(pqxdhAcceptPhysNeed, pqxdhAcceptSlotsNeed, 4944 + pqxdhAcceptSubStack m)` to
  -- `(physNeed, slotsNeed, stackNeed)`.
  rw [AbiCallOk.def_iff] at hBase ⊢
  intro rb cap hsp hcap
  dsimp only [pqxdhAcceptSpecOf] at hBase ⊢
  refine Reaches.mono_pre (by
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    apply pure_sepConj_elim_left; intro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact pure_sepConj_intro_left
      ⟨h1, h2, h3, h4, h5, Nat.le_trans hpNeed h6, Nat.le_trans hsNeed h7⟩ Entails.rfl)
    (Reaches.mono_post ?_ (hBase rb cap hsp (Nat.le_trans hstack hcap)))
  intro pc'
  refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine sepExists_mono fun pa => sepExists_mono fun sa => ?_
  apply pure_sepConj_elim_left; intro ⟨hpa, hsa⟩
  exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

end BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept
