/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakEnc -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoKyberKeccakEngine
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoKyberKeccakEngine

/-!
# Decaps Inline `Keccak-f[1600]` Loops `decK0..decK7` (`KyberSampleKeccakDec`)

Unified `AutoKyberKeccakEngine` proofs for all 8 inline dual-lane NEON `Keccak-f[1600]` loops
in `kyber_decapsulate` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakDec

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakF1600Round keccakF1600
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine (
  KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans
  KeccakKeepX10X11 KeccakKeepX10X11_refl KeccakKeepX10X11_trans
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakEnc (
  encK0VState encK1VState encK2VState encK3VState encK4VState encK5VState encK6VState encK7VState
)

attribute [local irreducible] keccakF1600 keccakF1600Round

private noncomputable def checkSlices (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    let xs' := AtomSep.Process.fastDropBytes (start - pos) xs
    (AtomSep.Process.fastMatchBytes target xs').isSome && checkSlices xs' start rest

private def SlicesMatch (orig : List (BitVec 8)) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (start, target) :: rest =>
    target = (orig.drop start).take target.length ∧ SlicesMatch orig rest

private def slicesSorted (pos : Nat) : List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, _) :: rest => decide (pos ≤ start) && slicesSorted start rest

private theorem checkSlices_sound :
    ∀ (orig : List (BitVec 8)) (pos : Nat) (slices : List (Nat × List (BitVec 8))),
      slicesSorted pos slices = true →
      checkSlices (orig.drop pos) pos slices = true →
      SlicesMatch orig slices
  | _, _, [], _, _ => trivial
  | orig, pos, (start, target) :: rest, hsort, hchk => by
    simp only [slicesSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    simp only [checkSlices, Bool.and_eq_true] at hchk
    have hdrop : AtomSep.Process.fastDropBytes (start - pos) (orig.drop pos) = orig.drop start := by
      rw [AtomSep.Process.fastDropBytes_eq_drop, List.drop_drop, Nat.add_sub_cancel' hsort.1]
    refine ⟨?_, ?_⟩
    · have h1 := hchk.1
      rw [hdrop] at h1
      cases hm : AtomSep.Process.fastMatchBytes target (orig.drop start) with
      | none => simp [hm] at h1
      | some rem =>
        have hs := AtomSep.Process.fastMatchBytes_sound target hm
        rw [hs, List.take_left]
    · exact checkSlices_sound orig start rest hsort.2 (hdrop ▸ hchk.2)

private theorem slice_eq_of_len {orig target : List (BitVec 8)} {start len : Nat}
    (hm : target = (orig.drop start).take target.length) (hl : target.length = len) :
    target = (orig.drop start).take len := hl ▸ hm

local macro "def_decK_atom " nm:ident nmLen:ident nmNorel:ident nmAlign:ident
    idx:num off:num len:num vState:ident encV:ident
    keep:ident kRefl:ident kTrans:ident kBase:ident kBaseR:ident kBaseT:ident : command => `(
  @[expose] def $nm : CodeAtom := subAtom $idx (slice_atom_bytes% kyberDecapsNeonAtom $off $len)
  theorem $nmLen : ($nm).bytes.length = $len := by
    rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
  theorem $nmNorel : ($nm).relocs = [] := rfl
  theorem $nmAlign : Nat.max ($nm).align 4 % 4 = 0 := rfl
  abbrev $vState := $encV
  abbrev $keep := $kBase
  abbrev $kRefl := @$kBaseR
  abbrev $kTrans := @$kBaseT)

def_decK_atom decK0Atom decK0Atom_len decK0Atom_norel decK0Atom_align
  1018 0x41f0 0x318 decK0VState encK0VState decK0Keep decK0Keep_refl decK0Keep_trans
  KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans
def_decK_atom decK1Atom decK1Atom_len decK1Atom_norel decK1Atom_align
  1019 0x45d4 0x2fc decK1VState encK1VState decK1Keep decK1Keep_refl decK1Keep_trans
  KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans
def_decK_atom decK2Atom decK2Atom_len decK2Atom_norel decK2Atom_align
  1020 0x4988 0x318 decK2VState encK2VState decK2Keep decK2Keep_refl decK2Keep_trans
  KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans
def_decK_atom decK3Atom decK3Atom_len decK3Atom_norel decK3Atom_align
  1021 0x4d14 0x344 decK3VState encK3VState decK3Keep decK3Keep_refl decK3Keep_trans
  KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans
def_decK_atom decK4Atom decK4Atom_len decK4Atom_norel decK4Atom_align
  1022 0x5108 0x32c decK4VState encK4VState decK4Keep decK4Keep_refl decK4Keep_trans
  KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans
def_decK_atom decK5Atom decK5Atom_len decK5Atom_norel decK5Atom_align
  1023 0x54cc 0x334 decK5VState encK5VState decK5Keep decK5Keep_refl decK5Keep_trans
  KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans
def_decK_atom decK6Atom decK6Atom_len decK6Atom_norel decK6Atom_align
  1024 0x6378 0x338 decK6VState encK6VState decK6Keep decK6Keep_refl decK6Keep_trans
  KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans
def_decK_atom decK7Atom decK7Atom_len decK7Atom_norel decK7Atom_align
  1025 0x67fc 0x33c decK7VState encK7VState decK7Keep decK7Keep_refl decK7Keep_trans
  KeccakKeepX10X11 KeccakKeepX10X11_refl KeccakKeepX10X11_trans

set_option maxRecDepth 8000 in
private theorem decK_all_slices : SlicesMatch kyberDecapsNeonAtom.bytes
    [(0x41f0, decK0Atom.bytes), (0x45d4, decK1Atom.bytes), (0x4988, decK2Atom.bytes),
     (0x4d14, decK3Atom.bytes), (0x5108, decK4Atom.bytes), (0x54cc, decK5Atom.bytes),
     (0x6378, decK6Atom.bytes), (0x67fc, decK7Atom.bytes)] :=
  checkSlices_sound kyberDecapsNeonAtom.bytes 0 _ (by decide) rfl

theorem decK0Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded decK0Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x41f0)) := by
  rw [show decK0Atom = subAtom 1018 decK0Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x41f0) (len := 0x318)
    kyberDecapsNeonAtom_bytes_len (slice_eq_of_len decK_all_slices.1 decK0Atom_len) (by decide) (by decide) rfl (by decide) (by decide)

theorem decK1Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded decK1Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x45d4)) := by
  rw [show decK1Atom = subAtom 1019 decK1Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x45d4) (len := 0x2fc)
    kyberDecapsNeonAtom_bytes_len (slice_eq_of_len decK_all_slices.2.1 decK1Atom_len) (by decide) (by decide) rfl (by decide) (by decide)

theorem decK2Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded decK2Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x4988)) := by
  rw [show decK2Atom = subAtom 1020 decK2Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x4988) (len := 0x318)
    kyberDecapsNeonAtom_bytes_len (slice_eq_of_len decK_all_slices.2.2.1 decK2Atom_len) (by decide) (by decide) rfl (by decide) (by decide)

theorem decK3Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded decK3Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x4d14)) := by
  rw [show decK3Atom = subAtom 1021 decK3Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x4d14) (len := 0x344)
    kyberDecapsNeonAtom_bytes_len (slice_eq_of_len decK_all_slices.2.2.2.1 decK3Atom_len) (by decide) (by decide) rfl (by decide) (by decide)

theorem decK4Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded decK4Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x5108)) := by
  rw [show decK4Atom = subAtom 1022 decK4Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x5108) (len := 0x32c)
    kyberDecapsNeonAtom_bytes_len (slice_eq_of_len decK_all_slices.2.2.2.2.1 decK4Atom_len) (by decide) (by decide) rfl (by decide) (by decide)

theorem decK5Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded decK5Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x54cc)) := by
  rw [show decK5Atom = subAtom 1023 decK5Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x54cc) (len := 0x334)
    kyberDecapsNeonAtom_bytes_len (slice_eq_of_len decK_all_slices.2.2.2.2.2.1 decK5Atom_len) (by decide) (by decide) rfl (by decide) (by decide)

theorem decK6Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded decK6Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x6378)) := by
  rw [show decK6Atom = subAtom 1024 decK6Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x6378) (len := 0x338)
    kyberDecapsNeonAtom_bytes_len (slice_eq_of_len decK_all_slices.2.2.2.2.2.2.1 decK6Atom_len) (by decide) (by decide) rfl (by decide) (by decide)

theorem decK7Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded decK7Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x67fc)) := by
  rw [show decK7Atom = subAtom 1025 decK7Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x67fc) (len := 0x33c)
    kyberDecapsNeonAtom_bytes_len (slice_eq_of_len decK_all_slices.2.2.2.2.2.2.2.1 decK7Atom_len) (by decide) (by decide) rfl (by decide) (by decide)

@[expose] def decK0Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x6d0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsToUninit (sp + 0x650#64) 16 ∗ ptsToUninit (sp + 0x660#64) 16 ∗ ptsToUninit (sp + 0x670#64) 16 ∗
  ptsToUninit (sp + 0x680#64) 16 ∗ ptsToUninit (sp + 0x6e0#64) 16 ∗ ptsToUninit (sp + 0x6f0#64) 16 ∗
  ptsToUninit (sp + 0x700#64) 16 ∗ ptsToUninit (sp + 0x880#64) 16 ∗ ptsToUninit (sp + 0x9f0#64) 16

@[expose] def decK0ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x650#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ ptsTo (sp + 0x660#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsToUninit (sp + 0x670#64) 16 ∗ ptsToUninit (sp + 0x680#64) 16 ∗ ptsToUninit (sp + 0x6e0#64) 16 ∗
  ptsToUninit (sp + 0x6f0#64) 16 ∗ ptsToUninit (sp + 0x700#64) 16 ∗ ptsToUninit (sp + 0x9f0#64) 16

set_option maxHeartbeats 400000 in
theorem decK0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0xa00 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x19 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : decK0VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK0Keep rb rb' → rb'.x8 = 0xc0#64 →
      decK0VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr decK0Atom.id + 0x318#64)
        (CodeAtomLoaded decK0Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          decK0ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr decK0Atom.id)
      (CodeAtomLoaded decK0Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        decK0Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 decK0Atom decK0Atom_len decK0Atom_norel decK0Atom_align
    decK0Mem decK0ExitMem decK0VState hsp16 0x298 0x314 0x318 9 0 4


@[expose] def decK1Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x7c0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x610#64) 16 ∗ ptsToUninit (sp + 0x630#64) 16 ∗ ptsToUninit (sp + 0x6b0#64) 16 ∗
  ptsToUninit (sp + 0x6c0#64) 16 ∗ ptsToUninit (sp + 0x850#64) 16 ∗ ptsToUninit (sp + 0x990#64) 16 ∗
  ptsToUninit (sp + 0x9f0#64) 16

@[expose] def decK1ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x610#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane s0 s1 9)) ∗ ptsTo (sp + 0x7c0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x630#64) 16 ∗ ptsToUninit (sp + 0x6b0#64) 16 ∗ ptsToUninit (sp + 0x6c0#64) 16 ∗
  ptsToUninit (sp + 0x850#64) 16 ∗ ptsToUninit (sp + 0x990#64) 16 ∗ ptsToUninit (sp + 0x9f0#64) 16

set_option maxHeartbeats 400000 in
theorem decK1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0xa00 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x19 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : decK1VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK1Keep rb rb' → rb'.x8 = 0xc0#64 →
      decK1VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr decK1Atom.id + 0x2fc#64)
        (CodeAtomLoaded decK1Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          decK1ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr decK1Atom.id)
      (CodeAtomLoaded decK1Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        decK1Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 decK1Atom decK1Atom_len decK1Atom_norel decK1Atom_align
    decK1Mem decK1ExitMem decK1VState hsp16 0x2a0 0x2f8 0x2fc 9 0 6


@[expose] def decK2Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x6a0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x550#64) 16 ∗ ptsToUninit (sp + 0x560#64) 16 ∗ ptsToUninit (sp + 0x570#64) 16 ∗
  ptsToUninit (sp + 0x580#64) 16 ∗ ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5f0#64) 16 ∗
  ptsToUninit (sp + 0x600#64) 16 ∗ ptsToUninit (sp + 0x870#64) 16 ∗ ptsToUninit (sp + 0x9b0#64) 16 ∗
  ptsToUninit (sp + 0x9f0#64) 16

@[expose] def decK2ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x550#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ ptsTo (sp + 0x560#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x570#64) .full (leBytes128 (dualLane s0 s1 3)) ∗ ptsTo (sp + 0x6a0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x580#64) 16 ∗ ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5f0#64) 16 ∗
  ptsToUninit (sp + 0x600#64) 16 ∗ ptsToUninit (sp + 0x870#64) 16 ∗ ptsToUninit (sp + 0x9b0#64) 16 ∗
  ptsToUninit (sp + 0x9f0#64) 16

set_option maxHeartbeats 400000 in
theorem decK2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0xa00 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x19 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : decK2VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK2Keep rb rb' → rb'.x8 = 0xc0#64 →
      decK2VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr decK2Atom.id + 0x318#64)
        (CodeAtomLoaded decK2Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          decK2ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr decK2Atom.id)
      (CodeAtomLoaded decK2Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        decK2Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 decK2Atom decK2Atom_len decK2Atom_norel decK2Atom_align
    decK2Mem decK2ExitMem decK2VState hsp16 0x2c4 0x314 0x318 9 0 6


@[expose] def decK3Mem (sp : BitVec 64) (_s0 _s1 : KeccakState) : SepProp :=
  ptsToUninit (sp + 0x720#64) 16 ∗ ptsToUninit (sp + 0x760#64) 16 ∗ ptsToUninit (sp + 0x770#64) 16 ∗
  ptsToUninit (sp + 0x780#64) 16 ∗ ptsToUninit (sp + 0x790#64) 16 ∗ ptsToUninit (sp + 0x7a0#64) 16 ∗
  ptsToUninit (sp + 0x870#64) 16 ∗ ptsToUninit (sp + 0x980#64) 16 ∗ ptsToUninit (sp + 0x9a0#64) 16 ∗
  ptsToUninit (sp + 0x9b0#64) 16 ∗ ptsToUninit (sp + 0x9c0#64) 16 ∗ ptsToUninit (sp + 0x9d0#64) 16 ∗
  ptsToUninit (sp + 0x9e0#64) 16 ∗ ptsToUninit (sp + 0x9f0#64) 16

@[expose] def decK3ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 5)) ∗ ptsTo (sp + 0x770#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x9a0#64) .full (leBytes128 (dualLane s0 s1 3)) ∗ ptsTo (sp + 0x9e0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x9f0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x760#64) 16 ∗ ptsToUninit (sp + 0x780#64) 16 ∗ ptsToUninit (sp + 0x790#64) 16 ∗
  ptsToUninit (sp + 0x7a0#64) 16 ∗ ptsToUninit (sp + 0x870#64) 16 ∗ ptsToUninit (sp + 0x980#64) 16 ∗
  ptsToUninit (sp + 0x9b0#64) 16 ∗ ptsToUninit (sp + 0x9c0#64) 16 ∗ ptsToUninit (sp + 0x9d0#64) 16

set_option maxHeartbeats 400000 in
theorem decK3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0xa00 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x19 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : decK3VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK3Keep rb rb' → rb'.x8 = 0xc0#64 →
      decK3VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr decK3Atom.id + 0x344#64)
        (CodeAtomLoaded decK3Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          decK3ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr decK3Atom.id)
      (CodeAtomLoaded decK3Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        decK3Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 decK3Atom decK3Atom_len decK3Atom_norel decK3Atom_align
    decK3Mem decK3ExitMem decK3VState hsp16 0x2e0 0x340 0x344 9 0 3


@[expose] def decK4Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane s0 s1 3)) ∗ ptsTo (sp + 0x7b0#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane s0 s1 9)) ∗ ptsTo (sp + 0x830#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x540#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 16 ∗ ptsToUninit (sp + 0x5b0#64) 16 ∗
  ptsToUninit (sp + 0x5c0#64) 16 ∗ ptsToUninit (sp + 0x5d0#64) 16 ∗ ptsToUninit (sp + 0x5e0#64) 16 ∗
  ptsToUninit (sp + 0x990#64) 16 ∗ ptsToUninit (sp + 0x9c0#64) 16 ∗ ptsToUninit (sp + 0x9d0#64) 16

@[expose] def decK4ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x540#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x7b0#64) .full (leBytes128 (dualLane s0 s1 8)) ∗ ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x5a0#64) 16 ∗ ptsToUninit (sp + 0x5b0#64) 16 ∗ ptsToUninit (sp + 0x5c0#64) 16 ∗
  ptsToUninit (sp + 0x5d0#64) 16 ∗ ptsToUninit (sp + 0x5e0#64) 16 ∗ ptsToUninit (sp + 0x990#64) 16 ∗
  ptsToUninit (sp + 0x9c0#64) 16 ∗ ptsToUninit (sp + 0x9d0#64) 16

set_option maxHeartbeats 400000 in
theorem decK4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9e0 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x19 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : decK4VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK4Keep rb rb' → rb'.x8 = 0xc0#64 →
      decK4VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr decK4Atom.id + 0x32c#64)
        (CodeAtomLoaded decK4Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          decK4ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr decK4Atom.id)
      (CodeAtomLoaded decK4Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        decK4Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 decK4Atom decK4Atom_len decK4Atom_norel decK4Atom_align
    decK4Mem decK4ExitMem decK4VState hsp16 0x2a4 0x328 0x32c 9 0 1


@[expose] def decK5Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane s0 s1 12)) ∗ ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ ptsTo (sp + 0x920#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane s0 s1 5)) ∗ ptsTo (sp + 0x940#64) .full (leBytes128 (dualLane s0 s1 13)) ∗
  ptsTo (sp + 0x960#64) .full (leBytes128 (dualLane s0 s1 6)) ∗ ptsTo (sp + 0x9d0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x730#64) 16 ∗ ptsToUninit (sp + 0x750#64) 16 ∗ ptsToUninit (sp + 0x7e0#64) 16 ∗
  ptsToUninit (sp + 0x800#64) 16 ∗ ptsToUninit (sp + 0x850#64) 16 ∗ ptsToUninit (sp + 0x950#64) 16 ∗
  ptsToUninit (sp + 0x970#64) 16 ∗ ptsToUninit (sp + 0x990#64) 16 ∗ ptsToUninit (sp + 0x9c0#64) 16

abbrev decK5ExitMem := decK5Mem

set_option maxHeartbeats 400000 in
theorem decK5_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9e0 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x19 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : decK5VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK5Keep rb rb' → rb'.x8 = 0xc0#64 →
      decK5VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr decK5Atom.id + 0x334#64)
        (CodeAtomLoaded decK5Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          decK5ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr decK5Atom.id)
      (CodeAtomLoaded decK5Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        decK5Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 decK5Atom decK5Atom_len decK5Atom_norel decK5Atom_align
    decK5Mem decK5Mem decK5VState hsp16 0x290 0x330 0x334 9 0 21


@[expose] def decK6Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsToUninit (sp + 0x880#64) 16 ∗ ptsToUninit (sp + 0x8b0#64) 16 ∗ ptsToUninit (sp + 0x8e0#64) 16 ∗
  ptsToUninit (sp + 0x8f0#64) 16 ∗ ptsToUninit (sp + 0x900#64) 16 ∗ ptsToUninit (sp + 0x910#64) 16 ∗
  ptsToUninit (sp + 0x980#64) 16 ∗ ptsToUninit (sp + 0x9a0#64) 16 ∗ ptsToUninit (sp + 0x9b0#64) 16 ∗
  ptsToUninit (sp + 0x9e0#64) 16 ∗ ptsToUninit (sp + 0x9f0#64) 16

@[expose] def decK6ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 15)) ∗ ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x9e0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ ptsTo (sp + 0x9f0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x880#64) 16 ∗ ptsToUninit (sp + 0x8e0#64) 16 ∗ ptsToUninit (sp + 0x8f0#64) 16 ∗
  ptsToUninit (sp + 0x900#64) 16 ∗ ptsToUninit (sp + 0x910#64) 16 ∗ ptsToUninit (sp + 0x980#64) 16 ∗
  ptsToUninit (sp + 0x9a0#64) 16 ∗ ptsToUninit (sp + 0x9b0#64) 16

set_option maxHeartbeats 400000 in
theorem decK6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0xa00 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x19 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : decK6VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK6Keep rb rb' → rb'.x8 = 0xc0#64 →
      decK6VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr decK6Atom.id + 0x338#64)
        (CodeAtomLoaded decK6Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          decK6ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr decK6Atom.id)
      (CodeAtomLoaded decK6Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        decK6Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 decK6Atom decK6Atom_len decK6Atom_norel decK6Atom_align
    decK6Mem decK6ExitMem decK6VState hsp16 0x2ac 0x334 0x338 9 0 1


@[expose] def decK7Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ ptsTo (sp + 0x8c0#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x8d0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ ptsTo (sp + 0x920#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane s0 s1 5)) ∗ ptsTo (sp + 0x9c0#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x9d0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x880#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16 ∗ ptsToUninit (sp + 0x950#64) 16 ∗
  ptsToUninit (sp + 0x960#64) 16 ∗ ptsToUninit (sp + 0x970#64) 16 ∗ ptsToUninit (sp + 0x990#64) 16

abbrev decK7ExitMem := decK7Mem

set_option maxHeartbeats 400000 in
theorem decK7_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9e0 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x19 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x10 = 0#64) (hv : decK7VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK7Keep rb rb' → rb'.x10 = 0xc0#64 →
      decK7VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr decK7Atom.id + 0x33c#64)
        (CodeAtomLoaded decK7Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          decK7ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr decK7Atom.id)
      (CodeAtomLoaded decK7Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        decK7Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 decK7Atom decK7Atom_len decK7Atom_norel decK7Atom_align
    decK7Mem decK7Mem decK7VState hsp16 0x2e4 0x338 0x33c 11 0 1

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakDec
