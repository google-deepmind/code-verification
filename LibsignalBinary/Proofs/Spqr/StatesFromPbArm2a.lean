/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 2 Part A: Sub-Atoms, Pure Helpers, & PB Relocation (`StatesFromPbArm2a`)

Proves reloc-free sub-atom slices, byte/slice helpers, and pointer-independent PB relocation
(`OptEncHeap`, `OptDecHeap`, `OptUcEkHeap`) for jump-table Arm `2` (`headerSent`) in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU64 ptsToUninit
  sepConj_emp sepConj_comm sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists_intro
  sepExists_elim sepExists_sepConj_left sepExists_sepConj_right pure_intro pure_sepConj_intro_left
  pure_sepConj_elim_left ptsTo_append)
open Carbon.Pure (readSlice readSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolyEncoder PolynomialEncoder
  PolynomialDecoder Error V1State pbToProtoPolyEncoder pbToProtoPolyDecoder)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn
  ProtoPolyEncoderOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn OptUnchunkedEkSentPBOwn
  UnchunkedEkSentPBOwn OptPolyEncoderPBOwn PolynomialEncoderPBOwn OptPolyDecoderPBOwn
  PolynomialDecoderPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps leBytes64_length ptsTo_leBytes64_pair add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed StatesPostGoal)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (polyEncTag64 polyEncTag32 NestedVecHeap
  ProtoPolyEncHeap ProtoPolyDecHeap unpack_protoPolyEncoderOwn
  repack_protoPolyEncoderOwn unpack_protoPolyDecoderOwn repack_protoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (readSlice_adj_append)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt flatMap_leBytes32_len
  statesCodeAtomLoaded_subslice)

/-! ## 1. Reloc-Free Sub-Atom Slices for Arm 2 -/

@[expose] def sub01dcWords : List (BitVec 32) :=
  [0x3cc88380#32, 0x3cc98381#32, 0x3cca8382#32, 0x3d8107e0#32, 0x3cc48380#32, 0x3d810be1#32, 0x3cc58381#32,
   0xf9420ff6#32, 0x3d810fe2#32, 0x3cc78382#32, 0xad1e87e0#32, 0x3cc68380#32, 0xb10006df#32, 0x3cc08381#32,
   0xad1f8be0#32, 0x3cc18380#32, 0x3cc38382#32, 0xad1c83e1#32, 0x3cc28380#32, 0xad1d8be0#32, 0x54005620#32,
   0xb94433e8#32, 0x7107811f#32, 0x540055c0#32, 0xf941cbf4#32, 0xb100069f#32, 0x54000240#32, 0xf941d7e1#32,
   0xb100043f#32, 0x54000140#32, 0xb4000081#32, 0xf941dbe0#32, 0x52800022#32]
@[expose] def sub01dcAtom : CodeAtom :=
  { id := { unit := "_spqr_sub01dc", idx := 0 }, align := 4,
    bytes := sub01dcWords.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
theorem codeAtomLoaded_sub01dc {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded sub01dcAtom (shiftStatesAt pl 0x01dc#64) :=
  statesCodeAtomLoaded_subslice (off := 0x01dc) (nw := 33) (by omega) rfl rfl
    (flatMap_leBytes32_len sub01dcWords) (by decide) (by omega) (by decide)

@[expose] def sub0cf0Words : List (BitVec 32) :=
  [0xf941cbe8#32, 0xb100051f#32, 0x54002240#32, 0xf941d3e9#32, 0xf9007fe8#32, 0xf941d7fa#32, 0xf941dbf4#32,
   0xf941e3f8#32, 0xf941e7f9#32, 0xf125813f#32, 0xf941cfe8#32, 0xf90053e9#32, 0xf90073e8#32, 0x540026a1#32,
   0xb100075f#32, 0x540027e0#32, 0xf941ebe8#32, 0xf941dffb#32, 0xf9007bf4#32, 0xf81f83a8#32, 0xf941efe8#32,
   0xf90067fb#32, 0xf90033e8#32, 0xb4009bfb#32]
@[expose] def sub0cf0Atom : CodeAtom :=
  { id := { unit := "_spqr_sub0cf0", idx := 0 }, align := 4,
    bytes := sub0cf0Words.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
theorem codeAtomLoaded_sub0cf0 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded sub0cf0Atom (shiftStatesAt pl 0x0cf0#64) :=
  statesCodeAtomLoaded_subslice (off := 0x0cf0) (nw := 24) (by omega) rfl rfl
    (flatMap_leBytes32_len sub0cf0Words) (by decide) (by omega) (by decide)

@[expose] def sub21acWords : List (BitVec 32) :=
  [0xf94067e1#32, 0xb100043f#32, 0x540006c0#32, 0xd360ff49#32, 0xd370ff48#32, 0x911403ea#32, 0x391423f7#32,
   0xf85f83b7#32, 0xf9406be0#32, 0x7800d149#32, 0xf94073e9#32, 0x911403f4#32, 0x39143fe8#32, 0xf941f3e8#32,
   0xb800915a#32, 0xf9407ffa#32, 0xf9029fe9#32, 0xf94053e9#32, 0xb100051f#32, 0xf90283e1#32, 0xf9028be1#32,
   0xf9028ff7#32, 0xf90293e0#32, 0xf90297f7#32, 0xf9029bfa#32, 0xf902a3e9#32, 0xf902a7fb#32, 0x540003e0#32,
   0x3cc78380#32, 0xf9038be8#32, 0x911c43f9#32, 0x394fa3e8#32, 0xf9404789#32, 0x911dc3e0#32, 0x3d81cfe0#32,
   0x3cc61380#32, 0x911c43e1#32, 0x391c63e8#32, 0xf9403b88#32, 0x911dc3f8#32, 0xf903a3e9#32, 0x3c809320#32,
   0xf90397e8#32]
@[expose] def sub21acAtom : CodeAtom :=
  { id := { unit := "_spqr_sub21ac", idx := 0 }, align := 4,
    bytes := sub21acWords.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
theorem codeAtomLoaded_sub21ac {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded sub21acAtom (shiftStatesAt pl 0x21ac#64) :=
  statesCodeAtomLoaded_subslice (off := 0x21ac) (nw := 43) (by omega) rfl rfl
    (flatMap_leBytes32_len sub21acWords) (by decide) (by omega) (by decide)

@[expose] def sub230cWords : List (BitVec 32) :=
  [0xf94037e8#32, 0x3dc043e0#32, 0xb10006df#32, 0x391623fc#32, 0xf902c3e8#32, 0x910043e8#32, 0xf84ff108#32,
   0x3c889280#32, 0xf902cfe8#32, 0x54003cc0#32, 0x395083e8#32, 0x910d83f7#32, 0xf9421fe9#32, 0x3ccc12e0#32,
   0x911dc3e0#32, 0x911d23e1#32, 0x391d43e8#32, 0xf9421be8#32, 0xf903a7f6#32, 0x911dc3f6#32, 0x3c841320#32,
   0xf903b3e8#32, 0xf903b7e9#32]
@[expose] def sub230cAtom : CodeAtom :=
  { id := { unit := "_spqr_sub230c", idx := 0 }, align := 4,
    bytes := sub230cWords.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
theorem codeAtomLoaded_sub230c {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded sub230cAtom (shiftStatesAt pl 0x230c#64) :=
  statesCodeAtomLoaded_subslice (off := 0x230c) (nw := 23) (by omega) rfl rfl
    (flatMap_leBytes32_len sub230cWords) (by decide) (by omega) (by decide)

@[expose] def sub236cWords : List (BitVec 32) :=
  [0xf943bbe9#32, 0xb100053f#32, 0x54004120#32, 0xf943bfe8#32, 0xf943cfea#32, 0xaa1c03f4#32, 0x3cc91320#32,
   0x3cc78321#32, 0x910943f9#32, 0xf9006fe8#32, 0xf943dbe8#32, 0x910403e0#32, 0xf90057ea#32, 0x395e83ea#32,
   0x910122c1#32, 0xf943c3fc#32, 0x52802902#32, 0x3d8007e1#32, 0xb90097ea#32, 0xaa0903f8#32, 0x3d8097e0#32,
   0xf800f328#32]
@[expose] def sub236cAtom : CodeAtom :=
  { id := { unit := "_spqr_sub236c", idx := 0 }, align := 4,
    bytes := sub236cWords.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
theorem codeAtomLoaded_sub236c {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded sub236cAtom (shiftStatesAt pl 0x236c#64) :=
  statesCodeAtomLoaded_subslice (off := 0x236c) (nw := 22) (by omega) rfl rfl
    (flatMap_leBytes32_len sub236cWords) (by decide) (by omega) (by decide)

@[expose] def ok23c8Words : List (BitVec 32) :=
  [0xf94287e8#32, 0x911403f2#32, 0x3cc892a0#32, 0x7848d24a#32, 0xb8489249#32, 0xaa1c03f1#32, 0xf9007be8#32,
   0x39563fe8#32, 0xaa1803ee#32, 0xf84f124b#32, 0x3dc1b7e1#32, 0xd378dd29#32, 0x2a084148#32, 0xf942ffea#32,
   0x3d80dbe0#32, 0x3dc1bbe0#32, 0x3dc1b3e2#32, 0x3dc19fe5#32, 0xf80272ea#32, 0xaa08a128#32, 0x39577fea#32,
   0xf901c3eb#32, 0x784dd24b#32, 0xf9430fe9#32, 0xad1903e1#32, 0x3dc1bfe1#32, 0x3dc1abe0#32, 0x2a0a416a#32,
   0xb84d924b#32, 0xf800f2e9#32, 0x3d80d3e1#32, 0x3dc1afe1#32, 0x3dc1a7e3#32, 0xaa0a817c#32, 0xaa14010b#32,
   0x52800094#32, 0xaa0b03e9#32, 0xad1787e0#32, 0x3dc197e0#32, 0x3dc19be1#32, 0xf94383ea#32, 0x395823eb#32,
   0x3d80c7e2#32, 0x3dc193e2#32, 0xf85f83a8#32, 0xad1507e0#32, 0x3dc1a3e0#32, 0x3dc18be1#32, 0xb900bfeb#32,
   0x3dc007e4#32, 0xf942cbec#32, 0xf901abea#32, 0xf942cffe#32, 0xf942d3f0#32, 0xad1603e5#32, 0x3dc18fe0#32,
   0xf942d7e7#32, 0xf94303e4#32, 0xf942dbed#32, 0xf942dfef#32, 0xf942e3e1#32, 0xf942e7e0#32, 0xf942ebe3#32,
   0x395763e6#32, 0x3d80bbe3#32, 0x3dc17be3#32, 0x3957c3f5#32, 0xf94387e5#32, 0xf94073f6#32, 0xf94037f2#32,
   0xf94053e2#32, 0xad1383e1#32, 0xf90063e8#32, 0xa94cabeb#32, 0x3d80a7e2#32, 0xaa0b03f8#32, 0x14000076#32]
@[expose] def ok23c8Atom : CodeAtom :=
  { id := { unit := "_spqr_ok23c8", idx := 0 }, align := 4,
    bytes := ok23c8Words.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
theorem codeAtomLoaded_ok23c8 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded ok23c8Atom (shiftStatesAt pl 0x23c8#64) :=
  statesCodeAtomLoaded_subslice (off := 0x23c8) (nw := 77) (by omega) rfl rfl
    (flatMap_leBytes32_len ok23c8Words) (by decide) (by omega) (by decide)

/-! ## 2. Pure Byte Helpers & Pointer-Independent PB Relocation (`OptEncHeap`, `OptDecHeap`, `OptUcEkHeap`) -/

theorem merge_pts_off {base : BitVec 64} {o1 o2 n1 n2 : Nat} (b1 b2 : List (BitVec 8))
    (hb1 : b1.length = n1) (hb2 : b2.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full b2) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ptsTo_append (by omega), hb1, ha]

theorem polyEncTag64_ne_two (enc : PolyEncoder) : (polyEncTag64 enc != 2#64) = true := by
  unfold polyEncTag64; cases enc.s <;> rfl

theorem polyEncTag64_trunc32 (enc : PolyEncoder) :
    (polyEncTag64 enc).truncate 32 = polyEncTag32 enc := by
  unfold polyEncTag64 polyEncTag32; cases enc.s <;> rfl

theorem byte_getD_readSlice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [(readSlice bs off 1).getD 0 0#8] = readSlice bs off 1 := by
  have hl : (readSlice bs off 1).length = 1 := readSlice_length h
  rcases hr : readSlice bs off 1 with _ | ⟨b0, _ | _⟩ <;> simp [hr] at hl ⊢

theorem bfi_8_56_trunc8 (w23 w26 : BitVec 64) :
    (w23 &&& 0xff#64 ||| ((w26 &&& 0x00ffffffffffffff#64) <<< 8)).truncate 8 = w23.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hff : (0xff#8 : BitVec 8).getLsbD i = true := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  simp [BitVec.truncate, hi, hff]

theorem csPres_gpr {rb1 rb2 : MachineRegs} (h : CalleeSavedPreserved rb1 rb2) :
    rb2.x19 = rb1.x19 ∧ rb2.x20 = rb1.x20 ∧ rb2.x21 = rb1.x21 ∧ rb2.x22 = rb1.x22 ∧
      rb2.x23 = rb1.x23 ∧ rb2.x24 = rb1.x24 ∧ rb2.x25 = rb1.x25 ∧ rb2.x26 = rb1.x26 ∧
      rb2.x27 = rb1.x27 ∧ rb2.x28 = rb1.x28 ∧ rb2.x29 = rb1.x29 ∧ rb2.sp = rb1.sp := by
  cases rb1; cases rb2
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem src48_slices_eq (src48 : List (BitVec 8)) (h : src48.length = 48) :
    [(readSlice src48 0 1).getD 0 0#8] ++ ((readSlice src48 1 16).take 15 ++ readSlice src48 16 8) ++
      readSlice src48 24 16 ++ readSlice src48 40 8 = src48 := by
  have ht15 : (readSlice src48 1 16).take 15 = readSlice src48 1 15 := by
    unfold readSlice; simp [List.take_take]
  rw [byte_getD_readSlice1 src48 0 (by omega), ht15,
    readSlice_adj_append src48 1 15 8 (by omega), readSlice_adj_append src48 0 1 23 (by omega),
    readSlice_adj_append src48 0 24 16 (by omega), readSlice_adj_append src48 0 40 8 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h)]

theorem src32_slices_eq (src32 : List (BitVec 8)) (h : src32.length = 32) :
    [(readSlice src32 0 1).getD 0 0#8] ++ ((readSlice src32 1 16).take 15 ++ readSlice src32 16 8) ++
      readSlice src32 24 8 = src32 := by
  have ht15 : (readSlice src32 1 16).take 15 = readSlice src32 1 15 := by
    unfold readSlice; simp [List.take_take]
  rw [byte_getD_readSlice1 src32 0 (by omega), ht15,
    readSlice_adj_append src32 1 15 8 (by omega), readSlice_adj_append src32 0 1 23 (by omega),
    readSlice_adj_append src32 0 24 8 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h)]

@[expose] def OptEncHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialEncoder) (wEnc0 : BitVec 64) (src48 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜wEnc0 = vecNoneNicheWord⌝
  | some epb => ∃ₛ cap0 : Nat,
      ⌜cap0 < 2 ^ 63 ∧ wEnc0 = BitVec.ofNat 64 cap0⌝ ∗
      ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 (src48.take 44)

theorem unpack_optPolyEncPB (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option PolynomialEncoder) :
    OptPolyEncoderPBOwn block ptr .full opt ⊢
      ∃ₛ wEnc0 : BitVec 64, ∃ₛ src48 : List (BitVec 8),
        ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ src48.length = 48⌝ ∗
        ptsToU64 ptr .full wEnc0 ∗ ptsTo (ptr + 8#64) .full src48 ∗
        OptEncHeap block opt wEnc0 src48 := by
  cases opt with
  | none =>
    dsimp only [OptPolyEncoderPBOwn, OptEncHeap]
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro ⟨hbnd, htail⟩
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    have hp : emp ⊢ (⌜vecNoneNicheWord = vecNoneNicheWord⌝ : SepProp) := pure_intro rfl
    refine pure_sepConj_intro_left ⟨hbnd, htail⟩ ?_
    sep_rw [← sepConj_emp (ptsTo (ptr + 8#64) .full tail)]
    sep_rw [hp]; sep_perm
  | some epb =>
    dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, OptEncHeap]
    refine Entails.trans (unpack_protoPolyEncoderOwn block ptr (pbToProtoPolyEncoder epb)) ?_
    apply sepExists_elim; intro cap0; apply sepExists_elim; intro mid44; apply sepExists_elim; intro pad4
    apply pure_sepConj_elim_left; intro ⟨hbnd, hc0, hmid, hpad⟩
    have hm : ptsTo (ptr + 8#64) .full (mid44 ++ pad4) =
        (ptsTo (ptr + 8#64) .full mid44 ∗ ptsTo (ptr + 0x34#64) .full pad4) := by
      rw [ptsTo_append (by simp [hmid, hpad]), hmid,
        show (ptr + 8#64) + BitVec.ofNat 64 44 = ptr + 0x34#64 by rw [BitVec.add_assoc]; rfl]
    have htake : (mid44 ++ pad4).take 44 = mid44 := by
      rw [List.take_append_of_le_length (Nat.le_of_eq hmid.symm), List.take_of_length_le (Nat.le_of_eq hmid)]
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap0))
    refine Entails.trans ?_ (sepExists_intro _ (mid44 ++ pad4))
    rw [htake, hm]; refine pure_sepConj_intro_left ⟨hbnd, by simp [hmid, hpad]⟩ ?_
    refine Entails.trans (show _ ⊢ ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗
      (ptsTo (ptr + 8#64) .full mid44 ∗ ptsTo (ptr + 0x34#64) .full pad4) ∗
      ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 mid44 by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ cap0)
    exact pure_sepConj_intro_left ⟨hc0, rfl⟩ Entails.rfl

theorem repack_optPolyEnc_some (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (epb : PolynomialEncoder) (wEnc0 : BitVec 64) (src48 : List (BitVec 8))
    (hdst : dst.toNat + 0x38 ≤ 2 ^ 64) (h48 : src48.length = 48) :
    (ptsToU64 dst .full wEnc0 ∗ ptsTo (dst + 8#64) .full src48 ∗
      OptEncHeap block (some epb) wEnc0 src48) ⊢
      ProtoPolyEncoderOwn block dst .full (pbToProtoPolyEncoder epb) := by
  dsimp only [OptEncHeap]; conv_lhs => simp only [pure_sepConj_eq_exists, sepExists_sepConj_right]
  apply sepExists_elim; intro cap0; apply sepExists_elim; intro ⟨_, hw⟩; subst hw
  have hsp : src48 = src48.take 44 ++ src48.drop 44 := (List.take_append_drop 44 src48).symm
  have ht44 : (src48.take 44).length = 44 := by simp [List.length_take, h48]
  have hd4 : (src48.drop 44).length = 4 := by simp [List.length_drop, h48]
  conv in ptsTo (dst + 8#64) .full src48 => rw [hsp]
  rw [ptsTo_append (by simp [ht44, hd4]), ht44,
    show (dst + 8#64) + BitVec.ofNat 64 44 = dst + 0x34#64 by rw [BitVec.add_assoc]; rfl]
  refine Entails.trans (show _ ⊢ ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗
    ptsTo (dst + 8#64) .full (src48.take 44) ∗ ptsTo (dst + 0x34#64) .full (src48.drop 44) ∗
    ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 (src48.take 44) by sep_perm) ?_
  exact repack_protoPolyEncoderOwn block dst (pbToProtoPolyEncoder epb) cap0
    (src48.take 44) (src48.drop 44) hdst hd4

@[expose] def OptDecHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialDecoder) (w22 : BitVec 64) (src32 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜w22 = vecNoneNicheWord⌝
  | some dpb => ∃ₛ cap0 : Nat,
      ⌜cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0⌝ ∗
      ProtoPolyDecHeap block (pbToProtoPolyDecoder dpb) cap0 (src32.take 25)

theorem unpack_optPolyDecPB (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option PolynomialDecoder) :
    OptPolyDecoderPBOwn block ptr .full opt ⊢
      ∃ₛ w22 : BitVec 64, ∃ₛ src32 : List (BitVec 8),
        ⌜ptr.toNat + 0x28 ≤ 2 ^ 64 ∧ src32.length = 32⌝ ∗
        ptsToU64 ptr .full w22 ∗ ptsTo (ptr + 8#64) .full src32 ∗
        OptDecHeap block opt w22 src32 := by
  cases opt with
  | none =>
    dsimp only [OptPolyDecoderPBOwn, OptDecHeap]
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro ⟨hbnd, htail⟩
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    have hp : emp ⊢ (⌜vecNoneNicheWord = vecNoneNicheWord⌝ : SepProp) := pure_intro rfl
    refine pure_sepConj_intro_left ⟨hbnd, htail⟩ ?_
    sep_rw [← sepConj_emp (ptsTo (ptr + 8#64) .full tail)]
    sep_rw [hp]; sep_perm
  | some dpb =>
    dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, OptDecHeap]
    refine Entails.trans (unpack_protoPolyDecoderOwn block ptr (pbToProtoPolyDecoder dpb)) ?_
    apply sepExists_elim; intro cap0; apply sepExists_elim; intro mid25; apply sepExists_elim; intro pad7
    apply pure_sepConj_elim_left; intro ⟨hbnd, hc0, hmid, hpad⟩
    have hm : ptsTo (ptr + 8#64) .full (mid25 ++ pad7) =
        (ptsTo (ptr + 8#64) .full mid25 ∗ ptsTo (ptr + 0x21#64) .full pad7) := by
      rw [ptsTo_append (by simp [hmid, hpad]), hmid,
        show (ptr + 8#64) + BitVec.ofNat 64 25 = ptr + 0x21#64 by rw [BitVec.add_assoc]; rfl]
    have htake : (mid25 ++ pad7).take 25 = mid25 := by
      rw [List.take_append_of_le_length (Nat.le_of_eq hmid.symm), List.take_of_length_le (Nat.le_of_eq hmid)]
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap0))
    refine Entails.trans ?_ (sepExists_intro _ (mid25 ++ pad7))
    rw [htake, hm]; refine pure_sepConj_intro_left ⟨hbnd, by simp [hmid, hpad]⟩ ?_
    refine Entails.trans (show _ ⊢ ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗
      (ptsTo (ptr + 8#64) .full mid25 ∗ ptsTo (ptr + 0x21#64) .full pad7) ∗
      ProtoPolyDecHeap block (pbToProtoPolyDecoder dpb) cap0 mid25 by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ cap0)
    exact pure_sepConj_intro_left ⟨hc0, rfl⟩ Entails.rfl

theorem repack_optPolyDec_some (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (dpb : PolynomialDecoder) (w22 : BitVec 64) (src32 : List (BitVec 8))
    (hdst : dst.toNat + 0x28 ≤ 2 ^ 64) (h32 : src32.length = 32) :
    (ptsToU64 dst .full w22 ∗ ptsTo (dst + 8#64) .full src32 ∗
      OptDecHeap block (some dpb) w22 src32) ⊢
      ProtoPolyDecoderOwn block dst .full (pbToProtoPolyDecoder dpb) := by
  dsimp only [OptDecHeap]; conv_lhs => simp only [pure_sepConj_eq_exists, sepExists_sepConj_right]
  apply sepExists_elim; intro cap0; apply sepExists_elim; intro ⟨_, hw⟩; subst hw
  have hsp : src32 = src32.take 25 ++ src32.drop 25 := (List.take_append_drop 25 src32).symm
  have ht25 : (src32.take 25).length = 25 := by simp [List.length_take, h32]
  have hd7 : (src32.drop 25).length = 7 := by simp [List.length_drop, h32]
  conv in ptsTo (dst + 8#64) .full src32 => rw [hsp]
  rw [ptsTo_append (by simp [ht25, hd7]), ht25,
    show (dst + 8#64) + BitVec.ofNat 64 25 = dst + 0x21#64 by rw [BitVec.add_assoc]; rfl]
  refine Entails.trans (show _ ⊢ ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗
    ptsTo (dst + 8#64) .full (src32.take 25) ∗ ptsTo (dst + 0x21#64) .full (src32.drop 25) ∗
    ProtoPolyDecHeap block (pbToProtoPolyDecoder dpb) cap0 (src32.take 25) by sep_perm) ?_
  exact repack_protoPolyDecoderOwn block dst (pbToProtoPolyDecoder dpb) cap0
    (src32.take 25) (src32.drop 25) hdst hd7

theorem optDec_some_pure (block : BitVec 64 → Nat → SepProp)
    (dpb : PolynomialDecoder) (w22 : BitVec 64) (src32 : List (BitVec 8)) :
    OptDecHeap block (some dpb) w22 src32 ⊢
      ⌜∃ cap0 : Nat, cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0 ∧
        word32OfBytesLE (readSlice src32 16 4) 0 = dpb.ptsNeeded⌝ ∗
      OptDecHeap block (some dpb) w22 src32 := by
  dsimp only [OptDecHeap, ProtoPolyDecHeap, pbToProtoPolyDecoder]
  apply sepExists_elim; intro cap0
  apply pure_sepConj_elim_left; intro ⟨hc0, hw22⟩
  apply sepExists_elim; intro buf0
  apply pure_sepConj_elim_left; intro ⟨_, ht25⟩
  have hslice : readSlice src32 16 4 = leBytes32 dpb.ptsNeeded := by
    have hr : readSlice src32 16 4 = ((src32.take 25).drop 16).take 4 := by
      unfold readSlice; rw [List.drop_take]; simp [List.take_take]
    have h16 : (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)).length = 16 := by simp
    have hrest :
        src32.take 25 =
          (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)) ++
            (leBytes32 dpb.ptsNeeded ++
              (leBytes32 dpb.polys ++ [if dpb.isComplete = true then 1#8 else 0#8])) := by
      simpa [List.append_assoc] using ht25
    rw [hr, hrest, List.drop_append_of_le_length (Nat.le_of_eq h16.symm),
      List.drop_eq_nil_of_le (Nat.le_of_eq h16), List.nil_append,
      List.take_append_of_le_length (by simp [leBytes32]), List.take_of_length_le (by simp [leBytes32])]
  have hw32 : word32OfBytesLE (readSlice src32 16 4) 0 = dpb.ptsNeeded := by
    rw [hslice]; exact Carbon.Pure.word32OfBytesLE_leBytes32 dpb.ptsNeeded
  refine pure_sepConj_intro_left ⟨cap0, hc0, hw22, hw32⟩ ?_
  refine Entails.trans ?_ (sepExists_intro _ cap0)
  refine pure_sepConj_intro_left ⟨hc0, hw22⟩ ?_
  refine Entails.trans ?_ (sepExists_intro _ buf0)
  exact pure_sepConj_intro_left ⟨hc0, ht25⟩ Entails.rfl

theorem unpack_optDec_some_drop (block : BitVec 64 → Nat → SepProp)
    (addr : BitVec 64) (dpb : PolynomialDecoder) (w22 : BitVec 64) (src32 : List (BitVec 8))
    (h32 : src32.length = 32) :
    (ptsTo addr .full src32 ∗ OptDecHeap block (some dpb) w22 src32) ⊢
      ∃ₛ cap0 : Nat, ∃ₛ buf0 : BitVec 64,
        ⌜cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0⌝ ∗
        ptsToU64 addr .full buf0 ∗
        ptsToU64 (addr + 8#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
        ptsTo (addr + 16#64) .full (src32.drop 16) ∗
        NestedVecHeap block dpb.pts cap0 buf0 := by
  dsimp only [OptDecHeap, ProtoPolyDecHeap, pbToProtoPolyDecoder]
  rw [sepExists_sepConj_right]; apply sepExists_elim; intro cap0
  conv_lhs => rw [sepConj_comm]; simp only [sepConj_assoc]
  apply pure_sepConj_elim_left; intro ⟨hc0, hw22⟩
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro buf0
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro ⟨_, ht25⟩
  have ht16 : src32.take 16 = leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) := by
    have h1 : src32.take 16 = (src32.take 25).take 16 := by simp [List.take_take]
    have hrest :
        src32.take 25 =
          (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)) ++
            (leBytes32 dpb.ptsNeeded ++
              (leBytes32 dpb.polys ++ [if dpb.isComplete = true then 1#8 else 0#8])) := by
      simpa [List.append_assoc] using ht25
    rw [h1, hrest, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hsp : src32 = (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)) ++ src32.drop 16 := by
    rw [← ht16]; exact (List.take_append_drop 16 src32).symm
  have hm : ptsTo addr .full src32 =
      (ptsToU64 addr .full buf0 ∗ ptsToU64 (addr + 8#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
        ptsTo (addr + 16#64) .full (src32.drop 16)) := by
    conv_lhs => rw [hsp]
    rw [ptsTo_append (by simp [List.length_drop, h32]),
      show (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)).length = 16 by simp,
      ptsTo_leBytes64_pair, sepConj_assoc]
  rw [hm]
  refine Entails.trans ?_ (sepExists_intro _ cap0)
  refine Entails.trans ?_ (sepExists_intro _ buf0)
  exact pure_sepConj_intro_left ⟨hc0, hw22⟩ (by sep_perm)

@[expose] def ByteVecHeap (block : BitVec 64 → Nat → SepProp)
    (bs hdr24 : List (BitVec 8)) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜hdr24 = leBytes64 (BitVec.ofNat 64 cap) ++
        (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∧
      bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    (if cap = 0 then emp
     else ptsTo bufPtr .full bs ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
       block bufPtr cap)

private theorem unpack_byteVecOwn24 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ hdr24 : List (BitVec 8),
        ⌜hdr24.length = 24⌝ ∗ ptsTo ptr .full hdr24 ∗ ByteVecHeap block bs hdr24 := by
  unfold SpqrByteVecOwn ByteVecHeap
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro ⟨_, hle, hc63, hne, hbnd⟩
  set hdr24 := leBytes64 (BitVec.ofNat 64 cap) ++ (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length))
  have hm : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length)) = ptsTo ptr .full hdr24 := by
    dsimp only [hdr24]
    rw [ptsTo_append (by simp), leBytes64_length, ptsTo_leBytes64_pair,
      show (ptr + 8#64) + 8#64 = ptr + 16#64 by rw [BitVec.add_assoc]; rfl]; rfl
  simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ hdr24)
  refine pure_sepConj_intro_left (by simp [hdr24]) ?_
  rw [← sepConj_assoc, ← sepConj_assoc,
    sepConj_assoc (ptsToU64 ptr .full _), hm]
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨rfl, hle, hc63, hne, hbnd⟩ Entails.rfl

private theorem repack_byteVecOwn (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (bs hdr24 : List (BitVec 8)) (hdst : dst.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo dst .full hdr24 ∗ ByteVecHeap block bs hdr24) ⊢
      SpqrByteVecOwn block dst .full bs := by
  unfold ByteVecHeap
  conv_lhs => simp only [pure_sepConj_eq_exists, sepExists_sepConj_right]
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply sepExists_elim; intro ⟨hhdr, hle, hc63, hne, hbnd⟩
  subst hhdr; unfold SpqrByteVecOwn
  rw [ptsTo_append (by simp), leBytes64_length, ptsTo_leBytes64_pair,
    show (dst + 8#64) + 8#64 = dst + 16#64 by rw [BitVec.add_assoc]; rfl]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  exact pure_sepConj_intro_left ⟨hdst, hle, hc63, hne, hbnd⟩ (by sep_perm)

@[expose] def OptProtoAuthHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option ProtoAuthenticator) (bs48 : List (BitVec 8)) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail40 : List (BitVec 8),
      ⌜tail40.length = 40 ∧ bs48 = leBytes64 vecNoneNicheWord ++ tail40⌝
  | some a =>
    ∃ₛ rk24 mk24 : List (BitVec 8),
      ⌜rk24.length = 24 ∧ mk24.length = 24 ∧ bs48 = rk24 ++ mk24⌝ ∗
      ByteVecHeap block a.rootKey rk24 ∗
      ByteVecHeap block a.macKey mk24

private theorem unpack_optProtoAuth (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option ProtoAuthenticator) :
    OptProtoAuthenticatorOwn block ptr .full opt ⊢
      ∃ₛ bs48 : List (BitVec 8),
        ⌜bs48.length = 48⌝ ∗ ptsTo ptr .full bs48 ∗ OptProtoAuthHeap block opt bs48 := by
  cases opt with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn, OptProtoAuthHeap]
    apply sepExists_elim; intro tail40
    apply pure_sepConj_elim_left; intro ⟨_, ht40⟩
    set bs48 := leBytes64 vecNoneNicheWord ++ tail40
    have hm : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail40) =
        ptsTo ptr .full bs48 := by
      dsimp only [bs48]; rw [ptsTo_append (by simp [ht40]), leBytes64_length]; rfl
    rw [hm]
    refine Entails.trans ?_ (sepExists_intro _ bs48)
    refine pure_sepConj_intro_left (by simp [bs48, ht40]) ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ ?_)
    exact Entails.trans
      (pure_intro (φ := tail40.length = 40 ∧ bs48 = leBytes64 vecNoneNicheWord ++ tail40) (P := emp) ⟨ht40, rfl⟩)
      (sepExists_intro (fun t => ⌜t.length = 40 ∧ bs48 = leBytes64 vecNoneNicheWord ++ t⌝) tail40)
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, OptProtoAuthHeap]
    apply pure_sepConj_elim_left; intro _
    refine Entails.trans
      (sepConj_mono_left _ (unpack_byteVecOwn24 block ptr a.rootKey) |>.trans
        (sepConj_mono_right _ (unpack_byteVecOwn24 block (ptr + 24#64) a.macKey))) ?_
    conv_lhs => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
    apply sepExists_elim; intro mk24; apply sepExists_elim; intro hmk24
    apply sepExists_elim; intro rk24; apply sepExists_elim; intro hrk24
    set bs48 := rk24 ++ mk24
    have hm : (ptsTo ptr .full rk24 ∗ ptsTo (ptr + 24#64) .full mk24) = ptsTo ptr .full bs48 := by
      dsimp only [bs48]; rw [ptsTo_append (by omega), hrk24]
    refine Entails.trans ?_ (sepExists_intro _ bs48)
    refine pure_sepConj_intro_left (by simp [bs48, hrk24, hmk24]) ?_
    refine Entails.trans (show _ ⊢ (ptsTo ptr .full rk24 ∗ ptsTo (ptr + 24#64) .full mk24) ∗
      (ByteVecHeap block a.rootKey rk24 ∗ ByteVecHeap block a.macKey mk24) by sep_perm) ?_
    rw [hm]; refine sepConj_mono_right _ ?_
    refine Entails.trans ?_ (sepExists_intro _ rk24)
    refine Entails.trans ?_ (sepExists_intro _ mk24)
    exact pure_sepConj_intro_left ⟨hrk24, hmk24, rfl⟩ Entails.rfl

private theorem repack_optProtoAuth (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (opt : Option ProtoAuthenticator) (bs48 : List (BitVec 8))
    (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo dst .full bs48 ∗ OptProtoAuthHeap block opt bs48) ⊢
      OptProtoAuthenticatorOwn block dst .full opt := by
  cases opt with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn, OptProtoAuthHeap]
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro tail40
    rw [sepConj_comm]; apply pure_sepConj_elim_left; intro ⟨ht40, hbs⟩
    subst hbs; rw [ptsTo_append (by simp [ht40]), leBytes64_length]
    refine Entails.trans ?_ (sepExists_intro _ tail40)
    exact pure_sepConj_intro_left ⟨hdst, ht40⟩ Entails.rfl
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, OptProtoAuthHeap]
    conv_lhs => simp only [pure_sepConj_eq_exists, sepExists_sepConj_right]
    apply sepExists_elim; intro rk24; apply sepExists_elim; intro mk24
    apply sepExists_elim; intro ⟨hrk24, hmk24, hbs⟩
    subst hbs; rw [ptsTo_append (by omega), hrk24]
    refine pure_sepConj_intro_left hdst ?_
    refine Entails.trans (show _ ⊢ (ptsTo dst .full rk24 ∗ ByteVecHeap block a.rootKey rk24) ∗
      (ptsTo (dst + 24#64) .full mk24 ∗ ByteVecHeap block a.macKey mk24) by sep_perm) ?_
    exact sepConj_mono_left _ (repack_byteVecOwn block dst a.rootKey rk24 (by omega)) |>.trans
      (sepConj_mono_right _ (repack_byteVecOwn block (dst + 24#64) a.macKey mk24
        (add_ofNat_bound hdst (by decide))))

@[expose] def OptUcEkHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.EkSent) (bs80 : List (BitVec 8)) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail72 : List (BitVec 8),
      ⌜tail72.length = 72 ∧ bs80 = leBytes64 vecNoneNicheWord ++ tail72⌝
  | some u =>
    ∃ₛ dk24 auth48 : List (BitVec 8),
      ⌜dk24.length = 24 ∧ auth48.length = 48 ∧ bs80 = dk24 ++ (auth48 ++ leBytes64 u.epoch)⌝ ∗
      ByteVecHeap block u.dk dk24 ∗
      OptProtoAuthHeap block u.auth auth48

theorem unpack_optUcEkPB (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option V1State.Unchunked.EkSent) :
    OptUnchunkedEkSentPBOwn block ptr .full opt ⊢
      ∃ₛ bs80 : List (BitVec 8),
        ⌜ptr.toNat + 0x50 ≤ 2 ^ 64 ∧ bs80.length = 80⌝ ∗
        ptsTo ptr .full bs80 ∗ OptUcEkHeap block opt bs80 := by
  cases opt with
  | none =>
    dsimp only [OptUnchunkedEkSentPBOwn, OptUcEkHeap]
    apply sepExists_elim; intro tail72; apply pure_sepConj_elim_left; intro ⟨hbnd, ht72⟩
    set bs80 := leBytes64 vecNoneNicheWord ++ tail72
    have hm : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail72) =
        ptsTo ptr .full bs80 := by
      dsimp only [bs80]; rw [ptsTo_append (by simp [ht72]), leBytes64_length]; rfl
    rw [hm]
    refine Entails.trans ?_ (sepExists_intro _ bs80)
    refine pure_sepConj_intro_left ⟨hbnd, by simp [bs80, ht72]⟩ ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ ?_)
    exact Entails.trans
      (pure_intro (φ := tail72.length = 72 ∧ bs80 = leBytes64 vecNoneNicheWord ++ tail72) (P := emp) ⟨ht72, rfl⟩)
      (sepExists_intro (fun t => ⌜t.length = 72 ∧ bs80 = leBytes64 vecNoneNicheWord ++ t⌝) tail72)
  | some u =>
    dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn, OptUcEkHeap]
    apply pure_sepConj_elim_left; intro hbnd
    refine Entails.trans
      (sepConj_mono_left _ (unpack_byteVecOwn24 block ptr u.dk) |>.trans
        (sepConj_mono_right _ (sepConj_mono_left _ (unpack_optProtoAuth block (ptr + 0x18#64) u.auth)))) ?_
    conv_lhs => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
    apply sepExists_elim; intro auth48; apply sepExists_elim; intro ha48
    apply sepExists_elim; intro dk24; apply sepExists_elim; intro hd24
    set bs80 := dk24 ++ (auth48 ++ leBytes64 u.epoch)
    have hm : (ptsTo ptr .full dk24 ∗ ptsTo (ptr + 0x18#64) .full auth48 ∗
        ptsToU64 (ptr + 0x48#64) .full u.epoch) = ptsTo ptr .full bs80 := by
      symm; dsimp only [bs80]
      rw [ptsTo_append (by simp [hd24, ha48]), hd24, show BitVec.ofNat 64 24 = 0x18#64 from rfl,
        ptsTo_append (by simp [ha48]), ha48,
        show (ptr + 0x18#64) + BitVec.ofNat 64 48 = ptr + 0x48#64 by rw [BitVec.add_assoc]; rfl]; rfl
    refine Entails.trans ?_ (sepExists_intro _ bs80)
    refine pure_sepConj_intro_left ⟨hbnd, by simp [bs80, hd24, ha48]⟩ ?_
    refine Entails.trans (show _ ⊢
      (ptsTo ptr .full dk24 ∗ ptsTo (ptr + 0x18#64) .full auth48 ∗ ptsToU64 (ptr + 0x48#64) .full u.epoch) ∗
      (ByteVecHeap block u.dk dk24 ∗ OptProtoAuthHeap block u.auth auth48) by sep_perm) ?_
    rw [hm]; refine sepConj_mono_right _ ?_
    refine Entails.trans ?_ (sepExists_intro _ dk24)
    refine Entails.trans ?_ (sepExists_intro _ auth48)
    exact pure_sepConj_intro_left ⟨hd24, ha48, rfl⟩ Entails.rfl

theorem repack_optUcEkPB (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (opt : Option V1State.Unchunked.EkSent) (bs80 : List (BitVec 8))
    (hdst : dst.toNat + 0x50 ≤ 2 ^ 64) :
    (ptsTo dst .full bs80 ∗ OptUcEkHeap block opt bs80) ⊢
      OptUnchunkedEkSentPBOwn block dst .full opt := by
  cases opt with
  | none =>
    dsimp only [OptUnchunkedEkSentPBOwn, OptUcEkHeap]
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro tail72
    rw [sepConj_comm]; apply pure_sepConj_elim_left; intro ⟨ht72, hbs⟩
    subst hbs; rw [ptsTo_append (by simp [ht72]), leBytes64_length]
    refine Entails.trans ?_ (sepExists_intro _ tail72)
    exact pure_sepConj_intro_left ⟨hdst, ht72⟩ Entails.rfl
  | some u =>
    dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn, OptUcEkHeap]
    conv_lhs => simp only [pure_sepConj_eq_exists, sepExists_sepConj_right]
    apply sepExists_elim; intro dk24; apply sepExists_elim; intro auth48
    apply sepExists_elim; intro ⟨hd24, ha48, hbs⟩
    subst hbs
    rw [ptsTo_append (by simp [hd24, ha48]), hd24, show BitVec.ofNat 64 24 = 0x18#64 from rfl,
      ptsTo_append (by simp [ha48]), ha48,
      show (dst + 0x18#64) + BitVec.ofNat 64 48 = dst + 0x48#64 by rw [BitVec.add_assoc]; rfl]
    refine pure_sepConj_intro_left hdst ?_
    refine Entails.trans (show _ ⊢
      (ptsTo dst .full dk24 ∗ ByteVecHeap block u.dk dk24) ∗
      ((ptsTo (dst + 0x18#64) .full auth48 ∗ OptProtoAuthHeap block u.auth auth48) ∗
        ptsToU64 (dst + 0x48#64) .full u.epoch) by sep_perm) ?_
    exact sepConj_mono_left _ (repack_byteVecOwn block dst u.dk dk24 (by omega)) |>.trans
      (sepConj_mono_right _ (sepConj_mono_left _
        (repack_optProtoAuth block (dst + 0x18#64) u.auth auth48 (add_ofNat_bound hdst (by decide)))))

/-! ## 3. Context Bundles & Shared Abbreviations -/

structure Arm2Env {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (v : V1State.Chunked.HeaderSent)
    (pa0 sa0 : Nat) : Prop where
  hpl   : SpqrStatesFromPbPlacement pl
  hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl
  hb    : ArmEntryBounds deps rb0 pbPtr sretPtr pb pa0 sa0
  hpb   : pb.innerState = some (.headerSent v)

structure Arm2AuthEnv {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (v : V1State.Chunked.HeaderSent)
    (u : V1State.Unchunked.EkSent) (a : ProtoAuthenticator)
    (src48 src32 : List (BitVec 8)) (pa0 sa0 : Nat) : Prop where
  env     : Arm2Env deps rb0 pbPtr sretPtr pb v pa0 sa0
  hdec_ok : match v.receivingCt1 with | none => True | some d => d.ptsNeeded = 0x1e0#32
  huc     : v.uc = some u
  hdk_len : u.dk.length = 2400
  hauth   : u.auth = some a
  hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ
  hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ
  h48     : src48.length = 48
  h32     : src32.length = 32

structure VecProps (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : Prop where
  hle  : bs.length ≤ cap
  hc63 : cap < 2 ^ 63
  hne  : ptr ≠ 0#64
  hbnd : ptr.toNat + cap ≤ 2 ^ 64

abbrev IteBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  if cap = 0 then emp
  else ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block ptr cap

abbrev Arm2Goal {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (pa0 sa0 : Nat) :=
  StatesPostGoal F m rb0 pbPtr sretPtr pb pa0 sa0
    (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)

/-- Tag-byte condition for `0x11b4: bfi x23, x26, #8, #56`. -/
abbrev ErrTagOk (err : Error) (w23 : BitVec 64) : Prop :=
  (err = .stateDecode ∧ w23.truncate 8 = 0#8) ∨ (err = .msgDecode ∧ w23.truncate 8 = 2#8)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a
