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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `<PolyEncoder as Encoder>::encode_bytes` (`LibsignalBinary.Proofs.Spqr.PolyEncodeBytes`)

Pure totality (`encodeBytes_eq_ok`) and `0-sorry` ARM64 `AbiCallOk` contracts (`poly_encoder_encode_bytes_atom_ok`,
`spqr_poly_encoder_encode_bytes_sym_ok`) for `<PolyDecoder`/`PolyEncoder` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyEncodeBytes

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs StackBelow CalleeSavedPreserved emp ptsTo ptsToU8 ptsToU16
  ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches sepConj_assoc sepConj_comm sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left
  sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim bupd_intro bupd_mono bupd_frame_l
  bupd_frame_r bupd_sepConj ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero ptsTo_append ptsTo_nil)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (GF16 Point PolyEncoder PolynomialError EncodingError NUM_POLYS u16FromBeBytes)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrFlatVecOwn gf16ListLeBytes gf16ListLeBytes_length PointOwn PointSliceOwn PolySliceOwn PolyEncoderOwn
  spqrPolyEncoderEncodeBytesSym reaches_pull_pure_4 reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.RawVecBase (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderEncodeBytesAtom SpqrPolyExtDeps polyErrorByte PolyEncoderErrOwn
  PolyEncoderEncodeResOwn rev16_le16_eq_u16FromBeBytes gf16ListLeBytes_append gf16ListLeBytes_cons gf16ListLeBytes_nil)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderTag64Own)

attribute [local simp] rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

theorem u16FromBeBytes_eq_shift_add (c0 c1 : BitVec 8) : u16FromBeBytes c0 c1 = (c0.zeroExtend 16 <<< 8) + c1.zeroExtend 16 := by
  unfold u16FromBeBytes; symm; apply BitVec.add_eq_or_of_and_eq_zero; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]; by_cases h8 : i < 8; { simp [h8] }; { simp [h8, BitVec.getLsbD_of_ge c1 i (by omega)] }

@[expose] def distributeMsgChunksVal : Nat → List (BitVec 8) → List Point → List Point
  | _, [], pts | _, [_], pts => pts
  | i, c0 :: c1 :: rest, pts =>
    let poly := i % 16; let pt := pts.getD poly { value := [] }
    distributeMsgChunksVal (i + 1) rest (pts.set poly { value := pt.value ++ [GF16.new ((c0.zeroExtend 16 <<< 8) + c1.zeroExtend 16)] })

theorem distributeMsgChunksVal_length (msg : List (BitVec 8)) (i : Nat) (pts : List Point) (hlen : pts.length = 16) :
    (distributeMsgChunksVal i msg pts).length = 16 := by
  match msg with | [] | [_] => exact hlen | _ :: _ :: rest => exact distributeMsgChunksVal_length rest (i + 1) _ (by simp [hlen])

theorem distributeMsgChunks_eq_ok (msg : List (BitVec 8)) (i : Nat) (pts : List Point) (hlen : pts.length = 16)
    (heven : msg.length % 2 = 0) : PolyEncoder.distributeMsgChunks i msg pts = .ok (distributeMsgChunksVal i msg pts) := by
  match msg with
  | [] => rfl | [_] => simp at heven
  | c0 :: c1 :: rest =>
    unfold PolyEncoder.distributeMsgChunks distributeMsgChunksVal; dsimp only
    have hlt : i % 16 < pts.length := by rw [hlen]; exact Nat.mod_lt i (by decide)
    have hget : pts[i % pts.length]? = some (pts.getD (i % 16) { value := [] }) := by rw [hlen, List.getD, List.getElem?_eq_getElem hlt]; rfl
    rw [hget]; dsimp only [Bind.bind, Except.bind]; rw [hlen]
    exact distributeMsgChunks_eq_ok rest (i + 1) _ (by simp [hlen]) (by simp at heven; omega)

@[expose] def polyEncodeBytesVal (msg : List (BitVec 8)) : Except EncodingError PolyEncoder :=
  if msg.length % 2 != 0 then .error (.polynomialError .messageLengthEven)
  else if msg.length > 0x100000 then .error (.polynomialError .messageLengthTooLong)
  else .ok { idx := 0#32, s := .points (distributeMsgChunksVal 0 msg (List.replicate 16 { value := [] })) }

theorem encodeBytes_eq_ok (msg : List (BitVec 8)) : PolyEncoder.encodeBytes msg = .ok (polyEncodeBytesVal msg) := by
  unfold PolyEncoder.encodeBytes PolyEncoder.encodeBytesBase polyEncodeBytesVal
  rw [show (1 <<< 16) * NUM_POLYS = 0x100000 by decide, show NUM_POLYS = 16 by decide]
  by_cases hodd : (msg.length % 2 != 0) = true
  · simp [hodd, Pure.pure, Except.pure]
  · simp only [Bool.not_eq_true] at hodd; have heven : msg.length % 2 = 0 := by simpa using hodd
    simp only [hodd, Bool.false_eq_true, ↓reduceIte]; by_cases hlong : msg.length > 0x100000
    · simp [hlong, Pure.pure, Except.pure]
    · simp only [hlong, ↓reduceIte]; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [distributeMsgChunks_eq_ok msg 0 (List.replicate 16 { value := [] }) (by simp) heven]

structure SpqrPolyEncodeBytesPlacement (pl : LinkPlacement) : Prop where
  sym_encode_bytes : pl.symAddr spqrPolyEncoderEncodeBytesSym = pl.atomAddr polyEncoderEncodeBytesAtom.id := by decide
  ven_encode_bytes : ∀ off ∈ [0x60, 0x6c, 0x78, 0x84, 0x90, 0x9c, 0xa8, 0xb4, 0xc0, 0xcc, 0xd8, 0xe4, 0xf0, 0xfc,
      0x108, 0x114, 0x120, 0x12c, 0x138, 0x144, 0x150, 0x15c, 0x168, 0x174, 0x180, 0x18c, 0x198, 0x1a4, 0x1b0, 0x1bc,
      0x1c8, 0x1d4, 0x2a8], pl.veneerAt polyEncoderEncodeBytesAtom.id off = none := by decide

@[expose] def SpqrPolyEncodeBytesCodeCtx (pl : LinkPlacement) : SepProp := CodeAtomLoaded polyEncoderEncodeBytesAtom pl
instance instSepPersistentSpqrPolyEncodeBytesCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrPolyEncodeBytesCodeCtx pl) := by unfold SpqrPolyEncodeBytesCodeCtx; infer_instance

@[expose] def encodeBytesPhysCostGen (cP : Nat → Nat) (msgLen : Nat) : Nat :=
  if msgLen % 2 = 0 ∧ 0 < msgLen ∧ msgLen ≤ 0x100000 then 16 * cP msgLen else 0
@[expose] def encodeBytesSlotsCostGen (cS : Nat → Nat) (msgLen : Nat) : Nat :=
  if msgLen % 2 = 0 ∧ 0 < msgLen ∧ msgLen ≤ 0x100000 then 16 * cS msgLen else 0

@[expose] def encodeBytesPhysCost (msgLen : Nat) : Nat :=
  if msgLen % 2 = 0 ∧ 0 < msgLen ∧ msgLen ≤ 0x100000 then 16 * mallocPhysCost msgLen else 0
@[expose] def encodeBytesSlotsCost (msgLen : Nat) : Nat :=
  if msgLen % 2 = 0 ∧ 0 < msgLen ∧ msgLen ≤ 0x100000 then 16 * mallocSlotsCost msgLen else 0

@[expose] def PolyEncoderEncodeResTag64Own (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (res : Except EncodingError PolyEncoder) : SepProp :=
  match res with
  | .ok enc => PolyEncoderTag64Own block ptr .full enc
  | .error (.polynomialError err) => PolyEncoderErrOwn ptr err
  | .error _ => ⌜False⌝

@[expose] def polyEncoderEncodeBytesUnifiedTag64Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (cP cS : Nat → Nat) (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 0x230 + allocStackNeed
  pre := fun rb =>
    let costP := encodeBytesPhysCostGen cP msg.length; let costS := encodeBytesSlotsCostGen cS msg.length
    ⌜rb.x8 = sretPtr ∧ rb.x0 = msgPtr ∧ rb.x1 = BitVec.ofNat 64 msg.length ∧ sretPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
      msg.length < 2 ^ 64 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧ costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    PolyEncoderEncodeResTag64Own block sretPtr (polyEncodeBytesVal msg) ∗ ptsTo msgPtr dqMsg msg ∗
    heap (physAvail - encodeBytesPhysCostGen cP msg.length) (slotsAvail - encodeBytesSlotsCostGen cS msg.length)

@[expose] def polyEncoderEncodeBytesTag64Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 0x230 + allocStackNeed
  pre := fun rb =>
    let costP := encodeBytesPhysCost msg.length; let costS := encodeBytesSlotsCost msg.length
    ⌜rb.x8 = sretPtr ∧ rb.x0 = msgPtr ∧ rb.x1 = BitVec.ofNat 64 msg.length ∧ sretPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
      msg.length < 2 ^ 64 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧ costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    PolyEncoderEncodeResTag64Own block sretPtr (polyEncodeBytesVal msg) ∗ ptsTo msgPtr dqMsg msg ∗
    heap (physAvail - encodeBytesPhysCost msg.length) (slotsAvail - encodeBytesSlotsCost msg.length)

@[expose] def polyEncoderEncodeBytesUnifiedSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (cP cS : Nat → Nat) (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 0x230 + allocStackNeed
  pre := fun rb =>
    let costP := encodeBytesPhysCostGen cP msg.length; let costS := encodeBytesSlotsCostGen cS msg.length
    ⌜rb.x8 = sretPtr ∧ rb.x0 = msgPtr ∧ rb.x1 = BitVec.ofNat 64 msg.length ∧ sretPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
      msg.length < 2 ^ 64 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧ costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    PolyEncoderEncodeResOwn block sretPtr (polyEncodeBytesVal msg) ∗ ptsTo msgPtr dqMsg msg ∗
    heap (physAvail - encodeBytesPhysCostGen cP msg.length) (slotsAvail - encodeBytesSlotsCostGen cS msg.length)

theorem polyEncoderEncodeBytesUnifiedSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (cP cS : Nat → Nat) (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) (pA sA aSN : Nat) :
    (polyEncoderEncodeBytesUnifiedSpec heap block cP cS sretPtr msgPtr dqMsg msg pA sA aSN).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem polyEncoderEncodeBytesUnifiedSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (cP cS : Nat → Nat) (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) (pA sA aSN : Nat) :
    (polyEncoderEncodeBytesUnifiedSpec heap block cP cS sretPtr msgPtr dqMsg msg pA sA aSN).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def polyEncoderEncodeBytesSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 0x230 + allocStackNeed
  pre := fun rb =>
    let costP := encodeBytesPhysCost msg.length; let costS := encodeBytesSlotsCost msg.length
    ⌜rb.x8 = sretPtr ∧ rb.x0 = msgPtr ∧ rb.x1 = BitVec.ofNat 64 msg.length ∧ sretPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
      msg.length < 2 ^ 64 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧ costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    PolyEncoderEncodeResOwn block sretPtr (polyEncodeBytesVal msg) ∗ ptsTo msgPtr dqMsg msg ∗
    heap (physAvail - encodeBytesPhysCost msg.length) (slotsAvail - encodeBytesSlotsCost msg.length)

theorem polyEncoderEncodeBytesSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) (pA sA aSN : Nat) :
    (polyEncoderEncodeBytesSpec heap block sretPtr msgPtr dqMsg msg pA sA aSN).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem polyEncoderEncodeBytesSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) (pA sA aSN : Nat) :
    (polyEncoderEncodeBytesSpec heap block sretPtr msgPtr dqMsg msg pA sA aSN).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem entails_bupd {P Q : SepProp} (h : P ⊢ Q) : P ⊢ |==> Q := Entails.trans h (bupd_intro Q)
private def PointCapOwn (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64) (pt : Point) : SepProp :=
  ∃ₛ bufPtr : BitVec 64, let len := pt.value.length
    ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ len ≤ cap ∧ cap < 2 ^ 63 ∧ cap * 2 < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 2 = 0 ∧ bufPtr.toNat + cap * 2 ≤ 2 ^ 64⌝ ∗
    ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 len) ∗
    (if cap = 0 then emp else ptsTo bufPtr .full (gf16ListLeBytes pt.value) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (len * 2)) ((cap - len) * 2) ∗ block bufPtr (cap * 2))
private def PointCapSliceOwn (block : BitVec 64 → Nat → SepProp) (cap : Nat) (basePtr : BitVec 64) : List Point → SepProp
  | [] => emp | p :: ps => PointCapOwn block cap basePtr p ∗ PointCapSliceOwn block cap (basePtr + 24#64) ps

private theorem add_ofNat_bound {ptr : BitVec 64} {n1 n2 : Nat} (hbnd : ptr.toNat + (n1 + n2) ≤ 2 ^ 64) : (ptr + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
  by_cases hn2 : n2 = 0
  · subst hn2; have := (ptr + BitVec.ofNat 64 n1).isLt; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : ptr.toNat + n1 < 2 ^ 64)]; omega
private theorem bv_add_ofNat_add (ptr : BitVec 64) (a b : Nat) : ptr + BitVec.ofNat 64 a + BitVec.ofNat 64 b = ptr + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem pointCapSliceOwn_append (block : BitVec 64 → Nat → SepProp) (cap : Nat) (xs ys : List Point) (p : BitVec 64) :
    PointCapSliceOwn block cap p (xs ++ ys) = (PointCapSliceOwn block cap p xs ∗ PointCapSliceOwn block cap (p + BitVec.ofNat 64 (xs.length * 24)) ys) := by
  induction xs generalizing p with
  | nil => simp [PointCapSliceOwn]
  | cons x xs ih => simp only [List.cons_append, PointCapSliceOwn, List.length_cons]; rw [ih (p + 24#64), bv_add_ofNat_add, show 24 + xs.length * 24 = (xs.length + 1) * 24 by omega, sepConj_assoc]

private theorem pointCapOwn_reloc {block : BitVec 64 → Nat → SepProp} {cap : Nat} {src : BitVec 64} {pt : Point} :
    PointCapOwn block cap src pt ⊢ ∃ₛ hdrBs : List (BitVec 8), ∃ₛ H : SepProp,
      ⌜hdrBs.length = 24 ∧ (∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 → (ptsTo dst .full hdrBs ∗ H) ⊢ PointOwn block dst .full pt)⌝ ∗ ptsTo src .full hdrBs ∗ H := by
  unfold PointCapOwn; apply sepExists_elim; intro bufPtr; apply pure_sepConj_elim_left; rintro ⟨hsrc24, hle, hcap63, hcap2_63, hne, hal2, hbuf_bnd⟩
  let len := pt.value.length; let hdrBs := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 len)
  let H : SepProp := if cap = 0 then emp else ptsTo bufPtr .full (gf16ListLeBytes pt.value) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (len * 2)) ((cap - len) * 2) ∗ block bufPtr (cap * 2)
  have hmerge (p : BitVec 64) (_ : p.toNat + 24 ≤ 2 ^ 64) : ptsTo p .full hdrBs = (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 len)) := by
    dsimp only [hdrBs, ptsToU64]
    have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 (BitVec.ofNat 64 cap)) (bs2 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 len)) (by simp)
    have h2 := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes64 bufPtr) (bs2 := leBytes64 (BitVec.ofNat 64 len)) (by simp)
    simp only [List.append_assoc] at h1 ⊢; rw [h1, show BitVec.ofNat 64 (leBytes64 _).length = 8#64 from rfl, h2, show BitVec.ofNat 64 (leBytes64 _).length = 8#64 from rfl, show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
  have hrec (dst : BitVec 64) (hdst24 : dst.toNat + 24 ≤ 2 ^ 64) : (ptsTo dst .full hdrBs ∗ H) ⊢ PointOwn block dst .full pt := by
    rw [hmerge dst hdst24]; unfold PointOwn SpqrFlatVecOwn; refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    have helem_len := gf16ListLeBytes_length pt.value; simp only [show (gf16ListLeBytes pt.value).length / 2 = len by rw [helem_len]; omega, ↓reduceIte]
    refine pure_sepConj_intro_left ⟨hdst24, helem_len, hle, hcap63, hcap2_63, hne, hal2, hbuf_bnd⟩ ?_
    dsimp only [H]; by_cases hc0 : cap = 0 <;> simp only [hc0, ↓reduceIte] <;> sep_cancel
  refine Entails.trans ?_ (sepExists_intro _ hdrBs); refine Entails.trans ?_ (sepExists_intro _ H)
  refine pure_sepConj_intro_left ⟨by simp [hdrBs], hrec⟩ ?_; rw [hmerge src hsrc24]; dsimp only [H]; sep_cancel

private theorem pull_pure_3rd {A B C : SepProp} {φ : Prop} : (A ∗ B ∗ (⌜φ⌝ ∗ C)) ⊢ (⌜φ⌝ ∗ (A ∗ B ∗ C)) := by sep_perm
private theorem pointCapSliceOwn_reloc {block : BitVec 64 → Nat → SepProp} {cap : Nat} (pts : List Point) (src : BitVec 64) (hsrc : src.toNat + 24 * pts.length ≤ 2 ^ 64) :
    PointCapSliceOwn block cap src pts ⊢ ∃ₛ hdrBs : List (BitVec 8), ∃ₛ H : SepProp,
      ⌜hdrBs.length = 24 * pts.length ∧ (∀ dst : BitVec 64, dst.toNat + 24 * pts.length ≤ 2 ^ 64 → (ptsTo dst .full hdrBs ∗ H) ⊢ PointSliceOwn block dst .full pts)⌝ ∗ ptsTo src .full hdrBs ∗ H := by
  induction pts generalizing src with
  | nil =>
    dsimp only [PointCapSliceOwn]; refine Entails.trans ?_ (sepExists_intro _ []); refine Entails.trans ?_ (sepExists_intro _ emp)
    refine pure_sepConj_intro_left ⟨rfl, fun _ _ => by simp only [ptsTo_nil, PointSliceOwn]; sep_cancel⟩ (by rw [ptsTo_nil]; sep_cancel)
  | cons pt rest ih =>
    simp only [List.length_cons] at hsrc ⊢; dsimp only [PointCapSliceOwn]
    refine Entails.trans (sepConj_mono pointCapOwn_reloc (ih (src + 24#64) (add_ofNat_bound (n1 := 24) (n2 := 24 * rest.length) (by omega)))) ?_
    rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bs1; rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro H1
    rw [Carbon.sepExists_sepConj_right]; apply sepExists_elim; intro bs2; rw [Carbon.sepExists_sepConj_right]; apply sepExists_elim; intro H2
    rw [sepConj_assoc, sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hlen1, hrec1⟩; refine Entails.trans pull_pure_3rd ?_; apply pure_sepConj_elim_left; rintro ⟨hlen2, hrec2⟩
    refine Entails.trans ?_ (sepExists_intro _ (bs1 ++ bs2)); refine Entails.trans ?_ (sepExists_intro _ (H1 ∗ H2))
    have hsplit (p : BitVec 64) : ptsTo p .full (bs1 ++ bs2) = (ptsTo p .full bs1 ∗ ptsTo (p + 24#64) .full bs2) := by rw [ptsTo_append (by rw [hlen1, hlen2]; omega), hlen1]
    have hrec12 (dst : BitVec 64) (hdst : dst.toNat + 24 * (rest.length + 1) ≤ 2 ^ 64) : (ptsTo dst .full (bs1 ++ bs2) ∗ (H1 ∗ H2)) ⊢ PointSliceOwn block dst .full (pt :: rest) := by
      rw [hsplit dst]; dsimp only [PointSliceOwn]; exact Entails.trans (by sep_perm) (sepConj_mono (hrec1 dst (by omega)) (hrec2 (dst + 24#64) (add_ofNat_bound (n1 := 24) (n2 := 24 * rest.length) (by omega))))
    refine pure_sepConj_intro_left ⟨by rw [List.length_append, hlen1, hlen2]; omega, hrec12⟩ (by rw [hsplit src]; sep_cancel)

private theorem leBytes16_append_bytes (c0 c1 : BitVec 8) : leBytes16 (c1 ++ c0) = [c0, c1] := by
  unfold leBytes16; simp only [List.cons.injEq, and_true]; refine ⟨?_, ?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append])
  · simp [hi]
  · simp [hi, show ¬ (8 + i < 8) by omega, show 8 + i - 8 = i by omega]

private theorem pointCapSliceOwn_focus (block : BitVec 64 → Nat → SepProp) (cap : Nat) (p : BitVec 64) (pts : List Point) {k : Nat} (hk : k < pts.length) :
    PointCapSliceOwn block cap p pts = (PointCapSliceOwn block cap p (pts.take k) ∗ PointCapOwn block cap (p + BitVec.ofNat 64 (k * 24)) (pts[k]'hk) ∗
      PointCapSliceOwn block cap (p + BitVec.ofNat 64 ((k + 1) * 24)) (pts.drop (k + 1))) := by
  conv_lhs => rw [← List.take_append_drop k pts, List.drop_eq_getElem_cons hk]
  rw [pointCapSliceOwn_append, List.length_take_of_le (Nat.le_of_lt hk)]; dsimp only [PointCapSliceOwn]; rw [bv_add_ofNat_add, show k * 24 + 24 = (k + 1) * 24 by omega]

private theorem pointCapSliceOwn_set (block : BitVec 64 → Nat → SepProp) (cap : Nat) (p : BitVec 64) (pts : List Point) {k : Nat} (hk : k < pts.length) (pt' : Point) :
    PointCapSliceOwn block cap p (pts.set k pt') = (PointCapSliceOwn block cap p (pts.take k) ∗ PointCapOwn block cap (p + BitVec.ofNat 64 (k * 24)) pt' ∗
      PointCapSliceOwn block cap (p + BitVec.ofNat 64 ((k + 1) * 24)) (pts.drop (k + 1))) := by
  rw [pointCapSliceOwn_focus block cap p (pts.set k pt') (by simpa using hk)]
  have htake : (pts.set k pt').take k = pts.take k := by
    (conv_lhs => rw [← List.take_append_drop k pts]); rw [List.set_append_right _ _ (by simp [Nat.le_of_lt hk]), List.take_left' (by simp [Nat.le_of_lt hk])]
  have hdrop : (pts.set k pt').drop (k + 1) = pts.drop (k + 1) := by
    (conv_lhs => rw [← List.take_append_drop k pts])
    rw [List.set_append_right _ _ (by simp [Nat.le_of_lt hk]), List.length_take_of_le (Nat.le_of_lt hk), Nat.sub_self,
      List.drop_eq_getElem_cons hk, List.set_cons_zero, List.drop_append,
      List.drop_eq_nil_of_le (by simp [Nat.le_of_lt hk]), List.nil_append,
      List.length_take_of_le (Nat.le_of_lt hk), show k + 1 - k = 1 by omega]; rfl
  simp only [List.getElem_set_self, htake, hdrop]
private theorem msg_pair_split (p : BitVec 64) (dq : Dfrac) (c0 c1 : BitVec 8) (tail : List (BitVec 8)) (hbnd : p.toNat + (c0 :: c1 :: tail).length ≤ 2 ^ 64) :
    ptsTo p dq (c0 :: c1 :: tail) = (ptsToU16 p dq (c1 ++ c0) ∗ ptsTo (p + 2#64) dq tail) := by
  change ptsTo p dq ([c0, c1] ++ tail) = _; rw [ptsTo_append (by simp only [List.length_cons, List.length_nil] at hbnd ⊢; omega)]; unfold ptsToU16; rw [leBytes16_append_bytes]; rfl

private structure SimdCalleeSaved (pre post : MachineRegs) : Prop where cs : CalleeSavedPreserved pre { pre with simd := post.simd }
private theorem simdCalleeSaved_eq {a b : MachineRegs}
    (h8 : b.simd.v8 = a.simd.v8 := by rfl) (h9 : b.simd.v9 = a.simd.v9 := by rfl) (h10 : b.simd.v10 = a.simd.v10 := by rfl) (h11 : b.simd.v11 = a.simd.v11 := by rfl)
    (h12 : b.simd.v12 = a.simd.v12 := by rfl) (h13 : b.simd.v13 = a.simd.v13 := by rfl) (h14 : b.simd.v14 = a.simd.v14 := by rfl) (h15 : b.simd.v15 = a.simd.v15 := by rfl) :
    SimdCalleeSaved a b := ⟨by refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩; all_goals simp only [h8, h9, h10, h11, h12, h13, h14, h15]⟩
private theorem simdCalleeSaved_trans {a b c : MachineRegs} (h1 : SimdCalleeSaved a b) (h2 : SimdCalleeSaved b c) : SimdCalleeSaved a c :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h2.cs.d8_eq.trans h1.cs.d8_eq, h2.cs.d9_eq.trans h1.cs.d9_eq,
    h2.cs.d10_eq.trans h1.cs.d10_eq, h2.cs.d11_eq.trans h1.cs.d11_eq, h2.cs.d12_eq.trans h1.cs.d12_eq, h2.cs.d13_eq.trans h1.cs.d13_eq,
    h2.cs.d14_eq.trans h1.cs.d14_eq, h2.cs.d15_eq.trans h1.cs.d15_eq⟩⟩
private theorem simdCalleeSaved_of_cs {a b b' c : MachineRegs} (h1 : SimdCalleeSaved a b) (h2 : CalleeSavedPreserved b' c)
    (hb : SimdCalleeSaved b b' := by exact simdCalleeSaved_eq) : SimdCalleeSaved a c :=
  simdCalleeSaved_trans h1 (simdCalleeSaved_trans hb ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    h2.d8_eq, h2.d9_eq, h2.d10_eq, h2.d11_eq, h2.d12_eq, h2.d13_eq, h2.d14_eq, h2.d15_eq⟩⟩)

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) : Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold Carbon.Pure.readSlice Arm64.leBytes64; rfl
private theorem ldp_pair_fst (a b : BitVec 64) : word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by rw [readSlice_leBytes64_pair]; simp
private theorem ldp_pair_snd (a b : BitVec 64) : word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by rw [readSlice_leBytes64_pair]; simp
private theorem sp_sub96_sub464_eq (x : BitVec 64) : (x - 96#64) - 0x1d0#64 = x - 560#64 := by
  rw [BitVec.sub_eq_add_neg (x - 96#64), BitVec.sub_eq_add_neg x 96#64, BitVec.sub_eq_add_neg x 560#64, BitVec.add_assoc]; rfl

private def BufInitOwn (block : BitVec 64 → Nat → SepProp) (cap : Nat) (bufPtr : BitVec 64) : SepProp :=
  ⌜cap < 2 ^ 63 ∧ cap * 2 < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 2 = 0 ∧ bufPtr.toNat + cap * 2 ≤ 2 ^ 64⌝ ∗
  (if cap = 0 then emp else ptsToUninit bufPtr (cap * 2) ∗ block bufPtr (cap * 2))
private abbrev BufInit8 (block : BitVec 64 → Nat → SepProp) (N : Nat) (p0 p1 p2 p3 p4 p5 p6 p7 : BitVec 64) : SepProp :=
  BufInitOwn block N p0 ∗ BufInitOwn block N p1 ∗ BufInitOwn block N p2 ∗ BufInitOwn block N p3 ∗
  BufInitOwn block N p4 ∗ BufInitOwn block N p5 ∗ BufInitOwn block N p6 ∗ BufInitOwn block N p7
private abbrev StackSpill4 (spFrame p0 p1 p2 p3 p4 p5 p6 p7 : BitVec 64) : SepProp :=
  ptsTo (spFrame + 0x08#64) .full (leBytes64 p7 ++ leBytes64 p6) ∗ ptsTo (spFrame + 0x18#64) .full (leBytes64 p5 ++ leBytes64 p4) ∗
  ptsTo (spFrame + 0x28#64) .full (leBytes64 p3 ++ leBytes64 p2) ∗ ptsTo (spFrame + 0x38#64) .full (leBytes64 p1 ++ leBytes64 p0)

private theorem stackSpill4_to_uninit (spFrame p0 p1 p2 p3 p4 p5 p6 p7 : BitVec 64) :
    (ptsToUninit spFrame 8 ∗ StackSpill4 spFrame p0 p1 p2 p3 p4 p5 p6 p7 ∗ ptsToUninit (spFrame + 0x48#64) 0x180) ⊢ |==> ptsToUninit spFrame 0x1c8 := by
  dsimp only [StackSpill4]; simp only [sepConj_assoc]
  have lift16 (a x y : BitVec 64) : ptsTo a .full (leBytes64 x ++ leBytes64 y) ⊢ |==> ptsToUninit a 16 := ptsTo_uninit_of_full a _
  have step {A A' B B' : SepProp} (hA : A ⊢ |==> A') (hB : B ⊢ |==> B') : (A ∗ B) ⊢ |==> (A' ∗ B') := Entails.trans (sepConj_mono hA hB) (bupd_sepConj _ _)
  refine Entails.trans (step (bupd_intro _) (step (lift16 _ _ _) (step (lift16 _ _ _) (step (lift16 _ _ _) (step (lift16 _ _ _) (bupd_intro _)))))) (bupd_mono ?_)
  have hm (o n : Nat) (h : o + n ≤ 456) : (ptsToUninit spFrame o ∗ ptsToUninit (spFrame + BitVec.ofNat 64 o) n) = ptsToUninit spFrame (o + n) :=
    (ptsToUninit_add (addr := spFrame) (m := o) (n := n) (by omega)).symm
  rw [← sepConj_assoc, hm 8 16 (by decide), ← sepConj_assoc, hm 24 16 (by decide),
    ← sepConj_assoc, hm 40 16 (by decide), ← sepConj_assoc, hm 56 16 (by decide), hm 72 384 (by decide)]; exact Entails.rfl

private theorem bufInitOwn_zero (block : BitVec 64 → Nat → SepProp) : emp ⊢ BufInitOwn block 0 2#64 :=
  pure_sepConj_intro_left ⟨by decide, by decide, by decide, by decide, by decide⟩ (by simp; sep_cancel)
private theorem bufInitOwn_of_alloc {block : BitVec 64 → Nat → SepProp} {N : Nat} {ptr : BitVec 64}
    (hpos : 1 ≤ N) (hmax : N ≤ 0x80000) (hne : ptr ≠ 0#64) (hal16 : ptr.toNat % 16 = 0) (hbnd : ptr.toNat + 2 * N ≤ 2 ^ 64) :
    (ptsToUninit ptr (2 * N) ∗ block ptr (2 * N)) ⊢ BufInitOwn block N ptr := by
  unfold BufInitOwn; rw [Nat.mul_comm 2 N]; simp only [show N ≠ 0 by omega, ↓reduceIte]; exact pure_sepConj_intro_left ⟨by omega, by omega, hne, by omega, by omega⟩ (by sep_cancel)

private theorem bufInitOwn_pack {block : BitVec 64 → Nat → SepProp} {cap : Nat} {slotPtr bufPtr : BitVec 64} (hslot24 : slotPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
      ptsToU64 (slotPtr + 16#64) .full 0#64 ∗ BufInitOwn block cap bufPtr) ⊢ PointCapOwn block cap slotPtr { value := [] } := by
  refine Entails.trans (by sep_perm : _ ⊢ BufInitOwn block cap bufPtr ∗ (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗ ptsToU64 (slotPtr + 16#64) .full 0#64)) ?_
  unfold BufInitOwn; rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hc63, hc2_63, hne, hal2, hbnd⟩; unfold PointCapOwn; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  by_cases hc0 : cap = 0
  · subst hc0; simp only [↓reduceIte, List.length_nil]; exact pure_sepConj_intro_left ⟨hslot24, Nat.zero_le _, hc63, hc2_63, hne, hal2, hbnd⟩ (by sep_cancel)
  · simp only [hc0, ↓reduceIte, List.length_nil, Nat.zero_mul, Nat.sub_zero, show gf16ListLeBytes [] = [] from rfl, ptsTo_nil, emp_sepConj, BitVec.add_zero]
    exact pure_sepConj_intro_left ⟨hslot24, Nat.zero_le _, hc63, hc2_63, hne, hal2, hbnd⟩ (by sep_cancel)

private theorem pack1_point {block : BitVec 64 → Nat → SepProp} {cap : Nat} {sp : BitVec 64}
    (o0 : Nat) (bufPtr : BitVec 64) (hbnd : (sp + BitVec.ofNat 64 o0).toNat + 24 ≤ 2 ^ 64)
    (o1 o2 : Nat) (h1 : o0 + 8 = o1 := by rfl) (h2 : o0 + 16 = o2 := by rfl) :
    (ptsToU64 (sp + BitVec.ofNat 64 o0) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (sp + BitVec.ofNat 64 o1) .full bufPtr ∗
      ptsToU64 (sp + BitVec.ofNat 64 o2) .full 0#64 ∗ BufInitOwn block cap bufPtr) ⊢ PointCapOwn block cap (sp + BitVec.ofNat 64 o0) { value := [] } := by
  subst h1 h2; simp only [← bv_add_ofNat_add]; exact bufInitOwn_pack hbnd
private abbrev SavedRegsOwn (rb : MachineRegs) : SepProp :=
  ptsTo (rb.sp - 96#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗ ptsTo ((rb.sp - 560#64) + 0x1e0#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo ((rb.sp - 560#64) + 0x1f0#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗ ptsTo ((rb.sp - 560#64) + 0x200#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo ((rb.sp - 560#64) + 0x210#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗ ptsTo ((rb.sp - 560#64) + 0x220#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private theorem reaches_pull_alloc {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B C rest : SepProp} {ptr : BitVec 64} {Q : Prop} {post : BitVec 64 → SepProp}
    (hk : ∀ p : BitVec 64, ptr = p → (p ≠ 0#64 ∧ Q) → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) : Reaches onExit pc (A ∗ B ∗ C ∗ ⌜ptr ≠ 0#64 ∧ Q⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h => hk ptr rfl h)
private theorem reaches_pull_pure_6th {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B C D E rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ rest) post) : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜P⌝ ∗ rest) ⊢ (⌜P⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ rest))) (Reaches.pure_left hk)
private theorem reaches_materialize_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A rest : SepProp} (addr : BitVec 64) (n : Nat) {post : BitVec 64 → SepProp}
    (hk : ∀ bs : List (BitVec 8), bs.length = n → Reaches onExit pc (A ∗ ptsTo addr .full bs ∗ rest) post) : Reaches onExit pc (A ∗ ptsToUninit addr n ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ ptsToUninit addr n ∗ rest) ⊢ (ptsToUninit addr n ∗ (A ∗ rest)))
    (Reaches.materialize_uninit addr n fun bs hbs => Reaches.mono_pre (by sep_perm : (ptsTo addr .full bs ∗ (A ∗ rest)) ⊢ (A ∗ ptsTo addr .full bs ∗ rest)) (hk bs hbs))
private theorem reaches_bupd_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp} {rb : MachineRegs} {P_rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ Q_rest) post) (hb : P_rest ⊢ |==> Q_rest) : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P_rest) post :=
  Reaches.bupd_left (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hb)) (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))) hk

private def uninit16Grid (sp : BitVec 64) (off : Nat) : Nat → SepProp
  | 0 => emp | k + 1 => ptsToUninit (sp + BitVec.ofNat 64 off) 16 ∗ uninit16Grid sp (off + 16) k
private theorem ptsToUninit_eq_grid (sp : BitVec 64) (off k : Nat) (hk : 16 * k ≤ 560) : ptsToUninit (sp + BitVec.ofNat 64 off) (16 * k) = uninit16Grid sp off k := by
  induction k generalizing off with
  | zero => simp [uninit16Grid, ptsToUninit_zero]
  | succ k ih => rw [show 16 * (k + 1) = 16 + 16 * k by omega, ptsToUninit_add (by omega), bv_add_ofNat_add, ih (off + 16) (by omega)]; rfl

private theorem alloc_pure_lem {maxReq : Nat} {cP cS : Nat → Nat} {N physAvail slotsAvail : Nat}
    (hmaxReq : 0x100000 ≤ maxReq) (hN_pos : 1 ≤ N) (hN_max : N ≤ 0x80000)
    (hphys : 16 * cP (2 * N) ≤ physAvail) (hslots : 16 * cS (2 * N) ≤ slotsAvail) (k : Nat) (hk : k < 16) :
    1 ≤ (BitVec.ofNat 64 (2 * N)).toNat ∧ (BitVec.ofNat 64 (2 * N)).toNat ≤ maxReq ∧ (2#64 : BitVec 64).toNat ≤ 16 ∧
      (2#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (2 * N)).toNat ∧ cP (BitVec.ofNat 64 (2 * N)).toNat ≤ physAvail - k * cP (2 * N) ∧
      cS (BitVec.ofNat 64 (2 * N)).toNat ≤ slotsAvail - k * cS (2 * N) := by
  have hto : (BitVec.ofNat 64 (2 * N)).toNat = 2 * N := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hto, show (2#64 : BitVec 64).toNat = 2 from rfl]
  have hp := Nat.mul_le_mul_right (cP (2 * N)) (show k + 1 ≤ 16 by omega)
  have hs := Nat.mul_le_mul_right (cS (2 * N)) (show k + 1 ≤ 16 by omega)
  rw [Nat.add_mul, Nat.one_mul] at hp hs; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option hygiene false in
local macro "pack_headers16_tac" capVal:term : tactic => `(tactic| (
  rw [hrep16]; dsimp only [PointCapSliceOwn, BufInit8]
  simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte,
    hlsr, ← ptsToU64_pair_eq, bv_add_ofNat_add, Nat.reduceAdd, sepConj_emp, sepConj_assoc]
  sep_rw [pack1_point (cap := $capVal) 432 p15 (hb 432) 440 448]; sep_rw [pack1_point (cap := $capVal) 408 p14 (hb 408) 416 424]
  sep_rw [pack1_point (cap := $capVal) 384 p13 (hb 384) 392 400]; sep_rw [pack1_point (cap := $capVal) 360 p12 (hb 360) 368 376]
  sep_rw [pack1_point (cap := $capVal) 336 p11 (hb 336) 344 352]; sep_rw [pack1_point (cap := $capVal) 312 p10 (hb 312) 320 328]
  sep_rw [pack1_point (cap := $capVal) 288 p9 (hb 288) 296 304]; sep_rw [pack1_point (cap := $capVal) 264 p8 (hb 264) 272 280]
  sep_rw [pack1_point (cap := $capVal) 240 p7 (hb 240) 248 256]; sep_rw [pack1_point (cap := $capVal) 216 p6 (hb 216) 224 232]
  sep_rw [pack1_point (cap := $capVal) 192 p5 (hb 192) 200 208]; sep_rw [pack1_point (cap := $capVal) 168 p4 (hb 168) 176 184]
  sep_rw [pack1_point (cap := $capVal) 144 p3 (hb 144) 152 160]; sep_rw [pack1_point (cap := $capVal) 120 p2 (hb 120) 128 136]
  sep_rw [pack1_point (cap := $capVal) 96 p1 (hb 96) 104 112]; sep_rw [pack1_point (cap := $capVal) 72 p0 (hb 72) 80 88]
  sep_cancel))
set_option hygiene false in
local macro "alloc_step_core" pId:ident off1:num off2:num k:num : tactic => `(tactic| (
  have _hv1 := hpl.ven_encode_bytes $off1 (by decide); have _hv2 := hpl.ven_encode_bytes $off2 (by decide)
  sym_call hshim; have hsimd := simdCalleeSaved_of_cs hsimd ‹CalleeSavedPreserved _ _›; sym_steps
  have _hpure_a := alloc_pure_lem hmaxReq hN_pos hN_max hphys hslots $k (by decide)
  have hall := A.alloc_ok (physAvail - $k * cP) (slotsAvail - $k * cS); sym_call hall
  have hsimd := simdCalleeSaved_of_cs hsimd ‹CalleeSavedPreserved _ _›
  refine reaches_pull_alloc fun $pId _hp_eq _hpure => ?_; rcases _hpure with ⟨hne, hal16, _, hbnd⟩
  rw [_hp_eq] at *; clear _hp_eq; rw [hreq_toNat] at hbnd ⊢
  change Reaches _ _ (_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ A.Heap (physAvail - $k * cP - cP) (slotsAvail - $k * cS - cS) ∗ _) _
  rw [Nat.sub_sub, show $k * cP + cP = ($k + 1) * cP by omega, Nat.sub_sub, show $k * cS + cS = ($k + 1) * cS by omega]
  refine Reaches.mono_pre (by sep_rw [bufInitOwn_of_alloc (block := A.Block) hN_pos hN_max hne hal16 hbnd]; exact Entails.rfl) ?_))
set_option hygiene false in
local macro "alloc_spill_one" pId:ident off1:num off2:num k:num : tactic => `(tactic| (
  alloc_step_core $pId $off1 $off2 $k; sym_steps; (try simp only [BitVec.add_assoc]); sym_branch hbr_oom; { exfalso; simp at hbr_oom; exact hne hbr_oom }))
set_option hygiene false in
local macro "alloc_reg_one" pId:ident off1:num off2:num k:num : tactic => `(tactic| (
  alloc_step_core $pId $off1 $off2 $k; sym_branch hbr_oom; { exfalso; simp at hbr_oom; exact hne hbr_oom }; sym_steps))

section EncodeHelpers
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)

private theorem encode_bytes_dist_loop (vecArrPtr : BitVec 64) (dqMsg : Dfrac) (N : Nat) (postGoal : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderEncodeBytesAtom pl) (hN_max : N ≤ 0x80000) :
    ∀ (rem i : Nat) (msgCurPtr : BitVec 64) (rest : List (BitVec 8)) (pts : List Point) (frameR : SepProp) (rb_cur : MachineRegs),
      i + rem + 1 = N → rest.length = 2 * (rem + 1) → msgCurPtr.toNat + rest.length ≤ 2 ^ 64 → pts.length = 16 →
      (∀ p ∈ pts, p.value.length ≤ i) → rb_cur.x20 = msgCurPtr → rb_cur.x22 = BitVec.ofNat 64 i → rb_cur.x23 = BitVec.ofNat 64 N → rb_cur.x24 = 24#64 → rb_cur.x25 = vecArrPtr →
      (∀ rb_done : MachineRegs, rb_done.x19 = rb_cur.x19 → rb_done.x29 = rb_cur.x29 → rb_done.sp = rb_cur.sp → SimdCalleeSaved rb_cur rb_done →
        Reaches onExit (pl.atomAddr polyEncoderEncodeBytesAtom.id + BitVec.ofNat 64 0x29c)
          (ctx ∗ regsOwn rb_done ∗ PointCapSliceOwn A.Block N vecArrPtr (distributeMsgChunksVal i rest pts) ∗ ptsTo msgCurPtr dqMsg rest ∗ frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderEncodeBytesAtom.id + BitVec.ofNat 64 0x310)
        (ctx ∗ regsOwn rb_cur ∗ PointCapSliceOwn A.Block N vecArrPtr pts ∗ ptsTo msgCurPtr dqMsg rest ∗ frameR) postGoal := by
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i msgCurPtr rest pts frameR rb_cur hiN hrest_len hmsg_bnd hpts_len hpts_le hx20 hx22 hx23 hx24 hx25 hdone
    rcases rest with _ | ⟨c0, _ | ⟨c1, tail⟩⟩
    · simp only [List.length_nil] at hrest_len; omega
    · simp only [List.length_cons, List.length_nil] at hrest_len; omega
    · simp only [List.length_cons] at hrest_len; set poly := i % 16; have hpoly_lt : poly < pts.length := by omega
      set pt := pts[poly]'hpoly_lt; set len := pt.value.length; have hlen_le_i : len ≤ i := hpts_le pt (List.getElem_mem hpoly_lt)
      set slotPtr := vecArrPtr + BitVec.ofNat 64 (poly * 24); have hmsg_split := msg_pair_split msgCurPtr dqMsg c0 c1 tail hmsg_bnd
      rw [pointCapSliceOwn_focus A.Block N vecArrPtr pts hpoly_lt, hmsg_split]
      refine Reaches.mono_pre (by sep_perm : _ ⊢ PointCapOwn A.Block N slotPtr pt ∗ (ctx ∗ regsOwn rb_cur ∗
        PointCapSliceOwn A.Block N vecArrPtr (pts.take poly) ∗ PointCapSliceOwn A.Block N (vecArrPtr + BitVec.ofNat 64 ((poly + 1) * 24)) (pts.drop (poly + 1)) ∗
        ptsToU16 msgCurPtr dqMsg (c1 ++ c0) ∗ ptsTo (msgCurPtr + 2#64) dqMsg tail ∗ frameR)) ?_
      unfold PointCapOwn; rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr; rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]
      refine Reaches.pure_left fun ⟨hslot24, _, hN63, hN2_63, hbuf_ne, hbuf_al2, hbuf_bnd⟩ => ?_
      have hN_ne0 : N ≠ 0 := by omega
      simp only [hN_ne0, ↓reduceIte]
      have hbuf_off2 : bufPtr + BitVec.ofNat 64 (len * 2) + 2#64 = bufPtr + BitVec.ofNat 64 ((len + 1) * 2) := by rw [bv_add_ofNat_add, show len * 2 + 2 = (len + 1) * 2 by omega]
      rw [show (N - len) * 2 = 2 + (N - (len + 1)) * 2 by omega, ptsToUninit_add (by omega), hbuf_off2]
      refine Reaches.mono_pre (by sep_perm : _ ⊢ ctx ∗ regsOwn rb_cur ∗ ptsToU64 slotPtr .full (BitVec.ofNat 64 N) ∗
        ptsToU64 (slotPtr + 8#64) .full bufPtr ∗ ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 len) ∗
        ptsToU16 msgCurPtr dqMsg (c1 ++ c0) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (len * 2)) 2 ∗
        (ptsTo bufPtr .full (gf16ListLeBytes pt.value) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 ((len + 1) * 2)) ((N - (len + 1)) * 2) ∗
          A.Block bufPtr (N * 2) ∗ PointCapSliceOwn A.Block N vecArrPtr (pts.take poly) ∗
          PointCapSliceOwn A.Block N (vecArrPtr + BitVec.ofNat 64 ((poly + 1) * 24)) (pts.drop (poly + 1)) ∗ ptsTo (msgCurPtr + 2#64) dqMsg tail ∗ frameR)) ?_
      have hrb_norm : rb_cur = { rb_cur with x20 := msgCurPtr, x22 := BitVec.ofNat 64 i, x23 := BitVec.ofNat 64 N, x24 := 24#64, x25 := vecArrPtr } := by
        cases rb_cur; simp at hx20 hx22 hx23 hx24 hx25; subst hx20 hx22 hx23 hx24 hx25; rfl
      have hand15 : BitVec.ofNat 64 i &&& 15#64 = BitVec.ofNat 64 poly := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          show 15 % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, poly]; omega
      have humaddl : vecArrPtr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 poly)) * BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = slotPtr := by
        dsimp only [slotPtr]; congr 1; apply BitVec.eq_of_toNat_eq; have hp16 : poly < 16 := Nat.mod_lt i (by decide)
        simp only [BitVec.toNat_mul, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : poly < 2 ^ 64), Nat.mod_eq_of_lt (by omega : poly < 2 ^ 32),
          show 24 % 2 ^ 64 = 24 from rfl, show 24 % 2 ^ 32 = 24 from rfl, Nat.mod_eq_of_lt (by omega : poly * 24 < 2 ^ 64)]
      rw [hrb_norm]; sym_steps; simp only [hand15, humaddl]; sym_steps; sym_branch hbr_cap
      · have hlsl1 : (BitVec.ofNat 64 len) <<< 1 = BitVec.ofNat 64 (len * 2) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.shiftLeft_eq, show len * 2 ^ 1 = len * 2 by omega, Nat.mod_eq_of_lt (by omega : len * 2 < 2 ^ 64)]
        rw [← hlsl1]; sym_steps; set gf := GF16.new ((c0.zeroExtend 16 <<< 8) + c1.zeroExtend 16); set pts' := pts.set poly { value := pt.value ++ [gf] }
        have hrev_val : BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 (Arm64.rev16_64 (BitVec.zeroExtend 64 (c1 ++ c0))))) = gf.value := by
          have htr (v : BitVec 64) : BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 v)) = v.truncate 16 := by apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
          have hz : BitVec.zeroExtend 64 (c1 ++ c0) = 0#48 ++ c1 ++ c0 := by
            apply BitVec.eq_of_getLsbD_eq; intro k hk
            simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_zero, hk, decide_true, Bool.true_and]
            by_cases h8 : k < 8
            · simp [h8]
            · by_cases h16 : k < 16; { simp [h8, show k - 8 < 8 ↔ k < 16 by omega, h16] }
              { simp [h8, show k - 8 < 8 ↔ k < 16 by omega, h16, BitVec.getLsbD_of_ge c1 (k - 8) (by omega)] }
          rw [htr, hz, rev16_le16_eq_u16FromBeBytes, u16FromBeBytes_eq_shift_add]; rfl
        have hbytes_snoc : (ptsTo bufPtr .full (gf16ListLeBytes pt.value) ∗ ptsToU16 (bufPtr + BitVec.ofNat 64 (len * 2)) .full gf.value) =
            ptsTo bufPtr .full (gf16ListLeBytes (pt.value ++ [gf])) := by
          rw [gf16ListLeBytes_append, gf16ListLeBytes_cons, gf16ListLeBytes_nil, List.append_nil]
          unfold ptsToU16; rw [ptsTo_append (by rw [gf16ListLeBytes_length]; simp; omega), gf16ListLeBytes_length]
        have hpack_pt : (ptsToU64 slotPtr .full (BitVec.ofNat 64 N) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
            ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 (len + 1)) ∗ ptsTo bufPtr .full (gf16ListLeBytes (pt.value ++ [gf])) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 ((len + 1) * 2)) ((N - (len + 1)) * 2) ∗ A.Block bufPtr (N * 2)) ⊢ PointCapOwn A.Block N slotPtr { value := pt.value ++ [gf] } := by
          unfold PointCapOwn; refine Entails.trans ?_ (sepExists_intro _ bufPtr); simp only [show (pt.value ++ [gf]).length = len + 1 by simp [len], hN_ne0, ↓reduceIte]
          exact pure_sepConj_intro_left ⟨hslot24, by omega, hN63, hN2_63, hbuf_ne, hbuf_al2, hbuf_bnd⟩ (by sep_cancel)
        have hpack_tail : (ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 len + 1#64) ∗
            ptsTo (bufPtr + ((BitVec.ofNat 64 len) <<< 1)) .full (leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 (Arm64.rev16_64 (BitVec.zeroExtend 64 (c1 ++ c0))))))) ∗
            ptsToU64 (slotPtr + 8#64) .full bufPtr ∗ ptsToU64 slotPtr .full (BitVec.ofNat 64 N) ∗ ptsToU16 msgCurPtr dqMsg (c1 ++ c0) ∗
            (ptsTo bufPtr .full (gf16ListLeBytes pt.value) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 ((len + 1) * 2)) ((N - (len + 1)) * 2) ∗ A.Block bufPtr (N * 2) ∗
              PointCapSliceOwn A.Block N vecArrPtr (pts.take poly) ∗ PointCapSliceOwn A.Block N (vecArrPtr + BitVec.ofNat 64 ((poly + 1) * 24)) (pts.drop (poly + 1)) ∗ ptsTo (msgCurPtr + 2#64) dqMsg tail ∗ frameR)) ⊢
            (PointCapSliceOwn A.Block N vecArrPtr pts' ∗ ptsTo (msgCurPtr + 2#64) dqMsg tail ∗ (ptsToU16 msgCurPtr dqMsg (c1 ++ c0) ∗ frameR)) := by
          change (ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 len + 1#64) ∗ ptsToU16 (bufPtr + ((BitVec.ofNat 64 len) <<< 1)) .full _ ∗ _) ⊢ _
          rw [hlsl1, hrev_val, ← @BitVec.ofNat_add 64 len 1, pointCapSliceOwn_set A.Block N vecArrPtr pts hpoly_lt { value := pt.value ++ [gf] }]
          refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufPtr .full (gf16ListLeBytes pt.value) ∗ ptsToU16 (bufPtr + BitVec.ofNat 64 (len * 2)) .full gf.value) ∗
            (ptsToU64 slotPtr .full (BitVec.ofNat 64 N) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗ ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 (len + 1)) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((len + 1) * 2)) ((N - (len + 1)) * 2) ∗ A.Block bufPtr (N * 2)) ∗
            PointCapSliceOwn A.Block N vecArrPtr (pts.take poly) ∗ PointCapSliceOwn A.Block N (vecArrPtr + BitVec.ofNat 64 ((poly + 1) * 24)) (pts.drop (poly + 1)) ∗
            ptsTo (msgCurPtr + 2#64) dqMsg tail ∗ (ptsToU16 msgCurPtr dqMsg (c1 ++ c0) ∗ frameR)) ?_
          rw [hbytes_snoc, ← sepConj_assoc]; sep_rw [hpack_pt]; sep_cancel
        have hdist_step : distributeMsgChunksVal i (c0 :: c1 :: tail) pts = distributeMsgChunksVal (i + 1) tail pts' := by
          (conv_lhs => unfold distributeMsgChunksVal; dsimp only [List.getD]; rw [List.getElem?_eq_getElem hpoly_lt]); rfl
        sym_branch hbr_end
        · clear hrb_norm
          have hi1_eq : i + 1 = N := by
            rw [beq_iff_eq, ← @BitVec.ofNat_add 64 i 1] at hbr_end; have ht := congrArg BitVec.toNat hbr_end
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : N < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)] at ht; omega
          have htail : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
          refine reaches_perm_from_2nd (hdone _ rfl rfl rfl simdCalleeSaved_eq) (Entails.trans hpack_tail ?_)
          subst htail; rw [hdist_step, show distributeMsgChunksVal (i + 1) [] pts' = pts' from rfl, hmsg_split]; sep_perm
        · clear hrb_norm
          have hi1_ne : i + 1 ≠ N := fun he => by rw [beq_eq_false_iff_ne] at hbr_end; exact hbr_end (by rw [← @BitVec.ofNat_add 64 i 1, he])
          have hpts'_le (p : Point) (hp : p ∈ pts') : p.value.length ≤ i + 1 := by
            rcases List.mem_or_eq_of_mem_set hp with hmem | rfl
            · exact Nat.le_trans (hpts_le p hmem) (by omega)
            · simp only [List.length_append, List.length_singleton]; omega
          have hmsg_next : (msgCurPtr + 2#64).toNat + tail.length ≤ 2 ^ 64 := add_ofNat_bound (n1 := 2) (n2 := tail.length) (by simp only [List.length_cons] at hmsg_bnd; omega)
          refine reaches_perm_from_2nd (ih (rem - 1) (by omega) (i + 1) (msgCurPtr + 2#64) tail pts'
            (ptsToU16 msgCurPtr dqMsg (c1 ++ c0) ∗ frameR) _ (by omega) (by omega) hmsg_next (by simp [pts', hpts_len])
            hpts'_le rfl (@BitVec.ofNat_add 64 i 1).symm rfl rfl rfl ?_) hpack_tail
          intro rb_done h19_d h29_d hsp_d hsimd_d
          exact reaches_perm_from_2nd (hdone rb_done h19_d h29_d hsp_d (simdCalleeSaved_trans simdCalleeSaved_eq hsimd_d)) (by rw [hdist_step, hmsg_split]; sep_perm)
      · exfalso; rw [bne_eq_false_iff_eq] at hbr_cap; have ht := congrArg BitVec.toNat hbr_cap
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.mod_eq_of_lt (by omega : N < 2 ^ 64)] at ht; omega

private theorem encode_bytes_finish_29c (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) (pts : List Point)
    (N remP remS : Nat) (rb rb_cur : MachineRegs) (hpl : SpqrPolyEncodeBytesPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderEncodeBytesAtom pl)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hsp_align : rb.sp.toNat % 16 = 0) (hsp_bound : 560 ≤ rb.sp.toNat) (hsret_bnd : sretPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpts_len : pts.length = 16) (heq_val : polyEncodeBytesVal msg = .ok { idx := 0#32, s := .points pts })
    (hx19 : rb_cur.x19 = sretPtr) (hx29 : rb_cur.x29 = rb.sp - 96#64) (hsp_c : rb_cur.sp = rb.sp - 560#64) (hsimd : SimdCalleeSaved rb rb_cur) :
    Reaches onExit (pl.atomAddr polyEncoderEncodeBytesAtom.id + BitVec.ofNat 64 0x29c)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow (rb.sp - 560#64) A.allocStackNeed ∗ ptsToUninit (rb.sp - 560#64) 0x48 ∗ PointCapSliceOwn A.Block N ((rb.sp - 560#64) + 0x48#64) pts ∗
        ptsToUninit ((rb.sp - 560#64) + 0x1c8#64) 8 ∗ SavedRegsOwn rb ∗ ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg ∗ A.Heap remP remS)
      (fun pc => ⌜pc = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp (560 + A.allocStackNeed) ∗ (PolyEncoderEncodeResTag64Own A.Block sretPtr (polyEncodeBytesVal msg) ∗ ptsTo msgPtr dqMsg msg ∗ A.Heap remP remS)) := by
  have hspFrame_toNat : (rb.sp - 560#64).toNat = rb.sp.toNat - 560 := by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; rfl
  have hspFrame_align : (rb.sp - 560#64).toNat % 16 = 0 := by omega
  have hspFrame_bnd : (rb.sp - 560#64).toNat + 560 ≤ 2 ^ 64 := by have := rb.sp.isLt; omega
  have hvec_bnd : ((rb.sp - 560#64) + 0x48#64).toNat + 24 * pts.length ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x48) (n2 := 24 * pts.length) (by rw [hpts_len]; omega)
  have hsret_split : ptsToUninit sretPtr 0x190 = (ptsToUninit (sretPtr + 0x18c#64) 4 ∗ ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 384 ∗ ptsToUninit (sretPtr + 0x188#64) 4) := by
    rw [show (0x190 : Nat) = 8 + (384 + (4 + 4)) from rfl, ptsToUninit_add (addr := sretPtr) (m := 8) (n := 384 + (4 + 4)) (by decide),
      ptsToUninit_add (addr := sretPtr + 8#64) (m := 384) (n := 4 + 4) (by decide), bv_add_ofNat_add, show 8 + 384 = 0x188 from rfl,
      ptsToUninit_add (addr := sretPtr + 0x188#64) (m := 4) (n := 4) (by decide), bv_add_ofNat_add, show 0x188 + 4 = 0x18c from rfl]; sep_perm
  rw [hsret_split]
  refine Reaches.mono_pre (show _ ⊢ (∃ₛ hdrBs : List (BitVec 8), ∃ₛ H : SepProp,
      ⌜hdrBs.length = 24 * pts.length ∧ (∀ dst : BitVec 64, dst.toNat + 24 * pts.length ≤ 2 ^ 64 → (ptsTo dst .full hdrBs ∗ H) ⊢ PointSliceOwn A.Block dst .full pts)⌝ ∗
      ptsTo ((rb.sp - 560#64) + 0x48#64) .full hdrBs ∗ H) ∗ ptsToUninit (sretPtr + 0x18c#64) 4 ∗
      (ctx ∗ regsOwn rb_cur ∗ StackBelow (rb.sp - 560#64) A.allocStackNeed ∗ ptsToUninit (rb.sp - 560#64) 0x48 ∗ ptsToUninit ((rb.sp - 560#64) + 0x1c8#64) 8 ∗
        SavedRegsOwn rb ∗ ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 384 ∗ ptsToUninit (sretPtr + 0x188#64) 4 ∗ ptsTo msgPtr dqMsg msg ∗ A.Heap remP remS) by
    sep_rw [pointCapSliceOwn_reloc pts ((rb.sp - 560#64) + 0x48#64) hvec_bnd]; dsimp only [SavedRegsOwn]; sep_perm) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro hdrBs; rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro H
  rw [sepConj_assoc, sepConj_assoc]; refine Reaches.pure_left fun ⟨hhdr_len, hrec⟩ => ?_; rw [← sepConj_assoc]
  refine reaches_materialize_2nd (sretPtr + 0x18c#64) 4 fun pad1 hpad1 => ?_; rw [hpts_len] at hhdr_len hrec; change hdrBs.length = 384 at hhdr_len
  have hrb_norm : rb_cur = { rb_cur with x19 := sretPtr, x29 := rb.sp - 96#64, sp := rb.sp - 560#64 } := by cases rb_cur; simp at hx19 hx29 hsp_c; subst hx19 hx29 hsp_c; rfl
  rw [hrb_norm]; have _hv2a8 := hpl.ven_encode_bytes 0x2a8 (by decide); sym_steps; simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 384#64) = 384#64 from rfl]
  have hmc_pure : hdrBs.length = (384#64 : BitVec 64).toNat ∧ (sretPtr + 8#64).toNat + (384#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧ ((rb.sp - 560#64) + 0x48#64).toNat + (384#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨hhdr_len, add_ofNat_bound (n1 := 8) (n2 := 384) (by omega), add_ofNat_bound (n1 := 0x48) (n2 := 384) (by omega)⟩
  have hmc := hmemcpy .full hdrBs; have _hcs_init := hsimd.cs; sym_call hmc; refine reaches_pull_pure_6th fun _ => ?_
  dsimp only [SavedRegsOwn]; sym_steps; sym_stack_free; simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret; apply entails_bupd
  rw [heq_val]; dsimp only [PolyEncoderEncodeResTag64Own, PolyEncoderTag64Own]
  simp only [show BitVec.truncate 32 (0#64 : BitVec 64) = 0#32 from rfl]
  sep_rw [hrec (sretPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 384) (by omega))]
  refine Entails.trans ?_ (sepExists_intro _ pad1)
  have hpts_intro : (ptsTo sretPtr .full (leBytes64 0#64) ∗ PointSliceOwn A.Block (sretPtr + 8#64) .full pts) ⊢
      (⌜pts.length = 16⌝ ∗ ptsToU64 sretPtr .full 0#64 ∗ PointSliceOwn A.Block (sretPtr + 8#64) .full pts) :=
    pure_sepConj_intro_left hpts_len (by unfold ptsToU64; sep_cancel)
  exact Entails.trans (by sep_rw [hpts_intro]; unfold ptsToU32; sep_perm)
    (pure_sepConj_intro_left ⟨hsret_bnd, hpad1⟩ Entails.rfl)

set_option maxHeartbeats 400000 in
private theorem encode_bytes_headers_230 (spFrame msgPtr : BitVec 64) (N : Nat) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : BitVec 64)
    (frameR : SepProp) (rb rb_cur : MachineRegs) (postGoal : BitVec 64 → SepProp) (hcode : ctx ⊢ CodeAtomLoaded polyEncoderEncodeBytesAtom pl)
    (hsp_align : spFrame.toNat % 16 = 0) (hsp_bnd : spFrame.toNat + 560 ≤ 2 ^ 64) (hN_max : N ≤ 0x80000)
    (hx20 : rb_cur.x20 = msgPtr) (hx21 : rb_cur.x21 = BitVec.ofNat 64 (2 * N)) (hsp_c : rb_cur.sp = spFrame) (hsimd : SimdCalleeSaved rb rb_cur)
    (hp0 : rb_cur.x9 = p0) (hp1 : rb_cur.x10 = p1) (hp2 : rb_cur.x11 = p2) (hp3 : rb_cur.x12 = p3) (hp4 : rb_cur.x13 = p4) (hp5 : rb_cur.x14 = p5)
    (hp6 : rb_cur.x15 = p6) (hp7 : rb_cur.x16 = p7) (hp8 : rb_cur.x23 = p8) (hp9 : rb_cur.x24 = p9) (hp10 : rb_cur.x25 = p10) (hp11 : rb_cur.x26 = p11)
    (hp12 : rb_cur.x27 = p12) (hp13 : rb_cur.x28 = p13) (hp14 : rb_cur.x22 = p14) (hp15 : rb_cur.x0 = p15)
    (hk_zero : N = 0 → ∀ rb_n : MachineRegs, rb_n.x19 = rb_cur.x19 → rb_n.x29 = rb_cur.x29 → rb_n.sp = spFrame → SimdCalleeSaved rb rb_n →
      Reaches onExit (pl.atomAddr polyEncoderEncodeBytesAtom.id + BitVec.ofNat 64 0x29c)
        (ctx ∗ regsOwn rb_n ∗ ptsToUninit spFrame 0x48 ∗ PointCapSliceOwn A.Block 0 (spFrame + 0x48#64) (List.replicate 16 { value := [] }) ∗ frameR) postGoal)
    (hk_pos : 1 ≤ N → ∀ rb_n : MachineRegs, rb_n.x19 = rb_cur.x19 → rb_n.x20 = msgPtr → rb_n.x22 = 0#64 →
      rb_n.x23 = BitVec.ofNat 64 N → rb_n.x24 = 24#64 → rb_n.x25 = spFrame + 0x48#64 → rb_n.x29 = rb_cur.x29 → rb_n.sp = spFrame → SimdCalleeSaved rb rb_n →
      Reaches onExit (pl.atomAddr polyEncoderEncodeBytesAtom.id + BitVec.ofNat 64 0x310)
        (ctx ∗ regsOwn rb_n ∗ ptsToUninit spFrame 0x48 ∗ PointCapSliceOwn A.Block N (spFrame + 0x48#64) (List.replicate 16 { value := [] }) ∗ frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderEncodeBytesAtom.id + BitVec.ofNat 64 0x230)
      (ctx ∗ regsOwn rb_cur ∗ ptsToUninit spFrame 0x1c8 ∗ BufInit8 A.Block N p0 p1 p2 p3 p4 p5 p6 p7 ∗ BufInit8 A.Block N p8 p9 p10 p11 p12 p13 p14 p15 ∗ frameR) postGoal := by
  have hrb_norm : rb_cur = { rb_cur with
      x0 := p15, x9 := p0, x10 := p1, x11 := p2, x12 := p3, x13 := p4, x14 := p5, x15 := p6, x16 := p7,
      x20 := msgPtr, x21 := BitVec.ofNat 64 (2 * N), x22 := p14, x23 := p8, x24 := p9, x25 := p10,
      x26 := p11, x27 := p12, x28 := p13, sp := spFrame } := by
    cases rb_cur; simp at hx20 hx21 hsp_c hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10 hp11 hp12 hp13 hp14 hp15
    subst hx20 hx21 hsp_c hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10 hp11 hp12 hp13 hp14 hp15; rfl
  rw [show (0x1c8 : Nat) = 0x48 + 16 * 24 from rfl, ptsToUninit_add (by decide), ptsToUninit_eq_grid spFrame 0x48 24 (by decide)]
  dsimp only [uninit16Grid]; simp only [Nat.reduceAdd, sepConj_emp, sepConj_assoc]; rw [hrb_norm]; sym_steps
  have hto2N : (BitVec.ofNat 64 (2 * N)).toNat = 2 * N := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlsr : (BitVec.ofNat 64 (2 * N)) >>> 1 = BitVec.ofNat 64 N := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, hto2N, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : N < 2 ^ 64), Nat.shiftRight_eq_div_pow]; omega
  have hb (k : Nat) (hk : k + 24 ≤ 560 := by decide) : (spFrame + BitVec.ofNat 64 k).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound (n1 := k) (n2 := 24) (by omega)
  have hrep16 : List.replicate 16 ({ value := [] } : Point) =
      [{ value := [] }, { value := [] }, { value := [] }, { value := [] }, { value := [] }, { value := [] }, { value := [] }, { value := [] },
       { value := [] }, { value := [] }, { value := [] }, { value := [] }, { value := [] }, { value := [] }, { value := [] }, { value := [] }] := rfl
  sym_branch hbr_hs
  · clear hrb_norm; have hN_pos : 1 ≤ N := by rw [decide_eq_true_eq, BitVec.le_def, hto2N] at hbr_hs; change 2 ≤ 2 * N at hbr_hs; omega
    sym_steps to 0x310
    have hN_calc : ((BitVec.ofNat 64 (2 * N) - 2#64) >>> 1) + 1#64 = BitVec.ofNat 64 N := by
      apply BitVec.eq_of_toNat_eq
      have hsub : (BitVec.ofNat 64 (2 * N) - 2#64).toNat = 2 * N - 2 := by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hto2N]; change 2 ≤ 2 * N; omega), hto2N]; rfl
      rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, hsub, Nat.shiftRight_eq_div_pow, show (2 * N - 2) / 2 ^ 1 = N - 1 by omega,
        show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : N - 1 + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : N < 2 ^ 64)]; omega
    exact reaches_perm_from_2nd (hk_pos hN_pos _ rfl rfl rfl hN_calc rfl rfl rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) (by pack_headers16_tac N)
  · clear hrb_norm; have hN0 : N = 0 := by rw [decide_eq_false_iff_not, BitVec.le_def, hto2N] at hbr_hs; change ¬ (2 ≤ 2 * N) at hbr_hs; omega
    subst hN0; exact reaches_perm_from_2nd (hk_zero rfl _ rfl rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) (by pack_headers16_tac 0)

set_option maxHeartbeats 400000 in
private theorem encode_bytes_alloc_lo (spFrame : BitVec 64) (N physAvail slotsAvail : Nat)
    (frameR : SepProp) (rb rb_cur : MachineRegs) (postGoal : BitVec 64 → SepProp) (hpl : SpqrPolyEncodeBytesPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderEncodeBytesAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmaxReq : 0x100000 ≤ A.maxReq)
    (hsp_align : spFrame.toNat % 16 = 0) (hsp_bnd : spFrame.toNat + 560 ≤ 2 ^ 64) (hN_pos : 1 ≤ N) (hN_max : N ≤ 0x80000)
    (hphys : 16 * A.allocPhys (2 * N) ≤ physAvail) (hslots : 16 * A.allocSlots (2 * N) ≤ slotsAvail)
    (hx21 : rb_cur.x21 = BitVec.ofNat 64 (2 * N)) (hsp_c : rb_cur.sp = spFrame) (hsimd : SimdCalleeSaved rb rb_cur)
    (hk : ∀ (p0 p1 p2 p3 p4 p5 p6 p7 : BitVec 64) (rb_mid : MachineRegs),
      rb_mid.x19 = rb_cur.x19 → rb_mid.x20 = rb_cur.x20 → rb_mid.x21 = BitVec.ofNat 64 (2 * N) → rb_mid.x29 = rb_cur.x29 → rb_mid.sp = spFrame → SimdCalleeSaved rb rb_mid →
      Reaches onExit (pl.atomAddr polyEncoderEncodeBytesAtom.id + BitVec.ofNat 64 0x120)
        (ctx ∗ regsOwn rb_mid ∗ StackBelow spFrame A.allocStackNeed ∗ ptsToUninit spFrame 8 ∗ StackSpill4 spFrame p0 p1 p2 p3 p4 p5 p6 p7 ∗
          BufInit8 A.Block N p0 p1 p2 p3 p4 p5 p6 p7 ∗ A.Heap (physAvail - 8 * A.allocPhys (2 * N)) (slotsAvail - 8 * A.allocSlots (2 * N)) ∗ frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderEncodeBytesAtom.id + BitVec.ofNat 64 0x60)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame A.allocStackNeed ∗ ptsToUninit spFrame 0x48 ∗ A.Heap physAvail slotsAvail ∗ frameR) postGoal := by
  let cP := A.allocPhys (2 * N); let cS := A.allocSlots (2 * N)
  have hreq_toNat : (BitVec.ofNat 64 (2 * N)).toNat = 2 * N := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrb_norm : rb_cur = { rb_cur with x21 := BitVec.ofNat 64 (2 * N), sp := spFrame } := by cases rb_cur; simp at hx21 hsp_c; subst hx21 hsp_c; rfl
  rw [hrb_norm, show physAvail = physAvail - 0 * cP by omega, show slotsAvail = slotsAvail - 0 * cS by omega]
  alloc_spill_one p0 0x60 0x6c 0; alloc_spill_one p1 0x78 0x84 1; alloc_spill_one p2 0x90 0x9c 2; alloc_spill_one p3 0xa8 0xb4 3
  alloc_spill_one p4 0xc0 0xcc 4; alloc_spill_one p5 0xd8 0xe4 5; alloc_spill_one p6 0xf0 0xfc 6; alloc_spill_one p7 0x108 0x114 7; clear hrb_norm
  exact reaches_perm_from_2nd (hk p0 p1 p2 p3 p4 p5 p6 p7 _ rfl rfl rfl rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq))
    (by dsimp only [StackSpill4, BufInit8]; simp only [← ptsToU64_pair_eq, bv_add_ofNat_add, Nat.reduceAdd]; unfold ptsToU64; sep_cancel)

set_option maxHeartbeats 400000 in
private theorem encode_bytes_alloc_hi1 (spFrame : BitVec 64) (N physAvail slotsAvail : Nat)
    (frameR : SepProp) (rb rb_cur : MachineRegs) (postGoal : BitVec 64 → SepProp) (hpl : SpqrPolyEncodeBytesPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderEncodeBytesAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmaxReq : 0x100000 ≤ A.maxReq)
    (hsp_align : spFrame.toNat % 16 = 0) (hN_pos : 1 ≤ N) (hN_max : N ≤ 0x80000) (hphys : 16 * A.allocPhys (2 * N) ≤ physAvail)
    (hslots : 16 * A.allocSlots (2 * N) ≤ slotsAvail) (hx21 : rb_cur.x21 = BitVec.ofNat 64 (2 * N)) (hsp_c : rb_cur.sp = spFrame) (hsimd : SimdCalleeSaved rb rb_cur)
    (hk : ∀ (p8 p9 p10 p11 : BitVec 64) (rb_m : MachineRegs),
      rb_m.x19 = rb_cur.x19 → rb_m.x20 = rb_cur.x20 → rb_m.x21 = BitVec.ofNat 64 (2 * N) →
      rb_m.x23 = p8 → rb_m.x24 = p9 → rb_m.x25 = p10 → rb_m.x26 = p11 → rb_m.x29 = rb_cur.x29 → rb_m.sp = spFrame → SimdCalleeSaved rb rb_m →
      Reaches onExit (pl.atomAddr polyEncoderEncodeBytesAtom.id + BitVec.ofNat 64 0x180)
        (ctx ∗ regsOwn rb_m ∗ StackBelow spFrame A.allocStackNeed ∗ BufInitOwn A.Block N p8 ∗ BufInitOwn A.Block N p9 ∗
          BufInitOwn A.Block N p10 ∗ BufInitOwn A.Block N p11 ∗ A.Heap (physAvail - 12 * A.allocPhys (2 * N)) (slotsAvail - 12 * A.allocSlots (2 * N)) ∗ frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderEncodeBytesAtom.id + BitVec.ofNat 64 0x120)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame A.allocStackNeed ∗ A.Heap (physAvail - 8 * A.allocPhys (2 * N)) (slotsAvail - 8 * A.allocSlots (2 * N)) ∗ frameR) postGoal := by
  let cP := A.allocPhys (2 * N); let cS := A.allocSlots (2 * N)
  have hreq_toNat : (BitVec.ofNat 64 (2 * N)).toNat = 2 * N := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrb_norm : rb_cur = { rb_cur with x21 := BitVec.ofNat 64 (2 * N), sp := spFrame } := by cases rb_cur; simp at hx21 hsp_c; subst hx21 hsp_c; rfl
  rw [hrb_norm]; alloc_reg_one p8 0x120 0x12c 8; alloc_reg_one p9 0x138 0x144 9; alloc_reg_one p10 0x150 0x15c 10; alloc_reg_one p11 0x168 0x174 11; clear hrb_norm
  exact reaches_perm_from_2nd (hk p8 p9 p10 p11 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) (by sep_perm)

set_option maxHeartbeats 400000 in
private theorem encode_bytes_alloc_hi2 (spFrame p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : BitVec 64)
    (N physAvail slotsAvail : Nat) (frameR : SepProp) (rb rb_cur : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyEncodeBytesPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyEncoderEncodeBytesAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmaxReq : 0x100000 ≤ A.maxReq)
    (hsp_align : spFrame.toNat % 16 = 0) (hsp_bnd : spFrame.toNat + 560 ≤ 2 ^ 64) (hN_pos : 1 ≤ N) (hN_max : N ≤ 0x80000)
    (hphys : 16 * A.allocPhys (2 * N) ≤ physAvail) (hslots : 16 * A.allocSlots (2 * N) ≤ slotsAvail)
    (hx21 : rb_cur.x21 = BitVec.ofNat 64 (2 * N)) (hx23 : rb_cur.x23 = p8) (hx24 : rb_cur.x24 = p9) (hx25 : rb_cur.x25 = p10)
    (hx26 : rb_cur.x26 = p11) (hsp_c : rb_cur.sp = spFrame) (hsimd : SimdCalleeSaved rb rb_cur)
    (hk : ∀ (p12 p13 p14 p15 : BitVec 64) (rb_out : MachineRegs),
      rb_out.x19 = rb_cur.x19 → rb_out.x20 = rb_cur.x20 → rb_out.x21 = BitVec.ofNat 64 (2 * N) → rb_out.x29 = rb_cur.x29 → rb_out.sp = spFrame → SimdCalleeSaved rb rb_out →
      rb_out.x9 = p0 → rb_out.x10 = p1 → rb_out.x11 = p2 → rb_out.x12 = p3 → rb_out.x13 = p4 → rb_out.x14 = p5 → rb_out.x15 = p6 → rb_out.x16 = p7 →
      rb_out.x23 = p8 → rb_out.x24 = p9 → rb_out.x25 = p10 → rb_out.x26 = p11 → rb_out.x27 = p12 → rb_out.x28 = p13 → rb_out.x22 = p14 → rb_out.x0 = p15 →
      Reaches onExit (pl.atomAddr polyEncoderEncodeBytesAtom.id + BitVec.ofNat 64 0x230)
        (ctx ∗ regsOwn rb_out ∗ ptsToUninit spFrame 0x1c8 ∗ BufInit8 A.Block N p0 p1 p2 p3 p4 p5 p6 p7 ∗ BufInit8 A.Block N p8 p9 p10 p11 p12 p13 p14 p15 ∗
          (StackBelow spFrame A.allocStackNeed ∗ A.Heap (physAvail - 16 * A.allocPhys (2 * N)) (slotsAvail - 16 * A.allocSlots (2 * N)) ∗ frameR)) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderEncodeBytesAtom.id + BitVec.ofNat 64 0x180)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame A.allocStackNeed ∗ ptsToUninit spFrame 8 ∗ StackSpill4 spFrame p0 p1 p2 p3 p4 p5 p6 p7 ∗
        ptsToUninit (spFrame + 0x48#64) 0x180 ∗ BufInit8 A.Block N p0 p1 p2 p3 p4 p5 p6 p7 ∗ BufInitOwn A.Block N p8 ∗ BufInitOwn A.Block N p9 ∗
        BufInitOwn A.Block N p10 ∗ BufInitOwn A.Block N p11 ∗ A.Heap (physAvail - 12 * A.allocPhys (2 * N)) (slotsAvail - 12 * A.allocSlots (2 * N)) ∗ frameR) postGoal := by
  let cP := A.allocPhys (2 * N); let cS := A.allocSlots (2 * N)
  have hreq_toNat : (BitVec.ofNat 64 (2 * N)).toNat = 2 * N := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrb_norm : rb_cur = { rb_cur with
      x21 := BitVec.ofNat 64 (2 * N), x23 := p8, x24 := p9, x25 := p10, x26 := p11, sp := spFrame } := by
    cases rb_cur; simp at hx21 hx23 hx24 hx25 hx26 hsp_c; subst hx21 hx23 hx24 hx25 hx26 hsp_c; rfl
  rw [hrb_norm]; dsimp only [StackSpill4, BufInit8]
  alloc_reg_one p12 0x180 0x18c 12; alloc_reg_one p13 0x198 0x1a4 13; alloc_reg_one p14 0x1b0 0x1bc 14
  alloc_step_core p15 0x1c8 0x1d4 15; sym_branch hbr_oom; { exfalso; simp at hbr_oom; exact hne hbr_oom }
  clear hrb_norm; sym_steps to 0x230
  refine reaches_bupd_from_2nd (hk p12 p13 p14 p15 _ rfl rfl rfl rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
  refine Entails.trans (show _ ⊢ (ptsToUninit spFrame 8 ∗ StackSpill4 spFrame p0 p1 p2 p3 p4 p5 p6 p7 ∗ ptsToUninit (spFrame + 0x48#64) 0x180) ∗
      (BufInit8 A.Block N p0 p1 p2 p3 p4 p5 p6 p7 ∗ BufInit8 A.Block N p8 p9 p10 p11 p12 p13 p14 p15 ∗
        (StackBelow spFrame A.allocStackNeed ∗ A.Heap (physAvail - 16 * cP) (slotsAvail - 16 * cS) ∗ frameR)) by dsimp only [StackSpill4, BufInit8]; sep_perm)
    (Entails.trans (sepConj_mono_left _ (stackSpill4_to_uninit spFrame p0 p1 p2 p3 p4 p5 p6 p7)) (bupd_frame_r _ _))

end EncodeHelpers

set_option maxHeartbeats 400000 in
/-- Parametric `AllocIface` `Tag64` atom-level `AbiCallOk` contract for `<PolyEncoder as Encoder>::encode_bytes`. -/
theorem poly_encoder_encode_bytes_unified_tag64_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx) (sretPtr msgPtr : BitVec 64)
    (dqMsg : Dfrac) (msg : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : SpqrPolyEncodeBytesPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyEncoderEncodeBytesAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmaxReq : 0x100000 ≤ A.maxReq) :
    AbiCallOk onExit (pl.atomAddr polyEncoderEncodeBytesAtom.id) ctx
      (polyEncoderEncodeBytesUnifiedTag64Spec A.Heap A.Block A.allocPhys A.allocSlots
        sretPtr msgPtr dqMsg msg physAvail slotsAvail A.allocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [polyEncoderEncodeBytesUnifiedTag64Spec]
  refine reaches_pull_pure_4 fun ⟨hx8, hx0, hx1, hsret_bnd, hmsg_lt64, hmsg_bnd, hphys, hslots⟩ => ?_; subst hx8 hx0; sym_stack_alloc 560
  have hspFrame_toNat : (rb.sp - 560#64).toNat = rb.sp.toNat - 560 := by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; rfl
  have hspFrame_align : (rb.sp - 560#64).toNat % 16 = 0 := by omega
  have hspFrame_bnd : (rb.sp - 560#64).toNat + 560 ≤ 2 ^ 64 := by have := rb.sp.isLt; omega
  sym_steps; simp only [sp_sub96_sub464_eq, bv_add_ofNat_add, Nat.reduceAdd, Nat.add_sub_cancel_left]; sym_branch hbr_odd
  · have hodd_nat : msg.length % 2 = 1 := by
      rw [hx1, BitVec.getLsbD_ofNat] at hbr_odd; simpa only [Nat.reduceLT, decide_true, Bool.true_and, Nat.testBit_zero, decide_eq_true_eq] using hbr_odd
    have hodd : (msg.length % 2 != 0) = true := by simp [hodd_nat]
    have hneven : ¬ (msg.length % 2 = 0) := by omega
    sym_steps; simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl, show BitVec.truncate 8 (0#64 : BitVec 64) = 0#8 from rfl]
    sym_stack_free; simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret; apply entails_bupd
    simp only [polyEncodeBytesVal, hodd, ↓reduceIte, encodeBytesPhysCostGen, encodeBytesSlotsCostGen, hneven, false_and, Nat.sub_zero,
      PolyEncoderEncodeResTag64Own, PolyEncoderErrOwn, polyErrorByte, sepConj_assoc]
    unfold ptsToU64 ptsToU8; exact pure_sepConj_intro_left hsret_bnd (by sep_cancel)
  · have heven : msg.length % 2 = 0 := by
      rw [hx1, BitVec.getLsbD_ofNat] at hbr_odd; simp only [Nat.reduceLT, decide_true, Bool.true_and, Nat.testBit_zero, decide_eq_false_iff_not] at hbr_odd; omega
    have hnot_odd : (msg.length % 2 != 0) = false := by simp [heven]
    sym_steps; sym_branch hbr_ls
    · have hle_max : msg.length ≤ 0x100000 := by simpa only [hx1, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmsg_lt64] using hbr_ls
      have hnot_long : ¬ (msg.length > 0x100000) := by omega
      sym_steps; sym_branch hbr_empty
      · have hlen0 : msg.length = 0 := by rw [beq_iff_eq, hx1] at hbr_empty; have ht := congrArg BitVec.toNat hbr_empty; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmsg_lt64] at ht
        sym_steps to 0x230; rw [show (0x1d0 : Nat) = 0x1c8 + 8 from rfl, ptsToUninit_add (addr := rb.sp - 560#64) (m := 0x1c8) (n := 8) (by decide)]
        have hspawn16 : A.Heap physAvail slotsAvail ⊢ (BufInit8 A.Block 0 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 ∗
            BufInit8 A.Block 0 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 ∗ A.Heap physAvail slotsAvail) := by
          dsimp only [BufInit8]; have hz := bufInitOwn_zero A.Block; iterate 16 (rw [← emp_sepConj (A.Heap _ _)]; sep_rw [hz])
          sep_cancel
        simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl]
        refine reaches_perm_from_2nd (encode_bytes_headers_230 A (rb.sp - 560#64) rb.x0 0
          2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64
          (StackBelow (rb.sp - 560#64) A.allocStackNeed ∗ ptsToUninit ((rb.sp - 560#64) + 0x1c8#64) 8 ∗ SavedRegsOwn rb ∗ ptsToUninit rb.x8 0x190 ∗ ptsTo rb.x0 dqMsg msg ∗ A.Heap physAvail slotsAvail)
          rb _ _ hcode hspFrame_align hspFrame_bnd (by decide) rfl (by rw [hx1, hlen0]) rfl simdCalleeSaved_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (fun _ rb_n h19_n h29_n hsp_n hsimd_n => ?_) (fun h1 => by omega)) (by sep_rw [hspawn16]; dsimp only [SavedRegsOwn, BufInit8]; sep_perm)
        have hmsg_nil : msg = [] := List.eq_nil_of_length_eq_zero hlen0
        have heq_val0 : polyEncodeBytesVal msg = .ok { idx := 0#32, s := .points (List.replicate 16 { value := [] }) } := by subst hmsg_nil; rfl
        simp only [hlen0, encodeBytesPhysCostGen, encodeBytesSlotsCostGen, Nat.lt_irrefl, false_and, and_false, ↓reduceIte, Nat.sub_zero]
        exact reaches_perm_from_2nd (encode_bytes_finish_29c A rb.x8 rb.x0 dqMsg msg (List.replicate 16 { value := [] }) 0
          physAvail slotsAvail rb rb_n hpl hcode hmemcpy hsp hsp_bound hsret_bnd (by simp) heq_val0 h19_n h29_n hsp_n hsimd_n) (by dsimp only [SavedRegsOwn]; sep_cancel)
      · have hpos : 0 < msg.length := by by_contra h0; have hz : msg.length = 0 := by omega
                                         rw [hx1, hz] at hbr_empty; simp at hbr_empty
        let N := msg.length / 2; have hN_pos : 1 ≤ N := by omega
        have hN_max : N ≤ 0x80000 := by omega
        have hmsg_2N : msg.length = 2 * N := by omega
        simp only [encodeBytesPhysCostGen, encodeBytesSlotsCostGen, heven, hpos, hle_max, and_self, ↓reduceIte] at hphys hslots ⊢; rw [hmsg_2N] at hphys hslots ⊢
        rw [show (0x1d0 : Nat) = 0x48 + (0x180 + 8) from rfl, ptsToUninit_add (addr := rb.sp - 560#64) (m := 0x48) (n := 0x180 + 8) (by decide),
          ptsToUninit_add (addr := (rb.sp - 560#64) + 0x48#64) (m := 0x180) (n := 8) (by decide), bv_add_ofNat_add, show 0x48 + 0x180 = 0x1c8 from rfl]
        refine reaches_perm_from_2nd (encode_bytes_alloc_lo A (rb.sp - 560#64) N physAvail slotsAvail
          (ptsToUninit ((rb.sp - 560#64) + 0x48#64) 0x180 ∗ ptsToUninit ((rb.sp - 560#64) + 0x1c8#64) 8 ∗ SavedRegsOwn rb ∗ ptsToUninit rb.x8 0x190 ∗ ptsTo rb.x0 dqMsg msg) rb _ _
          hpl hcode hshim hmaxReq hspFrame_align hspFrame_bnd hN_pos hN_max hphys hslots (by rw [hx1, hmsg_2N]) rfl simdCalleeSaved_eq
          fun p0 p1 p2 p3 p4 p5 p6 p7 rb_mid h19_m h20_m h21_m h29_m hsp_m hsimd_m => ?_) (by dsimp only [SavedRegsOwn]; sep_perm)
        refine reaches_perm_from_2nd (encode_bytes_alloc_hi1 A (rb.sp - 560#64) N physAvail slotsAvail
          (ptsToUninit (rb.sp - 560#64) 8 ∗ StackSpill4 (rb.sp - 560#64) p0 p1 p2 p3 p4 p5 p6 p7 ∗ ptsToUninit ((rb.sp - 560#64) + 0x48#64) 0x180 ∗
            BufInit8 A.Block N p0 p1 p2 p3 p4 p5 p6 p7 ∗ ptsToUninit ((rb.sp - 560#64) + 0x1c8#64) 8 ∗ SavedRegsOwn rb ∗ ptsToUninit rb.x8 0x190 ∗ ptsTo rb.x0 dqMsg msg)
          rb rb_mid _ hpl hcode hshim hmaxReq hspFrame_align hN_pos hN_max hphys hslots h21_m hsp_m hsimd_m
          fun p8 p9 p10 p11 rb_m2 h19_2 h20_2 h21_2 hp8 hp9 hp10 hp11 h29_2 hsp_2 hsimd_2 => ?_) (by dsimp only [StackSpill4, BufInit8, SavedRegsOwn]; sep_perm)
        refine reaches_perm_from_2nd (encode_bytes_alloc_hi2 A (rb.sp - 560#64) p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 N physAvail slotsAvail
          (ptsToUninit ((rb.sp - 560#64) + 0x1c8#64) 8 ∗ SavedRegsOwn rb ∗ ptsToUninit rb.x8 0x190 ∗ ptsTo rb.x0 dqMsg msg)
          rb rb_m2 _ hpl hcode hshim hmaxReq hspFrame_align hspFrame_bnd hN_pos hN_max hphys hslots h21_2 hp8 hp9 hp10 hp11 hsp_2 hsimd_2
          fun p12 p13 p14 p15 rb_out h19_o h20_o h21_o h29_o hsp_o hsimd_o hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8' hp9' hp10' hp11' hp12 hp13 hp14 hp15 => ?_)
          (by dsimp only [StackSpill4, BufInit8, SavedRegsOwn]; sep_perm)
        refine encode_bytes_headers_230 A (rb.sp - 560#64) rb.x0 N p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 _ rb rb_out _
          hcode hspFrame_align hspFrame_bnd hN_max (h20_o.trans (h20_2.trans h20_m)) h21_o hsp_o hsimd_o
          hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8' hp9' hp10' hp11' hp12 hp13 hp14 hp15 (fun h0 => by omega)
          fun _ rb_n h19_n h20_n h22_n h23_n h24_n h25_n h29_n hsp_n hsimd_n => ?_
        refine reaches_perm_from_2nd (encode_bytes_dist_loop A ((rb.sp - 560#64) + 0x48#64) dqMsg N _ hcode hN_max
          (N - 1) 0 rb.x0 msg (List.replicate 16 { value := [] })
          (ptsToUninit (rb.sp - 560#64) 0x48 ∗ StackBelow (rb.sp - 560#64) A.allocStackNeed ∗ ptsToUninit ((rb.sp - 560#64) + 0x1c8#64) 8 ∗
            SavedRegsOwn rb ∗ ptsToUninit rb.x8 0x190 ∗ A.Heap (physAvail - 16 * A.allocPhys (2 * N)) (slotsAvail - 16 * A.allocSlots (2 * N)))
          rb_n (by omega) (by omega) hmsg_bnd (by simp) (by intro p hp; rcases List.mem_replicate.mp hp with ⟨_, rfl⟩; simp)
          h20_n h22_n h23_n h24_n h25_n fun rb_done h19_d h29_d hsp_d hsimd_d => ?_) (by dsimp only [SavedRegsOwn]; sep_perm)
        have heq_valN : polyEncodeBytesVal msg = .ok { idx := 0#32, s := .points (distributeMsgChunksVal 0 msg (List.replicate 16 { value := [] })) } := by
          simp [polyEncodeBytesVal, hnot_odd, hnot_long]
        rw [← hmsg_2N]
        exact reaches_perm_from_2nd (encode_bytes_finish_29c A rb.x8 rb.x0 dqMsg msg
          (distributeMsgChunksVal 0 msg (List.replicate 16 { value := [] })) N
          (physAvail - 16 * A.allocPhys msg.length) (slotsAvail - 16 * A.allocSlots msg.length)
          rb rb_done hpl hcode hmemcpy hsp hsp_bound hsret_bnd
          (distributeMsgChunksVal_length msg 0 _ (by simp)) heq_valN
          (h19_d.trans (h19_n.trans (h19_o.trans (h19_2.trans h19_m)))) (h29_d.trans (h29_n.trans (h29_o.trans (h29_2.trans h29_m))))
          (hsp_d.trans hsp_n) (simdCalleeSaved_trans hsimd_n hsimd_d)) (by rw [hmsg_2N]; dsimp only [SavedRegsOwn]; sep_cancel)
    · have hlong : msg.length > 0x100000 := by simp only [hx1, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmsg_lt64] at hbr_ls; omega
      have hnle : ¬ (msg.length ≤ 0x100000) := by omega
      sym_steps; simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl,
        show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 from rfl]
      sym_stack_free; simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret; apply entails_bupd
      simp only [polyEncodeBytesVal, hnot_odd, Bool.false_eq_true, ↓reduceIte, hlong, encodeBytesPhysCostGen,
        encodeBytesSlotsCostGen, hnle, and_false, Nat.sub_zero, PolyEncoderEncodeResTag64Own, PolyEncoderErrOwn, polyErrorByte, sepConj_assoc]
      unfold ptsToU64 ptsToU8; exact pure_sepConj_intro_left hsret_bnd (by sep_cancel)

/-- Parametric `AllocIface` atom-level `AbiCallOk` contract for `<PolyEncoder as Encoder>::encode_bytes`. -/
theorem poly_encoder_encode_bytes_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx) (sretPtr msgPtr : BitVec 64)
    (dqMsg : Dfrac) (msg : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : SpqrPolyEncodeBytesPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyEncoderEncodeBytesAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmaxReq : 0x100000 ≤ A.maxReq) :
    AbiCallOk onExit (pl.atomAddr polyEncoderEncodeBytesAtom.id) ctx
      (polyEncoderEncodeBytesUnifiedSpec A.Heap A.Block A.allocPhys A.allocSlots
        sretPtr msgPtr dqMsg msg physAvail slotsAvail A.allocStackNeed) := by
  refine AbiCallOk.conseq
    (spec := polyEncoderEncodeBytesUnifiedTag64Spec A.Heap A.Block A.allocPhys A.allocSlots
      sretPtr msgPtr dqMsg msg physAvail slotsAvail A.allocStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (poly_encoder_encode_bytes_unified_tag64_atom_ok A sretPtr msgPtr dqMsg msg physAvail slotsAvail
      hpl hcode hshim hmemcpy hmaxReq)
  dsimp only [polyEncoderEncodeBytesUnifiedTag64Spec, polyEncoderEncodeBytesUnifiedSpec]
  refine sepConj_mono_left _ ?_
  cases hres : polyEncodeBytesVal msg with
  | error e => cases e <;> exact Entails.rfl
  | ok enc =>
    dsimp only [PolyEncoderEncodeResTag64Own, PolyEncoderEncodeResOwn, PolyEncoderTag64Own, PolyEncoderOwn]
    refine sepExists_elim fun pad1 => Entails.trans ?_ (sepExists_intro _ [0#8, 0#8, 0#8, 0#8])
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    refine pure_sepConj_elim_left fun ⟨hbnd, hpad1⟩ => pure_sepConj_intro_left ⟨hbnd, rfl, hpad1⟩ ?_
    have hsplit (v32 : BitVec 32) (v64 : BitVec 64) (heq : leBytes64 v64 = leBytes32 v32 ++ [0#8, 0#8, 0#8, 0#8]) :
        ptsToU64 sretPtr .full v64 = (ptsToU32 sretPtr .full v32 ∗ ptsTo (sretPtr + 4#64) .full [0#8, 0#8, 0#8, 0#8]) := by
      unfold ptsToU64 ptsToU32; rw [heq, ptsTo_append (by simp)]; rfl
    cases enc.s with
    | points pts =>
      dsimp only; rw [hsplit 0#32 0#64 rfl]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗
        (ptsTo (sretPtr + 4#64) .full [0#8, 0#8, 0#8, 0#8] ∗ ptsToU32 (sretPtr + 0x188#64) .full enc.idx ∗
          ptsTo (sretPtr + 0x18c#64) .full pad1 ∗ ptsToU32 sretPtr .full 0#32 ∗ PointSliceOwn A.Block (sretPtr + 8#64) .full pts)) ?_
      exact pure_sepConj_elim_left fun hlen =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl)))
    | polys ps =>
      dsimp only; rw [hsplit 1#32 1#64 rfl]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜ps.length = 16⌝ ∗
        (ptsTo (sretPtr + 4#64) .full [0#8, 0#8, 0#8, 0#8] ∗ ptsToU32 (sretPtr + 0x188#64) .full enc.idx ∗
          ptsTo (sretPtr + 0x18c#64) .full pad1 ∗ ptsToU32 sretPtr .full 1#32 ∗ PolySliceOwn A.Block (sretPtr + 8#64) .full ps)) ?_
      exact pure_sepConj_elim_left fun hlen =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl)))

/-- Atom-level `Tag64` `AbiCallOk` contract for `<PolyEncoder as Encoder>::encode_bytes`. -/
theorem poly_encoder_encode_bytes_tag64_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr msgPtr : BitVec 64)
    (dqMsg : Dfrac) (msg : List (BitVec 8)) (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyEncodeBytesPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyEncoderEncodeBytesAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.atomAddr polyEncoderEncodeBytesAtom.id) ctx
      (polyEncoderEncodeBytesTag64Spec m.Heap m.Block sretPtr msgPtr dqMsg msg physAvail slotsAvail allocSN) :=
  poly_encoder_encode_bytes_unified_tag64_atom_ok hdeps.toAllocIface sretPtr msgPtr dqMsg msg physAvail slotsAvail
    hpl hcode hdeps.shim_ok hdeps.memcpy_ok (show 0x100000 ≤ MAX_MALLOC_REQ by decide)

/-- Exported symbol-level `Tag64` `AbiCallOk` contract for `<PolyEncoder as Encoder>::encode_bytes`. -/
theorem spqr_poly_encoder_encode_bytes_tag64_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr msgPtr : BitVec 64)
    (dqMsg : Dfrac) (msg : List (BitVec 8)) (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyEncodeBytesPlacement pl) (hctx : ctx ⊢ SpqrPolyEncodeBytesCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx
      (polyEncoderEncodeBytesTag64Spec m.Heap m.Block sretPtr msgPtr dqMsg msg physAvail slotsAvail allocSN) := by
  rw [hpl.sym_encode_bytes]
  exact poly_encoder_encode_bytes_tag64_atom_ok m sretPtr msgPtr dqMsg msg physAvail slotsAvail allocSN deallocSN reallocSN hpl hctx hdeps

/-- Atom-level `AbiCallOk` contract for `<PolyEncoder as Encoder>::encode_bytes`. -/
theorem poly_encoder_encode_bytes_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr msgPtr : BitVec 64)
    (dqMsg : Dfrac) (msg : List (BitVec 8)) (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyEncodeBytesPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyEncoderEncodeBytesAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.atomAddr polyEncoderEncodeBytesAtom.id) ctx
      (polyEncoderEncodeBytesSpec m.Heap m.Block sretPtr msgPtr dqMsg msg physAvail slotsAvail allocSN) :=
  poly_encoder_encode_bytes_unified_atom_ok hdeps.toAllocIface sretPtr msgPtr dqMsg msg physAvail slotsAvail
    hpl hcode hdeps.shim_ok hdeps.memcpy_ok (show 0x100000 ≤ MAX_MALLOC_REQ by decide)

/-- Exported symbol-level `AbiCallOk` contract for `<PolyEncoder as Encoder>::encode_bytes`. -/
theorem spqr_poly_encoder_encode_bytes_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr msgPtr : BitVec 64)
    (dqMsg : Dfrac) (msg : List (BitVec 8)) (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyEncodeBytesPlacement pl) (hctx : ctx ⊢ SpqrPolyEncodeBytesCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx
      (polyEncoderEncodeBytesSpec m.Heap m.Block sretPtr msgPtr dqMsg msg physAvail slotsAvail allocSN) := by
  rw [hpl.sym_encode_bytes]
  exact poly_encoder_encode_bytes_atom_ok m sretPtr msgPtr dqMsg msg physAvail slotsAvail allocSN deallocSN reallocSN hpl hctx hdeps

end LibsignalBinary.Proofs.Spqr.PolyEncodeBytes
