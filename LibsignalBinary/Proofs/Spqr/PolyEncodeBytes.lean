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
import ProofLib.VDec
import GeneratedLean.VDec.SpqrPolyEncodeBytesDecomp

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
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU16
  ptsToU32 ptsToU64 ptsToUninit sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left
  sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim bupd_intro
  ptsTo_uninit_of_full ptsToUninit_add ptsTo_append ptsTo_nil)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (GF16 Point PolyEncoder PolynomialError EncodingError NUM_POLYS u16FromBeBytes)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrFlatVecOwn gf16ListLeBytes gf16ListLeBytes_length PointOwn PointSliceOwn PolySliceOwn PolyEncoderOwn
  spqrPolyEncoderEncodeBytesSym)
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
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bs1; rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro H1
    rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro bs2; rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro H2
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

private def BufInitOwn (block : BitVec 64 → Nat → SepProp) (cap : Nat) (bufPtr : BitVec 64) : SepProp :=
  ⌜cap < 2 ^ 63 ∧ cap * 2 < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 2 = 0 ∧ bufPtr.toNat + cap * 2 ≤ 2 ^ 64⌝ ∗
  (if cap = 0 then emp else ptsToUninit bufPtr (cap * 2) ∗ block bufPtr (cap * 2))

private theorem bufInitOwn_zero (block : BitVec 64 → Nat → SepProp) : emp ⊢ BufInitOwn block 0 2#64 :=
  pure_sepConj_intro_left ⟨by decide, by decide, by decide, by decide, by decide⟩ (by simp; sep_cancel)

private theorem bufInitOwn_of_alloc {block : BitVec 64 → Nat → SepProp} {N : Nat} {ptr : BitVec 64}
    (hpos : 1 ≤ N) (hmax : N ≤ 0x80000) (hne : ptr ≠ 0#64) (hal16 : ptr.toNat % 16 = 0) (hbnd : ptr.toNat + 2 * N ≤ 2 ^ 64) :
    (ptsToUninit ptr (2 * N) ∗ block ptr (2 * N)) ⊢ BufInitOwn block N ptr := by
  unfold BufInitOwn; rw [Nat.mul_comm 2 N]; simp only [show N ≠ 0 by omega, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨by omega, by omega, hne, by omega, by omega⟩ (by sep_cancel)

private theorem bufInitOwn_pack {block : BitVec 64 → Nat → SepProp} {cap : Nat} {slotPtr bufPtr : BitVec 64}
    (hslot24 : slotPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
      ptsToU64 (slotPtr + 16#64) .full 0#64 ∗ BufInitOwn block cap bufPtr) ⊢ PointCapOwn block cap slotPtr { value := [] } := by
  refine Entails.trans (by sep_perm : _ ⊢ BufInitOwn block cap bufPtr ∗ (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗ ptsToU64 (slotPtr + 16#64) .full 0#64)) ?_
  unfold BufInitOwn; rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hc63, hc2_63, hne, hal2, hbnd⟩
  unfold PointCapOwn; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  by_cases hc0 : cap = 0
  · subst hc0; simp only [↓reduceIte, List.length_nil]
    exact pure_sepConj_intro_left ⟨hslot24, Nat.zero_le _, hc63, hc2_63, hne, hal2, hbnd⟩ (by sep_cancel)
  · simp only [hc0, ↓reduceIte, List.length_nil, Nat.zero_mul, Nat.sub_zero, show gf16ListLeBytes [] = [] from rfl,
      ptsTo_nil, emp_sepConj, BitVec.add_zero]
    exact pure_sepConj_intro_left ⟨hslot24, Nat.zero_le _, hc63, hc2_63, hne, hal2, hbnd⟩ (by sep_cancel)

private theorem pack2_u64 {block : BitVec 64 → Nat → SepProp} {cap : Nat} {a pA pB : BitVec 64}
    (off : Nat) (hA : (a + BitVec.ofNat 64 off).toNat + 24 ≤ 2 ^ 64)
    (hB : (a + BitVec.ofNat 64 (off + 24)).toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 (a + BitVec.ofNat 64 off) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (a + BitVec.ofNat 64 off + 8#64) .full pA ∗
     ptsToU64 (a + BitVec.ofNat 64 (off + 16)) .full 0#64 ∗
     ptsToU64 (a + BitVec.ofNat 64 (off + 16) + 8#64) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (a + BitVec.ofNat 64 (off + 32)) .full pB ∗
     ptsToU64 (a + BitVec.ofNat 64 (off + 32) + 8#64) .full 0#64 ∗
     BufInitOwn block cap pA ∗ BufInitOwn block cap pB) ⊢
    (PointCapOwn block cap (a + BitVec.ofNat 64 off) { value := [] } ∗
     PointCapOwn block cap (a + BitVec.ofNat 64 (off + 24)) { value := [] }) := by
  have h1 : (a + BitVec.ofNat 64 off) + 16#64 = a + BitVec.ofNat 64 (off + 16) := bv_add_ofNat_add a off 16
  have h2 : a + BitVec.ofNat 64 (off + 16) + 8#64 = a + BitVec.ofNat 64 (off + 24) := bv_add_ofNat_add a (off + 16) 8
  have h3 : (a + BitVec.ofNat 64 (off + 24)) + 8#64 = a + BitVec.ofNat 64 (off + 32) := bv_add_ofNat_add a (off + 24) 8
  have h4 : (a + BitVec.ofNat 64 (off + 24)) + 16#64 = a + BitVec.ofNat 64 (off + 32) + 8#64 := by
    rw [bv_add_ofNat_add, bv_add_ofNat_add]
  rw [← h4, h2, ← h1, ← h3]
  exact Entails.trans (by sep_perm) (sepConj_mono (bufInitOwn_pack (bufPtr := pA) hA) (bufInitOwn_pack (bufPtr := pB) hB))

private theorem pe_uninit_split392 (a : BitVec 64) :
    ptsToUninit a 392 =
      (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 ∗ ptsToUninit (a + 32#64) 16 ∗ ptsToUninit (a + 48#64) 16 ∗
       ptsToUninit (a + 64#64) 16 ∗ ptsToUninit (a + 80#64) 16 ∗ ptsToUninit (a + 96#64) 16 ∗ ptsToUninit (a + 112#64) 16 ∗
       ptsToUninit (a + 128#64) 16 ∗ ptsToUninit (a + 144#64) 16 ∗ ptsToUninit (a + 160#64) 16 ∗ ptsToUninit (a + 176#64) 16 ∗
       ptsToUninit (a + 192#64) 16 ∗ ptsToUninit (a + 208#64) 16 ∗ ptsToUninit (a + 224#64) 16 ∗ ptsToUninit (a + 240#64) 16 ∗
       ptsToUninit (a + 256#64) 16 ∗ ptsToUninit (a + 272#64) 16 ∗ ptsToUninit (a + 288#64) 16 ∗ ptsToUninit (a + 304#64) 16 ∗
       ptsToUninit (a + 320#64) 16 ∗ ptsToUninit (a + 336#64) 16 ∗ ptsToUninit (a + 352#64) 16 ∗ ptsToUninit (a + 368#64) 16 ∗
       ptsToUninit (a + 384#64) 8) := by
  symm
  have hm (k n : Nat) (h : k + n ≤ 392) :
      (ptsToUninit a k ∗ ptsToUninit (a + BitVec.ofNat 64 k) n) = ptsToUninit a (k + n) :=
    (ptsToUninit_add (addr := a) (m := k) (n := n) (by omega)).symm
  iterate 23 (rw [← sepConj_assoc, hm _ 16 (by decide)]; simp only [Nat.reduceAdd])
  exact hm 384 8 (by decide)

private theorem pe_sret_err_split (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 0x190 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗ ptsToUninit (sretPtr + 9#64) 0x187) := by
  rw [show (0x190 : Nat) = 8 + (1 + 0x187) from rfl,
    ptsToUninit_add (addr := sretPtr) (m := 8) (n := 1 + 0x187) (by decide),
    ptsToUninit_add (addr := sretPtr + 8#64) (m := 1) (n := 0x187) (by decide),
    show sretPtr + 8#64 + 1#64 = sretPtr + 9#64 by bv_solve]

private theorem pe_sret_ok_split (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 0x190 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 0x180 ∗
       ptsToUninit (sretPtr + 0x188#64) 4 ∗ ptsToUninit (sretPtr + 0x18c#64) 4) := by
  rw [show (0x190 : Nat) = 8 + (0x180 + (4 + 4)) from rfl,
    ptsToUninit_add (addr := sretPtr) (m := 8) (n := 0x180 + (4 + 4)) (by decide),
    ptsToUninit_add (addr := sretPtr + 8#64) (m := 0x180) (n := 4 + 4) (by decide),
    ptsToUninit_add (addr := sretPtr + 8#64 + 0x180#64) (m := 4) (n := 4) (by decide),
    show sretPtr + 8#64 + 0x180#64 = sretPtr + 0x188#64 by bv_solve,
    show sretPtr + 0x188#64 + 4#64 = sretPtr + 0x18c#64 by bv_solve]

private def peDeadBids : List Nat := [29]
private abbrev peIR := GeneratedLean.VDec.SpqrPolyEncodeBytesDecomp.spqrPolyEncodeBytesIR.markDeadBlocks peDeadBids
private def peLiveOffs : List Nat :=
  [0x60, 0x6c, 0x78, 0x84, 0x90, 0x9c, 0xa8, 0xb4, 0xc0, 0xcc, 0xd8, 0xe4, 0xf0, 0xfc,
   0x108, 0x114, 0x120, 0x12c, 0x138, 0x144, 0x150, 0x15c, 0x168, 0x174, 0x180, 0x18c,
   0x198, 0x1a4, 0x1b0, 0x1bc, 0x1c8, 0x1d4, 0x2a8]

private def peCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl GeneratedLean.VDec.SpqrPolyEncodeBytesDecomp.spqrPolyEncodeBytesMachCFG.symSigs [
    fun s => ∃ pa sa, s = VDec.Lift.abiCallSpec 2 1
      (LibsignalBinary.Proofs.Common.AllocIfaceDefs.unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots pa sa A.allocStackNeed),
    fun s => s = VDec.Lift.abiCallSpec 0 0 rustNoAllocShimSpec,
    fun _ => False,
    fun s => ∃ dq bs, s = VDec.Lift.abiCallSpec 3 1 (memcpyUninitSpec dq bs)
  ]

set_option hygiene false in
local macro "pe_alloc_step" p:ident k:term : tactic =>
  `(tactic| (
    ir_enter; ir_steps
    have hshim_c : (peCallees A).hasCall 1 (VDec.Lift.abiCallSpec 0 0 rustNoAllocShimSpec) := rfl
    ir_call hshim_c
    ir_steps
    have halloc_c : (peCallees A).hasCall 0 (VDec.Lift.abiCallSpec 2 1
        (LibsignalBinary.Proofs.Common.AllocIfaceDefs.unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
          (physAvail - $k * cP) (slotsAvail - $k * cS) A.allocStackNeed)) :=
      ⟨physAvail - $k * cP, slotsAvail - $k * cS, rfl⟩
    ir_call halloc_c with $p
    swap
    · exact ⟨by rw [hreq_toNat]; omega, by rw [hreq_toNat]; omega, by decide,
        by rw [show (BitVec.zeroExtend 64 (2#32 : BitVec 32) : BitVec 64).toNat = 2 from rfl, hreq_toNat]; omega,
        by rw [hreq_toNat]; omega, by rw [hreq_toNat]; omega⟩
    ir_pure_left ⟨hne, h16, _, hbd⟩
    rw [hreq_toNat] at hbd ⊢
    ir_sep_apply (entails_bupd (bufInitOwn_of_alloc (block := A.Block) hN_pos hN_max hne h16 hbd))
    rw [Nat.sub_sub, Nat.sub_sub, show $k * cP + cP = ($k + 1) * cP by omega,
      show $k * cS + cS = ($k + 1) * cS by omega]
    ir_steps; ir_branch hbr_oom
    · exfalso; exact hne (by simpa using hbr_oom)))

set_option maxHeartbeats 600000 in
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
  have hlive_eq : (GeneratedLean.VDec.SpqrPolyEncodeBytesDecomp.spqrPolyEncodeBytesMachCFG.markDeadBlocks peDeadBids).liveCallOffsets = peLiveOffs := by decide
  have hcallees : VDec.Lift.CalleeAbiEnvOn onExit polyEncoderEncodeBytesAtom pl ctx A.allocStackNeed
      GeneratedLean.VDec.SpqrPolyEncodeBytesDecomp.spqrPolyEncodeBytesMachCFG.symSigs (peCallees A)
      (· ∈ (GeneratedLean.VDec.SpqrPolyEncodeBytesDecomp.spqrPolyEncodeBytesMachCFG.markDeadBlocks peDeadBids).liveCallOffsets)
      GeneratedLean.VDec.SpqrPolyEncodeBytesDecomp.spqrPolyEncodeBytesMachCFG.sretSyms := by
    rw [hlive_eq]
    refine VDec.Lift.calleeAbiEnvOn_ofEntries (VDec.Lift.calleeEntriesOkOn_cons ?_ (VDec.Lift.calleeEntriesOkOn_cons ?_
      (VDec.Lift.calleeEntriesOkOn_cons ?_ (VDec.Lift.calleeEntriesOkOn_cons ?_ VDec.Lift.calleeEntriesOkOn_nil))))
    · exact VDec.Lift.calleeEntryOkOn_abi_atOffsets peLiveOffs (symId := 0) (symName := VerifiedLibraries.RustStd.rustAllocSym)
        (argCount := 2) (retCount := 1) rfl hpl.ven_encode_bytes
        (fun _ ⟨pa, sa, hs⟩ => ⟨_, hs, {}, Nat.le_refl _, A.alloc_ok pa sa⟩) (fun _ _ ho _ _ => ho)
    · exact VDec.Lift.calleeEntryOkOn_abi_atOffsets peLiveOffs (symId := 1) (symName := rustNoAllocShimSym)
        (argCount := 0) (retCount := 0) rfl hpl.ven_encode_bytes
        (fun _ hs => ⟨_, hs, {}, Nat.zero_le _, hshim⟩) (fun _ _ ho _ _ => ho)
    · exact VDec.Lift.calleeEntryOkOn_data
    · exact VDec.Lift.calleeEntryOkOn_abi_atOffsets peLiveOffs (symId := 3) (symName := "memcpy")
        (argCount := 3) (retCount := 1) rfl hpl.ven_encode_bytes
        (fun _ ⟨dq, bs, hs⟩ => ⟨_, hs, {}, Nat.zero_le _, hmemcpy dq bs⟩) (fun _ _ ho _ _ => ho)
  refine VDec.Lift.liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_deadBlocks (deadBids := peDeadBids)
    (atom := polyEncoderEncodeBytesAtom)
    (m := GeneratedLean.VDec.SpqrPolyEncodeBytesDecomp.spqrPolyEncodeBytesMachCFG)
    (hints := GeneratedLean.VDec.SpqrPolyEncodeBytesDecomp.spqrPolyEncodeBytesHints)
    (fn := GeneratedLean.VDec.SpqrPolyEncodeBytesDecomp.spqrPolyEncodeBytesIR)
    (callees := peCallees A) (abiSpec := _) (argCount := 2) (retCount := 0) A.allocStackNeed
    hcode GeneratedLean.VDec.SpqrPolyEncodeBytesDecomp.spqrPolyEncodeBytes_decompiled
    (by decide) rfl (by decide) (by decide) (by dsimp only [polyEncoderEncodeBytesUnifiedTag64Spec]; rfl)
    {} hcallees ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  apply VDec.Lift.irFnOkWith_abiSret2; intro ab x8 x0 x1 hab
  have ha392 : (ab 0).toNat + 392 ≤ 2 ^ 64 := Nat.le_trans (hab 0 392 rfl).2 (by decide)
  dsimp only [polyEncoderEncodeBytesUnifiedTag64Spec]
  ir_pure_left ⟨hx8, hx0, hx1, hsret_bnd, hmsg_lt64, hmsg_bnd, hphys, hslots⟩
  subst x8 x0 x1
  let tpost := VDec.Lift.abiCallPostSret (polyEncoderEncodeBytesUnifiedTag64Spec A.Heap A.Block A.allocPhys A.allocSlots
    sretPtr msgPtr dqMsg msg physAvail slotsAvail A.allocStackNeed) [.i64 sretPtr, .i64 msgPtr, .i64 (BitVec.ofNat 64 msg.length)] 0
  let post := fun rv => tpost rv ∗ VDec.IR.allocasUninit ab peIR.allocas 0
  change VDec.IR.IRReaches peIR (peCallees A) ab post 0 _ _ (tailPost := tpost)
  -- Shared B24 -> B25 exit (memcpy 384 header bytes to sret+8, tag 0, idx 0)
  have hB24 : ∀ (pts : List Point) (cap pa sa : Nat), pts.length = 16 →
      polyEncodeBytesVal msg = .ok { idx := 0#32, s := .points pts } →
      pa = physAvail - encodeBytesPhysCostGen A.allocPhys msg.length →
      sa = slotsAvail - encodeBytesSlotsCostGen A.allocSlots msg.length →
      VDec.IR.IRReaches peIR (peCallees A) ab post 24 [.i64 sretPtr]
        (PointCapSliceOwn A.Block cap (ab 0) pts ∗ ptsToUninit (ab 0 + 384#64) 8 ∗
         ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg ∗ A.Heap pa sa) (tailPost := tpost) := by
    intro pts cap pa sa hlen16 heq_val hpa hsa; subst hpa hsa
    ir_sep_apply (entails_bupd (pointCapSliceOwn_reloc pts (ab 0) (by rw [hlen16]; omega)))
    ir_exists hdrBs; ir_exists H; ir_pure_left ⟨hhdr_len, hrec⟩
    rw [hlen16] at hhdr_len
    ir_sep_rw [pe_sret_ok_split sretPtr]
    ir_enter
    have hmc : (peCallees A).hasCall 3 (VDec.Lift.abiCallSpec 3 1 (memcpyUninitSpec .full hdrBs)) := ⟨.full, hdrBs, rfl⟩
    ir_call hmc with rvM
    · ir_steps
      ir_sep_apply (show ptsTo (ab 0) .full hdrBs ⊢ |==> ptsToUninit (ab 0) 384 by
        simpa only [hhdr_len] using ptsTo_uninit_of_full (ab 0) hdrBs)
      ir_sep_rw [← ptsToUninit_add (addr := ab 0) (m := 384) (n := 8) (by decide)]
      refine VDec.IR.IRReaches.materialize_uninit_pre (sretPtr + 0x18c#64) 4 (by sep_frame; exact Entails.rfl) fun pad1 hpad1 => ?_
      ir_enter
      dsimp only [post, tpost, VDec.Lift.abiCallPostSret, polyEncoderEncodeBytesUnifiedTag64Spec, VDec.IR.allocasUninit, peIR,
        GeneratedLean.VDec.SpqrPolyEncodeBytesDecomp.spqrPolyEncodeBytesIR, VDec.IR.IRFn.markDeadBlocks]
      simp only [heq_val, PolyEncoderEncodeResTag64Own, PolyEncoderTag64Own, sepConj_emp]
      have hps := hrec (sretPtr + 8#64) (by rw [hlen16]; exact add_ofNat_bound (n1 := 8) (n2 := 384) (by omega))
      have hpack : (ptsToU64 sretPtr .full 0#64 ∗ PointSliceOwn A.Block (sretPtr + 8#64) .full pts ∗
          ptsToU32 (sretPtr + 0x188#64) .full 0#32 ∗ ptsTo (sretPtr + 0x18c#64) .full pad1) ⊢
          ∃ₛ p1, ⌜sretPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ p1.length = 4⌝ ∗ ptsToU32 (sretPtr + 0x188#64) .full 0#32 ∗
            ptsTo (sretPtr + 0x18c#64) .full p1 ∗ ⌜pts.length = 16⌝ ∗
            ptsToU64 sretPtr .full 0#64 ∗ PointSliceOwn A.Block (sretPtr + 8#64) .full pts := by
        refine Entails.trans ?_ (sepExists_intro _ pad1)
        refine pure_sepConj_intro_left ⟨hsret_bnd, hpad1⟩ ?_
        refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left hlen16 Entails.rfl)))
      sep_rw [hps]; sep_rw [hpack]; sep_perm
    · rw [show (BitVec.zeroExtend 64 (384#32 : BitVec 32) : BitVec 64).toNat = 384 from rfl]
      exact ⟨hhdr_len, add_ofNat_bound (n1 := 8) (n2 := 384) (by omega), by omega⟩
  -- Shared B23 header write + optional distribution loop (B26 -> B28 <-> B27 -> B24)
  have hB23 : ∀ (cap pa sa : Nat) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : BitVec 64),
      msg.length = 2 * cap → cap ≤ 0x80000 →
      pa = physAvail - encodeBytesPhysCostGen A.allocPhys msg.length →
      sa = slotsAvail - encodeBytesSlotsCostGen A.allocSlots msg.length →
      VDec.IR.IRReaches peIR (peCallees A) ab post 23
        [.i64 (BitVec.ofNat 64 msg.length), .i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6,
         .i64 p7, .i64 p8, .i64 p9, .i64 p10, .i64 p11, .i64 p12, .i64 p13, .i64 p14, .i64 p15, .i64 sretPtr, .i64 msgPtr]
        (ptsToUninit (ab 0) 392 ∗
         BufInitOwn A.Block cap p0 ∗ BufInitOwn A.Block cap p1 ∗ BufInitOwn A.Block cap p2 ∗ BufInitOwn A.Block cap p3 ∗
         BufInitOwn A.Block cap p4 ∗ BufInitOwn A.Block cap p5 ∗ BufInitOwn A.Block cap p6 ∗ BufInitOwn A.Block cap p7 ∗
         BufInitOwn A.Block cap p8 ∗ BufInitOwn A.Block cap p9 ∗ BufInitOwn A.Block cap p10 ∗ BufInitOwn A.Block cap p11 ∗
         BufInitOwn A.Block cap p12 ∗ BufInitOwn A.Block cap p13 ∗ BufInitOwn A.Block cap p14 ∗ BufInitOwn A.Block cap p15 ∗
         ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg ∗ A.Heap pa sa) (tailPost := tpost) := by
    intro cap pa sa p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 h2cap hcap_le hpa hsa
    have hlsr1 : BitVec.ofNat 64 msg.length >>> (1 % 64) = BitVec.ofNat 64 cap := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      rw [show (2 ^ (1 % 64) : Nat) = 2 from rfl, Nat.mod_eq_of_lt (by omega : msg.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]; omega
    ir_sep_rw [pe_uninit_split392 (ab 0)]
    ir_enter; ir_steps; rw [hlsr1]
    have hb (k : Nat) (hk : k + 24 ≤ 384) : (ab 0 + BitVec.ofNat 64 k).toNat + 24 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := k) (n2 := 24) (by omega)
    have hpack_pair (off : Nat) (pA pB : BitVec 64) (ho : off + 48 ≤ 384) :=
      pack2_u64 (block := A.Block) (cap := cap) (a := ab 0) (pA := pA) (pB := pB) off (hb off (by omega)) (hb (off + 24) (by omega))
    have hslice16 : (PointCapOwn A.Block cap (ab 0) { value := [] } ∗ PointCapOwn A.Block cap (ab 0 + 24#64) { value := [] } ∗
        PointCapOwn A.Block cap (ab 0 + 48#64) { value := [] } ∗ PointCapOwn A.Block cap (ab 0 + 72#64) { value := [] } ∗
        PointCapOwn A.Block cap (ab 0 + 96#64) { value := [] } ∗ PointCapOwn A.Block cap (ab 0 + 120#64) { value := [] } ∗
        PointCapOwn A.Block cap (ab 0 + 144#64) { value := [] } ∗ PointCapOwn A.Block cap (ab 0 + 168#64) { value := [] } ∗
        PointCapOwn A.Block cap (ab 0 + 192#64) { value := [] } ∗ PointCapOwn A.Block cap (ab 0 + 216#64) { value := [] } ∗
        PointCapOwn A.Block cap (ab 0 + 240#64) { value := [] } ∗ PointCapOwn A.Block cap (ab 0 + 264#64) { value := [] } ∗
        PointCapOwn A.Block cap (ab 0 + 288#64) { value := [] } ∗ PointCapOwn A.Block cap (ab 0 + 312#64) { value := [] } ∗
        PointCapOwn A.Block cap (ab 0 + 336#64) { value := [] } ∗ PointCapOwn A.Block cap (ab 0 + 360#64) { value := [] }) ⊢
        PointCapSliceOwn A.Block cap (ab 0) (List.replicate 16 { value := [] }) := by
      dsimp only [List.replicate, PointCapSliceOwn]
      conv_rhs => simp only [bv_add_ofNat_add, Nat.reduceAdd, sepConj_emp]
      sep_perm
    have hp0 := hpack_pair 0 p2 p0 (by decide); rw [BitVec.add_zero] at hp0; simp only [Nat.reduceAdd] at hp0
    ir_branch hbr_ge2 <;> (
      ir_sep_apply (entails_bupd hp0)
      ir_sep_apply (entails_bupd (by simpa only [Nat.reduceAdd] using hpack_pair 48 p3 p1 (by decide)))
      ir_sep_apply (entails_bupd (by simpa only [Nat.reduceAdd] using hpack_pair 96 p4 p10 (by decide)))
      ir_sep_apply (entails_bupd (by simpa only [Nat.reduceAdd] using hpack_pair 144 p5 p11 (by decide)))
      ir_sep_apply (entails_bupd (by simpa only [Nat.reduceAdd] using hpack_pair 192 p6 p12 (by decide)))
      ir_sep_apply (entails_bupd (by simpa only [Nat.reduceAdd] using hpack_pair 240 p7 p13 (by decide)))
      ir_sep_apply (entails_bupd (by simpa only [Nat.reduceAdd] using hpack_pair 288 p8 p14 (by decide)))
      ir_sep_apply (entails_bupd (by simpa only [Nat.reduceAdd] using hpack_pair 336 p9 p15 (by decide)))
      ir_sep_apply (entails_bupd hslice16))
    · -- msg.length ≥ 2 (cap ≥ 1): B26 -> loop B28 <-> B27 -> B24
      have hcap_pos : 1 ≤ cap := by
        ir_bv at hbr_ge2; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at hbr_ge2
        rw [Nat.mod_eq_of_lt (by omega : msg.length < 2 ^ 64)] at hbr_ge2; omega
      ir_enter
      have hN_eq : (BitVec.ofNat 64 msg.length - 2#64) >>> (1 % 64) + 1#64 = BitVec.ofNat 64 cap := by
        have h2le : (2#64 : BitVec 64) ≤ BitVec.ofNat 64 msg.length := by
          simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : msg.length < 2 ^ 64)]; omega
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le h2le, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_div_pow]
        rw [show (2 ^ (1 % 64) : Nat) = 2 from rfl, Nat.mod_eq_of_lt (by omega : msg.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hN_eq]
      have hloop : ∀ (rem idx : Nat) (pts : List Point),
          idx + rem + 1 = cap → pts.length = 16 → (∀ p ∈ pts, p.value.length ≤ idx) →
          polyEncodeBytesVal msg = .ok { idx := 0#32, s := .points (distributeMsgChunksVal idx (msg.drop (2 * idx)) pts) } →
          VDec.IR.IRReaches peIR (peCallees A) ab post 28
            [.i64 (BitVec.ofNat 64 idx), .i64 (msgPtr + BitVec.ofNat 64 (2 * idx)), .i64 24#64, .i64 (BitVec.ofNat 64 cap), .i64 sretPtr]
            (PointCapSliceOwn A.Block cap (ab 0) pts ∗ ptsTo msgPtr dqMsg (msg.take (2 * idx)) ∗
             ptsTo (msgPtr + BitVec.ofNat 64 (2 * idx)) dqMsg (msg.drop (2 * idx)) ∗
             ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit sretPtr 0x190 ∗ A.Heap pa sa) (tailPost := tpost) := by
        intro rem
        induction rem using Nat.strongRecOn with
        | ind rem ih =>
          intro idx pts hidx hlen16 hpt_le hval
          have htl : (msg.drop (2 * idx)).length = 2 * (cap - idx) := by rw [List.length_drop]; omega
          have hcur_bd : (msgPtr + BitVec.ofNat 64 (2 * idx)).toNat + (msg.drop (2 * idx)).length ≤ 2 ^ 64 :=
            add_ofNat_bound (n1 := 2 * idx) (n2 := (msg.drop (2 * idx)).length) (by rw [List.length_drop]; omega)
          rcases hdrop : msg.drop (2 * idx) with _ | ⟨c0, _ | ⟨c1, tail'⟩⟩
          · rw [hdrop] at htl; simp at htl; omega
          · rw [hdrop] at htl; simp at htl; omega
          rw [hdrop] at htl hcur_bd hval
          have hk_lt : idx % 16 < pts.length := by rw [hlen16]; exact Nat.mod_lt _ (by decide)
          let k := idx % 16; let pt := pts[k]'hk_lt
          have hpt_len : pt.value.length ≤ idx := hpt_le pt (List.getElem_mem hk_lt)
          have hslot_eq : ab 0 + BitVec.zeroExtend 64 ((BitVec.ofNat 64 idx &&& 0xf#64).truncate 32) * BitVec.zeroExtend 64 ((24#64 : BitVec 64).truncate 32) =
              ab 0 + BitVec.ofNat 64 (k * 24) := by
            congr 1; apply BitVec.eq_of_toNat_eq
            have hk16 : idx % 16 < 16 := Nat.mod_lt _ (by decide)
            simp only [BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), show (15 % 2 ^ 64 : Nat) = 2 ^ 4 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod, show (24 % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 : Nat) = 24 from rfl,
              Nat.mod_eq_of_lt (by omega : idx % 16 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx % 16 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : idx % 16 * 24 < 2 ^ 64)]; dsimp only [k]; omega
          ir_sep_rw [msg_pair_split (msgPtr + BitVec.ofNat 64 (2 * idx)) dqMsg c0 c1 tail' hcur_bd]
          ir_sep_rw [pointCapSliceOwn_focus A.Block cap (ab 0) pts hk_lt]
          dsimp only [PointCapOwn]; ir_exists bufPtr
          ir_pure_left ⟨hslot24, hle_cap, hc63, hc2_63, hbuf_ne, hbuf_al2, hbuf_bd⟩
          simp only [show cap ≠ 0 by omega, ↓reduceIte]
          ir_enter; ir_steps; rw [hslot_eq]
          ir_branch hbr_ne
          swap
          · exfalso; simp only [Bool.not_eq_false', beq_iff_eq] at hbr_ne
            have := congrArg BitVec.toNat hbr_ne
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : pts[idx % 16].value.length < 2 ^ 64)] at this
            change pt.value.length = cap at this; omega
          have hu_sp : ptsToUninit (bufPtr + BitVec.ofNat 64 (pt.value.length * 2)) ((cap - pt.value.length) * 2) =
              (ptsToUninit (bufPtr + BitVec.ofNat 64 (pt.value.length * 2)) 2 ∗
               ptsToUninit (bufPtr + BitVec.ofNat 64 ((pt.value.length + 1) * 2)) ((cap - (pt.value.length + 1)) * 2)) := by
            rw [show (cap - pt.value.length) * 2 = 2 + (cap - (pt.value.length + 1)) * 2 by omega,
              ptsToUninit_add (addr := bufPtr + BitVec.ofNat 64 (pt.value.length * 2)) (m := 2) (n := (cap - (pt.value.length + 1)) * 2) (by omega),
              bv_add_ofNat_add, show pt.value.length * 2 + 2 = (pt.value.length + 1) * 2 by omega]
          have hshl1 : BitVec.ofNat 64 pt.value.length <<< (1 % 64) = BitVec.ofNat 64 (pt.value.length * 2) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
            rw [show (2 ^ (1 % 64) : Nat) = 2 from rfl, Nat.mod_eq_of_lt (by omega : pt.value.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : pt.value.length * 2 < 2 ^ 64)]
          ir_sep_rw [hu_sp]; ir_enter; ir_steps; rw [hshl1]; ir_steps
          have hrev : BitVec.truncate 16 (Arm64.rev16_64 (BitVec.zeroExtend 64
              (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (c1 ++ c0)))))) =
              (GF16.new ((c0.zeroExtend 16 <<< 8) + c1.zeroExtend 16)).value := by
            have hz : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (c1 ++ c0)))) = 0#48 ++ c1 ++ c0 := by
              apply BitVec.eq_of_getLsbD_eq; intro i hi
              simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
                BitVec.getLsbD_append, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
              by_cases h8 : i < 8
              · simp [h8, show i < 32 by omega]
              · by_cases h16 : i < 16
                · simp [h8, show i < 32 by omega, show i - 8 < 8 by omega]
                · simp [h8, BitVec.getLsbD_of_ge c1 (i - 8) (by omega)]
            rw [hz, rev16_le16_eq_u16FromBeBytes, u16FromBeBytes_eq_shift_add]; rfl
          let pt' : Point := { value := pt.value ++ [GF16.new ((c0.zeroExtend 16 <<< 8) + c1.zeroExtend 16)] }
          have hbuf_app : (ptsTo bufPtr .full (gf16ListLeBytes pt.value) ∗
              ptsToU16 (bufPtr + BitVec.ofNat 64 (pt.value.length * 2)) .full (BitVec.truncate 16
                (Arm64.rev16_64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (c1 ++ c0)))))))) =
              ptsTo bufPtr .full (gf16ListLeBytes pt'.value) := by
            rw [hrev]; dsimp only [pt']
            rw [gf16ListLeBytes_append, gf16ListLeBytes_cons, gf16ListLeBytes_nil, List.append_nil,
              ptsTo_append (by rw [gf16ListLeBytes_length]; simp [leBytes16]; omega), gf16ListLeBytes_length]; rfl
          have hpt_pack : (ptsToU64 (ab 0 + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 cap) ∗
              ptsToU64 (ab 0 + BitVec.ofNat 64 (k * 24) + 8#64) .full bufPtr ∗
              ptsToU64 (ab 0 + BitVec.ofNat 64 (k * 24) + 16#64) .full (BitVec.ofNat 64 pt.value.length + 1#64) ∗
              ptsTo bufPtr .full (gf16ListLeBytes pt'.value) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((pt.value.length + 1) * 2)) ((cap - (pt.value.length + 1)) * 2) ∗
              A.Block bufPtr (cap * 2)) ⊢ PointCapOwn A.Block cap (ab 0 + BitVec.ofNat 64 (k * 24)) pt' := by
            unfold PointCapOwn; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
            have hpl' : pt'.value.length = pt.value.length + 1 := by simp [pt']
            simp only [show cap ≠ 0 by omega, ↓reduceIte, hpl', BitVec.ofNat_add]
            exact pure_sepConj_intro_left ⟨hslot24, by omega, hc63, hc2_63, hbuf_ne, hbuf_al2, hbuf_bd⟩ (by sep_perm)
          have htake_step : msg.take (2 * (idx + 1)) = msg.take (2 * idx) ++ [c0, c1] := by
            have := List.take_add (l := msg) (i := 2 * idx) (j := 2)
            rw [hdrop] at this; simpa [Nat.mul_add] using this
          have hdrop_step : msg.drop (2 * (idx + 1)) = tail' := by
            have : msg.drop (2 * (idx + 1)) = (msg.drop (2 * idx)).drop 2 := by rw [List.drop_drop, show 2 * idx + 2 = 2 * (idx + 1) by omega]
            rw [this, hdrop]; rfl
          have hmsg_join : (ptsTo msgPtr dqMsg (msg.take (2 * idx)) ∗ ptsToU16 (msgPtr + BitVec.ofNat 64 (2 * idx)) dqMsg (c1 ++ c0)) =
              ptsTo msgPtr dqMsg (msg.take (2 * (idx + 1))) := by
            rw [htake_step, ptsTo_append (by rw [List.length_take_of_le (by omega)]; simp; omega),
              List.length_take_of_le (by omega)]; unfold ptsToU16; rw [leBytes16_append_bytes]
          have hstep_done : idx + 1 = cap →
              VDec.IR.IRReaches peIR (peCallees A) ab post 24 [.i64 sretPtr]
                (PointCapSliceOwn A.Block cap (ab 0) (pts.take k) ∗
                  PointCapOwn A.Block cap (ab 0 + BitVec.ofNat 64 (k * 24)) pt' ∗
                  PointCapSliceOwn A.Block cap (ab 0 + BitVec.ofNat 64 ((k + 1) * 24)) (pts.drop (k + 1)) ∗
                  ptsTo msgPtr dqMsg (msg.take (2 * (idx + 1))) ∗
                  ptsTo (msgPtr + BitVec.ofNat 64 (2 * idx) + 2#64) dqMsg tail' ∗
                  ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit sretPtr 0x190 ∗ A.Heap pa sa) (tailPost := tpost) := by
            intro hdone
            have hnil : tail' = [] := List.eq_nil_of_length_eq_zero (by simp at htl; omega); subst hnil
            have hval' : polyEncodeBytesVal msg = .ok { idx := 0#32, s := .points (pts.set k pt') } := by
              simpa only [distributeMsgChunksVal, List.getD, List.getElem?_eq_getElem hk_lt, Option.getD_some, k, pt, pt'] using hval
            have hmsg_full : msg.take (2 * (idx + 1)) = msg := List.take_of_length_le (by omega)
            refine VDec.IR.IRReaches.conseq ?_ (hB24 (pts.set k pt') cap pa sa (by simp [hlen16]) hval' hpa hsa)
            rw [pointCapSliceOwn_set A.Block cap (ab 0) pts hk_lt pt', ptsTo_nil, hmsg_full]; sep_perm
          have hbr_nat_iff : (BitVec.ofNat 64 cap == BitVec.ofNat 64 idx + 1#64) = true ↔ idx + 1 = cap := by
            rw [beq_iff_eq]; constructor
            · intro h; have := congrArg BitVec.toNat h
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
            · intro h; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          ir_branch hbr_eq
          · -- Done (cap = idx + 1): exit to B24
            have hdone : idx + 1 = cap := hbr_nat_iff.mp hbr_eq
            refine VDec.IR.IRReaches.conseq ?_ (hstep_done hdone)
            sep_rw [Entails.of_eq hbuf_app]; sep_rw [hpt_pack]; sep_rw [Entails.of_eq hmsg_join]; sep_perm
          · -- More chunks (idx + 1 < cap): recurse via ih (rem = rem' + 1)
            have hne : idx + 1 ≠ cap := fun h => by have h1 := hbr_nat_iff.mpr h; simp [h1] at hbr_eq
            cases rem with
            | zero => omega
            | succ rem' =>
              have hpt_le' : ∀ p ∈ pts.set k pt', p.value.length ≤ idx + 1 := by
                intro p hp; rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
                have hj' : j < pts.length := by simpa using hj
                by_cases hjk : j = k
                · subst hjk; simp [pt']; omega
                · rw [List.getElem_set_ne (by omega)]; have := hpt_le pts[j] (List.getElem_mem hj'); omega
              have hval' : polyEncodeBytesVal msg = .ok { idx := 0#32, s := .points (distributeMsgChunksVal (idx + 1) (msg.drop (2 * (idx + 1))) (pts.set k pt')) } := by
                rw [hdrop_step]; simpa only [distributeMsgChunksVal, List.getD, List.getElem?_eq_getElem hk_lt, Option.getD_some, k, pt, pt'] using hval
              rw [show BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) from (BitVec.ofNat_add idx 1).symm,
                bv_add_ofNat_add, show 2 * idx + 2 = 2 * (idx + 1) by omega]
              refine VDec.IR.IRReaches.conseq ?_ (ih rem' (by omega) (idx + 1) (pts.set k pt') (by omega) (by simp [hlen16]) hpt_le' hval')
              rw [pointCapSliceOwn_set A.Block cap (ab 0) pts hk_lt pt', hdrop_step]
              sep_rw [Entails.of_eq hbuf_app]; sep_rw [hpt_pack]; sep_rw [Entails.of_eq hmsg_join]
              rw [show msgPtr + BitVec.ofNat 64 (2 * idx) + (2 : BitVec 64) = msgPtr + BitVec.ofNat 64 (2 * (idx + 1)) by
                rw [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv_add_ofNat_add, show 2 * idx + 2 = 2 * (idx + 1) by omega]]; sep_perm
      have heq_valN : polyEncodeBytesVal msg = .ok { idx := 0#32, s := .points (distributeMsgChunksVal 0 (msg.drop 0) (List.replicate 16 { value := [] })) } := by
        unfold polyEncodeBytesVal
        simp only [List.drop_zero, show (msg.length % 2 != 0) = false by simp [show msg.length % 2 = 0 by omega],
          Bool.false_eq_true, ↓reduceIte, show ¬ (msg.length > 0x100000) by omega]
      have h0 := hloop (cap - 1) 0 (List.replicate 16 { value := [] }) (by omega) (by simp)
        (by intro p hp; rcases List.mem_replicate.mp hp with ⟨_, rfl⟩; simp) heq_valN
      simp only [Nat.mul_zero, BitVec.add_zero, List.take_zero, List.drop_zero, ptsTo_nil, emp_sepConj] at h0
      exact VDec.IR.IRReaches.conseq (by sep_perm) h0
    · -- msg.length < 2 -> cap = 0 -> msg = [] -> B24
      have hcap0 : cap = 0 := by
        ir_bv at hbr_ge2; simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat] at hbr_ge2
        rw [Nat.mod_eq_of_lt (by omega : msg.length < 2 ^ 64)] at hbr_ge2; omega
      have hmsg_nil : msg = [] := List.eq_nil_of_length_eq_zero (by omega)
      have heq_val0 : polyEncodeBytesVal msg = .ok { idx := 0#32, s := .points (List.replicate 16 { value := [] }) } := by
        subst hmsg_nil; rfl
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hB24 (List.replicate 16 { value := [] }) cap pa sa (by simp) heq_val0 hpa hsa)
  -- Shared error exit (B3 / B2 -> B25)
  have hErr (err : PolynomialError) (hval : polyEncodeBytesVal msg = .error (.polynomialError err))
      (hp0 : encodeBytesPhysCostGen A.allocPhys msg.length = 0) (hs0 : encodeBytesSlotsCostGen A.allocSlots msg.length = 0)
      (hbyte : (BitVec.ofNat 32 (polyErrorByte err).toNat).truncate 8 = polyErrorByte err) :
      (ptsToU64 sretPtr .full (BitVec.zeroExtend 64 2#32) ∗
        ptsToU8 (sretPtr + 8#64) .full (BitVec.truncate 8 (BitVec.ofNat 32 (polyErrorByte err).toNat)) ∗
        ptsToUninit (sretPtr + 9#64) 391 ∗ ptsTo msgPtr dqMsg msg ∗ A.Heap physAvail slotsAvail ∗
        VDec.IR.allocasUninit ab peIR.allocas 0) ⊢ post [] := by
    dsimp only [post, tpost, VDec.Lift.abiCallPostSret, polyEncoderEncodeBytesUnifiedTag64Spec, VDec.IR.allocasUninit, peIR,
      GeneratedLean.VDec.SpqrPolyEncodeBytesDecomp.spqrPolyEncodeBytesIR, VDec.IR.IRFn.markDeadBlocks]
    simp only [hval, hp0, hs0, Nat.sub_zero, PolyEncoderEncodeResTag64Own, PolyEncoderErrOwn, sepConj_emp,
      show BitVec.zeroExtend 64 (2#32 : BitVec 32) = 2#64 from rfl, hbyte]
    have herr : (ptsToU64 sretPtr .full 2#64 ∗ ptsToU8 (sretPtr + 8#64) .full (polyErrorByte err) ∗ ptsToUninit (sretPtr + 9#64) 391) ⊢
        ⌜sretPtr.toNat + 0x190 ≤ 2 ^ 64⌝ ∗ ptsToU64 sretPtr .full 2#64 ∗ ptsToU8 (sretPtr + 8#64) .full (polyErrorByte err) ∗
          ptsToUninit (sretPtr + 9#64) (0x190 - 9) := pure_sepConj_intro_left hsret_bnd Entails.rfl
    sep_rw [herr]; sep_perm
  -- B0: odd check
  ir_enter; ir_branch hbr_odd
  · -- B3 -> B25 (odd length error)
    have hodd_nat : msg.length % 2 = 1 := by
      simp only [BitVec.getLsbD_ofNat, Nat.reduceLT, decide_true, Bool.true_and, Nat.testBit_zero, decide_eq_true_eq] at hbr_odd; exact hbr_odd
    have hodd : (msg.length % 2 != 0) = true := by simp [hodd_nat]
    have hneven : ¬ (msg.length % 2 = 0) := by omega
    ir_sep_rw [pe_sret_err_split sretPtr]; ir_enter; ir_steps; ir_enter
    exact Entails.trans (by sep_perm) (hErr .messageLengthEven (by simp [polyEncodeBytesVal, hodd])
      (by simp [encodeBytesPhysCostGen, hneven]) (by simp [encodeBytesSlotsCostGen, hneven]) rfl)
  · -- B1: check msg.length ≤ 0x100000
    have heven : msg.length % 2 = 0 := by
      simp only [BitVec.getLsbD_ofNat, Nat.reduceLT, decide_true, Bool.true_and, Nat.testBit_zero, decide_eq_false_iff_not] at hbr_odd; omega
    have hnot_odd : (msg.length % 2 != 0) = false := by simp [heven]
    ir_enter; ir_branch hbr_ls
    · -- B4: msg.length ≤ 0x100000 -> check msg.length == 0
      have hle_max : msg.length ≤ 0x100000 := by
        ir_bv at hbr_ls
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
          Bool.not_eq_false', beq_iff_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmsg_lt64] at hbr_ls
        rcases hbr_ls with hlt | heq
        · omega
        · have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmsg_lt64] at this; exact Nat.le_of_eq this
      ir_enter; ir_branch hbr_z
      · -- B22: msg.length = 0 -> 16 dangling 2#64 ptrs -> B23
        have hlen0 : msg.length = 0 := by
          have := congrArg BitVec.toNat (by simpa using hbr_z : BitVec.ofNat 64 msg.length = 0#64)
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmsg_lt64] at this
        ir_enter; simp only [show BitVec.zeroExtend 64 (2#32 : BitVec 32) = 2#64 from rfl]
        refine VDec.IR.IRReaches.conseq ?_ (hB23 0 physAvail slotsAvail 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64
          (by omega) (by decide)
          (by simp [hlen0, encodeBytesPhysCostGen]) (by simp [hlen0, encodeBytesSlotsCostGen]))
        simp only [VDec.IR.allocasUninit, GeneratedLean.VDec.SpqrPolyEncodeBytesDecomp.spqrPolyEncodeBytesIR,
          VDec.IR.IRFn.markDeadBlocks, sepConj_emp]
        have hz := bufInitOwn_zero A.Block
        iterate 16 (rw [← emp_sepConj (A.Heap _ _)]; sep_rw [hz])
        sep_perm
      · -- B5..B20: 16 allocations of size msg.length = 2*N -> B21 -> B23
        have hpos : 0 < msg.length := by by_contra h0; have hz : msg.length = 0 := (by omega); simp [hz] at hbr_z
        let N := msg.length / 2; have hN_pos : 1 ≤ N := (by omega)
        have hN_max : N ≤ 0x80000 := (by omega); have hmsg_2N : msg.length = 2 * N := (by omega)
        let cP := A.allocPhys (2 * N); let cS := A.allocSlots (2 * N)
        have hreq_toNat : (BitVec.ofNat 64 msg.length).toNat = 2 * N := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmsg_lt64]; exact hmsg_2N
        simp only [encodeBytesPhysCostGen, encodeBytesSlotsCostGen, hmsg_2N] at hphys hslots
        simp only [show (2 * N) % 2 = 0 by omega, show 0 < 2 * N by omega, show 2 * N ≤ 0x100000 by omega, and_self, ↓reduceIte] at hphys hslots
        rw [show physAvail = physAvail - 0 * cP by omega, show slotsAvail = slotsAvail - 0 * cS by omega]
        pe_alloc_step p0 0; pe_alloc_step p1 1; pe_alloc_step p2 2; pe_alloc_step p3 3
        pe_alloc_step p4 4; pe_alloc_step p5 5; pe_alloc_step p6 6; pe_alloc_step p7 7
        pe_alloc_step p8 8; pe_alloc_step p9 9; pe_alloc_step p10 10; pe_alloc_step p11 11
        pe_alloc_step p12 12; pe_alloc_step p13 13; pe_alloc_step p14 14; pe_alloc_step p15 15
        ir_enter
        refine VDec.IR.IRReaches.conseq ?_ (hB23 N (physAvail - 16 * cP) (slotsAvail - 16 * cS)
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmsg_2N hN_max
          (by simp [encodeBytesPhysCostGen, hmsg_2N, show 0 < N by omega, show 2 * N ≤ 0x100000 by omega, cP])
          (by simp [encodeBytesSlotsCostGen, hmsg_2N, show 0 < N by omega, show 2 * N ≤ 0x100000 by omega, cS]))
        simp only [VDec.IR.allocasUninit, GeneratedLean.VDec.SpqrPolyEncodeBytesDecomp.spqrPolyEncodeBytesIR,
          VDec.IR.IRFn.markDeadBlocks, sepConj_emp]; sep_perm
    · -- B2 -> B25 (messageLengthTooLong error)
      have hlong : msg.length > 0x100000 := by
        ir_bv at hbr_ls; simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmsg_lt64] at hbr_ls
        have hne : msg.length ≠ 0x100000 := fun h => hbr_ls.2 (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmsg_lt64]; exact h))
        omega
      have hnle : ¬ (msg.length ≤ 0x100000) := by omega
      ir_sep_rw [pe_sret_err_split sretPtr]; ir_enter; ir_steps; ir_enter
      exact Entails.trans (by sep_perm) (hErr .messageLengthTooLong (by simp [polyEncodeBytesVal, hnot_odd, hlong])
        (by simp [encodeBytesPhysCostGen, hnle]) (by simp [encodeBytesSlotsCostGen, hnle]) rfl)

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
      refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun hlen =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))))
    | polys ps =>
      dsimp only; rw [hsplit 1#32 1#64 rfl]
      refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun hlen =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))))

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
