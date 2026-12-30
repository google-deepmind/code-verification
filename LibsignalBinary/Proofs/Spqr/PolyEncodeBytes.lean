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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5PolyEncBytesDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `<PolyEncoder as Encoder>::encode_bytes` (`LibsignalBinary.Proofs.Spqr.PolyEncodeBytes`)

Pure totality (`encodeBytes_eq_ok`) and `0-sorry` ARM64 `AbiCallOk` contracts (`poly_encoder_encode_bytes_atom_ok`,
`spqr_poly_encoder_encode_bytes_sym_ok`) for `<PolyDecoder`/`PolyEncoder` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyEncodeBytes

open Arm64
open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64.Process (ProcessOutcome)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU16
  ptsToU32 ptsToU64 ptsToUninit sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left
  sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim bupd_intro
  ptsTo_uninit_of_full ptsToUninit_add ptsTo_append ptsTo_nil)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec)
open CryptoVerification.LibsignalSpqrV1 (GF16 Point PolyEncoder PolynomialError EncodingError NUM_POLYS u16FromBeBytes)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrFlatVecOwn gf16ListLeBytes gf16ListLeBytes_length PointOwn PointSliceOwn PolyEncoderOwn
  spqrPolyEncoderEncodeBytesSym)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderEncodeBytesAtom SpqrPolyExtDeps polyErrorByte PolyEncoderErrOwn
  PolyEncoderEncodeResOwn gf16ListLeBytes_append gf16ListLeBytes_cons gf16ListLeBytes_nil)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderTag64Own)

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

private theorem pull_pure_3rd {A B C : SepProp} {φ : Prop} : (A ∗ B ∗ (⌜φ⌝ ∗ C)) ⊢ (⌜φ⌝ ∗ (A ∗ B ∗ C)) := by
  rw [← sepConj_assoc B, AtomSep.sepConj_comm B ⌜φ⌝, sepConj_assoc,
      ← sepConj_assoc A, AtomSep.sepConj_comm A ⌜φ⌝, sepConj_assoc]
  exact Entails.rfl
private theorem pointCapSliceOwn_reloc {block : BitVec 64 → Nat → SepProp} {cap : Nat} (pts : List Point) (src : BitVec 64) (hsrc : src.toNat + 24 * pts.length ≤ 2 ^ 64) :
    PointCapSliceOwn block cap src pts ⊢ ∃ₛ hdrBs : List (BitVec 8), ∃ₛ H : SepProp,
      ⌜hdrBs.length = 24 * pts.length ∧ (∀ dst : BitVec 64, dst.toNat + 24 * pts.length ≤ 2 ^ 64 → (ptsTo dst .full hdrBs ∗ H) ⊢ PointSliceOwn block dst .full pts)⌝ ∗ ptsTo src .full hdrBs ∗ H := by
  induction pts generalizing src with
  | nil =>
    dsimp only [PointCapSliceOwn]; refine Entails.trans ?_ (sepExists_intro _ []); refine Entails.trans ?_ (sepExists_intro _ emp)
    refine pure_sepConj_intro_left ⟨rfl, fun _ _ => by simp only [ptsTo_nil, PointSliceOwn, sepConj_emp]; exact Entails.rfl⟩ (by rw [ptsTo_nil, sepConj_emp]; exact Entails.rfl)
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

private theorem bufInitOwn_zero_4 (block : BitVec 64 → Nat → SepProp) :
    emp ⊢ BufInitOwn block 0 2#64 ∗ BufInitOwn block 0 2#64 ∗ BufInitOwn block 0 2#64 ∗ BufInitOwn block 0 2#64 := by
  have hz := bufInitOwn_zero block
  have h2 : emp ⊢ BufInitOwn block 0 2#64 ∗ BufInitOwn block 0 2#64 :=
    Entails.trans (Entails.of_eq (emp_sepConj emp).symm) (sepConj_mono hz hz)
  exact Entails.trans (Entails.of_eq (emp_sepConj emp).symm)
    (Entails.trans (sepConj_mono h2 h2) (Entails.of_eq (sepConj_assoc _ _ _)))

private theorem bufInitOwn_zero_16 (block : BitVec 64 → Nat → SepProp) :
    emp ⊢ (BufInitOwn block 0 2#64 ∗ BufInitOwn block 0 2#64 ∗ BufInitOwn block 0 2#64 ∗ BufInitOwn block 0 2#64) ∗
      (BufInitOwn block 0 2#64 ∗ BufInitOwn block 0 2#64 ∗ BufInitOwn block 0 2#64 ∗ BufInitOwn block 0 2#64) ∗
      (BufInitOwn block 0 2#64 ∗ BufInitOwn block 0 2#64 ∗ BufInitOwn block 0 2#64 ∗ BufInitOwn block 0 2#64) ∗
      (BufInitOwn block 0 2#64 ∗ BufInitOwn block 0 2#64 ∗ BufInitOwn block 0 2#64 ∗ BufInitOwn block 0 2#64) := by
  have h4 := bufInitOwn_zero_4 block
  have h8 := Entails.trans (Entails.of_eq (emp_sepConj emp).symm) (sepConj_mono h4 h4)
  exact Entails.trans (Entails.of_eq (emp_sepConj emp).symm)
    (Entails.trans (sepConj_mono h8 h8) (Entails.of_eq (sepConj_assoc _ _ _)))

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

private theorem pack1_u64 {block : BitVec 64 → Nat → SepProp} {cap : Nat} {a p : BitVec 64}
    (off : Nat) (h : (a + BitVec.ofNat 64 off).toNat + 24 ≤ 2 ^ 64) :
    (ptsTo (a + BitVec.ofNat 64 off) .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
     ptsTo (a + BitVec.ofNat 64 (off + 8)) .full (leBytes64 p) ∗
     ptsTo (a + BitVec.ofNat 64 (off + 16)) .full (leBytes64 0#64) ∗
     BufInitOwn block cap p) ⊢ PointCapOwn block cap (a + BitVec.ofNat 64 off) { value := [] } := by
  rw [← bv_add_ofNat_add a off 8, ← bv_add_ofNat_add a off 16]
  exact bufInitOwn_pack h

private theorem pe_uninit_split464 (a : BitVec 64) :
    ptsToUninit a 464 = (ptsToUninit a 72 ∗ ptsToUninit (a + 72#64) 384 ∗ ptsToUninit (a + 456#64) 8) := by
  rw [show (464 : Nat) = 72 + (384 + 8) from rfl,
    ptsToUninit_add (addr := a) (m := 72) (n := 384 + 8) (by decide),
    ptsToUninit_add (addr := a + 72#64) (m := 384) (n := 8) (by decide),
    show a + 72#64 + 384#64 = a + 456#64 by bv_solve]

private theorem pe_uninit_split72_8 (a : BitVec 64) :
    ptsToUninit a 72 =
      (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8 ∗ ptsToUninit (a + 24#64) 8 ∗
       ptsToUninit (a + 32#64) 8 ∗ ptsToUninit (a + 40#64) 8 ∗ ptsToUninit (a + 48#64) 8 ∗
       ptsToUninit (a + 56#64) 8 ∗ ptsToUninit (a + 64#64) 8) := by
  symm
  have hm (k : Nat) (h : k + 8 ≤ 72) : (ptsToUninit a k ∗ ptsToUninit (a + BitVec.ofNat 64 k) 8) = ptsToUninit a (k + 8) :=
    (ptsToUninit_add (addr := a) (m := k) (n := 8) (by omega)).symm
  iterate 7 (rw [← sepConj_assoc, hm _ (by decide)]; simp only [Nat.reduceAdd])
  exact hm 64 (by decide)

private theorem pe_uninit_split384_8 (a : BitVec 64) :
    ptsToUninit (a + 72#64) 384 =
      (ptsToUninit (a + 72#64) 8 ∗ ptsToUninit (a + 80#64) 8 ∗ ptsToUninit (a + 88#64) 8 ∗ ptsToUninit (a + 96#64) 8 ∗
       ptsToUninit (a + 104#64) 8 ∗ ptsToUninit (a + 112#64) 8 ∗ ptsToUninit (a + 120#64) 8 ∗ ptsToUninit (a + 128#64) 8 ∗
       ptsToUninit (a + 136#64) 8 ∗ ptsToUninit (a + 144#64) 8 ∗ ptsToUninit (a + 152#64) 8 ∗ ptsToUninit (a + 160#64) 8 ∗
       ptsToUninit (a + 168#64) 8 ∗ ptsToUninit (a + 176#64) 8 ∗ ptsToUninit (a + 184#64) 8 ∗ ptsToUninit (a + 192#64) 8 ∗
       ptsToUninit (a + 200#64) 8 ∗ ptsToUninit (a + 208#64) 8 ∗ ptsToUninit (a + 216#64) 8 ∗ ptsToUninit (a + 224#64) 8 ∗
       ptsToUninit (a + 232#64) 8 ∗ ptsToUninit (a + 240#64) 8 ∗ ptsToUninit (a + 248#64) 8 ∗ ptsToUninit (a + 256#64) 8 ∗
       ptsToUninit (a + 264#64) 8 ∗ ptsToUninit (a + 272#64) 8 ∗ ptsToUninit (a + 280#64) 8 ∗ ptsToUninit (a + 288#64) 8 ∗
       ptsToUninit (a + 296#64) 8 ∗ ptsToUninit (a + 304#64) 8 ∗ ptsToUninit (a + 312#64) 8 ∗ ptsToUninit (a + 320#64) 8 ∗
       ptsToUninit (a + 328#64) 8 ∗ ptsToUninit (a + 336#64) 8 ∗ ptsToUninit (a + 344#64) 8 ∗ ptsToUninit (a + 352#64) 8 ∗
       ptsToUninit (a + 360#64) 8 ∗ ptsToUninit (a + 368#64) 8 ∗ ptsToUninit (a + 376#64) 8 ∗ ptsToUninit (a + 384#64) 8 ∗
       ptsToUninit (a + 392#64) 8 ∗ ptsToUninit (a + 400#64) 8 ∗ ptsToUninit (a + 408#64) 8 ∗ ptsToUninit (a + 416#64) 8 ∗
       ptsToUninit (a + 424#64) 8 ∗ ptsToUninit (a + 432#64) 8 ∗ ptsToUninit (a + 440#64) 8 ∗ ptsToUninit (a + 448#64) 8) := by
  symm
  have hm (k : Nat) (h : k + 8 ≤ 384) :
      (ptsToUninit (a + 72#64) k ∗ ptsToUninit (a + BitVec.ofNat 64 (72 + k)) 8) = ptsToUninit (a + 72#64) (k + 8) := by
    rw [show a + BitVec.ofNat 64 (72 + k) = (a + 72#64) + BitVec.ofNat 64 k by rw [← bv_add_ofNat_add]]
    exact (ptsToUninit_add (addr := a + 72#64) (m := k) (n := 8) (by omega)).symm
  iterate 46 (rw [← sepConj_assoc, hm _ (by decide)]; simp only [Nat.reduceAdd])
  exact hm 376 (by decide)

private theorem pe_bupd_pair {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) := ProofLib.Core.V5.bupd_pair h1 h2

private theorem pe_reclaim_spills72 (a q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 64) :
    (ptsToUninit a 8 ∗
     ptsTo (a + 8#64) .full (leBytes64 q7) ∗ ptsTo (a + 16#64) .full (leBytes64 q6) ∗
     ptsTo (a + 24#64) .full (leBytes64 q5) ∗ ptsTo (a + 32#64) .full (leBytes64 q4) ∗
     ptsTo (a + 40#64) .full (leBytes64 q3) ∗ ptsTo (a + 48#64) .full (leBytes64 q2) ∗
     ptsTo (a + 56#64) .full (leBytes64 q1) ∗ ptsTo (a + 64#64) .full (leBytes64 q0)) ⊢ |==> ptsToUninit a 72 := by
  have hu (addr v : BitVec 64) : ptsTo addr .full (leBytes64 v) ⊢ |==> ptsToUninit addr 8 :=
    ptsTo_uninit_of_full addr (leBytes64 v)
  refine Entails.trans (pe_bupd_pair (bupd_intro _)
    (pe_bupd_pair (hu _ _) (pe_bupd_pair (hu _ _)
    (pe_bupd_pair (hu _ _) (pe_bupd_pair (hu _ _)
    (pe_bupd_pair (hu _ _) (pe_bupd_pair (hu _ _)
    (pe_bupd_pair (hu _ _) (hu _ _))))))))) (AtomSep.bupd_mono ?_)
  rw [pe_uninit_split72_8 a]; exact Entails.rfl

private theorem pe_sep_lcomm (A B C : SepProp) : (A ∗ B ∗ C) = (B ∗ A ∗ C) := by
  rw [← sepConj_assoc, AtomSep.sepConj_comm A B, sepConj_assoc]

private theorem pe_sep_pull3 (A B C D : SepProp) : (A ∗ B ∗ C ∗ D) = (C ∗ A ∗ B ∗ D) := by
  rw [pe_sep_lcomm B C, pe_sep_lcomm A C]

private theorem pe_sep_pull4 (A B C D E : SepProp) : (A ∗ B ∗ C ∗ D ∗ E) = (D ∗ A ∗ B ∗ C ∗ E) := by
  rw [pe_sep_lcomm C D, pe_sep_lcomm B D, pe_sep_lcomm A D]

private theorem pe_sep_pull5 (A B C D E F : SepProp) : (A ∗ B ∗ C ∗ D ∗ E ∗ F) = (E ∗ A ∗ B ∗ C ∗ D ∗ F) := by
  rw [pe_sep_lcomm D E, pe_sep_lcomm C E, pe_sep_lcomm B E, pe_sep_lcomm A E]

private theorem pe_bswap16_eq (c0 c1 : BitVec 8) :
    let w32 : BitVec 32 := BitVec.truncate 32 (BitVec.zeroExtend 64 (c1 ++ c0))
    BitVec.truncate 16 (((w32 &&& 0x00ff00ff#32) <<< 8) ||| ((w32 >>> 8) &&& 0x00ff00ff#32)) =
    (GF16.new ((c0.zeroExtend 16 <<< 8) + c1.zeroExtend 16)).value := by
  dsimp only [GF16.new]
  rw [← u16FromBeBytes_eq_shift_add]
  unfold u16FromBeBytes
  bv_solve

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

open ProofLib.V4 (Val Op V4Fn V4CallSpec SymId AllocaId)
open ProofLib.Arm64.V4 (Arm64AtomHints Arm64EnvCtx arm64V4Arch callConvToCallSig? fnUsesTlsBase
  AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidFn wpProgCall)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall fnSpecAt_of_abiCallOk_gpr allocaRes_extract_bounds
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1)

private def peLiveOffs : List Nat :=
  [0x60, 0x6c, 0x78, 0x84, 0x90, 0x9c, 0xa8, 0xb4, 0xc0, 0xcc, 0xd8, 0xe4, 0xf0, 0xfc,
   0x108, 0x114, 0x120, 0x12c, 0x138, 0x144, 0x150, 0x15c, 0x168, 0x174, 0x180, 0x18c,
   0x198, 0x1a4, 0x1b0, 0x1bc, 0x1c8, 0x1d4, 0x2a8]

private abbrev peHints : Arm64AtomHints :=
  GeneratedLean.VDec.SpqrV5PolyEncBytesDecomp.spqrPolyEncBytes_hints

private abbrev peFn1 : V4Fn :=
  GeneratedLean.VDec.SpqrV5PolyEncBytesDecomp.spqrPolyEncBytes_l1

private abbrev peFn : V4Fn :=
  GeneratedLean.VDec.SpqrV5PolyEncBytesDecomp.spqrPolyEncBytes_l1

private theorem peFn1_no_tls : fnUsesTlsBase peFn1 = false := rfl

private theorem pe_live_veneers_loaded {pl : LinkPlacement} (hpl : SpqrPolyEncodeBytesPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded polyEncoderEncodeBytesAtom peHints pl := by
  have hall : polyEncoderEncodeBytesAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if peHints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then peLiveOffs.contains r.offset else true
      else true) = true := by decide
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have h1 := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  have hl : peHints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hlive with ⟨b, hb, hnd, hle, hlt⟩
    exact List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hle, hlt]⟩
  simp only [hk, hl, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at h1
  exact hpl.ven_encode_bytes r.offset h1

private def peShimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)

private def peAllocPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (pa sa : Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [sz, al] =>
    ⌜1 ≤ sz.toNat ∧ sz.toNat ≤ A.maxReq ∧ al.toNat ≤ 16 ∧ al.toNat ≤ sz.toNat ∧
      A.allocPhys sz.toNat ≤ pa ∧ A.allocSlots sz.toNat ≤ sa⌝ ∗ A.Heap pa sa
  | _ => ⌜False⌝

private def peAllocPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (pa sa : Nat) (xs rs : List (BitVec 64)) : SepProp :=
  match xs, rs with
  | [sz, _], [ptr] =>
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + sz.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr sz.toNat ∗ A.Block ptr sz.toNat ∗
    A.Heap (pa - A.allocPhys sz.toNat) (sa - A.allocSlots sz.toNat)
  | _, _ => ⌜False⌝

private def peAllocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1 (peAllocPre A pa sa) (peAllocPost A pa sa)

private def peMemcpyPre (dq : Dfrac) (bs : List (BitVec 8)) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [dst, src, len] =>
    ⌜bs.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst len.toNat ∗ ptsTo src dq bs
  | _ => ⌜False⌝

private def peMemcpyPost (dq : Dfrac) (bs : List (BitVec 8)) (xs rs : List (BitVec 64)) : SepProp :=
  match xs, rs with
  | [dst, src, _], [r0] => ptsTo dst .full bs ∗ ptsTo src dq bs ∗ ⌜r0 = dst⌝
  | _, _ => ⌜False⌝

private def peMemcpyV4Spec (dq : Dfrac) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1 (peMemcpyPre dq bs) (peMemcpyPost dq bs)

private def peSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr VerifiedLibraries.RustStd.rustAllocSym
  | 2 => pl.symAddr "memcpy"
  | 3 => pl.symAddr "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf4GF16E8grow_oneBS_"
  | _ => pl.atomAddr polyEncoderEncodeBytesAtom.id

private def peStackOf (allocSN : Nat) : SymId → Nat
  | 1 => allocSN
  | 4 => 0x230 + allocSN
  | _ => 0

private def peExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) : Arm64EnvCtx where
  symAddr := peSymAddr pl
  callConvs := GeneratedLean.VDec.SpqrV5PolyEncBytesDecomp.spqrPolyEncBytes_ccTable
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧ spec = peShimV4Spec) ∨
    (sym = 1 ∧ cc = 2 ∧ ∃ pa sa, spec = peAllocV4Spec A pa sa) ∨
    (sym = 2 ∧ cc = 3 ∧ ∃ dq bs, spec = peMemcpyV4Spec dq bs)
  callsInd := fun _ _ _ => False

private def peProg : MidProg :=
  MidProg.add MidProg.empty 4 { fn := peFn, cc := 0, abPred := fun _ => True }

private theorem peExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    Arm64ExtSound onExit ctx (peExt A) (peStackOf A.allocStackNeed) .sysv := by
  intro sym ccId cc sig spec hCall hCc hSig
  dsimp only [peExt] at hCall hCc
  rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, pa, sa, rfl⟩ | ⟨rfl, rfl, dq, bs, rfl⟩
  · have hcc_eq : cc = ProofLib.Arm64.V4.aapcs64CallConv 0 0 0 0 false := by
      have : GeneratedLean.VDec.SpqrV5PolyEncBytesDecomp.spqrPolyEncBytes_ccTable.lookup 1 = some (ProofLib.Arm64.V4.aapcs64CallConv 0 0 0 0 false) := rfl
      rw [hCc] at this; exact Option.some.inj this
    subst hcc_eq; simp only [peStackOf] at hSig
    have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv := by
      have : callConvToCallSig? (ProofLib.Arm64.V4.aapcs64CallConv 0 0 0 0 false) 0 .sysv = some (AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv) := rfl
      rw [hSig] at this; exact Option.some.inj this
    subst hsig_eq
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  · have hcc_eq : cc = ProofLib.Arm64.V4.aapcs64CallConv 2 1 0 0 false := by
      have : GeneratedLean.VDec.SpqrV5PolyEncBytesDecomp.spqrPolyEncBytes_ccTable.lookup 2 = some (ProofLib.Arm64.V4.aapcs64CallConv 2 1 0 0 false) := rfl
      rw [hCc] at this; exact Option.some.inj this
    subst hcc_eq; simp only [peStackOf] at hSig
    have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 2 1 A.allocStackNeed .sysv := by
      have : callConvToCallSig? (ProofLib.Arm64.V4.aapcs64CallConv 2 1 0 0 false) A.allocStackNeed .sysv = some (AtomSep.ABI.V2.CallSig.c 2 1 A.allocStackNeed .sysv) := rfl
      rw [hSig] at this; exact Option.some.inj this
    subst hsig_eq
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (A.alloc_ok pa sa)
  · have hcc_eq : cc = ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false := by
      have : GeneratedLean.VDec.SpqrV5PolyEncBytesDecomp.spqrPolyEncBytes_ccTable.lookup 3 = some (ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false) := rfl
      rw [hCc] at this; exact Option.some.inj this
    subst hcc_eq; simp only [peStackOf] at hSig
    have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv := by
      have : callConvToCallSig? (ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false) 0 .sysv = some (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) := rfl
      rw [hSig] at this; exact Option.some.inj this
    subst hsig_eq
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hmemcpy dq bs)

private theorem peLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (hpl : SpqrPolyEncodeBytesPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyEncoderEncodeBytesAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    Arm64ProgLinked onExit ctx peProg (peExt A) (peStackOf A.allocStackNeed) .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty (peExtSound A hshim hmemcpy))
    (cc := GeneratedLean.VDec.SpqrV5PolyEncBytesDecomp.spqrPolyEncBytes_cc) rfl ?_
  intro envCtx hSym hInd hConvs hCalls
  have hven : ctx ⊢ AtomLiveVeneersLoaded polyEncoderEncodeBytesAtom peHints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (pe_live_veneers_loaded hpl)
  have hLower1 : ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr polyEncoderEncodeBytesAtom.id) ctx envCtx
      GeneratedLean.VDec.SpqrV5PolyEncBytesDecomp.spqrPolyEncBytes_cc
      (peHints.frameSize + A.allocStackNeed) .sysv
      (ProofLib.Arm64.V4.FrameChunksAbLayout peHints.frameSize peHints.chunks) peFn1 := by
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
      onExit polyEncoderEncodeBytesAtom pl ctx
      GeneratedLean.VDec.SpqrV5PolyEncBytesDecomp.spqrPolyEncBytes_ccTable
      GeneratedLean.VDec.SpqrV5PolyEncBytesDecomp.spqrPolyEncBytes_cc
      peHints peFn1 envCtx A.allocStackNeed (fun d => peStackOf A.allocStackNeed d.sym)
      rfl (fun _ h => h) peFn1_no_tls hcode hven GeneratedLean.VDec.SpqrV5PolyEncBytesDecomp.spqrPolyEncBytes_atom_ok ?_ ?_ ?_ (fun _ => 0) ?_ ?_ ?_
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.zero_le _
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact Nat.le_refl _
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact Nat.zero_le _
          · exact False.elim (List.not_mem_nil hd)
    · intro desc calleeCc sig spec hmem hcc hsig hcall
      have hfl : desc.flavor = .sysv := by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · rfl
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · rfl
          · rcases List.mem_cons.mp hmem with rfl | hmem
            · rfl
            · exact False.elim (List.not_mem_nil hmem)
      have haddr : pl.resolveTarget desc.target desc.addend = (peExt A).symAddr desc.sym := by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, peExt, peSymAddr, rustNoAllocShimSym]
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, peExt, peSymAddr, VerifiedLibraries.RustStd.rustAllocSym]
          · rcases List.mem_cons.mp hmem with rfl | hmem
            · simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, peExt, peSymAddr]
            · exact False.elim (List.not_mem_nil hmem)
      have hnw : pl.isUndefWeakTarget desc.target = false := by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · rfl
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · rfl
          · rcases List.mem_cons.mp hmem with rfl | hmem
            · rfl
            · exact False.elim (List.not_mem_nil hmem)
      rw [haddr]; rw [hfl] at hsig
      exact ⟨hnw, hCalls desc.sym desc.ccId calleeCc sig spec hcc hsig hcall⟩
    · intro d hd; exact False.elim (List.not_mem_nil hd)
    · intro d hd; exact False.elim (List.not_mem_nil hd)
    · intro _ _ _ _ _ hd; exact False.elim (List.not_mem_nil hd)
    · intro d hd; exact False.elim (List.not_mem_nil hd)
  have hLower1' := hLower1.forget
  exact ProofLib.Arm64.V5.arm64NoTpidr_to_with hLower1'

private abbrev peKpost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) : List Val → SepProp := fun _ =>
  |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep peFn.allocas ab ∗
    PolyEncoderEncodeResTag64Own A.Block sretPtr (polyEncodeBytesVal msg) ∗ ptsTo msgPtr dqMsg msg ∗
    A.Heap (physAvail - encodeBytesPhysCostGen A.allocPhys msg.length)
           (slotsAvail - encodeBytesSlotsCostGen A.allocSlots msg.length))

private theorem pe_b24_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (hsret_bnd : sretPtr.toNat + 0x190 ≤ 2 ^ 64) (ha464 : (ab 0).toNat + 464 ≤ 2 ^ 64)
    (R72 : SepProp) (hR72 : R72 ⊢ |==> ptsToUninit (ab 0) 72)
    (pts : List Point) (cap pa sa : Nat) (hlen16 : pts.length = 16)
    (heq_val : polyEncodeBytesVal msg = .ok { idx := 0#32, s := .points pts })
    (hpa : pa = physAvail - encodeBytesPhysCostGen A.allocPhys msg.length)
    (hsa : sa = slotsAvail - encodeBytesSlotsCostGen A.allocSlots msg.length) :
    (PointCapSliceOwn A.Block cap (ab 0 + 72#64) pts ∗ R72 ∗ ptsToUninit (ab 0 + 456#64) 8 ∗
     ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg ∗ A.Heap pa sa) ⊢
    ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (peExt A) { tlsBase := 0#64 } peFn ab
      (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
      (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
      (fun o _ => onExit o) 24 [.int .w64 sretPtr] := by
  subst hpa hsa
  have ha384 : (ab 0 + 72#64).toNat + 384 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 72) (n2 := 384) (by omega)
  refine Entails.trans (sepConj_mono_left _ (pointCapSliceOwn_reloc pts (ab 0 + 72#64) (by rw [hlen16]; omega))) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun hdrBs => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hhdr_len, hrec⟩ => ?_
  rw [hlen16] at hhdr_len
  rw [pe_sret_ok_split sretPtr]
  prog_enter; prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (sretPtr + 0x18c#64) 4 ∗
    (ptsTo (ab 0 + 72#64) .full hdrBs ∗ H ∗ R72 ∗ ptsToUninit (ab 0 + 456#64) 8 ∗
     ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 0x180 ∗ ptsToUninit (sretPtr + 0x188#64) 4 ∗
     ptsTo msgPtr dqMsg msg ∗ A.Heap (physAvail - encodeBytesPhysCostGen A.allocPhys msg.length)
       (slotsAvail - encodeBytesSlotsCostGen A.allocSlots msg.length))) ?_
  refine (ProofLib.Arm64.V5.instElimUninitArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _).1 (sretPtr + 0x18c#64) 4 _ fun pad1 hpad1 => ?_
  change (ptsTo (sretPtr + 0x18c#64) .full pad1 ∗ _) ⊢ _
  refine wpProgOps_call_ext_gpr1 (P := peProg) (ext := peExt A)
    (xs := [sretPtr + 8#64, ab 0 + 72#64, 384#64])
    (preFn := peMemcpyPre .full hdrBs) (postFn := peMemcpyPost .full hdrBs)
    (F := H ∗ R72 ∗ ptsToUninit (ab 0 + 456#64) 8 ∗
      ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 0x188#64) 4 ∗ ptsTo (sretPtr + 0x18c#64) .full pad1 ∗
      ptsTo msgPtr dqMsg msg ∗ A.Heap (physAvail - encodeBytesPhysCostGen A.allocPhys msg.length)
        (slotsAvail - encodeBytesSlotsCostGen A.allocSlots msg.length))
    rfl (Or.inr (Or.inr ⟨rfl, rfl, .full, hdrBs, rfl⟩)) rfl rfl ?_ ?_
  · dsimp only [peMemcpyPre]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by simpa using hhdr_len,
      add_ofNat_bound (n1 := 8) (n2 := 384) (by omega), by simpa using ha384⟩ Entails.rfl))
    sep_perm
  · intro rvM
    dsimp only [peMemcpyPost]
    prog_steps_block
    prog_steps_block
    dsimp only [peKpost]
    rw [show ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep peFn.allocas ab =
      (⌜(ab 0).toNat + 464 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 464 ∗ emp) from rfl]
    simp only [heq_val, PolyEncoderEncodeResTag64Own, PolyEncoderTag64Own, sepConj_emp]
    have hreclaim : (R72 ∗ ptsTo (ab 0 + 72#64) .full hdrBs ∗ ptsToUninit (ab 0 + 456#64) 8) ⊢
        |==> (⌜(ab 0).toNat + 464 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 464) := by
      refine Entails.trans (pe_bupd_pair hR72
        (pe_bupd_pair
          (show ptsTo (ab 0 + 72#64) .full hdrBs ⊢ |==> ptsToUninit (ab 0 + 72#64) 384 by
            simpa only [hhdr_len] using ptsTo_uninit_of_full (ab 0 + 72#64) hdrBs)
          (bupd_intro _))) (AtomSep.bupd_mono ?_)
      refine pure_sepConj_intro_left ha464 ?_
      rw [pe_uninit_split464 (ab 0)]; exact Entails.rfl
    have hps := hrec (sretPtr + 8#64) (by rw [hlen16]; exact add_ofNat_bound (n1 := 8) (n2 := 384) (by omega))
    refine Entails.trans (by sep_perm : _ ⊢
        (R72 ∗ ptsTo (ab 0 + 72#64) .full hdrBs ∗ ptsToUninit (ab 0 + 456#64) 8) ∗
        (ptsTo (sretPtr + 8#64) .full hdrBs ∗ H) ∗
        ptsTo (sretPtr + 0x18c#64) .full pad1 ∗
        ptsToU64 sretPtr .full 0#64 ∗ ptsToU32 (sretPtr + 0x188#64) .full 0#32 ∗
        ptsTo msgPtr dqMsg msg ∗ A.Heap (physAvail - encodeBytesPhysCostGen A.allocPhys msg.length)
          (slotsAvail - encodeBytesSlotsCostGen A.allocSlots msg.length) ∗ ⌜rvM = sretPtr + 8#64⌝) ?_
    refine Entails.trans (sepConj_mono hreclaim (sepConj_mono hps Entails.rfl)) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    have hpack : (ptsToU64 sretPtr .full 0#64 ∗ PointSliceOwn A.Block (sretPtr + 8#64) .full pts ∗
        ptsToU32 (sretPtr + 0x188#64) .full 0#32 ∗ ptsTo (sretPtr + 0x18c#64) .full pad1) ⊢
        ∃ₛ p1, ⌜sretPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ p1.length = 4⌝ ∗ ptsToU32 (sretPtr + 0x188#64) .full 0#32 ∗
          ptsTo (sretPtr + 0x18c#64) .full p1 ∗ ⌜pts.length = 16⌝ ∗
          ptsToU64 sretPtr .full 0#64 ∗ PointSliceOwn A.Block (sretPtr + 8#64) .full pts := by
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      refine pure_sepConj_intro_left ⟨hsret_bnd, hpad1⟩ ?_
      refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hlen16 Entails.rfl)))
    sep_rw [hpack]; sep_cancel

private theorem pe_load64 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {A : AllocIface onExit pl ctx} {ab : AllocaId → BitVec 64} {addrVar : ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P F : SepProp} {a v : BitVec 64}
    (hPull : P = (ptsTo a .full (leBytes64 v) ∗ F))
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = a)
    (hCont : P ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (peExt A) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 v :: env) k) :
    P ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (peExt A) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.load .w64 addrVar :: rest) env k := by
  refine ProofLib.Core.V5.wpOps_load_ptsTo_pulled_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
    hPull hAddr rfl ?_
  rw [ProofLib.V4.Tactics.val_decodeLE_w64]; exact hCont

private theorem pe_store16_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {A : AllocIface onExit pl ctx} {ab : AllocaId → BitVec 64} {addrVar valVar : ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P F : SepProp} {a : BitVec 64} {v : BitVec 16}
    (hPull : P = (ptsToUninit a 2 ∗ F))
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = a)
    (hVal : ProofLib.V4.envGet env valVar = .int .w16 v)
    (hCont : (ptsTo a .full (leBytes16 v) ∗ F) ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (peExt A) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    P ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (peExt A) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.store .w16 addrVar valVar :: rest) env k :=
  ProofLib.Core.V5.wpOps_store_uninit_exact_pulled_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
    hPull hAddr hVal hCont

private theorem pe_store64_full {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {A : AllocIface onExit pl ctx} {ab : AllocaId → BitVec 64} {addrVar valVar : ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P F : SepProp} {a old v : BitVec 64}
    (hPull : P = (ptsTo a .full (leBytes64 old) ∗ F))
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = a)
    (hVal : ProofLib.V4.envGet env valVar = .int .w64 v)
    (hCont : (ptsTo a .full (leBytes64 v) ∗ F) ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (peExt A) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    P ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (peExt A) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.store .w64 addrVar valVar :: rest) env k :=
  ProofLib.Core.V5.wpOps_store_full_pulled_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
    hPull hAddr hVal rfl hCont

private theorem pe_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (hsret_bnd : sretPtr.toNat + 0x190 ≤ 2 ^ 64) (hmsg_bnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (ha464 : (ab 0).toNat + 464 ≤ 2 ^ 64)
    (R72 : SepProp) (hR72 : R72 ⊢ |==> ptsToUninit (ab 0) 72)
    (cap pa sa : Nat) (h2cap : msg.length = 2 * cap) (hcap_le : cap ≤ 0x80000) (hcap_pos : 1 ≤ cap)
    (hpa : pa = physAvail - encodeBytesPhysCostGen A.allocPhys msg.length)
    (hsa : sa = slotsAvail - encodeBytesSlotsCostGen A.allocSlots msg.length) :
    ∀ (rem idx : Nat) (pts : List Point),
      idx + rem + 1 = cap → pts.length = 16 → (∀ p ∈ pts, p.value.length ≤ idx) →
      polyEncodeBytesVal msg = .ok { idx := 0#32, s := .points (distributeMsgChunksVal idx (msg.drop (2 * idx)) pts) } →
      (PointCapSliceOwn A.Block cap (ab 0 + 72#64) pts ∗ ptsTo msgPtr dqMsg (msg.take (2 * idx)) ∗
       ptsTo (msgPtr + BitVec.ofNat 64 (2 * idx)) dqMsg (msg.drop (2 * idx)) ∗
       R72 ∗ ptsToUninit (ab 0 + 456#64) 8 ∗ ptsToUninit sretPtr 0x190 ∗ A.Heap pa sa) ⊢
      ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (peExt A) { tlsBase := 0#64 } peFn ab
        (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
        (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
        (fun o _ => onExit o) 28
        [.int .w64 sretPtr, .int .w64 (msgPtr + BitVec.ofNat 64 (2 * idx)), .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 cap), .int .w64 24#64, .int .w64 (ab 0 + 72#64)] := by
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
    have hslot_eq : (ab 0 + 72#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx &&& 0xf#64)) * 24#64 =
        (ab 0 + 72#64) + BitVec.ofNat 64 (idx % 16 * 24) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      have hk16 : idx % 16 < 16 := Nat.mod_lt _ (by decide)
      simp only [BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), show (15 % 2 ^ 64 : Nat) = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, show (24 % 2 ^ 64 : Nat) = 24 from rfl,
        Nat.mod_eq_of_lt (by omega : idx % 16 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx % 16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : idx % 16 * 24 < 2 ^ 64)]
    rw [msg_pair_split (msgPtr + BitVec.ofNat 64 (2 * idx)) dqMsg c0 c1 tail' hcur_bd]
    rw [pointCapSliceOwn_focus A.Block cap (ab 0 + 72#64) pts hk_lt]
    dsimp only [PointCapOwn]
    rw [pe_sep_lcomm (PointCapSliceOwn A.Block cap (ab 0 + 72#64) (pts.take k)), sepConj_assoc, AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun bufPtr => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hslot24, hle_cap, hc63, hc2_63, hbuf_ne, hbuf_al2, hbuf_bd⟩ => ?_
    simp only [show cap ≠ 0 by omega, ↓reduceIte]
    unfold ptsToU64
    rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]
    prog_enter; prog_pure_n 2; prog_load; prog_pure_n 9
    rw [hslot_eq]
    refine pe_load64 (pe_sep_pull3 _ _ _ _) rfl ?_
    refine pe_load64 rfl rfl ?_
    prog_steps_block
    have hne_cap : (!(BitVec.ofNat 64 pts[idx % 16].value.length - BitVec.ofNat 64 cap == 0#64)) = true := by
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
      intro h
      have hnat := congrArg BitVec.toNat h
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : pts[idx % 16].value.length < 2 ^ 64)] at hnat
      change (2 ^ 64 - cap + pt.value.length) % 2 ^ 64 = 0 at hnat; omega
    simp only [hne_cap, ↓reduceIte]
    have hu_sp : ptsToUninit (bufPtr + BitVec.ofNat 64 (pt.value.length * 2)) ((cap - pt.value.length) * 2) =
        (ptsToUninit (bufPtr + BitVec.ofNat 64 (pt.value.length * 2)) 2 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 ((pt.value.length + 1) * 2)) ((cap - (pt.value.length + 1)) * 2)) := by
      rw [show (cap - pt.value.length) * 2 = 2 + (cap - (pt.value.length + 1)) * 2 by omega,
        ptsToUninit_add (by omega), bv_add_ofNat_add, show pt.value.length * 2 + 2 = (pt.value.length + 1) * 2 by omega]
    have hshl1 : BitVec.ofNat 64 pts[idx % 16].value.length <<< 1 = BitVec.ofNat 64 (pts[idx % 16].value.length * 2) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega : pts[idx % 16].value.length < 2 ^ 64), Nat.pow_one]
    rw [hu_sp, sepConj_assoc (ptsToUninit _ 2)]
    prog_enter; prog_pure_n 2
    refine pe_load64 (pe_sep_lcomm _ _ _) rfl ?_
    prog_steps_block
    rw [hshl1]
    refine pe_store16_uninit (pe_sep_pull5 _ _ _ _ _ _) rfl rfl ?_
    prog_steps_block
    simp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64,
      show ∀ x : BitVec 32, BitVec.truncate 16 (BitVec.zeroExtend 64 x) = BitVec.truncate 16 x from fun x => by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth]]
    let gVal : GF16 := GF16.new ((c0.zeroExtend 16 <<< 8) + c1.zeroExtend 16)
    let pt' : Point := { value := pt.value ++ [gVal] }
    have hbuf_app :
        (ptsTo bufPtr .full (gf16ListLeBytes pt.value) ∗
          ptsTo (bufPtr + BitVec.ofNat 64 (pt.value.length * 2)) .full
            (leBytes16 (BitVec.truncate 16
              (((BitVec.truncate 32 (BitVec.zeroExtend 64 (c1 ++ c0)) &&& 0x00ff00ff#32) <<< 8) |||
               ((BitVec.truncate 32 (BitVec.zeroExtend 64 (c1 ++ c0)) >>> 8) &&& 0x00ff00ff#32))))) =
        ptsTo bufPtr .full (gf16ListLeBytes pt'.value) := by
      have hbswap : BitVec.truncate 16
          (((BitVec.truncate 32 (BitVec.zeroExtend 64 (c1 ++ c0)) &&& 0x00ff00ff#32) <<< 8) |||
           ((BitVec.truncate 32 (BitVec.zeroExtend 64 (c1 ++ c0)) >>> 8) &&& 0x00ff00ff#32)) = gVal.value :=
        pe_bswap16_eq c0 c1
      rw [hbswap]
      have hlen_g : (gf16ListLeBytes pt.value).length = pt.value.length * 2 := gf16ListLeBytes_length pt.value
      have hgf : gf16ListLeBytes pt'.value = gf16ListLeBytes pt.value ++ leBytes16 gVal.value := by
        dsimp only [pt']; rw [gf16ListLeBytes_append, gf16ListLeBytes_cons, gf16ListLeBytes_nil, List.append_nil]
      rw [hgf, ptsTo_append (by rw [hlen_g]; simp only [leBytes16, List.length_cons, List.length_nil]; omega), hlen_g]
    have hpt_pack :
        (ptsTo ((ab 0 + 72#64) + BitVec.ofNat 64 (idx % 16 * 24)) .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
          ptsTo ((ab 0 + 72#64) + BitVec.ofNat 64 (idx % 16 * 24) + 8#64) .full (leBytes64 bufPtr) ∗
          ptsTo ((ab 0 + 72#64) + BitVec.ofNat 64 (idx % 16 * 24) + 16#64) .full
            (leBytes64 (BitVec.ofNat 64 pt.value.length + 1#64)) ∗
          ptsTo bufPtr .full (gf16ListLeBytes pt'.value) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 ((pt.value.length + 1) * 2)) ((cap - (pt.value.length + 1)) * 2) ∗
          A.Block bufPtr (cap * 2)) ⊢
        PointCapOwn A.Block cap ((ab 0 + 72#64) + BitVec.ofNat 64 (idx % 16 * 24)) pt' := by
      dsimp only [PointCapOwn]
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      simp only [show pt'.value.length = pt.value.length + 1 by simp [pt'],
        show cap ≠ 0 by omega, ↓reduceIte,
        show BitVec.ofNat 64 pt.value.length + 1#64 = BitVec.ofNat 64 (pt.value.length + 1) from (BitVec.ofNat_add _ 1).symm]
      exact pure_sepConj_intro_left ⟨hslot24, by omega, hc63, hc2_63, hbuf_ne, hbuf_al2, hbuf_bd⟩ (by unfold ptsToU64; sep_perm)
    have htake_step : msg.take (2 * (idx + 1)) = msg.take (2 * idx) ++ [c0, c1] := by
      have h2 : msg = msg.take (2 * idx) ++ (c0 :: c1 :: tail') := by rw [← hdrop, List.take_append_drop]
      conv_lhs => rw [h2]
      rw [List.take_append, List.take_of_length_le (by rw [List.length_take_of_le (by omega)]; omega),
        List.length_take_of_le (by omega), show 2 * (idx + 1) - 2 * idx = 2 by omega]; rfl
    have hdrop_step : msg.drop (2 * (idx + 1)) = tail' := by
      rw [show 2 * (idx + 1) = 2 * idx + 2 by omega, ← List.drop_drop, hdrop]; rfl
    have hmsg_join : (ptsTo msgPtr dqMsg (msg.take (2 * idx)) ∗ ptsToU16 (msgPtr + BitVec.ofNat 64 (2 * idx)) dqMsg (c1 ++ c0)) =
        ptsTo msgPtr dqMsg (msg.take (2 * (idx + 1))) := by
      rw [htake_step, ptsTo_append (by rw [List.length_take_of_le (by omega)]; simp; omega),
        List.length_take_of_le (by omega)]; unfold ptsToU16; rw [leBytes16_append_bytes]
    have hbr_nat_iff : (BitVec.ofNat 64 cap - (BitVec.ofNat 64 idx + 1#64) == 0#64) = true ↔ idx + 1 = cap := by
      rw [beq_iff_eq]; constructor
      · intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)] at this
        omega
      · intro h; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
        omega
    prog_branch
    · -- Done (cap = idx + 1): exit to B24
      rename_i hbr_eq
      have hdone : idx + 1 = cap := hbr_nat_iff.mp hbr_eq
      have hnil : tail' = [] := List.eq_nil_of_length_eq_zero (by simp at htl; omega); subst hnil
      have hval' : polyEncodeBytesVal msg = .ok { idx := 0#32, s := .points (pts.set k pt') } := by
        simpa only [distributeMsgChunksVal, List.getD, List.getElem?_eq_getElem hk_lt, Option.getD_some, k, pt, pt'] using hval
      have hmsg_full : msg.take (2 * (idx + 1)) = msg := List.take_of_length_le (by omega)
      refine Entails.trans ?_ (pe_b24_ok A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab hsret_bnd ha464
        R72 hR72 (pts.set k pt') cap pa sa (by simp [hlen16]) hval' hpa hsa)
      rw [pointCapSliceOwn_set A.Block cap (ab 0 + 72#64) pts hk_lt pt', ptsTo_nil]
      sep_rw [Entails.of_eq hbuf_app]; sep_rw [hpt_pack]; sep_rw [Entails.of_eq hmsg_join]
      rw [hmsg_full]; sep_perm
    · -- More chunks (idx + 1 < cap): recurse via ih (rem = rem' + 1)
      rename_i hbr_eq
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
        have hmp2 : msgPtr + BitVec.ofNat 64 (2 * idx) + 2#64 = msgPtr + BitVec.ofNat 64 (2 * (idx + 1)) := by
          rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv_add_ofNat_add, show 2 * idx + 2 = 2 * (idx + 1) by omega]
        rw [show BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) from (BitVec.ofNat_add idx 1).symm, hmp2]
        refine Entails.trans ?_ (ih rem' (by omega) (idx + 1) (pts.set k pt') (by omega) (by simp [hlen16]) hpt_le' hval')
        rw [pointCapSliceOwn_set A.Block cap (ab 0 + 72#64) pts hk_lt pt', hdrop_step]
        sep_rw [Entails.of_eq hbuf_app]; sep_rw [hpt_pack]; sep_rw [Entails.of_eq hmsg_join]; sep_perm

private theorem pe_b23_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (hsret_bnd : sretPtr.toNat + 0x190 ≤ 2 ^ 64) (hmsg_bnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (ha464 : (ab 0).toNat + 464 ≤ 2 ^ 64)
    (R72 : SepProp) (hR72 : R72 ⊢ |==> ptsToUninit (ab 0) 72)
    (cap pa sa : Nat) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : BitVec 64)
    (h2cap : msg.length = 2 * cap) (hcap_le : cap ≤ 0x80000)
    (hpa : pa = physAvail - encodeBytesPhysCostGen A.allocPhys msg.length)
    (hsa : sa = slotsAvail - encodeBytesSlotsCostGen A.allocSlots msg.length) :
    (R72 ∗ ptsToUninit (ab 0 + 72#64) 384 ∗ ptsToUninit (ab 0 + 456#64) 8 ∗
     BufInitOwn A.Block cap p0 ∗ BufInitOwn A.Block cap p1 ∗ BufInitOwn A.Block cap p2 ∗ BufInitOwn A.Block cap p3 ∗
     BufInitOwn A.Block cap p4 ∗ BufInitOwn A.Block cap p5 ∗ BufInitOwn A.Block cap p6 ∗ BufInitOwn A.Block cap p7 ∗
     BufInitOwn A.Block cap p8 ∗ BufInitOwn A.Block cap p9 ∗ BufInitOwn A.Block cap p10 ∗ BufInitOwn A.Block cap p11 ∗
     BufInitOwn A.Block cap p12 ∗ BufInitOwn A.Block cap p13 ∗ BufInitOwn A.Block cap p14 ∗ BufInitOwn A.Block cap p15 ∗
     ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg ∗ A.Heap pa sa) ⊢
    ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (peExt A) { tlsBase := 0#64 } peFn ab
      (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
      (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
      (fun o _ => onExit o) 23
      [.int .w64 p0, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 msg.length), .int .w64 msgPtr,
       .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 p5, .int .w64 p6, .int .w64 p7,
       .int .w64 p8, .int .w64 p9, .int .w64 p10, .int .w64 p11, .int .w64 p12, .int .w64 p13, .int .w64 p14, .int .w64 p15] := by
  have hlsr1 : BitVec.ofNat 64 msg.length >>> 1 = BitVec.ofNat 64 cap := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [show (2 ^ 1 : Nat) = 2 from rfl, Nat.mod_eq_of_lt (by omega : msg.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]
    omega
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 72#64) 384 ∗
    (R72 ∗ ptsToUninit (ab 0 + 456#64) 8 ∗
     BufInitOwn A.Block cap p0 ∗ BufInitOwn A.Block cap p1 ∗ BufInitOwn A.Block cap p2 ∗ BufInitOwn A.Block cap p3 ∗
     BufInitOwn A.Block cap p4 ∗ BufInitOwn A.Block cap p5 ∗ BufInitOwn A.Block cap p6 ∗ BufInitOwn A.Block cap p7 ∗
     BufInitOwn A.Block cap p8 ∗ BufInitOwn A.Block cap p9 ∗ BufInitOwn A.Block cap p10 ∗ BufInitOwn A.Block cap p11 ∗
     BufInitOwn A.Block cap p12 ∗ BufInitOwn A.Block cap p13 ∗ BufInitOwn A.Block cap p14 ∗ BufInitOwn A.Block cap p15 ∗
     ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg ∗ A.Heap pa sa)) ?_
  generalize hFB23 :
    (R72 ∗ ptsToUninit (ab 0 + 456#64) 8 ∗
     BufInitOwn A.Block cap p0 ∗ BufInitOwn A.Block cap p1 ∗ BufInitOwn A.Block cap p2 ∗ BufInitOwn A.Block cap p3 ∗
     BufInitOwn A.Block cap p4 ∗ BufInitOwn A.Block cap p5 ∗ BufInitOwn A.Block cap p6 ∗ BufInitOwn A.Block cap p7 ∗
     BufInitOwn A.Block cap p8 ∗ BufInitOwn A.Block cap p9 ∗ BufInitOwn A.Block cap p10 ∗ BufInitOwn A.Block cap p11 ∗
     BufInitOwn A.Block cap p12 ∗ BufInitOwn A.Block cap p13 ∗ BufInitOwn A.Block cap p14 ∗ BufInitOwn A.Block cap p15 ∗
     ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg ∗ A.Heap pa sa) = FB23
  rw [pe_uninit_split384_8 (ab 0)]
  prog_enter; prog_steps_block
  subst hFB23
  simp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, hlsr1]
  have hbd (k : Nat) (hk : k + 24 ≤ 464) : (ab 0 + BitVec.ofNat 64 k).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := k) (n2 := 24) (by omega)
  have hslice16 :
      (PointCapOwn A.Block cap (ab 0 + 72#64) { value := [] } ∗ PointCapOwn A.Block cap (ab 0 + 96#64) { value := [] } ∗
       PointCapOwn A.Block cap (ab 0 + 120#64) { value := [] } ∗ PointCapOwn A.Block cap (ab 0 + 144#64) { value := [] } ∗
       PointCapOwn A.Block cap (ab 0 + 168#64) { value := [] } ∗ PointCapOwn A.Block cap (ab 0 + 192#64) { value := [] } ∗
       PointCapOwn A.Block cap (ab 0 + 216#64) { value := [] } ∗ PointCapOwn A.Block cap (ab 0 + 240#64) { value := [] } ∗
       PointCapOwn A.Block cap (ab 0 + 264#64) { value := [] } ∗ PointCapOwn A.Block cap (ab 0 + 288#64) { value := [] } ∗
       PointCapOwn A.Block cap (ab 0 + 312#64) { value := [] } ∗ PointCapOwn A.Block cap (ab 0 + 336#64) { value := [] } ∗
       PointCapOwn A.Block cap (ab 0 + 360#64) { value := [] } ∗ PointCapOwn A.Block cap (ab 0 + 384#64) { value := [] } ∗
       PointCapOwn A.Block cap (ab 0 + 408#64) { value := [] } ∗ PointCapOwn A.Block cap (ab 0 + 432#64) { value := [] }) ⊢
      PointCapSliceOwn A.Block cap (ab 0 + 72#64) (List.replicate 16 { value := [] }) := by
    dsimp only [List.replicate, PointCapSliceOwn]
    simp only [bv_add_ofNat_add, Nat.reduceAdd, sepConj_emp]
    exact Entails.rfl
  refine Entails.trans (Q := PointCapSliceOwn A.Block cap (ab 0 + 72#64) (List.replicate 16 { value := [] }) ∗
      R72 ∗ ptsToUninit (ab 0 + 456#64) 8 ∗ ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg ∗ A.Heap pa sa) ?_ ?_
  · let slot4 (off : Nat) (p : BitVec 64) : SepProp :=
      ptsTo (ab 0 + BitVec.ofNat 64 off) .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (off + 8)) .full (leBytes64 p) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (off + 16)) .full (leBytes64 0#64) ∗ BufInitOwn A.Block cap p
    refine Entails.trans (Q :=
        (slot4 72 p1 ∗ slot4 96 p2 ∗ slot4 120 p3 ∗ slot4 144 p4 ∗
         slot4 168 p5 ∗ slot4 192 p6 ∗ slot4 216 p7 ∗ slot4 240 p8 ∗
         slot4 264 p10 ∗ slot4 288 p11 ∗ slot4 312 p12 ∗ slot4 336 p13 ∗
         slot4 360 p14 ∗ slot4 384 p15 ∗ slot4 408 p9 ∗ slot4 432 p0) ∗
        R72 ∗ ptsToUninit (ab 0 + 456#64) 8 ∗ ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg ∗ A.Heap pa sa)
      (by dsimp only [slot4]; sep_perm) ?_
    refine sepConj_mono_left _ (Entails.trans ?_ hslice16)
    refine sepConj_mono (pack1_u64 72 (hbd 72 (by decide))) ?_
    refine sepConj_mono (pack1_u64 96 (hbd 96 (by decide))) ?_
    refine sepConj_mono (pack1_u64 120 (hbd 120 (by decide))) ?_
    refine sepConj_mono (pack1_u64 144 (hbd 144 (by decide))) ?_
    refine sepConj_mono (pack1_u64 168 (hbd 168 (by decide))) ?_
    refine sepConj_mono (pack1_u64 192 (hbd 192 (by decide))) ?_
    refine sepConj_mono (pack1_u64 216 (hbd 216 (by decide))) ?_
    refine sepConj_mono (pack1_u64 240 (hbd 240 (by decide))) ?_
    refine sepConj_mono (pack1_u64 264 (hbd 264 (by decide))) ?_
    refine sepConj_mono (pack1_u64 288 (hbd 288 (by decide))) ?_
    refine sepConj_mono (pack1_u64 312 (hbd 312 (by decide))) ?_
    refine sepConj_mono (pack1_u64 336 (hbd 336 (by decide))) ?_
    refine sepConj_mono (pack1_u64 360 (hbd 360 (by decide))) ?_
    refine sepConj_mono (pack1_u64 384 (hbd 384 (by decide))) ?_
    refine sepConj_mono (pack1_u64 408 (hbd 408 (by decide))) ?_
    exact pack1_u64 432 (hbd 432 (by decide))
  prog_branch
  · -- B26: msg.length ≥ 2 (cap ≥ 1)
    rename_i hbr_ge2
    have hcap_pos : 1 ≤ cap := by
      simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hbr_ge2
      rw [Nat.mod_eq_of_lt (by omega : msg.length < 2 ^ 64)] at hbr_ge2; omega
    prog_enter; prog_steps_block
    have hN_eq : (BitVec.ofNat 64 msg.length - 2#64) >>> 1 + 1#64 = BitVec.ofNat 64 cap := by
      have h2le : (2#64 : BitVec 64) ≤ BitVec.ofNat 64 msg.length := by
        simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : msg.length < 2 ^ 64)]; omega
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le h2le, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow]
      rw [show (2 ^ 1 : Nat) = 2 from rfl, Nat.mod_eq_of_lt (by omega : msg.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hN_eq]
    have heq_valN : polyEncodeBytesVal msg = .ok { idx := 0#32, s := .points (distributeMsgChunksVal 0 (msg.drop 0) (List.replicate 16 { value := [] })) } := by
      unfold polyEncodeBytesVal
      simp only [List.drop_zero, show (msg.length % 2 != 0) = false by simp [show msg.length % 2 = 0 by omega],
        Bool.false_eq_true, ↓reduceIte, show ¬ (msg.length > 0x100000) by omega]
    have h0 := pe_loop_ok A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab hsret_bnd hmsg_bnd ha464
      R72 hR72 cap pa sa h2cap hcap_le hcap_pos hpa hsa
      (cap - 1) 0 (List.replicate 16 { value := [] }) (by omega) (by simp)
      (by intro p hp; rcases List.mem_replicate.mp hp with ⟨_, rfl⟩; simp) heq_valN
    simp only [Nat.mul_zero, BitVec.add_zero, List.take_zero, List.drop_zero, ptsTo_nil, emp_sepConj] at h0
    exact Entails.trans (by sep_perm) h0
  · -- msg.length < 2 -> cap = 0 -> msg = [] -> B24
    rename_i hbr_ge2
    have hcap0 : cap = 0 := by
      simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hbr_ge2
      rw [Nat.mod_eq_of_lt (by omega : msg.length < 2 ^ 64)] at hbr_ge2; omega
    have hmsg_nil : msg = [] := List.eq_nil_of_length_eq_zero (by omega)
    have heq_val0 : polyEncodeBytesVal msg = .ok { idx := 0#32, s := .points (List.replicate 16 { value := [] }) } := by
      subst hmsg_nil; rfl
    exact Entails.trans (by sep_perm) (pe_b24_ok A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab hsret_bnd ha464
      R72 hR72 (List.replicate 16 { value := [] }) cap pa sa (by simp) heq_val0 hpa hsa)

private theorem pe_hi_iff {n : Nat} (hn : n < 2 ^ 64) :
    (!(BitVec.ule 0x100000#64 (BitVec.ofNat 64 n) && !(BitVec.ofNat 64 n - 0x100000#64 == 0#64))) = true ↔
    n ≤ 0x100000 := by
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false', beq_iff_eq,
    BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show (0x100000 % 2 ^ 64 : Nat) = 0x100000 from rfl]
  constructor
  · rintro (h | h)
    · omega
    · have h0 := congrArg BitVec.toNat h
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h0
      omega
  · intro hle
    by_cases heq : n = 0x100000
    · right; subst heq; rfl
    · left; omega

private theorem pe_shim_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (A : AllocIface onExit pl ctx) (msg : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (hmaxReq : 0x100000 ≤ A.maxReq) (hle_max : msg.length ≤ 0x100000) (hlen_pos : 0 < msg.length)
    (hmsg_toNat : (BitVec.ofNat 64 msg.length).toNat = msg.length)
    (cap : Nat) (h2cap : msg.length = 2 * cap) (hcap_pos : 1 ≤ cap) (hcap_le : cap ≤ 0x80000)
    (hphys16 : 16 * A.allocPhys msg.length ≤ physAvail) (hslots16 : 16 * A.allocSlots msg.length ≤ slotsAvail)
    (k : Nat) (hk : k < 16) (R : SepProp) (rest : List Op) (env : List Val)
    (kCont : List Val → SepProp) (vOr : ProofLib.V4.VarId)
    (hv : ProofLib.V4.envGet env vOr = .int .w64 (BitVec.ofNat 64 msg.length))
    (hnext : ∀ p : BitVec 64, p ≠ 0#64 →
      (BufInitOwn A.Block cap p ∗ A.Heap (physAvail - (k + 1) * A.allocPhys msg.length)
        (slotsAvail - (k + 1) * A.allocSlots msg.length) ∗ R) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (peExt A) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest
        (.int .w64 p :: .int .w64 2#64 :: .int .w32 2#32 :: .int .w64 (BitVec.ofNat 64 msg.length) :: .int .w64 0#64 :: env) kCont) :
    (A.Heap (physAvail - k * A.allocPhys msg.length) (slotsAvail - k * A.allocSlots msg.length) ∗ R) ⊢
    ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (peExt A) { tlsBase := 0#64 } ab (fun o _ => onExit o)
      (.call 0 1 [] :: .pure (.const .w64 0#64) [] :: .pure (.bin .or .w64) [0, vOr + 1] ::
       .pure (.const .w32 2#32) [] :: .pure (.zext .w32 .w64) [0] :: .call 1 2 [2, 0] :: rest) env kCont := by
  let cP := A.allocPhys msg.length
  let cS := A.allocSlots msg.length
  refine wpProgOps_call_ext_gpr0 (P := peProg) (ext := peExt A)
    (xs := []) (preFn := fun _ => emp) (postFn := fun _ _ => emp)
    rfl (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl (by rw [emp_sepConj]; exact Entails.rfl) ?_
  rw [emp_sepConj]
  prog_pure
  refine ProofLib.V4.Tactics.wpOps_pure_erased_step_val
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
    (v := .int .w64 (BitVec.ofNat 64 msg.length)) ?_ ?_
  · dsimp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.envGetList, List.map]
    rw [show ProofLib.V4.envGet (.int .w64 0#64 :: env) (vOr + 1) = .int .w64 (BitVec.ofNat 64 msg.length) from hv]
    simp [ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt, ProofLib.V4.argAt, ProofLib.V4.envGet]
  prog_pure_n 2
  have h16p : (k + 1) * cP ≤ 16 * cP := Nat.mul_le_mul_right cP hk
  have h16s : (k + 1) * cS ≤ 16 * cS := Nat.mul_le_mul_right cS hk
  have hk1p : (k + 1) * cP = k * cP + cP := Nat.succ_mul k cP
  have hk1s : (k + 1) * cS = k * cS + cS := Nat.succ_mul k cS
  have hcp_le : cP ≤ physAvail - k * cP := by
    have h := Nat.sub_le_sub_right (Nat.le_trans (hk1p ▸ h16p) hphys16) (k * cP)
    rwa [Nat.add_sub_cancel_left] at h
  have hcs_le : cS ≤ slotsAvail - k * cS := by
    have h := Nat.sub_le_sub_right (Nat.le_trans (hk1s ▸ h16s) hslots16) (k * cS)
    rwa [Nat.add_sub_cancel_left] at h
  have h2le : 2 ≤ msg.length := h2cap ▸ Nat.mul_le_mul_left 2 hcap_pos
  refine wpProgOps_call_ext_gpr1 (P := peProg) (ext := peExt A)
    (xs := [BitVec.ofNat 64 msg.length, 2#64])
    (preFn := peAllocPre A (physAvail - k * cP) (slotsAvail - k * cS))
    (postFn := peAllocPost A (physAvail - k * cP) (slotsAvail - k * cS))
    rfl (Or.inr (Or.inl ⟨rfl, rfl, physAvail - k * cP, slotsAvail - k * cS, rfl⟩)) rfl rfl
    (by dsimp only [peAllocPre]; exact sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by rw [hmsg_toNat]; exact hlen_pos, by rw [hmsg_toNat]; exact Nat.le_trans hle_max hmaxReq, by decide,
       by rw [hmsg_toNat, show (2#64 : BitVec 64).toNat = 2 from rfl]; exact h2le,
       by rw [hmsg_toNat]; exact hcp_le, by rw [hmsg_toNat]; exact hcs_le⟩ Entails.rfl)) ?_
  intro p
  dsimp only [peAllocPost]; simp only [hmsg_toNat]
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hne, hal16, _, hbd⟩ => ?_
  change (ptsToUninit p msg.length ∗ A.Block p msg.length ∗
    A.Heap (physAvail - k * cP - cP) (slotsAvail - k * cS - cS) ∗ R) ⊢ _
  rw [show physAvail - k * cP - cP = physAvail - (k + 1) * cP by rw [hk1p, Nat.sub_add_eq],
      show slotsAvail - k * cS - cS = slotsAvail - (k + 1) * cS by rw [hk1s, Nat.sub_add_eq]]
  rw [← sepConj_assoc (ptsToUninit p msg.length)]
  refine Entails.trans (sepConj_mono_left _ (show (ptsToUninit p msg.length ∗ A.Block p msg.length) ⊢ BufInitOwn A.Block cap p by
    rw [h2cap]; exact bufInitOwn_of_alloc hcap_pos hcap_le hne hal16 (h2cap ▸ hbd))) (hnext p hne)

local macro "pe_alloc_step" h:ident k:num p:ident : tactic => `(tactic| (
  prog_enter
  try prog_steps_block
  refine $h $k (by decide) _ _ _ _ _ rfl fun $p hne => ?_
  prog_steps_block
  rw [ite_eq_right (fun h => False.elim (hne (by simpa [beq_iff_eq] using h)))]
  try rw [← sepConj_assoc (ptsTo _ _ _)]
  rw [pe_sep_lcomm]))

private theorem pe_b5_to_b9 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (A : AllocIface onExit pl ctx) (sretPtr msgPtr : BitVec 64)
    (dqMsg : Dfrac) (msg : List (BitVec 8)) (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (hmaxReq : 0x100000 ≤ A.maxReq) (hle_max : msg.length ≤ 0x100000) (hlen_pos : 0 < msg.length)
    (hmsg_toNat : (BitVec.ofNat 64 msg.length).toNat = msg.length)
    (cap : Nat) (h2cap : msg.length = 2 * cap) (hcap_pos : 1 ≤ cap) (hcap_le : cap ≤ 0x80000)
    (hphys16 : 16 * A.allocPhys msg.length ≤ physAvail) (hslots16 : 16 * A.allocSlots msg.length ≤ slotsAvail)
    (R : SepProp)
    (hB9 : ∀ q0 q1 q2 q3 : BitVec 64,
      (A.Heap (physAvail - 4 * A.allocPhys msg.length) (slotsAvail - 4 * A.allocSlots msg.length) ∗
       BufInitOwn A.Block cap q3 ∗ ptsTo (ab 0 + 40#64) .full (leBytes64 q3) ∗
       BufInitOwn A.Block cap q2 ∗ ptsTo (ab 0 + 48#64) .full (leBytes64 q2) ∗
       BufInitOwn A.Block cap q1 ∗ ptsTo (ab 0 + 56#64) .full (leBytes64 q1) ∗
       BufInitOwn A.Block cap q0 ∗ ptsTo (ab 0 + 64#64) .full (leBytes64 q0) ∗ R) ⊢
      ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (peExt A) { tlsBase := 0#64 } peFn ab
        (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
        (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
        (fun o _ => onExit o) 9 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 msg.length), .int .w64 msgPtr]) :
    (A.Heap (physAvail - 0 * A.allocPhys msg.length) (slotsAvail - 0 * A.allocSlots msg.length) ∗
     ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
     ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ R) ⊢
    ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (peExt A) { tlsBase := 0#64 } peFn ab
      (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
      (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
      (fun o _ => onExit o) 5 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 msg.length), .int .w64 msgPtr] := by
  have hS := pe_shim_alloc A msg physAvail slotsAvail ab hmaxReq hle_max hlen_pos hmsg_toNat cap h2cap hcap_pos hcap_le hphys16 hslots16
  pe_alloc_step hS 0 q0; pe_alloc_step hS 1 q1; pe_alloc_step hS 2 q2; pe_alloc_step hS 3 q3
  exact Entails.trans (by sep_perm) (hB9 q0 q1 q2 q3)

private theorem pe_b9_to_b13 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (A : AllocIface onExit pl ctx) (sretPtr msgPtr : BitVec 64)
    (dqMsg : Dfrac) (msg : List (BitVec 8)) (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (hmaxReq : 0x100000 ≤ A.maxReq) (hle_max : msg.length ≤ 0x100000) (hlen_pos : 0 < msg.length)
    (hmsg_toNat : (BitVec.ofNat 64 msg.length).toNat = msg.length)
    (cap : Nat) (h2cap : msg.length = 2 * cap) (hcap_pos : 1 ≤ cap) (hcap_le : cap ≤ 0x80000)
    (hphys16 : 16 * A.allocPhys msg.length ≤ physAvail) (hslots16 : 16 * A.allocSlots msg.length ≤ slotsAvail)
    (R : SepProp)
    (hB13 : ∀ q4 q5 q6 q7 : BitVec 64,
      (A.Heap (physAvail - 8 * A.allocPhys msg.length) (slotsAvail - 8 * A.allocSlots msg.length) ∗
       BufInitOwn A.Block cap q7 ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 q7) ∗
       BufInitOwn A.Block cap q6 ∗ ptsTo (ab 0 + 16#64) .full (leBytes64 q6) ∗
       BufInitOwn A.Block cap q5 ∗ ptsTo (ab 0 + 24#64) .full (leBytes64 q5) ∗
       BufInitOwn A.Block cap q4 ∗ ptsTo (ab 0 + 32#64) .full (leBytes64 q4) ∗ R) ⊢
      ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (peExt A) { tlsBase := 0#64 } peFn ab
        (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
        (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
        (fun o _ => onExit o) 13 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 msg.length), .int .w64 msgPtr]) :
    (A.Heap (physAvail - 4 * A.allocPhys msg.length) (slotsAvail - 4 * A.allocSlots msg.length) ∗
     ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
     ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗ R) ⊢
    ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (peExt A) { tlsBase := 0#64 } peFn ab
      (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
      (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
      (fun o _ => onExit o) 9 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 msg.length), .int .w64 msgPtr] := by
  have hS := pe_shim_alloc A msg physAvail slotsAvail ab hmaxReq hle_max hlen_pos hmsg_toNat cap h2cap hcap_pos hcap_le hphys16 hslots16
  pe_alloc_step hS 4 q4; pe_alloc_step hS 5 q5; pe_alloc_step hS 6 q6; pe_alloc_step hS 7 q7
  exact Entails.trans (by sep_perm) (hB13 q4 q5 q6 q7)

private theorem pe_b13_to_b21 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (A : AllocIface onExit pl ctx) (sretPtr msgPtr : BitVec 64)
    (dqMsg : Dfrac) (msg : List (BitVec 8)) (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (hmaxReq : 0x100000 ≤ A.maxReq) (hle_max : msg.length ≤ 0x100000) (hlen_pos : 0 < msg.length)
    (hmsg_toNat : (BitVec.ofNat 64 msg.length).toNat = msg.length)
    (cap : Nat) (h2cap : msg.length = 2 * cap) (hcap_pos : 1 ≤ cap) (hcap_le : cap ≤ 0x80000)
    (hphys16 : 16 * A.allocPhys msg.length ≤ physAvail) (hslots16 : 16 * A.allocSlots msg.length ≤ slotsAvail)
    (R : SepProp)
    (hB21 : ∀ q8 q9 q10 q11 q12 q13 q14 q15 : BitVec 64,
      (A.Heap (physAvail - 16 * A.allocPhys msg.length) (slotsAvail - 16 * A.allocSlots msg.length) ∗
       BufInitOwn A.Block cap q15 ∗ BufInitOwn A.Block cap q14 ∗ BufInitOwn A.Block cap q13 ∗
       BufInitOwn A.Block cap q12 ∗ BufInitOwn A.Block cap q11 ∗ BufInitOwn A.Block cap q10 ∗
       BufInitOwn A.Block cap q9 ∗ BufInitOwn A.Block cap q8 ∗ R) ⊢
      ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (peExt A) { tlsBase := 0#64 } peFn ab
        (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
        (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
        (fun o _ => onExit o) 21
        [.int .w64 q15, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 msg.length), .int .w64 msgPtr,
         .int .w64 q14, .int .w64 q8, .int .w64 q9, .int .w64 q10, .int .w64 q11, .int .w64 q12, .int .w64 q13]) :
    (A.Heap (physAvail - 8 * A.allocPhys msg.length) (slotsAvail - 8 * A.allocSlots msg.length) ∗ R) ⊢
    ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (peExt A) { tlsBase := 0#64 } peFn ab
      (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
      (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
      (fun o _ => onExit o) 13 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 msg.length), .int .w64 msgPtr] := by
  have hS := pe_shim_alloc A msg physAvail slotsAvail ab hmaxReq hle_max hlen_pos hmsg_toNat cap h2cap hcap_pos hcap_le hphys16 hslots16
  pe_alloc_step hS 8 q8; pe_alloc_step hS 9 q9; pe_alloc_step hS 10 q10; pe_alloc_step hS 11 q11
  pe_alloc_step hS 12 q12; pe_alloc_step hS 13 q13; pe_alloc_step hS 14 q14; pe_alloc_step hS 15 q15
  exact Entails.trans (by sep_perm) (hB21 q8 q9 q10 q11 q12 q13 q14 q15)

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
  let topSpec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args =>
      ⌜args = [.int .w64 sretPtr, .int .w64 msgPtr, .int .w64 (BitVec.ofNat 64 msg.length)] ∧
       sretPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ msg.length < 2 ^ 64 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧
       encodeBytesPhysCostGen A.allocPhys msg.length ≤ physAvail ∧
       encodeBytesSlotsCostGen A.allocSlots msg.length ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg ∗ A.Heap physAvail slotsAvail
    post := fun _ _ =>
      PolyEncoderEncodeResTag64Own A.Block sretPtr (polyEncodeBytesVal msg) ∗ ptsTo msgPtr dqMsg msg ∗
      A.Heap (physAvail - encodeBytesPhysCostGen A.allocPhys msg.length)
             (slotsAvail - encodeBytesSlotsCostGen A.allocSlots msg.length)
  }
  have hsig : callConvToCallSig? GeneratedLean.VDec.SpqrV5PolyEncBytesDecomp.spqrPolyEncBytes_cc (0x230 + A.allocStackNeed) .sysv =
      some { argLocs := [.sret, .x 0, .x 1], retLocs := [], stackNeed := 0x230 + A.allocStackNeed, flavor := .sysv } := rfl
  have hwp : ∀ args, topSpec.pre args ⊢ wpProgCall arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 }
      (fun o _ => onExit o) 4 0 args (topSpec.post args) := by
    intro args
    dsimp only [topSpec]
    refine pure_sepConj_elim_left fun ⟨hargs, hsret_bnd, hmsg_lt64, hmsg_bnd, hphys, hslots⟩ => ?_
    subst hargs
    prog_inline; intro ab _
    dsimp only [List.map]
    change (ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg ∗ A.Heap physAvail slotsAvail) ∗
        (⌜(ab 0).toNat + 464 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 464 ∗ emp) ⊢ _
    rw [sepConj_emp, AtomSep.sepConj_comm (ptsToUninit sretPtr 0x190 ∗ _), sepConj_assoc]
    refine pure_sepConj_elim_left fun ha464 => ?_
    change _ ⊢ ProofLib.V4.wpFnTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased peProg (peExt A) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (peExt A) { tlsBase := 0#64 } peFn ab
        (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
        (peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab)
        (fun o _ => onExit o)
        [.int .w64 sretPtr, .int .w64 msgPtr, .int .w64 (BitVec.ofNat 64 msg.length)]
    -- Shared B25 error return
    have hB25_err (err : PolynomialError) (hval : polyEncodeBytesVal msg = .error (.polynomialError err))
        (hp0 : encodeBytesPhysCostGen A.allocPhys msg.length = 0)
        (hs0 : encodeBytesSlotsCostGen A.allocSlots msg.length = 0) :
        (ptsToU64 sretPtr .full 2#64 ∗ ptsToU8 (sretPtr + 8#64) .full (polyErrorByte err) ∗
         ptsToUninit (sretPtr + 9#64) 391 ∗ ptsTo msgPtr dqMsg msg ∗ A.Heap physAvail slotsAvail ∗
         ptsToUninit (ab 0) 464) ⊢ peKpost A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab [] := by
      dsimp only [peKpost]
      rw [show ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep peFn.allocas ab =
        (⌜(ab 0).toNat + 464 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 464 ∗ emp) from rfl]
      simp only [hval, hp0, hs0, Nat.sub_zero, PolyEncoderEncodeResTag64Own, PolyEncoderErrOwn, sepConj_emp]
      refine entails_bupd ?_
      have herr : (ptsToU64 sretPtr .full 2#64 ∗ ptsToU8 (sretPtr + 8#64) .full (polyErrorByte err) ∗ ptsToUninit (sretPtr + 9#64) 391) ⊢
          ⌜sretPtr.toNat + 0x190 ≤ 2 ^ 64⌝ ∗ ptsToU64 sretPtr .full 2#64 ∗ ptsToU8 (sretPtr + 8#64) .full (polyErrorByte err) ∗
            ptsToUninit (sretPtr + 9#64) (0x190 - 9) := pure_sepConj_intro_left hsret_bnd Entails.rfl
      have hal : ptsToUninit (ab 0) 464 ⊢ ⌜(ab 0).toNat + 464 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 464 :=
        pure_sepConj_intro_left ha464 Entails.rfl
      sep_rw [herr]; sep_rw [hal]; sep_perm
    -- Entry B0
    prog_enter; prog_steps_block
    prog_branch
    · -- B3: odd length error
      rename_i hbr_odd
      have hodd_nat : msg.length % 2 = 1 := by
        simp only [bne_iff_ne, ne_eq] at hbr_odd
        have h1 : (BitVec.ofNat 64 msg.length &&& 1#64).toNat = msg.length % 2 := by
          rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt hmsg_lt64, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        have hne0 : (BitVec.ofNat 64 msg.length &&& 1#64).toNat ≠ 0 := fun h => hbr_odd (BitVec.eq_of_toNat_eq h)
        omega
      have hodd : (msg.length % 2 != 0) = true := by simp [hodd_nat]
      have hneven : ¬ (msg.length % 2 = 0) := by omega
      rw [pe_sret_err_split sretPtr]
      prog_enter; prog_steps_block; prog_steps_block
      exact Entails.trans (by sep_perm) (hB25_err .messageLengthEven (by simp [polyEncodeBytesVal, hodd])
        (by simp [encodeBytesPhysCostGen, hneven]) (by simp [encodeBytesSlotsCostGen, hneven]))
    · -- B1: check msg.length ≤ 0x100000
      rename_i hbr_odd
      have heven : msg.length % 2 = 0 := by
        simp only [bne_iff_ne, ne_eq, not_not] at hbr_odd
        have h1 : (BitVec.ofNat 64 msg.length &&& 1#64).toNat = msg.length % 2 := by
          rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt hmsg_lt64, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        have h0 := congrArg BitVec.toNat hbr_odd
        rw [h1] at h0; exact h0
      have hnot_odd : (msg.length % 2 != 0) = false := by simp [heven]
      prog_enter; prog_steps_block
      prog_branch
      · -- B4: msg.length ≤ 0x100000
        rename_i hbr_le
        have hle_max : msg.length ≤ 0x100000 := (pe_hi_iff hmsg_lt64).mp hbr_le
        prog_enter; prog_steps_block
        prog_branch
        · -- B22: msg.length = 0
          rename_i hbr_z
          have hlen0 : msg.length = 0 := by
            simp only [beq_iff_eq] at hbr_z
            have h0 := congrArg BitVec.toNat hbr_z
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmsg_lt64] at h0
          prog_enter; prog_steps_block
          rw [pe_uninit_split464 (ab 0)]
          refine Entails.trans ?_ (pe_b23_ok A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab hsret_bnd hmsg_bnd ha464
            (ptsToUninit (ab 0) 72) (bupd_intro _)
            0 physAvail slotsAvail 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64 2#64
            (by omega) (by decide) (by simp [hlen0, encodeBytesPhysCostGen]) (by simp [hlen0, encodeBytesSlotsCostGen]))
          refine Entails.trans (Entails.of_eq (emp_sepConj _).symm)
            (Entails.trans (sepConj_mono_left _ (bufInitOwn_zero_16 A.Block)) (by sep_perm))
        · -- B5..B21 -> B23: 16 allocations (8 spilled at ab 0 + 64..8, 8 in SSA regs)
          rename_i hbr_z
          have hlen_pos : 0 < msg.length := by
            simp only [beq_iff_eq] at hbr_z
            have hne0 : (BitVec.ofNat 64 msg.length).toNat ≠ 0 := fun h => hbr_z (BitVec.eq_of_toNat_eq h)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmsg_lt64] at hne0; omega
          let cap := msg.length / 2
          have h2cap : msg.length = 2 * cap := by omega
          have hcap_pos : 1 ≤ cap := by omega
          have hcap_le : cap ≤ 0x80000 := by omega
          have hmsg_toNat : (BitVec.ofNat 64 msg.length).toNat = msg.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmsg_lt64]
          let cP := A.allocPhys msg.length
          let cS := A.allocSlots msg.length
          have hphys16 : 16 * cP ≤ physAvail := by
            simpa only [encodeBytesPhysCostGen, heven, hlen_pos, hle_max, and_self, ↓reduceIte, cP] using hphys
          have hslots16 : 16 * cS ≤ slotsAvail := by
            simpa only [encodeBytesSlotsCostGen, heven, hlen_pos, hle_max, and_self, ↓reduceIte, cS] using hslots
          rw [pe_uninit_split464 (ab 0), pe_uninit_split72_8 (ab 0)]
          refine Entails.trans (by simp only [Nat.zero_mul, Nat.sub_zero]; sep_perm : _ ⊢
            A.Heap (physAvail - 0 * cP) (slotsAvail - 0 * cS) ∗
            ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
            ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
            (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
             ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
             ptsToUninit (ab 0 + 72#64) 384 ∗ ptsToUninit (ab 0 + 456#64) 8 ∗
             ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg)) ?_
          refine pe_b5_to_b9 A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab
            hmaxReq hle_max hlen_pos hmsg_toNat cap h2cap hcap_pos hcap_le hphys16 hslots16 _ fun q0 q1 q2 q3 => ?_
          refine Entails.trans (by sep_perm : _ ⊢
            A.Heap (physAvail - 4 * cP) (slotsAvail - 4 * cS) ∗
            ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
            ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
            (BufInitOwn A.Block cap q3 ∗ ptsTo (ab 0 + 40#64) .full (leBytes64 q3) ∗
             BufInitOwn A.Block cap q2 ∗ ptsTo (ab 0 + 48#64) .full (leBytes64 q2) ∗
             BufInitOwn A.Block cap q1 ∗ ptsTo (ab 0 + 56#64) .full (leBytes64 q1) ∗
             BufInitOwn A.Block cap q0 ∗ ptsTo (ab 0 + 64#64) .full (leBytes64 q0) ∗
             ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 72#64) 384 ∗ ptsToUninit (ab 0 + 456#64) 8 ∗
             ptsToUninit sretPtr 0x190 ∗ ptsTo msgPtr dqMsg msg)) ?_
          refine pe_b9_to_b13 A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab
            hmaxReq hle_max hlen_pos hmsg_toNat cap h2cap hcap_pos hcap_le hphys16 hslots16 _ fun q4 q5 q6 q7 => ?_
          refine pe_b13_to_b21 A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab
            hmaxReq hle_max hlen_pos hmsg_toNat cap h2cap hcap_pos hcap_le hphys16 hslots16 _ fun q8 q9 q10 q11 q12 q13 q14 q15 => ?_
          -- B21: reload 8 spilled pointers -> B23
          prog_enter
          iterate 4 (prog_pure; prog_load; prog_pure_n 2; prog_load)
          prog_term
          refine Entails.trans (by sep_perm) (pe_b23_ok A sretPtr msgPtr dqMsg msg physAvail slotsAvail ab hsret_bnd hmsg_bnd ha464
            _ (pe_reclaim_spills72 (ab 0) q0 q1 q2 q3 q4 q5 q6 q7)
            cap (physAvail - 16 * cP) (slotsAvail - 16 * cS)
            q15 q0 q1 q2 q3 q4 q5 q6 q7 q14 q8 q9 q10 q11 q12 q13
            h2cap hcap_le
            (by simp [encodeBytesPhysCostGen, heven, hlen_pos, hle_max, cP])
            (by simp [encodeBytesSlotsCostGen, heven, hlen_pos, hle_max, cS]))
      · -- B2: msg.length > 0x100000
        rename_i hbr_le
        have hlong : msg.length > 0x100000 := by
          have := mt (pe_hi_iff hmsg_lt64).mpr hbr_le; omega
        have hnle : ¬ (msg.length ≤ 0x100000) := by omega
        rw [pe_sret_err_split sretPtr]
        prog_enter; prog_steps_block; prog_steps_block
        exact Entails.trans (by sep_perm) (hB25_err .messageLengthTooLong (by simp [polyEncodeBytesVal, hnot_odd, hlong])
          (by simp [encodeBytesPhysCostGen, hnle]) (by simp [encodeBytesSlotsCostGen, hnle]))
  have habi := abiCallOk_of_wpProgCall (tp := 0#64) (sym := 4) (ccId := 0) (spec := topSpec)
    (peLinked A hpl hcode hshim hmemcpy) rfl hsig hwp
  refine AbiCallOk.conseq (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec
      GeneratedLean.VDec.SpqrV5PolyEncBytesDecomp.spqrPolyEncBytes_cc (0x230 + A.allocStackNeed) topSpec)
    (Nat.le_refl _) (fun rb => ?_)
    (fun _ _ => by dsimp only [polyEncoderEncodeBytesUnifiedTag64Spec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, topSpec]; exact Entails.rfl)
    habi
  dsimp only [polyEncoderEncodeBytesUnifiedTag64Spec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, topSpec]
  refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hsret, hlt, hmsg, hp, hs⟩ => ?_
  refine pure_sepConj_intro_left ⟨?_, hsret, hlt, hmsg, hp, hs⟩ Entails.rfl
  change [Val.int .w64 rb.x8, Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _
  rw [hx8, hx0, hx1]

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
