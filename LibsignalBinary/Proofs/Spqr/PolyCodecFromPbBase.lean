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
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `Poly{Encoder,Decoder}::from_pb` Shared Pure & Memory Base (`PolyCodecFromPbBase`)

Shared placement/code-context bundles, pure panic-freedom and `SortedSetPtWf` lemmas for
`PolyEncoder.fromPb` and `PolyDecoder.fromPb`, generous heap-budget bounds, `FlatVecSliceOwn`
`memcpy` relocation, `.rodata.cst16+0x180` extraction, and unaligned stack-staging byte-shuffle
lemmas for `LibsignalBinary.Proofs.Spqr.PolyCodec{Enc,Dec}FromPb`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
  bupd_intro bupd_mono bupd_sepConj
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.Pure (readSlice)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveInBufSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface optAllocCost)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Pt SortedSetPt Poly Point PolyEncoder ProtoPolynomialEncoder
  PolyDecoder ProtoPolynomialDecoder PolynomialError u16FromBeBytes
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn PointOwn PointSliceOwn
  SortedSetPtOwn SortedSetSliceOwn PolyEncoderOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  SpqrPolyExtDeps polyEncoderFromPbAtom polyDecoderFromPbAtom SortedSetPtWf PolyDecoderWf
  SortedSetPtWf.push polyErrorByte PolyEncoderErrOwn PolyEncoderResOwn
  rev16_le16_eq_u16FromBeBytes gf16ListLeBytes_nil ptListLeBytes_nil
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (SpqrDropPlacement SpqrDropCodeCtx FlatVecSliceOwn hdr24_to_uninit)
open LibsignalBinary.Generated.Spqr (cst16_off180Atom)

/-! ## 1. Placement, Persistent Code/ROData Context, & `.rodata.cst16+0x180` -/

@[expose] def encFromPbCallOffsets : List Nat :=
  [0x124, 0x130, 0x1ac, 0x1d8, 0x230, 0x23c, 0x248, 0x254, 0x260, 0x26c, 0x278, 0x284, 0x290, 0x29c,
   0x2a8, 0x2b4, 0x2c0, 0x2cc, 0x2d8, 0x2e4, 0x2f0, 0x2fc, 0x308, 0x314, 0x320, 0x32c, 0x338, 0x344,
   0x350, 0x35c, 0x368, 0x374, 0x380, 0x38c, 0x398, 0x3a4, 0x4a8, 0x4b4, 0x51c, 0x57c, 0x5b0, 0x5c8,
   0x5f4, 0x618, 0x640, 0x65c]

@[expose] def decFromPbCallOffsets : List Nat :=
  [0xe0, 0xec, 0x22c, 0x24c, 0x258, 0x27c, 0x2c0, 0x2fc, 0x32c, 0x368, 0x384, 0x3a0, 0x3b4,
   0x3cc, 0x3e0, 0x3f4, 0x408, 0x41c, 0x430, 0x444, 0x458, 0x46c, 0x480, 0x494, 0x4a8, 0x4bc, 0x4d0]

/-- Veneer-absence invariants for `PolyEncoder::from_pb` and `PolyDecoder::from_pb`. -/
structure SpqrPolyFromPbPlacement (pl : LinkPlacement) : Prop where
  ven_enc_from_pb : ∀ off ∈ encFromPbCallOffsets, pl.veneerAt polyEncoderFromPbAtom.id off = none := by decide
  ven_dec_from_pb : ∀ off ∈ decFromPbCallOffsets, pl.veneerAt polyDecoderFromPbAtom.id off = none := by decide
  drop_pl : SpqrDropPlacement pl

/-- Persistent `.text` and `.rodata` bundle for `Poly{Encoder,Decoder}::from_pb`. -/
@[expose] def SpqrPolyFromPbCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded polyEncoderFromPbAtom pl ∗ CodeAtomLoaded polyDecoderFromPbAtom pl ∗
  RODataAtomLoaded cst16_off180Atom pl ∗ SpqrDropCodeCtx pl

instance instSepPersistentSpqrPolyFromPbCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrPolyFromPbCodeCtx pl) := by unfold SpqrPolyFromPbCodeCtx; infer_instance

theorem cst16_off180_bytes_eq : cst16_off180Atom.bytes = leBytes64 0#64 ++ leBytes64 1#64 := by decide

theorem roData_cst16_off180 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off180Atom pl ⊢
      ⌜(pl.atomAddr cst16_off180Atom.id).toNat % 16 = 0 ∧
        (pl.atomAddr cst16_off180Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded (leBytes64 0#64 ++ leBytes64 1#64) := by
  refine Entails.trans (Entails.of_eq (pers_dup (RODataAtomLoaded cst16_off180Atom pl))) ?_
  have hb := roDataAtomLoaded_bounds cst16_off180Atom pl
  have hr := roDataAtomLoaded_noRelocs (atom := cst16_off180Atom) (pl := pl)
  rw [cst16_off180_bytes_eq] at hr
  rw [show cst16_off180Atom.align.max 1 = 16 by decide, show cst16_off180Atom.size = 16 by decide] at hb
  exact sepConj_mono hb hr

theorem reaches_with_cst16_off180 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hro : ctx ⊢ RODataAtomLoaded cst16_off180Atom pl)
    (hk : (pl.atomAddr cst16_off180Atom.id).toNat % 16 = 0 →
      (pl.atomAddr cst16_off180Atom.id).toNat + 16 ≤ 2 ^ 48 →
      Reaches onExit pc (ctx ∗ ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded
        (leBytes64 0#64 ++ leBytes64 1#64) ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  have hdup : (ctx ∗ R) ⊢ (⌜(pl.atomAddr cst16_off180Atom.id).toNat % 16 = 0 ∧
      (pl.atomAddr cst16_off180Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
      (ctx ∗ ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded
        (leBytes64 0#64 ++ leBytes64 1#64) ∗ R)) :=
    Entails.trans (sepConj_mono_left R (Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans hro (roData_cst16_off180 pl))))) (by sep_perm)
  exact Reaches.mono_pre hdup (Reaches.pure_left fun ⟨hal, hbnd⟩ => hk hal hbnd)

/-! ## 2. Pure Totality, Prefix Decomposition, & `PolyDecoderWf` Lemmas -/

/-- Total big-endian byte-pair decoder matching `Poly.bytesToGF16List` on even-length inputs. -/
@[expose] def bytesToGF16Val : List (BitVec 8) → List GF16
  | [] | [_] => []
  | b0 :: b1 :: rest => GF16.new (u16FromBeBytes b0 b1) :: bytesToGF16Val rest

theorem bytesToGF16Val_length :
    ∀ (bs : List (BitVec 8)), bs.length % 2 = 0 → (bytesToGF16Val bs).length = bs.length / 2
  | [], _ => rfl
  | [_], h => by simp at h
  | _ :: _ :: rest, h => by
    simp only [bytesToGF16Val, List.length_cons,
      bytesToGF16Val_length rest (by simp [List.length_cons] at h; omega)]; omega

theorem bytesToGF16List_eq_ok :
    ∀ (bs : List (BitVec 8)), bs.length % 2 = 0 → Poly.bytesToGF16List bs = .ok (bytesToGF16Val bs)
  | [], _ => rfl
  | [_], h => by simp at h
  | b0 :: b1 :: rest, h => by
    simp only [Poly.bytesToGF16List, bytesToGF16Val,
      bytesToGF16List_eq_ok rest (by simp [List.length_cons] at h; omega)]; rfl

theorem bytesToGF16Val_append_even :
    ∀ (xs ys : List (BitVec 8)), xs.length % 2 = 0 →
      bytesToGF16Val (xs ++ ys) = bytesToGF16Val xs ++ bytesToGF16Val ys
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | b0 :: b1 :: rest, ys, h => by
    simp only [List.cons_append, bytesToGF16Val,
      bytesToGF16Val_append_even rest ys (by simp [List.length_cons] at h; omega)]

theorem bytesToGF16Val_take_step (bs : List (BitVec 8)) (k : Nat) (h2 : 2 * (k + 1) ≤ bs.length) :
    bytesToGF16Val (bs.take (2 * (k + 1))) =
      bytesToGF16Val (bs.take (2 * k)) ++
        [GF16.new (u16FromBeBytes (bs[2 * k]'(by omega)) (bs[2 * k + 1]'(by omega)))] := by
  have h1 := List.take_succ_eq_append_getElem (l := bs) (i := 2 * k) (by omega)
  have h2' := List.take_succ_eq_append_getElem (l := bs) (i := 2 * k + 1) (by omega)
  have hsplit : bs.take (2 * (k + 1)) =
      bs.take (2 * k) ++ [bs[2 * k]'(by omega), bs[2 * k + 1]'(by omega)] := by
    simpa [Nat.mul_add, List.append_assoc] using h2'.trans (by rw [h1, List.append_assoc]; rfl)
  rw [hsplit, bytesToGF16Val_append_even _ _ (by rw [List.length_take_of_le (by omega)]; omega)]; rfl

/-- Total model of `PolyEncoder.decodePbPoints`. -/
@[expose] def decodePbPointsVal : List (List (BitVec 8)) → Except PolynomialError (List Point)
  | [] => .ok []
  | pts :: rest =>
    if pts.length % 2 != 0 then .error .serializationInvalid
    else (decodePbPointsVal rest).map ({ value := bytesToGF16Val pts } :: ·)

theorem decodePbPoints_eq_ok :
    ∀ xss : List (List (BitVec 8)), PolyEncoder.decodePbPoints xss = .ok (decodePbPointsVal xss)
  | [] => rfl
  | pts :: rest => by
    unfold PolyEncoder.decodePbPoints decodePbPointsVal; by_cases hodd : (pts.length % 2 != 0) = true
    · simp [hodd]; rfl
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte,
        bytesToGF16List_eq_ok pts (by simp at hodd; exact hodd), decodePbPoints_eq_ok rest]
      cases decodePbPointsVal rest <;> rfl

/-- Total model of `PolyEncoder.decodePbPolys`. -/
@[expose] def decodePbPolysVal : List (List (BitVec 8)) → Except PolynomialError (List Poly)
  | [] => .ok []
  | polyBytes :: rest =>
    if polyBytes.isEmpty || polyBytes.length % 2 == 1 then .error .serializationInvalid
    else (decodePbPolysVal rest).map ({ coefficients := bytesToGF16Val polyBytes } :: ·)

theorem decodePbPolys_eq_ok :
    ∀ xss : List (List (BitVec 8)), PolyEncoder.decodePbPolys xss = .ok (decodePbPolysVal xss)
  | [] => rfl
  | polyBytes :: rest => by
    unfold PolyEncoder.decodePbPolys Poly.deserialize decodePbPolysVal
    by_cases hbad : (polyBytes.isEmpty || polyBytes.length % 2 == 1) = true
    · simp [hbad]; rfl
    · have heven : polyBytes.length % 2 = 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad; omega
      simp only [hbad, Bool.false_eq_true, ↓reduceIte, bytesToGF16List_eq_ok polyBytes heven,
        decodePbPolys_eq_ok rest]
      cases decodePbPolysVal rest <;> rfl

/-- Total model of `PolyEncoder.fromPb`. -/
@[expose] def polyEncoderFromPbVal (pb : ProtoPolynomialEncoder) :
    Except PolynomialError PolyEncoder :=
  if !pb.pts.isEmpty then
    if !pb.polys.isEmpty || pb.pts.length != 16 then .error .serializationInvalid
    else (decodePbPointsVal pb.pts).map fun out => { idx := pb.idx, s := .points out }
  else if pb.polys.length == 16 then
    (decodePbPolysVal pb.polys).map fun out => { idx := pb.idx, s := .polys out }
  else .error .serializationInvalid

theorem polyEncoder_fromPb_eq_ok (pb : ProtoPolynomialEncoder) :
    PolyEncoder.fromPb pb = .ok (polyEncoderFromPbVal pb) := by
  unfold PolyEncoder.fromPb polyEncoderFromPbVal CryptoVerification.LibsignalSpqrV1.NUM_POLYS
    CryptoVerification.LibsignalSpqrV1.CHUNK_SIZE
  simp only [show (32 / 2 : Nat) = 16 from rfl]
  by_cases hpts : (!pb.pts.isEmpty) = true
  · simp only [hpts, ↓reduceIte]; by_cases hpolys : (!pb.polys.isEmpty) = true
    · simp [hpolys]; rfl
    · simp only [hpolys, Bool.false_eq_true, Bool.false_or, ↓reduceIte]
      by_cases hlen : (pb.pts.length != 16) = true
      · simp [hlen]; rfl
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte, decodePbPoints_eq_ok pb.pts]
        cases decodePbPointsVal pb.pts <;> rfl
  · simp only [hpts, Bool.false_eq_true, ↓reduceIte]
    by_cases hlen : (pb.polys.length == 16) = true
    · simp only [hlen, ↓reduceIte, decodePbPolys_eq_ok pb.polys]; cases decodePbPolysVal pb.polys <;> rfl
    · simp [hlen]; rfl

/-- Total model of `PolyDecoder.pushChunksExact4` on 4-byte-aligned byte lists. -/
@[expose] def pushChunksExact4Val : List (BitVec 8) → SortedSetPt → SortedSetPt
  | [], v => v
  | b0 :: b1 :: b2 :: b3 :: rest, v =>
    let pt : Pt := { x := GF16.new (u16FromBeBytes b0 b1), y := GF16.new (u16FromBeBytes b2 b3) }
    pushChunksExact4Val rest (v.push pt).1
  | _, v => v

theorem pushChunksExact4_eq_ok :
    ∀ (bs : List (BitVec 8)) (v : SortedSetPt), bs.length % 4 = 0 →
      PolyDecoder.pushChunksExact4 bs v = .ok (pushChunksExact4Val bs v)
  | [], _, _ => rfl
  | [_], _, h | [_, _], _, h | [_, _, _], _, h => by simp at h
  | _ :: _ :: _ :: _ :: rest, _, h => by
    have hrest : rest.length % 4 = 0 := by simp [List.length_cons] at h; omega
    unfold PolyDecoder.pushChunksExact4 pushChunksExact4Val Pt.deserialize
    exact pushChunksExact4_eq_ok rest _ hrest

theorem pushChunksExact4Val_wf :
    ∀ (bs : List (BitVec 8)) (v : SortedSetPt), SortedSetPtWf v →
      SortedSetPtWf (pushChunksExact4Val bs v)
  | [], _, hwf | [_], _, hwf | [_, _], _, hwf | [_, _, _], _, hwf => hwf
  | _ :: _ :: _ :: _ :: rest, _, hwf =>
    pushChunksExact4Val_wf rest _ (SortedSetPtWf.push hwf _)

/-- Total model of `PolyDecoder.decodeDecoderPbPts`. -/
@[expose] def decodeDecoderPbPtsVal :
    List (List (BitVec 8)) → Except PolynomialError (List SortedSetPt)
  | [] => .ok []
  | pts :: rest =>
    if pts.length % 4 != 0 then .error .serializationInvalid
    else match decodeDecoderPbPtsVal rest with
      | .error e => .error e
      | .ok tail => .ok (pushChunksExact4Val pts SortedSetPt.new :: tail)

theorem decodeDecoderPbPts_eq_ok :
    ∀ xss : List (List (BitVec 8)),
      PolyDecoder.decodeDecoderPbPts xss = .ok (decodeDecoderPbPtsVal xss)
  | [] => rfl
  | pts :: rest => by
    unfold PolyDecoder.decodeDecoderPbPts decodeDecoderPbPtsVal
    have hcap_eq : SortedSetPt.withCapacity (pts.length / 4) = SortedSetPt.new := rfl
    rw [hcap_eq]
    by_cases hrem : (pts.length % 4 != 0) = true
    · simp [hrem]; rfl
    · have h4 : pts.length % 4 = 0 := by simp at hrem; exact hrem
      simp only [hrem, Bool.false_eq_true, ↓reduceIte,
        pushChunksExact4_eq_ok pts SortedSetPt.new h4, decodeDecoderPbPts_eq_ok rest]
      cases decodeDecoderPbPtsVal rest <;> rfl

theorem decodeDecoderPbPtsVal_wf :
    ∀ (xss : List (List (BitVec 8))) (out : List SortedSetPt),
      decodeDecoderPbPtsVal xss = .ok out → ∀ s ∈ out, SortedSetPtWf s
  | [], out, h => by simp [decodeDecoderPbPtsVal] at h; subst h; intro _ hm; nomatch hm
  | pts :: rest, out, h => by
    unfold decodeDecoderPbPtsVal at h; split at h
    · cases h
    · cases htail : decodeDecoderPbPtsVal rest with
      | error e => rw [htail] at h; cases h
      | ok tail =>
        rw [htail] at h; cases h; intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact pushChunksExact4Val_wf pts SortedSetPt.new List.Pairwise.nil
        · exact decodeDecoderPbPtsVal_wf rest tail htail s hs'

/-- Total model of `PolyDecoder.fromPb`. -/
@[expose] def polyDecoderFromPbVal (pb : ProtoPolynomialDecoder) :
    Except PolynomialError PolyDecoder :=
  if pb.pts.length != 16 then .error .serializationInvalid
  else match decodeDecoderPbPtsVal pb.pts with
    | .error e => .error e
    | .ok outPts => .ok { ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete, pts := outPts }

theorem polyDecoder_fromPb_eq_ok (pb : ProtoPolynomialDecoder) :
    PolyDecoder.fromPb pb = .ok (polyDecoderFromPbVal pb) := by
  unfold PolyDecoder.fromPb polyDecoderFromPbVal
  by_cases hlen : (pb.pts.length != 16) = true
  · simp [hlen]; rfl
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte, decodeDecoderPbPts_eq_ok pb.pts]
    cases decodeDecoderPbPtsVal pb.pts <;> rfl

theorem polyDecoderFromPbVal_wf {pb : ProtoPolynomialDecoder} {dec : PolyDecoder}
    (hok : polyDecoderFromPbVal pb = .ok dec) : PolyDecoderWf dec := by
  unfold polyDecoderFromPbVal at hok; split at hok
  · cases hok
  · cases hpts : decodeDecoderPbPtsVal pb.pts with
    | error e => rw [hpts] at hok; cases hok
    | ok outPts => rw [hpts] at hok; cases hok; exact decodeDecoderPbPtsVal_wf pb.pts outPts hpts

/-! ## 3. Heap Costs, `MAX_MALLOC_REQ` Guards, & 64-Bit Tag Refinement -/

@[expose] def optAllocPhys (req : Nat) : Nat := if req = 0 then 0 else mallocPhysCost req
@[expose] def optAllocSlots (req : Nat) : Nat := if req = 0 then 0 else mallocSlotsCost req

@[expose] def encFromPbPhysCost (pb : ProtoPolynomialEncoder) : Nat :=
  16 * mallocPhysCost 2 + (pb.pts.map fun bs => optAllocPhys (2 * bs.length)).sum +
    (pb.polys.map fun bs => optAllocPhys bs.length).sum

@[expose] def encFromPbSlotsCost (pb : ProtoPolynomialEncoder) : Nat :=
  16 * mallocSlotsCost 2 + (pb.pts.map fun bs => optAllocSlots (2 * bs.length)).sum +
    (pb.polys.map fun bs => optAllocSlots bs.length).sum

@[expose] def decFromPbPhysCost (pb : ProtoPolynomialDecoder) : Nat :=
  (pb.pts.map fun bs => optAllocPhys bs.length).sum
@[expose] def decFromPbSlotsCost (pb : ProtoPolynomialDecoder) : Nat :=
  (pb.pts.map fun bs => optAllocSlots bs.length).sum

@[expose] def PolyEncFromPbMaxOk (pb : ProtoPolynomialEncoder) : Prop :=
  (∀ bs ∈ pb.pts, 2 * bs.length ≤ MAX_MALLOC_REQ) ∧ (∀ bs ∈ pb.polys, bs.length ≤ MAX_MALLOC_REQ)
@[expose] def PolyDecFromPbMaxOk (pb : ProtoPolynomialDecoder) : Prop :=
  ∀ bs ∈ pb.pts, bs.length ≤ MAX_MALLOC_REQ

theorem req_le_max_of_cost {req physAvail : Nat} (hcost : mallocPhysCost req ≤ physAvail)
    (hbound : req ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ) : req ≤ MAX_MALLOC_REQ := by
  rcases hbound with h | hpa
  · exact h
  · unfold mallocPhysCost at hcost; by_cases hlt : req < MMAP_THRESHOLD
    · unfold MMAP_THRESHOLD at hlt; unfold MAX_MALLOC_REQ; omega
    · simp only [hlt, ↓reduceIte] at hcost
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize at hcost; omega

/-- Allocator-parametric external dependency bundle for `Poly{Encoder,Decoder}::from_pb`. -/
structure SpqrFromPbDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) where
  A : AllocIface onExit pl ctx
  shim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  memcpy_ok : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)
  memmove_ok : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff)

/-- Lift a legacy `SpqrPolyExtDeps` (`MallocngIface`) bundle into `SpqrFromPbDeps`. -/
@[expose] def SpqrFromPbDeps.ofPolyExtDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {allocSN deallocSN reallocSN : Nat}
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    SpqrFromPbDeps onExit pl ctx where
  A := hdeps.toAllocIface
  shim_ok := hdeps.shim_ok
  memcpy_ok := hdeps.memcpy_ok
  memmove_ok := hdeps.memmove_ok

/-- Exact branch-guarded generic cost of `PolyDecoder::from_pb` under per-allocation cost `c`. -/
@[expose] def decFromPbExactCost (c : Nat → Nat) (pb : ProtoPolynomialDecoder) : Nat :=
  if pb.pts.length = 16 then (pb.pts.map fun bs => optAllocCost c bs.length).sum else 0

/-- Exact branch-guarded generic cost of `PolyEncoder::from_pb` under per-allocation cost `c`. -/
@[expose] def encFromPbExactCost (c : Nat → Nat) (pb : ProtoPolynomialEncoder) : Nat :=
  if !pb.pts.isEmpty then
    if pb.polys.isEmpty && pb.pts.length == 16 then
      (pb.pts.map fun bs => optAllocCost c (2 * bs.length)).sum
    else 0
  else if pb.polys.length == 16 then
    16 * c 2 + (pb.polys.map fun bs => optAllocCost c bs.length).sum
  else 0

/-- Exact branch-guarded per-allocation request cap for `PolyDecoder::from_pb`. -/
@[expose] def PolyDecFromPbExactMaxOk (maxReq : Nat) (pb : ProtoPolynomialDecoder) : Prop :=
  pb.pts.length = 16 → ∀ bs ∈ pb.pts, bs.length ≤ maxReq

/-- Exact branch-guarded per-allocation request cap for `PolyEncoder::from_pb`. -/
@[expose] def PolyEncFromPbExactMaxOk (maxReq : Nat) (pb : ProtoPolynomialEncoder) : Prop :=
  (!pb.pts.isEmpty → pb.polys.isEmpty → pb.pts.length = 16 →
    ∀ bs ∈ pb.pts, 2 * bs.length ≤ maxReq) ∧
  (pb.pts.isEmpty → pb.polys.length = 16 →
    2 ≤ maxReq ∧ ∀ bs ∈ pb.polys, bs.length ≤ maxReq)

theorem optAllocCost_mallocPhys (r : Nat) : optAllocCost mallocPhysCost r = optAllocPhys r := rfl
theorem optAllocCost_mallocSlots (r : Nat) : optAllocCost mallocSlotsCost r = optAllocSlots r := rfl

theorem decFromPbExactCost_le_mallocPhys (pb : ProtoPolynomialDecoder) :
    decFromPbExactCost mallocPhysCost pb ≤ decFromPbPhysCost pb := by
  unfold decFromPbExactCost decFromPbPhysCost
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem decFromPbExactCost_le_mallocSlots (pb : ProtoPolynomialDecoder) :
    decFromPbExactCost mallocSlotsCost pb ≤ decFromPbSlotsCost pb := by
  unfold decFromPbExactCost decFromPbSlotsCost
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem encFromPbExactCost_le_mallocPhys (pb : ProtoPolynomialEncoder) :
    encFromPbExactCost mallocPhysCost pb ≤ encFromPbPhysCost pb := by
  unfold encFromPbExactCost encFromPbPhysCost
  split
  · split
    · change (pb.pts.map fun bs => optAllocPhys (2 * bs.length)).sum ≤ _; omega
    · exact Nat.zero_le _
  · split
    · change 16 * mallocPhysCost 2 + (pb.polys.map fun bs => optAllocPhys bs.length).sum ≤ _; omega
    · exact Nat.zero_le _

theorem encFromPbExactCost_le_mallocSlots (pb : ProtoPolynomialEncoder) :
    encFromPbExactCost mallocSlotsCost pb ≤ encFromPbSlotsCost pb := by
  unfold encFromPbExactCost encFromPbSlotsCost
  split
  · split
    · change (pb.pts.map fun bs => optAllocSlots (2 * bs.length)).sum ≤ _; omega
    · exact Nat.zero_le _
  · split
    · change 16 * mallocSlotsCost 2 + (pb.polys.map fun bs => optAllocSlots bs.length).sum ≤ _; omega
    · exact Nat.zero_le _

private theorem list_sum_mem_le {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (x : α), x ∈ xs → f x ≤ (xs.map f).sum
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hy
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (list_sum_mem_le f ys x hy) (Nat.le_add_left _ _)

theorem polyDecFromPbExactMaxOk_of_malloc {pb : ProtoPolynomialDecoder} {physAvail : Nat}
    (hmax : PolyDecFromPbMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hp : decFromPbPhysCost pb ≤ physAvail) :
    PolyDecFromPbExactMaxOk MAX_MALLOC_REQ pb := by
  intro _ bs hbs
  rcases hmax with hm | hpa
  · exact hm bs hbs
  · by_cases h0 : bs.length = 0
    · rw [h0]; exact Nat.zero_le _
    · have hle : mallocPhysCost bs.length ≤ physAvail := by
        have hmem := list_sum_mem_le (fun x : List (BitVec 8) => optAllocPhys x.length) pb.pts bs hbs
        unfold optAllocPhys at hmem; simp only [h0, ↓reduceIte] at hmem
        exact Nat.le_trans hmem hp
      exact req_le_max_of_cost hle (Or.inr hpa)

theorem polyEncFromPbExactMaxOk_of_malloc {pb : ProtoPolynomialEncoder} {physAvail : Nat}
    (hmax : PolyEncFromPbMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hp : encFromPbPhysCost pb ≤ physAvail) :
    PolyEncFromPbExactMaxOk MAX_MALLOC_REQ pb := by
  constructor
  · intro _ _ _ bs hbs
    rcases hmax with ⟨hm, _⟩ | hpa
    · exact hm bs hbs
    · by_cases h0 : 2 * bs.length = 0
      · rw [h0]; exact Nat.zero_le _
      · have hle : mallocPhysCost (2 * bs.length) ≤ physAvail := by
          have hmem := list_sum_mem_le
            (fun x : List (BitVec 8) => optAllocPhys (2 * x.length)) pb.pts bs hbs
          have hopt : optAllocPhys (2 * bs.length) = mallocPhysCost (2 * bs.length) := by
            unfold optAllocPhys; simp [h0]
          rw [hopt] at hmem
          unfold encFromPbPhysCost at hp; omega
        exact req_le_max_of_cost hle (Or.inr hpa)
  · intro _ _
    refine ⟨by decide, fun bs hbs => ?_⟩
    rcases hmax with ⟨_, hm⟩ | hpa
    · exact hm bs hbs
    · by_cases h0 : bs.length = 0
      · rw [h0]; exact Nat.zero_le _
      · have hle : mallocPhysCost bs.length ≤ physAvail := by
          have hmem := list_sum_mem_le
            (fun x : List (BitVec 8) => optAllocPhys x.length) pb.polys bs hbs
          have hopt : optAllocPhys bs.length = mallocPhysCost bs.length := by
            unfold optAllocPhys; simp [h0]
          rw [hopt] at hmem
          unfold encFromPbPhysCost at hp; omega
        exact req_le_max_of_cost hle (Or.inr hpa)

/-- Stronger output predicate for `PolyEncoder::from_pb` recording the 64-bit zero-extended
discriminant (`0#64` / `1#64`) at `outPtr + 0x00..+0x08` (`pad0 = [0, 0, 0, 0]`). -/
@[expose] def PolyEncoderResTag64Own (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (res : Except PolynomialError PolyEncoder) : SepProp :=
  match res with
  | .ok enc =>
    ∃ₛ pad1 : List (BitVec 8), ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗
      ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
      match enc.s with
      | .points pts =>
        ⌜pts.length = 16⌝ ∗ ptsToU64 ptr .full 0#64 ∗ PointSliceOwn block (ptr + 8#64) .full pts
      | .polys polys =>
        ⌜polys.length = 16⌝ ∗ ptsToU64 ptr .full 1#64 ∗
          LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn block (ptr + 8#64) .full polys
  | .error err => PolyEncoderErrOwn ptr err

theorem polyEncoderResTag64Own_entails_resOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (res : Except PolynomialError PolyEncoder) :
    PolyEncoderResTag64Own block ptr res ⊢ PolyEncoderResOwn block ptr res := by
  cases res with
  | error _ => exact Entails.rfl
  | ok enc =>
    dsimp only [PolyEncoderResTag64Own, PolyEncoderResOwn, PolyEncoderOwn]
    apply sepExists_elim; intro pad1; apply pure_sepConj_elim_left; intro ⟨hbnd, hpad1⟩
    refine Entails.trans ?_ (sepExists_intro _ [0#8, 0#8, 0#8, 0#8])
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    have hsplit (w64 : BitVec 64) (w32 : BitVec 32)
        (hb : leBytes64 w64 = leBytes32 w32 ++ [0#8, 0#8, 0#8, 0#8]) :
        ptsToU64 ptr .full w64 =
          (ptsToU32 ptr .full w32 ∗ ptsTo (ptr + 4#64) .full [0#8, 0#8, 0#8, 0#8]) := by
      change ptsTo ptr .full (leBytes64 w64) = _
      rw [hb, ptsTo_append (by simp)]; rfl
    cases enc.s with
    | points _ => dsimp only; apply pure_sepConj_intro_left ⟨hbnd, rfl, hpad1⟩; rw [hsplit 0#64 0#32 (by decide)]; sep_cancel
    | polys _ => dsimp only; apply pure_sepConj_intro_left ⟨hbnd, rfl, hpad1⟩; rw [hsplit 1#64 1#32 (by decide)]; sep_cancel

/-! ## 4. Framing, Slice Splitting, `FlatVecSliceOwn` Relocation, & Unaligned Shuffle Helpers -/

theorem mono_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_cur : MachineRegs} {P_rest Q_rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hreach : Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ Q_rest) post)
    (hmono : P_rest ⊢ Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ P_rest) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hmono)) hreach

theorem add_ofNat_bound {ptr : BitVec 64} {n1 n2 : Nat}
    (hbnd : ptr.toNat + (n1 + n2) ≤ 2 ^ 64) :
    (ptr + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
  by_cases hn2 : n2 = 0
  · subst hn2; have := (ptr + BitVec.ofNat 64 n1).isLt; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ptr.toNat + n1 < 2 ^ 64)]
    omega

theorem bv_add_ofNat_add (ptr : BitVec 64) (a b : Nat) :
    ptr + BitVec.ofNat 64 a + BitVec.ofNat 64 b = ptr + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem flatVecSliceOwn_append (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) (xs ys : List (List (BitVec 8))) (basePtr : BitVec 64) :
    FlatVecSliceOwn block elemSize elemAlign basePtr (xs ++ ys) =
      (FlatVecSliceOwn block elemSize elemAlign basePtr xs ∗
        FlatVecSliceOwn block elemSize elemAlign (basePtr + BitVec.ofNat 64 (xs.length * 24)) ys) := by
  induction xs generalizing basePtr with
  | nil => simp [FlatVecSliceOwn]
  | cons x xs ih =>
    simp only [List.cons_append, FlatVecSliceOwn, List.length_cons]
    rw [ih (basePtr + 24#64), bv_add_ofNat_add basePtr 24 (xs.length * 24),
      show 24 + xs.length * 24 = (xs.length + 1) * 24 by omega, sepConj_assoc]

theorem byteVecSliceOwn_append (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (xs ys : List (List (BitVec 8))) (basePtr : BitVec 64) :
    SpqrByteVecSliceOwn block basePtr dq (xs ++ ys) =
      (SpqrByteVecSliceOwn block basePtr dq xs ∗
        SpqrByteVecSliceOwn block (basePtr + BitVec.ofNat 64 (xs.length * 24)) dq ys) := by
  induction xs generalizing basePtr with
  | nil => simp [SpqrByteVecSliceOwn]
  | cons x xs ih =>
    simp only [List.cons_append, SpqrByteVecSliceOwn, List.length_cons]
    rw [ih (basePtr + 24#64), bv_add_ofNat_add basePtr 24 (xs.length * 24),
      show 24 + xs.length * 24 = (xs.length + 1) * 24 by omega, sepConj_assoc]

theorem flatVecOwn_reloc {block : BitVec 64 → Nat → SepProp}
    {elemSize elemAlign : Nat} {src : BitVec 64} {bs : List (BitVec 8)} :
    SpqrFlatVecOwn block elemSize elemAlign src .full bs ⊢
      ∃ₛ hdrBs : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜hdrBs.length = 24 ∧ (∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
          (ptsTo dst .full hdrBs ∗ H) ⊢ SpqrFlatVecOwn block elemSize elemAlign dst .full bs)⌝ ∗
        ptsTo src .full hdrBs ∗ H := by
  unfold SpqrFlatVecOwn
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hsrc24, helem, hle, hcap63, hreq63, hne, hal, hbuf_bnd⟩
  let len := bs.length / elemSize
  let hdrBs := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 len)
  let H : SepProp :=
    if cap = 0 then emp
    else ptsTo bufPtr .full bs ∗
      (ptsToUninit (bufPtr + BitVec.ofNat 64 (len * elemSize)) ((cap - len) * elemSize) ∗
        block bufPtr (cap * elemSize))
  have hmerge : ∀ p : BitVec 64, p.toNat + 24 ≤ 2 ^ 64 →
      ptsTo p .full hdrBs = (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) .full bufPtr ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 len)) := by
    intro p _; dsimp only [hdrBs, ptsToU64]
    have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 (BitVec.ofNat 64 cap))
      (bs2 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 len)) (by simp)
    have h2 := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes64 bufPtr)
      (bs2 := leBytes64 (BitVec.ofNat 64 len)) (by simp)
    simp only [List.append_assoc] at h1 ⊢
    rw [h1, show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 cap)).length = 8#64 from rfl,
      h2, show BitVec.ofNat 64 (leBytes64 bufPtr).length = 8#64 from rfl,
      show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
  have hrec : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full hdrBs ∗ H) ⊢ SpqrFlatVecOwn block elemSize elemAlign dst .full bs := by
    intro dst hdst24; rw [hmerge dst hdst24]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr); simp only [↓reduceIte]
    refine pure_sepConj_intro_left ⟨hdst24, helem, hle, hcap63, hreq63, hne, hal, hbuf_bnd⟩ ?_
    dsimp only [H]; by_cases hc0 : cap = 0 <;> simp only [hc0, ↓reduceIte] <;> sep_cancel
  refine Entails.trans ?_ (sepExists_intro _ hdrBs)
  refine Entails.trans ?_ (sepExists_intro _ H)
  refine pure_sepConj_intro_left ⟨by simp [hdrBs], hrec⟩ ?_
  simp only [↓reduceIte]; rw [hmerge src hsrc24]; dsimp only [H]; sep_cancel

private theorem pull_pure_3rd {A B C : SepProp} {φ : Prop} :
    (A ∗ B ∗ (⌜φ⌝ ∗ C)) ⊢ (⌜φ⌝ ∗ (A ∗ B ∗ C)) := by sep_perm

theorem flatVecSliceOwn_reloc {block : BitVec 64 → Nat → SepProp}
    {elemSize elemAlign : Nat} (bss : List (List (BitVec 8))) (src : BitVec 64)
    (hsrc : src.toNat + 24 * bss.length ≤ 2 ^ 64) :
    FlatVecSliceOwn block elemSize elemAlign src bss ⊢
      ∃ₛ hdrBs : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜hdrBs.length = 24 * bss.length ∧ (∀ dst : BitVec 64, dst.toNat + 24 * bss.length ≤ 2 ^ 64 →
          (ptsTo dst .full hdrBs ∗ H) ⊢ FlatVecSliceOwn block elemSize elemAlign dst bss)⌝ ∗
        ptsTo src .full hdrBs ∗ H := by
  induction bss generalizing src with
  | nil =>
    dsimp only [FlatVecSliceOwn]
    refine Entails.trans ?_ (sepExists_intro _ []); refine Entails.trans ?_ (sepExists_intro _ emp)
    exact pure_sepConj_intro_left ⟨rfl, fun _ _ => by rw [ptsTo_nil]; sep_cancel⟩
      (by rw [ptsTo_nil]; sep_cancel)
  | cons bs rest ih =>
    simp only [List.length_cons] at hsrc ⊢; dsimp only [FlatVecSliceOwn]
    have hrest_bnd : (src + 24#64).toNat + 24 * rest.length ≤ 2 ^ 64 :=
      add_ofNat_bound (Nat.le_trans
        (Nat.add_le_add_left (by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]) _) hsrc)
    refine Entails.trans (sepConj_mono flatVecOwn_reloc (ih (src + 24#64) hrest_bnd)) ?_
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs1
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro H1
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro bs2
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro H2
    rw [sepConj_assoc, sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hlen1, hrec1⟩
    refine Entails.trans pull_pure_3rd ?_; apply pure_sepConj_elim_left; rintro ⟨hlen2, hrec2⟩
    refine Entails.trans ?_ (sepExists_intro _ (bs1 ++ bs2))
    refine Entails.trans ?_ (sepExists_intro _ (H1 ∗ H2))
    have hsplit : ∀ p : BitVec 64, ptsTo p .full (bs1 ++ bs2) =
        (ptsTo p .full bs1 ∗ ptsTo (p + 24#64) .full bs2) :=
      fun p => by rw [ptsTo_append (by rw [hlen1, hlen2]; omega), hlen1]
    have hrec12 : ∀ dst : BitVec 64, dst.toNat + 24 * (rest.length + 1) ≤ 2 ^ 64 →
        (ptsTo dst .full (bs1 ++ bs2) ∗ (H1 ∗ H2)) ⊢
          FlatVecSliceOwn block elemSize elemAlign dst (bs :: rest) := by
      intro dst hdst; rw [hsplit dst]; dsimp only [FlatVecSliceOwn]
      have hd24 : dst.toNat + 24 ≤ 2 ^ 64 :=
        Nat.le_trans (Nat.add_le_add_left (by rw [Nat.mul_add]; exact Nat.le_add_left _ _) _) hdst
      have hdrest : (dst + 24#64).toNat + 24 * rest.length ≤ 2 ^ 64 :=
        add_ofNat_bound (Nat.le_trans
          (Nat.add_le_add_left (by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]) _) hdst)
      exact Entails.trans (by sep_perm) (sepConj_mono (hrec1 dst hd24) (hrec2 (dst + 24#64) hdrest))
    refine pure_sepConj_intro_left ⟨by rw [List.length_append, hlen1, hlen2]; omega, hrec12⟩ ?_
    rw [hsplit src]; sep_cancel

theorem proto_dec_hdr40_to_uninit (pbPtr c1 b1 l1 : BitVec 64)
    (ptsNeeded polys : BitVec 32) (isCompByte : BitVec 8) (pad7 : List (BitVec 8))
    (hpad7 : pad7.length = 7) (hbnd : pbPtr.toNat + 0x28 ≤ 2 ^ 64) :
    ((ptsToU64 pbPtr .full c1 ∗ ptsToU64 (pbPtr + 8#64) .full b1 ∗ ptsToU64 (pbPtr + 16#64) .full l1) ∗
      ptsToU32 (pbPtr + 0x18#64) .full ptsNeeded ∗ ptsToU32 (pbPtr + 0x1c#64) .full polys ∗
      ptsToU8 (pbPtr + 0x20#64) .full isCompByte ∗ ptsTo (pbPtr + 0x21#64) .full pad7) ⊢
      |==> ptsToUninit pbPtr 0x28 := by
  have hu24 := hdr24_to_uninit pbPtr c1 b1 l1 (by omega)
  have hu4a : ptsToU32 (pbPtr + 0x18#64) .full ptsNeeded ⊢ |==> ptsToUninit (pbPtr + 0x18#64) 4 :=
    ptsTo_uninit_of_full _ (leBytes32 ptsNeeded)
  have hu4b : ptsToU32 (pbPtr + 0x1c#64) .full polys ⊢ |==> ptsToUninit (pbPtr + 0x1c#64) 4 :=
    ptsTo_uninit_of_full _ (leBytes32 polys)
  have hu1 : ptsToU8 (pbPtr + 0x20#64) .full isCompByte ⊢ |==> ptsToUninit (pbPtr + 0x20#64) 1 :=
    ptsTo_uninit_of_full _ [isCompByte]
  have hu7 : ptsTo (pbPtr + 0x21#64) .full pad7 ⊢ |==> ptsToUninit (pbPtr + 0x21#64) 7 := by
    simpa [hpad7] using ptsTo_uninit_of_full (pbPtr + 0x21#64) pad7
  refine Entails.trans (Entails.trans (sepConj_mono_left _ hu24)
    (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hu4a)
      (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hu4b)
        (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hu1)
          (Entails.trans (sepConj_mono_right _ hu7) (bupd_sepConj _ _))))
          (bupd_sepConj _ _)))) (bupd_sepConj _ _)))) (bupd_sepConj _ _))) (bupd_mono ?_)
  rw [show pbPtr + 0x21#64 = (pbPtr + 0x20#64) + BitVec.ofNat 64 1 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (by decide : 1 + 7 ≤ 2 ^ 64),
    show pbPtr + 0x20#64 = (pbPtr + 0x1c#64) + BitVec.ofNat 64 4 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (by decide : 4 + 8 ≤ 2 ^ 64),
    show pbPtr + 0x1c#64 = (pbPtr + 0x18#64) + BitVec.ofNat 64 4 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (by decide : 4 + 12 ≤ 2 ^ 64),
    show pbPtr + 0x18#64 = pbPtr + BitVec.ofNat 64 24 from rfl,
    ← ptsToUninit_add (by decide : 24 + 16 ≤ 2 ^ 64)]
  exact Entails.rfl

theorem reaches_materialize_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A rest : SepProp}
    (addr : BitVec 64) (n : Nat) {post : BitVec 64 → SepProp}
    (hk : ∀ bs : List (BitVec 8), bs.length = n → Reaches onExit pc (A ∗ ptsTo addr .full bs ∗ rest) post) :
    Reaches onExit pc (A ∗ ptsToUninit addr n ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ ptsToUninit addr n ∗ rest) ⊢ (ptsToUninit addr n ∗ (A ∗ rest)))
    (Reaches.materialize_uninit addr n fun bs hbs =>
      Reaches.mono_pre (by sep_perm : (ptsTo addr .full bs ∗ (A ∗ rest)) ⊢ (A ∗ ptsTo addr .full bs ∗ rest))
        (hk bs hbs))

theorem write_pt_bytes (p : BitVec 64) (pt : Pt) :
    (ptsTo p .full (leBytes16 pt.x.value) ∗ ptsTo (p + 2#64) .full (leBytes16 pt.y.value)) =
      ptsTo p .full (leBytes16 pt.x.value ++ leBytes16 pt.y.value) :=
  (ptsTo_append (by simp)).symm

theorem chunk4_split (p : BitVec 64) (b0 b1 b2 b3 : BitVec 8) (tail : List (BitVec 8))
    (hbnd : p.toNat + (b0 :: b1 :: b2 :: b3 :: tail).length ≤ 2 ^ 64) :
    ptsTo p .full (b0 :: b1 :: b2 :: b3 :: tail) =
      (ptsToU32 p .full (b3 ++ b2 ++ b1 ++ b0) ∗ ptsTo (p + 4#64) .full tail) := by
  have hle32 : leBytes32 (b3 ++ b2 ++ b1 ++ b0) = [b0, b1, b2, b3] := by
    unfold leBytes32; simp only [List.cons.injEq, and_true]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb']; repeat rw [BitVec.getLsbD_append]
      simp [hi, show ¬ (8 + i < 8) by omega, show 8 + i - 8 = i by omega,
        show ¬ (16 + i < 8) by omega, show ¬ (16 + i - 8 < 8) by omega, show 16 + i - 8 - 8 = i by omega,
        show ¬ (24 + i < 8) by omega, show ¬ (24 + i - 8 < 8) by omega,
        show ¬ (24 + i - 8 - 8 < 8) by omega, show 24 + i - 8 - 8 - 8 = i by omega])
  change ptsTo p .full ([b0, b1, b2, b3] ++ tail) = _
  rw [ptsTo_append (by simp only [List.length_cons, List.length_nil] at hbnd ⊢; omega)]
  unfold ptsToU32; rw [hle32]; rfl

theorem rev16_lo16_quad (b0 b1 b2 b3 : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (Arm64.rev16_64 (BitVec.zeroExtend 64 (b3 ++ b2 ++ b1 ++ b0))))).truncate 16 = u16FromBeBytes b0 b1 := by
  have htr (v : BitVec 64) : (BitVec.zeroExtend 64 (BitVec.truncate 32 v)).truncate 16 = v.truncate 16 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  have hz : BitVec.zeroExtend 64 (b3 ++ b2 ++ b1 ++ b0) = (0#32 ++ b3 ++ b2) ++ b1 ++ b0 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
      BitVec.getLsbD_zero, hk, decide_true, Bool.true_and]
    by_cases h8 : k < 8
    · simp [h8]
    · by_cases h16 : k < 16
      · simp [h8, show k - 8 < 8 by omega]
      · by_cases h24 : k < 24
        · simp [h8, show ¬ (k - 8 < 8) by omega, show k - 8 - 8 < 8 by omega]
        · by_cases h32 : k < 32
          · simp [h8, show ¬ (k - 8 < 8) by omega, show ¬ (k - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 < 8 by omega]
          · simp [h8, show ¬ (k - 8 < 8) by omega, show ¬ (k - 8 - 8 < 8) by omega,
              show ¬ (k - 8 - 8 - 8 < 8) by omega, BitVec.getLsbD_of_ge b3 (k - 8 - 8 - 8) (by omega)]
  rw [htr, hz, rev16_le16_eq_u16FromBeBytes]

theorem rev16_hi16_quad (b0 b1 b2 b3 : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (Arm64.rev16_64 (BitVec.zeroExtend 64
      (BitVec.truncate 32 ((BitVec.zeroExtend 64 (b3 ++ b2 ++ b1 ++ b0)) >>> 16)))))).truncate 16 =
      u16FromBeBytes b2 b3 := by
  have htr (v : BitVec 64) : (BitVec.zeroExtend 64 (BitVec.truncate 32 v)).truncate 16 = v.truncate 16 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  have hshr : BitVec.zeroExtend 64
      (BitVec.truncate 32 ((BitVec.zeroExtend 64 (b3 ++ b2 ++ b1 ++ b0)) >>> 16)) = 0#48 ++ b3 ++ b2 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_zero, hk, decide_true, Bool.true_and]
    by_cases h8 : k < 8
    · simp [h8, show k < 32 by omega, show 16 + k < 64 by omega, show ¬ (16 + k < 8) by omega,
        show ¬ (16 + k - 8 < 8) by omega, show 16 + k - 8 - 8 = k by omega]
    · by_cases h16 : k < 16
      · simp [h8, show k - 8 < 8 by omega, show k < 32 by omega, show 16 + k < 64 by omega,
          show ¬ (16 + k < 8) by omega, show ¬ (16 + k - 8 < 8) by omega,
          show ¬ (16 + k - 8 - 8 < 8) by omega, show 16 + k - 8 - 8 - 8 = k - 8 by omega]
      · by_cases h32 : k < 32
        · simp [h8, show ¬ (k - 8 < 8) by omega, show k < 32 by omega, show 16 + k < 64 by omega,
            show ¬ (16 + k < 8) by omega, show ¬ (16 + k - 8 < 8) by omega,
            show ¬ (16 + k - 8 - 8 < 8) by omega, BitVec.getLsbD_of_ge b3 (16 + k - 8 - 8 - 8) (by omega)]
        · simp [h8, show ¬ (k - 8 < 8) by omega, show ¬ (k < 32) by omega]
  rw [htr, hshr, rev16_le16_eq_u16FromBeBytes]

theorem sortedSetPt_push_len_le (s : SortedSetPt) (pt : Pt) :
    (s.push pt).1.vec.length ≤ s.vec.length + 1 := by
  unfold SortedSetPt.push; split
  · split
    · simp
    · simp
    · unfold SortedSetPt.replace; split
      · simp
      · dsimp only; rw [List.length_append, List.length_cons, List.length_take, List.length_drop]; omega
  · simp

theorem w27_and_ffff_eq (w27 : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 ((BitVec.truncate 32 w27) &&& 0xffff#32)) =
      (w27.truncate 16).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  by_cases h16 : i < 16
  · simp [h16, show i < 64 by omega,
      (show ∀ j : Fin 32, j.val < 16 → (0xffff#32).getLsbD j.val = true by decide) ⟨i, hi⟩ h16]
  · simp [h16,
      (show ∀ j : Fin 32, ¬ j.val < 16 → (0xffff#32).getLsbD j.val = false by decide) ⟨i, hi⟩ h16]

theorem ord_cmp_w9_32 (a b : BitVec 16) :
    let w10 := a.zeroExtend 32
    let w9 := b.zeroExtend 32
    let cset : BitVec 64 := if decide (w9 < w10) then 1#64 else 0#64
    let csinv : BitVec 64 := BitVec.zeroExtend 64
      (if decide (w9 ≤ w10) then BitVec.truncate 32 cset else ~~~0#32)
    ((BitVec.truncate 32 csinv) &&& 0xff#32) =
      (if a.toNat = b.toNat then 0#32 else if b.toNat < a.toNat then 1#32 else 0xff#32) := by
  dsimp only
  have ha : a.toNat < 2 ^ 32 := Nat.lt_trans a.isLt (by decide)
  have hb : b.toNat < 2 ^ 32 := Nat.lt_trans b.isLt (by decide)
  simp only [BitVec.lt_def, BitVec.le_def, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rcases Nat.lt_trichotomy a.toNat b.toNat with hlt | heq | hgt
  · simp [show a.toNat ≠ b.toNat by omega, show ¬ (b.toNat < a.toNat) by omega, show ¬ (b.toNat ≤ a.toNat) by omega]
  · simp [heq]
  · simp [hgt, show a.toNat ≠ b.toNat by omega, Nat.le_of_lt hgt]

/-! ## 5. Shared SIMD Preservation, `LDP` Pair, Zero-Slice, & `REV16` Helpers -/

structure SimdCalleeSaved (pre post : MachineRegs) : Prop where
  cs : CalleeSavedPreserved pre { pre with simd := post.simd }

theorem simdCalleeSaved_eq {a b : MachineRegs}
    (h8 : b.simd.v8 = a.simd.v8 := by rfl) (h9 : b.simd.v9 = a.simd.v9 := by rfl)
    (h10 : b.simd.v10 = a.simd.v10 := by rfl) (h11 : b.simd.v11 = a.simd.v11 := by rfl)
    (h12 : b.simd.v12 = a.simd.v12 := by rfl) (h13 : b.simd.v13 = a.simd.v13 := by rfl)
    (h14 : b.simd.v14 = a.simd.v14 := by rfl) (h15 : b.simd.v15 = a.simd.v15 := by rfl) :
    SimdCalleeSaved a b := ⟨by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [h8, h9, h10, h11, h12, h13, h14, h15]⟩

theorem simdCalleeSaved_trans {a b c : MachineRegs}
    (h1 : SimdCalleeSaved a b) (h2 : SimdCalleeSaved b c) : SimdCalleeSaved a c :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    h2.cs.d8_eq.trans h1.cs.d8_eq, h2.cs.d9_eq.trans h1.cs.d9_eq,
    h2.cs.d10_eq.trans h1.cs.d10_eq, h2.cs.d11_eq.trans h1.cs.d11_eq,
    h2.cs.d12_eq.trans h1.cs.d12_eq, h2.cs.d13_eq.trans h1.cs.d13_eq,
    h2.cs.d14_eq.trans h1.cs.d14_eq, h2.cs.d15_eq.trans h1.cs.d15_eq⟩⟩

theorem simdCalleeSaved_of_cs {a b b' c : MachineRegs}
    (h1 : SimdCalleeSaved a b) (h2 : CalleeSavedPreserved b' c)
    (hb : SimdCalleeSaved b b' := by exact simdCalleeSaved_eq) : SimdCalleeSaved a c :=
  simdCalleeSaved_trans h1 (simdCalleeSaved_trans hb
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      h2.d8_eq, h2.d9_eq, h2.d10_eq, h2.d11_eq, h2.d12_eq, h2.d13_eq, h2.d14_eq, h2.d15_eq⟩⟩)

theorem ldp_pair_fst (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [show readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from rfl]; simp

theorem ldp_pair_snd (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [show readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from rfl]; simp

@[expose] def ZeroHdr24SliceOwn (basePtr : BitVec 64) : Nat → SepProp
  | 0 => emp
  | n + 1 => ⌜basePtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToU64 basePtr .full 0#64 ∗
      ptsToU64 (basePtr + 8#64) .full 2#64 ∗ ptsToU64 (basePtr + 16#64) .full 0#64 ∗
      ZeroHdr24SliceOwn (basePtr + 24#64) n

private theorem zeroHdr24SliceOwn_to_flatVecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (helem : elemSize > 0) :
    ∀ (n : Nat) (basePtr : BitVec 64),
      ZeroHdr24SliceOwn basePtr n ⊢ FlatVecSliceOwn block elemSize 2 basePtr (List.replicate n [])
  | 0, _ => Entails.rfl
  | n + 1, basePtr => by
    dsimp only [ZeroHdr24SliceOwn, List.replicate_succ, FlatVecSliceOwn]
    apply pure_sepConj_elim_left; intro hbnd24
    have hhead : (ptsToU64 basePtr .full 0#64 ∗ ptsToU64 (basePtr + 8#64) .full 2#64 ∗
        ptsToU64 (basePtr + 16#64) .full 0#64) ⊢ SpqrFlatVecOwn block elemSize 2 basePtr .full [] := by
      unfold SpqrFlatVecOwn; refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ 2#64)
      simp only [List.length_nil, Nat.zero_div, Nat.zero_mul, ↓reduceIte]
      exact pure_sepConj_intro_left ⟨hbnd24, trivial, Nat.le_refl 0, by decide, by decide,
        by decide, by decide, by have := (2#64 : BitVec 64).isLt; omega⟩ (by sep_cancel)
    exact Entails.trans (by sep_perm)
      (sepConj_mono hhead (zeroHdr24SliceOwn_to_flatVecSliceOwn block elemSize helem n (basePtr + 24#64)))

theorem zeroHdr24SliceOwn_to_sortedSetSliceOwn (block : BitVec 64 → Nat → SepProp)
    (n : Nat) (basePtr : BitVec 64) :
    ZeroHdr24SliceOwn basePtr n ⊢ SortedSetSliceOwn block basePtr .full (List.replicate n SortedSetPt.new) := by
  rw [LibsignalBinary.Proofs.Spqr.PolyDropBase.sortedSetSliceOwn_eq_flatVecSliceOwn, List.map_replicate]
  dsimp only [SortedSetPt.new]; rw [ptListLeBytes_nil]
  exact zeroHdr24SliceOwn_to_flatVecSliceOwn block 4 (by decide) n basePtr

theorem zeroHdr24SliceOwn_to_pointSliceOwn (block : BitVec 64 → Nat → SepProp)
    (n : Nat) (basePtr : BitVec 64) :
    ZeroHdr24SliceOwn basePtr n ⊢ PointSliceOwn block basePtr .full (List.replicate n { value := [] }) := by
  rw [LibsignalBinary.Proofs.Spqr.PolyDropBase.pointSliceOwn_eq_flatVecSliceOwn,
    List.map_replicate, gf16ListLeBytes_nil]
  exact zeroHdr24SliceOwn_to_flatVecSliceOwn block 2 (by decide) n basePtr

theorem pair2_split (p : BitVec 64) (b0 b1 : BitVec 8) (tail : List (BitVec 8))
    (hbnd : p.toNat + (b0 :: b1 :: tail).length ≤ 2 ^ 64) :
    ptsTo p .full (b0 :: b1 :: tail) = (ptsToU16 p .full (b1 ++ b0) ∗ ptsTo (p + 2#64) .full tail) := by
  have hle16 : leBytes16 (b1 ++ b0) = [b0, b1] := by
    unfold leBytes16; simp only [List.cons.injEq, and_true]; constructor <;> (
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi, show ¬ (8 + i < 8) by omega, show 8 + i - 8 = i by omega])
  change ptsTo p .full ([b0, b1] ++ tail) = _
  rw [ptsTo_append (by simp only [List.length_cons, List.length_nil] at hbnd ⊢; omega)]
  unfold ptsToU16; rw [hle16]; rfl

theorem rev16_pair_be16 (b0 b1 : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (Arm64.rev16_64 (BitVec.zeroExtend 64 (b1 ++ b0))))).truncate 16 = u16FromBeBytes b0 b1 := by
  have htr (v : BitVec 64) : (BitVec.zeroExtend 64 (BitVec.truncate 32 v)).truncate 16 = v.truncate 16 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  have hz : BitVec.zeroExtend 64 (b1 ++ b0) = 0#48 ++ b1 ++ b0 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
      BitVec.getLsbD_zero, hk, decide_true, Bool.true_and]
    by_cases h8 : k < 8
    · simp [h8]
    · by_cases h16 : k < 16
      · simp [h8, show k - 8 < 8 by omega]
      · simp [h8, show ¬ (k - 8 < 8) by omega, BitVec.getLsbD_of_ge b1 (k - 8) (by omega)]
  rw [htr, hz, rev16_le16_eq_u16FromBeBytes]

end LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase
