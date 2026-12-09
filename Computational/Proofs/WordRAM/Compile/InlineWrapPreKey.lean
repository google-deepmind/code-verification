/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineScalarOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline `wrapPreKeyWire` entry (lane L1c)

Untrusted. Unconditional inline (macro-free) entry for `AtomicPureOp.wrapPreKeyWire`
(`64 ≤ w`), exporting `atomicWrapPreKeyTbl_OK`, `atomicWrapPreKeyTbl_OKT`,
`atomicWrapPreKeyTbl_covers_wrapPreKeyWire`, and `atomicWrapPreKeyTbl_bnd`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineWrapPreKey

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits
  PB PU32 B U32 hdrT hdrOfV e2eExpectedPreKeyMsg)
open CryptoGames.LibsignalSession (currentVersion versionByte)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoGames.LibsignalSessionApi.Prost (varint key uint32Field bytesField)
open CryptoVerification.E2E (wirePrekey djbKey kyberKey u8Vec ofU8 fitVec PreKeyMessageFields)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp regHp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideBits wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP wideBits_const FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_ofU8)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (castCodBase wideSum_append_small)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (capK take_capK fits_capK len_ofU8
  det_lift finPost_of_tail sp_setup)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (blob_word)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xD xP xA xS xE xF u1 u2 u3 u4 u5
  rdCode wrCode stepCode bodyCode copyLoop)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (finCode)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg ProPre TailPost)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vbyte_succ)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode DetTB detTB_toDetB
  detTB_toBlockExitsTouched)
open Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey (openOut step0 step1 maskLoad32
  lenBlob emit1Pre emit1 emit2 emit3 emit4 varCalc varAdv varBody varLoop emitVar prepAll copyAll
  prepClamp prepZero zeroBody zeroLoop copyPad clampClear closeClamp emptyPreKey guardPre
  walkOpkOpt someOpkArm segOpk walkEk segEk walkIk segIk walkInner segInner walkRegId segRegId
  walkSpk segSpk walkPqspk segPqspk walkKemCt segKemCt nonEmptyPreKey wrapPreKeyFin
  wrapPreKeyExtra emptyPreKey_length someOpkArm_length nonEmptyPreKey_length wrapPreKeyFin_length
  PreKeyLayout VSpec wrapPreKey_detTB)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (GenOKT GenOKT.of_genOK genTouched_un
  InlineOp.OKT InlineTbl.OKT)

/-! ## 1. `Prost.varint` and `PreKeyMessageFields.bytes` characterization -/

section WireFacts

theorem prost_varint_facts :
    ∀ n : Nat, VSpec n (varint n) ∧ (varint n).length ≤ n / 128 + 2 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [varint]; split_ifs with hlt
    · refine ⟨⟨by simp, fun j hj => ?_, by simp [hlt], fun _ hi => by simp at hi⟩, by simp⟩
      obtain rfl : j = 0 := by simp at hj; omega
      simp only [List.getElem_cons_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 8),
        vbyte, Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.pow_one, Nat.div_eq_of_lt hlt]; omega
    · obtain ⟨hv, hlen⟩ := ih (n / 128) (Nat.div_lt_self (by omega) (by decide))
      have hm : (varint (n / 128)).length = ((varint (n / 128)).length - 1) + 1 := by have := hv.len_pos; omega
      refine ⟨⟨by simp, fun j hj => ?_, ?_, fun i hi => ?_⟩, by simp only [List.length_cons]; omega⟩
      · rcases j with _ | j
        · simp only [List.getElem_cons_zero, BitVec.toNat_ofNat, vbyte, Nat.pow_zero, Nat.div_one,
            Nat.zero_add, Nat.pow_one]; omega
        · rw [List.getElem_cons_succ, ← vbyte_succ]; exact hv.bytes j (by simp only [List.length_cons] at hj; omega)
      · simp only [List.length_cons, Nat.add_sub_cancel]
        have hlast := hv.last_lt; rw [hm] at hlast ⊢; rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      · rcases i with _ | i
        · simp only [Nat.pow_zero, Nat.div_one]; omega
        · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]; exact hv.cont_ge i (by simp only [List.length_cons] at hi; omega)

private theorem prost_varint_len_pow :
    ∀ (k n : Nat), 1 ≤ k → n < 128 ^ k → (varint n).length ≤ k
  | 0, _, hk, _ => by omega
  | k + 1, n, _, hn => by
    rw [varint]; split_ifs with hlt
    · simp
    · simp only [List.length_cons]; rcases k with _ | k'
      · simp only [Nat.zero_add, Nat.pow_one] at hn; omega
      · rw [Nat.pow_succ'] at hn; have := prost_varint_len_pow (k' + 1) (n / 128) (by omega) (by omega); omega

theorem prost_varint_len_u32 {n : Nat} (h : n < 2 ^ 32) : (varint n).length ≤ 5 :=
  prost_varint_len_pow 5 n (by decide) (lt_trans h (by decide))

private theorem u8Vec_toList (K : Nat) (bs : List UInt8) :
    (u8Vec K bs).toList = (ofU8 bs).take K ++ List.replicate (K - (ofU8 bs).length) 0#8 := by
  simp only [u8Vec, fitVec, List.Vector.toList_mk, List.take_append, List.take_replicate,
    Nat.min_eq_left (Nat.sub_le K (ofU8 bs).length)]

private theorem prost_key_lt (f wt : Nat) (h : 8 * f + wt < 128) :
    key f wt = [BitVec.ofNat 8 (8 * f + wt)] := by rw [key, varint, dite_eq_left h]

theorem wrapPreKeyWire_full_eq {ℓ : Nat} {Pt : Type}
    (regIdA : BitVec 32) (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (inner : List (BitVec 8)) :
    wirePrekey :: (e2eExpectedPreKeyMsg regIdA (hdrOfV hdr) inner).bytes =
      [3#8, 0x44#8] ++ (hdr.2.2.2.1.map UInt32.toNat).elim [] (fun u => 0x08#8 :: varint u) ++
      ([0x12#8, 0x21#8, 0x05#8] ++ ((ofU8 hdr.2.1).take 32 ++ List.replicate (32 - (ofU8 hdr.2.1).length) 0#8)) ++
      ([0x1a#8, 0x21#8, 0x05#8] ++ ((ofU8 hdr.1).take 32 ++ List.replicate (32 - (ofU8 hdr.1).length) 0#8)) ++
      (0x22#8 :: varint inner.length ++ inner) ++ (0x28#8 :: varint regIdA.toNat) ++
      (0x30#8 :: varint hdr.2.2.1.toNat) ++ (0x38#8 :: varint hdr.2.2.2.2.1.toNat) ++
      ([0x42#8, 0xa1#8, 0x0c#8, 0x08#8] ++
        ((ofU8 hdr.2.2.2.2.2).take 1568 ++ List.replicate (1568 - (ofU8 hdr.2.2.2.2.2).length) 0#8)) := by
  have hcur : versionByte currentVersion = 0x44#8 := by decide
  have hv33 : varint 33 = [0x21#8] := by rw [varint]; decide
  have hv1569 : varint 1569 = [0xa1#8, 0x0c#8] := by
    rw [varint]; simp only [show ¬ 1569 < 128 by decide, ↓reduceDIte]; rw [varint]; decide
  have hu32 : ∀ u : UInt32, (BitVec.ofNat 32 u.toNat).toNat = u.toNat := fun u => by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt u.toBitVec.isLt
  have hopk : uint32Field 1 (hdr.2.2.2.1.map fun id => BitVec.ofNat 32 id.toNat) =
      (hdr.2.2.2.1.map UInt32.toNat).elim [] (fun u => 0x08#8 :: varint u) := by
    cases hdr.2.2.2.1 with | none => rfl | some id => simp [uint32Field, prost_key_lt 1 0 (by decide)]
  simp only [PreKeyMessageFields.bytes, ProtoPreKeySignalMessage.encode, e2eExpectedPreKeyMsg,
    hdrOfV, wirePrekey, hcur, hopk, bytesField, djbKey, kyberKey, List.length_cons,
    List.Vector.toList_length, Nat.reduceAdd]
  simp only [uint32Field, prost_key_lt 2 2 (by decide), prost_key_lt 3 2 (by decide),
    prost_key_lt 4 2 (by decide), prost_key_lt 5 0 (by decide), prost_key_lt 6 0 (by decide),
    prost_key_lt 7 0 (by decide), prost_key_lt 8 2 (by decide), hv33, hv1569, hu32,
    u8Vec_toList, List.cons_append, List.nil_append, List.append_assoc]

end WireFacts

/-! ## 2. Code generator, `GenOK`, and `GenOKT` -/

section Entry

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def preKeyCap (ℓ : Nat) : Nat := 32 * (2 * (ℓ / 32) + 84)

@[expose] def codeWrapPreKey (w ℓ : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => wrapPreKeyFin w (capK w (preKeyCap ℓ)) dst oF)

private theorem pbytes_repr_blob {w hb hp ptr : Nat} {k : ℕ+} {m0 : Nat → Nat} {bs : List UInt8}
    (h : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0 (Ty.base (.pbytes k)) bs ptr) :
    BlobAt w m0 hb hp ptr (BitCodec.encode (ofU8 bs)) ∧ Fits w (9 * (ofU8 bs).length + 1) := by
  obtain ⟨-, hf, hBlob⟩ := h
  have he : (@sEnc (atomicSig ℓ Pt) _ (.pbytes k) bs) = BitCodec.encode (ofU8 bs) := (encode_ofU8 bs).symm
  rw [he] at hf hBlob; rw [enc_len] at hf; exact ⟨hBlob, hf⟩

private theorem extract_layout {w fp hp hb : Nat} {m0 : Nat → Nat} {dst : Nat}
    (hw : 64 ≤ w) (hdst : fp + (dst + 1) < hb) (hhb : hb ≤ hp)
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.wrapPreKeyWire).denote)
    (hR : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0
      ((atomicPureOps ℓ Pt).dom AtomicPureOp.wrapPreKeyWire) v (m0 (fp + (dst + 1)))) :
    PreKeyLayout w fp hp hb dst m0
      v.1.toNat v.2.1.2.2.1.toNat v.2.1.2.2.2.2.1.toNat (v.2.1.2.2.2.1.map UInt32.toNat)
      (ofU8 v.2.1.1) (ofU8 v.2.1.2.1) (ofU8 v.2.1.2.2.2.2.2) v.2.2 := by
  obtain ⟨-, -, hv, rReg, -, -, hq,
    ⟨-, -, hh0, rIk, -, -, hh1, rEk, -, -, hh2, rSpk, -, -, hh3, rOpk, -, -, hh4, rPq, rKem⟩, rIn⟩ := hR
  have hw32 : 32 ≤ w := by omega
  obtain ⟨pReg, hrReg⟩ := blob_word (L := 32) (by decide) hw32 rfl rReg
  obtain ⟨pSpk, hrSpk⟩ := blob_word (L := 32) (by decide) hw32 rfl rSpk
  obtain ⟨pPq, hrPq⟩ := blob_word (L := 32) (by decide) hw32 rfl rPq
  obtain ⟨bIk, fIk⟩ := pbytes_repr_blob ℓ Pt rIk
  obtain ⟨bEk, fEk⟩ := pbytes_repr_blob ℓ Pt rEk
  obtain ⟨bKem, fKem⟩ := pbytes_repr_blob ℓ Pt rKem
  obtain ⟨-, fIn, bIn⟩ := rIn
  rw [show (@sEnc (atomicSig ℓ Pt) _ (.bytes 32) v.2.2) = BitCodec.encode v.2.2 from rfl] at fIn bIn
  rw [enc_len] at fIn
  refine ⟨hdst, hhb, hv, hq, hh0, hh1, hh2, hh3, hh4, pReg, hrReg, pSpk, hrSpk, pPq, hrPq,
    ?_, ?_, bIk, fIk, bEk, fEk, bKem, fKem, bIn, fIn⟩
  · intro hNone; cases hOpt : v.2.1.2.2.2.1 with
    | none => rw [hOpt] at rOpk; exact rOpk
    | some _ => simp [hOpt] at hNone
  · intro u hSome; cases hOpt : v.2.1.2.2.2.1 with
    | none => simp [hOpt] at hSome
    | some id =>
      simp only [hOpt, Option.map_some, Option.some.injEq] at hSome; subst hSome; rw [hOpt] at rOpk
      obtain ⟨hc0, _, hc1, rId⟩ := rOpk
      obtain ⟨pId, hrId⟩ := blob_word (L := 32) (by decide) hw32 rfl rId
      exact ⟨hc0, hc1, pId, hrId⟩

omit [BitCodec Pt] in
private theorem wrapPreKey_full_len_le
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.wrapPreKeyWire).denote) :
    (wirePrekey :: (e2eExpectedPreKeyMsg v.1 (hdrOfV v.2.1) v.2.2).bytes).length ≤
      v.2.2.length + v.2.2.length / 128 + 1680 := by
  rw [wrapPreKeyWire_full_eq v.1 v.2.1 v.2.2]
  have hvi := (prost_varint_facts v.2.2.length).2
  have hvr := prost_varint_len_u32 v.1.isLt
  have hvs := prost_varint_len_u32 (n := v.2.1.2.2.1.toNat) v.2.1.2.2.1.toBitVec.isLt
  have hvp := prost_varint_len_u32 (n := v.2.1.2.2.2.2.1.toNat) v.2.1.2.2.2.2.1.toBitVec.isLt
  have hvo : ((v.2.1.2.2.2.1.map UInt32.toNat).elim ([] : List (BitVec 8))
      (fun u => 0x08#8 :: varint u)).length ≤ 6 := by
    cases hOpt : v.2.1.2.2.2.1 with
    | none => simp
    | some id =>
      have := prost_varint_len_u32 (n := id.toNat) id.toBitVec.isLt
      simp only [Option.map_some, Option.elim, List.length_cons]; omega
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_take,
    List.length_replicate]; omega

private def wrapPreKeyOut {ℓ : Nat} {Pt : Type}
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.wrapPreKeyWire).denote) : List (BitVec 8) :=
  if v.2.2.isEmpty then []
  else (wirePrekey :: (e2eExpectedPreKeyMsg v.1 (hdrOfV v.2.1) v.2.2).bytes).take (preKeyCap ℓ)

private theorem wrapPreKey_eval_detTB {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (hw : 64 ≤ w) (dst oF fp hp hb q0 f0 : Nat) (m0 : Nat → Nat)
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.wrapPreKeyWire).denote)
    (hblk : BlockAt p oF (wrapPreKeyFin w (capK w (preKeyCap ℓ)) dst oF))
    (hdr : fp + (dst + 1) < hb) (hbh : hb ≤ hp) (hfit : Fits w (hp + wrapPreKeyExtra v.2.2.length))
    (hR : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0
      ((atomicPureOps ℓ Pt).dom AtomicPureOp.wrapPreKeyWire) v (m0 (fp + (dst + 1)))) :
    DetTB (spec := spec) w M p oF 1060 (ProPre fp hp m0 q0 f0)
      (fun _ c' => TailPost w fp hp hb dst m0 q0 (9 * (wrapPreKeyOut v).length + 1)
        (BitCodec.encode (wrapPreKeyOut v)) c')
      (wrapPreKeyExtra v.2.2.length) (fun _ => hp + wrapPreKeyExtra v.2.2.length) := by
  have hvOpk : ∀ u, v.2.1.2.2.2.1.map UInt32.toNat = some u →
      VSpec u (varint u) ∧ (varint u).length ≤ 5 := by
    intro u hu; cases hOpt : v.2.1.2.2.2.1 with
    | none => simp [hOpt] at hu
    | some id =>
      simp only [hOpt, Option.map_some, Option.some.injEq] at hu; subst hu
      exact ⟨(prost_varint_facts id.toNat).1, prost_varint_len_u32 (n := id.toNat) id.toBitVec.isLt⟩
  have hTB := wrapPreKey_detTB (spec := spec) (w := w) (M := M) (p := p)
    (capK w (preKeyCap ℓ)) dst oF hblk fp hp hb m0 q0 f0
    v.1.toNat v.2.1.2.2.1.toNat v.2.1.2.2.2.2.1.toNat (v.2.1.2.2.2.1.map UInt32.toNat)
    (ofU8 v.2.1.1) (ofU8 v.2.1.2.1) (ofU8 v.2.1.2.2.2.2.2) v.2.2
    varint (varint v.2.2.length) (varint v.1.toNat)
    (varint v.2.1.2.2.1.toNat) (varint v.2.1.2.2.2.2.1.toNat)
    hw (extract_layout ℓ Pt hw hdr hbh v hR) fits_capK hfit hvOpk (prost_varint_facts v.2.2.length)
    ⟨(prost_varint_facts _).1, prost_varint_len_u32 v.1.isLt⟩
    ⟨(prost_varint_facts _).1, prost_varint_len_u32 (n := v.2.1.2.2.1.toNat) v.2.1.2.2.1.toBitVec.isLt⟩
    ⟨(prost_varint_facts _).1, prost_varint_len_u32 (n := v.2.1.2.2.2.2.1.toNat) v.2.1.2.2.2.2.1.toBitVec.isLt⟩
  dsimp only at hTB
  rw [(wrapPreKeyWire_full_eq v.1 v.2.1 v.2.2).symm] at hTB
  have hfull_len := wrapPreKey_full_len_le ℓ Pt v
  rw [take_capK _ (by unfold Fits wrapPreKeyExtra at hfit; omega)] at hTB
  exact hTB

theorem gen_wrapPreKey {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.wrapPreKeyWire))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeWrapPreKey w ℓ ga la) (la + 1060) (opReq ra)
      (fun ρ => Xa ρ + wrapPreKeyExtra (a.eval ρ).2.2.length)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.wrapPreKeyWire a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeWrapPreKey, codeUn, List.length_append, hlA, wrapPreKeyFin_length],
    fun ρ => tA ρ + wrapPreKeyExtra (a.eval ρ).2.2.length,
    fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeWrapPreKey, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.wrapPreKeyWire a)
    a offs dst room oP la 1060 tA (fun ρ => wrapPreKeyExtra (a.eval ρ).2.2.length)
    (by omega) (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1)
    (fun ρ hb {ι} {spec} _ _ => det_lift _ _ fun q0 fp hp m0 f0 hex => ?_)
  obtain ⟨c0, ⟨hq0, hfp0, hhp0, hm0, -⟩, ⟨_, _, hb0, hdr, hbh, hfit, _⟩, -, hR⟩ := hex
  simp only [hfp0, hhp0, hm0] at hdr hbh hfit hR
  set v := a.eval ρ
  obtain ⟨g, hg⟩ := detTB_toDetB (wrapPreKey_eval_detTB ℓ Pt (spec := spec) (M := M) hw dst (oP + la)
    fp hp hb q0 f0 m0 v (hlA offs (dst + 1) oP ▸ hblk.right) (by omega) hbh hfit hR)
  have hfull_len := wrapPreKey_full_len_le ℓ Pt v
  have hout_le : (wrapPreKeyOut v).length ≤ v.2.2.length + v.2.2.length / 128 + 1680 := by
    unfold wrapPreKeyOut; split <;> [simp; (simp only [List.length_take]; omega)]
  refine ⟨g, hg.mono' (fun _ hc => hc) (fun c _ hc hT => ?_) le_rfl⟩
  have hev : (@sEnc (atomicSig ℓ Pt) _) (.bytes 32)
      (castCodBase (tc := (atomicPureOps ℓ Pt).cod AtomicPureOp.wrapPreKeyWire) (c := .bytes 32)
        rfl ((atomicPureOps ℓ Pt).eval AtomicPureOp.wrapPreKeyWire v)) = BitCodec.encode (wrapPreKeyOut v) := by
    obtain ⟨_, _, _⟩ := v; rfl
  unfold wrapPreKeyExtra at hfit ⊢
  exact finPost_of_tail (t := (atomicPureOps ℓ Pt).cod AtomicPureOp.wrapPreKeyWire) (cb := .bytes 32)
    rfl ((atomicPureOps ℓ Pt).eval AtomicPureOp.wrapPreKeyWire v) hev
    (enc_len (wrapPreKeyOut v)) (by omega) (by omega) hb0 hbh (fits_mono hfit (by omega)) hc hT

theorem gen_wrapPreKey_OKT {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.wrapPreKeyWire))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B (codeWrapPreKey w ℓ ga la) (la + 1060) (opReq ra)
      (fun ρ => Xa ρ + wrapPreKeyExtra (a.eval ρ).2.2.length)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.wrapPreKeyWire a) :=
  GenOKT.of_genOK (gen_wrapPreKey ℓ Pt hw a ga la ra Xa hA.toGenOK)
    (genTouched_un (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.wrapPreKeyWire a) a
      (fun _ dst oF => wrapPreKeyFin w (capK w (preKeyCap ℓ)) dst oF) 1060
      (fun ρ => wrapPreKeyExtra (a.eval ρ).2.2.length) hA le_rfl
      (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1)
      fun p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨⟨_, _, _, hdr, hbh, hfit, _⟩, _, hR⟩ hc' =>
        detTB_toBlockExitsTouched (wrapPreKey_eval_detTB ℓ Pt (spec := spec) (M := M) hw dst (oP + la)
          (c.data.regs regFp) (c.data.regs regHp) hb c.queries (c.data.regs xF) c.data.mem
          (a.eval ρ) hblk (by omega) hbh hfit hR) T c c' hpc ⟨rfl, rfl, rfl, rfl, rfl⟩ hc')

end Entry

/-! ## 3. Wide-field accounting & `wrapPreKeyWire` table -/

section Wide

set_option linter.unusedSimpArgs false

private theorem two_pow_add_twelve_gt : ∀ x : Nat, 64 * x + 2688 < 2 ^ (x + 12)
  | 0 => by decide
  | x + 1 => by
    have := two_pow_add_twelve_gt x; rw [show x + 1 + 12 = (x + 12) + 1 by omega, Nat.pow_succ]; omega

theorem bits_capK_preKey_le (w ℓ : Nat) : bits (capK w (preKeyCap ℓ)) ≤ ℓ / 32 + 12 := by
  set C := capK w (preKeyCap ℓ)
  have hlt : C < 2 ^ (ℓ / 32 + 12) := lt_of_le_of_lt
    (by have := Nat.min_le_left (preKeyCap ℓ) (2 ^ w - 1); dsimp only [C, capK, preKeyCap]; omega)
    (two_pow_add_twelve_gt (ℓ / 32))
  unfold bits; rcases Nat.eq_zero_or_pos C with h0 | hpos
  · rw [h0]; simp
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega : C ≠ 0) hlt; omega

theorem wideSum_wrapPreKeyFin {N w C dst o : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 1 ≤ N) (ho : o + 1060 ≤ N) : wideSum N (wrapPreKeyFin w C dst o) ≤ 2 * bits C + 2 := by
  widesum_auto

theorem finW_wrapPreKey {N w ℓ : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N) :
    FinW N (fun _ dst oF => wrapPreKeyFin w (capK w (preKeyCap ℓ)) dst oF) 1060 2
      (2 * bits (capK w (preKeyCap ℓ)) + 2) := fun _ dst oF hd ho =>
  ⟨wrapPreKeyFin_length w _ dst oF, wideSum_wrapPreKeyFin hw hN hwN (by omega) ho⟩

theorem genW_wrapPreKey {N w ℓ : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeWrapPreKey w ℓ ga la) (la + 1060) (opReq ra)
      (La + (2 * bits (capK w (preKeyCap ℓ)) + 2)) :=
  genW_un hA (finW_wrapPreKey hw hN hwN) le_rfl

end Wide

section Table

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def wrapPreKeyOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) AtomicPureOp.wrapPreKeyWire where
  code := codeWrapPreKey w ℓ; len := fun la => la + 1060; req := opReq; x := fun v => wrapPreKeyExtra v.2.2.length

theorem wrapPreKeyOp_OK (w B : Nat) (hw : 64 ≤ w) :
    (wrapPreKeyOp ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  fun _ _ a ga la ra Xa hA => gen_wrapPreKey ℓ Pt hw a ga la ra Xa hA

@[expose] def atomicWrapPreKeyTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .wrapPreKeyWire => some (wrapPreKeyOp ℓ Pt w)
  | _ => none

theorem atomicWrapPreKeyTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (atomicWrapPreKeyTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h; cases o with
  | wrapPreKeyWire => cases h; exact wrapPreKeyOp_OK ℓ Pt w B hw
  | _ => cases h

theorem wrapPreKeyOp_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (wrapPreKeyOp ℓ Pt w) :=
  fun _ _ a ga la ra Xa hA => gen_wrapPreKey_OKT ℓ Pt hw a ga la ra Xa hA

theorem atomicWrapPreKeyTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicWrapPreKeyTbl ℓ Pt w) := by
  intro o io h; cases o with
  | wrapPreKeyWire => cases h; exact wrapPreKeyOp_OKT ℓ Pt w B hw
  | _ => cases h

omit [BitCodec Pt] in
theorem atomicWrapPreKeyTbl_covers_wrapPreKeyWire (w : Nat) :
    (atomicWrapPreKeyTbl ℓ Pt w).Covers AtomicPureOp.wrapPreKeyWire :=
  Option.some_ne_none _

omit [BitCodec Pt] in
theorem atomicWrapPreKeyTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicWrapPreKeyTbl ℓ Pt w o).isSome = true → (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicWrapPreKeyTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 1060 N
      (fun o => (atomicPureOps ℓ Pt).cost o) where
  x_le o io h v := by
    have hs' := hs o v (by rw [h]; rfl)
    cases o with
    | wrapPreKeyWire =>
      cases h
      have hio : (v.2.2.length + 31) / 32 + 1 ≤ (atomicPureOps ℓ Pt).ioW .wrapPreKeyWire v := by
        simp only [Ops.ioW, Ty.io, atomicSig, AtomicSort.io]; omega
      dsimp only [wrapPreKeyOp, wrapPreKeyExtra, atomicPureOps, AtomicPureOp.cost]; omega
    | _ => cases h
  req_le o io h ra := by
    cases o with
    | wrapPreKeyWire => cases h; dsimp only [wrapPreKeyOp, opReq]; omega
    | _ => cases h
  len_le o io h la := by
    cases o with
    | wrapPreKeyWire => cases h; exact le_rfl
    | _ => cases h
  genW o io h ga la ra La hA := by
    cases o with
    | wrapPreKeyWire =>
      cases h; have hb := bits_capK_preKey_le w ℓ
      exact genW_mono_L (genW_wrapPreKey hw hN hwN ga la ra La hA)
        (by dsimp only [atomicPureOps, AtomicPureOp.cost]; omega)
    | _ => cases h

end Table

end Computational.Proofs.WordRAM.Compile.InlineWrapPreKey
