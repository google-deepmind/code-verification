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
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline `wrapPreKeyWire` entry (lane L1c)

Untrusted. Unconditional inline (macro-free) entry for `AtomicPureOp.wrapPreKeyWire`
(`if inner.isEmpty then [] else (wirePrekey :: (e2eExpectedPreKeyMsg regIdA (hdrOfV hdr) inner).bytes).take (32 * (2 * (ℓ / 32) + 84))`,
`cost = 2 * (ℓ / 32) + 88`), valid for **every** `ℓ : Nat` and `64 ≤ w`:

* `prost_varint_facts`, `prost_varint_len_u32`, `wrapPreKeyWire_full_eq`: exact byte-level
  characterization of `Prost.varint`, `djbKey (u8Vec 32 _)`, `kyberKey (u8Vec 1568 _)`, and
  `wirePrekey :: (e2eExpectedPreKeyMsg regIdA (hdrOfV hdr) inner).bytes`.
* Clamping `K = 32 * (2 * (ℓ / 32) + 84)` to `C = capK w K = min K (2 ^ w - 1)` fits a `w`-bit
  word unconditionally while preserving `.take` on every represented input (`full.length < 2 ^ w`).
* `atomicWrapPreKeyTbl ℓ Pt w`: `atomicWrapPreKeyTbl_OK` (`64 ≤ w`),
  **unconditional** `atomicWrapPreKeyTbl_covers_wrapPreKeyWire` (every `ℓ`, `Pt`, `w`), and
  `atomicWrapPreKeyTbl_bnd` (`TblBnd` with `1377 cost + 1377 s` for `s ≥ ioW`, window `+7`,
  length `+1060`, wide bits `cost` since `2 * bits C + 2 ≤ 2 * (ℓ / 32) + 26 ≤ cost`).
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
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp regHp Repr)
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
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vbyte_succ)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode)
open Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey (openOut step0 step1 maskLoad32
  lenBlob emit1Pre emit1 emit2 emit3 emit4 varCalc varAdv varBody varLoop emitVar prepAll copyAll
  prepClamp prepZero zeroBody zeroLoop copyPad clampClear closeClamp emptyPreKey guardPre
  walkOpkOpt someOpkArm segOpk walkEk segEk walkIk segIk walkInner segInner walkRegId segRegId
  walkSpk segSpk walkPqspk segPqspk walkKemCt segKemCt nonEmptyPreKey wrapPreKeyFin
  wrapPreKeyExtra emptyPreKey_length someOpkArm_length nonEmptyPreKey_length wrapPreKeyFin_length
  PreKeyLayout VSpec wrapPreKey_det)

/-! ## 1. `Prost.varint` and `PreKeyMessageFields.bytes` characterization -/

section WireFacts

theorem prost_varint_facts :
    ∀ n : Nat, VSpec n (varint n) ∧ (varint n).length ≤ n / 128 + 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [varint]
    split_ifs with hlt
    · refine ⟨⟨by simp, fun j hj => ?_, by simp [hlt], fun i hi => by simp at hi⟩, by simp⟩
      simp only [List.length_singleton] at hj
      obtain rfl : j = 0 := by omega
      simp only [List.getElem_cons_zero, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 8), vbyte, Nat.pow_zero, Nat.div_one,
        Nat.zero_add, Nat.pow_one, Nat.div_eq_of_lt hlt]
      omega
    · have hge : 128 ≤ n := by omega
      obtain ⟨hv, hlen⟩ := ih (n / 128) (Nat.div_lt_self (by omega) (by decide))
      refine ⟨⟨by simp, fun j hj => ?_, ?_, fun i hi => ?_⟩, ?_⟩
      · rcases j with _ | j
        · simp only [List.getElem_cons_zero, BitVec.toNat_ofNat,
            vbyte, Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.pow_one]
          omega
        · simp only [List.getElem_cons_succ]
          rw [← vbyte_succ]
          exact hv.bytes j (by simp only [List.length_cons] at hj; omega)
      · simp only [List.length_cons, Nat.add_sub_cancel]
        obtain ⟨m, hm⟩ : ∃ m, (varint (n / 128)).length = m + 1 :=
          ⟨(varint (n / 128)).length - 1, by have := hv.len_pos; omega⟩
        have hlast := hv.last_lt
        rw [hm] at hlast ⊢
        rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      · simp only [List.length_cons] at hi
        rcases i with _ | i
        · simp only [Nat.pow_zero, Nat.div_one]; exact hge
        · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
          exact hv.cont_ge i (by omega)
      · simp only [List.length_cons]
        have hq : 1 ≤ n / 128 := by omega
        have hdiv : (n / 128) / 128 + 1 ≤ n / 128 := by omega
        omega

private theorem prost_varint_len_pow :
    ∀ (k n : Nat), 1 ≤ k → n < 128 ^ k → (varint n).length ≤ k
  | 0, _, hk, _ => by omega
  | k + 1, n, _, hn => by
    rw [varint]
    split_ifs with hlt
    · simp
    · simp only [List.length_cons]
      rcases k with _ | k'
      · simp only [Nat.zero_add, Nat.pow_one] at hn; omega
      · have hn' : n / 128 < 128 ^ (k' + 1) := by rw [Nat.pow_succ'] at hn; omega
        have := prost_varint_len_pow (k' + 1) (n / 128) (by omega) hn'
        omega

theorem prost_varint_len_u32 {n : Nat} (h : n < 2 ^ 32) : (varint n).length ≤ 5 :=
  prost_varint_len_pow 5 n (by decide) (lt_trans h (by decide))

private theorem u8Vec_toList (K : Nat) (bs : List UInt8) :
    (u8Vec K bs).toList = (ofU8 bs).take K ++ List.replicate (K - (ofU8 bs).length) 0#8 := by
  simp only [u8Vec, fitVec, List.Vector.toList_mk, List.take_append, List.take_replicate,
    Nat.min_eq_left (Nat.sub_le K (ofU8 bs).length)]

private theorem prost_key_1_0 : key 1 0 = [0x08#8] := by rw [key, varint]; decide
private theorem prost_key_2_2 : key 2 2 = [0x12#8] := by rw [key, varint]; decide
private theorem prost_key_3_2 : key 3 2 = [0x1a#8] := by rw [key, varint]; decide
private theorem prost_key_4_2 : key 4 2 = [0x22#8] := by rw [key, varint]; decide
private theorem prost_key_5_0 : key 5 0 = [0x28#8] := by rw [key, varint]; decide
private theorem prost_key_6_0 : key 6 0 = [0x30#8] := by rw [key, varint]; decide
private theorem prost_key_7_0 : key 7 0 = [0x38#8] := by rw [key, varint]; decide
private theorem prost_key_8_2 : key 8 2 = [0x42#8] := by rw [key, varint]; decide
private theorem prost_varint_33 : varint 33 = [0x21#8] := by rw [varint]; decide
private theorem prost_varint_1569 : varint 1569 = [0xa1#8, 0x0c#8] := by
  rw [varint]; simp only [show ¬ 1569 < 128 by decide, ↓reduceDIte]; rw [varint]; decide

private theorem uint32_bv_toNat (u : UInt32) : (BitVec.ofNat 32 u.toNat).toNat = u.toNat := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt u.toBitVec.isLt

theorem wrapPreKeyWire_full_eq {ℓ : Nat} {Pt : Type}
    (regIdA : BitVec 32) (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (inner : List (BitVec 8)) :
    wirePrekey :: (e2eExpectedPreKeyMsg regIdA (hdrOfV hdr) inner).bytes =
      [3#8, 0x44#8] ++
      (hdr.2.2.2.1.map UInt32.toNat).elim [] (fun u => 0x08#8 :: varint u) ++
      ([0x12#8, 0x21#8, 0x05#8] ++
        ((ofU8 hdr.2.1).take 32 ++ List.replicate (32 - (ofU8 hdr.2.1).length) 0#8)) ++
      ([0x1a#8, 0x21#8, 0x05#8] ++
        ((ofU8 hdr.1).take 32 ++ List.replicate (32 - (ofU8 hdr.1).length) 0#8)) ++
      (0x22#8 :: varint inner.length ++ inner) ++
      (0x28#8 :: varint regIdA.toNat) ++
      (0x30#8 :: varint hdr.2.2.1.toNat) ++
      (0x38#8 :: varint hdr.2.2.2.2.1.toNat) ++
      ([0x42#8, 0xa1#8, 0x0c#8, 0x08#8] ++
        ((ofU8 hdr.2.2.2.2.2).take 1568 ++
          List.replicate (1568 - (ofU8 hdr.2.2.2.2.2).length) 0#8)) := by
  have hvb : wirePrekey = 3#8 := rfl
  have hcur : versionByte currentVersion = 0x44#8 := by decide
  have hdjb_len : ∀ v : List.Vector (BitVec 8) 32, (djbKey v).length = 33 := fun v => by
    simp [djbKey]
  have hkyb_len : ∀ v : List.Vector (BitVec 8) 1568, (kyberKey v).length = 1569 := fun v => by
    simp [kyberKey]
  have hopk : uint32Field 1 (hdr.2.2.2.1.map fun id => BitVec.ofNat 32 id.toNat) =
      (hdr.2.2.2.1.map UInt32.toNat).elim [] (fun u => 0x08#8 :: varint u) := by
    cases hdr.2.2.2.1 with
    | none => rfl
    | some id => simp [uint32Field, prost_key_1_0]
  simp only [PreKeyMessageFields.bytes, ProtoPreKeySignalMessage.encode, e2eExpectedPreKeyMsg,
    hdrOfV, hvb, hcur, hopk]
  simp only [bytesField, uint32Field, hdjb_len, hkyb_len,
    prost_key_2_2, prost_key_3_2, prost_key_4_2, prost_key_5_0, prost_key_6_0, prost_key_7_0,
    prost_key_8_2, prost_varint_33, prost_varint_1569, uint32_bv_toNat]
  simp only [djbKey, kyberKey, u8Vec_toList, List.cons_append, List.nil_append, List.append_assoc]

end WireFacts

/-! ## 2. Code generator and `GenOK` -/

section Entry

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def preKeyCap (ℓ : Nat) : Nat := 32 * (2 * (ℓ / 32) + 84)

@[expose] def codeWrapPreKey (w ℓ : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => wrapPreKeyFin w (capK w (preKeyCap ℓ)) dst oF)

private theorem extract_layout {w fp hp hb : Nat} {m0 : Nat → Nat} {dst : Nat}
    (hw : 64 ≤ w) (hdst : fp + (dst + 1) < hb) (hhb : hb ≤ hp)
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.wrapPreKeyWire).denote)
    (hR : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0
      ((atomicPureOps ℓ Pt).dom AtomicPureOp.wrapPreKeyWire) v (m0 (fp + (dst + 1)))) :
    PreKeyLayout w fp hp hb dst m0
      v.1.toNat v.2.1.2.2.1.toNat v.2.1.2.2.2.2.1.toNat (v.2.1.2.2.2.1.map UInt32.toNat)
      (ofU8 v.2.1.1) (ofU8 v.2.1.2.1) (ofU8 v.2.1.2.2.2.2.2) v.2.2 := by
  obtain ⟨-, -, hv, rReg, -, -, hq,
    ⟨-, -, hh0, rIk, -, -, hh1, rEk, -, -, hh2, rSpk, -, -, hh3, rOpk, -, -, hh4, rPq, rKem⟩,
    rIn⟩ := hR
  have hw32 : 32 ≤ w := by omega
  obtain ⟨pReg, hrReg⟩ := blob_word (L := 32) (by decide) hw32 rfl rReg
  obtain ⟨pSpk, hrSpk⟩ := blob_word (L := 32) (by decide) hw32 rfl rSpk
  obtain ⟨pPq, hrPq⟩ := blob_word (L := 32) (by decide) hw32 rfl rPq
  obtain ⟨-, fIk, bIk⟩ := rIk
  have heIk : (@sEnc (atomicSig ℓ Pt) _ (.pbytes 32) v.2.1.1) = BitCodec.encode (ofU8 v.2.1.1) :=
    (encode_ofU8 _).symm
  rw [heIk] at fIk bIk; rw [enc_len] at fIk
  obtain ⟨-, fEk, bEk⟩ := rEk
  have heEk : (@sEnc (atomicSig ℓ Pt) _ (.pbytes 32) v.2.1.2.1) =
      BitCodec.encode (ofU8 v.2.1.2.1) := (encode_ofU8 _).symm
  rw [heEk] at fEk bEk; rw [enc_len] at fEk
  obtain ⟨-, fKem, bKem⟩ := rKem
  have heKem : (@sEnc (atomicSig ℓ Pt) _ (.pbytes 1568) v.2.1.2.2.2.2.2) =
      BitCodec.encode (ofU8 v.2.1.2.2.2.2.2) := (encode_ofU8 _).symm
  rw [heKem] at fKem bKem; rw [enc_len] at fKem
  obtain ⟨-, fIn, bIn⟩ := rIn
  have heIn : (@sEnc (atomicSig ℓ Pt) _ (.bytes 32) v.2.2) = BitCodec.encode v.2.2 := rfl
  rw [heIn] at fIn bIn; rw [enc_len] at fIn
  refine ⟨hdst, hhb, hv, hq, hh0, hh1, hh2, hh3, hh4, pReg, hrReg, pSpk, hrSpk, pPq, hrPq,
    ?_, ?_, bIk, fIk, bEk, fEk, bKem, fKem, bIn, fIn⟩
  · intro hNone
    cases hOpt : v.2.1.2.2.2.1 with
    | none =>
      rw [hOpt] at rOpk
      exact rOpk
    | some _ => simp [hOpt] at hNone
  · intro u hSome
    cases hOpt : v.2.1.2.2.2.1 with
    | none => simp [hOpt] at hSome
    | some id =>
      simp only [hOpt, Option.map_some, Option.some.injEq] at hSome
      subst hSome
      rw [hOpt] at rOpk
      obtain ⟨hc0, _, hc1, rId⟩ := rOpk
      obtain ⟨pId, hrId⟩ := blob_word (L := 32) (by decide) hw32 rfl rId
      exact ⟨hc0, hc1, pId, hrId⟩

private theorem blockAt_right_eq {p : RAMProgram numRegs} {a b : List (RAMInstr numRegs)}
    {o la : Nat} (h : BlockAt p o (a ++ b)) (hl : a.length = la) : BlockAt p (o + la) b :=
  hl ▸ h.right

private theorem eval_wrapPreKeyWire
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.wrapPreKeyWire).denote) :
    (@sEnc (atomicSig ℓ Pt) _) (.bytes 32)
      (castCodBase (tc := (atomicPureOps ℓ Pt).cod AtomicPureOp.wrapPreKeyWire) (c := .bytes 32)
        rfl ((atomicPureOps ℓ Pt).eval AtomicPureOp.wrapPreKeyWire v)) =
      BitCodec.encode (if v.2.2.isEmpty then []
        else (wirePrekey :: (e2eExpectedPreKeyMsg v.1 (hdrOfV v.2.1) v.2.2).bytes).take
          (preKeyCap ℓ)) := by
  obtain ⟨regIdA, hdr, inner⟩ := v
  rfl

/-- **`GenOK` for `codeWrapPreKey`** (every `M`, every `B`; `64 ≤ w`). -/
theorem gen_wrapPreKey {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))}
    (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.wrapPreKeyWire))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeWrapPreKey w ℓ ga la) (la + 1060) (opReq ra)
      (fun ρ => Xa ρ + wrapPreKeyExtra (a.eval ρ).2.2.length)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.wrapPreKeyWire a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by
      simp only [codeWrapPreKey, codeUn, List.length_append, hlA, wrapPreKeyFin_length],
    fun ρ => tA ρ + wrapPreKeyExtra (a.eval ρ).2.2.length,
    fun ρ => by
      have hA' := hbA ρ
      simp only [Expr.cost, Nat.mul_add]
      omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom
  simp only [codeWrapPreKey, codeUn] at hblk
  have hblkA : BlockAt p oP (ga offs (dst + 1) oP) := hblk.left
  have hblkF : BlockAt p (oP + la)
      (wrapPreKeyFin w (capK w (preKeyCap ℓ)) dst (oP + la)) :=
    blockAt_right_eq hblk (hlA offs (dst + 1) oP)
  have hAok := okA p offs (dst + 1) (room - 1) oP (by omega) hblkA
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.wrapPreKeyWire a)
    a offs dst room oP la 1060
    tA (fun ρ => wrapPreKeyExtra (a.eval ρ).2.2.length)
    (by omega) hAok (fun _ h => h.1) (fun ρ hb {ι} {spec} _ _ => ?_)
  refine det_lift _ _ (fun q0 fp hp m0 f0 hex => ?_)
  obtain ⟨c0, ⟨hq0, hfp0, hhp0, hm0, -⟩, hFP, -, hR⟩ := hex
  obtain ⟨_, _, hb0, hdr, hbh, hfit, _⟩ := hFP
  simp only [hfp0, hhp0, hm0] at hdr hbh hfit hR
  set v := a.eval ρ
  have hw0 : 0 < w := by omega
  have L := extract_layout ℓ Pt hw (by omega) hbh v hR
  have hvOpk : ∀ u, v.2.1.2.2.2.1.map UInt32.toNat = some u →
      VSpec u (varint u) ∧ (varint u).length ≤ 5 := by
    intro u hu
    cases hOpt : v.2.1.2.2.2.1 with
    | none => simp [hOpt] at hu
    | some id =>
      simp only [hOpt, Option.map_some, Option.some.injEq] at hu
      subst hu
      exact ⟨(prost_varint_facts id.toNat).1, prost_varint_len_u32 id.toBitVec.isLt⟩
  obtain ⟨g, hg⟩ := wrapPreKey_det (spec := spec) (w := w) (M := M) (p := p)
    (capK w (preKeyCap ℓ)) dst (oP + la) hblkF fp hp hb m0 q0 f0
    v.1.toNat v.2.1.2.2.1.toNat v.2.1.2.2.2.2.1.toNat (v.2.1.2.2.2.1.map UInt32.toNat)
    (ofU8 v.2.1.1) (ofU8 v.2.1.2.1) (ofU8 v.2.1.2.2.2.2.2) v.2.2
    varint (varint v.2.2.length) (varint v.1.toNat)
    (varint v.2.1.2.2.1.toNat) (varint v.2.1.2.2.2.2.1.toNat)
    hw L fits_capK hfit hvOpk (prost_varint_facts v.2.2.length)
    ⟨(prost_varint_facts _).1, prost_varint_len_u32 v.1.isLt⟩
    ⟨(prost_varint_facts _).1, prost_varint_len_u32 v.2.1.2.2.1.toBitVec.isLt⟩
    ⟨(prost_varint_facts _).1, prost_varint_len_u32 v.2.1.2.2.2.2.1.toBitVec.isLt⟩
  have hfull_eq := (wrapPreKeyWire_full_eq v.1 v.2.1 v.2.2).symm
  rw [hfull_eq] at hg
  set full := wirePrekey :: (e2eExpectedPreKeyMsg v.1 (hdrOfV v.2.1) v.2.2).bytes
  have hfull_len : full.length ≤ v.2.2.length + v.2.2.length / 128 + 1680 := by
    rw [show full = _ from wrapPreKeyWire_full_eq v.1 v.2.1 v.2.2]
    have hvi := (prost_varint_facts v.2.2.length).2
    have hvr : (varint v.1.toNat).length ≤ 5 := prost_varint_len_u32 v.1.isLt
    have hvs : (varint v.2.1.2.2.1.toNat).length ≤ 5 :=
      prost_varint_len_u32 v.2.1.2.2.1.toBitVec.isLt
    have hvp : (varint v.2.1.2.2.2.2.1.toNat).length ≤ 5 :=
      prost_varint_len_u32 v.2.1.2.2.2.2.1.toBitVec.isLt
    have hvo : ((v.2.1.2.2.2.1.map UInt32.toNat).elim ([] : List (BitVec 8))
        (fun u => 0x08#8 :: varint u)).length ≤ 6 := by
      cases hOpt : v.2.1.2.2.2.1 with
      | none => simp
      | some id =>
        dsimp only [Option.map_some, Option.elim]
        simp only [List.length_cons]
        have hid : (varint id.toNat).length ≤ 5 := prost_varint_len_u32 id.toBitVec.isLt
        omega
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_take,
      List.length_replicate]
    omega
  have hfull_lt : full.length < 2 ^ w := by
    have hf' := hfit
    unfold Fits wrapPreKeyExtra at hf'
    omega
  have htk : full.take (capK w (preKeyCap ℓ)) = full.take (preKeyCap ℓ) :=
    take_capK full hfull_lt
  rw [htk] at hg
  set out := if v.2.2.isEmpty then [] else full.take (preKeyCap ℓ)
  have hout_le : out.length ≤ full.length := by
    dsimp only [out]
    split
    · simp
    · simp only [List.length_take]; omega
  have hev : (@sEnc (atomicSig ℓ Pt) _) (.bytes 32)
      (castCodBase (tc := (atomicPureOps ℓ Pt).cod AtomicPureOp.wrapPreKeyWire) (c := .bytes 32)
        rfl ((atomicPureOps ℓ Pt).eval AtomicPureOp.wrapPreKeyWire v)) = BitCodec.encode out :=
    eval_wrapPreKeyWire ℓ Pt v
  refine ⟨g, hg.mono' (fun c hc => hc) (fun c _ hc hT => ?_) le_rfl⟩
  have hfit' := hfit
  unfold wrapPreKeyExtra at hfit' ⊢
  exact finPost_of_tail (t := (atomicPureOps ℓ Pt).cod AtomicPureOp.wrapPreKeyWire)
    (cb := .bytes 32) rfl ((atomicPureOps ℓ Pt).eval AtomicPureOp.wrapPreKeyWire v) hev
    (enc_len out) hw0 (by omega) hb0 hbh (fits_mono hfit' (by omega)) hc hT

end Entry

/-! ## 3. Wide-field accounting -/

section Wide

set_option linter.unusedSimpArgs false

private theorem two_pow_add_twelve_gt (x : Nat) : 64 * x + 2688 < 2 ^ (x + 12) := by
  induction x with
  | zero => decide
  | succ x ih =>
    rw [show x + 1 + 12 = (x + 12) + 1 by omega, Nat.pow_succ]
    omega

theorem bits_capK_preKey_le (w ℓ : Nat) :
    bits (capK w (preKeyCap ℓ)) ≤ ℓ / 32 + 12 := by
  set C := capK w (preKeyCap ℓ)
  have hC_le : C ≤ 64 * (ℓ / 32) + 2688 := by
    have := Nat.min_le_left (preKeyCap ℓ) (2 ^ w - 1)
    dsimp only [C, capK, preKeyCap]; omega
  have hlt : C < 2 ^ (ℓ / 32 + 12) := lt_of_le_of_lt hC_le (two_pow_add_twelve_gt (ℓ / 32))
  unfold bits
  rcases Nat.eq_zero_or_pos C with h0 | hpos
  · rw [h0]; simp
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega : C ≠ 0) hlt
    omega

/-- At `64 ≤ w ≤ N`, only `.const u2 C` inside `closeClamp C dst` can carry a wide field. -/
theorem wideSum_wrapPreKeyFin {N w C dst o : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 1 ≤ N) (ho : o + 1060 ≤ N) :
    wideSum N (wrapPreKeyFin w C dst o) ≤ 2 * bits C + 2 := by
  widesum_auto

theorem finW_wrapPreKey {N w ℓ : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N) :
    FinW N (fun _ dst oF => wrapPreKeyFin w (capK w (preKeyCap ℓ)) dst oF) 1060 2
      (2 * bits (capK w (preKeyCap ℓ)) + 2) := by
  intro _ dst oF hd ho
  exact ⟨wrapPreKeyFin_length w _ dst oF, wideSum_wrapPreKeyFin hw hN hwN (by omega) ho⟩

theorem genW_wrapPreKey {N w ℓ : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeWrapPreKey w ℓ ga la) (la + 1060) (opReq ra)
      (La + (2 * bits (capK w (preKeyCap ℓ)) + 2)) :=
  genW_un hA (finW_wrapPreKey hw hN hwN) le_rfl

end Wide

/-! ## 4. The `wrapPreKeyWire` table -/

section Table

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

/-- Inline entry for `AtomicPureOp.wrapPreKeyWire`. -/
@[expose] def wrapPreKeyOp (w : Nat) :
    InlineOp (atomicPureOps ℓ Pt) AtomicPureOp.wrapPreKeyWire where
  code := codeWrapPreKey w ℓ
  len := fun la => la + 1060
  req := opReq
  x := fun v => wrapPreKeyExtra v.2.2.length

theorem wrapPreKeyOp_OK (w B : Nat) (hw : 64 ≤ w) :
    (wrapPreKeyOp ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  fun _M _Γ a ga la ra Xa hA => gen_wrapPreKey ℓ Pt hw a ga la ra Xa hA

/-- **Unconditional inline `wrapPreKeyWire` table.** -/
@[expose] def atomicWrapPreKeyTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .wrapPreKeyWire => some (wrapPreKeyOp ℓ Pt w)
  | _ => none

theorem atomicWrapPreKeyTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (atomicWrapPreKeyTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h
  cases o <;> simp only [atomicWrapPreKeyTbl, reduceCtorEq, Option.some.injEq] at h
  subst h; exact wrapPreKeyOp_OK ℓ Pt w B hw

omit [BitCodec Pt] in
theorem atomicWrapPreKeyTbl_covers_wrapPreKeyWire (w : Nat) :
    (atomicWrapPreKeyTbl ℓ Pt w).Covers AtomicPureOp.wrapPreKeyWire := by
  simp [InlineOps.InlineTbl.Covers, atomicWrapPreKeyTbl]

omit [BitCodec Pt] in
/-- **Static bounds of `atomicWrapPreKeyTbl`** (`TblBnd`): time `1377 cost + 1377 s` for every `s`
dominating `ioW` on `wrapPreKeyWire`, window `+7`, length `+1060`, wide bits `cost`
(`2 * bits C + 2 ≤ 2 * (ℓ / 32) + 26 ≤ 2 * (ℓ / 32) + 88 = cost`). -/
theorem atomicWrapPreKeyTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicWrapPreKeyTbl ℓ Pt w o).isSome = true →
      (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicWrapPreKeyTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 1060 N
      (fun o => (atomicPureOps ℓ Pt).cost o) where
  x_le o io h v := by
    have hs' := hs o v (by rw [h]; rfl)
    cases o <;> simp only [atomicWrapPreKeyTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    have hc : (atomicPureOps ℓ Pt).cost AtomicPureOp.wrapPreKeyWire = 2 * (ℓ / 32) + 88 := rfl
    have hio : (v.2.2.length + 31) / 32 + 1 ≤
        (atomicPureOps ℓ Pt).ioW AtomicPureOp.wrapPreKeyWire v := by
      simp only [Ops.ioW, Ty.io, atomicSig, AtomicSort.io]
      omega
    show wrapPreKeyExtra v.2.2.length ≤
      1377 * (atomicPureOps ℓ Pt).cost AtomicPureOp.wrapPreKeyWire +
        1377 * s AtomicPureOp.wrapPreKeyWire v
    rw [hc]
    unfold wrapPreKeyExtra
    omega
  req_le o io h ra := by
    cases o <;> simp only [atomicWrapPreKeyTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    show max 2 (ra + 1) ≤ ra + 7
    omega
  len_le o io h la := by
    cases o <;> simp only [atomicWrapPreKeyTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact le_rfl
  genW o io h ga la ra La hA := by
    cases o <;> simp only [atomicWrapPreKeyTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    have hb := bits_capK_preKey_le w ℓ
    exact genW_mono_L (genW_wrapPreKey hw hN hwN ga la ra La hA)
      (by dsimp only [atomicPureOps, AtomicPureOp.cost]; omega)

end Table

end Computational.Proofs.WordRAM.Compile.InlineWrapPreKey
