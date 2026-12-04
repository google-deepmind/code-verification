/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineWireInner  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWordOps2  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline `parsePreKeyWire` (`B 32 → .opt (.prod U32 (.prod hdrT (B 32)))`, lane L1b)

Untrusted. Macro-free Word-RAM entry for `AtomicPureOp.parsePreKeyWire` (`cost = 96`), `64 ≤ w`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineParsePreKey

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps
  PB PU32 B U32 hdrT hdrV e2eDecodePreKeyMsg e2eHdrOfPreKeyMsg)
open _root_.CryptoVerification.E2E (PreKeyMessageFields u32 vecU8)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil execs_queries exec_queries AgreeOn Repr_transfer)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_toU8)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (fits_of_le64 wordBlob_repr)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5 copyLoop fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl_take fl_drop wordsFor_eq SegSt seg_loop)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last sb_blob_fl gD_take gD_drop blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length)
open Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse (eq_bytes_of_e2eDecodePreKeyMsg
  inner_len_lt_bytes PkSt runFrom runFrom_pk_decode_some runFrom_pk_decode_none PkPreEnd PkRealizes
  pkParse pkParse_length pkParse_det det_seq_ex ite_else_blk ite_then_blk ite_true_ex ite_false_ex wideSum_pkParse)
open Computational.Proofs.WordRAM.Compile.InlineWireInner (wireInnerLd wireInnerLd_length wireInnerLd_det)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (det_straight_both blk_r blk_cast singleTbl_OK singleTbl_bnd)

/-! ## 1. Pure `parsePreKeyWire` characterization & representation helpers -/

private theorem parsePreKeyWire_eval_some (ℓ : Nat) (Pt : Type) (bs : List (BitVec 8))
    (m : PreKeyMessageFields) (h : e2eDecodePreKeyMsg bs = some m) :
    (atomicPureOps ℓ Pt).eval .parsePreKeyWire bs = some (m.regId, (hdrV (e2eHdrOfPreKeyMsg m), m.inner)) := by
  have hlt : m.inner.length < bs.length := eq_bytes_of_e2eDecodePreKeyMsg h ▸ inner_len_lt_bytes m
  change (e2eDecodePreKeyMsg bs).map (fun m => (m.regId, (hdrV (e2eHdrOfPreKeyMsg m), m.inner.take bs.length))) = _
  simp [h, List.take_of_length_le (Nat.le_of_lt hlt)]

private theorem sb_slice_eq {w : Nat} (hw0 : 0 < w) {m0 : Nat → Nat} {hb hp x pos : Nat}
    {bs slice : List (BitVec 8)} (hBlob : BlobAt w m0 hb hp x (BitCodec.encode bs))
    (hle : pos + slice.length ≤ bs.length) (hslice : (bs.drop pos).take slice.length = slice)
    {i : Nat} (hi : i < 9 * slice.length) :
    sb w m0 (x + 1) (9 * pos + i) = (BitCodec.encode slice).getD i false := by
  rw [sb_blob_fl hw0 hBlob (9 * pos + i) (by omega), ← gD_drop, ← fl_drop,
    ← gD_take (n := 9 * slice.length) hi, ← fl_take, hslice, ← enc_gD_fl slice hi]

private theorem u32_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hbase hp p : Nat} {mem : Nat → Nat}
    (hw : 64 ≤ w) (v : BitVec 32) (hp0 : 0 < p) (hbp : hbase ≤ p) (hp2 : p + 2 ≤ hp)
    (hm0 : mem p = 32) (hm1 : mem (p + 1) = v.toNat) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp mem U32 v p :=
  wordBlob_repr (by show BitCodec.encode v = BitCodec.encode (BitVec.ofNat 32 v.toNat); simp)
    (by norm_num) (by omega) (fits_of_le64 hw (by norm_num)) hp0 hbp hp2 hm0 hm1

private theorem pu32_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hbase hp p : Nat} {mem : Nat → Nat}
    (hw : 64 ≤ w) (v : BitVec 32) (hp0 : 0 < p) (hbp : hbase ≤ p) (hp2 : p + 2 ≤ hp)
    (hm0 : mem p = 32) (hm1 : mem (p + 1) = v.toNat) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp mem PU32 (u32 v) p :=
  wordBlob_repr (by show BitCodec.encode v = BitCodec.encode (BitVec.ofNat 32 v.toNat); simp)
    (by norm_num) (by omega) (fits_of_le64 hw (by norm_num)) hp0 hbp hp2 hm0 hm1

private theorem pbytes_vec_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hbase hp p : Nat} {mem : Nat → Nat}
    (n : ℕ+) (v : List.Vector (BitVec 8) n) (hp0 : 0 < p) (hfL : Fits w (9 * (n : Nat) + 1))
    (hBlob : BlobAt w mem hbase hp p (BitCodec.encode v.toList)) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp mem (PB n) (vecU8 v) p := by
  have henc : @sEnc (atomicSig ℓ Pt) _ (.pbytes n) (vecU8 v) = BitCodec.encode v.toList := encode_toU8 v.toList
  simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr, henc, enc_len, v.toList_length]
  exact ⟨hp0, hfL, hBlob⟩

private theorem repr_prod_mk {S : Sig} {w hb hp p x1 x2 : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {mem : Nat → Nat} {t u : Ty S} {a : t.denote} {b : u.denote}
    (h1 : Repr w enc hb hp mem t a x1) (h2 : Repr w enc hb hp mem u b x2)
    (hm1 : mem p = x1) (hm2 : mem (p + 1) = x2) (hp0 : 0 < p) (hbp : hb ≤ p) (hp2 : p + 2 ≤ hp) :
    Repr w enc hb hp mem (.prod t u) (a, b) p := ⟨hp0, hbp, hp2, hm1 ▸ h1, hm2 ▸ h2⟩

/-! ## 2. Code blocks -/

@[expose] def parsePreKeyX (n : Nat) : Nat := 40 * n + 66000

@[expose] def parsePreKeyNone (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u4 0, .const u1 dst, .bin .add u1 regFp u1, .store u1 u4]

@[expose] def pkAllocInit : List (RAMInstr numRegs) :=
  [.copy xF regHp, .const u1 10, .bin .add u1 xF u1, .store u1 xA, .const u1 11, .bin .add regHp regHp u1]

@[expose] def allocSlicePre (slotIdx : Nat) : List (RAMInstr numRegs) :=
  [.const u1 10, .bin .add u1 xF u1, .load xA u1, .const u1 slotIdx, .bin .add u1 xF u1, .load xS u1,
   .const u4 9, .bin .mul u2 u2 u4, .bin .add xE xS u2, .const u5 1, .bin .add u3 u2 u5,
   .store regHp u3, .bin .add xD regHp u5, .const xP 0, .store xD xP]

@[expose] def allocSlicePost : List (RAMInstr numRegs) :=
  [.load u1 regHp, .const u2 1, .bin .sub u1 u1 u2, .bin .div u1 u1 xW,
   .bin .add regHp regHp u1, .bin .add regHp regHp u2, .bin .add regHp regHp u2]

@[expose] def allocSlice (slotIdx oA : Nat) : List (RAMInstr numRegs) :=
  allocSlicePre slotIdx ++ (copyLoop (oA + 15) ++ allocSlicePost)

@[expose] def pkPass1 (o1 : Nat) : List (RAMInstr numRegs) := [.const u2 32] ++ allocSlice 3 (o1 + 1)
@[expose] def pkPass2 (o2 : Nat) : List (RAMInstr numRegs) := [.const u2 32] ++ allocSlice 2 (o2 + 1)
@[expose] def pkPass3 (o3 : Nat) : List (RAMInstr numRegs) := [.const u2 1568] ++ allocSlice 9 (o3 + 1)

@[expose] def ldSlotF (r : Fin numRegs) (j : Nat) : List (RAMInstr numRegs) :=
  [.const u1 j, .bin .add u1 xF u1, .load r u1]

@[expose] def pkPass4 (o4 : Nat) : List (RAMInstr numRegs) := ldSlotF u2 5 ++ allocSlice 4 (o4 + 3)

@[expose] def mkU32InPlace (r : Fin numRegs) : List (RAMInstr numRegs) :=
  [.copy u1 regHp, .store regHp u4, .bin .add regHp regHp u5, .store regHp r, .bin .add regHp regHp u5, .copy r u1]

@[expose] def mkPairD (fstR sndR : Fin numRegs) : List (RAMInstr numRegs) :=
  [.copy u1 regHp, .store regHp fstR, .bin .add regHp regHp u5, .store regHp sndR, .bin .add regHp regHp u5, .copy xD u1]

@[expose] def pkBuildScalars : List (RAMInstr numRegs) :=
  [.const u5 1, .const u4 32] ++
  ldSlotF xP 6 ++ ldSlotF xMask 7 ++ ldSlotF xB 8 ++ ldSlotF xA 1 ++ ldSlotF xS 0 ++
  mkU32InPlace xP ++ mkU32InPlace xMask ++ mkU32InPlace xB ++ mkU32InPlace xA ++
  [.store regHp xA, .bin .mul xA xS regHp, .bin .add regHp regHp u5]

@[expose] def pkBuildHdr : List (RAMInstr numRegs) :=
  [.const u5 1, .const u4 2, .const u1 11, .bin .add xE xF u1, .const u3 288, .bin .div u3 u3 xW,
   .bin .add u3 u3 u4, .bin .add xS xE u3, .bin .add u2 xS u3, .const u3 14112, .bin .div u3 u3 xW,
   .bin .add u3 u3 u4, .bin .add u3 u2 u3] ++
  mkPairD xB u2 ++ mkPairD xA xD ++ mkPairD xMask xD ++ mkPairD xS xD ++ mkPairD xE xD

@[expose] def pkBuildOuter (dst : Nat) : List (RAMInstr numRegs) :=
  mkPairD xD u3 ++ mkPairD xP xD ++
  [.store regHp xD, .const u1 dst, .bin .add u1 regFp u1, .store u1 regHp, .bin .add regHp regHp u5]

@[expose] def parsePreKeySome (dst oS : Nat) : List (RAMInstr numRegs) :=
  pkAllocInit ++ (pkPass1 (oS + 6) ++ (pkPass2 (oS + 67) ++ (pkPass3 (oS + 128) ++
    (pkPass4 (oS + 189) ++ (pkBuildScalars ++ (pkBuildHdr ++ pkBuildOuter dst))))))

@[expose] def parsePreKeyOut (dst o : Nat) : List (RAMInstr numRegs) :=
  [.const u2 22] ++ iteCode (.eq xD u2) (parsePreKeyNone dst) (parsePreKeySome dst (o + 7)) (o + 1)

@[expose] def parsePreKeyFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  (wireInnerLd dst ++ pkParse w (oF + 5)) ++ parsePreKeyOut dst (oF + 176)

@[simp] theorem parsePreKeyNone_length (dst : Nat) : (parsePreKeyNone dst).length = 4 := rfl
@[simp] theorem pkAllocInit_length : pkAllocInit.length = 6 := rfl
@[simp] theorem allocSlicePre_length (s : Nat) : (allocSlicePre s).length = 15 := rfl
@[simp] theorem allocSlicePost_length : allocSlicePost.length = 7 := rfl
@[simp] theorem allocSlice_length (s oA : Nat) : (allocSlice s oA).length = 60 := rfl
@[simp] theorem pkPass1_length (o1 : Nat) : (pkPass1 o1).length = 61 := rfl
@[simp] theorem pkPass2_length (o2 : Nat) : (pkPass2 o2).length = 61 := rfl
@[simp] theorem pkPass3_length (o3 : Nat) : (pkPass3 o3).length = 61 := rfl
@[simp] theorem pkPass4_length (o4 : Nat) : (pkPass4 o4).length = 63 := rfl
@[simp] theorem pkBuildScalars_length : pkBuildScalars.length = 44 := rfl
@[simp] theorem pkBuildHdr_length : pkBuildHdr.length = 43 := rfl
@[simp] theorem pkBuildOuter_length (dst : Nat) : (pkBuildOuter dst).length = 17 := rfl
@[simp] theorem parsePreKeySome_length (dst oS : Nat) : (parsePreKeySome dst oS).length = 356 := by simp [parsePreKeySome]
@[simp] theorem parsePreKeyOut_length (dst o : Nat) : (parsePreKeyOut dst o).length = 363 := by simp [parsePreKeyOut, iteCode_length]
@[simp] theorem parsePreKeyFin_length (w dst oF : Nat) : (parsePreKeyFin w dst oF).length = 539 := by simp [parsePreKeyFin]

/-! ## 3. Deterministic block proofs -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

@[expose] def ParsePreKeyPost {ℓ : Nat} {Pt : Type} (w : Nat)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (hb fp hp dst : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat) (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ hp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ hp + parsePreKeyX bs.length ∧
  (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
  Repr (S := atomicSig ℓ Pt) w enc hb (c'.data.regs regHp) c'.data.mem
    (.opt (.prod U32 (.prod hdrT (B 32)))) ((atomicPureOps ℓ Pt).eval .parsePreKeyWire bs) (c'.data.mem (fp + dst))

@[expose] def PkSliceSt (w fp hp0 hpCur x q0 : Nat) (m0 : Nat → Nat) (sf : PkSt) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hpCur ∧ c.data.regs xW = w ∧
  c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧ c.data.regs xF = hp0 ∧
  (∀ z, z < hp0 → c.data.mem z = m0 z) ∧ (∀ j, j < 10 → c.data.mem (hp0 + j) = sf.slots j) ∧
  c.data.mem (hp0 + 10) = x + 1

private def PkBlobs {ℓ : Nat} {Pt : Type} [BitCodec Pt] (w hbase hp hp1 hp2 hp3 hp4 : Nat)
    (m : PreKeyMessageFields) (mem : Nat → Nat) : Prop :=
  Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp mem (PB 32) (vecU8 m.idPub) hp1 ∧
  Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp mem (PB 32) (vecU8 m.baseKey) hp2 ∧
  Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp mem (PB 1568) (vecU8 m.kyberCt) hp3 ∧
  Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp mem (B 32) m.inner hp4

private def PkScSt {ℓ : Nat} {Pt : Type} [BitCodec Pt] (w hbase fp hp0 hp1 hp2 hp3 hp4 hp5 q0 : Nat)
    (m0 : Nat → Nat) (m : PreKeyMessageFields) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp5 + 9 ∧ c.data.regs xW = w ∧
  c.data.regs xF = hp0 ∧ c.data.regs xP = hp5 ∧ c.data.regs xMask = hp5 + 2 ∧ c.data.regs xB = hp5 + 4 ∧
  (∀ z, z < hp0 → c.data.mem z = m0 z) ∧
  PkBlobs (ℓ := ℓ) (Pt := Pt) w hbase (hp5 + 9) hp1 hp2 hp3 hp4 m c.data.mem ∧
  Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase (hp5 + 9) c.data.mem U32 m.regId hp5 ∧
  Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase (hp5 + 9) c.data.mem PU32 (u32 m.spkId) (hp5 + 2) ∧
  Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase (hp5 + 9) c.data.mem PU32 (u32 m.kpkId) (hp5 + 4) ∧
  Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase (hp5 + 9) c.data.mem (.opt PU32) (m.opkId.map u32) (c.data.regs xA)

private def PkHdrSt {ℓ : Nat} {Pt : Type} [BitCodec Pt] (w hbase fp hp0 hp4 hp5 q0 : Nat)
    (m0 : Nat → Nat) (m : PreKeyMessageFields) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp5 + 19 ∧ c.data.regs xD = hp5 + 17 ∧
  c.data.regs u3 = hp4 ∧ c.data.regs xP = hp5 ∧ c.data.regs u5 = 1 ∧ (∀ z, z < hp0 → c.data.mem z = m0 z) ∧
  Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase (hp5 + 19) c.data.mem (hdrT (ℓ := ℓ) (Pt := Pt)) (hdrV (e2eHdrOfPreKeyMsg m)) (hp5 + 17) ∧
  Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase (hp5 + 19) c.data.mem (B 32) m.inner hp4 ∧
  Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase (hp5 + 19) c.data.mem U32 m.regId hp5

set_option linter.unusedSimpArgs false in
private theorem parsePreKeyNone_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (heval : (atomicPureOps ℓ Pt).eval .parsePreKeyWire bs = none)
    (hbase dst oN fp hp x N_c q0 : Nat) (m0 : Nat → Nat) (sf : PkSt) (hw : 16 ≤ w)
    (hb : BlockAt p oN (parsePreKeyNone dst)) (hdst : fp + dst < hp) (hfh : Fits w hp) :
    DetB (spec := spec) w M p oN 4 (PkPreEnd w fp hp x N_c m0 q0 sf) (execs (parsePreKeyNone dst))
      (fun _ c' => ParsePreKeyPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst bs m0 q0 c') 4 :=
  det_straight_both (parsePreKeyNone dst) oN hb fun _ ⟨hq, hfp, hhp, _, _, _, _, _, _, _, _, _, hlow, _⟩ => by
    refine ⟨by exec_simp [parsePreKeyNone, hfp]; det_fits, ?_⟩
    exec_simp [ParsePreKeyPost, parsePreKeyNone, hq, hfp, hhp, le_refl]
    refine ⟨by omega, fun a ha hne => by rw [ite_eq_right hne]; exact hlow a ha, ?_⟩
    change AtomicPureOp.eval ℓ Pt .parsePreKeyWire bs = none at heval; rw [heval]; rfl

set_option linter.unusedSimpArgs false in
theorem pkAllocInit_det (oS : Nat) (hb : BlockAt p oS pkAllocInit)
    (fp hp0 x N_c q0 : Nat) (m0 : Nat → Nat) (sf : PkSt) (hw : 16 ≤ w) (hfh : Fits w (hp0 + 11)) :
    DetB (spec := spec) w M p oS 6 (PkPreEnd w fp hp0 x N_c m0 q0 sf) (execs pkAllocInit)
      (fun _ c' => PkSliceSt w fp hp0 (hp0 + 11) x q0 m0 sf c') 6 :=
  det_straight_both pkAllocInit oS hb fun _ ⟨hq, hfp, hhp, hW, hM, hB, hxA, _, _, _, _, _, hlow, hsl⟩ => by
    refine ⟨by exec_simp [pkAllocInit, hhp]; det_fits, ?_⟩
    exec_simp [PkSliceSt, pkAllocInit, hq, hfp, hhp, hW, hM, hB, hxA]
    exact ⟨fun z hz => by rw [ite_eq_right (by omega)]; exact hlow z hz,
           fun j hj => by rw [ite_eq_right (by omega)]; exact hsl j⟩

set_option linter.unusedSimpArgs false in
theorem allocSlicePre_det (slotIdx oA : Nat) (hb : BlockAt p oA (allocSlicePre slotIdx))
    (fp hp0 hpCur x pos len q0 : Nat) (m0 m_in : Nat → Nat) (sf : PkSt) (hw : 16 ≤ w)
    (hhp0 : hp0 + 11 ≤ hpCur) (hsIdx : slotIdx < 10) (hslot : sf.slots slotIdx = 9 * pos)
    (hfh : Fits w (hpCur + 2)) (hfPos : Fits w (9 * pos + 9 * len + 1)) :
    DetB (spec := spec) w M p oA 15
      (fun c => PkSliceSt w fp hp0 hpCur x q0 m0 sf c ∧ c.data.regs u2 = len ∧ c.data.mem = m_in)
      (execs (allocSlicePre slotIdx))
      (fun _ c' => SegSt w fp hpCur (9 * len + 1) m_in q0 (fun _ => false) 0 c' ∧
        c'.data.regs xA = x + 1 ∧ c'.data.regs xS = 9 * pos ∧ c'.data.regs xE = 9 * pos + 9 * len ∧ c'.data.regs xF = hp0) 15 :=
  det_straight_both (allocSlicePre slotIdx) oA hb fun c ⟨⟨hq, hfp, hhp, hW, hM, hB, hxF, _, hsl, hm10⟩, hu2, hm⟩ => by
    have hms : c.data.mem (hp0 + slotIdx) = 9 * pos := by rw [hsl slotIdx hsIdx, hslot]
    refine ⟨by exec_simp [allocSlicePre, hhp, hxF, hu2, hm10, hms]
               and_intros <;> first | exact fits_two_pow_le hw (by omega) | exact fits_mono hfh (by omega) | exact fits_mono hfPos (by omega), ?_⟩
    exec_simp [SegSt, allocSlicePre, hq, hfp, hhp, hW, hM, hB, hxF, hu2, hm10, hms]
    exact ⟨⟨fun z hz => by rw [ite_eq_right (by omega), ite_eq_right (by omega), hm],
            by rw [ite_eq_right (by omega)]; omega, fun _ hi => by omega, by simp⟩, by omega⟩

set_option linter.unusedSimpArgs false in
private theorem allocSlicePost_det (oP : Nat) (hb : BlockAt p oP allocSlicePost)
    (fp hp0 hpCur Lb q0 : Nat) (hw : 16 ≤ w) (hL : 1 ≤ Lb) (hfLb : Fits w Lb) (hfh : Fits w (hpCur + (Lb - 1) / w + 2)) :
    DetB (spec := spec) w M p oP 7
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hpCur ∧
        c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧ c.data.regs xF = hp0 ∧ c.data.mem hpCur = Lb)
      (execs allocSlicePost)
      (fun c c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hpCur + (Lb - 1) / w + 2 ∧
        c'.data.regs xW = w ∧ c'.data.regs xMask = 2 ^ w - 1 ∧ c'.data.regs xB = 511 ∧ c'.data.regs xF = hp0 ∧ c'.data.mem = c.data.mem) 7 := by
  have hd : (Lb - 1) / w ≤ Lb := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  exact det_straight_both allocSlicePost oP hb fun _ ⟨hq, hfp, hhp, hW, hM, hB, hxF, hmL⟩ =>
    ⟨by exec_simp [allocSlicePost, hhp, hW, hmL]
        and_intros <;> first | exact fits_two_pow_le hw (by omega) | exact fits_mono hfLb (by omega) | exact fits_mono hfh (by omega),
     by exec_simp [allocSlicePost, hq, hfp, hhp, hW, hM, hB, hxF, hmL]⟩

theorem allocSlice_det (slotIdx oA : Nat) (hb : BlockAt p oA (allocSlice slotIdx oA))
    (bs slice : List (BitVec 8)) (hbase fp hp0 hpCur x pos q0 : Nat) (m0 : Nat → Nat) (sf : PkSt)
    (hw : 16 ≤ w) (hhb : hbase ≤ hp0) (hhp0 : hp0 + 11 ≤ hpCur) (hsIdx : slotIdx < 10)
    (hBlob : BlobAt w m0 hbase hp0 x (BitCodec.encode bs)) (hslot : sf.slots slotIdx = 9 * pos)
    (hle : pos + slice.length ≤ bs.length) (hslice : (bs.drop pos).take slice.length = slice)
    (hfPos : Fits w (9 * bs.length + 1)) (hfh : Fits w (hpCur + (9 * slice.length) / w + 2)) :
    let hpNext := hpCur + (9 * slice.length) / w + 2
    ∃ g, DetB (spec := spec) w M p oA 60
      (fun c => PkSliceSt w fp hp0 hpCur x q0 m0 sf c ∧ c.data.regs u2 = slice.length) g
      (fun c c' => PkSliceSt w fp hp0 hpNext x q0 m0 sf c' ∧ AgreeOn hbase hpCur c.data.mem c'.data.mem ∧
        BlobAt w c'.data.mem hbase hpNext hpCur (BitCodec.encode slice)) (38 * slice.length + 23) := by
  intro hpNext; have hw0 : 0 < w := by omega
  obtain ⟨_, _, hxh⟩ := blob_facts hw0 hBlob
  have hz_src := Nat.zero_le (9 * bs.length / w); have hz_dst := Nat.zero_le (9 * slice.length / w)
  let Lb := 9 * slice.length + 1
  refine det_param _ (fun c => c.data.mem)
    (fun m_in c => (PkSliceSt w fp hp0 hpCur x q0 m0 sf c ∧ c.data.regs u2 = slice.length) ∧ c.data.mem = m_in)
    _ (fun _ h => ⟨h, rfl⟩) fun m_in => ?_
  by_cases hV : ∃ c0 : RAMCfg numRegs, (PkSliceSt w fp hp0 hpCur x q0 m0 sf c0 ∧ c0.data.regs u2 = slice.length) ∧ c0.data.mem = m_in
  · obtain ⟨c0, ⟨hc0, _⟩, hm0_in⟩ := hV
    have hlow_in : ∀ z, z < hp0 → m_in z = m0 z := hm0_in ▸ hc0.2.2.2.2.2.2.2.1
    have hsrc0 : ∀ i, i < 9 * pos + 9 * slice.length → x + 1 + i / w < hp0 := fun i hi => by
      have := Nat.div_le_div_right (c := w) (show i ≤ 9 * bs.length by omega); omega
    have hPre := allocSlicePre_det (spec := spec) (M := M) slotIdx oA hb.left fp hp0 hpCur x pos slice.length q0 m0 m_in sf hw
      hhp0 hsIdx hslot (fits_mono hfh (by omega)) (fits_mono hfPos (by omega))
    obtain ⟨gL, hLoop⟩ := seg_loop (spec := spec) (M := M) (oA + 15) hb.right.left fp hpCur Lb m_in q0
      (fun _ => false) 0 (x + 1) (9 * pos) slice.length hp0 hw (fits_mono hfPos (by omega))
      (fits_mono hfh (by have := Nat.div_le_div_right (c := w) (show 9 * pos + 9 * slice.length ≤ 9 * bs.length by omega); omega))
      (fits_mono hfPos (by omega)) (fits_mono hfh (by rw [Nat.zero_add]; omega)) (fun i hi => lt_of_lt_of_le (hsrc0 i hi) (by omega))
    have hPost := allocSlicePost_det (spec := spec) (M := M) (oA + 15 + 38) hb.right.right fp hp0 hpCur Lb q0 hw
      (by dsimp only [Lb]; omega) (fits_mono hfPos (by dsimp only [Lb]; omega)) (by dsimp only [Lb]; simpa only [Nat.add_sub_cancel] using hfh)
    have hA2 := det_seq (det_seq hPre hLoop fun _ _ _ hq => hq) hPost
      fun _ _ _ ⟨_, ⟨hq1, hF1, hH1, hW1, hM1, hB1, _, _, _, hhd1, _, _⟩, hxF1⟩ => ⟨hq1, hF1, hH1, hW1, hM1, hB1, hxF1, hhd1⟩
    refine ⟨_, hA2.mono' (fun _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩) (fun c _ ⟨⟨hc, _⟩, hcm⟩ hq _ => ?_) (by omega)⟩
    obtain ⟨⟨_, ⟨_, _, _, _, _, _, _, _, hlow1, hhd1, hbits1, hinv1⟩, _⟩, hq2, hF2, hH2, hW2, hM2, hB2, hxF2, hm2⟩ := hq
    have hH2' : (execs allocSlicePost (gL (execs (allocSlicePre slotIdx) c))).data.regs regHp = hpNext := by
      dsimp only [Lb] at hH2; simpa only [Nat.add_sub_cancel] using hH2
    have hlow_cur : ∀ z, z < hpCur → (execs allocSlicePost (gL (execs (allocSlicePre slotIdx) c))).data.mem z = m_in z :=
      fun z hz => by rw [hm2]; exact hlow1 z hz
    obtain ⟨_, _, _, _, _, _, _, _, hsl0, hm10_0⟩ := hc
    refine ⟨⟨hq2, hF2, hH2', hW2, hM2, hB2, hxF2, fun z hz => by rw [hlow_cur z (by omega)]; exact hlow_in z hz,
      fun j hj => by rw [hlow_cur (hp0 + j) (by omega), ← hcm]; exact hsl0 j hj,
      by rw [hlow_cur (hp0 + 10) (by omega), ← hcm]; exact hm10_0⟩, fun z _ hz => by rw [hcm, hlow_cur z hz], ?_⟩
    have hLb_enc : (BitCodec.encode slice).length = Lb := enc_len slice
    have hwf : wordsFor w (BitCodec.encode slice).length = (9 * slice.length) / w + 1 := by
      rw [hLb_enc, wordsFor_eq hw0 (by dsimp only [Lb]; omega)]; simp only [Lb, Nat.add_sub_cancel]
    refine ⟨by rw [hm2, hhd1, hLb_enc], by omega, by rw [hwf]; dsimp only [hpNext]; omega, ?_⟩
    rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb_enc] at hi
    have hgd : (BitCodec.encode slice)[i]'(by rw [hLb_enc]; exact hi) = (BitCodec.encode slice).getD i false := by
      simp [List.getD, List.getElem?_eq_getElem (by rw [hLb_enc]; exact hi)]
    rw [hm2, hgd]
    by_cases hi9 : i < 9 * slice.length
    · have hb1 := hbits1 i (by omega); beta_reduce at hb1; rw [hb1, ite_eq_right (Nat.not_lt_zero i), Nat.sub_zero]
      have hsbm : sb w m_in (x + 1) (9 * pos + i) = sb w m0 (x + 1) (9 * pos + i) := by unfold sb; rw [hlow_in _ (hsrc0 (9 * pos + i) (by omega))]
      rw [hsbm, sb_slice_eq hw0 hBlob hle hslice hi9]
    · obtain rfl : i = 9 * slice.length := by dsimp only [Lb] at hi; omega
      rw [enc_gD_last slice]; unfold sb; rw [Nat.zero_add] at hinv1; exact testBit_false_of_lt_pow hinv1 le_rfl
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oA 60 _ id (fun _ _ => False)).mono'
      (fun c hc => hV ⟨c, hc⟩) (fun _ _ _ h => h.elim) le_rfl⟩

set_option linter.unusedSimpArgs false in
private theorem pkPass_step {oA lp : Nat} {pre : List (RAMInstr numRegs)} {Inv : (Nat → Nat) → Prop}
    (slotIdx : Nat) (hb : BlockAt p oA (pre ++ allocSlice slotIdx (oA + lp))) (hlp : pre.length = lp)
    (bs slice : List (BitVec 8)) (hbase fp hp0 hpCur x pos q0 tPre : Nat) (m0 : Nat → Nat) (sf : PkSt)
    (hw : 16 ≤ w) (hhb : hbase ≤ hp0) (hhp0 : hp0 + 11 ≤ hpCur) (hsIdx : slotIdx < 10)
    (hBlob : BlobAt w m0 hbase hp0 x (BitCodec.encode bs)) (hslot : sf.slots slotIdx = 9 * pos)
    (hle : pos + slice.length ≤ bs.length) (hslice : (bs.drop pos).take slice.length = slice)
    (hfPos : Fits w (9 * bs.length + 1)) (hfh : Fits w (hpCur + (9 * slice.length) / w + 2))
    (hPre : DetB (spec := spec) w M p oA lp (PkSliceSt w fp hp0 hpCur x q0 m0 sf) (execs pre)
      (fun c c' => (PkSliceSt w fp hp0 hpCur x q0 m0 sf c' ∧ c'.data.regs u2 = slice.length) ∧ c'.data.mem = c.data.mem) tPre) :
    let hpNext := hpCur + (9 * slice.length) / w + 2
    ∃ g, DetB (spec := spec) w M p oA (lp + 60)
      (fun c => PkSliceSt w fp hp0 hpCur x q0 m0 sf c ∧ Inv c.data.mem) g
      (fun c c' => PkSliceSt w fp hp0 hpNext x q0 m0 sf c' ∧ AgreeOn hbase hpCur c.data.mem c'.data.mem ∧
        Inv c.data.mem ∧ BlobAt w c'.data.mem hbase hpNext hpCur (BitCodec.encode slice))
      (tPre + (38 * slice.length + 23)) := by
  intro hpNext
  obtain ⟨gS, hS⟩ := allocSlice_det (spec := spec) (M := M) slotIdx (oA + lp) (blk_r lp hb hlp)
    bs slice hbase fp hp0 hpCur x pos q0 m0 sf hw hhb hhp0 hsIdx hBlob hslot hle hslice hfPos hfh
  have hPreI := hPre.mono' (Pre' := fun c => PkSliceSt w fp hp0 hpCur x q0 m0 sf c ∧ Inv c.data.mem)
    (Q' := fun c c' => ((PkSliceSt w fp hp0 hpCur x q0 m0 sf c' ∧ c'.data.regs u2 = slice.length) ∧ c'.data.mem = c.data.mem) ∧ Inv c.data.mem)
    (fun _ h => h.1) (fun _ _ hc hq => ⟨hq, hc.2⟩) le_rfl
  exact ⟨_, (det_seq hPreI hS fun _ _ _ hq => hq.1.1).mono' (fun _ h => h)
    (fun _ _ _ ⟨⟨⟨_, hcm⟩, hI⟩, hst, hag, hbl⟩ => ⟨hst, hcm ▸ hag, hI, hbl⟩) le_rfl⟩

set_option linter.unusedSimpArgs false in
private theorem const_u2_det (k o1 : Nat) (hb : BlockAt p o1 [.const u2 k])
    (fp hp0 hpCur x q0 : Nat) (m0 : Nat → Nat) (sf : PkSt) (hk : Fits w k) :
    DetB (spec := spec) w M p o1 1 (PkSliceSt w fp hp0 hpCur x q0 m0 sf) (execs [.const u2 k])
      (fun c c' => (PkSliceSt w fp hp0 hpCur x q0 m0 sf c' ∧ c'.data.regs u2 = k) ∧ c'.data.mem = c.data.mem) 1 :=
  det_straight_both [.const u2 k] o1 hb fun _ ⟨hq, hfp, hhp, hW, hM, hB, hxF, hlow, hsl, hm10⟩ =>
    ⟨by exec_simp [hk], by exec_simp [PkSliceSt, hq, hfp, hhp, hW, hM, hB, hxF, hm10]; exact ⟨hlow, hsl⟩⟩

set_option linter.unusedSimpArgs false in
private theorem ldSlot5_u2_det (o4 : Nat) (hb : BlockAt p o4 (ldSlotF u2 5))
    (fp hp0 hpCur x len q0 : Nat) (m0 : Nat → Nat) (sf : PkSt) (hw : 16 ≤ w)
    (hhp0 : hp0 + 11 ≤ hpCur) (hs5 : sf.slots 5 = len) (hfh : Fits w hpCur) :
    DetB (spec := spec) w M p o4 3 (PkSliceSt w fp hp0 hpCur x q0 m0 sf) (execs (ldSlotF u2 5))
      (fun c c' => (PkSliceSt w fp hp0 hpCur x q0 m0 sf c' ∧ c'.data.regs u2 = len) ∧ c'.data.mem = c.data.mem) 3 :=
  det_straight_both (ldSlotF u2 5) o4 hb fun c ⟨hq, hfp, hhp, hW, hM, hB, hxF, hlow, hsl, hm10⟩ => by
    have hm5 : c.data.mem (hp0 + 5) = len := by rw [hsl 5 (by decide), hs5]
    refine ⟨by exec_simp [ldSlotF, hxF]; det_fits, ?_⟩
    exec_simp [PkSliceSt, ldSlotF, hq, hfp, hhp, hW, hM, hB, hxF, hm5, hm10]; exact ⟨hlow, hsl⟩

set_option linter.unusedSimpArgs false in
private theorem pkBuildScalars_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (oB : Nat) (hb : BlockAt p oB pkBuildScalars)
    (m : PreKeyMessageFields) (hbase fp hp0 hp1 hp2 hp3 hp4 hp5 x q0 : Nat) (m0 : Nat → Nat) (sf : PkSt)
    (hw : 64 ≤ w) (hhb : hbase ≤ hp0) (hhp0 : hp0 + 11 ≤ hp5) (hfh : Fits w (hp5 + 9))
    (hs0 : sf.slots 0 = match m.opkId with | none => 0 | some _ => 1)
    (hs1 : sf.slots 1 = match m.opkId with | none => 0 | some v => v.toNat)
    (hs6 : sf.slots 6 = m.regId.toNat) (hs7 : sf.slots 7 = m.spkId.toNat) (hs8 : sf.slots 8 = m.kpkId.toNat) :
    DetB (spec := spec) w M p oB 44
      (fun c => PkSliceSt w fp hp0 hp5 x q0 m0 sf c ∧ PkBlobs (ℓ := ℓ) (Pt := Pt) w hbase hp5 hp1 hp2 hp3 hp4 m c.data.mem)
      (execs pkBuildScalars)
      (fun _ c' => PkScSt (ℓ := ℓ) (Pt := Pt) w hbase fp hp0 hp1 hp2 hp3 hp4 hp5 q0 m0 m c') 44 := by
  have hw16 : 16 ≤ w := by omega
  exact det_straight_both pkBuildScalars oB hb fun c ⟨⟨hq, hfp, hhp, hW, _, _, hxF, hlow, hsl, _⟩, hR1, hR2, hR3, hR4⟩ => by
    have hm0' : c.data.mem (hp0 + 0) = match m.opkId with | none => 0 | some _ => 1 := by rw [hsl 0 (by decide), hs0]
    have hm1' : c.data.mem (hp0 + 1) = match m.opkId with | none => 0 | some v => v.toNat := by rw [hsl 1 (by decide), hs1]
    have hm6' : c.data.mem (hp0 + 6) = m.regId.toNat := by rw [hsl 6 (by decide), hs6]
    have hm7' : c.data.mem (hp0 + 7) = m.spkId.toNat := by rw [hsl 7 (by decide), hs7]
    have hm8' : c.data.mem (hp0 + 8) = m.kpkId.toNat := by rw [hsl 8 (by decide), hs8]
    refine ⟨?_, ?_⟩
    · cases hopk : m.opkId <;> simp only [hopk] at hm0' <;>
        (exec_simp [pkBuildScalars, ldSlotF, mkU32InPlace, List.cons_append, List.nil_append, hhp, hxF, hm0']
         and_intros <;> first | exact fits_two_pow_le hw16 (by omega) | exact fits_mono hfh (by omega))
    · let c' := execs pkBuildScalars c
      have hmem_low : ∀ z, z < hp5 → c'.data.mem z = c.data.mem z := fun z hz => by
        dsimp only [c']
        exec_simp [pkBuildScalars, ldSlotF, mkU32InPlace, List.cons_append, List.nil_append, hhp, hxF]
        repeat rw [ite_eq_right (by omega)]
      have hm_at : c'.data.mem hp5 = 32 ∧ c'.data.mem (hp5 + 1) = m.regId.toNat ∧ c'.data.mem (hp5 + 2) = 32 ∧
          c'.data.mem (hp5 + 3) = m.spkId.toNat ∧ c'.data.mem (hp5 + 4) = 32 ∧ c'.data.mem (hp5 + 5) = m.kpkId.toNat ∧
          c'.data.mem (hp5 + 6) = 32 ∧ c'.data.mem (hp5 + 7) = (match m.opkId with | none => 0 | some v => v.toNat) ∧
          c'.data.mem (hp5 + 8) = hp5 + 6 := by
        dsimp only [c']; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals
          exec_simp [pkBuildScalars, ldSlotF, mkU32InPlace, List.cons_append, List.nil_append, hhp, hxF, hm1', hm6', hm7', hm8']
          repeat (first | rw [ite_eq_right (by omega)] | rw [ite_eq_left rfl])
      have hag : AgreeOn hbase hp5 c.data.mem c'.data.mem := fun z _ hz => hmem_low z hz
      have hle : hp5 ≤ hp5 + 9 := by omega
      have hreg : c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp5 + 9 ∧ c'.data.regs xW = w ∧
          c'.data.regs xF = hp0 ∧ c'.data.regs xP = hp5 ∧ c'.data.regs xMask = hp5 + 2 ∧ c'.data.regs xB = hp5 + 4 ∧
          c'.data.regs xA = (match m.opkId with | none => 0 | some _ => 1) * (hp5 + 8) := by
        dsimp only [c']; exec_simp [pkBuildScalars, ldSlotF, mkU32InPlace, List.cons_append, List.nil_append, hq, hfp, hhp, hW, hxF, hm0']
      refine ⟨hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2.1, hreg.2.2.2.2.1, hreg.2.2.2.2.2.1, hreg.2.2.2.2.2.2.1, hreg.2.2.2.2.2.2.2.1,
        fun z hz => by rw [hmem_low z (by omega)]; exact hlow z hz,
        ⟨Repr_transfer w _ hag hle _ _ _ hR1, Repr_transfer w _ hag hle _ _ _ hR2, Repr_transfer w _ hag hle _ _ _ hR3, Repr_transfer w _ hag hle _ _ _ hR4⟩,
        u32_repr hw m.regId (by omega) (by omega) (by omega) hm_at.1 hm_at.2.1,
        pu32_repr hw m.spkId (by omega) (by omega) (by omega) hm_at.2.2.1 hm_at.2.2.2.1,
        pu32_repr hw m.kpkId (by omega) (by omega) (by omega) hm_at.2.2.2.2.1 hm_at.2.2.2.2.2.1, ?_⟩
      rw [hreg.2.2.2.2.2.2.2.2]
      cases hopk : m.opkId with
      | none => simp [Computational.Proofs.WordRAM.Compile.Interface.Repr]
      | some v =>
        simp only [Option.map_some, Nat.one_mul, Computational.Proofs.WordRAM.Compile.Interface.Repr]
        refine ⟨by omega, by omega, by omega, ?_⟩
        rw [hm_at.2.2.2.2.2.2.2.2]
        exact pu32_repr hw v (by omega) (by omega) (by omega) hm_at.2.2.2.2.2.2.1 (by simpa [hopk] using hm_at.2.2.2.2.2.2.2.1)

set_option linter.unusedSimpArgs false in
private theorem pkBuildHdr_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (oH : Nat) (hb : BlockAt p oH pkBuildHdr)
    (m : PreKeyMessageFields) (hbase fp hp0 hp5 q0 : Nat) (m0 : Nat → Nat) (hw : 64 ≤ w) (hhb : hbase ≤ hp0)
    (hfh : Fits w (hp5 + 19)) (hp4_lt : (hp0 + 11) + (288 / w + 2) + (288 / w + 2) + (14112 / w + 2) < hp5) :
    let hp1 := hp0 + 11; let hp2 := hp1 + (288 / w + 2); let hp3 := hp2 + (288 / w + 2); let hp4 := hp3 + (14112 / w + 2)
    DetB (spec := spec) w M p oH 43
      (PkScSt (ℓ := ℓ) (Pt := Pt) w hbase fp hp0 hp1 hp2 hp3 hp4 hp5 q0 m0 m)
      (execs pkBuildHdr) (fun _ c' => PkHdrSt (ℓ := ℓ) (Pt := Pt) w hbase fp hp0 hp4 hp5 q0 m0 m c') 43 := by
  intro hp1 hp2 hp3 hp4
  have hw16 : 16 ≤ w := by omega
  have hd288 := Nat.div_le_self 288 w; have hd14112 := Nat.div_le_self 14112 w
  have hz288 := Nat.zero_le (288 / w); have hz14112 := Nat.zero_le (14112 / w)
  have h932 : (9 * 32) / w = 288 / w := rfl; have h91568 : (9 * 1568) / w = 14112 / w := rfl
  exact det_straight_both pkBuildHdr oH hb fun c ⟨hq, hfp, hhp, hW, hxF, hxP, hxM, hxB, hlow, ⟨hRik, hRek, hRkem, hRin⟩, hRreg, hRspk, hRkpk, hRopk⟩ => by
    refine ⟨?_, ?_⟩
    · exec_simp [pkBuildHdr, mkPairD, List.cons_append, List.nil_append, hhp, hW, hxF]
      and_intros <;> first | exact fits_two_pow_le hw16 (by omega) | exact fits_mono hfh (by omega)
    · set c' := execs pkBuildHdr c with hc'; set opkPtr := c.data.regs xA with hxA
      have hmem : ∀ a, c'.data.mem a =
          if a = hp5 + 18 then hp5 + 15 else if a = hp5 + 17 then hp1
          else if a = hp5 + 16 then hp5 + 13 else if a = hp5 + 15 then hp2
          else if a = hp5 + 14 then hp5 + 11 else if a = hp5 + 13 then hp5 + 2
          else if a = hp5 + 12 then hp5 + 9 else if a = hp5 + 11 then opkPtr
          else if a = hp5 + 10 then hp3 else if a = hp5 + 9 then hp5 + 4
          else c.data.mem a := fun a => by
        rw [hc']; dsimp only [hp1, hp2, hp3]
        exec_simp [pkBuildHdr, mkPairD, List.cons_append, List.nil_append, hhp, hW, hxF, hxM, hxB, ← hxA]
      have hmem_low : ∀ z, z < hp5 + 9 → c'.data.mem z = c.data.mem z := fun z hz => by
        rw [hmem]; repeat rw [ite_eq_right (by omega)]
      have hreg : c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp5 + 19 ∧
          c'.data.regs xD = hp5 + 17 ∧ c'.data.regs u3 = hp4 ∧ c'.data.regs xP = hp5 ∧ c'.data.regs u5 = 1 := by
        rw [hc']; dsimp only [hp1, hp2, hp3, hp4]
        exec_simp [pkBuildHdr, mkPairD, List.cons_append, List.nil_append, hq, hfp, hhp, hW, hxF, hxP]
      have hcells : c'.data.mem (hp5 + 9) = hp5 + 4 ∧ c'.data.mem (hp5 + 9 + 1) = hp3 ∧
          c'.data.mem (hp5 + 11) = opkPtr ∧ c'.data.mem (hp5 + 11 + 1) = hp5 + 9 ∧
          c'.data.mem (hp5 + 13) = hp5 + 2 ∧ c'.data.mem (hp5 + 13 + 1) = hp5 + 11 ∧
          c'.data.mem (hp5 + 15) = hp2 ∧ c'.data.mem (hp5 + 15 + 1) = hp5 + 13 ∧
          c'.data.mem (hp5 + 17) = hp1 ∧ c'.data.mem (hp5 + 17 + 1) = hp5 + 15 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals
          rw [hmem]
          repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
      clear_value c'; clear hc' hmem
      have hag : AgreeOn hbase (hp5 + 9) c.data.mem c'.data.mem := fun z _ hz => hmem_low z hz
      have hle6 : hp5 + 9 ≤ hp5 + 19 := Nat.add_le_add_left (by decide) hp5
      have hbnds : hbase ≤ hp5 ∧ hp0 < hp5 + 9 ∧ 0 < hp5 + 9 ∧ hbase ≤ hp5 + 9 ∧ hp5 + 9 + 2 ≤ hp5 + 19 ∧
          0 < hp5 + 11 ∧ hbase ≤ hp5 + 11 ∧ hp5 + 11 + 2 ≤ hp5 + 19 ∧
          0 < hp5 + 13 ∧ hbase ≤ hp5 + 13 ∧ hp5 + 13 + 2 ≤ hp5 + 19 ∧
          0 < hp5 + 15 ∧ hbase ≤ hp5 + 15 ∧ hp5 + 15 + 2 ≤ hp5 + 19 ∧
          0 < hp5 + 17 ∧ hbase ≤ hp5 + 17 ∧ hp5 + 17 + 2 ≤ hp5 + 19 := by
        clear hRik hRek hRkem hRin hRreg hRspk hRkpk hRopk hcells hmem_low hreg; omega
      obtain ⟨hm9, hm10, hm11, hm12, hm13, hm14, hm15, hm16, hm17, hm18⟩ := hcells
      have h5 := repr_prod_mk (p := hp5 + 9) (Repr_transfer w _ hag hle6 _ _ _ hRkpk) (Repr_transfer w _ hag hle6 _ _ _ hRkem) hm9 hm10 hbnds.2.2.1 hbnds.2.2.2.1 hbnds.2.2.2.2.1
      have h4 := repr_prod_mk (p := hp5 + 11) (Repr_transfer w _ hag hle6 _ _ _ hRopk) h5 hm11 hm12 hbnds.2.2.2.2.2.1 hbnds.2.2.2.2.2.2.1 hbnds.2.2.2.2.2.2.2.1
      have h3 := repr_prod_mk (p := hp5 + 13) (Repr_transfer w _ hag hle6 _ _ _ hRspk) h4 hm13 hm14 hbnds.2.2.2.2.2.2.2.2.1 hbnds.2.2.2.2.2.2.2.2.2.1 hbnds.2.2.2.2.2.2.2.2.2.2.1
      have h2 := repr_prod_mk (p := hp5 + 15) (Repr_transfer w _ hag hle6 _ _ _ hRek) h3 hm15 hm16 hbnds.2.2.2.2.2.2.2.2.2.2.2.1 hbnds.2.2.2.2.2.2.2.2.2.2.2.2.1 hbnds.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2.1, hreg.2.2.2.2.1, hreg.2.2.2.2.2.1, hreg.2.2.2.2.2.2,
        fun z hz => (hmem_low z (Nat.lt_trans hz hbnds.2.1)).trans (hlow z hz),
        repr_prod_mk (p := hp5 + 17) (Repr_transfer w _ hag hle6 _ _ _ hRik) h2 hm17 hm18 hbnds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbnds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbnds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        Repr_transfer w _ hag hle6 _ _ _ hRin, Repr_transfer w _ hag hle6 _ _ _ hRreg⟩

set_option linter.unusedSimpArgs false in
private theorem pkBuildOuter_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (dst oO : Nat) (hb : BlockAt p oO (pkBuildOuter dst))
    (bs : List (BitVec 8)) (m : PreKeyMessageFields)
    (heval : (atomicPureOps ℓ Pt).eval .parsePreKeyWire bs = some (m.regId, (hdrV (e2eHdrOfPreKeyMsg m), m.inner)))
    (hbase fp hp0 hp4 hp5 q0 : Nat) (m0 : Nat → Nat) (hdst : fp + dst < hbase) (hhb : hbase ≤ hp0)
    (hhp0 : hp0 < hp5) (hfh : Fits w (hp5 + 24)) (hbound : hp5 + 24 ≤ hp0 + parsePreKeyX bs.length) :
    DetB (spec := spec) w M p oO 17 (PkHdrSt (ℓ := ℓ) (Pt := Pt) w hbase fp hp0 hp4 hp5 q0 m0 m)
      (execs (pkBuildOuter dst))
      (fun _ c' => ParsePreKeyPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp0 dst bs m0 q0 c') 17 :=
  det_straight_both (pkBuildOuter dst) oO hb fun c ⟨hq, hfp, hhp, hxD, hu3, hxP, hu5, hlow, hRhdr, hRin, hRreg⟩ => by
    refine ⟨by exec_simp [pkBuildOuter, mkPairD, List.cons_append, List.nil_append, hfp, hhp, hu5]; and_intros <;> exact fits_mono hfh (by omega), ?_⟩
    set c' := execs (pkBuildOuter dst) c with hc'
    have hag : AgreeOn hbase (hp5 + 19) c.data.mem c'.data.mem := fun z hbz hz => by
      rw [hc']; exec_simp [pkBuildOuter, mkPairD, List.cons_append, List.nil_append, hfp, hhp, hu5]; repeat rw [ite_eq_right (by omega)]
    have hle7 : hp5 + 19 ≤ hp5 + 24 := by omega
    have hreg : c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp5 + 24 := by
      rw [hc']; exec_simp [pkBuildOuter, mkPairD, List.cons_append, List.nil_append, hq, hfp, hhp, hu5]
    have hcells : c'.data.mem (hp5 + 19) = hp5 + 17 ∧ c'.data.mem (hp5 + 20) = hp4 ∧ c'.data.mem (hp5 + 21) = hp5 ∧
        c'.data.mem (hp5 + 22) = hp5 + 19 ∧ c'.data.mem (hp5 + 23) = hp5 + 21 ∧ c'.data.mem (fp + dst) = hp5 + 23 := by
      rw [hc']; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        exec_simp [pkBuildOuter, mkPairD, List.cons_append, List.nil_append, hfp, hhp, hxD, hu3, hxP, hu5]
        repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
        try omega
    have hlow' : ∀ a, a < hp0 → a ≠ fp + dst → c'.data.mem a = m0 a := fun a ha hne => by
      rw [hc']; exec_simp [pkBuildOuter, mkPairD, List.cons_append, List.nil_append, hfp, hhp, hu5]
      rw [ite_eq_right hne]
      repeat rw [ite_eq_right (by omega)]
      exact hlow a ha
    clear_value c'; clear hc'
    refine ⟨hreg.1, hreg.2.1, by rw [hreg.2.2]; omega, by rw [hreg.2.2]; exact hbound, hlow', ?_⟩
    obtain ⟨hm19, hm20, hm21, hm22, hm23, hmdst⟩ := hcells
    rw [hreg.2.2, heval, hmdst]
    have hhi := repr_prod_mk (p := hp5 + 19) (Repr_transfer w _ hag hle7 _ _ _ hRhdr) (Repr_transfer w _ hag hle7 _ _ _ hRin) hm19 hm20 (by omega) (by omega) (by omega)
    have htop := repr_prod_mk (p := hp5 + 21) (Repr_transfer w _ hag hle7 _ _ _ hRreg) hhi hm21 hm22 (by omega) (by omega) (by omega)
    exact ⟨by omega, by omega, by omega, by rw [hm23]; exact htop⟩

private theorem parsePreKeySome_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (m : PreKeyMessageFields) (hdec : e2eDecodePreKeyMsg bs = some m)
    (hbase dst oS fp hp0 x q0 : Nat) (m0 : Nat → Nat) (hw : 64 ≤ w) (hb : BlockAt p oS (parsePreKeySome dst oS))
    (hdst : fp + dst < hbase) (hhb : hbase ≤ hp0) (hfit : Fits w (hp0 + parsePreKeyX bs.length))
    (hBlob : BlobAt w m0 hbase hp0 x (BitCodec.encode bs)) :
    let F := 43 + bs.length / 128; let sf := runFrom F bs.length bs (PkSt.init m0 hp0)
    ∃ g, DetB (spec := spec) w M p oS 356 (PkPreEnd w fp hp0 x bs.length m0 q0 sf) g
      (fun _ c' => ParsePreKeyPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp0 dst bs m0 q0 c')
      (38 * m.inner.length + 62224) := by
  intro F sf; have hw16 : 16 ≤ w := by omega
  obtain ⟨_, hs0, hs1, ⟨bkPos, hs2, hbk_le, hbk_sl⟩, ⟨ikPos, hs3, hik_le, hik_sl⟩,
    ⟨inPos, hs4, hin_le, hin_sl⟩, hs5, hs6, hs7, hs8, ⟨kyPos, hs9, hky_eq, hky_sl⟩, _⟩ :=
    runFrom_pk_decode_some (F := F) rfl hdec m0 hp0 le_rfl
  have hik_len := m.idPub.toList_length; have hbk_len := m.baseKey.toList_length; have hky_len := m.kyberCt.toList_length
  have hd288 := Nat.div_le_self 288 w; have hd14112 := Nat.div_le_self 14112 w
  have hz288 := Nat.zero_le (288 / w); have hz14112 := Nat.zero_le (14112 / w)
  have h932 : (9 * 32) / w = 288 / w := rfl; have h91568 : (9 * 1568) / w = 14112 / w := rfl
  have hdin := Nat.div_le_self (9 * m.inner.length) w; have hzin := Nat.zero_le ((9 * m.inner.length) / w)
  have hfit' := hfit; unfold parsePreKeyX at hfit'
  let hp1 := hp0 + 11; let hp2 := hp1 + (288 / w + 2); let hp3 := hp2 + (288 / w + 2)
  let hp4 := hp3 + (14112 / w + 2); let hp5 := hp4 + ((9 * m.inner.length) / w + 2)
  have hpos_fit : Fits w (9 * bs.length + 1) := fits_mono hfit' (by omega)
  have hbR1 := blk_r 6 hb pkAllocInit_length
  have hbR2 := blk_cast (blk_r 61 hbR1 (pkPass1_length _)) (by omega : oS + 6 + 61 = oS + 67)
  have hbR3 := blk_cast (blk_r 61 hbR2 (pkPass2_length _)) (by omega : oS + 67 + 61 = oS + 128)
  have hbR4 := blk_cast (blk_r 61 hbR3 (pkPass3_length _)) (by omega : oS + 128 + 61 = oS + 189)
  have hbR5 := blk_cast (blk_r 63 hbR4 (pkPass4_length _)) (by omega : oS + 189 + 63 = oS + 252)
  have hbR6 := blk_cast (blk_r 44 hbR5 pkBuildScalars_length) (by omega : oS + 252 + 44 = oS + 296)
  have h0 : ∃ g, DetB (spec := spec) w M p oS 6 (PkPreEnd w fp hp0 x bs.length m0 q0 sf) g
      (fun _ c1 => PkSliceSt w fp hp0 hp1 x q0 m0 sf c1 ∧ True) 6 :=
    ⟨_, (pkAllocInit_det (spec := spec) (M := M) oS hb.left fp hp0 x bs.length q0 m0 sf hw16 (fits_mono hfit' (by omega))).mono'
      (fun _ h => h) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl⟩
  have h1 : ∃ g, DetB (spec := spec) w M p (oS + 6) 61 (fun c1 => PkSliceSt w fp hp0 hp1 x q0 m0 sf c1 ∧ True) g
      (fun _ c2 => PkSliceSt w fp hp0 hp2 x q0 m0 sf c2 ∧ Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp2 c2.data.mem (PB 32) (vecU8 m.idPub) hp1) 1240 := by
    obtain ⟨g, hg⟩ := pkPass_step (spec := spec) (M := M) (Inv := fun _ => True) 3 hbR1.left rfl bs m.idPub.toList
      hbase fp hp0 hp1 x ikPos q0 1 m0 sf hw16 hhb (by dsimp only [hp1]; omega) (by decide) hBlob hs3
      (by rw [hik_len]; exact hik_le) (by rw [hik_len]; exact hik_sl) hpos_fit (fits_mono hfit' (by rw [hik_len]; dsimp only [hp1]; omega))
      (hik_len.symm ▸ const_u2_det (spec := spec) (M := M) 32 (oS + 6) hbR1.left.left fp hp0 hp1 x q0 m0 sf (fits_two_pow_le hw16 (by norm_num)))
    refine ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ ⟨hst, _, _, hbl⟩ => ?_) (by rw [hik_len])⟩
    have heq : hp1 + (9 * m.idPub.toList.length) / w + 2 = hp2 := by rw [hik_len]; dsimp only [hp2]; rfl
    rw [heq] at hst hbl; exact ⟨hst, pbytes_vec_repr 32 m.idPub (by dsimp only [hp1]; omega) (fits_mono hfit' (by show 9 * 32 + 1 ≤ _; omega)) hbl⟩
  have h2 : ∃ g, DetB (spec := spec) w M p (oS + 67) 61
      (fun c2 => PkSliceSt w fp hp0 hp2 x q0 m0 sf c2 ∧ Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp2 c2.data.mem (PB 32) (vecU8 m.idPub) hp1) g
      (fun _ c3 => PkSliceSt w fp hp0 hp3 x q0 m0 sf c3 ∧
        (Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp3 c3.data.mem (PB 32) (vecU8 m.idPub) hp1 ∧
         Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp3 c3.data.mem (PB 32) (vecU8 m.baseKey) hp2)) 1240 := by
    obtain ⟨g, hg⟩ := pkPass_step (spec := spec) (M := M) (Inv := fun mem => Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp2 mem (PB 32) (vecU8 m.idPub) hp1)
      2 hbR2.left rfl bs m.baseKey.toList hbase fp hp0 hp2 x bkPos q0 1 m0 sf hw16 hhb (by dsimp only [hp1, hp2]; omega) (by decide) hBlob hs2
      (by rw [hbk_len]; exact hbk_le) (by rw [hbk_len]; exact hbk_sl) hpos_fit (fits_mono hfit' (by rw [hbk_len]; dsimp only [hp1, hp2]; omega))
      (hbk_len.symm ▸ const_u2_det (spec := spec) (M := M) 32 (oS + 67) hbR2.left.left fp hp0 hp2 x q0 m0 sf (fits_two_pow_le hw16 (by norm_num)))
    refine ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ ⟨hst, hag, hR1, hbl⟩ => ?_) (by rw [hbk_len])⟩
    have heq : hp2 + (9 * m.baseKey.toList.length) / w + 2 = hp3 := by rw [hbk_len]; dsimp only [hp3]; rfl
    rw [heq] at hst hbl
    exact ⟨hst, Repr_transfer w _ hag (by dsimp only [hp3]; omega) _ _ _ hR1,
      pbytes_vec_repr 32 m.baseKey (by dsimp only [hp1, hp2]; omega) (fits_mono hfit' (by show 9 * 32 + 1 ≤ _; omega)) hbl⟩
  have h3 : ∃ g, DetB (spec := spec) w M p (oS + 128) 61
      (fun c3 => PkSliceSt w fp hp0 hp3 x q0 m0 sf c3 ∧
        (Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp3 c3.data.mem (PB 32) (vecU8 m.idPub) hp1 ∧
         Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp3 c3.data.mem (PB 32) (vecU8 m.baseKey) hp2)) g
      (fun _ c4 => PkSliceSt w fp hp0 hp4 x q0 m0 sf c4 ∧
        (Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp4 c4.data.mem (PB 32) (vecU8 m.idPub) hp1 ∧
         Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp4 c4.data.mem (PB 32) (vecU8 m.baseKey) hp2 ∧
         Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp4 c4.data.mem (PB 1568) (vecU8 m.kyberCt) hp3)) 59608 := by
    obtain ⟨g, hg⟩ := pkPass_step (spec := spec) (M := M) (Inv := fun mem =>
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp3 mem (PB 32) (vecU8 m.idPub) hp1 ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp3 mem (PB 32) (vecU8 m.baseKey) hp2)
      9 hbR3.left rfl bs m.kyberCt.toList hbase fp hp0 hp3 x kyPos q0 1 m0 sf hw16 hhb (by dsimp only [hp1, hp2, hp3]; omega) (by decide) hBlob hs9
      (by rw [hky_len]; omega) (by rw [hky_len]; exact hky_sl) hpos_fit (fits_mono hfit' (by rw [hky_len]; dsimp only [hp1, hp2, hp3]; omega))
      (hky_len.symm ▸ const_u2_det (spec := spec) (M := M) 1568 (oS + 128) hbR3.left.left fp hp0 hp3 x q0 m0 sf (fits_two_pow_le hw16 (by norm_num)))
    refine ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ ⟨hst, hag, ⟨hR1, hR2⟩, hbl⟩ => ?_) (by rw [hky_len])⟩
    have heq : hp3 + (9 * m.kyberCt.toList.length) / w + 2 = hp4 := by rw [hky_len]; dsimp only [hp4]; rfl
    rw [heq] at hst hbl; have hle34 : hp3 ≤ hp4 := by dsimp only [hp4]; omega
    exact ⟨hst, Repr_transfer w _ hag hle34 _ _ _ hR1, Repr_transfer w _ hag hle34 _ _ _ hR2,
      pbytes_vec_repr 1568 m.kyberCt (by dsimp only [hp1, hp2, hp3]; omega) (fits_mono hfit' (by show 9 * 1568 + 1 ≤ _; omega)) hbl⟩
  have h4 : ∃ g, DetB (spec := spec) w M p (oS + 189) 63
      (fun c4 => PkSliceSt w fp hp0 hp4 x q0 m0 sf c4 ∧
        (Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp4 c4.data.mem (PB 32) (vecU8 m.idPub) hp1 ∧
         Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp4 c4.data.mem (PB 32) (vecU8 m.baseKey) hp2 ∧
         Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp4 c4.data.mem (PB 1568) (vecU8 m.kyberCt) hp3)) g
      (fun _ c5 => PkSliceSt w fp hp0 hp5 x q0 m0 sf c5 ∧ PkBlobs (ℓ := ℓ) (Pt := Pt) w hbase hp5 hp1 hp2 hp3 hp4 m c5.data.mem)
      (38 * m.inner.length + 26) := by
    obtain ⟨g, hg⟩ := pkPass_step (spec := spec) (M := M) (Inv := fun mem =>
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp4 mem (PB 32) (vecU8 m.idPub) hp1 ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp4 mem (PB 32) (vecU8 m.baseKey) hp2 ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp4 mem (PB 1568) (vecU8 m.kyberCt) hp3)
      4 hbR4.left rfl bs m.inner hbase fp hp0 hp4 x inPos q0 3 m0 sf hw16 hhb (by dsimp only [hp1, hp2, hp3, hp4]; omega) (by decide) hBlob hs4
      hin_le hin_sl hpos_fit (fits_mono hfit' (by dsimp only [hp1, hp2, hp3, hp4]; omega))
      (ldSlot5_u2_det (spec := spec) (M := M) (oS + 189) hbR4.left.left fp hp0 hp4 x m.inner.length q0 m0 sf hw16
        (by dsimp only [hp1, hp2, hp3, hp4]; omega) hs5 (fits_mono hfit' (by dsimp only [hp1, hp2, hp3, hp4]; omega)))
    refine ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ ⟨hst, hag, ⟨hR1, hR2, hR3⟩, hbl⟩ => ?_) (by omega)⟩
    have heq : hp4 + (9 * m.inner.length) / w + 2 = hp5 := by dsimp only [hp5]; omega
    rw [heq] at hst hbl; have hle45 : hp4 ≤ hp5 := by dsimp only [hp5]; omega
    exact ⟨hst, Repr_transfer w _ hag hle45 _ _ _ hR1, Repr_transfer w _ hag hle45 _ _ _ hR2, Repr_transfer w _ hag hle45 _ _ _ hR3,
      ⟨by dsimp only [hp1, hp2, hp3, hp4]; omega, by show Fits w (BitCodec.encode m.inner).length; rw [enc_len]; exact fits_mono hfit' (by omega), hbl⟩⟩
  have h5a : ∃ g, DetB (spec := spec) w M p (oS + 252) 44 _ g (fun _ c' => PkScSt (ℓ := ℓ) (Pt := Pt) w hbase fp hp0 hp1 hp2 hp3 hp4 hp5 q0 m0 m c') 44 :=
    ⟨_, pkBuildScalars_det (spec := spec) (M := M) ℓ Pt (oS + 252) hbR5.left m hbase fp hp0 hp1 hp2 hp3 hp4 hp5 x q0 m0 sf hw hhb
      (by dsimp only [hp1, hp2, hp3, hp4, hp5]; omega) (fits_mono hfit' (by dsimp only [hp1, hp2, hp3, hp4, hp5]; omega)) hs0 hs1 hs6 hs7 hs8⟩
  have h5b : ∃ g, DetB (spec := spec) w M p (oS + 296) 43 _ g (fun _ c' => PkHdrSt (ℓ := ℓ) (Pt := Pt) w hbase fp hp0 hp4 hp5 q0 m0 m c') 43 :=
    ⟨_, pkBuildHdr_det (spec := spec) (M := M) ℓ Pt (oS + 296) hbR6.left m hbase fp hp0 hp5 q0 m0 hw hhb
      (fits_mono hfit' (by dsimp only [hp1, hp2, hp3, hp4, hp5]; omega)) (by dsimp only [hp1, hp2, hp3, hp4, hp5]; omega)⟩
  have h5c : ∃ g, DetB (spec := spec) w M p (oS + 339) 17 _ g
      (fun _ c' => ParsePreKeyPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp0 dst bs m0 q0 c') 17 :=
    ⟨_, pkBuildOuter_det (spec := spec) (M := M) ℓ Pt dst (oS + 339) (blk_cast (blk_r 43 hbR6 pkBuildHdr_length) (by omega))
      bs m (parsePreKeyWire_eval_some ℓ Pt bs m hdec) hbase fp hp0 hp4 hp5 q0 m0 hdst hhb
      (by dsimp only [hp1, hp2, hp3, hp4, hp5]; omega) (fits_mono hfit' (by dsimp only [hp1, hp2, hp3, hp4, hp5]; omega))
      (by unfold parsePreKeyX; dsimp only [hp1, hp2, hp3, hp4, hp5]; omega)⟩
  have s01 := det_seq_ex (o := oS) (la := 6) (lb := 61) h0 h1 (t := 1246) (by omega)
  have s02 := det_seq_ex (o := oS) (la := 67) (lb := 61) s01 h2 (t := 2486) (by omega)
  have s03 := det_seq_ex (o := oS) (la := 128) (lb := 61) s02 h3 (t := 62094) (by omega)
  have s04 := det_seq_ex (o := oS) (la := 189) (lb := 63) s03 h4 (t := 38 * m.inner.length + 62120) (by omega)
  have s05 := det_seq_ex (o := oS) (la := 252) (lb := 44) s04 h5a (t := 38 * m.inner.length + 62164) (by omega)
  have s06 := det_seq_ex (o := oS) (la := 296) (lb := 43) s05 h5b (t := 38 * m.inner.length + 62207) (by omega)
  exact det_seq_ex (o := oS) (la := 339) (lb := 17) s06 h5c (t := 38 * m.inner.length + 62224) (by omega)

set_option linter.unusedSimpArgs false in
theorem parsePreKeyFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (parsePreKeyFin w dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 539
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + parsePreKeyX bs.length)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs)) g
      (fun c c' => ParsePreKeyPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase
        (c.data.regs regFp) (c.data.regs regHp) dst bs c.data.mem c.queries c') (parsePreKeyX bs.length) := by
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  have hbOut : BlockAt p (oF + 176) (parsePreKeyOut dst (oF + 176)) := by
    simpa only [List.length_append, wireInnerLd_length, pkParse_length] using hblk.right
  refine det_param _ (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem))
    (fun ⟨q0, fp, hp, x, m0⟩ c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
      m0 (fp + (dst + 1)) = x ∧ (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + parsePreKeyX bs.length)) ∧
      BlobAt w m0 hbase hp x (BitCodec.encode bs))
    _ (fun _ ⟨hP, hB⟩ => ⟨rfl, rfl, rfl, rfl, rfl, hP, hB⟩) fun ⟨q0, fp, hp, x, m0⟩ => ?_
  by_cases hValid : (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + parsePreKeyX bs.length)) ∧
      BlobAt w m0 hbase hp x (BitCodec.encode bs)
  · obtain ⟨⟨hdr, _, hbh, hfit⟩, hBlob⟩ := hValid
    obtain ⟨_, _, hxh⟩ := blob_facts hw0 hBlob
    have hz_src := Nat.zero_le (9 * bs.length / w); have hfit' := hfit; unfold parsePreKeyX at hfit'
    have h12 := det_seq_ex
      (⟨_, wireInnerLd_det (spec := spec) (M := M) dst oF hblk.left.left q0 fp hp x (parsePreKeyX bs.length) m0 hw16 hfit (by omega)⟩ :
        ∃ g, DetB (spec := spec) w M p oF 5
          (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x) g
          (fun _ c1 => c1.queries = q0 ∧ c1.data.regs regFp = fp ∧ c1.data.regs regHp = hp ∧ c1.data.regs xA = x ∧ c1.data.mem = m0) 5)
      (pkParse_det (spec := spec) (M := M) (oF + 5) hblk.left.right hbase fp hp x q0 bs m0 hw hBlob (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)))
      (t := bs.length + 3355) (by omega)
    let F := 43 + bs.length / 128; let sf := runFrom F bs.length bs (PkSt.init m0 hp)
    have hbOut0 : BlockAt p (oF + 176) ([RAMInstr.const u2 22] ++ iteCode (.eq xD u2) (parsePreKeyNone dst) (parsePreKeySome dst (oF + 183)) (oF + 177)) := hbOut
    have hC22 : ∃ g, DetB (spec := spec) w M p (oF + 176) 1 (PkRealizes w fp hp x bs.length m0 q0 sf) g
        (fun _ c1 => PkPreEnd w fp hp x bs.length m0 q0 sf c1 ∧ c1.data.regs u2 = 22) 1 :=
      ⟨_, det_straight_both [.const u2 22] (oF + 176) hbOut0.left fun _ ⟨⟨hq, hfp, hhp, hW, hM, hB, hxA, hxE, hxD, hxS, hxP, hxF, hlow, hsl⟩, _⟩ =>
        ⟨by exec_simp []; exact fits_two_pow_le hw16 (by norm_num),
         by exec_simp [PkPreEnd, hq, hfp, hhp, hW, hM, hB, hxA, hxE, hxD, hxS, hxP, hxF]; exact ⟨hlow, hsl⟩⟩⟩
    have finish : ∀ {tOut}, (∃ g, DetB (spec := spec) w M p (oF + 177) 362
        (fun c1 => PkPreEnd w fp hp x bs.length m0 q0 sf c1 ∧ c1.data.regs u2 = 22) g
        (fun _ c' => ParsePreKeyPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst bs m0 q0 c') tOut) →
        bs.length + 3355 + (1 + tOut) ≤ parsePreKeyX bs.length →
        ∃ g, DetB (spec := spec) w M p oF 539
          (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
            m0 (fp + (dst + 1)) = x ∧ (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + parsePreKeyX bs.length)) ∧
            BlobAt w m0 hbase hp x (BitCodec.encode bs)) g
          (fun c c' => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem) = (q0, fp, hp, x, m0) →
            ParsePreKeyPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase
            (c.data.regs regFp) (c.data.regs regHp) dst bs c.data.mem c.queries c') (parsePreKeyX bs.length) := fun {tOut} hIte htb => by
      obtain ⟨gF, hgF⟩ := det_seq_ex (o := oF) (la := 176) (lb := 363) h12
        (det_seq_ex (o := oF + 176) (la := 1) (lb := 362) hC22 hIte (t := 1 + tOut) le_rfl) (t := parsePreKeyX bs.length) htb
      exact ⟨gF, hgF.mono' (fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
        (fun _ _ ⟨hq0, hfp, hhp, hm, _⟩ hq _ => by rw [hq0, hfp, hhp, hm]; exact hq) le_rfl⟩
    cases hdec : e2eDecodePreKeyMsg bs with
    | some m =>
      obtain ⟨hcore, hslots⟩ := runFrom_pk_decode_some (F := F) rfl hdec m0 hp le_rfl
      obtain ⟨_, _, hin_le, _⟩ := hslots.2.2.2.2.1
      exact finish (ite_true_ex (tB := 38 * m.inner.length + 62226) (.eq xD u2) (parsePreKeyNone dst) (parsePreKeySome dst (oF + 183)) (oF + 177) hbOut0.right
        (parsePreKeySome_det (spec := spec) (M := M) ℓ Pt bs m hdec hbase dst (oF + 183) fp hp x q0 m0 hw (ite_then_blk hbOut0.right) (by omega) hbh hfit hBlob)
        (fun _ _ ⟨hp0, hu2⟩ => by simp [condHolds, hp0.2.2.2.2.2.2.2.2.1, hu2, show sf.core.st = 22 by rw [hcore]])
        (fun _ _ ⟨hp0, _⟩ => by simpa [PkPreEnd, goto] using hp0)
        (hoT := by simp) (hlt := parsePreKeySome_length _ _) (hL := by simp)) (by unfold parsePreKeyX; omega)
    | none =>
      exact finish (ite_false_ex (tB := 7) (.eq xD u2) (parsePreKeyNone dst) (parsePreKeySome dst (oF + 183)) (oF + 177) hbOut0.right
        (fun _ _ h => by simpa [ParsePreKeyPost] using h)
        ⟨_, parsePreKeyNone_det (spec := spec) (M := M) ℓ Pt bs (by change (e2eDecodePreKeyMsg bs).map _ = none; simp [hdec])
          hbase dst (oF + 178) fp hp x bs.length q0 m0 sf hw16 (ite_else_blk hbOut0.right) (by omega) (fits_mono hfit' (by omega))⟩
        (fun _ _ ⟨hp0, hu2⟩ => by simp [condHolds, hp0.2.2.2.2.2.2.2.2.1, hu2, show sf.core.st = 23 from runFrom_pk_decode_none (F := F) rfl hdec m0 hp le_rfl])
        (fun _ _ ⟨hp0, _⟩ => by simpa [PkPreEnd, goto] using hp0)
        (hoE := by omega) (hle := parsePreKeyNone_length _) (hL := by simp)) (by unfold parsePreKeyX; omega)
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 539 _ id (fun _ _ => False)).mono'
      (fun _ ⟨_, _, _, _, _, hP, hB⟩ => hValid ⟨hP, hB⟩) (fun _ _ _ h => h.elim) le_rfl⟩

end Det

/-! ## 4. Wide-field accounting, `GenOK`, and table -/

section Table

set_option linter.unusedSimpArgs false in
private theorem wideSum_parsePreKeySome {N dst oS : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) (ho : oS + 356 ≤ N) :
    wideSum N (parsePreKeySome dst oS) ≤ 124 := by widesum_auto

set_option linter.unusedSimpArgs false in
private theorem wideSum_parsePreKeyFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hd : dst ≤ N) (ho : oF + 539 ≤ N) :
    wideSum N (parsePreKeyFin w dst oF) ≤ 1000 := by widesum_auto [wideSum_pkParse, wideSum_parsePreKeySome]

variable (ℓ : Nat) (Pt : Type)

@[expose] def codeParsePreKey (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => parsePreKeyFin w dst oF)

theorem gen_parsePreKey [BitCodec Pt] {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.parsePreKeyWire))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeParsePreKey w ga la) (la + 539) (opReq ra)
      (fun ρ => Xa ρ + parsePreKeyX (a.eval ρ).length)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.parsePreKeyWire a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeParsePreKey, codeUn, List.length_append, hlA, parsePreKeyFin_length],
    fun ρ => tA ρ + parsePreKeyX (a.eval ρ).length, fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeParsePreKey, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.parsePreKeyWire a) a
    offs dst room oP la 539 tA (fun ρ => parsePreKeyX (a.eval ρ).length) (by omega)
    (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb_base {ι} {spec} _ _ => ?_
  obtain ⟨g, hg⟩ := parsePreKeyFin_det (spec := spec) (w := w) (M := M) (p := p)
    ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by omega) hw (blk_r la hblk (hlA offs (dst + 1) oP))
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ => ⟨⟨hw', hb0, hbh, hfit⟩, hR.2.2⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) le_rfl⟩

@[expose] def parsePreKeyWireOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .parsePreKeyWire where
  code := codeParsePreKey w; len := (· + 539); req := opReq; x v := parsePreKeyX v.length

@[expose] def atomicParsePreKeyTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .parsePreKeyWire => some (parsePreKeyWireOp ℓ Pt w)
  | _ => none

private theorem atomicParsePreKeyTbl_supp (w : Nat) :
    ∀ o io, atomicParsePreKeyTbl ℓ Pt w o = some io → ∃ h : o = .parsePreKeyWire, h ▸ io = parsePreKeyWireOp ℓ Pt w := by
  intro o io h; cases o <;> simp only [atomicParsePreKeyTbl, reduceCtorEq, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩

theorem atomicParsePreKeyTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicParsePreKeyTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicParsePreKeyTbl_supp ℓ Pt w) fun _ _ a ga la ra Xa hA => gen_parsePreKey ℓ Pt hw a ga la ra Xa hA

theorem atomicParsePreKeyTbl_covers_parsePreKeyWire (w : Nat) :
    (atomicParsePreKeyTbl ℓ Pt w).Covers AtomicPureOp.parsePreKeyWire := by simp [InlineTbl.Covers, atomicParsePreKeyTbl]

theorem atomicParsePreKeyTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .parsePreKeyWire v ≤ s .parsePreKeyWire v) :
    TblBnd (atomicParsePreKeyTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 539 N (fun _ => 1000) :=
  singleTbl_bnd (atomicParsePreKeyTbl_supp ℓ Pt w)
    (fun v => by
      have hcost : (atomicPureOps ℓ Pt).cost .parsePreKeyWire = 96 := rfl
      have hio : v.length / 32 + 1 ≤ (atomicPureOps ℓ Pt).ioW .parsePreKeyWire v := by
        show v.length / 32 + 1 ≤ ((v.length + 31) / 32 + 1) + _; omega
      have := hs v; rw [hcost]; unfold parsePreKeyWireOp parsePreKeyX; dsimp only; omega)
    (fun ra => by show max 2 (ra + 1) ≤ ra + 7; omega) (fun _ => le_rfl)
    (fun _ _ _ _ hA => by rw [Nat.add_comm]; exact genW_un hA (fun _ _ _ hd ho => ⟨parsePreKeyFin_length .., wideSum_parsePreKeyFin hN hwN (by omega) ho⟩) le_rfl)

end Table

end Computational.Proofs.WordRAM.Compile.InlineParsePreKey
