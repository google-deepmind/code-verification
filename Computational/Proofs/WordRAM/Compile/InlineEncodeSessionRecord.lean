/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordStageA -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordStageBC -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineScalarOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline `encodeSessionRecord` entry (lane A2-encsr / L1e)

Untrusted. Unconditional macro-free `InlineTbl` entry for `AtomicPureOp.encodeSessionRecord`
(`cost = 24576`, `4171 ≤ 4221` instructions, zero wide bits at `15 ≤ N`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor)
open _root_.ReductionDsl (Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps
  e2eEncodeSessionRecord ghostStIo binStIo)
open CryptoVerification.E2E (ofU8)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp regHp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP smallP_append wideSum_of_smallP GenW genW_un)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_seq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_ofU8)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (det_lift)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (blob_word)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xF)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (wordsFor_le_self)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan (tblSize tblSize_le_ghostStIo)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordStageA (RecordLayout
  rEk rKem rGhost stage0ACode stage0ACode_length sp_stage0A stage0A_detT)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordStageBC (
  stageBCCode sp_stageBC encode_binState_length_le stageBC_detT)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (blk_r singleTbl_OK singleTbl_bnd)

/-! ## 1. Combined finisher, step/heap budget, and `RecordLayout` extraction -/

section Entry

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def encodeSessionRecordFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  stage0ACode w dst oF ++ stageBCCode dst (oF + 1135)

@[simp] theorem encodeSessionRecordFin_length (w dst oF : Nat) : (encodeSessionRecordFin w dst oF).length = 4171 := by
  simp [encodeSessionRecordFin]

@[expose] def encSRExtra (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.encodeSessionRecord).denote) : Nat :=
  30000000 + 1377 * ghostStIo v.2 + 864 * binStIo (e2eEncodeSessionRecord v)

omit [BitCodec Pt] in
private theorem encSRExtra_le_budget (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.encodeSessionRecord).denote) :
    encSRExtra ℓ Pt v ≤
      1377 * (atomicPureOps ℓ Pt).cost AtomicPureOp.encodeSessionRecord +
        1377 * (atomicPureOps ℓ Pt).ioW AtomicPureOp.encodeSessionRecord v := by
  obtain ⟨⟨regIdA, regIdB, bobRemoteRegId, hdr⟩, g⟩ := v
  have hc : (atomicPureOps ℓ Pt).cost AtomicPureOp.encodeSessionRecord = 24576 := rfl
  have hio : ghostStIo g + binStIo (e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g)) ≤
      (atomicPureOps ℓ Pt).ioW AtomicPureOp.encodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g) := by
    simp only [Ops.ioW, Ty.io, atomicSig, AtomicSort.io]; dsimp only [AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval]; omega
  rw [hc]; unfold encSRExtra; dsimp only; omega

@[expose] def codeEncodeSessionRecord (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => encodeSessionRecordFin w dst oF)

theorem extract_recordLayout {w fp hp0 hb0 dst : Nat} {m0 : Nat → Nat}
    (hw : 64 ≤ w) (hdst : fp + (dst + 1) < hb0) (hhb : hb0 ≤ hp0)
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.encodeSessionRecord).denote)
    (hR : Repr w (@sEnc (atomicSig ℓ Pt) _) hb0 hp0 m0
      ((atomicPureOps ℓ Pt).dom AtomicPureOp.encodeSessionRecord) v (m0 (fp + (dst + 1)))) :
    RecordLayout w fp hp0 hb0 dst m0
      v.1.1.toNat v.1.2.1.toNat v.1.2.2.1.toNat v.1.2.2.2.2.2.1.toNat v.1.2.2.2.2.2.2.2.1.toNat
      (v.1.2.2.2.2.2.2.1.map UInt32.toNat) (ofU8 v.1.2.2.2.2.1) (ofU8 v.1.2.2.2.2.2.2.2.2) v.2 := by
  obtain ⟨⟨regIdA, regIdB, bobRemoteRegId, _ik, ek, spk, opk?, pqspk, kem⟩, g⟩ := v
  obtain ⟨-, -, htop, ⟨-, -, hleft, rRegA, -, -, hl1, rRegB, -, -, hl2, rBobR,
    ⟨-, -, hh0, -, -, -, hh1, rEk0, -, -, hh2, rSpk, -, -, hh3, rOpk, -, -, hh4, rPq, rKem0⟩⟩, rGhost0⟩ := hR
  have hw32 : 32 ≤ w := by omega
  obtain ⟨pRegA, vRegA⟩ := blob_word (L := 32) (bv := regIdA) (by decide) hw32 rfl rRegA
  obtain ⟨pRegB, vRegB⟩ := blob_word (L := 32) (bv := regIdB) (by decide) hw32 rfl rRegB
  obtain ⟨pBobR, vBobR⟩ := blob_word (L := 32) (bv := bobRemoteRegId) (by decide) hw32 rfl rBobR
  obtain ⟨pSpk, vSpk⟩ := blob_word (L := 32) (bv := spk.toBitVec) (by decide) hw32 rfl rSpk
  obtain ⟨pPq, vPq⟩ := blob_word (L := 32) (bv := pqspk.toBitVec) (by decide) hw32 rfl rPq
  obtain ⟨-, fEk, bEk⟩ := rEk0; have heEk : (@sEnc (atomicSig ℓ Pt) _ (.pbytes 32) ek) = BitCodec.encode (ofU8 ek) := (encode_ofU8 _).symm
  rw [heEk] at fEk bEk; rw [enc_len] at fEk
  obtain ⟨-, fKem, bKem⟩ := rKem0; have heKem : (@sEnc (atomicSig ℓ Pt) _ (.pbytes 1568) kem) = BitCodec.encode (ofU8 kem) := (encode_ofU8 _).symm
  rw [heKem] at fKem bKem; rw [enc_len] at fKem
  obtain ⟨-, fGhost, bGhost⟩ := rGhost0
  refine ⟨hdst, hhb, htop, hleft, hl1, hl2, hh0, hh1, hh2, hh3, hh4,
    pRegA, vRegA, pRegB, vRegB, pBobR, vBobR, pSpk, vSpk, pPq, vPq, ?_, ?_, bEk, fEk, bKem, fKem, bGhost, fGhost⟩
  · intro hNone; cases hOpt : opk? with
    | none => rw [hOpt] at rOpk; exact rOpk
    | some _ => simp [hOpt] at hNone
  · intro u hSome; cases hOpt : opk? with
    | none => simp [hOpt] at hSome
    | some id =>
      simp only [hOpt, Option.map_some, Option.some.injEq] at hSome; subst hSome; rw [hOpt] at rOpk
      obtain ⟨hc0, -, hc1, rId⟩ := rOpk; obtain ⟨pId, vId⟩ := blob_word (L := 32) (bv := id.toBitVec) (by decide) hw32 rfl rId
      exact ⟨hc0, hc1, pId, vId⟩

/-- Unified touched-deterministic specification for `encodeSessionRecordFin w dst oF` (`4171` instructions). -/
theorem encodeSessionRecordFin_detT {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.encodeSessionRecord).denote)
    (hb0 dst room oF fp hp0 f0 q0 : Nat) (m0 : Nat → Nat)
    (hroom : 2 ≤ room) (hw : 64 ≤ w) (hblkF : BlockAt p oF (encodeSessionRecordFin w dst oF))
    (hdr : fp + dst + room ≤ hb0) (hbh : hb0 ≤ hp0) (hfit : Fits w (hp0 + encSRExtra ℓ Pt v))
    (hR : Repr w (@sEnc (atomicSig ℓ Pt) _) hb0 hp0 m0
      ((atomicPureOps ℓ Pt).dom AtomicPureOp.encodeSessionRecord) v (m0 (fp + (dst + 1)))) :
    ∃ gF, DetB (spec := spec) w M p oF 4171
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp0 ∧ c.data.mem = m0 ∧ c.data.regs xF = f0) gF
      (fun c c' => (c'.queries = c.queries ∧ FinPost w (@sEnc (atomicSig ℓ Pt) _) ((atomicPureOps ℓ Pt).cod .encodeSessionRecord) hb0 dst
        (encSRExtra ℓ Pt v) (e2eEncodeSessionRecord v) c c') ∧ TouchedBelow (hp0 + encSRExtra ℓ Pt v) c c')
      (encSRExtra ℓ Pt v) := by
  have hw0 : 0 < w := by omega
  set B0 := hp0 + encSRExtra ℓ Pt v
  have hL := extract_recordLayout ℓ Pt hw (by omega) hbh v hR
  have hfit' : Fits w (hp0 + (30000000 + 1377 * ghostStIo v.2 + 864 * binStIo (e2eEncodeSessionRecord v))) := hfit
  have hB0_eq : B0 = hp0 + (30000000 + 1377 * ghostStIo v.2 + 864 * binStIo (e2eEncodeSessionRecord v)) := rfl
  have htbl_le := tblSize_le_ghostStIo v.2; have hbs0 := encode_binState_length_le (e2eEncodeSessionRecord v)
  have hv_len : (BitCodec.encode (e2eEncodeSessionRecord ((v.1.1, (v.1.2.1, (v.1.2.2.1, v.1.2.2.2))), v.2))).length =
      (BitCodec.encode (e2eEncodeSessionRecord v)).length := rfl
  have hv_io : binStIo (e2eEncodeSessionRecord ((v.1.1, (v.1.2.1, (v.1.2.2.1, v.1.2.2.2))), v.2)) =
      binStIo (e2eEncodeSessionRecord v) := rfl
  have hv_wf : wordsFor w (BitCodec.encode (e2eEncodeSessionRecord ((v.1.1, (v.1.2.1, (v.1.2.2.1, v.1.2.2.2))), v.2))).length =
      wordsFor w (BitCodec.encode (e2eEncodeSessionRecord v)).length := rfl
  obtain ⟨g0A, hg0A⟩ := stage0A_detT (spec := spec) (w := w) (M := M) (p := p) dst oF B0 hblkF.left
    fp hp0 hb0 f0 q0 m0 v.1.1.toNat v.1.2.1.toNat v.1.2.2.1.toNat v.1.2.2.2.2.2.1.toNat v.1.2.2.2.2.2.2.2.1.toNat
    (v.1.2.2.2.2.2.2.1.map UInt32.toNat) (ofU8 v.1.2.2.2.2.1) (ofU8 v.1.2.2.2.2.2.2.2.2) v.2 hw
    (fits_mono hfit' (by omega)) hL (fits_mono hfit' (by omega)) (by omega)
  obtain ⟨gBC, hgBC⟩ := stageBC_detT (spec := spec) (w := w) (M := M) (p := p) (ℓ := ℓ) (Pt := Pt)
    dst (oF + 1135) B0 (blk_r 1135 hblkF (stage0ACode_length w dst oF)) fp hp0 hb0 q0
    (rGhost m0 fp dst) (rEk m0 fp dst) (rKem m0 fp dst) m0 v.1.1 v.1.2.1 v.1.2.2.1 v.1.2.2.2 v.2
    hw (by omega) hbh hL.bEk hL.fEk hL.bKem hL.fKem hL.bGhost hL.fGhost
    (fits_mono hfit' (by omega)) (fits_mono hfit' (by rw [hv_len]; omega)) (by omega) (by rw [hv_len]; omega)
  have hSeq := DetB.len_eq (len' := 4171) (det_seq hg0A hgBC fun _ _ _ h => h.1) rfl
  refine ⟨_, hSeq.mono' (fun _ h => h) (fun c c' ⟨hq, hfp, hhp, hm, _⟩ ⟨⟨_, ht1⟩, ⟨hq', hFp', hHp', hmem', hpos', hfbs', hblob', hdst'⟩, ht2⟩ => ?_)
    (by unfold encSRExtra; omega)⟩
  have hWl := wordsFor_le_self (w := w) (L := (BitCodec.encode (e2eEncodeSessionRecord v)).length) hw0
  refine ⟨⟨by rw [hq', hq], by rw [hFp', hfp], by rw [hHp', hhp]; omega,
    by rw [hHp', hhp, hv_wf]; unfold encSRExtra; omega,
    fun x hx hne => by rw [hm]; rw [hhp] at hx; rw [hfp] at hne; exact hmem' x hx hne,
    by rw [hfp, hdst']; exact ⟨hpos', hfbs', hblob'⟩⟩, ht1.trans ht2⟩

private theorem gen_encodeSessionRecord {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))}
    (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.encodeSessionRecord))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeEncodeSessionRecord w ga la) (la + 4171) (opReq ra)
      (fun ρ => Xa ρ + encSRExtra ℓ Pt (a.eval ρ))
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.encodeSessionRecord a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeEncodeSessionRecord, codeUn, List.length_append, hlA, encodeSessionRecordFin_length],
    fun ρ => tA ρ + encSRExtra ℓ Pt (a.eval ρ), fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeEncodeSessionRecord, codeUn] at hblk
  have hblkF := blk_r la hblk (hlA offs (dst + 1) oP)
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.encodeSessionRecord a) a
    offs dst room oP la 4171 tA (fun ρ => encSRExtra ℓ Pt (a.eval ρ))
    (by omega) (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb {ι} {spec} _ _ => ?_
  refine det_lift _ _ fun q0 fp hp0 m0 f0 ⟨_, ⟨_, hfp0, hhp0, hm0, _⟩, ⟨_, _, _, hdr, hbh, hfit, _⟩, _, hR⟩ => ?_
  simp only [hfp0, hhp0, hm0] at hdr hbh hfit hR
  obtain ⟨gF, hgF⟩ := encodeSessionRecordFin_detT (spec := spec) (w := w) (M := M) (p := p) ℓ Pt (a.eval ρ)
    hb dst room (oP + la) fp hp0 f0 q0 m0 (by omega) hw hblkF hdr hbh hfit hR
  exact ⟨gF, hgF.mono' (fun _ h => h) (fun _ _ _ h => h.1) le_rfl⟩

end Entry

/-! ## 2. Zero-wide-bit accounting & Table -/

section Table

theorem genW_encodeSessionRecord {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeEncodeSessionRecord w ga la) (la + 4171) (opReq ra) (La + 0) :=
  genW_un (rf := 2) hA (fun _ dst oF hd ho => ⟨encodeSessionRecordFin_length w dst oF,
    Nat.le_of_eq (wideSum_of_smallP hN (smallP_append.mpr ⟨sp_stage0A hN hwN (by omega) (by omega), sp_stageBC hN (by omega) (by omega)⟩))⟩) le_rfl

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def encodeSessionRecordOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .encodeSessionRecord where
  code := codeEncodeSessionRecord w; len := fun la => la + 4171; req := opReq; x := encSRExtra ℓ Pt

theorem encodeSessionRecordOp_OK (w B : Nat) (hw : 64 ≤ w) :
    (encodeSessionRecordOp ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  fun _ _ a ga la ra Xa hA => gen_encodeSessionRecord ℓ Pt hw a ga la ra Xa hA

@[expose] def atomicEncodeSessionRecordTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .encodeSessionRecord => some (encodeSessionRecordOp ℓ Pt w)
  | _ => none

omit [BitCodec Pt] in
private theorem atomicEncodeSessionRecordTbl_supp (w : Nat) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicEncodeSessionRecordTbl ℓ Pt w o = some io) :
    ∃ heq : o = .encodeSessionRecord, heq ▸ io = encodeSessionRecordOp ℓ Pt w := by
  cases o with
  | encodeSessionRecord => cases h; exact ⟨rfl, rfl⟩
  | _ => cases h

theorem atomicEncodeSessionRecordTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (atomicEncodeSessionRecordTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicEncodeSessionRecordTbl_supp ℓ Pt w) (encodeSessionRecordOp_OK ℓ Pt w B hw)

omit [BitCodec Pt] in
theorem atomicEncodeSessionRecordTbl_covers_encodeSessionRecord (w : Nat) :
    (atomicEncodeSessionRecordTbl ℓ Pt w).Covers AtomicPureOp.encodeSessionRecord :=
  Option.some_ne_none _

omit [BitCodec Pt] in
theorem atomicEncodeSessionRecordTbl_bnd0 (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .encodeSessionRecord v ≤ s .encodeSessionRecord v) :
    TblBnd (atomicEncodeSessionRecordTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 4221 N (fun _ => 0) :=
  singleTbl_bnd (atomicEncodeSessionRecordTbl_supp ℓ Pt w)
    (fun v => by
      have := encSRExtra_le_budget ℓ Pt v; have := hs v
      show encSRExtra ℓ Pt v ≤ 1377 * (atomicPureOps ℓ Pt).cost .encodeSessionRecord + 1377 * s .encodeSessionRecord v; omega)
    (fun ra => by show max 2 (ra + 1) ≤ ra + 7; omega) (fun la => by show la + 4171 ≤ la + 4221; omega)
    (fun ga la ra La hA => genW_mono_L (genW_encodeSessionRecord hN hwN ga la ra La hA) (by omega))

omit [BitCodec Pt] in
theorem atomicEncodeSessionRecordTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .encodeSessionRecord v ≤ s .encodeSessionRecord v) :
    TblBnd (atomicEncodeSessionRecordTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 4221 N (fun _ => 88) :=
  (atomicEncodeSessionRecordTbl_bnd0 ℓ Pt w hN hwN s hs).mono (fun _ _ => le_rfl) le_rfl le_rfl (fun _ => Nat.zero_le _)

end Table

end Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord
