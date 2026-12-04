/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SignalMsgOut  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Macro-free `.signalMsgParse` & `.isValidSignalWire` entries (`InlineSignalMsgParse`, lane L1b)

Untrusted. Standalone macro-free Word-RAM inline entries at `64 ≤ w`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps
  B U8 U32 PK signalHdrT signalParsedT)
open _root_.CryptoGames.LibsignalSession (SignalMessage)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries exec_queries)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (u2)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len)
open Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse (det_seq_ex)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse (tryFrom_subslice_bounds
  smParseBlock smParseBlock_length sp_smParseBlock SmParsePost smParseBlock_det)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgOut (rAcc smOutBound smOutVal
  smOut smOut_length sp_smOut smOut_none_det smOut_some_det)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (det_straight_both)

/-! ## 1. Finisher code, static sizes, and extra-time bounds -/

@[expose] def isValidSignalWireStore (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u2 dst, .bin .add u2 regFp u2, .store u2 rAcc]

@[expose] def isValidSignalWireFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  smParseBlock w dst oF ++ isValidSignalWireStore dst

@[expose] def signalMsgParseFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  smParseBlock w dst oF ++ smOut w dst (oF + 543)

@[simp] private theorem isValidSignalWireFin_length (w dst oF : Nat) :
    (isValidSignalWireFin w dst oF).length = 546 := by simp [isValidSignalWireFin, isValidSignalWireStore]

@[simp] private theorem signalMsgParseFin_length (w dst oF : Nat) :
    (signalMsgParseFin w dst oF).length = 922 := by simp [signalMsgParseFin]

@[expose] def isValidSignalWireX (body : List (BitVec 8)) : Nat := 43 * body.length + 1000

@[expose] def signalMsgParseX (body : List (BitVec 8)) : Nat :=
  match SignalMessage.tryFrom protoSignalCodec body with
  | .ok m =>
    43 * body.length +
      smOutBound m.ciphertext.length m.pqRatchet.length
        (if m.addresses.isSome then 1 else 0)
        (match m.addresses with | some a => a.length | none => 0) + 1000
  | .error _ => 43 * body.length + 1000

private theorem finW_isValidSignalWire {N w : Nat} (hw : 64 ≤ w) (hwN : w ≤ N) :
    FinW N (fun _ dst oF => isValidSignalWireFin w dst oF) 546 2 0 :=
  fun _ dst oF hd ho => ⟨isValidSignalWireFin_length ..,
    Nat.le_of_eq (wideSum_of_smallP (by omega) (smallP_append.mpr
      ⟨sp_smParseBlock (by omega) hwN (by omega) (by omega),
       by simp only [isValidSignalWireStore, SmallP, SmallF, and_true]; omega⟩))⟩

private theorem finW_signalMsgParse {N w : Nat} (hw : 64 ≤ w) (hwN : w ≤ N) :
    FinW N (fun _ dst oF => signalMsgParseFin w dst oF) 922 2 0 :=
  fun _ dst oF hd ho => ⟨signalMsgParseFin_length ..,
    Nat.le_of_eq (wideSum_of_smallP (by omega) (smallP_append.mpr
      ⟨sp_smParseBlock (by omega) hwN (by omega) (by omega), sp_smOut (by omega) hwN (by omega) (by omega)⟩))⟩

/-! ## 2. Deterministic execution proofs -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

set_option linter.unusedSimpArgs false in
private theorem isValidSignalWireStore_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (body : List (BitVec 8)) (dst oS hb0 fp hp x q0 : Nat) (m0 : Nat → Nat)
    (hb : BlockAt p oS (isValidSignalWireStore dst)) (hdst : fp + dst < hp) (hfh : Fits w hp) :
    DetB (spec := spec) w M p oS 3 (SmParsePost w fp hp x q0 m0 body) (execs (isValidSignalWireStore dst))
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ hp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ hp + isValidSignalWireX body ∧ (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp) c'.data.mem .bool
          ((atomicPureOps ℓ Pt).eval .isValidSignalWire body) (c'.data.mem (fp + dst))) 3 :=
  det_straight_both (isValidSignalWireStore dst) oS hb fun c ⟨hq, hfp, hhp, _, _, hlow, hpost⟩ => by
    refine ⟨by exec_simp [isValidSignalWireStore, hfp]; det_fits, ?_⟩
    have hmem_dst : (execs (isValidSignalWireStore dst) c).data.mem (fp + dst) = c.data.regs rAcc := by
      exec_simp [rAcc, isValidSignalWireStore, hfp]
    refine ⟨by exec_simp [isValidSignalWireStore, hq],
      by exec_simp [isValidSignalWireStore, hfp],
      by exec_simp [isValidSignalWireStore, hhp, le_refl],
      by exec_simp [isValidSignalWireStore, hhp]; omega,
      fun a ha hne => by exec_simp [isValidSignalWireStore, hfp]; rw [ite_eq_right hne]; exact hlow a ha, ?_⟩
    show (execs (isValidSignalWireStore dst) c).data.mem (fp + dst) = if (SignalMessage.tryFrom protoSignalCodec body).isOk then 1 else 0
    rw [hmem_dst]; rcases htry : SignalMessage.tryFrom protoSignalCodec body with err | m
    · rw [htry] at hpost; exact hpost
    · rw [htry] at hpost; exact hpost.2.1

private theorem isValidSignalWireFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (body : List (BitVec 8)) (hb_base dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (isValidSignalWireFin w dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 546
      (fun c => (c.data.regs regFp + dst + room ≤ hb_base ∧ 0 < hb_base ∧ hb_base ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + isValidSignalWireX body)) ∧
        BlobAt w c.data.mem hb_base (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode body)) g
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = c.data.regs regFp ∧ c.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c.data.regs regHp + isValidSignalWireX body ∧
        (∀ a, a < c.data.regs regHp → a ≠ c.data.regs regFp + dst → c'.data.mem a = c.data.mem a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb_base (c'.data.regs regHp) c'.data.mem .bool
          ((atomicPureOps ℓ Pt).eval .isValidSignalWire body) (c'.data.mem (c.data.regs regFp + dst))) (isValidSignalWireX body) := by
  have hbS : BlockAt p (oF + 543) (isValidSignalWireStore dst) := by simpa only [smParseBlock_length] using hblk.right
  refine det_param _ (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem))
    (fun ⟨q0, fp, hp, x, m0⟩ c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
      m0 (fp + (dst + 1)) = x ∧ (fp + dst + room ≤ hb_base ∧ 0 < hb_base ∧ hb_base ≤ hp ∧ Fits w (hp + isValidSignalWireX body)) ∧
      BlobAt w m0 hb_base hp x (BitCodec.encode body))
    _ (fun _ ⟨hP, hB⟩ => ⟨rfl, rfl, rfl, rfl, rfl, hP, hB⟩) fun ⟨q0, fp, hp, x, m0⟩ => ?_
  by_cases hV : (fp + dst + room ≤ hb_base ∧ 0 < hb_base ∧ hb_base ≤ hp ∧ Fits w (hp + isValidSignalWireX body)) ∧
      BlobAt w m0 hb_base hp x (BitCodec.encode body)
  · obtain ⟨⟨hdr, _, hbh, hfit⟩, hBlob⟩ := hV
    obtain ⟨gP, hP0⟩ := smParseBlock_det (spec := spec) (M := M) (fp := fp) (q0 := q0) dst oF hblk.left hw (by omega) hBlob
      (fits_mono hfit (by unfold isValidSignalWireX; omega))
    have dP : ∃ g, DetB (spec := spec) w M p oF 543
        (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x) g
        (fun _ c1 => SmParsePost w fp hp x q0 m0 body c1) (43 * body.length + 600) :=
      ⟨gP, hP0.mono' (fun _ ⟨hq, hfp, hhp, hm, hx⟩ => ⟨hq, hfp, hhp, by rw [hm, show fp + dst + 1 = fp + (dst + 1) by omega, hx], fun _ _ => by rw [hm]⟩) (fun _ _ _ h => h) le_rfl⟩
    obtain ⟨gAll, hgAll⟩ := det_seq_ex (o := oF) (la := 543) (lb := 3) dP
      ⟨_, isValidSignalWireStore_det (spec := spec) (M := M) ℓ Pt body dst (oF + 543) hb_base fp hp x q0 m0 hbS (by omega) (fits_mono hfit (by omega))⟩
      (t := isValidSignalWireX body) (by unfold isValidSignalWireX; omega)
    exact ⟨gAll, hgAll.mono' (fun _ ⟨hq, hfp, hhp, hm, hx, _, _⟩ => ⟨hq, hfp, hhp, hm, hx⟩)
      (fun _ _ ⟨hq, hfp, hhp, hm, _, _, _⟩ hpost _ => by rw [hq, hfp, hhp, hm]; exact hpost) le_rfl⟩
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 546 _ id (fun _ _ => False)).mono'
      (fun _ ⟨_, _, _, _, _, hP, hB⟩ => hV ⟨hP, hB⟩) (fun _ _ _ h => h.elim) le_rfl⟩

private theorem smOut_ok_bridge (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (body : List (BitVec 8)) (m : SignalMessage) (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (dst oOut hb_base fp hp x q0 : Nat) (m0 : Nat → Nat) (hw : 64 ≤ w)
    (hbOut : BlockAt p oOut (smOut w dst oOut)) (hdst : fp + dst < hb_base) (hbh : hb_base ≤ hp)
    (hBlob : BlobAt w m0 hb_base hp x (BitCodec.encode body)) (hfBody : Fits w (9 * body.length + 1))
    (hfit : Fits w (hp + signalMsgParseX body)) :
    ∃ g, DetB (spec := spec) w M p oOut 379 (SmParsePost w fp hp x q0 m0 body) g
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ hp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ hp + signalMsgParseX body ∧ (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb_base (c'.data.regs regHp) c'.data.mem (.opt signalParsedT)
          ((atomicPureOps ℓ Pt).eval .signalMsgParse body) (c'.data.mem (fp + dst)))
      (smOutBound m.ciphertext.length m.pqRatchet.length
        (if m.addresses.isSome then 1 else 0) (match m.addresses with | some a => a.length | none => 0)) := by
  refine det_param _ (fun c => (c.data.mem (hp + 109), c.data.mem (hp + 118), c.data.mem (hp + 119),
      c.data.mem (hp + 121), c.data.mem (hp + 122), c.data.mem (hp + 123), c.data.mem (hp + 124), c.data.mem (hp + 125)))
    (fun ⟨rkPos, ctPos, ctLen, pqPos, pqLen, addrOk, addrPos, addrLen⟩ c =>
      SmParsePost w fp hp x q0 m0 body c ∧ c.data.mem (hp + 109) = rkPos ∧
      c.data.mem (hp + 118) = ctPos ∧ c.data.mem (hp + 119) = ctLen ∧
      c.data.mem (hp + 121) = pqPos ∧ c.data.mem (hp + 122) = pqLen ∧
      c.data.mem (hp + 123) = addrOk ∧ c.data.mem (hp + 124) = addrPos ∧ c.data.mem (hp + 125) = addrLen)
    _ (fun _ h => ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun ⟨rkPos, ctPos, ctLen, pqPos, pqLen, addrOk, addrPos, addrLen⟩ => ?_
  let ValidSlots : Prop :=
    rkPos + 33 ≤ body.length ∧ (∃ hrk32 : ((body.drop (rkPos + 1)).take 32).length = 32,
      m.senderRatchetKey = ⟨(⟨(body.drop (rkPos + 1)).take 32, hrk32⟩ : List.Vector (BitVec 8) 32)⟩) ∧
    ctPos + ctLen ≤ body.length ∧ m.ciphertext = (body.drop ctPos).take ctLen ∧
    pqPos + pqLen ≤ body.length ∧ m.pqRatchet = (body.drop pqPos).take pqLen ∧
    addrOk ≤ 1 ∧ addrPos + addrLen ≤ body.length ∧
    m.addresses = if addrOk = 1 then some ((body.drop addrPos).take addrLen) else none
  by_cases hVS : ValidSlots
  · obtain ⟨hrk, ⟨hrk32, hm_pk⟩, hct, hm_ct, hpq, hm_pq, had_ok, had_le, hm_ad⟩ := hVS
    have haddrOk : addrOk = 0 ∨ addrOk = 1 := by omega
    have hbnd_eq : smOutBound m.ciphertext.length m.pqRatchet.length (if m.addresses.isSome then 1 else 0)
        (match m.addresses with | some a => a.length | none => 0) = smOutBound ctLen pqLen addrOk addrLen := by
      rw [show m.ciphertext.length = ctLen by rw [hm_ct, List.length_take, List.length_drop]; omega,
        show m.pqRatchet.length = pqLen by rw [hm_pq, List.length_take, List.length_drop]; omega, hm_ad]
      rcases haddrOk with rfl | rfl
      · simp [smOutBound]
      · simp only [↓reduceIte, Option.isSome_some, List.length_take, List.length_drop, smOutBound]; omega
    have heval_eq : (atomicPureOps ℓ Pt).eval .signalMsgParse body =
        some (smOutVal ℓ Pt body m.messageVersion m.counter m.previousCounter rkPos hrk ctPos ctLen pqPos pqLen addrOk addrPos addrLen) := by
      change _root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .signalMsgParse body = _
      simp only [_root_.ReductionDsl.AtomicPureOp.eval, htry, smOutVal]
      have hpk_eq : m.senderRatchetKey = ⟨⟨(body.drop (rkPos + 1)).take 32, by rw [List.length_take, List.length_drop]; omega⟩⟩ := by rw [hm_pk]
      rw [hpk_eq, hm_ct, hm_pq, hm_ad]
    have hle_X : smOutBound ctLen pqLen addrOk addrLen ≤ signalMsgParseX body := by simp only [signalMsgParseX, htry, hbnd_eq]; omega
    obtain ⟨gOut, hgOut⟩ := smOut_some_det (spec := spec) (M := M) ℓ Pt body m.messageVersion m.counter m.previousCounter
      rkPos ctPos ctLen pqPos pqLen addrOk addrPos addrLen hrk hct hpq haddrOk (fun _ => had_le)
      dst oOut hb_base fp hp x q0 m0 hw hbOut hdst hbh hBlob hfBody (fits_mono hfit (by omega))
    exact ⟨gOut, hgOut.mono'
      (fun _ ⟨⟨hq, hfp, hhp, _, _, hlow, hpost⟩, h109, h118, h119, h121, h122, h123, h124, h125⟩ => by
        rw [htry] at hpost; obtain ⟨_, hrA, h101, _, h103, h105, _, _, _, _, _, _, h126⟩ := hpost
        exact ⟨hq, hfp, hhp, hrA, hlow, h101, h103, h105, h109, h118, h119, h121, h122, h123, h124, h125, h126⟩)
      (fun _ _ _ ⟨hq', hfp', hhp1, hhp2, hmem', hR⟩ _ => by rw [heval_eq]; exact ⟨hq', hfp', hhp1, le_trans hhp2 (by omega), hmem', hR⟩)
      (by rw [hbnd_eq])⟩
  · refine ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oOut 379 _ id (fun _ _ => False)).mono'
      (fun _ ⟨⟨_, _, _, _, _, _, hpost⟩, h109, h118, h119, h121, h122, h123, h124, h125⟩ => ?_) (fun _ _ _ h => h.elim) le_rfl⟩
    rw [htry] at hpost
    obtain ⟨_, _, _, _, _, _, _, ⟨_, _, hrk109, _, _, _, hrk', hrk32, hm_pk⟩, _,
      ⟨_, _, hct118, hct119, _, hct', hm_ct⟩, ⟨_, _, hpq121, hpq122, _, hpq', hm_pq⟩,
      ⟨_, _, _, had123, had124, had125, had_ok, _, had_le, hm_ad⟩, _⟩ := hpost
    rcases h109.symm.trans hrk109 with rfl; rcases h118.symm.trans hct118 with rfl; rcases h119.symm.trans hct119 with rfl
    rcases h121.symm.trans hpq121 with rfl; rcases h122.symm.trans hpq122 with rfl; rcases h123.symm.trans had123 with rfl
    rcases h124.symm.trans had124 with rfl; rcases h125.symm.trans had125 with rfl
    exact hVS ⟨hrk', ⟨hrk32, hm_pk⟩, hct', hm_ct, hpq', hm_pq, had_ok, had_le, hm_ad⟩

private theorem signalMsgParseFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (body : List (BitVec 8)) (hb_base dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (signalMsgParseFin w dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 922
      (fun c => (c.data.regs regFp + dst + room ≤ hb_base ∧ 0 < hb_base ∧ hb_base ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + signalMsgParseX body)) ∧ Fits w (9 * body.length + 1) ∧
        BlobAt w c.data.mem hb_base (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode body)) g
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = c.data.regs regFp ∧ c.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c.data.regs regHp + signalMsgParseX body ∧
        (∀ a, a < c.data.regs regHp → a ≠ c.data.regs regFp + dst → c'.data.mem a = c.data.mem a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb_base (c'.data.regs regHp) c'.data.mem (.opt signalParsedT)
          ((atomicPureOps ℓ Pt).eval .signalMsgParse body) (c'.data.mem (c.data.regs regFp + dst))) (signalMsgParseX body) := by
  have hbOut : BlockAt p (oF + 543) (smOut w dst (oF + 543)) := by simpa only [smParseBlock_length] using hblk.right
  refine det_param _ (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem))
    (fun ⟨q0, fp, hp, x, m0⟩ c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
      m0 (fp + (dst + 1)) = x ∧ (fp + dst + room ≤ hb_base ∧ 0 < hb_base ∧ hb_base ≤ hp ∧ Fits w (hp + signalMsgParseX body)) ∧
      Fits w (9 * body.length + 1) ∧ BlobAt w m0 hb_base hp x (BitCodec.encode body))
    _ (fun _ ⟨hP, hfB, hB⟩ => ⟨rfl, rfl, rfl, rfl, rfl, hP, hfB, hB⟩) fun ⟨q0, fp, hp, x, m0⟩ => ?_
  by_cases hV : (fp + dst + room ≤ hb_base ∧ 0 < hb_base ∧ hb_base ≤ hp ∧ Fits w (hp + signalMsgParseX body)) ∧
      Fits w (9 * body.length + 1) ∧ BlobAt w m0 hb_base hp x (BitCodec.encode body)
  · obtain ⟨⟨hdr, _, hbh, hfit⟩, hfBody, hBlob⟩ := hV
    obtain ⟨gP, hP0⟩ := smParseBlock_det (spec := spec) (M := M) (fp := fp) (q0 := q0) dst oF hblk.left hw (by omega) hBlob
      (fits_mono hfit (by unfold signalMsgParseX; cases SignalMessage.tryFrom protoSignalCodec body <;> dsimp only <;> omega))
    have dP : ∃ g, DetB (spec := spec) w M p oF 543
        (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x) g
        (fun _ c1 => SmParsePost w fp hp x q0 m0 body c1) (43 * body.length + 600) :=
      ⟨gP, hP0.mono' (fun _ ⟨hq, hfp, hhp, hm, hx⟩ => ⟨hq, hfp, hhp, by rw [hm, show fp + dst + 1 = fp + (dst + 1) by omega, hx], fun _ _ => by rw [hm]⟩) (fun _ _ _ h => h) le_rfl⟩
    rcases htry : SignalMessage.tryFrom protoSignalCodec body with err | m
    · obtain ⟨gN, hN0⟩ := smOut_none_det (spec := spec) (M := M) ℓ Pt dst (oF + 543) hb_base fp hp q0 m0 (by omega) hbOut (by omega) (fits_mono hfit (by omega))
      have heval_err : (atomicPureOps ℓ Pt).eval .signalMsgParse body = none := by
        change (match SignalMessage.tryFrom protoSignalCodec body with | .ok m => _ | .error _ => none) = none; rw [htry]
      have dN : ∃ g, DetB (spec := spec) w M p (oF + 543) 379 (SmParsePost w fp hp x q0 m0 body) g
          (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ hp ≤ c'.data.regs regHp ∧
            c'.data.regs regHp ≤ hp + signalMsgParseX body ∧ (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
            Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb_base (c'.data.regs regHp) c'.data.mem (.opt signalParsedT)
              ((atomicPureOps ℓ Pt).eval .signalMsgParse body) (c'.data.mem (fp + dst))) 7 :=
        ⟨gN, hN0.mono' (fun _ ⟨hq, hfp, hhp, _, _, hlow, hpost⟩ => ⟨hq, hfp, hhp, by rwa [htry] at hpost, hlow⟩)
          (fun _ _ _ ⟨hq', hfp', hhp', hmem', hR⟩ => by rw [heval_err]; exact ⟨hq', hfp', by rw [hhp'], by rw [hhp']; omega, hmem', hR⟩) le_rfl⟩
      obtain ⟨gAll, hgAll⟩ := det_seq_ex (o := oF) (la := 543) (lb := 379) dP dN
        (t := signalMsgParseX body) (by simp [signalMsgParseX, htry])
      exact ⟨gAll, hgAll.mono' (fun _ ⟨hq, hfp, hhp, hm, hx, _, _, _⟩ => ⟨hq, hfp, hhp, hm, hx⟩)
        (fun _ _ ⟨hq, hfp, hhp, hm, _, _, _, _⟩ hpost _ => by rw [hq, hfp, hhp, hm]; exact hpost) le_rfl⟩
    · obtain ⟨gAll, hgAll⟩ := det_seq_ex (o := oF) (la := 543) (lb := 379) dP
        (smOut_ok_bridge (spec := spec) (M := M) ℓ Pt body m htry dst (oF + 543) hb_base fp hp x q0 m0 hw hbOut (by omega) hbh hBlob hfBody hfit)
        (t := signalMsgParseX body) (by simp [signalMsgParseX, htry]; omega)
      exact ⟨gAll, hgAll.mono' (fun _ ⟨hq, hfp, hhp, hm, hx, _, _, _⟩ => ⟨hq, hfp, hhp, hm, hx⟩)
        (fun _ _ ⟨hq, hfp, hhp, hm, _, _, _, _⟩ hpost _ => by rw [hq, hfp, hhp, hm]; exact hpost) le_rfl⟩
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 922 _ id (fun _ _ => False)).mono'
      (fun _ ⟨_, _, _, _, _, hP, hfB, hB⟩ => hV ⟨hP, hfB, hB⟩) (fun _ _ _ h => h.elim) le_rfl⟩

end Det

/-! ## 3. `GenOK`, inline table, and `TblBnd` -/

section Table

variable (ℓ : Nat) (Pt : Type)

@[expose] def codeIsValidSignalWire (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => isValidSignalWireFin w dst oF)

@[expose] def codeSignalMsgParse (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => signalMsgParseFin w dst oF)

theorem gen_isValidSignalWire [BitCodec Pt] {w B : Nat} {M : RAMMacros}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.isValidSignalWire))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeIsValidSignalWire w ga la) (la + 546) (opReq ra)
      (fun ρ => Xa ρ + isValidSignalWireX (a.eval ρ))
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.isValidSignalWire a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeIsValidSignalWire, codeUn, List.length_append, hlA, isValidSignalWireFin_length],
    fun ρ => tA ρ + isValidSignalWireX (a.eval ρ), fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeIsValidSignalWire, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.isValidSignalWire a) a offs dst room oP la 546
    tA (fun ρ => isValidSignalWireX (a.eval ρ)) (by omega)
    (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb_base {ι} {spec} _ _ => ?_
  obtain ⟨g, hg⟩ := isValidSignalWireFin_det (spec := spec) (w := w) (M := M) (p := p) ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by omega) hw
    ((congrArg (fun k => BlockAt p (oP + k) _) (hlA offs (dst + 1) oP)).mp hblk.right)
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ => ⟨⟨hw', hb0, hbh, hfit⟩, hR.2.2⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) le_rfl⟩

theorem gen_signalMsgParse [BitCodec Pt] {w B : Nat} {M : RAMMacros}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.signalMsgParse))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeSignalMsgParse w ga la) (la + 922) (opReq ra)
      (fun ρ => Xa ρ + signalMsgParseX (a.eval ρ))
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.signalMsgParse a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeSignalMsgParse, codeUn, List.length_append, hlA, signalMsgParseFin_length],
    fun ρ => tA ρ + signalMsgParseX (a.eval ρ), fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeSignalMsgParse, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.signalMsgParse a) a offs dst room oP la 922
    tA (fun ρ => signalMsgParseX (a.eval ρ)) (by omega)
    (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb_base {ι} {spec} _ _ => ?_
  obtain ⟨g, hg⟩ := signalMsgParseFin_det (spec := spec) (w := w) (M := M) (p := p) ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by omega) hw
    ((congrArg (fun k => BlockAt p (oP + k) _) (hlA offs (dst + 1) oP)).mp hblk.right)
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ =>
      ⟨⟨hw', hb0, hbh, hfit⟩, by have hf : Fits w (BitCodec.encode (a.eval ρ)).length := hR.2.1; rwa [enc_len] at hf, hR.2.2⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) le_rfl⟩

@[expose] def isValidSignalWireOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .isValidSignalWire where
  code := codeIsValidSignalWire w; len := (· + 546); req := opReq; x := isValidSignalWireX

@[expose] def signalMsgParseOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .signalMsgParse where
  code := codeSignalMsgParse w; len := (· + 922); req := opReq; x := signalMsgParseX

@[expose] def atomicSignalMsgParseTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .signalMsgParse => some (signalMsgParseOp ℓ Pt w)
  | .isValidSignalWire => some (isValidSignalWireOp ℓ Pt w)
  | _ => none

theorem atomicSignalMsgParseTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicSignalMsgParseTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h
  cases o <;> simp only [atomicSignalMsgParseTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  case signalMsgParse => exact fun _ _ a ga la ra Xa hA => gen_signalMsgParse ℓ Pt hw a ga la ra Xa hA
  case isValidSignalWire => exact fun _ _ a ga la ra Xa hA => gen_isValidSignalWire ℓ Pt hw a ga la ra Xa hA

theorem atomicSignalMsgParseTbl_covers_signalMsgParse (w : Nat) :
    (atomicSignalMsgParseTbl ℓ Pt w).Covers AtomicPureOp.signalMsgParse := by simp [InlineTbl.Covers, atomicSignalMsgParseTbl]

theorem atomicSignalMsgParseTbl_covers_isValidSignalWire (w : Nat) :
    (atomicSignalMsgParseTbl ℓ Pt w).Covers AtomicPureOp.isValidSignalWire := by simp [InlineTbl.Covers, atomicSignalMsgParseTbl]

set_option linter.unusedSimpArgs false in
private theorem signalMsgParseX_le_ioW (body : List (BitVec 8))
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : (atomicPureOps ℓ Pt).ioW .signalMsgParse body ≤ s .signalMsgParse body) :
    signalMsgParseX body ≤ 1377 * (atomicPureOps ℓ Pt).cost .signalMsgParse + 1377 * s .signalMsgParse body := by
  rw [show (atomicPureOps ℓ Pt).cost .signalMsgParse = ℓ / 32 + 18 from rfl]
  rcases htry : SignalMessage.tryFrom protoSignalCodec body with err | m
  · have hio : body.length / 32 + 1 ≤ (atomicPureOps ℓ Pt).ioW .signalMsgParse body := by
      unfold Ops.ioW; simp only [atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.eval, htry, Ty.io, atomicSig, AtomicSort.io]; omega
    simp only [signalMsgParseX, htry]; omega
  · obtain ⟨hct_le, hpq_le, had_le⟩ := tryFrom_subslice_bounds htry
    have hct_tk : (m.ciphertext.take body.length).length = m.ciphertext.length := by rw [List.length_take]; omega
    have hpq_tk : (m.pqRatchet.take body.length).length = m.pqRatchet.length := by rw [List.length_take]; omega
    rcases had : m.addresses with _ | a
    · have hio : (body.length / 32 + 1) + (m.ciphertext.length / 32 + 1) + (m.pqRatchet.length / 32 + 1) ≤ (atomicPureOps ℓ Pt).ioW .signalMsgParse body := by
        unfold Ops.ioW; simp only [atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.eval, htry, had, Option.map_none, B, signalParsedT, signalHdrT, U8, PK, U32, Ty.io, atomicSig, AtomicSort.io, hct_tk, hpq_tk]; omega
      simp only [signalMsgParseX, smOutBound, htry, had, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff]; omega
    · have ha_le := had_le a had; have ha_tk : (a.take body.length).length = a.length := by rw [List.length_take]; omega
      have hio : (body.length / 32 + 1) + (m.ciphertext.length / 32 + 1) + (m.pqRatchet.length / 32 + 1) + (a.length / 32 + 1) ≤ (atomicPureOps ℓ Pt).ioW .signalMsgParse body := by
        unfold Ops.ioW; simp only [atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.eval, htry, had, Option.map_some, B, signalParsedT, signalHdrT, U8, PK, U32, Ty.io, atomicSig, AtomicSort.io, hct_tk, hpq_tk, ha_tk]; omega
      simp only [signalMsgParseX, smOutBound, htry, had, Option.isSome_some, ↓reduceIte]; omega

theorem atomicSignalMsgParseTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs_parse : ∀ v, (atomicPureOps ℓ Pt).ioW .signalMsgParse v ≤ s .signalMsgParse v)
    (hs_valid : ∀ v, (atomicPureOps ℓ Pt).ioW .isValidSignalWire v ≤ s .isValidSignalWire v) :
    TblBnd (atomicSignalMsgParseTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 922 N (fun _ => 0) where
  x_le o io h v := by
    cases o <;> simp only [atomicSignalMsgParseTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    case signalMsgParse => exact signalMsgParseX_le_ioW ℓ Pt v s (hs_parse v)
    case isValidSignalWire =>
      have hio : v.length / 32 + 1 ≤ (atomicPureOps ℓ Pt).ioW .isValidSignalWire v := by unfold Ops.ioW; simp only [Ty.io, AtomicSort.io]; omega
      have := hs_valid v; show isValidSignalWireX v ≤ 1377 * (ℓ / 32 + 18) + 1377 * s .isValidSignalWire v; unfold isValidSignalWireX; omega
  req_le o io h ra := by
    cases o <;> simp only [atomicSignalMsgParseTbl, reduceCtorEq, Option.some.injEq] at h <;> (subst h; show max 2 (ra + 1) ≤ ra + 7; omega)
  len_le o io h la := by
    cases o <;> simp only [atomicSignalMsgParseTbl, reduceCtorEq, Option.some.injEq] at h <;> (subst h; show la + _ ≤ la + 922; omega)
  genW o io h ga la ra La hA := by
    cases o <;> simp only [atomicSignalMsgParseTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    case signalMsgParse => exact genW_mono_L (genW_un hA (finW_signalMsgParse hw hwN) le_rfl) (by omega)
    case isValidSignalWire => exact genW_mono_L (genW_un hA (finW_isValidSignalWire hw hwN) le_rfl) (by omega)

end Table

end Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
