/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineConvOps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-! # Inline `bytes → BitVec (8 n)` / key conversion entries (lane L1e) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineDeconvOps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty Ops AtomicPureOp atomicSig atomicPureOps)
open CryptoVerification.E2E (ofU8 fitVec u8Vec)
open RamLib.Spec (BlockAt)
open RamLib.Instr (condHolds)
open Interface (numRegs regFp regHp Repr BlobAt)
open ExprCompile (Gen codeUn)
open CodeSizeCompile (GenW genW_un)
open MacroWord.Nav (fits_mono)
open MacroExt (opReq)
open MacroWord.Ser (sEnc)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open InlineWordOps (encode_ofU8)
open Templates.FinVal (castDomBase uncastDomBase)
open InlineConvOps (castCodBase bits_le_ten uncast_cast_base repr_cast_base finPost_cast_base unaryDetBT4_both)
open Templates.BitStream (sb unpackWords_eq_iff_sb)
open Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u4 seqC)
open Templates.ConvFin (frameF frameF_length frameF_getElem encode_bv_length convExtra closeCode
  closeCode_detBT4 wordsFor_le_self div_lt_wordsFor)
open Templates.DeconvLoop (dB deframe deframe_length deconvLoop deconvLoop_off_detBT4 DeconvInvOff
  deconvFin deconvFin_length deconvFin_detBT4 encode_bytes_dB)
open Touched.Basic (InlineOp.OKT InlineTbl.OKT)
open RamSymExec.DetBT4 (DetBT4Ex iteBlk blockAt_iteBlk_parts maxField maxFields maxFields_append
  maxFields_cons smallP_of_maxFields_le qfree_of_check qfreeCheck detBT4_ite_true detBT4_ite_false)

local notation "Cfg" => RAMCfg numRegs
local notation "Instr" => RAMInstr numRegs
local notation "Upd" => Function.update
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

section Generic

variable {S : Sig} {O : Ops S}

structure DeconvSpec (enc : Enc S) (o : O.Op) where
  b : S.Base
  c : S.Base
  n : Nat
  hdom : O.dom o = .base b
  hcod : O.cod o = .base c
  src : S.den b → List (BitVec 8)
  enc_src : ∀ x, enc b x = BitCodec.encode (src x)
  eval_eq : ∀ x, enc c (castCodBase hcod (O.eval o (uncastDomBase hdom x))) = deframe n (src x)

@[expose] def codeDeconv (w n : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => deconvFin w n dst oF)
@[expose] def deconvOp (w : Nat) {enc : Enc S} {o : O.Op} (sp : DeconvSpec enc o) : InlineOp O o :=
  ⟨codeDeconv w sp.n, (· + 71), opReq, fun _ => convExtra sp.n⟩

private theorem deconvOp_both (w B : Nat) (hw : 16 ≤ w) {enc : Enc S} {o : O.Op}
    (sp : DeconvSpec enc o) : (deconvOp w sp).OK w enc B ∧ InlineOp.OKT w enc B (deconvOp w sp) :=
  unaryDetBT4_both (deconvFin w sp.n) 71 (deconvFin_length w sp.n) (fun _ => convExtra sp.n)
    fun {_} {spec} _ _ {M} p dst room oF hb v hrm hblk => by
      let x := castDomBase sp.hdom v
      have hval : enc sp.c (castCodBase sp.hcod (O.eval o v)) = deframe sp.n (sp.src x) :=
        uncast_cast_base sp.hdom v ▸ sp.eval_eq x
      have _ := wordsFor_le_self (w := w) (L := 8 * sp.n) (by omega)
      refine (deconvFin_detBT4 (spec := spec) (M := M) sp.n (sp.src x) hb dst room oF
        (maxFields (deconvFin w sp.n dst oF)) hrm hw hblk le_rfl).mono
        (fun _ ⟨h1, hR⟩ => ⟨h1, sp.enc_src x ▸ ((repr_cast_base sp.hdom v _).mp hR).2.2⟩)
        (fun c _ _ ⟨⟨_, hb0, hbh, hfit⟩, _⟩ ⟨hq, hfp, hhp, hmem, hdst, hblob⟩ =>
          ⟨hq, finPost_cast_base sp.hcod (O.eval o v) c _
            ⟨hfp, by rw [hhp]; omega, by rw [hhp]; unfold convExtra; omega, hmem, by
              show 0 < _ ∧ Fits w _ ∧ BlobAt w _ hb _ _ _
              rw [hdst, hval]; unfold convExtra at hfit
              exact ⟨by omega, fits_mono hfit (by rw [deframe_length]; omega), hblob⟩⟩⟩)
        le_rfl (fun _ _ _ => le_rfl) le_rfl

theorem deconvOp_OK (w B : Nat) (hw : 16 ≤ w) {enc : Enc S} {o : O.Op} (sp : DeconvSpec enc o) :
    (deconvOp w sp).OK w enc B := (deconvOp_both w B hw sp).1
theorem deconvOp_OKT (w B : Nat) (hw : 16 ≤ w) {enc : Enc S} {o : O.Op} (sp : DeconvSpec enc o) :
    InlineOp.OKT w enc B (deconvOp w sp) := (deconvOp_both w B hw sp).2

end Generic

theorem genW_deconv {N w n : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hw : 0 < w) (hn : n ≤ 64)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeDeconv w n ga la) (la + 71) (opReq ra) (La + 88) :=
  genW_un (rf := 2) hA (fun _ dst oF hd ho => ⟨deconvFin_length w n dst oF, by
    rw [deconvFin, CodeSize.wideSum_append,
      CodeSizeCompile.wideSum_of_smallP hN (p := deconvLoop (oF + 24) ++ closeCode dst) (by smallp_auto), Nat.add_zero]
    have _ := wordsFor_le_self (w := w) (L := 8 * n) hw
    have _ := bits_le_ten (v := 8 * n) (by omega)
    have _ := bits_le_ten (v := wordsFor w (8 * n) + 1) (by omega)
    have _ := bits_le_ten (v := 511) (by omega); widesum_auto⟩) le_rfl

section EncLemmas

private theorem dB_cons (b : BitVec 8) (l : List (BitVec 8)) (t : Nat) :
    dB (b :: l) t = if t < 8 then b.getLsbD t else dB l (t - 8) := by
  unfold dB; split
  · rename_i h; rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
  · rename_i h; obtain ⟨u, rfl⟩ : ∃ u, t = u + 8 := ⟨t - 8, by omega⟩
    rw [Nat.add_div_right _ (by decide), Nat.add_mod_right, Nat.add_sub_cancel]; simp [List.getD_eq_getElem?_getD]

theorem foldr_pack_getLsbD (W : Nat) (bs : List (BitVec 8)) (t : Nat) (ht : t < W) :
    (bs.foldr (fun (b : BitVec 8) (acc : BitVec W) => (acc <<< 8) ||| b.zeroExtend W)
      (0 : BitVec W)).getLsbD t = dB bs t := by
  induction bs generalizing t with
  | nil => simp [dB]
  | cons b l ih =>
    rw [dB_cons, List.foldr_cons, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h8 : t < 8
    · simp [h8, ht]
    · rw [ih (t - 8) (by omega)]; simp [h8, ht, BitVec.getLsbD_of_ge b t (by omega)]

theorem encode_bv_deframe {W : Nat} (n : Nat) (hW : W = 8 * n) (v : BitVec W) (bs : List (BitVec 8))
    (h : ∀ t, t < W → v.getLsbD t = dB bs t) : BitCodec.encode v = deframe n bs :=
  List.ext_getElem (by rw [encode_bv_length, deframe_length, hW]) fun i h1 _ => by
    simp only [BitCodec.encode, deframe, List.getElem_ofFn]; exact h i (encode_bv_length v ▸ h1)

theorem flatMap_encode_deframe (l : List (BitVec 8)) : l.flatMap BitCodec.encode = deframe l.length l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, ih]; refine List.ext_getElem (by simp; omega) fun i h1 _ => ?_
    simp only [deframe, List.getElem_ofFn, dB_cons]; have hb := encode_bv_length b
    by_cases h8 : i < 8
    · rw [List.getElem_append_left (by omega)]; simp only [h8, ite_true]
      change (List.ofFn fun (j : Fin 8) => b.getLsbD j.val)[i]'(by simpa using h8) = _
      rw [List.getElem_ofFn]
    · rw [List.getElem_append_right (by omega)]; simp [h8, hb]

theorem deframe_fit (n : Nat) (l : List (BitVec 8)) :
    deframe n ((l ++ List.replicate n 0#8).take n) = deframe n l := by
  unfold deframe; congr 1; funext t; unfold dB; have hi : t.val / 8 < n := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ite_true, List.getElem?_append]
  by_cases hl : t.val / 8 < l.length <;> simp [hl, show t.val / 8 - l.length < n by omega]

end EncLemmas

section Table

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

theorem encode_u8Vec (bs : List UInt8) : BitCodec.encode (u8Vec 32 bs) = deframe 32 (ofU8 bs) := by
  change (fitVec 32 (ofU8 bs)).toList.flatMap BitCodec.encode = _; rw [flatMap_encode_deframe]
  change deframe ((ofU8 bs ++ List.replicate 32 0#8).take 32).length ((ofU8 bs ++ List.replicate 32 0#8).take 32) = _
  rw [show ((ofU8 bs ++ List.replicate 32 0#8).take 32).length = 32 by simp, deframe_fit]

@[expose] def atomicDeconvTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .bytesToBv128 => some (deconvOp (enc := sE) w ⟨.bytes 16, .bv128, 16, rfl, rfl, id, fun _ => rfl,
      fun x => encode_bv_deframe (W := 128) 16 rfl _ x (foldr_pack_getLsbD 128 x)⟩)
  | .bytesToBv256 => some (deconvOp (enc := sE) w ⟨.bytes 32, .bv256, 32, rfl, rfl, id, fun _ => rfl,
      fun x => encode_bv_deframe (W := 256) 32 rfl _ x (foldr_pack_getLsbD 256 x)⟩)
  | .pbytesToBv256 => some (deconvOp (enc := sE) w ⟨.pbytes 32, .bv256, 32, rfl, rfl, ofU8,
      fun x => (encode_ofU8 x).symm,
      fun x => encode_bv_deframe (W := 256) 32 rfl _ (ofU8 x) (foldr_pack_getLsbD 256 (ofU8 x))⟩)
  | .idKeyOfPbytes => some (deconvOp (enc := sE) w ⟨.pbytes 32, .idKey, 32, rfl, rfl, ofU8,
      fun x => (encode_ofU8 x).symm, encode_u8Vec⟩)
  | .pkOfPbytes => some (deconvOp (enc := sE) w ⟨.pbytes 32, .pk, 32, rfl, rfl, ofU8,
      fun x => (encode_ofU8 x).symm, encode_u8Vec⟩)
  | _ => none

private theorem atomicDeconvTbl_both (w B : Nat) (hw : 16 ≤ w) {o : AtomicPureOp}
    {io : InlineOp (atomicPureOps ℓ Pt) o} (h : atomicDeconvTbl ℓ Pt w o = some io) :
    io.OK w sE B ∧ InlineOp.OKT w sE B io := by
  cases o with
  | bytesToBv128 | bytesToBv256 | pbytesToBv256 | idKeyOfPbytes | pkOfPbytes => cases h; exact deconvOp_both w B hw _
  | _ => cases h

theorem atomicDeconvTbl_OK (w B : Nat) (hw : 16 ≤ w) : (atomicDeconvTbl ℓ Pt w).OK w sE B :=
  fun _ _ h => (atomicDeconvTbl_both ℓ Pt w B hw h).1
theorem atomicDeconvTbl_OKT (w B : Nat) (hw : 16 ≤ w) : InlineTbl.OKT w sE B (atomicDeconvTbl ℓ Pt w) :=
  fun _ _ h => (atomicDeconvTbl_both ℓ Pt w B hw h).2

theorem atomicDeconvTbl_covers_bytesToBv128 (w : Nat) : (atomicDeconvTbl ℓ Pt w).Covers .bytesToBv128 := Option.some_ne_none _
theorem atomicDeconvTbl_covers_bytesToBv256 (w : Nat) : (atomicDeconvTbl ℓ Pt w).Covers .bytesToBv256 := Option.some_ne_none _
theorem atomicDeconvTbl_covers_pbytesToBv256 (w : Nat) : (atomicDeconvTbl ℓ Pt w).Covers .pbytesToBv256 := Option.some_ne_none _
theorem atomicDeconvTbl_covers_idKeyOfPbytes (w : Nat) : (atomicDeconvTbl ℓ Pt w).Covers .idKeyOfPbytes := Option.some_ne_none _
theorem atomicDeconvTbl_covers_pkOfPbytes (w : Nat) : (atomicDeconvTbl ℓ Pt w).Covers .pkOfPbytes := Option.some_ne_none _

theorem atomicDeconvTbl_bnd (w : Nat) (hw : 16 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicDeconvTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 71 N (fun _ => 88) :=
  TblBnd.of_entry fun o _ h => by
    cases o with
    | bytesToBv128 | bytesToBv256 | pbytesToBv256 | idKeyOfPbytes | pkOfPbytes =>
      cases h
      exact ⟨fun _ => le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right _ _),
        fun ra => by show max 2 (ra + 1) ≤ ra + 7; omega, fun _ => le_rfl,
        fun ga la ra La hA => by rw [Nat.add_comm]; exact genW_deconv hN hwN (by omega) (Nat.le_of_ble_eq_true rfl) ga la ra La hA⟩
    | _ => cases h

end Table

section OptDeconv

def optBlobM1 (m0 : Nat → Nat) (hp L : Nat) : Nat → Nat :=
  Upd (Upd (Upd m0 hp (hp + 1)) (hp + 1) (8 * L)) (hp + 2) 0

def optBlobRs (w L fp hp x : Nat) (i : Fin numRegs) : Nat :=
  if i = regHp then hp + (wordsFor w (8 * L) + 2) else if i = regFp then fp
  else if i = xW then w else if i = xMask then 2 ^ w - 1 else if i = xD then hp + 2
  else if i = xA then x + 1 else if i = xE then 8 * L else if i = xB then 511 else if i = xF then hp else 0

theorem deconvInvOff_of_regs {w L sOff fp hp x q0 : Nat} {outBs : List (BitVec 8)} {m0 : Nat → Nat} {c : Cfg}
    (h : c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp + (wordsFor w (8 * L) + 2) ∧ rg c xF = hp ∧ rg c xD = hp + 2 ∧
      rg c xA = x + 1 ∧ rg c xE = 8 * L ∧ rg c xW = w ∧ rg c xMask = 2 ^ w - 1 ∧ rg c xB = 511 ∧
      rg c xS = sOff ∧ rg c xP = 0 ∧ mm c hp = hp + 1 ∧ mm c (hp + 1) = 8 * L ∧ mm c (hp + 2) = 0 ∧
      ∀ a, a < hp → mm c a = m0 a) :
    DeconvInvOff w (x + 1) (hp + 2) sOff L L outBs (optBlobM1 m0 hp L) (optBlobRs w L fp hp x) q0 L c := by
  obtain ⟨hq, hfp, hhp, hxF, hxD, hxA, hxE, hxW, hxM, hxB, hxS, hxP, hm0, hm1, hm2, hlow⟩ := h
  refine ⟨le_rfl, hq, hxW, hxM, hxA, hxD, hxE, hxB, by simpa using hxS, by simpa using hxP, ?_, ?_, fun _ ht => by omega, by simp [hm2]⟩
  · rintro ⟨k, hk⟩ hi h1 h2; simp only at hi
    interval_cases k <;>
      simp +decide only [optBlobRs, regHp, regFp, xW, xMask, xD, xA, xE, xB, xF, xS, xP, ne_eq, Fin.mk.injEq, ite_true, ite_false] at h1 h2 ⊢ <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 | assumption
  · intro a ha; unfold optBlobM1
    by_cases h1 : a = hp + 1; · subst h1; simp [hm1]
    · by_cases h0 : a = hp; · subst h0; simp [hm0]
      · simp [show a ≠ hp + 2 by omega, h1, h0, hlow a (by omega)]

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {S : Sig} {enc : Enc S} {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} {cb : S.Base}

theorem optBlobIte_detBT4 (cond : _root_.MainSecurity.RAMCond numRegs) (setup : List Instr)
    (Pre : Cfg → Prop) (oI dst N_sm B0 hb fp hp x q0 offB L tValid tTot : Nat) (srcBs : List (BitVec 8))
    (res : Option (S.den cb)) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hblk : BlockAt p oI (iteBlk cond [.store u1 u4] (setup ++ (deconvLoop (oI + 3 + setup.length) ++ closeCode dst)) oI))
    (hN_ite : maxFields (iteBlk cond [.store u1 u4] (setup ++ (deconvLoop (oI + 3 + setup.length) ++ closeCode dst)) oI) ≤ N_sm)
    (hqf : qfreeCheck (setup ++ (deconvLoop (oI + 3 + setup.length) ++ closeCode dst)) = true)
    (hunp : unpackWords w m0 (x + 1) (BitCodec.encode srcBs).length = BitCodec.encode srcBs)
    (hxp : x + 1 + wordsFor w (BitCodec.encode srcBs).length ≤ hp) (hfitB : Fits w B0) (hdr : fp + dst + 2 ≤ hb)
    (_hb0 : 0 < hb) (hbh : hb ≤ hp) (hB0 : hp < B0)
    (hPre : ∀ c, Pre c → c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp ∧ mm c = m0 ∧ rg c u1 = fp + dst ∧ rg c u4 = 0)
    (hPreG : ∀ c pc', Pre c → Pre (RamLib.Instr.goto c pc'))
    (hSome : ∀ v, res = some v → (∀ c, Pre c → condHolds c cond = true) ∧
      ∃ outBs, offB + L ≤ srcBs.length ∧ (∀ j, j < L → srcBs.getD (offB + j) 0#8 = outBs.getD j 0#8) ∧
        enc cb v = deframe L outBs ∧ Fits w (9 * offB + 9 * L) ∧ hp + (8 * L + 3) < B0 ∧
        hp + (wordsFor w (8 * L) + 2) ≤ B0 ∧ tValid + (L * 44 + 4) + 2 ≤ tTot ∧
        (BlockAt p (oI + 3) setup → maxFields setup ≤ N_sm →
          DetBT4Ex (spec := spec) w M p (oI + 3) setup N_sm Pre
            (fun _ => DeconvInvOff w (x + 1) (hp + 2) (9 * offB) L L outBs (optBlobM1 m0 hp L) (optBlobRs w L fp hp x) q0 L)
            tValid (fun _ => B0)))
    (hNone : res = none → (∀ c, Pre c → condHolds c cond = false) ∧ 4 ≤ tTot) :
    DetBT4Ex (spec := spec) w M p oI
      (iteBlk cond [.store u1 u4] (setup ++ (deconvLoop (oI + 3 + setup.length) ++ closeCode dst)) oI) N_sm Pre
      (fun _ c' => c'.queries = q0 ∧ rfp c' = fp ∧ hp ≤ rhp c' ∧ rhp c' ≤ B0 ∧
        (∀ a, a < hp → a ≠ fp + dst → mm c' a = m0 a) ∧
        Repr w enc hb (rhp c') (mm c') (.opt (.base cb)) res (mm c' (fp + dst)))
      tTot (fun _ => B0) := by
  set arm := setup ++ (deconvLoop (oI + 3 + setup.length) ++ closeCode dst) with harm
  obtain ⟨-, hInvBlk, -, hArm0⟩ := blockAt_iteBlk_parts hblk
  have hNi : oI + (1 + 2 + arm.length) ≤ N_sm ∧ maxFields setup ≤ N_sm ∧
      maxFields (deconvLoop (oI + 3 + setup.length)) ≤ N_sm ∧ maxFields (closeCode dst) ≤ N_sm ∧ maxFields arm ≤ N_sm := by
    simp only [iteBlk, List.cons_append, List.nil_append, maxFields_cons, maxField, List.length_singleton, max_le_iff] at hN_ite
    have hA := hN_ite.2.2.2; rw [harm] at hA; simp only [maxFields_append, max_le_iff] at hA
    exact ⟨by omega, hA.1, hA.2.1, hA.2.2, hN_ite.2.2.2⟩
  let Q (r : Option (S.den cb)) : Cfg → Cfg → Prop := fun _ c' =>
    c'.queries = q0 ∧ rfp c' = fp ∧ hp ≤ rhp c' ∧ rhp c' ≤ B0 ∧
      (∀ a, a < hp → a ≠ fp + dst → mm c' a = m0 a) ∧ Repr w enc hb (rhp c') (mm c') (.opt (.base cb)) r (mm c' (fp + dst))
  cases hres : res with
  | some v =>
    obtain ⟨hcd, outBs, hsl, hdb, henc, hfS, hBL, hBW, htV, hSet⟩ := hSome v hres
    have hw0 : 0 < w := by omega
    have _ := wordsFor_le_self (w := w) (L := 8 * L) hw0
    have hl : (BitCodec.encode srcBs).length = 9 * srcBs.length + 1 := by rw [encode_bytes_dB, frameF_length]
    have hsrcW : ∀ t, t < 9 * offB + 9 * L + 1 → x + 1 + t / w < hp := fun t ht => by
      have := div_lt_wordsFor hw0 (show t < (BitCodec.encode srcBs).length by omega); omega
    have hbits : ∀ t (ht : t < 9 * offB + 9 * L + 1),
        sb w (optBlobM1 m0 hp L) (x + 1) t = (frameF srcBs.length (dB srcBs))[t]'(by rw [frameF_length]; omega) := fun t ht => by
      have ht' : t < (BitCodec.encode srcBs).length := by omega
      have e : (BitCodec.encode srcBs)[t]'ht' = (frameF srcBs.length (dB srcBs))[t]'(by rw [frameF_length]; omega) := by simp only [encode_bytes_dB]
      rw [← e, ← (unpackWords_eq_iff_sb hw0 m0 (x + 1) _).mp hunp t ht']
      unfold sb optBlobM1; have := hsrcW t ht
      simp [show x + 1 + t / w ≠ hp + 2 by omega, show x + 1 + t / w ≠ hp + 1 by omega, show x + 1 + t / w ≠ hp by omega]
    have hL4 := deconvLoop_off_detBT4 (spec := spec) (M := M) (oI + 3 + setup.length) N_sm B0 hArm0.right.left
      (x + 1) (hp + 2) (9 * offB) L L outBs (optBlobM1 m0 hp L) (optBlobRs w L fp hp x) q0 hw hfS
      (fits_mono hfitB (by have := hsrcW (9 * offB + 9 * L) (by omega); omega))
      (fits_mono hfitB (by omega)) (fits_mono hfitB (by have := Nat.div_le_self (8 * L) w; omega))
      (fun t ht => by have := hsrcW t ht; omega)
      (fun j hj => by rw [hbits _ (by omega), frameF_getElem]; simp [show 9 * offB + 9 * j ≠ 9 * srcBs.length by omega, show (9 * offB + 9 * j) % 9 = 0 by omega])
      (fun _ => by omega)
      (fun j t hj ht => by
        rw [hbits _ (by omega), frameF_getElem]
        simp only [show 9 * offB + 9 * j + 1 + t ≠ 9 * srcBs.length by omega, ite_false,
          show (9 * offB + 9 * j + 1 + t) % 9 = t + 1 by omega, show (9 * offB + 9 * j + 1 + t) / 9 = offB + j by omega, show t + 1 ≠ 0 by omega]
        unfold dB; rw [show (8 * (offB + j) + (t + 1) - 1) / 8 = offB + j by omega, show (8 * (offB + j) + (t + 1) - 1) % 8 = t by omega,
          show (8 * j + t) / 8 = j by omega, show (8 * j + t) % 8 = t by omega, hdb j hj])
      (fun _ => by omega) (fun j hj => by have := Nat.div_le_self (8 * j) w; omega) hNi.2.2.1
    have hCl0 := closeCode_detBT4 (spec := spec) (M := M) (B := B0) (fp := fp) (val := hp) hArm0.right.right hNi.2.2.2.1
      (fits_mono hfitB (by omega)) (by omega)
      (Pre := DeconvInvOff w (x + 1) (hp + 2) (9 * offB) L L outBs (optBlobM1 m0 hp L) (optBlobRs w L fp hp x) q0 0)
      fun _ h => ⟨(h.2.2.2.2.2.2.2.2.2.2.1 regFp (by decide) (by decide) (by decide)).trans rfl,
        (h.2.2.2.2.2.2.2.2.2.2.1 xF (by decide) (by decide) (by decide)).trans rfl⟩
    obtain ⟨_, hArm⟩ := seqC (hSet hArm0.left hNi.2.1) (seqC hL4 (hCl0.mono' (Q' := Q (some v)) (fun _ h => h) (by
      rintro c _ ⟨_, hq, _, _, _, _, _, _, _, _, hr, hlow, hsb, _⟩ ⟨hq', hfp', hhp', hm'⟩
      have hhp : rhp c = hp + (wordsFor w (8 * L) + 2) := (hr regHp (by decide) (by decide) (by decide)).trans rfl
      refine ⟨hq'.trans hq, hfp', by rw [hhp', hhp]; omega, by rw [hhp', hhp]; exact hBW, fun a ha hne => by
        rw [hm', Function.update_of_ne hne, hlow a (by omega)]
        simp [optBlobM1, show a ≠ hp + 2 by omega, show a ≠ hp + 1 by omega, show a ≠ hp by omega], ?_⟩
      rw [hm', Function.update_self, hhp', hhp]
      have hm_hp : Upd (mm c) (fp + dst) hp hp = hp + 1 := by rw [Function.update_of_ne (by omega), hlow hp (by omega)]; simp [optBlobM1]
      simp only [Interface.Repr, hm_hp, henc]
      refine ⟨by omega, hbh, by omega, by omega, by rw [deframe_length]; exact fits_mono hfitB (by omega),
        by rw [Function.update_of_ne (by omega), hlow (hp + 1) (by omega), deframe_length]; simp [optBlobM1],
        by omega, by rw [deframe_length]; show (hp + 1) + 1 + wordsFor w (8 * L) ≤ _; omega, ?_⟩
      rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [deframe_length] at hi
      rw [show sb w (Upd (mm c) (fp + dst) hp) (hp + 1 + 1) i = sb w (mm c) (hp + 2) i by
        unfold sb; simp only [show hp + 1 + 1 + i / w = hp + 2 + i / w by omega, Function.update_apply,
          Nat.ne_of_gt (Nat.lt_of_lt_of_le (show fp + dst < hp + 2 by omega) (Nat.le_add_right _ _)), ↓reduceIte], hsb i (by omega)]
      simp only [deframe, List.getElem_ofFn]) le_rfl).toEx rfl le_rfl) rfl le_rfl
    exact ⟨_, (detBT4_ite_true (Pre := Pre) cond hblk (smallP_of_maxFields_le (by simp [maxFields, maxField]))
      (qfree_of_check rfl) hArm hNi.1 (fun _ _ hc => hcd _ hc) (fun c _ hc => hPreG c _ hc) (fun _ _ _ => le_rfl)).mono_t (by omega)⟩
  | none =>
    obtain ⟨hcd, htN⟩ := hNone hres
    have hSz := InlineConvOps.detBT4_str1 (spec := spec) (w := w) (M := M) (B := fun _ => B0) (Pre := Pre) (Q := Q none)
      [.store u1 u4] (oI + 1) N_sm hInvBlk rfl (by simp [maxFields, maxField]) fun c hc => by
        obtain ⟨hq, hfp, hhp, hm, hu1, hu4⟩ := hPre c hc
        refine ⟨by simp [Prims.SafeAll, Prims.Safe], by simp [Touched.Basic.InstrsTouchedBelow, Touched.Basic.InstrTouchedBelow, hu1]; omega, ?_⟩
        simp only [Q, Prims.execs, Prims.exec, hq, hfp, hhp, hm, hu1, hu4, Function.update_self, Interface.Repr]
        exact ⟨trivial, trivial, le_rfl, by omega, fun _ _ hne => Function.update_of_ne hne .., trivial⟩
    exact ⟨_, (detBT4_ite_false (Pre := Pre) cond hblk hSz (smallP_of_maxFields_le hNi.2.2.2.2) (qfree_of_check hqf) hNi.1
      (fun _ _ hc => hcd _ hc) (fun c _ hc => hPreG c _ hc) (fun _ _ _ => le_rfl)).mono'
      (fun _ hc => hc) (fun _ _ _ hq => hq) (by simp; omega)⟩

end OptDeconv
end Computational.Proofs.WordRAM.Compile.InlineDeconvOps
