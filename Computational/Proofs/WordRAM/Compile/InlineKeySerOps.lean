/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineDeconvOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-! # Inline key-serialization entries (`idKeySerialize`, `pkSerialize`, lane L1e) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineKeySerOps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor)
open _root_.ReductionDsl (Sig Ops AtomicPureOp atomicSig atomicPureOps)
open _root_.CryptoGames.LibsignalSession (PublicKey IdentityKey djbType)
open RamLib.Spec (BlockAt)
open Interface (numRegs regHp regFp BlobAt)
open ExprCompile (codeUn)
open MacroWord.Nav (fits_mono)
open MacroWord.Ser (sEnc)
open MacroExt (opReq)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open Templates.FinVal (castDomBase uncastDomBase)
open Templates.BitStream (sb unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Templates.ConvLoop (convLoop ConvInvOff convB convLoop_off_detBT4)
open Templates.ConvFin (frameF frameF_length frameF_getElem encode_bytes_frameF openCodeRaw closeCode
  openM1 openRs openBlobFin_detBT4 convExtra wordsFor_le_self div_lt_wordsFor)
open InlineConvOps (castCodBase uncast_cast_base repr_cast_base finPost_cast_base unaryDetBT4_both bits_le_ten)
open Templates.DeconvLoop (dB deframe deframe_length)
open InlineDeconvOps (flatMap_encode_deframe)
open Touched.Basic (InlineOp.OKT InlineTbl.OKT)
open RamSymExec.DetBT4 (maxFields)

private theorem djb_prefix_getElem (t : Nat) (ht : t < 9) :
    (true :: BitCodec.encode djbType)[t]'(by simpa using ht) = (11 : Nat).testBit t := by interval_cases t <;> rfl

theorem encode_pk_length (k : PublicKey) : (BitCodec.encode k).length = 256 := by
  change (k.bytes.toList.flatMap BitCodec.encode).length = 256
  rw [flatMap_encode_deframe, k.bytes.toList_length, deframe_length]

theorem encode_idKey_length (k : IdentityKey) : (BitCodec.encode k).length = 256 := encode_pk_length k.publicKey

theorem encode_pk_serialize (k : PublicKey) :
    BitCodec.encode k.serialize = (true :: BitCodec.encode djbType) ++ frameF 32 (fun j => (BitCodec.encode k).getD j false) := by
  change true :: (BitCodec.encode djbType ++ BitCodec.encode k.bytes.toList) = (true :: BitCodec.encode djbType) ++ _
  rw [List.cons_append]; congr 2
  have hl := k.bytes.toList_length; have hfm := flatMap_encode_deframe k.bytes.toList; rw [hl] at hfm
  have h1 := encode_bytes_frameF k.bytes.toList (fun j => (k.bytes.toList.flatMap BitCodec.encode).getD j false)
    fun j hj i hi => by
      rw [hfm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [deframe_length]; omega), Option.getD_some]
      simp only [deframe, List.getElem_ofFn, dB, show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rwa [hl] at h1

@[expose] def keySerOpenCode (w dst : Nat) : List (RAMInstr numRegs) :=
  openCodeRaw w dst 298 11 (wordsFor w 298 + 1) 256 9
@[expose] def keySerFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  keySerOpenCode w dst ++ (convLoop (oF + 24) ++ closeCode dst)

section Table

structure KeySerSpec {S : Sig} {O : Ops S} (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  b : S.Base
  c : S.Base
  hdom : O.dom o = .base b
  hcod : O.cod o = .base c
  len_eq : ∀ x, (enc b x).length = 256
  eval_eq : ∀ x, enc c (castCodBase hcod (O.eval o (uncastDomBase hdom x))) =
    (true :: BitCodec.encode djbType) ++ frameF 32 (fun j => (enc b x).getD j false)

@[expose] def keySerOp {S : Sig} {O : Ops S} (w : Nat) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} (_sp : KeySerSpec enc o) : InlineOp O o :=
  ⟨fun ga la => codeUn ga la (fun _ dst oF => keySerFin w dst oF), (· + 71), opReq, fun _ => convExtra 32⟩

private theorem keySerOp_both {S : Sig} {O : Ops S} (w B : Nat) (hw : 16 ≤ w)
    {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : KeySerSpec enc o) :
    (keySerOp w sp).OK w enc B ∧ InlineOp.OKT w enc B (keySerOp w sp) :=
  unaryDetBT4_both (keySerFin w) 71 (fun _ _ => rfl) (fun _ => convExtra 32)
    fun {_ι} {spec} _ _ {M} p dst room oF hb v hrm hblk => by
      let bx := castDomBase sp.hdom v; set l := enc sp.b bx
      have hl : l.length = 256 := sp.len_eq bx; have hw0 : 0 < w := by omega
      set res := (true :: BitCodec.encode djbType) ++ frameF 32 (fun j => l.getD j false)
      have hFL : res.length = 298 := by rw [List.length_append, show (true :: BitCodec.encode djbType).length = 9 from rfl, frameF_length]
      have hval : enc sp.c (castCodBase sp.hcod (O.eval o v)) = res := by rw [← uncast_cast_base sp.hdom v]; exact sp.eval_eq bx
      have hWl := wordsFor_le_self (w := w) (L := 298) hw0
      have hfin := openBlobFin_detBT4 (spec := spec) (M := M) (n := 32) (hdr := 298) (w0 := 11) (eVal := 256) (pVal := 9)
        (tL := 32 * 44 + 1) (src := l) (res := res) (hbase := hb) (N_sm := maxFields (keySerFin w dst oF))
        hrm hw (by simp) rfl hFL (by omega) (by decide) le_rfl le_rfl (by unfold convExtra; omega) hblk le_rfl
        fun q0 fp hp m0 hdr hb0 hbh hfit ⟨_, hbx, hxp, hunp⟩ hLoop hmL => by
          set x := m0 (fp + (dst + 1)); have hfit' : Fits w (hp + 1436) := hfit
          set m1 := openM1 m0 hp 298 11; set rs1 := openRs w fp hp x (wordsFor w 298 + 1) 256
          have fm : ∀ {k}, k ≤ hp + 1436 → Fits w k := fun h => fits_mono hfit' h
          refine ⟨ConvInvOff w (x + 1) (hp + 1) 9 32 m1 rs1 q0 32, ConvInvOff w (x + 1) (hp + 1) 9 32 m1 rs1 q0 0,
            fun _ ⟨hq, hW, hM, hA, hD, hE, hB, hS, hP, hR', hm'⟩ =>
              ⟨le_rfl, hq, hW, hM, hA, hD, hE, hB, by simpa using hS, by simpa using hP, hR', fun _ _ => congrFun hm' _,
                fun _ _ => by simp [hm', m1], fun _ ht => by omega,
                by rw [hm', Nat.div_eq_of_lt (by omega : 9 < w), Nat.mod_eq_of_lt (by omega : 9 < w)]; simp [openM1]⟩,
            convLoop_off_detBT4 (spec := spec) (M := M) (oF + 24) (maxFields (keySerFin w dst oF)) (hp + convExtra 32) hLoop
              (x + 1) (hp + 1) 9 32 m1 rs1 q0 hw (fm (by omega)) (fm (by have := Nat.div_le_self (8 * 32) w; have := hl ▸ hxp; omega))
              (fm (by omega)) (fm (by have := Nat.div_le_self (9 + 9 * 32) w; omega))
              (fun i hi => by have := div_lt_wordsFor hw0 (show i < 256 by omega); have := hl ▸ hxp; omega)
              (fun t ht => by have := Nat.div_le_self (9 + t) w; dsimp [convExtra]; omega) hmL,
            fun c ⟨_, hq, _, _, _, _, _, _, _, _, hr, hlow, hpre, hsb, htop⟩ => ⟨hq, hr, hlow, fun i hi => by
              dsimp only [res]; by_cases hi9 : i < 9
              · rw [List.getElem_append_left (by simp; exact hi9), djb_prefix_getElem i hi9, hpre i hi9]
                unfold sb; rw [Nat.div_eq_of_lt (by omega : i < w), Nat.mod_eq_of_lt (by omega : i < w)]; simp [m1, openM1]
              · rw [List.getElem_append_right (by simp; omega)]; obtain ⟨u, rfl⟩ : ∃ u, i = 9 + u := ⟨i - 9, by omega⟩
                simp only [show (true :: BitCodec.encode djbType).length = 9 from rfl, Nat.add_sub_cancel_left]; rw [frameF_getElem]
                by_cases hu288 : u = 9 * 32
                · subst hu288; simp only [ite_true]; simp only [Nat.sub_zero] at htop; exact testBit_false_of_lt_pow htop le_rfl
                · simp only [hu288, ite_false]; rw [hsb u (by omega)]; unfold convB; split; · rfl
                  · have hj : 8 * (u / 9) + u % 9 - 1 < l.length := by rw [hl]; omega
                    have hsrc := (unpackWords_eq_iff_sb hw0 m0 (x + 1) l).mp hunp _ hj
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, ← hsrc]; unfold sb
                    have hlt := lt_of_lt_of_le (Nat.add_lt_add_left (div_lt_wordsFor hw0 hj) _) hxp
                    dsimp only [m1, openM1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩⟩
      refine hfin.mono (fun _ ⟨h1, hR⟩ => ⟨h1, ((repr_cast_base sp.hdom v _).mp hR).2.2⟩)
        (fun c _ _ ⟨⟨_, hb0, hbh, hfit⟩, _⟩ ⟨hq, hfp, hhp, hmem, hdst, hblob⟩ => ?_) le_rfl (fun _ _ _ => le_rfl) le_rfl
      refine ⟨hq, finPost_cast_base sp.hcod (O.eval o v) c _ ⟨hfp, by rw [hhp]; omega, by rw [hhp]; unfold convExtra; omega, hmem, ?_⟩⟩
      show 0 < _ ∧ Fits w _ ∧ BlobAt w _ hb _ _ _
      rw [hdst, hval, hFL]; unfold convExtra at hfit; exact ⟨by omega, fits_mono hfit (by omega), hblob⟩

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

@[expose] def atomicKeySerTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .idKeySerialize => some (keySerOp w (O := atomicPureOps ℓ Pt) (enc := sE)
      ⟨.idKey, .bytes 33, rfl, rfl, encode_idKey_length, fun k => encode_pk_serialize k.publicKey⟩)
  | .pkSerialize => some (keySerOp w (O := atomicPureOps ℓ Pt) (enc := sE)
      ⟨.pk, .bytes 33, rfl, rfl, encode_pk_length, encode_pk_serialize⟩)
  | _ => none

private theorem atomicKeySerTbl_both (w B : Nat) (hw : 16 ≤ w) {o : AtomicPureOp}
    {io : InlineOp (atomicPureOps ℓ Pt) o} (h : atomicKeySerTbl ℓ Pt w o = some io) :
    io.OK w sE B ∧ InlineOp.OKT w sE B io := by
  cases o with | idKeySerialize | pkSerialize => cases h; exact keySerOp_both w B hw _ | _ => cases h

theorem atomicKeySerTbl_OK (w B : Nat) (hw : 16 ≤ w) : (atomicKeySerTbl ℓ Pt w).OK w sE B :=
  fun _ _ h => (atomicKeySerTbl_both ℓ Pt w B hw h).1
theorem atomicKeySerTbl_OKT (w B : Nat) (hw : 16 ≤ w) : InlineTbl.OKT w sE B (atomicKeySerTbl ℓ Pt w) :=
  fun _ _ h => (atomicKeySerTbl_both ℓ Pt w B hw h).2
theorem atomicKeySerTbl_covers_idKeySerialize (w : Nat) : (atomicKeySerTbl ℓ Pt w).Covers .idKeySerialize := Option.some_ne_none _
theorem atomicKeySerTbl_covers_pkSerialize (w : Nat) : (atomicKeySerTbl ℓ Pt w).Covers .pkSerialize := Option.some_ne_none _

theorem atomicKeySerTbl_bnd (w : Nat) (hw : 16 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicKeySerTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 71 N (fun _ => 88) :=
  TblBnd.of_entry fun o _ h => by
    cases o with
    | idKeySerialize | pkSerialize =>
      cases h
      exact TblBnd.unEntry (fun _ => le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right _ _)) (by omega) le_rfl
        fun _ _ _ hd ho => ⟨rfl, by
          have _ := wordsFor_le_self (w := w) (L := 298) (by omega)
          have _ := bits_le_ten (v := wordsFor w 298 + 1) (by omega); widesum_auto⟩
    | _ => cases h

end Table
end Computational.Proofs.WordRAM.Compile.InlineKeySerOps
