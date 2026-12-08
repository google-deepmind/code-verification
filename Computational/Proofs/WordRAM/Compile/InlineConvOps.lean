/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.ConvFin -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.FinVal -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWordOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-! # Inline `BitVec (8 n) → bytes` conversion entries (lane L1e) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineConvOps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp atomicSig atomicPureOps bits)
open CryptoVerification.E2E (ofU8 toU8)
open RamLib.Spec (BlockAt)
open Interface (numRegs regHp regFp Repr BlobAt)
open Compose (FinPost)
open ExprCompile (Gen GenOK codeUn)
open CodeSize (wideSum wideSum_append)
open CodeSizeCompile (SmallP wideSum_of_smallP GenW genW_un)
open MacroWord.Nav (fits_mono)
open MacroExt (ExprOK.unaryDet opReq)
open MacroWord.Ser (sEnc)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open InlineWordOps (encode_ofU8 encode_toU8)
open Templates.FinVal (castDomBase uncastDomBase)
open Templates.ConvFin (frameF frameF_length encode_bytes_frameF encode_bv_getD encode_bv_length
  convFin convFin_length convExtra convFin_detBT4 wordsFor_le_self)
open AutoCompileMiscInline (blk_r)
open Prims (execs SafeAll execs_queries)
open Touched.Basic (GenOKT genTouched_un InlineOp.OKT InlineTbl.OKT isSimpleAll InstrsTouchedBelow)
open RamSymExec.DetBT4 (DetBT4 DetBT4Ex maxFields smallP_of_maxFields_le qfree_of_check qfreeCheck
  detBT4_straight_reflective detBT4_param_wit)

local notation "Cfg" => RAMCfg numRegs
local notation "Instr" => RAMInstr numRegs
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

theorem detBT4_str1 {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (code : List Instr) (o N_sm : Nat) {B : Cfg → Nat} (hb : BlockAt p o code) (hsim : isSimpleAll code = true)
    (hN : maxFields code ≤ N_sm) {Pre : Cfg → Prop} {Q : Cfg → Cfg → Prop}
    (h : ∀ c, Pre c → SafeAll w code c ∧ InstrsTouchedBelow (B c) code c ∧ Q c (execs code c)) :
    DetBT4 (spec := spec) w M p o code N_sm Pre (execs code) Q code.length B :=
  detBT4_straight_reflective code o N_sm hb hsim hN (fun c hc => (h c hc).1) (fun c hc => (h c hc).2.1)
    (fun c _ hc => (h c hc).2.2)

theorem mask_eq {w : Nat} (hw : 16 ≤ w) :
    let m := (1 <<< (w - 1)) - 1
    m < 2 ^ w ∧ m + m < 2 ^ w ∧ m + m + 1 = 2 ^ w - 1 ∧ 1 <<< (w - 1) < 2 ^ w := by
  have h1 : 1 <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have h2 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have h3 : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow; dsimp only; omega

section Generic

variable {S : Sig} {O : Ops S}

@[expose] def castCodBase {tc : Ty S} {c : S.Base} (h : tc = .base c) (v : tc.denote) : S.den c := by cases h; exact v
theorem uncast_cast_base {ta : Ty S} {b : S.Base} (h : ta = .base b) (v : ta.denote) :
    uncastDomBase h (castDomBase h v) = v := by cases h; rfl
theorem repr_cast_base {w : Nat} {enc : Enc S} {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b : S.Base}
    (h : ta = .base b) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔ Repr w enc hb hp mem (.base b) (castDomBase h v) x := by cases h; rfl
theorem finPost_cast_base {w : Nat} {enc : Enc S} {hb dst k : Nat} {tc : Ty S} {c : S.Base}
    (h : tc = .base c) (v : tc.denote) (cc cc' : Cfg) :
    FinPost w enc (.base c) hb dst k (castCodBase h v) cc cc' → FinPost w enc tc hb dst k v cc cc' := by cases h; exact id

theorem unaryDetBT4_both {w B : Nat} {enc : Enc S} {o : O.Op} (fin : Nat → Nat → List Instr) (lfin : Nat)
    (hfl : ∀ dst oF, (fin dst oF).length = lfin) (extra : (O.dom o).denote → Nat)
    (hBody : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
      [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} (p : RAMProgram numRegs)
      (dst room oF hb : Nat) (v : (O.dom o).denote), 2 ≤ room → BlockAt p oF (fin dst oF) →
      DetBT4Ex (spec := spec) w M p oF (fin dst oF) (maxFields (fin dst oF))
        (fun c => (rfp c + dst + room ≤ hb ∧ 0 < hb ∧ hb ≤ rhp c ∧ Fits w (rhp c + extra v)) ∧
          Repr w enc hb (rhp c) (mm c) (O.dom o) v (mm c (rfp c + (dst + 1))))
        (fun c c' => c'.queries = c.queries ∧ FinPost w enc (O.cod o) hb dst (extra v) (O.eval o v) c c')
        (extra v) (fun c => rhp c + extra v)) :
    let io : InlineOp O o := ⟨fun ga la => codeUn ga la (fun _ dst oF => fin dst oF), (· + lfin), opReq, extra⟩
    io.OK w enc B ∧ InlineOp.OKT w enc B io := by
  have hOK : InlineOp.OK (O := O) (o := o) w enc B ⟨fun ga la => codeUn ga la (fun _ dst oF => fin dst oF), (· + lfin), opReq, extra⟩ :=
    fun M {_} a ga la ra Xa ⟨hlA, tA, hbA, okA⟩ =>
    ⟨fun offs dst oP => by simp only [codeUn, List.length_append, hlA, hfl],
     fun ρ => tA ρ + extra (a.eval ρ), fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
     fun p offs dst room oP hroom hblk => by
       simp only [opReq] at hroom; simp only [codeUn] at hblk
       refine ExprOK.unaryDet (.op o a) a offs dst room oP la lfin tA (fun ρ => extra (a.eval ρ))
         (by omega) (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1)
         fun ρ hb {ι} {spec} _ _ => ?_
       obtain ⟨g, hg⟩ := (hBody (spec := spec) p dst room (oP + la) hb (a.eval ρ)
         (by omega) (blk_r la hblk (hlA offs (dst + 1) oP))).toDetB
       rw [hfl] at hg
       exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hdr, hbh, hfit, _⟩, _, hR⟩ => ⟨⟨hdr, hb0, hbh, hfit⟩, hR⟩)
         (fun _ _ _ h => h) le_rfl⟩⟩
  refine ⟨hOK, fun M _ a ga la ra Xa hA => GenOKT.of_genOK (hOK M a ga la ra Xa hA.toGenOK)
    (genTouched_un (.op o a) a (fun _ dst oF => fin dst oF) lfin (fun ρ => extra (a.eval ρ))
      hA le_rfl (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1)
      fun p _ dst room oP hrf hblk ρ hb _ spec _ _ => by
        have hEx := (hBody (spec := spec) (M := M) p dst room (oP + la) hb (a.eval ρ) hrf hblk).toBlockExitsTouched
        rw [hfl] at hEx
        exact hEx.mono (fun _ _ ⟨⟨_, _, hb0, hdr, hbh, hfit, _⟩, _, hR⟩ => ⟨⟨hdr, hb0, hbh, hfit⟩, hR⟩)
          (fun _ _ _ => le_rfl))⟩

theorem unaryStraight_both {w B : Nat} {enc : Enc S} {o : O.Op} (fin : Nat → Nat → List Instr) (lfin : Nat)
    (hfl : ∀ dst oF, (fin dst oF).length = lfin) (hsimp : ∀ dst oF, isSimpleAll (fin dst oF) = true)
    (extra : (O.dom o).denote → Nat) (hlx : ∀ v, lfin ≤ extra v)
    (hstep : ∀ dst room oF hb v (c : Cfg), 2 ≤ room →
      (rfp c + dst + room ≤ hb ∧ 0 < hb ∧ hb ≤ rhp c ∧ Fits w (rhp c + extra v)) →
      Repr w enc hb (rhp c) (mm c) (O.dom o) v (mm c (rfp c + (dst + 1))) →
      SafeAll w (fin dst oF) c ∧ InstrsTouchedBelow (rhp c + extra v) (fin dst oF) c ∧
      FinPost w enc (O.cod o) hb dst (extra v) (O.eval o v) c (execs (fin dst oF) c)) :
    let io : InlineOp O o := ⟨fun ga la => codeUn ga la (fun _ dst oF => fin dst oF), (· + lfin), opReq, extra⟩
    io.OK w enc B ∧ InlineOp.OKT w enc B io :=
  unaryDetBT4_both fin lfin hfl extra fun {_ι} {spec} _ _ {M} p dst room oF hb v hrm hblk =>
    ⟨_, ((detBT4_str1 (spec := spec) (M := M) (fin dst oF) oF (maxFields (fin dst oF))
      hblk (hsimp dst oF) le_rfl fun c ⟨h1, h2⟩ =>
        let r := hstep dst room oF hb v c hrm h1 h2; ⟨r.1, r.2.1, execs_queries _ _, r.2.2⟩).mono_t
      (by rw [hfl]; exact hlx v))⟩

theorem unaryParam_both {w B : Nat} {enc : Enc S} {o : O.Op} (fin : Nat → Nat → List Instr) (lfin : Nat)
    (hfl : ∀ dst oF, (fin dst oF).length = lfin) (hqf : ∀ dst oF, qfreeCheck (fin dst oF) = true)
    (extra : (O.dom o).denote → Nat)
    (hBody : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
      [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} (p : RAMProgram numRegs)
      (dst room oF hb q0 fp hp : Nat) (m0 : Nat → Nat) (v : (O.dom o).denote),
      2 ≤ room → BlockAt p oF (fin dst oF) → fp + dst + room ≤ hb → 0 < hb → hb ≤ hp →
      Fits w (hp + extra v) → Repr w enc hb hp m0 (O.dom o) v (m0 (fp + (dst + 1))) →
      DetBT4Ex (spec := spec) w M p oF (fin dst oF) (maxFields (fin dst oF))
        (fun c => c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp ∧ mm c = m0)
        (fun _ c' => c'.queries = q0 ∧ rfp c' = fp ∧ hp ≤ rhp c' ∧ rhp c' ≤ hp + extra v ∧
          (∀ a, a < hp → a ≠ fp + dst → mm c' a = m0 a) ∧
          Repr w enc hb (rhp c') (mm c') (O.cod o) (O.eval o v) (mm c' (fp + dst)))
        (extra v) (fun _ => hp + extra v)) :
    let io : InlineOp O o := ⟨fun ga la => codeUn ga la (fun _ dst oF => fin dst oF), (· + lfin), opReq, extra⟩
    io.OK w enc B ∧ InlineOp.OKT w enc B io :=
  unaryDetBT4_both fin lfin hfl extra fun {_ι} {spec} _ _ {M} p dst room oF hb v hrm hblk =>
    detBT4_param_wit hblk (smallP_of_maxFields_le le_rfl) (qfree_of_check (hqf dst oF))
      (fun c => (c.queries, rfp c, rhp c, mm c))
      fun ⟨q0, fp, hp, m0⟩ ⟨_, ⟨⟨hdr, hb0, hbh, hfit⟩, hR⟩, heq⟩ => by
        simp only [Prod.mk.injEq] at heq; obtain ⟨_, hfp, hhp, hm⟩ := heq
        simp only [hfp, hhp, hm] at hdr hbh hfit hR
        exact (hBody (spec := spec) (M := M) p dst room oF hb q0 fp hp m0 v hrm hblk hdr hb0 hbh hfit hR).mono
          (fun _ ⟨_, h⟩ => by simpa [Prod.mk.injEq] using h)
          (fun _ _ _ ⟨_, h⟩ hp' => by simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact hp')
          le_rfl (fun _ _ ⟨_, h⟩ => by simp only [Prod.mk.injEq] at h; rw [h.2.2.1]) le_rfl

structure ConvSpec (enc : Enc S) (o : O.Op) where
  b : S.Base
  c : S.Base
  n : Nat
  hdom : O.dom o = .base b
  hcod : O.cod o = .base c
  len_eq : ∀ x, (enc b x).length = 8 * n
  eval_eq : ∀ x, enc c (castCodBase hcod (O.eval o (uncastDomBase hdom x))) = frameF n (fun j => (enc b x).getD j false)

@[expose] def codeConv (w n : Nat) (ga : Gen) (la : Nat) : Gen := codeUn ga la (fun _ dst oF => convFin w n dst oF)
@[expose] def convOp (w : Nat) {enc : Enc S} {o : O.Op} (sp : ConvSpec enc o) : InlineOp O o :=
  ⟨codeConv w sp.n, (· + 71), opReq, fun _ => convExtra sp.n⟩

private theorem convOp_both (w B : Nat) (hw : 16 ≤ w) {enc : Enc S} {o : O.Op} (sp : ConvSpec enc o) :
    (convOp w sp).OK w enc B ∧ InlineOp.OKT w enc B (convOp w sp) :=
  unaryDetBT4_both (convFin w sp.n) 71 (convFin_length w sp.n) (fun _ => convExtra sp.n)
    fun {ι} {spec} _ _ {M} p dst room oF hb v hrm hblk => by
      let x := castDomBase sp.hdom v
      have hval : enc sp.c (castCodBase sp.hcod (O.eval o v)) = frameF sp.n (fun j => (enc sp.b x).getD j false) := by
        rw [← uncast_cast_base sp.hdom v]; exact sp.eval_eq x
      have hWl := wordsFor_le_self (w := w) (L := 9 * sp.n + 1) (by omega)
      refine (convFin_detBT4 (spec := spec) (M := M) sp.n (enc sp.b x) (sp.len_eq x) hb dst room oF
        (maxFields (convFin w sp.n dst oF)) hrm hw hblk le_rfl).mono
        (fun _ ⟨h1, hR⟩ => ⟨h1, ((repr_cast_base sp.hdom v _).mp hR).2.2⟩)
        (fun c _ _ ⟨⟨_, hb0, hbh, hfit⟩, _⟩ ⟨hq, hfp, hhp, hmem, hdst, hblob⟩ => ?_) le_rfl (fun _ _ _ => le_rfl) le_rfl
      refine ⟨hq, finPost_cast_base sp.hcod (O.eval o v) c _ ⟨hfp, by rw [hhp]; omega, by rw [hhp]; unfold convExtra; omega, hmem, ?_⟩⟩
      show 0 < _ ∧ Fits w _ ∧ BlobAt w _ hb _ _ _
      rw [hdst, hval, frameF_length]; unfold convExtra at hfit; exact ⟨by omega, fits_mono hfit (by omega), hblob⟩

theorem convOp_OK (w B : Nat) (hw : 16 ≤ w) {enc : Enc S} {o : O.Op} (sp : ConvSpec enc o) :
    (convOp w sp).OK w enc B := (convOp_both w B hw sp).1
theorem convOp_OKT (w B : Nat) (hw : 16 ≤ w) {enc : Enc S} {o : O.Op} (sp : ConvSpec enc o) :
    InlineOp.OKT w enc B (convOp w sp) := (convOp_both w B hw sp).2

end Generic

section Wide

theorem bits_le_ten {v : Nat} (h : v < 1024) : bits v ≤ 10 := by
  unfold bits; rcases Nat.eq_zero_or_pos v with rfl | hv; simp
  have := Nat.log_lt_of_lt_pow (b := 2) (by omega : v ≠ 0) (show v < 2 ^ 10 by omega); omega

theorem wideSum_append_small {N : Nat} (hN : 15 ≤ N) {a b : List Instr} (ha : SmallP N a) :
    wideSum N (a ++ b) = wideSum N b := by rw [wideSum_append, wideSum_of_smallP hN ha, Nat.zero_add]

theorem genW_conv {N w n : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hw : 0 < w) (hn : n ≤ 64)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeConv w n ga la) (la + 71) (opReq ra) (La + 88) :=
  genW_un (rf := 2) hA (fun _ dst oF hd ho => ⟨convFin_length w n dst oF, by
    have _ := wordsFor_le_self (w := w) (L := 9 * n + 1) hw; have _ := bits_le_ten (v := 9 * n + 1) (by omega)
    have _ := bits_le_ten (v := wordsFor w (9 * n + 1) + 1) (by omega)
    have _ := bits_le_ten (v := 511) (by decide); have _ := bits_le_ten (v := 8 * n) (by omega); widesum_auto⟩) le_rfl

end Wide

section Table

theorem encode_ofFn_extract {k : Nat} (v : BitVec k) (n : Nat) :
    BitCodec.encode (List.ofFn fun j : Fin n => v.extractLsb' (8 * j.val) 8) =
      frameF n (fun j => (BitCodec.encode v).getD j false) := by
  simpa using encode_bytes_frameF (List.ofFn fun j : Fin n => v.extractLsb' (8 * j.val) 8)
    (fun j => (BitCodec.encode v).getD j false) fun j hj i hi => by
      rw [List.getElem_ofFn, BitVec.getLsbD_extractLsb', ← encode_bv_getD]; simp [hi]

theorem ofU8_word256ToBytes (v : BitVec 256) :
    ofU8 (SignalPqxdh.word256ToBytes v) = List.ofFn fun j : Fin 32 => v.extractLsb' (8 * j.val) 8 := by
  unfold SignalPqxdh.word256ToBytes ofU8; rw [List.map_ofFn]
  congr 1; funext j; exact BitVec.eq_of_toNat_eq (by simp [BitVec.extractLsb'_toNat])

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

@[expose] def atomicConvTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .bv128ToBytes16 => some (convOp (O := atomicPureOps ℓ Pt) (enc := sE) w
      ⟨.bv128, .bytes 16, 16, rfl, rfl, encode_bv_length (k := 128), fun x => encode_ofFn_extract (k := 128) x 16⟩)
  | .bv256ToBytes32 => some (convOp (O := atomicPureOps ℓ Pt) (enc := sE) w
      ⟨.bv256, .bytes 32, 32, rfl, rfl, encode_bv_length (k := 256), fun x => encode_ofFn_extract (k := 256) x 32⟩)
  | .bv512ToBytes64 => some (convOp (O := atomicPureOps ℓ Pt) (enc := sE) w
      ⟨.bv512, .bytes 64, 64, rfl, rfl, encode_bv_length (k := 512), fun x => encode_ofFn_extract (k := 512) x 64⟩)
  | .bv256ToPbytes32 => some (convOp (O := atomicPureOps ℓ Pt) (enc := sE) w
      ⟨.bv256, .pbytes 32, 32, rfl, rfl, encode_bv_length (k := 256), fun x => by
        show BitCodec.encode (SignalPqxdh.word256ToBytes x) = _
        rw [← encode_ofU8, ofU8_word256ToBytes]; exact encode_ofFn_extract (k := 256) x 32⟩)
  | .bv512ToPbytes64 => some (convOp (O := atomicPureOps ℓ Pt) (enc := sE) w
      ⟨.bv512, .pbytes 64, 64, rfl, rfl, encode_bv_length (k := 512), fun x => by
        show BitCodec.encode (toU8 (CryptoVerification.LibsignalSpqrV1.coinBytes x)) = _
        rw [encode_toU8]; exact encode_ofFn_extract (k := 512) x 64⟩)
  | _ => none

private theorem atomicConvTbl_both (w B : Nat) (hw : 16 ≤ w) {o : AtomicPureOp}
    {io : InlineOp (atomicPureOps ℓ Pt) o} (h : atomicConvTbl ℓ Pt w o = some io) :
    io.OK w sE B ∧ InlineOp.OKT w sE B io := by
  cases o with
  | bv128ToBytes16 | bv256ToBytes32 | bv512ToBytes64 | bv256ToPbytes32 | bv512ToPbytes64 =>
    cases h; exact convOp_both w B hw _
  | _ => cases h

theorem atomicConvTbl_OK (w B : Nat) (hw : 16 ≤ w) : (atomicConvTbl ℓ Pt w).OK w sE B :=
  fun _ _ h => (atomicConvTbl_both ℓ Pt w B hw h).1
theorem atomicConvTbl_OKT (w B : Nat) (hw : 16 ≤ w) : InlineTbl.OKT w sE B (atomicConvTbl ℓ Pt w) :=
  fun _ _ h => (atomicConvTbl_both ℓ Pt w B hw h).2

theorem atomicConvTbl_covers_bv128ToBytes16 (w : Nat) : (atomicConvTbl ℓ Pt w).Covers .bv128ToBytes16 := Option.some_ne_none _
theorem atomicConvTbl_covers_bv256ToBytes32 (w : Nat) : (atomicConvTbl ℓ Pt w).Covers .bv256ToBytes32 := Option.some_ne_none _
theorem atomicConvTbl_covers_bv512ToBytes64 (w : Nat) : (atomicConvTbl ℓ Pt w).Covers .bv512ToBytes64 := Option.some_ne_none _
theorem atomicConvTbl_covers_bv256ToPbytes32 (w : Nat) : (atomicConvTbl ℓ Pt w).Covers .bv256ToPbytes32 := Option.some_ne_none _
theorem atomicConvTbl_covers_bv512ToPbytes64 (w : Nat) : (atomicConvTbl ℓ Pt w).Covers .bv512ToPbytes64 := Option.some_ne_none _

theorem atomicConvTbl_bnd (w : Nat) (hw : 16 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicConvTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 71 N (fun _ => 88) :=
  TblBnd.of_entry fun o _ h => by
    cases o with
    | bv128ToBytes16 | bv256ToBytes32 | bv512ToBytes64 | bv256ToPbytes32 | bv512ToPbytes64 =>
      cases h
      exact ⟨fun _ => le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right _ _),
        fun ra => by show max 2 (ra + 1) ≤ ra + 7; omega, fun _ => le_rfl,
        fun ga la ra La hA => by rw [Nat.add_comm]; exact genW_conv hN hwN (by omega) (Nat.le_of_ble_eq_true rfl) ga la ra La hA⟩
    | _ => cases h

end Table
end Computational.Proofs.WordRAM.Compile.InlineConvOps
