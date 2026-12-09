/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BytesOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.AppendLoop -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineConvOps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-! # Inline byte-string `cons` / `takeK` / `take` / `drop` / `cat` entries (lane L1c) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineBytesOps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp atomicSig atomicPureOps bits)
open RamLib.Spec (BlockAt)
open Interface (numRegs regHp regFp Repr BlobAt)
open Compose (FinPost)
open ExprCompile (Gen GenOK codeUn)
open CodeSizeCompile (SmallP GenW genW_un)
open MacroWord.Nav (fits_mono)
open MacroExt (opReq)
open MacroWord.Ser (sEnc det_param)
open MacroExtDet (DetB det_vac)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open CodeSizeDepth (genW_mono_L)
open Templates.FinVal (castDomBase)
open Templates.ConvFin (wordsFor_le_self)
open InlineConvOps (castCodBase bits_le_ten repr_cast_base finPost_cast_base unaryDetBT4_both)
open Templates.BitCopy (xF)
open Templates.BytesFin (ProPre TailPost)
open Templates.BytesOps (consFin takeKFin dropFin takeFin consFin_length takeKFin_length dropFin_length
  takeFin_length cons_detBT4 takeK_detBT4 sliceNB_detBT4 enc_len)
open Templates.AppendLoop (catFin2 catFin2_length cat2_detBT4)
open Touched.Basic (InlineOp.OKT InlineTbl.OKT)
open RamSymExec.DetBT4 (DetBT4Ex maxFields smallP_of_maxFields_le qfree_of_check detBT4_param_wit)

local notation "Cfg" => RAMCfg numRegs
local notation "Instr" => RAMInstr numRegs
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

@[expose] def bx (n : Nat) : Nat := 38 * n + 66

section Generic

variable {S : Sig} {O : Ops S}

@[expose] def castNB {ta : Ty S} {b : S.Base} (h : ta = .prod .nat (.base b)) (v : ta.denote) : Nat × S.den b := by cases h; exact v
@[expose] def castBB {ta : Ty S} {b₁ b₂ : S.Base} (h : ta = .prod (.base b₁) (.base b₂)) (v : ta.denote) : S.den b₁ × S.den b₂ := by cases h; exact v

private theorem repr_cast_nb {w hb hp : Nat} {enc : Enc S} {mem : Nat → Nat} {ta : Ty S} {b : S.Base}
    (h : ta = .prod .nat (.base b)) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔ Repr w enc hb hp mem (.prod .nat (.base b)) (castNB h v) x := by cases h; rfl

theorem repr_cast_bb {w hb hp : Nat} {enc : Enc S} {mem : Nat → Nat} {ta : Ty S} {b₁ b₂ : S.Base}
    (h : ta = .prod (.base b₁) (.base b₂)) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔ Repr w enc hb hp mem (.prod (.base b₁) (.base b₂)) (castBB h v) x := by cases h; rfl

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

theorem det_lift {o len t : Nat} (Pre : Cfg → Prop) (Q : Cfg → Cfg → Prop)
    (h : ∀ q0 fp hp m0 f0, (∃ c, ProPre fp hp m0 q0 f0 c ∧ Pre c) →
      ∃ g, DetB (spec := spec) w M p o len (ProPre fp hp m0 q0 f0) g Q t) :
    ∃ g, DetB (spec := spec) w M p o len Pre g Q t := by
  refine det_param Pre (fun c => (c.queries, rfp c, rhp c, mm c, c.data.regs xF))
    (fun a c => ProPre a.2.1 a.2.2.1 a.2.2.2.1 a.1 a.2.2.2.2 c ∧ Pre c) Q (fun _ hc => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hc⟩) fun a => ?_
  by_cases hV : ∃ c, ProPre a.2.1 a.2.2.1 a.2.2.2.1 a.1 a.2.2.2.2 c ∧ Pre c
  · obtain ⟨g, hg⟩ := h _ _ _ _ _ hV; exact ⟨g, hg.mono' (fun _ hc => hc.1) (fun _ _ _ hq _ => hq) le_rfl⟩
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) o len t id Q).mono' (fun c hc => hV ⟨c, hc⟩) (fun _ _ _ hq _ => hq) le_rfl⟩

theorem finPost_of_tail {enc : Enc S} {t : Ty S} {cb : S.Base}
    (h : t = .base cb) (v : t.denote) {fp hp hb dst q0 f0 L k : Nat} {m0 : Nat → Nat} {bs : List Bool}
    {c c' : Cfg} (hbs : enc cb (castCodBase h v) = bs) (hL : bs.length = L) (hw : 0 < w)
    (hk : L + 1 ≤ k) (hb0 : 0 < hb) (hbh : hb ≤ hp) (hfL : Fits w L)
    (hc : ProPre fp hp m0 q0 f0 c) (hT : TailPost w fp hp hb dst m0 q0 L bs c') :
    c'.queries = c.queries ∧ FinPost w enc t hb dst k v c c' := by
  obtain ⟨hq, hfp, hhp, hm, -⟩ := hc; obtain ⟨hq', hfp', hhp', hmem, hdst, hblob⟩ := hT
  have hWl := wordsFor_le_self (w := w) (L := L) hw
  refine ⟨by rw [hq', hq], finPost_cast_base h v c c' ⟨by rw [hfp', hfp], by rw [hhp', hhp]; omega,
    by rw [hhp', hhp]; omega, fun a ha hne => by rw [hm]; rw [hhp] at ha; rw [hfp] at hne; exact hmem a ha hne, ?_⟩⟩
  show 0 < _ ∧ Fits w _ ∧ BlobAt w _ hb _ _ _; rw [hfp, hdst, hhp', hbs]; exact ⟨by omega, hL ▸ hfL, hblob⟩

theorem proPre_both {w B : Nat} {enc : Enc S} {o : O.Op}
    (fin : Nat → Nat → List Instr) (lfin : Nat) (hfl : ∀ dst oF, (fin dst oF).length = lfin)
    (hqf : ∀ dst oF, RamSymExec.DetBT4.qfreeCheck (fin dst oF) = true) (extra : (O.dom o).denote → Nat)
    (hBody : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
      {M : RAMMacros} (p : RAMProgram numRegs) (dst room oF hb q0 fp hp f0 : Nat) (m0 : Nat → Nat) (v : (O.dom o).denote),
      2 ≤ room → BlockAt p oF (fin dst oF) → 0 < hb → fp + dst + room ≤ hb → hb ≤ hp →
      Fits w (hp + extra v) → Repr w enc hb hp m0 (O.dom o) v (m0 (fp + (dst + 1))) →
      DetBT4Ex (spec := spec) w M p oF (fin dst oF) (maxFields (fin dst oF)) (ProPre fp hp m0 q0 f0)
        (fun c c' => c'.queries = c.queries ∧ FinPost w enc (O.cod o) hb dst (extra v) (O.eval o v) c c')
        (extra v) (fun _ => hp + extra v)) :
    let io : InlineOp O o := ⟨fun ga la => codeUn ga la (fun _ dst oF => fin dst oF), (· + lfin), opReq, extra⟩
    io.OK w enc B ∧ InlineOp.OKT w enc B io :=
  unaryDetBT4_both fin lfin hfl extra fun {ι} {spec} _ _ {M} p dst room oF hb v hrm hblk =>
    detBT4_param_wit hblk (smallP_of_maxFields_le le_rfl) (qfree_of_check (hqf dst oF))
      (fun c => (c.queries, rfp c, rhp c, mm c, c.data.regs xF))
      fun ⟨q0, fp, hp, m0, f0⟩ ⟨_, ⟨⟨hdr, hb0, hbh, hfit⟩, hR⟩, heq⟩ => by
        simp only [Prod.mk.injEq] at heq; obtain ⟨_, hfp0, hhp0, hm0, _⟩ := heq
        simp only [hfp0, hhp0, hm0] at hdr hbh hfit hR
        exact (hBody (spec := spec) (M := M) p dst room oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR).mono
          (fun _ ⟨_, heq'⟩ => by simp only [Prod.mk.injEq] at heq'; exact ⟨heq'.1, heq'.2.1, heq'.2.2.1, heq'.2.2.2.1, heq'.2.2.2.2⟩)
          (fun _ _ _ _ h => h) le_rfl (fun _ _ ⟨_, heq'⟩ => by simp only [Prod.mk.injEq] at heq'; rw [heq'.2.2.1]) le_rfl

end Generic

section Entries

variable {S : Sig} {O : Ops S}

structure TakeSpec (enc : Enc S) (o : O.Op) where
  b : S.Base
  c : S.Base
  k : Nat
  bl : S.den b → List (BitVec 8)
  hdom : O.dom o = .base b
  hcod : O.cod o = .base c
  enc_eq : ∀ x, enc b x = BitCodec.encode (bl x)
  eval_eq : ∀ v, enc c (castCodBase hcod (O.eval o v)) = BitCodec.encode ((bl (castDomBase hdom v)).take k)

structure DropSpec (enc : Enc S) (o : O.Op) where
  b : S.Base
  c : S.Base
  bl : S.den b → List (BitVec 8)
  hdom : O.dom o = .prod .nat (.base b)
  hcod : O.cod o = .base c
  enc_eq : ∀ x, enc b x = BitCodec.encode (bl x)
  eval_eq : ∀ v, enc c (castCodBase hcod (O.eval o v)) = BitCodec.encode ((bl (castNB hdom v).2).drop (castNB hdom v).1)

structure CatSpec (enc : Enc S) (o : O.Op) where
  b₁ : S.Base
  b₂ : S.Base
  c : S.Base
  bl₁ : S.den b₁ → List (BitVec 8)
  bl₂ : S.den b₂ → List (BitVec 8)
  hdom : O.dom o = .prod (.base b₁) (.base b₂)
  hcod : O.cod o = .base c
  enc_eq₁ : ∀ x, enc b₁ x = BitCodec.encode (bl₁ x)
  enc_eq₂ : ∀ x, enc b₂ x = BitCodec.encode (bl₂ x)
  eval_eq : ∀ v, enc c (castCodBase hcod (O.eval o v)) = BitCodec.encode (bl₁ (castBB hdom v).1 ++ bl₂ (castBB hdom v).2)

variable {enc : Enc S} {o : O.Op}

@[expose] def TakeSpec.src (sp : TakeSpec enc o) (v : (O.dom o).denote) : Nat := (sp.bl (castDomBase sp.hdom v)).length
@[expose] def DropSpec.src (sp : DropSpec enc o) (v : (O.dom o).denote) : Nat := (sp.bl (castNB sp.hdom v).2).length
@[expose] def CatSpec.src (sp : CatSpec enc o) (v : (O.dom o).denote) : Nat :=
  (sp.bl₁ (castBB sp.hdom v).1).length + (sp.bl₂ (castBB sp.hdom v).2).length

@[expose] def capK (w k : Nat) : Nat := min k (2 ^ w - 1)
@[expose] def takeOp (w : Nat) (sp : TakeSpec enc o) : InlineOp O o :=
  ⟨fun ga la => codeUn ga la (fun _ dst oF => takeKFin w (capK w sp.k) dst oF), (· + 77), opReq, fun v => bx (sp.src v)⟩
@[expose] def dropOp (w : Nat) (sp : DropSpec enc o) : InlineOp O o :=
  ⟨fun ga la => codeUn ga la (fun _ dst oF => dropFin w dst oF), (· + 79), opReq, fun v => bx (sp.src v)⟩
@[expose] def catOp (w : Nat) (sp : CatSpec enc o) : InlineOp O o :=
  ⟨fun ga la => codeUn ga la (fun _ dst oF => catFin2 w dst oF), (· + 87), opReq, fun v => bx (sp.src v)⟩

theorem take_capK {w k : Nat} (xs : List (BitVec 8)) (h : xs.length < 2 ^ w) : xs.take (capK w k) = xs.take k := by
  unfold capK; rcases Nat.le_total k (2 ^ w - 1) with hk | hk
  · rw [Nat.min_eq_left hk]
  · rw [Nat.min_eq_right hk, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

theorem fits_capK {w k : Nat} : Fits w (capK w k) := by
  unfold capK Fits; have := Nat.min_le_right k (2 ^ w - 1); have := Nat.two_pow_pos w; omega

private theorem finish_tail {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    {oF N_sm t t' fp hp hb dst q0 f0 L B0 : Nat} {m0 : Nat → Nat} {code : List Instr}
    {bs : List Bool} {cb : S.Base} (hcod : O.cod o = .base cb) (v : (O.dom o).denote)
    (hw : 0 < w) (hev : enc cb (castCodBase hcod (O.eval o v)) = bs) (hL : bs.length = L)
    (hk : L + 1 ≤ t') (hb0 : 0 < hb) (hbh : hb ≤ hp) (hfL : Fits w L) (ht : t ≤ t')
    (hg : DetBT4Ex (spec := spec) w M p oF code N_sm (ProPre fp hp m0 q0 f0)
      (fun _ c' => TailPost w fp hp hb dst m0 q0 L bs c') t (fun _ => B0)) :
    DetBT4Ex (spec := spec) w M p oF code N_sm (ProPre fp hp m0 q0 f0)
      (fun c c' => c'.queries = c.queries ∧ FinPost w enc (O.cod o) hb dst t' (O.eval o v) c c') t' (fun _ => B0) :=
  let ⟨g, hg⟩ := hg
  ⟨g, hg.mono' (fun _ h => h) (fun _ _ hc hT => finPost_of_tail hcod _ hev hL hw hk hb0 hbh hfL hc hT) ht⟩

private theorem consOp_both {w B : Nat} (hw : 16 ≤ w) {b cb : S.Base} (c8 : BitVec 8)
    (bl : S.den b → List (BitVec 8)) (hdom : O.dom o = .base b) (hcod : O.cod o = .base cb)
    (enc_eq : ∀ x, enc b x = BitCodec.encode (bl x))
    (eval_eq : ∀ v, enc cb (castCodBase hcod (O.eval o v)) = BitCodec.encode (c8 :: bl (castDomBase hdom v)))
    {extra : (O.dom o).denote → Nat} (hex : extra = fun v => bx (bl (castDomBase hdom v)).length) :
    let io : InlineOp O o := ⟨fun ga la => codeUn ga la (fun _ dst oF => consFin w c8 dst oF), (· + 74), opReq, extra⟩
    io.OK w enc B ∧ InlineOp.OKT w enc B io := by
  subst hex
  exact proPre_both (consFin w c8) 74 (consFin_length w c8) (fun _ _ => rfl) _
    fun {_} {spec} _ _ {M} p dst _ oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR => by
      obtain ⟨-, -, hblob⟩ := (repr_cast_base hdom v _).mp hR; rw [enc_eq] at hblob
      set xs := bl (castDomBase hdom v) with hxs; dsimp only [bx] at hfit ⊢
      have _ := Nat.div_le_self (9 * xs.length + 9) w; have _ := Nat.div_le_self (9 + 9 * xs.length) w
      exact finish_tail hcod v (by omega) (eval_eq v) (by rw [← hxs, enc_len, List.length_cons]; omega)
        (by omega) hb0 hbh (fits_mono hfit (by omega)) (by omega)
        (cons_detBT4 (spec := spec) (M := M) dst oF (hp + (38 * xs.length + 66)) c8 hblk fp hp hb _ m0 q0 f0 xs hw rfl hblob
          (by omega) hbh (fits_mono hfit (by omega)) (fits_mono hfit (by omega)) (by omega))

private theorem takeOp_both (w B : Nat) (hw : 16 ≤ w) (sp : TakeSpec enc o) :
    (takeOp w sp).OK w enc B ∧ InlineOp.OKT w enc B (takeOp w sp) :=
  proPre_both (takeKFin w (capK w sp.k)) 77 (takeKFin_length w (capK w sp.k)) (fun _ _ => rfl) (fun v => bx (sp.src v))
    fun {_} {spec} _ _ {M} p dst _ oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR => by
      obtain ⟨-, -, hblob⟩ := (repr_cast_base sp.hdom v _).mp hR; rw [sp.enc_eq] at hblob
      set xs := sp.bl (castDomBase sp.hdom v) with hxs; dsimp only [bx, TakeSpec.src] at hfit ⊢; rw [← hxs] at hfit ⊢
      have _ := Nat.div_le_self (9 * xs.length) w; have hfL : Fits w (9 * xs.length + 1) := fits_mono hfit (by omega)
      have htk := takeK_detBT4 (spec := spec) (M := M) dst oF (capK w sp.k) (hp + (38 * xs.length + 66)) hblk fp hp hb _ m0 q0 f0 xs hw rfl hblob
        (by omega) hbh hfL fits_capK (fits_mono hfit (by omega)) (by omega)
      rw [take_capK xs (by unfold Fits at hfL; omega)] at htk
      have : (xs.take sp.k).length ≤ xs.length := by rw [List.length_take]; omega
      exact finish_tail sp.hcod v (by omega) (sp.eval_eq v) (by rw [← hxs, enc_len])
        (by omega) hb0 hbh (fits_mono hfit (by omega)) (by omega) htk

private theorem nbOp_both {w B : Nat} (hw : 16 ≤ w) {b cb : S.Base} (bl : S.den b → List (BitVec 8))
    (hdom : O.dom o = .prod .nat (.base b)) (hcod : O.cod o = .base cb)
    (enc_eq : ∀ x, enc b x = BitCodec.encode (bl x)) (isDrop : Bool)
    (hev : ∀ v, enc cb (castCodBase hcod (O.eval o v)) =
      BitCodec.encode (if isDrop then (bl (castNB hdom v).2).drop (castNB hdom v).1
        else (bl (castNB hdom v).2).take (castNB hdom v).1))
    {extra : (O.dom o).denote → Nat} (hex : extra = fun v => bx (bl (castNB hdom v).2).length) :
    let fin : Nat → Nat → List Instr := fun dst oF => if isDrop then dropFin w dst oF else takeFin w dst oF
    let io : InlineOp O o := ⟨fun ga la => codeUn ga la (fun _ dst oF => fin dst oF), (· + 79), opReq, extra⟩
    io.OK w enc B ∧ InlineOp.OKT w enc B io := by
  subst hex
  have hfl : ∀ dst oF, (if isDrop then dropFin w dst oF else takeFin w dst oF).length = 79 :=
    fun dst oF => by cases isDrop <;> [exact takeFin_length w dst oF; exact dropFin_length w dst oF]
  have hqf : ∀ dst oF, RamSymExec.DetBT4.qfreeCheck (if isDrop then dropFin w dst oF else takeFin w dst oF) = true :=
    fun _ _ => by cases isDrop <;> rfl
  exact proPre_both (fun dst oF => if isDrop then dropFin w dst oF else takeFin w dst oF) 79 hfl hqf _
    fun {_ι} {spec} _ _ {M} p dst _ oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR => by
      obtain ⟨-, -, hvp, ⟨hnv, hfn⟩, -, -, hblob⟩ := (repr_cast_nb hdom v _).mp hR; rw [enc_eq] at hblob
      set xs := bl (castNB hdom v).2 with hxs; dsimp only [bx] at hfit ⊢
      have _ := Nat.div_le_self (9 * xs.length) w
      have hlen : (if isDrop then xs.drop (castNB hdom v).1 else xs.take (castNB hdom v).1).length ≤ xs.length := by
        cases isDrop <;> simp
      exact finish_tail (t := xs.length * 38 + 42) hcod v (by omega) (hev v) (by rw [← hxs, enc_len])
        (by omega) hb0 hbh (fits_mono hfit (by omega)) (by omega)
        (sliceNB_detBT4 (spec := spec) (M := M) isDrop dst oF (hp + (38 * xs.length + 66)) hblk fp hp hb _ (castNB hdom v).1 _ m0 q0 f0 xs hw
          rfl hnv rfl hvp hblob (by omega) hbh (fits_mono hfit (by omega)) hfn (fits_mono hfit (by omega)) (by omega))

private theorem dropOp_both (w B : Nat) (hw : 16 ≤ w) (sp : DropSpec enc o) :
    (dropOp w sp).OK w enc B ∧ InlineOp.OKT w enc B (dropOp w sp) :=
  nbOp_both hw sp.bl sp.hdom sp.hcod sp.enc_eq true sp.eval_eq rfl

private theorem catOp_both (w B : Nat) (hw : 16 ≤ w) (sp : CatSpec enc o) :
    (catOp w sp).OK w enc B ∧ InlineOp.OKT w enc B (catOp w sp) :=
  proPre_both (catFin2 w) 87 (catFin2_length w) (fun _ _ => rfl) (fun v => bx (sp.src v))
    fun {_ι} {spec} _ _ {M} p dst _ oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR => by
      obtain ⟨-, -, hvp, ⟨-, -, hbx⟩, -, -, hby⟩ := (repr_cast_bb sp.hdom v _).mp hR
      rw [sp.enc_eq₁] at hbx; rw [sp.enc_eq₂] at hby
      set xs := sp.bl₁ (castBB sp.hdom v).1 with hxs; set ys := sp.bl₂ (castBB sp.hdom v).2 with hys
      dsimp only [bx, CatSpec.src] at hfit ⊢; rw [← hxs, ← hys] at hfit ⊢; have _ := Nat.div_le_self (9 * (xs.length + ys.length)) w
      exact finish_tail sp.hcod v (by omega) (sp.eval_eq v) (by rw [← hxs, ← hys, enc_len, List.length_append])
        (by rw [List.length_append]; omega) hb0 hbh (fits_mono hfit (by rw [List.length_append]; omega)) (by omega)
        (cat2_detBT4 (spec := spec) (M := M) dst oF (hp + (38 * (xs.length + ys.length) + 66)) hblk fp hp hb _ _ _ m0 q0 f0 xs ys hw rfl rfl rfl
          hvp hbx hby (by omega) hbh (fits_mono hfit (by omega)) (fits_mono hfit (by omega)) (by omega))

theorem gen_take {w B : Nat} {M : RAMMacros} {Γ : List (Ty S)} (hw : 16 ≤ w) (sp : TakeSpec enc o)
    (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat) (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeUn ga la (fun _ dst oF => takeKFin w (capK w sp.k) dst oF)) (la + 77) (opReq ra)
      (fun ρ => Xa ρ + bx (sp.src (a.eval ρ))) (Expr.op o a) :=
  (takeOp_both w B hw sp).1 (M := M) (Γ := Γ) a ga la ra Xa hA

end Entries

section Wide

open Templates.BlobCopy (setupCode tailCode)

theorem sp_setup {N w : Nat} (hwN : w ≤ N) (hN : 15 ≤ N) : SmallP N (setupCode w) := by smallp_auto
theorem sp_tail {N oL dst : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) (ho : oL + 38 ≤ N) : SmallP N (tailCode oL dst) := by smallp_auto

theorem genW_cons {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (c : BitVec 8) (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeUn ga la (fun _ dst oF => consFin w c dst oF)) (la + 74) (opReq ra) (La + 22) :=
  genW_un (rf := 2) hA (fun _ dst oF hd ho => ⟨consFin_length w c dst oF, by
    have _ := bits_le_ten (v := 1 + 2 * c.toNat) (by have := c.isLt; omega); widesum_auto⟩) le_rfl

theorem genW_take {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (k : Nat) (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeUn ga la (fun _ dst oF => takeKFin w (capK w k) dst oF)) (la + 77) (opReq ra) (La + (2 * bits (capK w k) + 2)) :=
  genW_un (rf := 2) hA (fun _ dst oF hd ho => ⟨takeKFin_length w _ dst oF, by widesum_auto⟩) le_rfl

theorem genW_drop {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeUn ga la (fun _ dst oF => dropFin w dst oF)) (la + 79) (opReq ra) (La + 0) :=
  genW_un (rf := 2) hA (fun _ dst oF hd ho => ⟨dropFin_length w dst oF, by rw [show CodeSize.wideSum N (dropFin w dst oF) = 0 by widesum_auto]⟩) le_rfl

theorem genW_takeN {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeUn ga la (fun _ dst oF => takeFin w dst oF)) (la + 79) (opReq ra) (La + 0) :=
  genW_un (rf := 2) hA (fun _ dst oF hd ho => ⟨takeFin_length w dst oF, by rw [show CodeSize.wideSum N (takeFin w dst oF) = 0 by widesum_auto]⟩) le_rfl

theorem genW_cat {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeUn ga la (fun _ dst oF => catFin2 w dst oF)) (la + 87) (opReq ra) (La + 0) :=
  genW_un (rf := 2) hA (fun _ dst oF hd ho => ⟨catFin2_length w dst oF, by rw [show CodeSize.wideSum N (catFin2 w dst oF) = 0 by widesum_auto]⟩) le_rfl

end Wide

section Table

open CryptoVerification.E2E (ofU8)
open InlineWordOps (encode_ofU8)

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

theorem enc_ofU8_eq {xs : List UInt8} {ys : List (BitVec 8)} (h : ofU8 xs = ys) :
    BitCodec.encode xs = BitCodec.encode ys := (encode_ofU8 xs).symm.trans (congrArg BitCodec.encode h)

@[expose] def pbytesTakeKSpec (n k : ℕ+) : TakeSpec (O := atomicPureOps ℓ Pt) sE (.pbytesTakeK n k) :=
  ⟨.pbytes n, .pbytes k, k, ofU8, rfl, rfl, fun x => (encode_ofU8 x).symm, fun _ => enc_ofU8_eq List.map_take⟩
@[expose] def bytesTakeKSpec (n k : ℕ+) : TakeSpec (O := atomicPureOps ℓ Pt) sE (.bytesTakeK n k) :=
  ⟨.bytes n, .bytes k, k, id, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
@[expose] def bytesDropSpec (n : ℕ+) : DropSpec (O := atomicPureOps ℓ Pt) sE (.bytesDrop n) :=
  ⟨.bytes n, .bytes n, id, rfl, rfl, fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
@[expose] def bytesCatSpec (m n : ℕ+) : CatSpec (O := atomicPureOps ℓ Pt) sE (.bytesCat m n) :=
  ⟨.bytes m, .bytes n, .bytes (m + n), id, id, rfl, rfl, fun _ => rfl, fun _ => rfl, fun ⟨_, _⟩ => rfl⟩

@[expose] def atomicBytesTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .pbytesCons b _ => some ⟨fun ga la => codeUn ga la (fun _ dst oF => consFin w b.toBitVec dst oF), (· + 74), opReq, fun v => bx (ofU8 v).length⟩
  | .bytesCons b _ => some ⟨fun ga la => codeUn ga la (fun _ dst oF => consFin w b dst oF), (· + 74), opReq, fun v => bx v.length⟩
  | .pbytesTakeK n k => some (takeOp w (pbytesTakeKSpec ℓ Pt n k))
  | .bytesTakeK n k => some (takeOp w (bytesTakeKSpec ℓ Pt n k))
  | .pbytesTake _ => some ⟨fun ga la => codeUn ga la (fun _ dst oF => takeFin w dst oF), (· + 79), opReq, fun v => bx (ofU8 v.2).length⟩
  | .bytesTake _ => some ⟨fun ga la => codeUn ga la (fun _ dst oF => takeFin w dst oF), (· + 79), opReq, fun v => bx v.2.length⟩
  | .pbytesDrop n => some (dropOp (enc := sE) w ⟨.pbytes n, .pbytes n, ofU8, rfl, rfl, fun x => (encode_ofU8 x).symm, fun ⟨_, _⟩ => enc_ofU8_eq List.map_drop⟩)
  | .bytesDrop n => some (dropOp w (bytesDropSpec ℓ Pt n))
  | .pbytesCat m n => some (catOp (enc := sE) w ⟨.pbytes m, .pbytes n, .pbytes (m + n), ofU8, ofU8, rfl, rfl, fun x => (encode_ofU8 x).symm, fun x => (encode_ofU8 x).symm, fun ⟨_, _⟩ => enc_ofU8_eq List.map_append⟩)
  | .bytesCat m n => some (catOp w (bytesCatSpec ℓ Pt m n))
  | _ => none

private theorem atomicBytesTbl_both (w B : Nat) (hw : 16 ≤ w) {o : AtomicPureOp} {io : InlineOp (atomicPureOps ℓ Pt) o}
    (h : atomicBytesTbl ℓ Pt w o = some io) : io.OK w sE B ∧ InlineOp.OKT w sE B io := by
  cases o with
  | pbytesCons b _ => cases h; exact consOp_both (O := atomicPureOps ℓ Pt) hw b.toBitVec ofU8 (b := .pbytes _) (cb := .pbytes _) rfl rfl (fun x => (encode_ofU8 x).symm) (fun _ => enc_ofU8_eq rfl) rfl
  | bytesCons b _ => cases h; exact consOp_both (O := atomicPureOps ℓ Pt) hw b id (b := .bytes _) (cb := .bytes _) rfl rfl (fun _ => rfl) (fun _ => rfl) rfl
  | pbytesTakeK _ _ | bytesTakeK _ _ => cases h; exact takeOp_both w B hw _
  | pbytesTake n => cases h; exact nbOp_both (O := atomicPureOps ℓ Pt) (o := .pbytesTake n) hw ofU8 (b := .pbytes _) (cb := .pbytes _) rfl rfl (fun x => (encode_ofU8 x).symm) false (fun ⟨_, _⟩ => enc_ofU8_eq List.map_take) rfl
  | bytesTake n => cases h; exact nbOp_both (O := atomicPureOps ℓ Pt) (o := .bytesTake n) hw id (b := .bytes _) (cb := .bytes _) rfl rfl (fun _ => rfl) false (fun ⟨_, _⟩ => rfl) rfl
  | pbytesDrop _ | bytesDrop _ => cases h; exact dropOp_both w B hw _
  | pbytesCat _ _ | bytesCat _ _ => cases h; exact catOp_both w B hw _
  | _ => cases h

theorem atomicBytesTbl_OK (w B : Nat) (hw : 16 ≤ w) : (atomicBytesTbl ℓ Pt w).OK w sE B :=
  fun _ _ h => (atomicBytesTbl_both ℓ Pt w B hw h).1
theorem atomicBytesTbl_OKT (w B : Nat) (hw : 16 ≤ w) : InlineTbl.OKT w sE B (atomicBytesTbl ℓ Pt w) :=
  fun _ _ h => (atomicBytesTbl_both ℓ Pt w B hw h).2
theorem atomicBytesTbl_covers_pbytesCons (w : Nat) (b : UInt8) (n : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.pbytesCons b n) := Option.some_ne_none _
theorem atomicBytesTbl_covers_bytesCons (w : Nat) (b : BitVec 8) (n : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.bytesCons b n) := Option.some_ne_none _
theorem atomicBytesTbl_covers_pbytesTakeK (w : Nat) (n k : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.pbytesTakeK n k) := Option.some_ne_none _
theorem atomicBytesTbl_covers_bytesTakeK (w : Nat) (n k : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.bytesTakeK n k) := Option.some_ne_none _
theorem atomicBytesTbl_covers_pbytesDrop (w : Nat) (n : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.pbytesDrop n) := Option.some_ne_none _
theorem atomicBytesTbl_covers_bytesDrop (w : Nat) (n : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.bytesDrop n) := Option.some_ne_none _
theorem atomicBytesTbl_covers_pbytesTake (w : Nat) (n : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.pbytesTake n) := Option.some_ne_none _
theorem atomicBytesTbl_covers_bytesTake (w : Nat) (n : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.bytesTake n) := Option.some_ne_none _
theorem atomicBytesTbl_covers_pbytesCat (w : Nat) (m n : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.pbytesCat m n) := Option.some_ne_none _
theorem atomicBytesTbl_covers_bytesCat (w : Nat) (m n : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.bytesCat m n) := Option.some_ne_none _

theorem bx_le_io {n c i s : Nat} (hc : 1 ≤ c) (hi : (n + 31) / 32 + 1 ≤ i) (hs : i ≤ s) :
    bx n ≤ 1377 * c + 1377 * s := by unfold bx; omega
theorem len_ofU8 (x : List UInt8) : (ofU8 x).length = x.length := by simp only [ofU8, List.length_map]

theorem atomicBytesTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicBytesTbl ℓ Pt w o).isSome = true → (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicBytesTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v)
      7 87 N (fun o => 24 + 2 * (atomicPureOps ℓ Pt).cost o) :=
  TblBnd.of_entry fun o _ h => by
    have hreq : ∀ ra, opReq ra ≤ ra + 7 := fun _ => by simp [opReq]
    cases o with
    | pbytesCat m n | bytesCat m n =>
      cases h; refine ⟨fun v => bx_le_io (by have := m.pos; show 1 ≤ (m : Nat) + n; omega)
        (by dsimp only [catOp, CatSpec.src, castBB, bytesCatSpec, id]; (try simp only [ofU8, List.length_map])
            change (v.1.length + v.2.length + 31) / 32 + 1 ≤ (1 + ((v.1.length + 31) / 32 + 1) + ((v.2.length + 31) / 32 + 1)) + _; omega)
        (hs _ v rfl), hreq, fun _ => le_rfl, fun ga la ra La hA => genW_mono_L (genW_cat hN hwN ga la ra La hA) (by omega)⟩
    | pbytesCons _ _ | bytesCons _ _ =>
      cases h; refine ⟨fun v => bx_le_io (by show 1 ≤ _ + 1; omega)
        (by (try simp only [ofU8, List.length_map])
            change (v.length + 31) / 32 + 1 ≤ ((v.length + 31) / 32 + 1) + _; omega) (hs _ v rfl),
        hreq, fun _ => by dsimp only; omega, fun ga la ra La hA => genW_mono_L (genW_cons hN hwN _ ga la ra La hA) (by omega)⟩
    | pbytesTakeK n k | bytesTakeK n k =>
      cases h
      have hb : bits (capK w k) ≤ (k : Nat) + 1 := by
        unfold bits capK; have := Nat.log_le_self 2 (min (k : Nat) (2 ^ w - 1)); have := Nat.min_le_left (k : Nat) (2 ^ w - 1); omega
      refine ⟨fun v => bx_le_io (by have := n.pos; show 1 ≤ (n : Nat) + k; omega)
        (by dsimp only [takeOp, pbytesTakeKSpec, bytesTakeKSpec, TakeSpec.src, castDomBase, id]; (try simp only [ofU8, List.length_map])
            change (v.length + 31) / 32 + 1 ≤ ((v.length + 31) / 32 + 1) + _; omega) (hs _ v rfl),
        hreq, fun _ => by dsimp only [takeOp]; omega, fun ga la ra La hA => genW_mono_L (genW_take hN hwN _ ga la ra La hA)
          (by show La + (2 * bits (capK w k) + 2) ≤ 24 + 2 * ((n : Nat) + k) + La; omega)⟩
    | pbytesTake n | bytesTake n | pbytesDrop n | bytesDrop n =>
      cases h; refine ⟨fun v => bx_le_io (by show 1 ≤ _ + 1; omega)
        (by (try dsimp only [dropOp, bytesDropSpec, DropSpec.src, castNB, id]); (try simp only [ofU8, List.length_map])
            change (v.2.length + 31) / 32 + 1 ≤ (1 + (bits v.1 / 256 + 1) + ((v.2.length + 31) / 32 + 1)) + _; omega) (hs _ v rfl),
        hreq, fun _ => by dsimp only [dropOp]; omega, fun ga la ra La hA => by first
          | exact genW_mono_L (genW_takeN hN hwN ga la ra La hA) (by omega)
          | exact genW_mono_L (genW_drop hN hwN ga la ra La hA) (by omega)⟩
    | _ => cases h

end Table
end Computational.Proofs.WordRAM.Compile.InlineBytesOps
