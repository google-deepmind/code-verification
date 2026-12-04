/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BytesOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.CatLoop -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineConvOps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline byte-string `cons` / `takeK` / `take` / `drop` / `cat` entries (lane L1c)

Untrusted. Inline (macro-free) entries for `pbytesCons`, `bytesCons`, `pbytesTakeK`, `bytesTakeK`,
`pbytesTake`, `bytesTake`, `pbytesDrop`, `bytesDrop`, `pbytesCat`, `bytesCat` (`bx n = 38 n + 66`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineBytesOps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideBits wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP wideBits_const FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_vac)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L)
open Computational.Proofs.WordRAM.Compile.Templates.FinVal (castDomBase)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (wordsFor_le_self)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (castCodBase bits_le_ten)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xF)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ProPre TailPost)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (consFin takeKFin dropFin catFin
  consFin_length takeKFin_length dropFin_length catFin_length cons_det takeK_det drop_det cat_det
  takeFin takeFin_length take_det enc_len)
open Computational.Proofs.WordRAM.Compile.Templates.CatLoop (catFin2 catFin2_length cat2_det proCat2
  catLoop catBody catRe)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (blk_r)

/-- Extra time of a byte-string entry with `n` source bytes. -/
@[expose] def bx (n : Nat) : Nat := 38 * n + 66

/-! ## 1. Generic helpers -/

section Generic

variable {S : Sig} {O : Ops S}

@[expose] def castNB {ta : Ty S} {b : S.Base} (h : ta = .prod .nat (.base b)) (v : ta.denote) :
    Nat × S.den b := by cases h; exact v

@[expose] def castBB {ta : Ty S} {b₁ b₂ : S.Base} (h : ta = .prod (.base b₁) (.base b₂))
    (v : ta.denote) : S.den b₁ × S.den b₂ := by cases h; exact v

private theorem repr_cast_base {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b : S.Base} (h : ta = .base b)
    (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔ Repr w enc hb hp mem (.base b) (castDomBase h v) x := by cases h; rfl

private theorem repr_cast_nb {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b : S.Base} (h : ta = .prod .nat (.base b))
    (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔ Repr w enc hb hp mem (.prod .nat (.base b)) (castNB h v) x := by cases h; rfl

private theorem repr_cast_bb {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b₁ b₂ : S.Base}
    (h : ta = .prod (.base b₁) (.base b₂)) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔
      Repr w enc hb hp mem (.prod (.base b₁) (.base b₂)) (castBB h v) x := by cases h; rfl

private theorem finPost_cast_base {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb dst k : Nat} {tc : Ty S} {c : S.Base} (h : tc = .base c) (v : tc.denote)
    (cc cc' : RAMCfg numRegs) :
    FinPost w enc (.base c) hb dst k (castCodBase h v) cc cc' → FinPost w enc tc hb dst k v cc cc' := by
  cases h; exact id

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

theorem det_lift {o len t : Nat} (Pre : RAMCfg numRegs → Prop)
    (Q : RAMCfg numRegs → RAMCfg numRegs → Prop)
    (h : ∀ q0 fp hp m0 f0, (∃ c, ProPre fp hp m0 q0 f0 c ∧ Pre c) →
      ∃ g, DetB (spec := spec) w M p o len (ProPre fp hp m0 q0 f0) g Q t) :
    ∃ g, DetB (spec := spec) w M p o len Pre g Q t := by
  refine det_param Pre (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem, c.data.regs xF))
    (fun a c => ProPre a.2.1 a.2.2.1 a.2.2.2.1 a.1 a.2.2.2.2 c ∧ Pre c) Q
    (fun _ hc => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hc⟩) fun a => ?_
  by_cases hV : ∃ c, ProPre a.2.1 a.2.2.1 a.2.2.2.1 a.1 a.2.2.2.2 c ∧ Pre c
  · obtain ⟨g, hg⟩ := h _ _ _ _ _ hV
    exact ⟨g, hg.mono' (fun _ hc => hc.1) (fun _ _ _ hq _ => hq) le_rfl⟩
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) o len t id Q).mono'
      (fun c hc => hV ⟨c, hc⟩) (fun _ _ _ hq _ => hq) le_rfl⟩

theorem finPost_of_tail {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S} {cb : S.Base}
    (h : t = .base cb) (v : t.denote) {fp hp hb dst q0 f0 L k : Nat} {m0 : Nat → Nat}
    {bs : List Bool} {c c' : RAMCfg numRegs}
    (hbs : enc cb (castCodBase h v) = bs) (hL : bs.length = L) (hw : 0 < w) (hk : L + 1 ≤ k)
    (hb0 : 0 < hb) (hbh : hb ≤ hp) (hfL : Fits w L)
    (hc : ProPre fp hp m0 q0 f0 c) (hT : TailPost w fp hp hb dst m0 q0 L bs c') :
    c'.queries = c.queries ∧ FinPost w enc t hb dst k v c c' := by
  obtain ⟨hq, hfp, hhp, hm, -⟩ := hc; obtain ⟨hq', hfp', hhp', hmem, hdst, hblob⟩ := hT
  have hWl := wordsFor_le_self (w := w) (L := L) hw
  refine ⟨by rw [hq', hq], finPost_cast_base h v c c' ⟨by rw [hfp', hfp], by rw [hhp', hhp]; omega,
    by rw [hhp', hhp]; omega, fun a ha hne => by rw [hm]; rw [hhp] at ha; rw [hfp] at hne; exact hmem a ha hne, ?_⟩⟩
  show 0 < _ ∧ Fits w _ ∧ BlobAt w _ hb _ _ _
  rw [hfp, hdst, hhp', hbs]; exact ⟨by omega, by rw [hL]; exact hfL, hblob⟩

end Generic

/-! ## 2. Generic entries -/

section Entries

variable {S : Sig} {O : Ops S}

structure ConsSpec (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  b : S.Base
  c : S.Base
  c8 : BitVec 8
  bl : S.den b → List (BitVec 8)
  hdom : O.dom o = .base b
  hcod : O.cod o = .base c
  enc_eq : ∀ x, enc b x = BitCodec.encode (bl x)
  eval_eq : ∀ v, enc c (castCodBase hcod (O.eval o v)) =
    BitCodec.encode (c8 :: bl (castDomBase hdom v))

structure TakeSpec (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  b : S.Base
  c : S.Base
  k : Nat
  bl : S.den b → List (BitVec 8)
  hdom : O.dom o = .base b
  hcod : O.cod o = .base c
  enc_eq : ∀ x, enc b x = BitCodec.encode (bl x)
  eval_eq : ∀ v, enc c (castCodBase hcod (O.eval o v)) =
    BitCodec.encode ((bl (castDomBase hdom v)).take k)

structure DropSpec (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  b : S.Base
  c : S.Base
  bl : S.den b → List (BitVec 8)
  hdom : O.dom o = .prod .nat (.base b)
  hcod : O.cod o = .base c
  enc_eq : ∀ x, enc b x = BitCodec.encode (bl x)
  eval_eq : ∀ v, enc c (castCodBase hcod (O.eval o v)) =
    BitCodec.encode ((bl (castNB hdom v).2).drop (castNB hdom v).1)

structure TakeNSpec (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  b : S.Base
  c : S.Base
  bl : S.den b → List (BitVec 8)
  hdom : O.dom o = .prod .nat (.base b)
  hcod : O.cod o = .base c
  enc_eq : ∀ x, enc b x = BitCodec.encode (bl x)
  eval_eq : ∀ v, enc c (castCodBase hcod (O.eval o v)) =
    BitCodec.encode ((bl (castNB hdom v).2).take (castNB hdom v).1)

structure CatSpec (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  b₁ : S.Base
  b₂ : S.Base
  c : S.Base
  bl₁ : S.den b₁ → List (BitVec 8)
  bl₂ : S.den b₂ → List (BitVec 8)
  hdom : O.dom o = .prod (.base b₁) (.base b₂)
  hcod : O.cod o = .base c
  enc_eq₁ : ∀ x, enc b₁ x = BitCodec.encode (bl₁ x)
  enc_eq₂ : ∀ x, enc b₂ x = BitCodec.encode (bl₂ x)
  eval_eq : ∀ v, enc c (castCodBase hcod (O.eval o v)) =
    BitCodec.encode (bl₁ (castBB hdom v).1 ++ bl₂ (castBB hdom v).2)

variable {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}

@[expose] def ConsSpec.src (sp : ConsSpec enc o) (v : (O.dom o).denote) : Nat := (sp.bl (castDomBase sp.hdom v)).length
@[expose] def TakeSpec.src (sp : TakeSpec enc o) (v : (O.dom o).denote) : Nat := (sp.bl (castDomBase sp.hdom v)).length
@[expose] def DropSpec.src (sp : DropSpec enc o) (v : (O.dom o).denote) : Nat := (sp.bl (castNB sp.hdom v).2).length
@[expose] def TakeNSpec.src (sp : TakeNSpec enc o) (v : (O.dom o).denote) : Nat := (sp.bl (castNB sp.hdom v).2).length
@[expose] def CatSpec.src (sp : CatSpec enc o) (v : (O.dom o).denote) : Nat :=
  (sp.bl₁ (castBB sp.hdom v).1).length + (sp.bl₂ (castBB sp.hdom v).2).length

@[expose] def capK (w k : Nat) : Nat := min k (2 ^ w - 1)
@[expose] def codeCons (w : Nat) (c8 : BitVec 8) (ga : Gen) (la : Nat) : Gen := codeUn ga la (fun _ dst oF => consFin w c8 dst oF)
@[expose] def codeTake (w k : Nat) (ga : Gen) (la : Nat) : Gen := codeUn ga la (fun _ dst oF => takeKFin w (capK w k) dst oF)
@[expose] def codeDrop (w : Nat) (ga : Gen) (la : Nat) : Gen := codeUn ga la (fun _ dst oF => dropFin w dst oF)
@[expose] def codeTakeN (w : Nat) (ga : Gen) (la : Nat) : Gen := codeUn ga la (fun _ dst oF => takeFin w dst oF)
@[expose] def codeCat (w : Nat) (ga : Gen) (la : Nat) : Gen := codeUn ga la (fun _ dst oF => catFin2 w dst oF)

theorem take_capK {w k : Nat} (xs : List (BitVec 8)) (h : xs.length < 2 ^ w) :
    xs.take (capK w k) = xs.take k := by
  unfold capK
  rcases Nat.le_total k (2 ^ w - 1) with hk | hk
  · rw [Nat.min_eq_left hk]
  · rw [Nat.min_eq_right hk, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

theorem fits_capK {w k : Nat} : Fits w (capK w k) := by
  unfold capK Fits; have := Nat.min_le_right k (2 ^ w - 1); have := Nat.two_pow_pos w; omega

private theorem gen_bytes_un {w B : Nat} {M : RAMMacros} {Γ : List (Ty S)}
    (fin : Nat → Nat → List (RAMInstr numRegs)) (lfin : Nat) (hfl : ∀ dst oF, (fin dst oF).length = lfin)
    (src : (O.dom o).denote → Nat) (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M enc B ga la ra Xa a)
    (hBody : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
      (p : RAMProgram numRegs) (dst room oF hb q0 fp hp f0 : Nat) (m0 : Nat → Nat) (v : (O.dom o).denote),
      2 ≤ room → BlockAt p oF (fin dst oF) → 0 < hb → fp + dst + room ≤ hb → hb ≤ hp →
      Fits w (hp + bx (src v)) → Repr w enc hb hp m0 (O.dom o) v (m0 (fp + (dst + 1))) →
      ∃ g, DetB (spec := spec) w M p oF lfin (ProPre fp hp m0 q0 f0) g
        (fun c c' => c'.queries = c.queries ∧ FinPost w enc (O.cod o) hb dst (bx (src v)) (O.eval o v) c c')
        (bx (src v))) :
    GenOK w M enc B (codeUn ga la (fun _ dst oF => fin dst oF)) (la + lfin) (opReq ra)
      (fun ρ => Xa ρ + bx (src (a.eval ρ))) (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeUn, List.length_append, hlA, hfl],
    fun ρ => tA ρ + bx (src (a.eval ρ)),
    fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op o a) a offs dst room oP la lfin tA (fun ρ => bx (src (a.eval ρ)))
    (by omega) (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1)
    fun ρ hb {ι} {spec} _ _ => det_lift _ _ fun q0 fp hp m0 f0 ⟨_, ⟨_, hfp0, hhp0, hm0, _⟩, ⟨_, _, hb0, hdr, hbh, hfit, _⟩, _, hR⟩ => by
      simp only [hfp0, hhp0, hm0] at hdr hbh hfit hR
      exact hBody (spec := spec) p dst room (oP + la) hb q0 fp hp f0 m0 (a.eval ρ) (by omega)
        (blk_r la hblk (hlA offs (dst + 1) oP)) hb0 hdr hbh hfit hR

theorem gen_cons {w B : Nat} {M : RAMMacros} {Γ : List (Ty S)} (hw : 16 ≤ w) (sp : ConsSpec enc o)
    (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeCons w sp.c8 ga la) (la + 74) (opReq ra)
      (fun ρ => Xa ρ + bx (sp.src (a.eval ρ))) (Expr.op o a) :=
  gen_bytes_un (consFin w sp.c8) 74 (consFin_length w sp.c8) sp.src a ga la ra Xa hA fun {ι} {spec} _ _ p dst _ oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR => by
    obtain ⟨-, -, hblob⟩ := (repr_cast_base sp.hdom v _).mp hR; rw [sp.enc_eq] at hblob
    set xs := sp.bl (castDomBase sp.hdom v); have hsrc : sp.src v = xs.length := rfl; rw [hsrc] at hfit ⊢; unfold bx at hfit ⊢
    have hd := Nat.div_le_self (9 * xs.length + 9) w
    obtain ⟨g, hg⟩ := cons_det (spec := spec) (w := w) (M := M) (p := p) dst oF sp.c8 hblk fp hp hb (m0 (fp + (dst + 1))) m0 q0 f0 xs hw rfl hblob (by omega) hbh (fits_mono hfit (by omega)) (fits_mono hfit (by omega))
    have hev : enc sp.c (castCodBase sp.hcod (O.eval o v)) = BitCodec.encode (sp.c8 :: xs) := sp.eval_eq v
    exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ hc hT => finPost_of_tail sp.hcod _ hev (by rw [enc_len, List.length_cons]; omega) (by omega) (by omega) hb0 hbh (fits_mono hfit (by omega)) hc hT) (by omega)⟩

theorem gen_take {w B : Nat} {M : RAMMacros} {Γ : List (Ty S)} (hw : 16 ≤ w) (sp : TakeSpec enc o)
    (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeTake w sp.k ga la) (la + 77) (opReq ra)
      (fun ρ => Xa ρ + bx (sp.src (a.eval ρ))) (Expr.op o a) :=
  gen_bytes_un (takeKFin w (capK w sp.k)) 77 (takeKFin_length w (capK w sp.k)) sp.src a ga la ra Xa hA fun {ι} {spec} _ _ p dst _ oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR => by
    obtain ⟨-, -, hblob⟩ := (repr_cast_base sp.hdom v _).mp hR; rw [sp.enc_eq] at hblob
    set xs := sp.bl (castDomBase sp.hdom v); have hsrc : sp.src v = xs.length := rfl; rw [hsrc] at hfit ⊢; unfold bx at hfit ⊢
    have hd := Nat.div_le_self (9 * xs.length) w; have hfL : Fits w (9 * xs.length + 1) := fits_mono hfit (by omega)
    obtain ⟨g, hg⟩ := takeK_det (spec := spec) (w := w) (M := M) (p := p) dst oF (capK w sp.k) hblk fp hp hb (m0 (fp + (dst + 1))) m0 q0 f0 xs hw rfl hblob (by omega) hbh hfL fits_capK (fits_mono hfit (by omega))
    rw [take_capK xs (by unfold Fits at hfL; omega)] at hg; have : (xs.take sp.k).length ≤ xs.length := by rw [List.length_take]; omega
    have hev : enc sp.c (castCodBase sp.hcod (O.eval o v)) = BitCodec.encode (xs.take sp.k) := sp.eval_eq v
    exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ hc hT => finPost_of_tail sp.hcod _ hev (enc_len _) (by omega) (by omega) hb0 hbh (fits_mono hfit (by omega)) hc hT) (by omega)⟩

theorem gen_drop {w B : Nat} {M : RAMMacros} {Γ : List (Ty S)} (hw : 16 ≤ w) (sp : DropSpec enc o)
    (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeDrop w ga la) (la + 79) (opReq ra)
      (fun ρ => Xa ρ + bx (sp.src (a.eval ρ))) (Expr.op o a) :=
  gen_bytes_un (dropFin w) 79 (dropFin_length w) sp.src a ga la ra Xa hA fun {ι} {spec} _ _ p dst _ oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR => by
    obtain ⟨-, -, hvp, ⟨hnv, hfn⟩, -, -, hblob⟩ := (repr_cast_nb sp.hdom v _).mp hR; rw [sp.enc_eq] at hblob
    set xs := sp.bl (castNB sp.hdom v).2; have hsrc : sp.src v = xs.length := rfl; rw [hsrc] at hfit ⊢; unfold bx at hfit ⊢
    have hd := Nat.div_le_self (9 * xs.length) w
    obtain ⟨g, hg⟩ := drop_det (spec := spec) (w := w) (M := M) (p := p) dst oF hblk fp hp hb (m0 (fp + (dst + 1))) (castNB sp.hdom v).1 _ m0 q0 f0 xs hw rfl hnv rfl hvp hblob (by omega) hbh (fits_mono hfit (by omega)) hfn (fits_mono hfit (by omega))
    have : (xs.drop (castNB sp.hdom v).1).length ≤ xs.length := by rw [List.length_drop]; omega
    have hev : enc sp.c (castCodBase sp.hcod (O.eval o v)) = BitCodec.encode (xs.drop (castNB sp.hdom v).1) := sp.eval_eq v
    exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ hc hT => finPost_of_tail sp.hcod _ hev (enc_len _) (by omega) (by omega) hb0 hbh (fits_mono hfit (by omega)) hc hT) (by omega)⟩

theorem gen_takeN {w B : Nat} {M : RAMMacros} {Γ : List (Ty S)} (hw : 16 ≤ w) (sp : TakeNSpec enc o)
    (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeTakeN w ga la) (la + 79) (opReq ra)
      (fun ρ => Xa ρ + bx (sp.src (a.eval ρ))) (Expr.op o a) :=
  gen_bytes_un (takeFin w) 79 (takeFin_length w) sp.src a ga la ra Xa hA fun {ι} {spec} _ _ p dst _ oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR => by
    obtain ⟨-, -, hvp, ⟨hnv, hfn⟩, -, -, hblob⟩ := (repr_cast_nb sp.hdom v _).mp hR; rw [sp.enc_eq] at hblob
    set xs := sp.bl (castNB sp.hdom v).2; have hsrc : sp.src v = xs.length := rfl; rw [hsrc] at hfit ⊢; unfold bx at hfit ⊢
    have hd := Nat.div_le_self (9 * xs.length) w
    obtain ⟨g, hg⟩ := take_det (spec := spec) (w := w) (M := M) (p := p) dst oF hblk fp hp hb (m0 (fp + (dst + 1))) (castNB sp.hdom v).1 _ m0 q0 f0 xs hw rfl hnv rfl hvp hblob (by omega) hbh (fits_mono hfit (by omega)) hfn (fits_mono hfit (by omega))
    have : (xs.take (castNB sp.hdom v).1).length ≤ xs.length := by rw [List.length_take]; omega
    have hev : enc sp.c (castCodBase sp.hcod (O.eval o v)) = BitCodec.encode (xs.take (castNB sp.hdom v).1) := sp.eval_eq v
    exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ hc hT => finPost_of_tail sp.hcod _ hev (enc_len _) (by omega) (by omega) hb0 hbh (fits_mono hfit (by omega)) hc hT) (by omega)⟩

theorem gen_cat {w B : Nat} {M : RAMMacros} {Γ : List (Ty S)} (hw : 16 ≤ w) (sp : CatSpec enc o)
    (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeCat w ga la) (la + 87) (opReq ra)
      (fun ρ => Xa ρ + bx (sp.src (a.eval ρ))) (Expr.op o a) :=
  gen_bytes_un (catFin2 w) 87 (catFin2_length w) sp.src a ga la ra Xa hA fun {ι} {spec} _ _ p dst _ oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR => by
    obtain ⟨-, -, hvp, ⟨-, -, hbx⟩, -, -, hby⟩ := (repr_cast_bb sp.hdom v _).mp hR; rw [sp.enc_eq₁] at hbx; rw [sp.enc_eq₂] at hby
    set xs := sp.bl₁ (castBB sp.hdom v).1; set ys := sp.bl₂ (castBB sp.hdom v).2
    have hsrc : sp.src v = xs.length + ys.length := rfl; rw [hsrc] at hfit ⊢; unfold bx at hfit ⊢
    have hd := Nat.div_le_self (9 * (xs.length + ys.length)) w
    obtain ⟨g, hg⟩ := cat2_det (spec := spec) (w := w) (M := M) (p := p) dst oF hblk fp hp hb (m0 (fp + (dst + 1))) _ _ m0 q0 f0 xs ys hw rfl rfl rfl hvp hbx hby (by omega) hbh (fits_mono hfit (by omega)) (fits_mono hfit (by omega))
    have hev : enc sp.c (castCodBase sp.hcod (O.eval o v)) = BitCodec.encode (xs ++ ys) := sp.eval_eq v
    exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ hc hT => finPost_of_tail sp.hcod _ hev (by rw [enc_len, List.length_append]) (by omega) (by rw [List.length_append]; omega) hb0 hbh (fits_mono hfit (by rw [List.length_append]; omega)) hc hT) (by omega)⟩

end Entries

/-! ## 3. Wide-field accounting -/

section Wide

open Computational.Proofs.WordRAM.Compile.InlineConvOps (wideSum_append_small)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5 copyLoop bodyCode rdCode wrCode stepCode)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (setupCode finCode tailCode)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (shape litCode ldArg proCons proTakeK proDrop proCat catLd catMid proCons_length proTakeK_length proDrop_length proCat_length proTake proTake_length)

theorem sp_setup {N w : Nat} (hwN : w ≤ N) (hN : 15 ≤ N) : SmallP N (setupCode w) := by smallp_auto
theorem sp_tail {N oL dst : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) (ho : oL + 38 ≤ N) : SmallP N (tailCode oL dst) := by smallp_auto
theorem sp_catMid {N oM : Nat} (hN : 15 ≤ N) (ho : oM + 38 ≤ N) : SmallP N (catMid oM) := by smallp_auto

theorem wideSum_consFin {N w dst o : Nat} (c : BitVec 8) (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 1 ≤ N) (ho : o + 74 ≤ N) : wideSum N (consFin w c dst o) ≤ 22 := by
  have _ := bits_le_ten (v := 1 + 2 * c.toNat) (by have := c.isLt; omega); widesum_auto

theorem wideSum_takeKFin {N w K dst o : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 1 ≤ N) (ho : o + 77 ≤ N) : wideSum N (takeKFin w K dst o) ≤ 2 * bits K + 2 := by widesum_auto

theorem wideSum_dropFin {N w dst o : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 1 ≤ N) (ho : o + 79 ≤ N) : wideSum N (dropFin w dst o) = 0 := by widesum_auto

theorem wideSum_takeFin {N w dst o : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 1 ≤ N) (ho : o + 79 ≤ N) : wideSum N (takeFin w dst o) = 0 := by widesum_auto

theorem wideSum_catFin2 {N w dst o : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 1 ≤ N) (ho : o + 87 ≤ N) : wideSum N (catFin2 w dst o) = 0 := by widesum_auto

theorem genW_cons {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (c : BitVec 8)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeCons w c ga la) (la + 74) (opReq ra) (La + 22) :=
  genW_un (rf := 2) hA (fun _ dst oF hd ho => ⟨consFin_length w c dst oF, wideSum_consFin c hN hwN (by omega) ho⟩) le_rfl

theorem genW_take {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (k : Nat)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeTake w k ga la) (la + 77) (opReq ra) (La + (2 * bits (capK w k) + 2)) :=
  genW_un (rf := 2) hA (fun _ dst oF hd ho => ⟨takeKFin_length w _ dst oF, wideSum_takeKFin hN hwN (by omega) ho⟩) le_rfl

theorem genW_drop {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeDrop w ga la) (la + 79) (opReq ra) (La + 0) :=
  genW_un (rf := 2) hA (fun _ dst oF hd ho => ⟨dropFin_length w dst oF, (wideSum_dropFin hN hwN (by omega) ho).le⟩) le_rfl

theorem genW_takeN {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeTakeN w ga la) (la + 79) (opReq ra) (La + 0) :=
  genW_un (rf := 2) hA (fun _ dst oF hd ho => ⟨takeFin_length w dst oF, (wideSum_takeFin hN hwN (by omega) ho).le⟩) le_rfl

theorem genW_cat {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeCat w ga la) (la + 87) (opReq ra) (La + 0) :=
  genW_un (rf := 2) hA (fun _ dst oF hd ho => ⟨catFin2_length w dst oF, (wideSum_catFin2 hN hwN (by omega) ho).le⟩) le_rfl

end Wide

/-! ## 4. The byte-string table -/

section Table

open CryptoVerification.E2E (ofU8)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_ofU8)

variable {S : Sig} {O : Ops S}

@[expose] def consOp (w : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : ConsSpec enc o) : InlineOp O o :=
  ⟨codeCons w sp.c8, fun la => la + 74, opReq, fun v => bx (sp.src v)⟩

@[expose] def takeOp (w : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : TakeSpec enc o) : InlineOp O o :=
  ⟨codeTake w sp.k, fun la => la + 77, opReq, fun v => bx (sp.src v)⟩

@[expose] def dropOp (w : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : DropSpec enc o) : InlineOp O o :=
  ⟨codeDrop w, fun la => la + 79, opReq, fun v => bx (sp.src v)⟩

@[expose] def takeNOp (w : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : TakeNSpec enc o) : InlineOp O o :=
  ⟨codeTakeN w, fun la => la + 79, opReq, fun v => bx (sp.src v)⟩

@[expose] def catOp (w : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : CatSpec enc o) : InlineOp O o :=
  ⟨codeCat w, fun la => la + 87, opReq, fun v => bx (sp.src v)⟩

theorem consOp_OK (w B : Nat) (hw : 16 ≤ w) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : ConsSpec enc o) :
    (consOp w sp).OK w enc B := fun _ _ a ga la ra Xa hA => gen_cons hw sp a ga la ra Xa hA
theorem takeOp_OK (w B : Nat) (hw : 16 ≤ w) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : TakeSpec enc o) :
    (takeOp w sp).OK w enc B := fun _ _ a ga la ra Xa hA => gen_take hw sp a ga la ra Xa hA
theorem dropOp_OK (w B : Nat) (hw : 16 ≤ w) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : DropSpec enc o) :
    (dropOp w sp).OK w enc B := fun _ _ a ga la ra Xa hA => gen_drop hw sp a ga la ra Xa hA
theorem takeNOp_OK (w B : Nat) (hw : 16 ≤ w) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : TakeNSpec enc o) :
    (takeNOp w sp).OK w enc B := fun _ _ a ga la ra Xa hA => gen_takeN hw sp a ga la ra Xa hA
theorem catOp_OK (w B : Nat) (hw : 16 ≤ w) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : CatSpec enc o) :
    (catOp w sp).OK w enc B := fun _ _ a ga la ra Xa hA => gen_cat hw sp a ga la ra Xa hA

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def pbytesConsSpec (b : UInt8) (n : ℕ+) :
    ConsSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) (.pbytesCons b n) :=
  ⟨.pbytes n, .pbytes (n + 1), b.toBitVec, ofU8, rfl, rfl, fun x => (encode_ofU8 x).symm,
   fun x => by show BitCodec.encode (b :: x) = _; rw [← encode_ofU8]; rfl⟩

@[expose] def bytesConsSpec (b : BitVec 8) (n : ℕ+) :
    ConsSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) (.bytesCons b n) :=
  ⟨.bytes n, .bytes (n + 1), b, id, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

@[expose] def pbytesTakeKSpec (n k : ℕ+) :
    TakeSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) (.pbytesTakeK n k) :=
  ⟨.pbytes n, .pbytes k, k, ofU8, rfl, rfl, fun x => (encode_ofU8 x).symm,
   fun x => by show BitCodec.encode (x.take k) = _; rw [← encode_ofU8]; exact congrArg BitCodec.encode List.map_take⟩

@[expose] def bytesTakeKSpec (n k : ℕ+) :
    TakeSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) (.bytesTakeK n k) :=
  ⟨.bytes n, .bytes k, k, id, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

@[expose] def pbytesDropSpec (n : ℕ+) :
    DropSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) (.pbytesDrop n) :=
  ⟨.pbytes n, .pbytes n, ofU8, rfl, rfl, fun x => (encode_ofU8 x).symm,
   fun ⟨m, x⟩ => by show BitCodec.encode (x.drop m) = _; rw [← encode_ofU8]; exact congrArg BitCodec.encode List.map_drop⟩

@[expose] def bytesDropSpec (n : ℕ+) :
    DropSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) (.bytesDrop n) :=
  ⟨.bytes n, .bytes n, id, rfl, rfl, fun _ => rfl, fun ⟨_, _⟩ => rfl⟩

@[expose] def pbytesTakeSpec (n : ℕ+) :
    TakeNSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) (.pbytesTake n) :=
  ⟨.pbytes n, .pbytes n, ofU8, rfl, rfl, fun x => (encode_ofU8 x).symm,
   fun ⟨m, x⟩ => by show BitCodec.encode (x.take m) = _; rw [← encode_ofU8]; exact congrArg BitCodec.encode List.map_take⟩

@[expose] def bytesTakeSpec (n : ℕ+) :
    TakeNSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) (.bytesTake n) :=
  ⟨.bytes n, .bytes n, id, rfl, rfl, fun _ => rfl, fun ⟨_, _⟩ => rfl⟩

@[expose] def pbytesCatSpec (m n : ℕ+) :
    CatSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) (.pbytesCat m n) :=
  ⟨.pbytes m, .pbytes n, .pbytes (m + n), ofU8, ofU8, rfl, rfl, fun x => (encode_ofU8 x).symm, fun x => (encode_ofU8 x).symm,
   fun ⟨x, y⟩ => by show BitCodec.encode (x ++ y) = _; rw [← encode_ofU8]; exact congrArg BitCodec.encode List.map_append⟩

@[expose] def bytesCatSpec (m n : ℕ+) :
    CatSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) (.bytesCat m n) :=
  ⟨.bytes m, .bytes n, .bytes (m + n), id, id, rfl, rfl, fun _ => rfl, fun _ => rfl, fun ⟨_, _⟩ => rfl⟩

@[expose] def atomicBytesTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .pbytesCons b n => some (consOp w (pbytesConsSpec ℓ Pt b n))
  | .bytesCons b n => some (consOp w (bytesConsSpec ℓ Pt b n))
  | .pbytesTakeK n k => some (takeOp w (pbytesTakeKSpec ℓ Pt n k))
  | .bytesTakeK n k => some (takeOp w (bytesTakeKSpec ℓ Pt n k))
  | .pbytesTake n => some (takeNOp w (pbytesTakeSpec ℓ Pt n))
  | .bytesTake n => some (takeNOp w (bytesTakeSpec ℓ Pt n))
  | .pbytesDrop n => some (dropOp w (pbytesDropSpec ℓ Pt n))
  | .bytesDrop n => some (dropOp w (bytesDropSpec ℓ Pt n))
  | .pbytesCat m n => some (catOp w (pbytesCatSpec ℓ Pt m n))
  | .bytesCat m n => some (catOp w (bytesCatSpec ℓ Pt m n))
  | _ => none

theorem atomicBytesTbl_OK (w B : Nat) (hw : 16 ≤ w) :
    (atomicBytesTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h
  cases o with
  | pbytesCons _ _ | bytesCons _ _ => cases h; exact consOp_OK w B hw _
  | pbytesTakeK _ _ | bytesTakeK _ _ => cases h; exact takeOp_OK w B hw _
  | pbytesTake _ | bytesTake _ => cases h; exact takeNOp_OK w B hw _
  | pbytesDrop _ | bytesDrop _ => cases h; exact dropOp_OK w B hw _
  | pbytesCat _ _ | bytesCat _ _ => cases h; exact catOp_OK w B hw _
  | _ => cases h

theorem atomicBytesTbl_covers_pbytesCons (w : Nat) (b : UInt8) (n : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.pbytesCons b n) := by simp [InlineTbl.Covers, atomicBytesTbl]
theorem atomicBytesTbl_covers_bytesCons (w : Nat) (b : BitVec 8) (n : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.bytesCons b n) := by simp [InlineTbl.Covers, atomicBytesTbl]
theorem atomicBytesTbl_covers_pbytesTakeK (w : Nat) (n k : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.pbytesTakeK n k) := by simp [InlineTbl.Covers, atomicBytesTbl]
theorem atomicBytesTbl_covers_bytesTakeK (w : Nat) (n k : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.bytesTakeK n k) := by simp [InlineTbl.Covers, atomicBytesTbl]
theorem atomicBytesTbl_covers_pbytesDrop (w : Nat) (n : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.pbytesDrop n) := by simp [InlineTbl.Covers, atomicBytesTbl]
theorem atomicBytesTbl_covers_bytesDrop (w : Nat) (n : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.bytesDrop n) := by simp [InlineTbl.Covers, atomicBytesTbl]
theorem atomicBytesTbl_covers_pbytesTake (w : Nat) (n : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.pbytesTake n) := by simp [InlineTbl.Covers, atomicBytesTbl]
theorem atomicBytesTbl_covers_bytesTake (w : Nat) (n : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.bytesTake n) := by simp [InlineTbl.Covers, atomicBytesTbl]
theorem atomicBytesTbl_covers_pbytesCat (w : Nat) (m n : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.pbytesCat m n) := by simp [InlineTbl.Covers, atomicBytesTbl]
theorem atomicBytesTbl_covers_bytesCat (w : Nat) (m n : ℕ+) : (atomicBytesTbl ℓ Pt w).Covers (.bytesCat m n) := by simp [InlineTbl.Covers, atomicBytesTbl]

theorem bx_le_io {n c i s : Nat} (hc : 1 ≤ c) (hi : (n + 31) / 32 + 1 ≤ i) (hs : i ≤ s) :
    bx n ≤ 1377 * c + 1377 * s := by unfold bx; omega

theorem bx_le_io2 {n₁ n₂ c i s : Nat} (hc : 1 ≤ c)
    (hi : (n₁ + 31) / 32 + 1 + ((n₂ + 31) / 32 + 1) ≤ i) (hs : i ≤ s) :
    bx (n₁ + n₂) ≤ 1377 * c + 1377 * s := by unfold bx; omega

theorem len_ofU8 (x : List UInt8) : (ofU8 x).length = x.length := by simp only [ofU8, List.length_map]

omit [BitCodec Pt] in
theorem bits_capK_le {w k : Nat} : bits (capK w k) ≤ k + 1 := by
  unfold bits capK; have := Nat.log_le_self 2 (min k (2 ^ w - 1)); have := Nat.min_le_left k (2 ^ w - 1); omega

theorem atomicBytesTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicBytesTbl ℓ Pt w o).isSome = true → (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicBytesTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 87 N
      (fun o => 24 + 2 * (atomicPureOps ℓ Pt).cost o) where
  x_le o io h v := by
    have hs' := hs o v (by rw [h]; rfl)
    cases o <;> cases h
    · rename_i m n; obtain ⟨x, y⟩ := v
      refine bx_le_io2 (by show 1 ≤ (m : Nat) + n; have := m.pos; omega) ?_ hs'
      show ((ofU8 x).length + 31) / 32 + 1 + (((ofU8 y).length + 31) / 32 + 1) ≤ 1 + ((x.length + 31) / 32 + 1) + ((y.length + 31) / 32 + 1) + _
      simp only [len_ofU8]; omega
    · rename_i b n; refine bx_le_io (by show 1 ≤ (n : Nat) + 1; omega) ?_ hs'
      show ((ofU8 v).length + 31) / 32 + 1 ≤ ((v.length + 31) / 32 + 1) + _; simp only [len_ofU8]; omega
    · rename_i n k; refine bx_le_io (by show 1 ≤ (n : Nat) + k; have := n.pos; omega) ?_ hs'
      show ((ofU8 v).length + 31) / 32 + 1 ≤ ((v.length + 31) / 32 + 1) + _; simp only [len_ofU8]; omega
    · rename_i n; obtain ⟨m, x⟩ := v; refine bx_le_io (by show 1 ≤ (n : Nat) + 1; omega) ?_ hs'
      show ((ofU8 x).length + 31) / 32 + 1 ≤ 1 + (bits m / 256 + 1) + ((x.length + 31) / 32 + 1) + _; simp only [len_ofU8]; omega
    · rename_i n; obtain ⟨m, x⟩ := v; refine bx_le_io (by show 1 ≤ (n : Nat) + 1; omega) ?_ hs'
      show ((ofU8 x).length + 31) / 32 + 1 ≤ 1 + (bits m / 256 + 1) + ((x.length + 31) / 32 + 1) + _; simp only [len_ofU8]; omega
    · rename_i m n; obtain ⟨x, y⟩ := v
      refine bx_le_io2 (by show 1 ≤ (m : Nat) + n; have := m.pos; omega) ?_ hs'
      show (x.length + 31) / 32 + 1 + ((y.length + 31) / 32 + 1) ≤ 1 + ((x.length + 31) / 32 + 1) + ((y.length + 31) / 32 + 1) + _; omega
    · rename_i b n; refine bx_le_io (by show 1 ≤ (n : Nat) + 1; omega) ?_ hs'
      show (v.length + 31) / 32 + 1 ≤ ((v.length + 31) / 32 + 1) + _; omega
    · rename_i n k; refine bx_le_io (by show 1 ≤ (n : Nat) + k; have := n.pos; omega) ?_ hs'
      show (v.length + 31) / 32 + 1 ≤ ((v.length + 31) / 32 + 1) + _; omega
    · rename_i n; obtain ⟨m, x⟩ := v; refine bx_le_io (by show 1 ≤ (n : Nat) + 1; omega) ?_ hs'
      show (x.length + 31) / 32 + 1 ≤ 1 + (bits m / 256 + 1) + ((x.length + 31) / 32 + 1) + _; omega
    · rename_i n; obtain ⟨m, x⟩ := v; refine bx_le_io (by show 1 ≤ (n : Nat) + 1; omega) ?_ hs'
      show (x.length + 31) / 32 + 1 ≤ 1 + (bits m / 256 + 1) + ((x.length + 31) / 32 + 1) + _; omega
  req_le o _ h ra := by
    cases o <;> cases h
    all_goals (dsimp only [consOp, takeOp, takeNOp, dropOp, catOp, opReq]; omega)
  len_le o _ h la := by
    cases o <;> cases h
    all_goals (dsimp only [consOp, takeOp, takeNOp, dropOp, catOp]; omega)
  genW o _ h ga la ra La hA := by
    cases o with
    | pbytesCons _ _ | bytesCons _ _ => cases h; exact genW_mono_L (genW_cons hN hwN _ ga la ra La hA) (by omega)
    | pbytesDrop _ | bytesDrop _ => cases h; exact genW_mono_L (genW_drop hN hwN ga la ra La hA) (by omega)
    | pbytesCat _ _ | bytesCat _ _ => cases h; exact genW_mono_L (genW_cat hN hwN ga la ra La hA) (by omega)
    | pbytesTake _ | bytesTake _ => cases h; exact genW_mono_L (genW_takeN hN hwN ga la ra La hA) (by omega)
    | pbytesTakeK n k | bytesTakeK n k =>
      cases h; have hb := bits_capK_le (w := w) (k := (k : Nat))
      exact genW_mono_L (genW_take hN hwN _ ga la ra La hA)
        (by show La + (2 * bits (capK w k) + 2) ≤ 24 + 2 * ((n : Nat) + k) + La; omega)
    | _ => cases h

end Table

end Computational.Proofs.WordRAM.Compile.InlineBytesOps
