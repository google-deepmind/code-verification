/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BytesOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV -- proof-setup: allow-public-import

/-! # Shared-loop `cat` (`catFin2`, 87) and clamped `append` (`appFin`, 94) finishers (lane L1c) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.AppendLoop

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits)
open RamLib.Spec (BlockAt)
open RamLib.Instr (goto condHolds)
open Interface (numRegs regHp regFp BlobAt)
open Prims (exec execs Safe SafeAll)
open MacroWord.Nav (fits_mono)
open Templates.BitStream (sb)
open Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5 copyLoop fits_two_pow_le seqC monoNC)
open Templates.BlobCopy (setupCode finCode SegSt setupCore_detBT4 seg_loop_detBT4 fin_detBT4 fin_to_tailOut
  fl_append fl_length fl_take)
open Templates.BytesFin (ldArg ProPre TailPost)
open Templates.BytesOps (enc_len enc_gD_fl enc_gD_last sb_blob_fl blob_facts gD_app_l gD_app_r)
open Touched.Basic (InstrTouchedBelow InstrsTouchedBelow)
open RamSymExec.DetBT4 (DetBT4 DetBT4Ex whileBlk maxField maxFields qfreeCheck smallP_of_maxFields_le
  qfree_of_check detBT4_straight_reflective detBT4_loopDone detBT4_loopStep blockAt_whileBlk_parts)

local notation "Cfg" => RAMCfg numRegs
local notation "RIs" => List (RAMInstr numRegs)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

local macro "al_ev" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp +decide only [SafeAll, Safe, InstrsTouchedBelow, InstrTouchedBelow, execs, exec,
    _root_.MainSecurity.RAMData.set, _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
    List.cons_append, List.nil_append, ite_true, ite_false, true_and, and_true, $ls,*])

@[expose] def proCat2 (dst : Nat) : RIs :=
  ldArg dst ++ [.load u2 u1, .load u2 u2, .const u4 1, .bin .add u1 u1 u4,
    .load u1 u1, .load u1 u1, .bin .sub u3 u2 u4, .bin .add u3 u3 u1, .const xF 0]
@[expose] def catRe (dst : Nat) : RIs :=
  ldArg dst ++ [.bin .add u1 u1 xF, .load u1 u1, .load u2 u1, .const u4 1,
    .bin .sub xE u2 u4, .bin .add xA u1 u4, .const xS 0, .bin .add xF xF u4]
@[expose] def catBody (oB dst : Nat) : RIs := catRe dst ++ copyLoop (oB + 11) ++ [.const u1 2]
@[expose] def catLoop (oH dst : Nat) : RIs :=
  .branch (.eq xF u1) (oH + 50 + 2) :: catBody (oH + 1) dst ++ [.jump oH]
@[expose] def catFin2 (w dst o : Nat) : RIs :=
  proCat2 dst ++ setupCode w ++ catLoop (o + 25) dst ++ finCode dst
@[simp] theorem catFin2_length (w dst o : Nat) : (catFin2 w dst o).length = 87 := rfl

@[expose] def proApp (K dst : Nat) : RIs :=
  ldArg dst ++ [.load u2 u1, .load u2 u2, .const u4 1, .bin .add u1 u1 u4, .load u1 u1, .load u1 u1,
    .bin .sub u1 u1 u4, .const u5 (9 * K), .bin .sub u5 u1 u5, .bin .sub u1 u1 u5, .bin .add u3 u2 u1, .const xF 0]
@[expose] def appRe (K dst : Nat) : RIs :=
  ldArg dst ++ [.bin .add u1 u1 xF, .load u1 u1, .load u2 u1, .const u4 1, .bin .sub xE u2 u4,
    .const u2 (9 * K), .bin .sub u2 xE u2, .bin .mul u2 u2 xF, .bin .sub xE xE u2,
    .bin .add xA u1 u4, .const xS 0, .bin .add xF xF u4]
@[expose] def appBody (K oB dst : Nat) : RIs := appRe K dst ++ copyLoop (oB + 15) ++ [.const u1 2]
@[expose] def appLoop (K oH dst : Nat) : RIs :=
  .branch (.eq xF u1) (oH + 54 + 2) :: appBody K (oH + 1) dst ++ [.jump oH]
@[expose] def appFin (K w dst o : Nat) : RIs :=
  proApp K dst ++ setupCode w ++ appLoop K (o + 28) dst ++ finCode dst
@[simp] theorem proApp_length (K dst : Nat) : (proApp K dst).length = 15 := rfl
@[simp] theorem appRe_length (K dst : Nat) : (appRe K dst).length = 15 := rfl
@[simp] theorem appBody_length (K oB dst : Nat) : (appBody K oB dst).length = 54 := rfl
@[simp] theorem appLoop_length (K oH dst : Nat) : (appLoop K oH dst).length = 56 := rfl
@[simp] theorem appFin_length (K w dst o : Nat) : (appFin K w dst o).length = 94 := rfl

theorem gD_take {l : List Bool} {n t : Nat} (h : t < n) : (l.take n).getD t false = l.getD t false := by
  simp [List.getD, List.getElem?_take_of_lt h]

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

local notation "D4" => DetBT4 (spec := spec) w M p
local notation "D4E" => DetBT4Ex (spec := spec) w M p

private theorem str1 (code : RIs) (o N : Nat) {B : Cfg → Nat} (hb : BlockAt p o code)
    (hsim : Touched.Basic.isSimpleAll code = true) (hN : maxFields code ≤ N) {Pre : Cfg → Prop} {Q : Cfg → Cfg → Prop}
    (h : ∀ c, Pre c → SafeAll w code c ∧ InstrsTouchedBelow (B c) code c ∧ Q c (execs code c)) :
    D4 o code N Pre (execs code) Q code.length B :=
  detBT4_straight_reflective code o N hb hsim hN (fun c hc => (h c hc).1) (fun c hc => (h c hc).2.1) (fun c _ hc => (h c hc).2.2)

private theorem segSt_congr {fp hp L P P' : Nat} {m0 : Nat → Nat} {q0 : Nat} {c1 c2 : Nat → Bool} {c : Cfg}
    (h : SegSt w fp hp L m0 q0 c1 P c) (hP : P = P') (hc : ∀ j < P, c1 j = c2 j) : SegSt w fp hp L m0 q0 c2 P' c := by
  subst hP; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun j hj => (h11 j hj).trans (hc j hj), h12⟩

private abbrev RePost (w fp hp L : Nat) (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (P s n i : Nat) (c : Cfg) : Prop :=
  SegSt w fp hp L m0 q0 cont P c ∧ rg c xA = s + 1 ∧ rg c xS = 0 ∧ rg c xE = 0 + 9 * n ∧ rg c xF = i + 1
private abbrev Pro2Post (fp hp L : Nat) (m0 : Nat → Nat) (q0 : Nat) (c : Cfg) : Prop :=
  c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp ∧ mm c = m0 ∧ rg c u3 = L ∧ rg c xF = 0
private abbrev TwoCode (w o dst : Nat) (pro re : RIs) : RIs :=
  pro ++ setupCode w ++ whileBlk (.eq xF u1) (re ++ copyLoop (o + pro.length + 14 + re.length) ++ [.const u1 2])
    (o + pro.length + 13) ++ finCode dst

private theorem bodyPass_detBT4 {oB B fp hp L P i s n : Nat} {re : RIs}
    (hb : BlockAt p oB (re ++ copyLoop (oB + re.length) ++ [.const u1 2])) {m0 : Nat → Nat} {q0 : Nat} {cont : Nat → Bool}
    (hw : 16 ≤ w) (hfn : Fits w (9 * n)) (hfa : Fits w (s + 1 + 9 * n / w + 1)) (hfP : Fits w (P + 9 * n))
    (hfd : Fits w (hp + 1 + (P + 9 * n) / w + 1)) (hsrc : ∀ j < 9 * n, s + 1 + j / w < hp)
    (hB : hp + 1 + (P + 9 * n) / w + 1 < B)
    (hre : D4E oB re (maxFields re) (fun c => SegSt w fp hp L m0 q0 cont P c ∧ rg c xF = i)
      (fun _ => RePost w fp hp L m0 q0 cont P s n i) re.length (fun _ => B)) :
    D4E oB (re ++ copyLoop (oB + re.length) ++ [.const u1 2]) (maxFields (re ++ copyLoop (oB + re.length) ++ [.const u1 2]))
      (fun c => SegSt w fp hp L m0 q0 cont P c ∧ rg c xF = i)
      (fun _ c' => SegSt w fp hp L m0 q0 (fun j => if j < P then cont j else sb w m0 (s + 1) (0 + (j - P))) (P + 9 * n) c' ∧
        rg c' xF = i + 1 ∧ rg c' u1 = 2) (n * 38 + re.length + 2) (fun _ => B) := by
  set body := re ++ copyLoop (oB + re.length) ++ [.const u1 2]; set Nb := maxFields body
  have h1 := monoNC (N' := Nb) hre (by simp [Nb, body])
  have h2 := monoNC (N' := Nb) (seg_loop_detBT4 (spec := spec) (M := M) (oB + re.length) B hb.left.right fp hp L m0 q0
    cont P (s + 1) 0 n (i + 1) hw (by simpa using hfn) (by simpa using hfa) hfP hfd (fun j hj => hsrc j (by omega)) hB)
    (by simp [Nb, body])
  have h3 := (str1 (spec := spec) (w := w) (M := M) [.const u1 2] (oB + (re.length + 38)) Nb (by simpa [List.length_append] using hb.right) rfl
    (by simp [Nb, body]) (B := fun _ => B)
    (Pre := fun c => SegSt w fp hp L m0 q0 (fun j => if j < P then cont j else sb w m0 (s + 1) (0 + (j - P))) (P + 9 * n) c ∧ rg c xF = i + 1)
    (Q := fun _ c' => SegSt w fp hp L m0 q0 (fun j => if j < P then cont j else sb w m0 (s + 1) (0 + (j - P))) (P + 9 * n) c' ∧
      rg c' xF = i + 1 ∧ rg c' u1 = 2) fun c ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, hlow, h10, h11, h12⟩, hF⟩ => by
      al_ev [SegSt, h1, h2, h3, h4, h5, h6, h7, h8, h10, hF]
      exact ⟨fits_two_pow_le hw (by decide), hlow, h11, h12⟩).toEx
  exact ((seqC (seqC h1 h2 rfl le_rfl) h3 (by simp [List.length_append]) (by simp; omega)).mono
    (fun _ h => h) (fun _ _ _ _ h => h) le_rfl (fun _ _ _ => le_rfl) le_rfl).eq_blk rfl

private def reLoad (dst : Nat) : RIs :=
  ldArg dst ++ [.bin .add u1 u1 xF, .load u1 u1, .load u2 u1, .const u4 1, .bin .sub xE u2 u4]

private theorem reLoad_detBT4 {oB dst B fp hp L P v i s n : Nat} (hb : BlockAt p oB (reLoad dst))
    {m0 : Nat → Nat} {q0 : Nat} {cont : Nat → Bool} (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v)
    (hs : m0 (v + i) = s) (hn : m0 s = 9 * n + 1) (hdst : fp + (dst + 1) < hp) (hvi : v + i < hp) (hsp : s < hp)
    (hfp : Fits w hp) (hfn : Fits w (9 * n + 1)) (hB : hp < B) :
    D4 oB (reLoad dst) (maxFields (reLoad dst)) (fun c => SegSt w fp hp L m0 q0 cont P c ∧ rg c xF = i) (execs (reLoad dst))
      (fun _ c' => SegSt w fp hp L m0 q0 cont P c' ∧ rg c' xF = i ∧ rg c' u1 = s ∧ rg c' u4 = 1 ∧ rg c' xE = 9 * n)
      8 (fun _ => B) :=
  str1 (reLoad dst) oB _ hb rfl le_rfl fun c ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, hlow, h10, h11, h12⟩, hF⟩ => by
    have g1 : mm c (fp + (dst + 1)) = v := (hlow _ hdst).trans hv
    have g2 : mm c (v + i) = s := (hlow _ hvi).trans hs
    have g3 : mm c s = 9 * n + 1 := (hlow _ hsp).trans hn
    al_ev [reLoad, ldArg, SegSt, h1, h2, h3, h4, h5, h6, h7, h8, h10, hF, g1, g2, g3]
    exact ⟨⟨fits_mono hfp (by omega), fits_mono hfp (by omega), fits_mono hfp (by omega),
        fits_two_pow_le hw (by decide), fits_mono hfn (by omega)⟩, ⟨by omega, by omega, by omega⟩, ⟨hlow, h11, h12⟩, by omega⟩

private theorem catApp_detBT4 {dst o B fp hp hb0 v pa pb : Nat} {pro re tail : RIs}
    (hreEq : re = reLoad dst ++ tail) (hqf_tail : qfreeCheck tail = true) (hb : BlockAt p o (TwoCode w o dst pro re))
    {m0 : Nat → Nat} {q0 f0 : Nat} {xs ys ys' : List (BitVec 8)} (hw : 16 ≤ w)
    (hys' : ys' = ys ∨ ∃ K, ys' = ys.take K) (hv : m0 (fp + (dst + 1)) = v) (hpa : m0 v = pa) (hpb : m0 (v + 1) = pb)
    (hvp : v + 2 ≤ hp) (hbx : BlobAt w m0 hb0 hp pa (BitCodec.encode xs)) (hby : BlobAt w m0 hb0 hp pb (BitCodec.encode ys))
    (hdst : fp + (dst + 1) < hb0) (hhb : hb0 ≤ hp) (hfL : Fits w (9 * (xs.length + ys.length) + 1))
    (hfh : Fits w (hp + 9 * (xs.length + ys.length) / w + 1 + 1)) (hB : hp + 1 + 9 * (xs.length + ys.length) / w + 1 < B)
    (hpro : BlockAt p o pro → m0 pa = 9 * xs.length + 1 → m0 pb = 9 * ys.length + 1 → pa < hp → pb < hp → Fits w hp → hp < B →
      D4 o pro (maxFields pro) (ProPre fp hp m0 q0 f0) (execs pro)
        (fun _ => Pro2Post fp hp (9 * xs.length + 9 * ys'.length + 1) m0 q0) pro.length (fun _ => B))
    (htail : BlockAt p (o + pro.length + 14 + 8) tail → Fits w hp →
      ∀ P i s n n', i ≤ 1 → (i = 0 → P = 0 ∧ s = pa ∧ n = xs.length ∧ n' = xs.length) →
        (i = 1 → P = 9 * xs.length ∧ s = pb ∧ n = ys.length ∧ n' = ys'.length) →
        s + 1 ≤ hp → n ≤ xs.length + ys.length →
        D4 (o + pro.length + 14 + 8) tail (maxFields tail)
          (fun c => SegSt w fp hp (9 * xs.length + 9 * ys'.length + 1) m0 q0
            (fun j => (BitCodec.encode (xs ++ ys')).getD j false) P c ∧ rg c xF = i ∧ rg c u1 = s ∧ rg c u4 = 1 ∧ rg c xE = 9 * n)
          (execs tail)
          (fun _ => RePost w fp hp (9 * xs.length + 9 * ys'.length + 1) m0 q0
            (fun j => (BitCodec.encode (xs ++ ys')).getD j false) P s n' i) tail.length (fun _ => B)) :
    D4E o (TwoCode w o dst pro re) (maxFields (TwoCode w o dst pro re)) (ProPre fp hp m0 q0 f0)
      (fun _ => TailPost w fp hp hb0 dst m0 q0 (9 * (xs ++ ys').length + 1) (BitCodec.encode (xs ++ ys')))
      ((xs.length + ys'.length) * 38 + pro.length + 2 * re.length + 32) (fun _ => B) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hLx, _, hxh⟩ := blob_facts hw0 hbx; obtain ⟨hLy, _, hyh⟩ := blob_facts hw0 hby
  have hle : ys'.length ≤ ys.length := by rcases hys' with rfl | ⟨K, rfl⟩; exact le_rfl; rw [List.length_take]; omega
  have hla : (xs ++ ys').length = xs.length + ys'.length := List.length_append
  set nx := xs.length; set ny' := ys'.length; set bs := BitCodec.encode (xs ++ ys')
  set oH := o + pro.length + 13; set body := re ++ copyLoop (oH + 1 + re.length) ++ [.const u1 2]
  set loop := whileBlk (.eq xF u1) body oH; set fin := pro ++ setupCode w ++ loop ++ finCode dst
  set Nc := maxFields fin; set L := 9 * nx + 9 * ny' + 1
  have hbl : body.length = re.length + 39 := by simp [body]
  have hll : loop.length = re.length + 41 := by simp [loop, whileBlk, hbl]
  have hbF : BlockAt p (oH + (re.length + 41)) (finCode dst) := by simpa [List.length_append, hll, oH, Nat.add_assoc] using hb.right
  have hbL : BlockAt p oH loop := by simpa [TwoCode, List.length_append, loop, body, oH, Nat.add_assoc] using hb.left.right
  have hbm : maxFields body ≤ Nc := by simp [Nc, fin, loop, whileBlk]
  have hoN : oH + (body.length + 2) ≤ Nc :=
    (show oH + (body.length + 2) ≤ maxFields loop by simp [loop, whileBlk, maxFields, maxField]; omega).trans (by simp [Nc, fin])
  have hqf_re : qfreeCheck re = true := by rw [hreEq]; simp [hqf_tail, show qfreeCheck (reLoad dst) = true from rfl]
  have hqfb : qfreeCheck body = true := by simp [body, qfreeCheck, hqf_re]; exact ⟨rfl, rfl⟩
  have hdv := Nat.div_le_div_right (c := w) (show 9 * nx + 9 * ny' ≤ 9 * (nx + ys.length) by omega)
  have hdy := Nat.div_le_div_right (c := w) (show 9 * ny' ≤ 9 * ys.length by omega)
  have hdx := Nat.div_le_div_right (c := w) (show 9 * nx ≤ 9 * nx + 9 * ny' by omega)
  have _ := Nat.zero_le (9 * nx / w); have _ := Nat.zero_le (9 * ys.length / w); have _ := Nat.zero_le (9 * (nx + ys.length) / w)
  have hfp : Fits w hp := fits_mono hfh (by omega)
  let PK (P f u : Nat) (c : Cfg) := SegSt w fp hp L m0 q0 (fun j => bs.getD j false) P c ∧ rg c xF = f ∧ rg c u1 = u
  have hPKg : ∀ P f u c pc', PK P f u c → PK P f u (goto c pc') := fun _ _ _ _ _ h => by simpa [PK, SegSt, goto] using h
  let P0 := PK 0 0 1; let P1 := PK (9 * nx) 1 2; let P2 := PK (9 * nx + 9 * ny') 2 2
  have h2 : D4E (o + pro.length) (setupCode w) Nc (Pro2Post fp hp L m0 q0) (fun _ => P0) 13 (fun _ => B) :=
    (((setupCore_detBT4 (spec := spec) (M := M) (o + pro.length) B hb.left.left.right fp hp L m0 q0 (fun j => bs.getD j false)
      hw (fits_mono hfh (by omega)) (by omega)).mono' (fun _ ⟨h1, h2, h3, h4, h5, _⟩ => ⟨h1, h2, h3, h4, h5⟩)
      (fun _ _ ⟨_, _, _, _, _, hFf⟩ ⟨hS, hu1, hK⟩ => ⟨hS, (hK xF (by simp)).trans hFf, hu1⟩) le_rfl).mono_N
      (N' := Nc) (by simp [Nc, fin])).toEx
  obtain ⟨-, hbody, -⟩ := blockAt_whileBlk_parts hbL
  have hbRe : BlockAt p (o + pro.length + 14) (reLoad dst ++ tail) := by simpa [hreEq, oH, Nat.add_assoc] using hbody.left.left
  have mkRe : ∀ P i s n n', i ≤ 1 → (i = 0 → P = 0 ∧ s = pa ∧ n = nx ∧ n' = nx) →
      (i = 1 → P = 9 * nx ∧ s = pb ∧ n = ys.length ∧ n' = ny') →
      D4E (oH + 1) re (maxFields re) (fun c => SegSt w fp hp L m0 q0 (fun j => bs.getD j false) P c ∧ rg c xF = i)
        (fun _ => RePost w fp hp L m0 q0 (fun j => bs.getD j false) P s n' i) re.length (fun _ => B) := by
    intro P i s n n' hi h0 h1
    have ⟨hs, hn, hsp, hnl⟩ : m0 (v + i) = s ∧ m0 s = 9 * n + 1 ∧ s + 1 ≤ hp ∧ n ≤ nx + ys.length := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · obtain ⟨_, rfl, rfl, _⟩ := h0 rfl; exact ⟨by simpa using hpa, hLx, by omega, by omega⟩
      · obtain ⟨_, rfl, rfl, _⟩ := h1 rfl; exact ⟨hpb, hLy, by omega, by omega⟩
    have hL := ((reLoad_detBT4 (spec := spec) (M := M) (B := B) (L := L) (P := P) (q0 := q0)
      (cont := fun j => bs.getD j false) hbRe.left hw hv hs hn (by omega) (by omega) (by omega) hfp
      (fits_mono hfL (by omega)) (by omega)).mono_N (N' := maxFields re) (by rw [hreEq]; simp)).toEx
    have hT := ((htail (by simpa [reLoad, ldArg] using hbRe.right) hfp P i s n n' hi h0 h1 hsp hnl).mono_N
      (N' := maxFields re) (by rw [hreEq]; simp)).toEx
    exact (seqC hL hT rfl (by rw [hreEq]; simp [reLoad, ldArg]; omega)).eq_blk hreEq.symm
  obtain ⟨_, hg1⟩ := bodyPass_detBT4 (spec := spec) (M := M) hbody hw (fits_mono hfL (by omega)) (fits_mono hfp (by omega))
    (fits_mono hfL (by omega)) (fits_mono hfh (by rw [Nat.zero_add]; omega))
    (fun j hj => by have := Nat.div_le_div_right (c := w) (show j ≤ 9 * nx by omega); omega) (by rw [Nat.zero_add]; omega)
    (mkRe 0 0 pa nx nx (Nat.zero_le _) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (by omega))
  obtain ⟨_, hg2⟩ := bodyPass_detBT4 (spec := spec) (M := M) hbody hw (fits_mono hfL (by omega)) (fits_mono hfp (by omega))
    (fits_mono hfL (by omega)) (fits_mono hfh (by omega))
    (fun j hj => by have := Nat.div_le_div_right (c := w) (show j ≤ 9 * ny' by omega); omega) (by omega)
    (mkRe (9 * nx) 1 pb ys.length ny' le_rfl (by omega) (fun _ => ⟨rfl, rfl, rfl, rfl⟩))
  have hB1 := (hg1.mono_N hbm).mono' (Pre' := P0) (Q' := fun _ => P1) (fun _ ⟨a, b, _⟩ => ⟨a, b⟩)
    (fun _ _ _ ⟨hS1, hF1, hU1⟩ => ⟨segSt_congr hS1 (Nat.zero_add _) fun j hj => by
      simp only [Nat.not_lt_zero, ite_false, Nat.zero_add, Nat.sub_zero]
      rw [sb_blob_fl hw0 hbx j (by omega), enc_gD_fl _ (by rw [hla]; omega), fl_append, gD_app_l (by rw [fl_length]; omega)], hF1, hU1⟩) le_rfl
  have hB2 := (hg2.mono_N hbm).mono' (Pre' := P1) (Q' := fun _ => P2) (fun _ ⟨a, b, _⟩ => ⟨a, b⟩)
    (fun _ _ _ ⟨hS2, hF2, hU2⟩ => ⟨segSt_congr hS2 rfl fun j hj => by
      split_ifs with hjx; · rfl
      · rw [Nat.zero_add, sb_blob_fl hw0 hby (j - 9 * nx) (by omega), enc_gD_fl _ (by rw [hla]; omega), fl_append,
          gD_app_r (by rw [fl_length]; omega), fl_length]
        rcases hys' with rfl | ⟨K, rfl⟩; · rfl
        · rw [fl_take, gD_take (by have := List.length_take_le K ys; omega)], hF2, hU2⟩) le_rfl
  have hDone := detBT4_loopDone (spec := spec) (w := w) (M := M) (o := oH) (N := Nc) (.eq xF u1) P2 (fun _ => B) hbL
    (smallP_of_maxFields_le hbm) (qfree_of_check hqfb) hoN (fun c pc' => hPKg _ _ _ c pc') (fun _ _ ⟨_, hF, hU⟩ => by simp [condHolds, hF, hU])
  have hS2 := detBT4_loopStep (.eq xF u1) P1 P2 P2 hbL hoN (fun c pc' => hPKg _ _ _ c pc') (fun c pc' => hPKg _ _ _ c pc')
    (fun _ _ ⟨_, hF, hU⟩ => by simp [condHolds, hF, hU]) hB2 hDone (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
  have h3 : D4E oH loop Nc P0 (fun _ => P2) ((nx + ny') * 38 + 2 * re.length + 9) (fun _ => B) :=
    ⟨_, (detBT4_loopStep (.eq xF u1) P0 P1 P2 hbL hoN (fun c pc' => hPKg _ _ _ c pc') (fun c pc' => hPKg _ _ _ c pc')
      (fun _ _ ⟨_, hF, hU⟩ => by simp [condHolds, hF, hU]) hB1 hS2 (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)).mono_t (by omega)⟩
  have h4 : D4E (oH + (re.length + 41)) (finCode dst) Nc P2 (fun _ => TailPost w fp hp hb0 dst m0 q0 L bs) 10 (fun _ => B) :=
    (((fin_detBT4 (spec := spec) (M := M) (oH + (re.length + 41)) dst B hbF fp hp L hw (by omega) (fits_mono hfL (by omega))
      (fits_mono hfp (by omega)) (fits_mono hfh (by rw [show L - 1 = 9 * nx + 9 * ny' by omega]; omega)) (by omega) (by omega)).mono_N
      (N' := Nc) (by simp [Nc, fin])).mono' (Pre' := P2) (Q' := fun _ => TailPost w fp hp hb0 dst m0 q0 L bs)
      (fun _ ⟨⟨_, hF, hH, hW, _, _, _, _, _, hhd, _, _⟩, _, _⟩ => ⟨hF, hH, hW, hhd⟩)
      (fun _ _ ⟨hSeg, _, _⟩ hFin => fin_to_tailOut (by omega) (by rw [enc_len, hla]; omega) (by omega) (fun _ _ => rfl)
        (by have := enc_gD_last (xs ++ ys'); rw [hla] at this; rwa [show L - 1 = 9 * (nx + ny') by omega]) (by omega) hhb
        (by rwa [show 9 * nx + 9 * ny' = L - 1 by omega] at hSeg) hFin) le_rfl).toEx
  rw [show 9 * (xs ++ ys').length + 1 = L by rw [hla]; omega]
  exact (seqC (seqC (seqC ((hpro hb.left.left.left hLx hLy (by omega) (by omega) hfp (by omega)).mono_N
    (N' := Nc) (by simp [Nc, fin])).toEx h2 rfl le_rfl)
    h3 (by simp [oH]; omega) le_rfl) h4 (by simp [oH, hll]; omega) (by omega)).eq_blk rfl

theorem cat2_detBT4 (dst o B : Nat) (hb : BlockAt p o (catFin2 w dst o)) (fp hp hb0 v pa pb : Nat) (m0 : Nat → Nat)
    (q0 f0 : Nat) (xs ys : List (BitVec 8)) (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hpa : m0 v = pa)
    (hpb : m0 (v + 1) = pb) (hvp : v + 2 ≤ hp) (hbx : BlobAt w m0 hb0 hp pa (BitCodec.encode xs))
    (hby : BlobAt w m0 hb0 hp pb (BitCodec.encode ys)) (hdst : fp + (dst + 1) < hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * (xs.length + ys.length) + 1)) (hfh : Fits w (hp + 9 * (xs.length + ys.length) / w + 1 + 1))
    (hB : hp + 1 + 9 * (xs.length + ys.length) / w + 1 < B) :
    D4E o (catFin2 w dst o) (maxFields (catFin2 w dst o)) (ProPre fp hp m0 q0 f0)
      (fun _ => TailPost w fp hp hb0 dst m0 q0 (9 * (xs ++ ys).length + 1) (BitCodec.encode (xs ++ ys)))
      ((xs.length + ys.length) * 38 + 66) (fun _ => B) := by
  refine (catApp_detBT4 (spec := spec) (M := M) (pro := proCat2 dst) (re := catRe dst)
    (tail := [.bin .add xA u1 u4, .const xS 0, .bin .add xF xF u4])
    (by simp [catRe, reLoad, List.append_assoc]) rfl hb hw (Or.inl rfl) hv hpa hpb hvp hbx hby hdst hhb hfL hfh hB ?_ ?_).mono
    (fun _ h => h) (fun _ _ _ _ h => h) (by simp [proCat2, ldArg, catRe]) (fun _ _ _ => le_rfl) le_rfl
  · intro hbP hLx hLy hpaH hpbH hfp hhpB
    exact str1 (proCat2 dst) o _ hbP rfl le_rfl fun c ⟨hq, hrf, hrh, hm, _⟩ => by
      al_ev [proCat2, ldArg, Pro2Post, hq, hrf, hrh, hm, hv, hpa, hpb, hLx, hLy]
      exact ⟨⟨fits_mono hfp (by omega), fits_mono hfp (by omega), fits_two_pow_le hw (by decide), fits_mono hfp (by omega),
          fits_mono hfL (by omega), fits_mono hfL (by omega), fits_two_pow_le hw (by decide)⟩,
        ⟨by omega, by omega, by omega, by omega, by omega⟩, by omega⟩
  · intro hbT hfp P i s n n' hi h0 h1 hsp _
    have hnn : n' = n := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact (h0 rfl).2.2.2.trans (h0 rfl).2.2.1.symm
      · exact (h1 rfl).2.2.2.trans (h1 rfl).2.2.1.symm
    exact str1 _ _ _ hbT rfl le_rfl fun c ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, hlow, h10, h11, h12⟩, hF, hu1, hu4, hxE⟩ => by
      al_ev [RePost, SegSt, h1, h2, h3, h4, h5, h6, h7, h8, h10, hF, hu1, hu4, hxE]
      exact ⟨⟨fits_mono hfp (by omega), fits_two_pow_le hw (by decide), fits_two_pow_le hw (by omega)⟩, ⟨hlow, h11, h12⟩, by omega⟩

theorem app2_detBT4 (K dst o B : Nat) (hb : BlockAt p o (appFin K w dst o)) (fp hp hb0 v pa pb : Nat) (m0 : Nat → Nat)
    (q0 f0 : Nat) (xs ys : List (BitVec 8)) (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hpa : m0 v = pa)
    (hpb : m0 (v + 1) = pb) (hvp : v + 2 ≤ hp) (hbx : BlobAt w m0 hb0 hp pa (BitCodec.encode xs))
    (hby : BlobAt w m0 hb0 hp pb (BitCodec.encode ys)) (hdst : fp + (dst + 1) < hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * (xs.length + ys.length) + 1)) (hfK : Fits w (9 * K))
    (hfh : Fits w (hp + 9 * (xs.length + ys.length) / w + 1 + 1)) (hB : hp + 1 + 9 * (xs.length + ys.length) / w + 1 < B) :
    D4E o (appFin K w dst o) (maxFields (appFin K w dst o)) (ProPre fp hp m0 q0 f0)
      (fun _ => TailPost w fp hp hb0 dst m0 q0 (9 * (xs ++ ys.take K).length + 1) (BitCodec.encode (xs ++ ys.take K)))
      ((xs.length + min ys.length K) * 38 + 77) (fun _ => B) := by
  have htk : (ys.take K).length = min ys.length K := by rw [List.length_take, Nat.min_comm]
  set appTail : RIs := [.const u2 (9 * K), .bin .sub u2 xE u2, .bin .mul u2 u2 xF, .bin .sub xE xE u2,
    .bin .add xA u1 u4, .const xS 0, .bin .add xF xF u4]
  refine (catApp_detBT4 (spec := spec) (M := M) (pro := proApp K dst) (re := appRe K dst) (tail := appTail)
    (by simp [appRe, reLoad, appTail, List.append_assoc]) rfl hb hw
    (Or.inr ⟨K, rfl⟩) hv hpa hpb hvp hbx hby hdst hhb hfL hfh hB ?_ ?_).mono
    (fun _ h => h) (fun _ _ _ _ h => h) (by simp [proApp, ldArg, appRe, htk]) (fun _ _ _ => le_rfl) le_rfl
  · intro hbP hLx hLy hpaH hpbH hfp hhpB
    exact str1 (proApp K dst) o _ hbP rfl le_rfl fun c ⟨hq, hrf, hrh, hm, _⟩ => by
      al_ev [proApp, ldArg, Pro2Post, hq, hrf, hrh, hm, hv, hpa, hpb, hLx, hLy, htk]
      exact ⟨⟨fits_mono hfp (by omega), fits_mono hfp (by omega), fits_two_pow_le hw (by decide), fits_mono hfp (by omega),
          fits_mono hfL (by omega), hfK, fits_mono hfL (by omega), fits_mono hfL (by omega), fits_mono hfL (by omega),
          fits_two_pow_le hw (by decide)⟩, ⟨by omega, by omega, by omega, by omega, by omega⟩, by omega⟩
  · intro hbT hfp P i s n n' hi h0 h1 hsp hnl
    have ⟨hmul, hnn⟩ : (9 * n - 9 * K) * i = (if i = 0 then 0 else 9 * n - 9 * K) ∧ 9 * n - (9 * n - 9 * K) * i = 9 * n' := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · obtain ⟨_, _, rfl, rfl⟩ := h0 rfl; exact ⟨by simp, by omega⟩
      · obtain ⟨_, _, rfl, rfl⟩ := h1 rfl; exact ⟨by simp, by omega⟩
    exact str1 appTail _ _ hbT rfl le_rfl fun c ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, hlow, h10, h11, h12⟩, hF, hu1, hu4, hxE⟩ => by
      al_ev [appTail, RePost, SegSt, h1, h2, h3, h4, h5, h6, h7, h8, h10, hF, hu1, hu4, hxE, hmul]
      exact ⟨⟨hfK, fits_mono hfL (by omega), fits_mono hfL (by split_ifs <;> omega), fits_mono hfL (by omega),
        fits_mono hfp (by omega), fits_two_pow_le hw (by decide), fits_two_pow_le hw (by omega)⟩, ⟨hlow, h11, h12⟩, by omega⟩

end Blocks
end Computational.Proofs.WordRAM.Compile.Templates.AppendLoop
