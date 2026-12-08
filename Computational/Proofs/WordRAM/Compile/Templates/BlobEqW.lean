/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroExt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.DslBitCodecProofs

/-! # Length-First In-RAM Blob Equality over `ExtCode` (`BlobEqW`, 48 instrs) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.BlobEqW

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr Fits wordsFor unpackWords wordBits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp atomicSig atomicPureOps)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_uint8 lawfulBitCodec_list)
open DslBitCodecProofs (lawfulBitCodec_bytes)
open RamLib.Spec (BlockAt)
open RamLib.Instr (condHolds)
open Interface (numRegs regHp regFp Repr)
open Prims (exec execs Safe SafeAll execs_cons execs_nil)
open Compose (FinPost)
open ExprCompile (Gen GenOK ExtCode ExtOK codeUn)
open CodeSizeCompile (wideSum_of_smallP GenW genW_un)
open MacroWord.Nav (fits_mono)
open MacroWord.Ser (sEnc)
open MacroExt (ExprOK.unaryDet opReq)
open Touched.Basic (InstrTouchedBelow InstrsTouchedBelow)
open RamSymExec.DetBT4 (DetBT4 DetBT4Ex iteBlk whileBlk forBlk maxField maxFields smallP_of_maxFields_le qfree_of_check
  blockAt_split blockAt_split3 blockAt_eq_off blockAt_whileBlk_parts blockAt_iteBlk_parts detBT4_straight_reflective
  detBT4_seq detBT4_seq3 detBT4_ite_true detBT4_ite_false detBT4_for detBT4_param_wit)

local notation "Cfg" => RAMCfg numRegs
local notation "Data" => RAMData numRegs
local notation "Prog" => RAMProgram numRegs
local notation "RIs" => List (RAMInstr numRegs)
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

local macro "be_ev" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp +decide only [SafeAll, Safe, InstrsTouchedBelow, InstrTouchedBelow, execs_cons, execs_nil, exec,
    _root_.MainSecurity.RAMData.set, _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
    ite_true, ite_false, true_and, and_true, $ls,*])

section Bitwise

theorem shift_mask_full {w : Nat} (hw : 1 ≤ w) : (1 <<< (w - 1)) + ((1 <<< (w - 1)) - 1) = 2 ^ w - 1 := by
  rw [Nat.one_shiftLeft]; have := Nat.one_le_two_pow (n := w - 1)
  have : 2 ^ w = 2 ^ (w - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  omega
theorem shift_mask_full_lt {w : Nat} (hw : 1 ≤ w) : (1 <<< (w - 1)) + ((1 <<< (w - 1)) - 1) < 2 ^ w := by
  rw [shift_mask_full hw]; have := Nat.one_le_two_pow (n := w); omega
theorem shift_one_lt {w r : Nat} (hr : r < w) : 1 <<< r < 2 ^ w := by
  rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) hr
theorem and_two_pow_sub_one (u k : Nat) : u &&& (2 ^ k - 1) = u % 2 ^ k :=
  Nat.eq_of_testBit_eq fun i => by rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
theorem and_two_pow_sub_one_lt {u k w : Nat} (hkw : k ≤ w) : u &&& (2 ^ k - 1) < 2 ^ w := by
  rw [and_two_pow_sub_one]; exact lt_of_lt_of_le (Nat.mod_lt u (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by omega) hkw)

private theorem eqBit_eval (u v : Nat) : 1 - ((u ^^^ v) / (u ^^^ v)) = if u = v then 1 else 0 := by
  by_cases h : u = v; · subst h; simp
  · have : u ^^^ v ≠ 0 := fun hx => h <| Nat.eq_of_testBit_eq fun i => by
      have hi := congrArg (·.testBit i) hx; rw [Nat.testBit_xor, Nat.zero_testBit] at hi
      revert hi; cases u.testBit i <;> cases v.testBit i <;> decide
    simp [h, Nat.div_self (Nat.pos_of_ne_zero this)]
private theorem ite_one_zero_and (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then 1 else 0) &&& (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
private theorem mod_two_pow_eq_iff_testBit (u v k : Nat) :
    u % 2 ^ k = v % 2 ^ k ↔ ∀ bit < k, u.testBit bit = v.testBit bit :=
  ⟨fun h b hb => by simpa [Nat.testBit_mod_two_pow, hb] using congrArg (·.testBit b) h,
   fun h => Nat.eq_of_testBit_eq fun b => by rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]; by_cases hb : b < k <;> simp [hb, h]⟩

theorem flatMap_range_wordBits_length (w K : Nat) (f : Nat → Nat) :
    ((List.range K).flatMap fun i => wordBits w (f i)).length = K * w := by
  induction K with | zero => simp | succ K ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, DslWordCodecProofs.wordBits_length]; ring

theorem flatMap_range_wordBits_getElem {w K : Nat} (hw : 0 < w) (f : Nat → Nat) (idx : Nat) (hidx : idx < K * w) :
    ((List.range K).flatMap fun i => wordBits w (f i))[idx]'(by rw [flatMap_range_wordBits_length]; exact hidx) =
      (f (idx / w)).testBit (idx % w) := by
  induction K with | zero => simp at hidx | succ K ih =>
    have hK := flatMap_range_wordBits_length w K f
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]; by_cases hlt : idx < K * w
    · rw [List.getElem_append_left (by omega)]; exact ih hlt
    · have hd : idx - K * w < w := by rw [Nat.add_mul, Nat.one_mul] at hidx; omega
      have heq : idx = (idx - K * w) + w * K := by have := Nat.mul_comm w K; omega
      rw [List.getElem_append_right (by omega)]; simp only [wordBits, List.getElem_ofFn]; unfold wordBits at hK; rw [hK]
      rw [show idx / w = K by rw [heq, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hd, Nat.zero_add],
          show idx % w = idx - K * w by conv_lhs => rw [heq]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]]

theorem le_wordsFor_mul {w L : Nat} (hw : 0 < w) : L ≤ wordsFor w L * w := by
  unfold wordsFor; split; · omega
  · have := Nat.div_add_mod (L + w - 1) w; have := Nat.mod_lt (L + w - 1) hw; have := Nat.mul_comm ((L + w - 1) / w) w; omega
theorem div_le_wordsFor {w L : Nat} (hw : 0 < w) : L / w ≤ wordsFor w L := by
  unfold wordsFor; split; · simp_all
  · exact Nat.div_le_div_right (by omega)
theorem unpackWords_length_eq {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a L : Nat) : (unpackWords w mem a L).length = L :=
  List.length_take_of_le (by rw [flatMap_range_wordBits_length]; exact le_wordsFor_mul hw)
theorem unpackWords_getElem {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a L idx : Nat) (hidx : idx < L) :
    (unpackWords w mem a L)[idx]'(by rw [unpackWords_length_eq hw]; exact hidx) = (mem (a + idx / w)).testBit (idx % w) := by
  simp only [unpackWords, List.getElem_take]
  exact flatMap_range_wordBits_getElem hw (fun i => mem (a + i)) idx (lt_of_lt_of_le hidx (le_wordsFor_mul hw))

private theorem unpackWords_eq_iff {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a b L : Nat) :
    unpackWords w mem a L = unpackWords w mem b L ↔
      (∀ j < L / w, mem (a + j) % 2 ^ w = mem (b + j) % 2 ^ w) ∧
        mem (a + L / w) % 2 ^ (L % w) = mem (b + L / w) % 2 ^ (L % w) := by
  have hdmL := Nat.div_add_mod L w; have hrmL := Nat.mod_lt L hw; constructor
  · intro heq
    have hstep : ∀ j bit, bit < w → bit + w * j < L → (mem (a + j)).testBit bit = (mem (b + j)).testBit bit := fun j bit hbw hidx => by
      have hb := congrArg (·[bit + w * j]?) heq
      rw [List.getElem?_eq_getElem (by rw [unpackWords_length_eq hw]; exact hidx),
          List.getElem?_eq_getElem (by rw [unpackWords_length_eq hw]; exact hidx),
          unpackWords_getElem hw mem a L _ hidx, unpackWords_getElem hw mem b L _ hidx] at hb
      simpa [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hbw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbw] using Option.some.inj hb
    exact ⟨fun j hj => (mod_two_pow_eq_iff_testBit ..).mpr fun bit hbw => hstep j bit hbw (by have := Nat.mul_le_mul_left w hj; rw [Nat.mul_succ] at this; omega),
      (mod_two_pow_eq_iff_testBit ..).mpr fun bit hbr => hstep (L / w) bit (lt_trans hbr hrmL) (by omega)⟩
  · rintro ⟨hfull, hrem⟩
    refine List.ext_getElem (by rw [unpackWords_length_eq hw, unpackWords_length_eq hw]) fun idx h1 _ => ?_
    have hidx : idx < L := by rwa [unpackWords_length_eq hw] at h1
    rw [unpackWords_getElem hw mem a L idx hidx, unpackWords_getElem hw mem b L idx hidx]
    have hbw := Nat.mod_lt idx hw; have hdm := Nat.div_add_mod idx w
    by_cases hlt : idx / w < L / w
    · exact (mod_two_pow_eq_iff_testBit ..).mp (hfull _ hlt) _ hbw
    · have hq : idx / w = L / w := by
        by_contra hne; have : w * (L / w + 1) ≤ w * (idx / w) := Nat.mul_le_mul_left w (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      rw [hq]; exact (mod_two_pow_eq_iff_testBit ..).mp hrem _ (by rw [hq] at hdm; omega)

end Bitwise

section Template

local notation "rOne" => (⟨2, by decide⟩ : Fin numRegs)
local notation "rZero" => (⟨3, by decide⟩ : Fin numRegs)
local notation "rW" => (⟨4, by decide⟩ : Fin numRegs)
local notation "rDst" => (⟨5, by decide⟩ : Fin numRegs)
local notation "rPa" => (⟨6, by decide⟩ : Fin numRegs)
local notation "rPb" => (⟨7, by decide⟩ : Fin numRegs)
local notation "rLa" => (⟨8, by decide⟩ : Fin numRegs)
local notation "rLb" => (⟨9, by decide⟩ : Fin numRegs)
local notation "rMask" => (⟨10, by decide⟩ : Fin numRegs)
local notation "rUa" => (⟨11, by decide⟩ : Fin numRegs)
local notation "rUb" => (⟨12, by decide⟩ : Fin numRegs)
local notation "rRes" => (⟨13, by decide⟩ : Fin numRegs)

@[expose] def eqOpen (dst : Nat) : RIs :=
  [.const rOne 1, .const rZero 0, .const rDst dst, .bin .add rDst regFp rDst, .bin .add rPa rDst rOne,
   .load rPa rPa, .bin .add rPb rPa rOne, .load rPa rPa, .load rPb rPb, .load rLa rPa, .load rLb rPb]
@[expose] def eqElse : RIs := [.store rDst rZero]
@[expose] def sameSetup (w : Nat) : RIs :=
  [.copy rRes rOne, .const rW w, .bin .add rPa rPa rOne, .bin .add rPb rPb rOne, .bin .sub rMask rW rOne,
   .bin .shiftLeft rUa rOne rMask, .bin .sub rMask rUa rOne, .bin .add rMask rUa rMask,
   .bin .mod rLb rLa rW, .bin .div rLa rLa rW]
@[expose] def wordBody : RIs :=
  [.load rUa rPa, .load rUb rPb, .bin .and rUa rUa rMask, .bin .and rUb rUb rMask, .bin .xor rUa rUa rUb,
   .bin .div rUa rUa rUa, .bin .sub rUa rOne rUa, .bin .and rRes rRes rUa, .bin .add rPa rPa rOne,
   .bin .add rPb rPb rOne, .bin .sub rLa rLa rOne]
@[expose] def wordLoop (oL : Nat) : RIs := .branch (.eq rLa rZero) (oL + 13) :: wordBody ++ [.jump oL]
@[expose] def remStore : RIs :=
  [.bin .shiftLeft rMask rOne rLb, .bin .sub rMask rMask rOne, .load rUa rPa, .load rUb rPb,
   .bin .and rUa rUa rMask, .bin .and rUb rUb rMask, .bin .xor rUa rUa rUb, .bin .div rUa rUa rUa,
   .bin .sub rUa rOne rUa, .bin .and rRes rRes rUa, .store rDst rRes]
@[expose] def eqThen (w oT : Nat) : RIs := sameSetup w ++ wordLoop (oT + 10) ++ remStore
@[expose] def blobEqFin (w dst oF : Nat) : RIs :=
  eqOpen dst ++ ([.branch (.eq rLa rLb) (oF + 14)] : RIs) ++ eqElse ++ ([.jump (oF + 48)] : RIs) ++ eqThen w (oF + 14)

@[simp] private theorem blobEqFin_length (w dst oF : Nat) : (blobEqFin w dst oF).length = 48 := rfl
@[expose] def codeBlobEq (w : Nat) (ga : Gen) (la : Nat) : Gen := codeUn ga la (fun _ dst oF => blobEqFin w dst oF)
@[expose] def blobEqExtra (w L₁ L₂ : Nat) : Nat := if L₁ = L₂ then 35 + 13 * (L₁ / w) else 14

theorem blobEqExtra_le_min (w L₁ L₂ : Nat) : blobEqExtra w L₁ L₂ ≤ 35 + 13 * (min L₁ L₂ / w) := by
  unfold blobEqExtra; split; · rename_i h; subst h; simp
  · omega

private theorem blobEqFin_maxFields (w dst oF N : Nat) (h1 : 1 ≤ N) (hw : w ≤ N) (hd : dst ≤ N) (ho : oF + 48 ≤ N) :
    maxFields (blobEqFin w dst oF) ≤ N := by
  simp only [blobEqFin, eqOpen, eqElse, eqThen, sameSetup, wordLoop, wordBody, remStore, maxFields, maxField,
    List.cons_append, List.nil_append, Nat.max_le]; omega

private def fullWordsEq (w : Nat) (m0 : Nat → Nat) (pa pb n : Nat) : Bool :=
  (List.range n).all fun j => decide (m0 (pa + 1 + j) % 2 ^ w = m0 (pb + 1 + j) % 2 ^ w)
private theorem fullWordsEq_succ (w : Nat) (m0 : Nat → Nat) (pa pb n : Nat) :
    fullWordsEq w m0 pa pb (n + 1) =
      (fullWordsEq w m0 pa pb n && decide (m0 (pa + 1 + n) % 2 ^ w = m0 (pb + 1 + n) % 2 ^ w)) := by
  simp [fullWordsEq, List.range_succ]

private abbrev Pre1 (fp hp dst pa pb L₁ L₂ : Nat) (m0 : Nat → Nat) (d : Data) : Prop :=
  d.mem = m0 ∧ d.regs regFp = fp ∧ d.regs regHp = hp ∧ d.regs rOne = 1 ∧ d.regs rZero = 0 ∧
  d.regs rDst = fp + dst ∧ d.regs rPa = pa ∧ d.regs rPb = pb ∧ d.regs rLa = L₁ ∧ d.regs rLb = L₂

private abbrev WordInv (w fp hp dst pa pb L : Nat) (m0 : Nat → Nat) (k : Nat) (d : Data) : Prop :=
  k ≤ L / w ∧ d.mem = m0 ∧ d.regs regFp = fp ∧ d.regs regHp = hp ∧ d.regs rOne = 1 ∧ d.regs rZero = 0 ∧
  d.regs rDst = fp + dst ∧ d.regs rMask = 2 ^ w - 1 ∧ d.regs rLb = L % w ∧ d.regs rLa = k ∧
  d.regs rPa = pa + 1 + (L / w - k) ∧ d.regs rPb = pb + 1 + (L / w - k) ∧
  d.regs rRes = if fullWordsEq w m0 pa pb (L / w - k) then 1 else 0

section LoopAndFinisher

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : Prog}

local notation "D4" => DetBT4 (spec := spec) w M p
local notation "D4E" => DetBT4Ex (spec := spec) w M p

private theorem str1 (code : RIs) (o N : Nat) {B : Cfg → Nat} (hb : BlockAt p o code)
    (hsim : Touched.Basic.isSimpleAll code = true) (hN : maxFields code ≤ N) {Pre : Cfg → Prop} {Q : Cfg → Cfg → Prop}
    (h : ∀ c, Pre c → SafeAll w code c ∧ InstrsTouchedBelow (B c) code c ∧ Q c (execs code c)) :
    D4 o code N Pre (execs code) Q code.length B :=
  detBT4_straight_reflective code o N hb hsim hN (fun c hc => (h c hc).1) (fun c hc => (h c hc).2.1) (fun c _ hc => (h c hc).2.2)

private theorem fits_eqBit_and (hw1 : 1 ≤ w) (u v : Nat) (P : Prop) [Decidable P] (hu : Fits w u) (hv : Fits w v) :
    Fits w (u ^^^ v) ∧ Fits w ((u ^^^ v) / (u ^^^ v)) ∧ Fits w (1 - (u ^^^ v) / (u ^^^ v)) ∧
    Fits w ((if P then 1 else 0) &&& (1 - (u ^^^ v) / (u ^^^ v))) := by
  have h1 : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hw1)
  have h0 : Fits w 0 := Nat.two_pow_pos w
  refine ⟨Nat.xor_lt_two_pow hu hv, ?_, fits_mono h1 (Nat.sub_le _ _), ?_⟩
  · by_cases hx : u ^^^ v = 0; · simp [hx, h0]
    · rw [Nat.div_self (Nat.pos_of_ne_zero hx)]; exact h1
  · rw [eqBit_eval, ite_one_zero_and]; split <;> [exact h1; exact h0]

theorem blobEqFin_detBT4 {S : Sig} {enc : Enc S} {b₁ b₂ : S.Base}
    (hb₁ : S.den b₁) (hb₂ : S.den b₂) (hb_base dst room oF N : Nat) (hroom : 2 ≤ room)
    (hblk : BlockAt p oF (blobEqFin w dst oF)) (h1N : 1 ≤ N) (hwN : w ≤ N) (hdN : dst ≤ N) (hoN : oF + 48 ≤ N) :
    let L₁ := (enc b₁ hb₁).length; let L₂ := (enc b₂ hb₂).length; let tF := blobEqExtra w L₁ L₂
    D4E oF (blobEqFin w dst oF) N
      (fun c => (rfp c + dst + room ≤ hb_base ∧ 0 < hb_base ∧ hb_base ≤ rhp c ∧ Fits w (rhp c + tF)) ∧
        Repr w enc hb_base (rhp c) (mm c) (.prod (.base b₁) (.base b₂)) (hb₁, hb₂) (mm c (rfp c + (dst + 1))))
      (fun c c' => c'.queries = c.queries ∧ FinPost w enc .bool hb_base dst tF (decide (enc b₁ hb₁ = enc b₂ hb₂)) c c')
      tF (fun c => rhp c + tF) := by
  intro L₁ L₂ tF; have htF_pos : 14 ≤ tF := by dsimp only [tF, blobEqExtra]; split_ifs <;> omega
  have hseq : blobEqFin w dst oF = eqOpen dst ++ iteBlk (.eq rLa rLb) eqElse (eqThen w (oF + 14)) (oF + 11) := by
    simp only [blobEqFin, iteBlk, eqElse, eqThen, sameSetup, wordLoop, wordBody, remStore,
      List.length_cons, List.length_nil, List.cons_append, List.nil_append, List.append_assoc]
  have hNall := blobEqFin_maxFields w dst oF N h1N hwN hdN hoN
  have hsub : ∀ {xs : RIs}, maxFields xs ≤ maxFields (blobEqFin w dst oF) → maxFields xs ≤ N := (·.trans hNall)
  refine detBT4_param_wit hblk (smallP_of_maxFields_le hNall) (qfree_of_check rfl) (fun c => (rfp c, rhp c, mm c))
    fun ⟨fp, hp, m0⟩ ⟨_, ⟨⟨hdst_hb, hb0_pos, hhb_hp, hfit_tF⟩, hPair⟩, hEqW⟩ => ?_
  simp only [Prod.mk.injEq] at hEqW; obtain ⟨hfpW, hhpW, hmW⟩ := hEqW
  simp only [hfpW, hhpW, hmW] at hdst_hb hhb_hp hfit_tF hPair
  set pa := m0 (m0 (fp + (dst + 1))); set pb := m0 (m0 (fp + (dst + 1)) + 1)
  obtain ⟨_, _, hp_pair, ⟨_, hfitL₁, hLa, _, hpa_hp, hunpA⟩, ⟨_, _, hLb, _, hpb_hp, hunpB⟩⟩ := hPair
  dsimp only at hfitL₁ hLa hpa_hp hunpA hLb hpb_hp hunpB
  have hfitHp : Fits w hp := fits_mono hfit_tF (by omega)
  have fm : ∀ {k}, k ≤ hp → Fits w k := fits_mono hfitHp
  have hw1 : 1 ≤ w := by cases w with | zero => unfold Fits at hfitHp; omega | succ _ => omega
  have hwf : Fits w w := Nat.lt_two_pow_self
  obtain ⟨hOpen, hIte⟩ := blockAt_split (hseq ▸ hblk) (oB := oF + 11) (by simp [eqOpen])
  obtain ⟨-, hElse, -, hThen⟩ := blockAt_iteBlk_parts hIte
  let P1 (c : Cfg) := Pre1 fp hp dst pa pb L₁ L₂ m0 c.data
  let Post (c' : Cfg) := rfp c' = fp ∧ hp ≤ rhp c' ∧ rhp c' ≤ hp + tF ∧
    (∀ a, a < hp → a ≠ fp + dst → mm c' a = m0 a) ∧
    Repr w enc hb_base (rhp c') (mm c') .bool (decide (enc b₁ hb₁ = enc b₂ hb₂)) (mm c' (fp + dst))
  have hOpen4 : D4 oF (eqOpen dst) N (fun c => (rfp c, rhp c, mm c) = (fp, hp, m0))
      (execs (eqOpen dst)) (fun _ => P1) 11 (fun _ => hp + tF) :=
    str1 (eqOpen dst) oF N hOpen rfl (hsub (by simp [blobEqFin])) fun _ hc => by
      simp only [Prod.mk.injEq] at hc; obtain ⟨hfp, hhp, hm⟩ := hc
      be_ev [P1, Pre1, eqOpen, hfp, hhp, hm, show fp + dst + 1 = fp + (dst + 1) by omega]
      exact ⟨by and_intros <;> exact fm (by omega), by and_intros <;> omega, rfl, rfl, hLa, hLb⟩
  have hIte4 : D4E (oF + 11) (iteBlk (.eq rLa rLb) eqElse (eqThen w (oF + 14)) (oF + 11)) N P1 (fun _ => Post) (tF - 11) (fun _ => hp + tF) := by
    by_cases hLenEq : L₁ = L₂
    · have htF : tF = 35 + 13 * (L₁ / w) := by simp [tF, blobEqExtra, hLenEq]
      have hpa_hp' : pa + 1 + wordsFor w L₁ ≤ hp := hpa_hp
      have hpb_hp' : pb + 1 + wordsFor w L₁ ≤ hp := hLenEq ▸ hpb_hp; have hq_le := div_le_wordsFor (L := L₁) hw1
      obtain ⟨hSetup, hLoop, hRem⟩ := blockAt_split3 (blockAt_eq_off (o' := oF + 14) hThen (by simp [eqElse]))
      have hSetup4 : D4 (oF + 14) (sameSetup w) N P1 (execs (sameSetup w))
          (fun _ c' => WordInv w fp hp dst pa pb L₁ m0 (L₁ / w) c'.data) 10 (fun _ => hp + tF) :=
        str1 (sameSetup w) (oF + 14) N hSetup rfl (hsub (by simp [blobEqFin, eqThen]))
          fun _ ⟨hm, hfp, hhp, h1, h0, hdst, hPa, hPb, hLa, _⟩ => by
            be_ev [WordInv, sameSetup, hm, hfp, hhp, h1, h0, hdst, hPa, hPb, hLa]
            exact ⟨⟨hwf, fm (by omega), fm (by omega), fits_mono hwf (Nat.sub_le _ _),
              shift_one_lt (by omega), fits_mono (shift_one_lt (by omega)) (Nat.sub_le _ _), shift_mask_full_lt hw1,
              fits_mono hwf (Nat.mod_lt L₁ hw1).le, fits_mono hfitL₁ (Nat.div_le_self _ _)⟩,
              ⟨le_rfl, shift_mask_full hw1, by simp, by simp, by simp [fullWordsEq]⟩⟩
      have hweq : wordLoop (oF + 24) = forBlk (.eq rLa rZero) wordBody (oF + 24) := by simp [wordLoop, forBlk, whileBlk, wordBody]
      have hbF : BlockAt p (oF + 24) (forBlk (.eq rLa rZero) wordBody (oF + 24)) := hweq ▸ blockAt_eq_off (o' := oF + 24) hLoop (by simp [sameSetup])
      obtain ⟨-, hbody, -⟩ := blockAt_whileBlk_parts hbF; have hmB : maxFields wordBody ≤ N := hsub (by simp [blobEqFin, eqThen, wordLoop])
      have hLoop4 := (detBT4_for (spec := spec) (M := M) (.eq rLa rZero) (fun k c => WordInv w fp hp dst pa pb L₁ m0 k c.data) (fun _ => hp + tF) hbF
        (smallP_of_maxFields_le hmB) (qfree_of_check rfl) (by simp [wordBody]; omega) (fun _ _ _ h => h) (fun _ _ => rfl)
        (fun _ _ hI => by simp [condHolds, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.1])
        (fun _ _ _ hI => by simp [condHolds, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.1])
        (fun k => str1 wordBody (oF + 24 + 1) N hbody rfl hmB fun _ ⟨hk, hm, hfp, hhp, h1, h0, hdst, hM, hLb, hLa, hPa, hPb, hRes⟩ => by
          have hba := fits_eqBit_and hw1 (m0 (pa + 1 + (L₁ / w - (k + 1))) &&& (2 ^ w - 1))
            (m0 (pb + 1 + (L₁ / w - (k + 1))) &&& (2 ^ w - 1)) (fullWordsEq w m0 pa pb (L₁ / w - (k + 1)))
            (and_two_pow_sub_one_lt le_rfl) (and_two_pow_sub_one_lt le_rfl)
          be_ev [WordInv, wordBody, hm, hfp, hhp, h1, h0, hdst, hM, hLb, hLa, hPa, hPb, hRes]
          refine ⟨⟨and_two_pow_sub_one_lt le_rfl, and_two_pow_sub_one_lt le_rfl, hba.1, hba.2.1, hba.2.2.1, hba.2.2.2,
              fm (by omega), fm (by omega), fm (by omega)⟩, ⟨by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega, ?_⟩⟩
          simp only [and_two_pow_sub_one, eqBit_eval, ite_one_zero_and, show L₁ / w - k = L₁ / w - (k + 1) + 1 by omega,
            fullWordsEq_succ, Bool.and_eq_true, decide_eq_true_eq])
        (fun _ _ _ => le_rfl) (L₁ / w)).eq_blk hweq.symm
      have hr_lt : L₁ % w < w := Nat.mod_lt L₁ hw1; have hsh : 1 <<< (L₁ % w) = 2 ^ (L₁ % w) := Nat.one_shiftLeft _
      have hRem4 : D4 (oF + 37) remStore N (fun c => WordInv w fp hp dst pa pb L₁ m0 0 c.data) (execs remStore) (fun _ => Post) 11 (fun _ => hp + tF) :=
        str1 remStore (oF + 37) N (blockAt_eq_off (o' := oF + 37) hRem (by simp [sameSetup, wordLoop, wordBody])) rfl (hsub (by simp [blobEqFin, eqThen]))
          fun _ ⟨_, hm, hfp, hhp, h1, _, hdst, _, hLb, _, hPa, hPb, hRes⟩ => by
            have hua : Fits w (m0 (pa + 1 + L₁ / w) &&& ((1 <<< (L₁ % w)) - 1)) := by rw [hsh]; exact and_two_pow_sub_one_lt hr_lt.le
            have hub : Fits w (m0 (pb + 1 + L₁ / w) &&& ((1 <<< (L₁ % w)) - 1)) := by rw [hsh]; exact and_two_pow_sub_one_lt hr_lt.le
            have hba := fits_eqBit_and hw1 _ _ (fullWordsEq w m0 pa pb (L₁ / w)) hua hub
            be_ev [Post, remStore, hm, hfp, hhp, h1, hdst, hLb, hPa, hPb, hRes, Nat.sub_zero]
            refine ⟨⟨shift_one_lt hr_lt, fits_mono (shift_one_lt hr_lt) (Nat.sub_le _ _), hua, hub, hba.1, hba.2.1, hba.2.2.1, hba.2.2.2⟩,
              ⟨by omega, by omega, by omega⟩, le_rfl, by omega, fun _ _ hne => by simp [hne], ?_⟩
            change _ = _; have hunp_eq : (enc b₁ hb₁ = enc b₂ hb₂) ↔ unpackWords w m0 (pa + 1) L₁ = unpackWords w m0 (pb + 1) L₁ := by
              dsimp only [L₁, L₂] at hLenEq ⊢; conv_lhs => rw [← hunpA, ← hunpB, ← hLenEq]
            simp only [hsh, and_two_pow_sub_one, eqBit_eval, ite_one_zero_and, fullWordsEq, List.all_eq_true, List.mem_range,
              decide_eq_true_eq, hunp_eq, unpackWords_eq_iff hw1]
      have hThen4 := (detBT4_seq3 hSetup4 (by simpa [sameSetup] using hLoop4) (by simpa [sameSetup, wordLoop, wordBody] using hRem4)
        (fun _ _ _ hq => hq) (fun _ _ _ _ hq => hq) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl)).mono'
        (fun _ h => h) (fun _ _ _ h => h.2) le_rfl
      obtain ⟨_, hThen4'⟩ : D4E (oF + 11 + eqElse.length + 2) (eqThen w (oF + 14)) N P1 (fun _ => Post) (10 + ((L₁ / w) * 13 + 1) + 11) (fun _ => hp + tF) :=
        ⟨_, by simpa [eqThen, eqElse, wordBody] using hThen4⟩
      exact ⟨_, (detBT4_ite_true (Pre := P1) (.eq rLa rLb) hIte (smallP_of_maxFields_le (hsub (by simp [blobEqFin])))
        (qfree_of_check rfl) hThen4' (by simp [eqElse, eqThen, sameSetup, wordLoop, wordBody, remStore]; omega)
        (fun _ _ hP => by simp [condHolds, hP.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2, hLenEq]) (fun _ _ hP => hP) (fun _ _ _ => le_rfl)).mono_t (by omega)⟩
    · have htF : tF = 14 := by simp [tF, blobEqExtra, hLenEq]
      have hneq : enc b₁ hb₁ ≠ enc b₂ hb₂ := fun he => hLenEq (congrArg List.length he)
      have hElse4 := str1 (spec := spec) (w := w) (M := M) eqElse (oF + 11 + 1) N (B := fun _ => hp + tF) (Pre := P1) (Q := fun _ => Post) hElse rfl (hsub (by simp [blobEqFin]))
        fun _ ⟨hm, hfp, hhp, _, h0, hdst, _, _, _, _⟩ => by
          be_ev [Post, eqElse, hm, hfp, hhp, h0, hdst]
          exact ⟨by omega, le_rfl, by omega, fun _ _ hne => by simp [hne], by simp [Interface.Repr, hneq]⟩
      exact ⟨_, (detBT4_ite_false (Pre := P1) (.eq rLa rLb) hIte hElse4
        (smallP_of_maxFields_le (hsub (by simp [blobEqFin]))) (qfree_of_check rfl)
        (by simp [eqElse, eqThen, sameSetup, wordLoop, wordBody, remStore]; omega)
        (fun _ _ hP => by simp [condHolds, hP.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2, hLenEq]) (fun _ _ hP => hP) (fun _ _ _ => le_rfl)).mono
          (fun _ h => h) (fun _ _ _ hq => hq) (by rw [htF]; decide) (fun _ _ _ => le_rfl) le_rfl⟩
  obtain ⟨_, hgIte⟩ := hIte4
  have hAll := (detBT4_seq hOpen4 (by simpa [eqOpen] using hgIte) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).eq_blk hseq.symm
  refine ⟨_, hAll.mono (fun _ h => h.2) (fun c hpc hc ⟨_, hPost⟩ => ?_) (by omega)
    (fun _ _ hc => by have hEq := hc.2; simp only [Prod.mk.injEq] at hEq; rw [hEq.2.1]) le_rfl⟩
  have hEq := hc.2; simp only [Prod.mk.injEq] at hEq; obtain ⟨hfpC, hhpC, hmC⟩ := hEq
  exact ⟨hAll.queries hpc hc.2, hfpC ▸ hPost.1, hhpC ▸ hPost.2.1, hhpC ▸ hPost.2.2.1,
    fun a ha hne => (hPost.2.2.2.1 a (hhpC ▸ ha) (hfpC ▸ hne)).trans (congrFun hmC.symm a), hfpC ▸ hPost.2.2.2.2⟩

end LoopAndFinisher

@[expose] def castDomProd {S : Sig} {ta : Ty S} {b₁ b₂ : S.Base} (h : ta = .prod (.base b₁) (.base b₂)) (v : ta.denote) : S.den b₁ × S.den b₂ := by cases h; exact v
@[expose] def uncastDomProd {S : Sig} {ta : Ty S} {b₁ b₂ : S.Base} (h : ta = .prod (.base b₁) (.base b₂)) (xy : S.den b₁ × S.den b₂) : ta.denote := by cases h; exact xy
@[expose] def castCodBool {S : Sig} {tc : Ty S} (h : tc = .bool) (v : tc.denote) : Bool := by cases h; exact v

structure BlobEqSpec {S : Sig} (enc : Enc S) {O : Ops S} (o : O.Op) where
  b₁ : S.Base
  b₂ : S.Base
  hdom : O.dom o = .prod (.base b₁) (.base b₂)
  hcod : O.cod o = .bool
  eval_eq : ∀ (x : S.den b₁) (y : S.den b₂), castCodBool hcod (O.eval o (uncastDomProd hdom (x, y))) = decide (enc b₁ x = enc b₂ y)

@[expose] def BlobEqSpec.extra {S : Sig} {enc : Enc S} {O : Ops S} {o : O.Op} (sp : BlobEqSpec enc o) (w : Nat) (v : (O.dom o).denote) : Nat :=
  let xy := castDomProd sp.hdom v; blobEqExtra w (enc sp.b₁ xy.1).length (enc sp.b₂ xy.2).length

private theorem cast_helpers {S : Sig} {w hb hp dst k : Nat} {enc : Enc S} {mem : Nat → Nat} {ta tc : Ty S}
    {b₁ b₂ : S.Base} (hd : ta = .prod (.base b₁) (.base b₂)) (hc : tc = .bool) :
    (∀ v, uncastDomProd hd (castDomProd hd v) = v) ∧
    (∀ v x, Repr w enc hb hp mem ta v x ↔ Repr w enc hb hp mem (.prod (.base b₁) (.base b₂)) (castDomProd hd v) x) ∧
    (∀ v b, castCodBool hc v = b → ∀ c c', FinPost w enc .bool hb dst k b c c' → FinPost w enc tc hb dst k v c c') := by
  cases hd; cases hc; exact ⟨fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ hv _ _ h => by change _ = _ at hv; subst hv; exact h⟩

theorem gen_blobEq {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros} {enc : Enc S} {Γ : List (Ty S)}
    (o : O.Op) (sp : BlobEqSpec enc o) (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat)
    (Xa : Env Γ → Nat) (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeBlobEq w ga la) (la + 48) (opReq ra) (fun ρ => Xa ρ + sp.extra w (a.eval ρ)) (.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun _ _ _ => by simp only [codeBlobEq, codeUn, List.length_append, hlA, blobEqFin_length],
    fun ρ => tA ρ + sp.extra w (a.eval ρ), fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeBlobEq, codeUn] at hblk
  refine ExprOK.unaryDet (.op o a) a offs dst room oP la 48 tA (fun ρ => sp.extra w (a.eval ρ)) (by omega)
    (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) (fun ρ hb_base {ι} {spec} _ _ => ?_)
  let xy := castDomProd sp.hdom (a.eval ρ); let N := max 1 (max w (max dst (oP + la + 48)))
  obtain ⟨g, hg⟩ := (blobEqFin_detBT4 (spec := spec) (M := M) (enc := enc) xy.1 xy.2 hb_base dst room
    (oP + la) N (by omega) (hlA offs (dst + 1) oP ▸ hblk.right) (by omega) (by omega) (by omega) (by omega)).toDetB
  rw [blobEqFin_length] at hg
  obtain ⟨huc, _, hfc⟩ := cast_helpers (w := w) (hb := hb_base) (hp := 0) (dst := dst) (k := sp.extra w (a.eval ρ)) (enc := enc) (mem := fun _ => 0) sp.hdom sp.hcod
  exact ⟨g, hg.mono' (fun c ⟨⟨_, _, hb0, hw, hbh, hfit, _⟩, _, hR⟩ =>
      ⟨⟨hw, hb0, hbh, hfit⟩, ((cast_helpers (w := w) (hb := hb_base) (hp := rhp c) (dst := dst) (k := 0) (enc := enc) (mem := mm c) sp.hdom sp.hcod).2.1 _ _).mp hR⟩)
    (fun c _ _ ⟨hq, hfin⟩ => ⟨hq, hfc _ _ (by have hev := huc (a.eval ρ); simpa [Expr.eval, xy, hev] using sp.eval_eq xy.1 xy.2) c (g c) hfin⟩) le_rfl⟩

theorem genW_blobEq {N w : Nat} (hN : 15 ≤ N) (hw : w ≤ N) (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeBlobEq w ga la) (la + 48) (opReq ra) La :=
  genW_un hA (fun _ dst oF hd ho => ⟨blobEqFin_length w dst oF,
    (wideSum_of_smallP hN (smallP_of_maxFields_le (blobEqFin_maxFields w dst oF N (by omega) hw (by omega) (by omega)))).le⟩) (by omega)

end Template

section BytesEq

private theorem encode_list8_len {α : Type} [BitCodec α] (h8 : ∀ a : α, (BitCodec.encode a).length = 8) (x : List α) :
    (BitCodec.encode x).length = 9 * x.length + 1 := by
  induction x with | nil => rfl | cons a xs ih => change (true :: (BitCodec.encode a ++ BitCodec.encode xs)).length = _; simp only [List.length_cons, List.length_append, h8 a, ih]; omega
theorem encode_listUInt8_length (x : List UInt8) : (BitCodec.encode x).length = 9 * x.length + 1 :=
  encode_list8_len (fun _ => by simp [BitCodec.encode]) x
theorem encode_listBitVec8_length (x : List (BitVec 8)) : (BitCodec.encode x).length = 9 * x.length + 1 :=
  encode_list8_len (fun _ => by simp [BitCodec.encode]) x
theorem encode_eq_iff_of_lawful {α : Type} [BitCodec α] (hL : LawfulBitCodec α) (x y : α) :
    BitCodec.encode x = BitCodec.encode y ↔ x = y :=
  ⟨fun he => by have h1 := hL x []; have h2 := hL y []; rw [List.append_nil] at h1 h2; rw [he, h2] at h1; exact (Prod.mk.inj (Option.some.inj h1)).1.symm, fun h => h ▸ rfl⟩
theorem beq_eq_decide_encode {α : Type} [BEq α] [LawfulBEq α] [BitCodec α] (hL : LawfulBitCodec α) (x y : α) :
    (x == y) = decide (BitCodec.encode x = BitCodec.encode y) := by
  by_cases h : x = y; · subst h; simp
  · have : BitCodec.encode x ≠ BitCodec.encode y := fun he => h ((encode_eq_iff_of_lawful hL x y).mp he); simp [h, this]
theorem blobEqExtra_nine_len_le (w n₁ n₂ : Nat) : blobEqExtra w (9 * n₁ + 1) (9 * n₂ + 1) ≤ 139 * (min n₁ n₂ / w + 1) := by
  have h1 := blobEqExtra_le_min w (9 * n₁ + 1) (9 * n₂ + 1)
  have hmin : min (9 * n₁ + 1) (9 * n₂ + 1) = 9 * min n₁ n₂ + 1 := by omega
  have hdiv : (9 * min n₁ n₂ + 1) / w ≤ 9 * (min n₁ n₂ / w) + 8 := by
    rcases Nat.eq_zero_or_pos w with rfl | hw; · simp
    · refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hw).mpr ?_)
      have := Nat.div_add_mod (min n₁ n₂) w; have := Nat.mod_lt (min n₁ n₂) hw
      have : (9 * (min n₁ n₂ / w) + 8).succ * w = 9 * (w * (min n₁ n₂ / w)) + 9 * w := by change (9 * (min n₁ n₂ / w) + 8 + 1) * w = _; ring
      omega
  rw [hmin] at h1; omega
theorem blobEqExtra_pbytes_le (w : Nat) (a b : List UInt8) :
    blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length ≤ 139 * (min a.length b.length / w + 1) := by
  rw [encode_listUInt8_length, encode_listUInt8_length]; exact blobEqExtra_nine_len_le w a.length b.length
theorem blobEqExtra_bytes_le (w : Nat) (a b : List (BitVec 8)) :
    blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length ≤ 139 * (min a.length b.length / w + 1) := by
  rw [encode_listBitVec8_length, encode_listBitVec8_length]; exact blobEqExtra_nine_len_le w a.length b.length

end BytesEq

section ExtOverride

variable {S : Sig} {O : Ops S}

@[expose] def withBlobEqE (w : Nat) (enc : Enc S) (E : ExtCode O) (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) : ExtCode O :=
  { E with
    op := fun o ga la => match spec? o with | some _ => codeBlobEq w ga la | none => E.op o ga la
    opLen := fun o la => match spec? o with | some _ => la + 48 | none => E.opLen o la
    opReq := fun o ra => match spec? o with | some _ => opReq ra | none => E.opReq o ra
    opX := fun o v => match spec? o with | some sp => sp.extra w v | none => E.opX o v }

@[simp] theorem withBlobEqE_opX_some (w : Nat) (enc : Enc S) (E : ExtCode O) (spec? : (o : O.Op) → Option (BlobEqSpec enc o))
    {o : O.Op} {sp : BlobEqSpec enc o} (h : spec? o = some sp) (v : (O.dom o).denote) :
    (withBlobEqE w enc E spec?).opX o v = sp.extra w v := by simp [withBlobEqE, h]
@[simp] theorem withBlobEqE_opX_none (w : Nat) (enc : Enc S) (E : ExtCode O) (spec? : (o : O.Op) → Option (BlobEqSpec enc o))
    {o : O.Op} (h : spec? o = none) (v : (O.dom o).denote) :
    (withBlobEqE w enc E spec?).opX o v = E.opX o v := by simp [withBlobEqE, h]

theorem extOK_withBlobEqE {w B : Nat} {M : RAMMacros} {enc : Enc S} (E : ExtCode O)
    (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) (hE : ExtOK w M enc B E) :
    ExtOK w M enc B (withBlobEqE w enc E spec?) where
  findB_ok := hE.findB_ok; anyB_ok := hE.anyB_ok; mapB_ok := hE.mapB_ok; foldrB_ok := hE.foldrB_ok
  op_ok o a ga la ra Xa hA := by
    dsimp only [withBlobEqE]; cases h : spec? o with
    | some sp => exact gen_blobEq o sp a ga la ra Xa hA | none => exact hE.op_ok o a ga la ra Xa hA

end ExtOverride

@[expose] def atomicPureBlobEq? (ℓ : Nat) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → Option (BlobEqSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) o)
  | .pbytesEq m n => some ⟨.pbytes m, .pbytes n, rfl, rfl, beq_eq_decide_encode (lawfulBitCodec_list lawfulBitCodec_uint8)⟩
  | .bytesEq m n => some ⟨.bytes m, .bytes n, rfl, rfl, beq_eq_decide_encode lawfulBitCodec_bytes⟩
  | _ => none

end Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
