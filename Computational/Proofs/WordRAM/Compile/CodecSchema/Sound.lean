/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodecSchema.SerSound  -- proof-setup: allow-public-import Re-exports SerFSOKT, SerFOKT, NSerIT, compileSer_sound for unified CodecBundle
import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Native.BitsRd
import Computational.Proofs.WordRAM.Native.BitsRdAux
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesList
import Computational.Proofs.WordRAM.Native.DesTag

/-!
# Unified Deserializer Soundness & Bidirectional `CodecBundle` (`CodecSchema/Sound`)

**Not trusted.** Strictly layered above `CodecSchema/{Schema,Leaves,SerSound}`, `RamLib/`,
`Native/*`, and `Compile/MacroWord/` — zero upward imports of `Templates/*`, `Touched/*`,
`Session/*`, or `Form1/*`.

Completes the unified bidirectional soundness engine by discharging EVERY deserializer obligation
across all 11 `WireSchema` constructors via ONE structural induction (`ndes_touched` /
`compileDes_sound`), plus tight-slope bounds (`compileDes_sound_noList`), phase-wrapper soundness
(`compileDesPhase_sound`), and the unified bidirectional `CodecBundle` pairing `compileDes_sound`
and `compileSer_sound` with `LawfulBitCodec` and `WireView`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodecSchema.Sound

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp
  Fits wordsFor packBits)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.RamLib.Run (runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp ValFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regLen regSt DesPre DesPost DesOK)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_pc)
open Computational.Proofs.WordRAM.Compile.Codec (DesFPost)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFPreN DesFOKN)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (desRestoreR desRestoreR_safe
  desProdP1 desProdP1_facts desProdP1_safe desProdP2 desProdP2_facts desProdP2_safe desOptArmP
  desOptArmP_facts desSumArmP desSumArmP_facts)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Native.Layout (Frame Lay TagLay fixBits fixBits_length layEnc
  layEncList tagPay LayOK LayOKList TagOK)
open Computational.Proofs.WordRAM.Native.Code (BitsAt rdFix rdNat cpFrameLen rdFix_length
  rdNat_length rdBase_length)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append bitsAt_of_packBits_append)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre RdPost rdNatT)
open Computational.Proofs.WordRAM.Native.BitsWr (fits_one)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_mono)
open Computational.Proofs.WordRAM.Native.DesI (NScratch nscr_ne NDesPre NDesPost NDesI
  bitsAt_frame rdPre_of rdPre_prefix ndesUnit ndesBool ndesNat ndesFix ndesBase)
open Computational.Proofs.WordRAM.Native.DesComb (ndesProd ndesOpt ndesOptAlloc ndesOptTime ndesSum
  ndesSumAlloc ndesSumTime)
open Computational.Proofs.WordRAM.Native.DesList (nlPre nlB1 nlB2 nlPre_facts nlPre_safe
  nlB1_facts nlB1_safe nlB2_facts nlB2_safe encPre layEncList_cons layEncList_split layEncList_head
  nhp nlAlloc nprev nhp_zero nhp_succ nhp_ge nhp_ge_idx nhp_le nprev_bounds tBL loopT_tBL
  layOKList_get nlInvJ nlInv nlInv_step ndesListTime ndesList)
open Computational.Proofs.WordRAM.Native.DesTag (TagLay.depth idx_le_depth tagPay_one tagPay_inl
  tagPay_inr tagOK_one tagOK_inl tagOK_inr idx_inl idx_inr layEnc_tag layOK_tag NTagI ntagOne
  ntagP ntagP_facts ntagConsCode ntagConsAlloc ntagConsTime ntagCons ndesTag)
open Computational.Proofs.WordRAM.Native.Des (rdAll LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesFOKN (div_split div_le_wordsFor bitsAt_norm nwP
  nwP_length NwRegs nwP_facts nwP_safe nwCode nw_desFOKN)
open Computational.Proofs.WordRAM.Native.DesCost (wordsFor_le_self ndes_cost)
open Computational.Proofs.WordRAM.Native.SerI (SerKeepN)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow BlockTouched
  BlockExitsTouched InstrTouchedBelow InstrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Schema (BaseCodec WireSchema TagSchema
  WireView phaseDesPrologue phaseDesPrologue_length compileDesNode compileTagDesNode compileDesCode
  compileDesPhaseCode compileSerBlock compileSerPhaseCode compileDesNode_len compileDesCode_length
  compileDesPhaseCode_length qfree_compileDesCode qfree_compileDesPhaseCode sp_compileDesCode
  sp_compileDesPhaseCode)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Leaves (DetBT DetBT.toDetB
  DetBT.toBlockExitsTouched DetBT.toBlockTouched DetBT.mono DetBT.len_eq detBT_vac detBT_point
  detBT_straight detBT_seq detBT_ite_true detBT_ite_false detBT_loopK detB_with_blockExitsTouched
  blockAt_cons allNoMem instrsTouchedBelow_of_noMem rdFix_detBT rdNat_detBT rdBase_detBT)
open Computational.Proofs.WordRAM.Compile.CodecSchema.SerSound (SerFSOKT SerFOKT SerOKT
  SerPhaseOKT NSerIT compileSer_sound compileSer_serFOKT compileSer_serOKT compileSerPhase_sound
  compileSer_nserIT)

/-! ## §2. Unified Deserializer Soundness (ALL 11 Constructors, `DesFOKNT`, `DesOKT`, `compileDes_sound`) -/

section DesSound

variable {S : Sig}

/-- Touched-aware `QueryGN.DesFOKN` contract (`DesFOKN` + canonical `BlockExitsTouched`, bridging
directly to `Touched.Native.DesFOKNT`). -/
@[expose] def DesFOKNT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (w : Nat) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (p : RAMProgram numRegs) (o len hb : Nat)
    (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop) (t : Ty S) (tD : Nat → Nat)
    (In : List Bool → t.denote → Prop) : Prop :=
  DesFOKN (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD In ∧
  ∀ pre bs v, In bs v → BlockExitsTouched (spec := spec) w M p o len
    (DesFPreN w hb inp off inLen (tD bs.length) pre bs) (fun c => c.data.regs regHp + tD bs.length)

theorem DesFOKNT.blockTouched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {o len hb : Nat}
    {inp off inLen dstR : Fin numRegs} {Keep : Fin numRegs → Prop} {t : Ty S} {tD : Nat → Nat}
    {In : List Bool → t.denote → Prop}
    (h : DesFOKNT (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD In)
    (pre bs : List Bool) (v : t.denote) (hv : In bs v) :
    BlockTouched (spec := spec) w M p o len
      (DesFPreN w hb inp off inLen (tD bs.length) pre bs) (fun c => c.data.regs regHp + tD bs.length) :=
  (h.2 pre bs v hv).toBlockTouched

/-- Touched-aware `Phase.DesOK` contract (`Phase.DesOK` + canonical `BlockExitsTouched`, bridging
directly to `Touched.MacroWord.DesOKT`). -/
@[expose] def DesOKT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (w : Nat) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (p : RAMProgram numRegs) (o len HB tD : Nat)
    (t : Ty S) (In : List Bool → t.denote → Prop) : Prop :=
  DesOK (spec := spec) w M enc p o len HB tD t In ∧
  ∀ bs v, In bs v → BlockExitsTouched (spec := spec) w M p o len
    (DesPre w HB tD bs) (fun c => c.data.regs regHp + tD)

theorem DesOKT.blockTouched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {o len HB tD : Nat}
    {t : Ty S} {In : List Bool → t.denote → Prop}
    (h : DesOKT (spec := spec) w M enc p o len HB tD t In)
    (bs : List Bool) (v : t.denote) (hv : In bs v) :
    BlockTouched (spec := spec) w M p o len
      (DesPre w HB tD bs) (fun c => c.data.regs regHp + tD) :=
  (h.2 bs v hv).toBlockTouched

/-- Touched-aware contract on a native deserializer node `D : NDesI w enc L`: every run touches
only memory addresses `< hp + D.alloc v`. -/
@[expose] def NDesTouched {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {L : Lay t} (D : NDesI w enc L) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote), LayOK enc L v → ValFitsW w enc t v → BlockAt p o (D.code o) →
    ∃ g, DetBT (spec := spec) w M p o D.len (NDesPre w (layEnc enc L v) (D.alloc v)) g
      (NDesPost w enc t v (layEnc enc L v) (D.alloc v)) (D.time v)
      (fun c => c.data.regs regHp + D.alloc v)

/-- Touched-aware contract on a native tag-chain node `T : NTagI w enc TL`. -/
@[expose] def NTagTouched {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {TL : TagLay t} (T : NTagI w enc TL) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote), TagOK enc TL v → ValFitsW w enc t v → BlockAt p o (T.code o) →
    ∃ g, DetBT (spec := spec) w M p o T.len
      (fun c => NDesPre w (tagPay enc TL v) (T.alloc v) c ∧ c.data.regs rD = TL.idx v ∧
        Fits w (TL.idx v)) g
      (NDesPost w enc t v (tagPay enc TL v) (T.alloc v)) (T.time v)
      (fun c => c.data.regs regHp + T.alloc v)

/-! ### 2.1 Standalone Deserializer Combinator `NDesTouched` Proofs -/

section DesCombTouched

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

private theorem leaf_store_touched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {o lr tR n : Nat} {bs : List Bool} {k : Fin numRegs}
    {gR : RAMCfg numRegs → RAMCfg numRegs} {QR : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (hR : DetBT (spec := spec) w M p o lr (NDesPre w bs n) gR QR tR
      (fun c => c.data.regs regHp + n))
    (hS : BlockAt p (o + lr) [.store rR k])
    (hKeepR : ∀ c, NDesPre w bs n c → QR c (gR c) → (gR c).data.regs rR = c.data.regs rR) :
    BlockExitsTouched (spec := spec) w M p o (lr + 1) (NDesPre w bs n)
      (fun c => c.data.regs regHp + n) := by
  have hSt := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.store rR k] (o + lr) hS
    (fun _ => True) (fun c => c.data.regs rR + 1)
    (fun _ _ => by simp [SafeAll, Safe])
    (fun _ _ _ => ⟨by simp [InstrTouchedBelow], trivial⟩)
  exact (detBT_seq hR hSt (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl)
    (fun c _ hpre hq => by rw [hKeepR c hpre hq]; have := hpre.Rhp; omega)).toBlockExitsTouched

private theorem ndesUnit_touched : NDesTouched (ndesUnit (S := S) w enc) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨g, hD⟩ := (ndesUnit (S := S) w enc).ok (spec := spec) M p o v hl hv hc
  have hT := (detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.store rR rZ] o hc
    (NDesPre w (layEnc enc (.unit : Lay .unit) v) 0) (fun c => c.data.regs regHp + 0)
    (fun _ _ => by simp [SafeAll, Safe])
    (fun c _ hpre => ⟨by simp [InstrTouchedBelow]; have := hpre.Rhp; omega, trivial⟩)).toBlockExitsTouched
  exact ⟨g, detB_with_blockExitsTouched hD hT⟩

private theorem ndesBool_touched (hw : 0 < w) : NDesTouched (ndesBool (S := S) w enc hw (rdAll w)) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨g, hD⟩ := (ndesBool (S := S) w enc hw (rdAll w)).ok (spec := spec) M p o v hl hv hc
  obtain ⟨hRd, hSt⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨_, hF⟩ := rdFix_detBT (spec := spec) (w := w) (M := M) (p := p)
    1 (if v then 1 else 0) o hw (by cases v <;> decide) hRd
  have hE : layEnc enc (.bool : Lay .bool) v = [v] := by simp [layEnc]
  have hfb : fixBits 1 (if v then 1 else 0) = [v] := by cases v <;> rfl
  rw [hfb] at hF
  have hF' := hF.mono
    (Pre' := NDesPre w (layEnc enc (.bool : Lay .bool) v) 0)
    (B' := fun c => c.data.regs regHp + 0)
    (fun _ h => rdPre_of (hE ▸ h)) (fun _ _ _ hq => hq)
    (fun _ _ h => by have hs := h.sR; have hr := h.Rhp; rw [hE] at hs; simp only [List.length_singleton] at hs; omega) le_rfl
  have hT := leaf_store_touched hF' hSt fun _ _ hq =>
    hq.2.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨g, detB_with_blockExitsTouched hD hT⟩

private theorem ndesNat_touched : NDesTouched (ndesNat (S := S) w enc (rdAll w)) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨g, hD⟩ := (ndesNat (S := S) w enc (rdAll w)).ok (spec := spec) M p o v hl hv hc
  obtain ⟨hRd, hSt⟩ := blockAt_app hc (rdNat_length o)
  obtain ⟨_, hN⟩ := rdNat_detBT (spec := spec) (w := w) (M := M) (p := p) v o hRd
  have hE : layEnc enc (.nat : Lay .nat) v = BitCodec.encode (v : Nat) := by simp [layEnc]
  have hN' := hN.mono
    (Pre' := NDesPre w (layEnc enc (.nat : Lay .nat) v) 0)
    (B' := fun c => c.data.regs regHp + 0)
    (fun _ h => rdPre_of (hE ▸ h)) (fun _ _ _ hq => hq)
    (fun _ _ h => by have hs := h.sR; have hr := h.Rhp; rw [hE] at hs; omega) le_rfl
  have hT := leaf_store_touched hN' hSt fun _ _ hq =>
    hq.2.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨g, detB_with_blockExitsTouched hD hT⟩

private theorem ndesFix_touched (k : Nat) (hk : k ≤ w) :
    NDesTouched (ndesFix (S := S) w enc k hk (rdAll w)) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨g, hD⟩ := (ndesFix (S := S) w enc k hk (rdAll w)).ok (spec := spec) M p o v hl hv hc
  obtain ⟨hRd, hSt⟩ := blockAt_app hc (rdFix_length k o)
  have hlt : (v : Nat) < 2 ^ k := by simpa [LayOK] using hl
  have hE : layEnc enc (.natFix k : Lay .nat) v = fixBits k v := by simp [layEnc]
  obtain ⟨_, hF⟩ := rdFix_detBT (spec := spec) (w := w) (M := M) (p := p) k v o hk hlt hRd
  have hF' := hF.mono
    (Pre' := NDesPre w (layEnc enc (.natFix k : Lay .nat) v) 0)
    (B' := fun c => c.data.regs regHp + 0)
    (fun _ h => rdPre_of (hE ▸ h)) (fun _ _ _ hq => hq)
    (fun _ _ h => by have hs := h.sR; have hr := h.Rhp; rw [hE, fixBits_length] at hs; omega) le_rfl
  have hT := leaf_store_touched hF' hSt fun _ _ hq =>
    hq.2.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨g, detB_with_blockExitsTouched hD hT⟩

private theorem ndesBase_touched (b : S.Base) (fr : Frame) :
    NDesTouched (ndesBase (S := S) w enc b fr (rdAll w)) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨g, hD⟩ := (ndesBase (S := S) w enc b fr (rdAll w)).ok (spec := spec) M p o v hl hv hc
  obtain ⟨hRd, hSt⟩ := blockAt_app hc (rdBase_length fr o)
  have hok : fr.OK (enc b v) := by simpa [LayOK] using hl
  have hE : layEnc enc (.base b fr) v = enc b v := by simp [layEnc]
  obtain ⟨_, hB⟩ := rdBase_detBT (spec := spec) (w := w) (M := M) (p := p) fr (enc b v) o hok hRd
  have hB' := (hB.len_eq (l' := cpFrameLen fr + 8) (rdBase_length fr o)).mono
    (Pre' := NDesPre w (layEnc enc (.base b fr) v) (1 + wordsFor w (enc b v).length))
    (B' := fun c => c.data.regs regHp + (1 + wordsFor w (enc b v).length))
    (fun _ h =>
      have h' : NDesPre w (enc b v) (1 + wordsFor w (enc b v).length) _ := hE ▸ h
      ⟨rdPre_of h', ⟨lt_trans h'.sR h'.Rhp, fits_mono h'.fitH (by omega)⟩⟩)
    (fun _ _ _ hq => hq)
    (fun _ _ _ => by omega) le_rfl
  have hT := leaf_store_touched hB' hSt fun _ _ hq =>
    hq.2.2.2.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨g, detB_with_blockExitsTouched hD hT⟩

private theorem allNoMem_desProdP2 : allNoMem desProdP2 = true := rfl

private theorem ndesPre_step {n : Nat} {bs : List Bool} {c0 c : RAMCfg numRegs}
    (hw : 0 < w) (h1 : c0.data.regs rONE = 1) (h0 : c0.data.regs rZ = 0) (hwr : c0.data.regs rWR = w)
    (hregs : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c.data.regs i = c0.data.regs i)
    (hbits : BitsAt w c.data.mem (c0.data.regs rC) (c.data.regs rSB) bs)
    (hsR : c0.data.regs rC + (c.data.regs rSB + bs.length) / w < c.data.regs rR)
    (hRhp : c.data.regs rR < c.data.regs regHp)
    (hfitS : Fits w (c0.data.regs rC + c.data.regs rSB + bs.length))
    (hfitH : Fits w (c.data.regs regHp + n + bs.length + 2)) :
    NDesPre w bs n c :=
  have rC' := hregs rC (by decide) (by decide) (by decide)
  ⟨hw, (hregs rONE (by decide) (by decide) (by decide)).trans h1,
   (hregs rZ (by decide) (by decide) (by decide)).trans h0,
   (hregs rWR (by decide) (by decide) (by decide)).trans hwr,
   rC'.symm ▸ hbits, rC'.symm ▸ hsR, hRhp, rC'.symm ▸ hfitS, hfitH⟩

private theorem ndesProd_touched {t u : Ty S} {L1 : Lay t} {L2 : Lay u}
    {A : NDesI w enc L1} {B : NDesI w enc L2} (hAT : NDesTouched A) (hBT : NDesTouched B) :
    NDesTouched (ndesProd A B) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨gAll, hFun⟩ := (ndesProd A B).ok (spec := spec) M p o v hl hv hc
  obtain ⟨hl1, hl2⟩ : LayOK enc L1 v.1 ∧ LayOK enc L2 v.2 := by simpa [LayOK] using hl
  obtain ⟨hP1, hr1⟩ := blockAt_app hc (by rfl : desProdP1.length = 6)
  obtain ⟨hAc, hr2⟩ := blockAt_app hr1 (A.code_length _)
  obtain ⟨hP2, hr3⟩ := blockAt_app hr2 (by rfl : desProdP2.length = 1)
  obtain ⟨hBc, hP3⟩ := blockAt_app hr3 (B.code_length _)
  obtain ⟨gA, hA⟩ := hAT (spec := spec) M p (o + 6) v.1 hl1 hv.1 hAc
  obtain ⟨gB, hB⟩ := hBT (spec := spec) M p (o + 6 + A.len + 1) v.2 hl2 hv.2 hBc
  have hBTch : ∃ g, DetBT (spec := spec) w M p o (ndesProd A B).len
      (NDesPre w (layEnc enc (.prod L1 L2) v) ((ndesProd A B).alloc v)) g
      (fun _ _ => True) ((ndesProd A B).time v)
      (fun c => c.data.regs regHp + (ndesProd A B).alloc v) := by
    refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
    set B₀ := c0.data.regs regHp + (3 + A.alloc v.1 + B.alloc v.2)
    obtain ⟨hw, h1, h0, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre
    obtain ⟨hb1, hb2⟩ := bitsAt_append.mp (by simpa [layEnc] using hbits)
    simp only [layEnc, ndesProd, List.length_append] at hsR hfitS hfitH
    have hdiv1 : (c0.data.regs rSB + (layEnc enc L1 v.1).length) / w ≤
        (c0.data.regs rSB + ((layEnc enc L1 v.1).length + (layEnc enc L2 v.2).length)) / w :=
      Nat.div_le_div_right (by omega)
    have hdiv2 : (c0.data.regs rSB + (layEnc enc L1 v.1).length + (layEnc enc L2 v.2).length) / w =
        (c0.data.regs rSB + ((layEnc enc L1 v.1).length + (layEnc enc L2 v.2).length)) / w := by
      rw [Nat.add_assoc]
    set c1 := execs desProdP1 c0
    obtain ⟨m1, r1R, r1Hp, r1o⟩ := desProdP1_facts c0 h1
    have r1o' : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c1.data.regs i = c0.data.regs i :=
      fun i hi hR hh => r1o i hR (nscr_ne hi).2.1 hh
    have r1SB : c1.data.regs rSB = c0.data.regs rSB := r1o rSB (by decide) (by decide) (by decide)
    have hm1 : ∀ x, x ≠ c0.data.regs rR → x ≠ c0.data.regs regHp + 1 + 1 →
        c1.data.mem x = c0.data.mem x :=
      fun x hx1 hx2 => by rw [m1, Function.update_of_ne hx2, Function.update_of_ne hx1]
    have hpreA : NDesPre w (layEnc enc L1 v.1) (A.alloc v.1) c1 := ndesPre_step hw h1 h0 hwr r1o'
      (by rw [r1SB]; exact bitsAt_frame hw (fun x hx => hm1 x (by omega) (by omega)) hb1)
      (by rw [r1SB, r1R]; omega) (by rw [r1R, r1Hp]; omega)
      (by rw [r1SB]; exact fits_mono hfitS (by omega)) (by rw [r1Hp]; exact fits_mono hfitH (by omega))
    set c2 := gA c1
    obtain ⟨hpc2, ⟨⟨hpA, sbA, _, memA, regsA⟩, _⟩, _⟩ := hA.facts (by rw [execs_pc, hpc]; rfl) hpreA
    rw [r1Hp] at hpA memA; rw [r1R] at memA; rw [r1SB] at sbA
    have r2o : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c2.data.regs i = c0.data.regs i :=
      fun i hi hR hh => (regsA i hi hh).trans (r1o' i hi hR hh)
    have r2R : c2.data.regs rR = c0.data.regs regHp := (regsA rR (by decide) (by decide)).trans r1R
    have c2ONE : c2.data.regs rONE = 1 := (r2o rONE (by decide) (by decide) (by decide)).trans h1
    set c3 := execs desProdP2 c2
    obtain ⟨m3, r3R, r3o⟩ := desProdP2_facts c2
    rw [r2R, c2ONE] at r3R
    have r3o' : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c3.data.regs i = c0.data.regs i :=
      fun i hi hR hh => (r3o i hR).trans (r2o i hi hR hh)
    have r3Hp : c3.data.regs regHp = c0.data.regs regHp + 1 + 1 + 1 + A.alloc v.1 :=
      (r3o regHp (by decide)).trans hpA
    have r3SB : c3.data.regs rSB = c0.data.regs rSB + (layEnc enc L1 v.1).length :=
      (r3o rSB (by decide)).trans sbA
    have hm3 : ∀ x, x < c0.data.regs regHp → x ≠ c0.data.regs rR → c3.data.mem x = c0.data.mem x :=
      fun x hx1 hx2 => by rw [m3, memA x (by omega) (Or.inl (by omega)), hm1 x hx2 (by omega)]
    have hpreB : NDesPre w (layEnc enc L2 v.2) (B.alloc v.2) c3 := ndesPre_step hw h1 h0 hwr r3o'
      (by rw [r3SB]; exact bitsAt_frame hw (fun x hx => hm3 x (by omega) (by omega)) hb2)
      (by rw [r3SB, r3R, hdiv2]; omega) (by rw [r3R, r3Hp]; omega)
      (by rw [r3SB]; exact fits_mono hfitS (by omega)) (by rw [r3Hp]; exact fits_mono hfitH (by omega))
    set c4 := gB c3
    obtain ⟨_, ⟨⟨_, _, _, _, regsB⟩, _⟩, _⟩ := hB.facts (by rw [execs_pc, hpc2]; rfl) hpreB
    have r4R : c4.data.regs rR = c0.data.regs regHp + 1 := (regsB rR (by decide) (by decide)).trans r3R
    have c4ONE : c4.data.regs rONE = 1 :=
      ((regsB rONE (by decide) (by decide)).trans (r3o' rONE (by decide) (by decide) (by decide))).trans h1
    have hD1 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) desProdP1 o hP1
      (fun c => c = c0) (fun _ => B₀)
      (fun _ h => h ▸ desProdP1_safe c0 h1 (fits_mono hfitH (by omega)))
      (fun _ _ h => h ▸ by
        simp +decide [desProdP1, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
          RAMBinOp.eval, h1]
        exact ⟨by omega, by omega⟩)
    have hD2 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) desProdP2 _ hP2
      (fun c => c = c2) (fun _ => B₀)
      (fun _ h => h ▸ desProdP2_safe c2 c2ONE (by rw [r2R]; exact fits_mono hfitH (by omega)))
      (fun _ _ _ => instrsTouchedBelow_of_noMem B₀ desProdP2 allNoMem_desProdP2 _)
    have hD3 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) desRestoreR _ hP3
      (fun c => c = c4) (fun _ => B₀)
      (fun _ h => h ▸ desRestoreR_safe c4 c4ONE (by rw [r4R]; exact fits_mono hfitH (by omega)))
      (fun _ _ h => h ▸ by
        simp +decide [desRestoreR, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
          RAMBinOp.eval, c4ONE, r4R]
        omega)
    have hA' := hA.mono (Pre' := fun c => c = c1) (B' := fun _ => B₀)
      (fun _ h => h ▸ hpreA) (fun _ _ _ hq => hq) (fun _ _ h => by subst h; rw [r1Hp]; omega) le_rfl
    have hB' := hB.mono (Pre' := fun c => c = c3) (B' := fun _ => B₀)
      (fun _ h => h ▸ hpreB) (fun _ _ _ hq => hq) (fun _ _ h => by subst h; rw [r3Hp]; omega) le_rfl
    have h45 := detBT_seq hB' hD3 (fun _ _ h _ => by rw [h]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have h35 := detBT_seq hD2 h45 (fun _ _ h _ => by rw [h]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have h25 := detBT_seq hA' h35 (fun _ _ h _ => by rw [h]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have h15 := detBT_seq hD1 h25 (fun _ _ h _ => by rw [h]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    exact ⟨_, h15.mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ h => h ▸ le_rfl) le_rfl⟩
  exact ⟨gAll, detB_with_blockExitsTouched hFun hBTch.choose_spec.toBlockExitsTouched⟩

private theorem desArm_touched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {tC : Ty S} {vC : tC.denote} {bsC : List Bool} {nC lC tC' lp o B₀ : Nat}
    {Q : RAMCfg numRegs → Prop} {gC : RAMCfg numRegs → RAMCfg numRegs}
    (P : List (RAMInstr numRegs)) (c1 : RAMCfg numRegs)
    (hPl : P.length = lp) (hPb : BlockAt p o P) (hRb : BlockAt p (o + lp + lC) desRestoreR)
    (hC : DetBT (spec := spec) w M p (o + lp) lC (fun c => NDesPre w bsC nC c ∧ Q c) gC
      (NDesPost w enc tC vC bsC nC) tC' (fun c => c.data.regs regHp + nC))
    (hsafeP : SafeAll w P c1) (htchP : InstrsTouchedBelow B₀ P c1)
    (hpreC : NDesPre w bsC nC (execs P c1)) (hQC : Q (execs P c1))
    (hB_C : (execs P c1).data.regs regHp + nC ≤ B₀)
    (hR1 : (execs P c1).data.regs rR + 1 < B₀)
    (hfitR : Fits w ((execs P c1).data.regs rR + 1)) :
    ∃ g, DetBT (spec := spec) w M p o (lp + (lC + 2)) (fun c => c = c1) g
      (fun _ _ => True) (lp + (tC' + 2)) (fun _ => B₀) := by
  set c2 := execs P c1
  have h1C : c2.data.regs rONE = 1 := hpreC.one
  have hP := (detBT_straight (spec := spec) (w := w) (M := M) (p := p) P o hPb
    (fun c => c = c1) (fun _ => B₀)
    (fun _ h => h ▸ hsafeP) (fun _ _ h => h ▸ htchP)).len_eq hPl
  have hC' := hC.mono (Pre' := fun c => c = c2) (B' := fun _ => B₀)
    (fun _ h => h ▸ ⟨hpreC, hQC⟩) (fun _ _ _ hq => hq) (fun _ _ h => h ▸ hB_C) le_rfl
  have hR := detBT_straight (spec := spec) (w := w) (M := M) (p := p) desRestoreR _ hRb
    (fun c => c.data.regs rONE = 1 ∧ c.data.regs rR = c2.data.regs rR) (fun _ => B₀)
    (fun _ ⟨h1, hR'⟩ => desRestoreR_safe _ h1 (hR' ▸ hfitR))
    (fun _ _ ⟨h1, hR'⟩ => by
      simp +decide [desRestoreR, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
        RAMBinOp.eval, h1, hR']
      exact hR1)
  have hCR := detBT_seq hC' hR
    (fun _ _ h hq => by
      subst h
      exact ⟨(hq.2.2.2.2 rONE (by decide) (by decide)).trans h1C, hq.2.2.2.2 rR (by decide) (by decide)⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have hAll := detBT_seq hP hCR (fun _ _ h _ => by rw [h]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have hRL : desRestoreR.length = 2 := rfl
  exact ⟨_, hAll.mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (by rw [hPl, hRL])⟩

private theorem ndesOpt_touched {t : Ty S} {L : Lay t} {A : NDesI w enc L} (hAT : NDesTouched A) :
    NDesTouched (ndesOpt (rdAll w) A) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨gAll, hFun⟩ := (ndesOpt (rdAll w) A).ok (spec := spec) M p o v hl hv hc
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  have hEl : (desOptArmP ++ (A.code (o + 16 + 1 + 5) ++ desRestoreR)).length = 5 + (A.len + 2) := by
    simp [desOptArmP, desRestoreR, A.code_length]; omega
  simp only [hEl, List.length_singleton] at hbr hj hT
  have hBTch : ∃ g, DetBT (spec := spec) w M p o (ndesOpt (rdAll w) A).len
      (NDesPre w (layEnc enc (.opt L) v) ((ndesOpt (rdAll w) A).alloc v)) g
      (fun _ _ => True) ((ndesOpt (rdAll w) A).time v)
      (fun c => c.data.regs regHp + (ndesOpt (rdAll w) A).alloc v) := by
    refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
    have hhw := hpre.wpos
    cases v with
    | none =>
        set B₀ := c0.data.regs regHp + 0
        have hEn : layEnc enc (.opt L) none = [false] := by simp [layEnc]
        obtain ⟨gF, hF⟩ := rdFix_detBT (spec := spec) (w := w) (M := M) (p := p) 1 0 o hhw (by omega) hRd
        have hfb : fixBits 1 0 = [false] := rfl
        rw [hfb] at hF
        have hF0 := hF.mono (Pre' := fun c => c = c0) (B' := fun _ => B₀)
          (fun _ h => h ▸ rdPre_of (hEn ▸ hpre))
          (fun _ _ _ hq => hq)
          (fun _ _ h => by
            have hs := hpre.sR; have hr := hpre.Rhp
            rw [hEn, List.length_singleton] at hs
            rw [h]; unfold B₀; omega) le_rfl
        set c1 := gF c0
        obtain ⟨_, ⟨⟨hN, _, _, hRg⟩, _⟩, _⟩ := hF0.facts hpc rfl
        have hZ1 : c1.data.regs rZ = 0 :=
          (hRg rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.zero
        have hR1 : c1.data.regs rR = c0.data.regs rR :=
          hRg rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hSt := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.store rR rZ] _ hT
          (fun c => c = goto c1 (o + 16 + (5 + (A.len + 2)) + 2)) (fun _ => B₀)
          (fun _ _ => by simp [SafeAll, Safe])
          (fun _ _ h => h ▸ ⟨by simp [InstrTouchedBelow, hR1]; have := hpre.Rhp; omega, trivial⟩)
        have hIte := detBT_ite_true (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hSt
          (fun _ _ h => by subst h; simp [condHolds, c1, hN, hZ1])
          (fun _ _ h => by rw [h]) (fun _ _ _ => le_rfl)
        have hAll := detBT_seq hF0 hIte (fun _ _ h _ => by rw [h]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        exact ⟨_, hAll.mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ h => h ▸ le_rfl) le_rfl⟩
    | some a =>
        set B₀ := c0.data.regs regHp + (2 + A.alloc a)
        have hla : LayOK enc L a := by simpa [LayOK] using hl
        obtain ⟨hPb, hr1⟩ := blockAt_app hE (by rfl : desOptArmP.length = 5)
        obtain ⟨hAc, hRb⟩ := blockAt_app hr1 (A.code_length _)
        obtain ⟨gA, hA⟩ := hAT (spec := spec) M p (o + 16 + 1 + 5) a hla hv hAc
        obtain ⟨gF, hF⟩ := rdFix_detBT (spec := spec) (w := w) (M := M) (p := p) 1 1 o hhw (by omega) hRd
        have hfb : fixBits 1 1 = [true] := rfl
        rw [hfb] at hF
        have hEs : layEnc enc (.opt L) (some a) = [true] ++ layEnc enc L a := by simp [layEnc]
        have hpre' : NDesPre w ([true] ++ layEnc enc L a) (2 + A.alloc a) c0 := by
          rw [← hEs]; exact hpre
        have hF0 := hF.mono (Pre' := fun c => c = c0) (B' := fun _ => B₀)
          (fun _ h => h ▸ rdPre_prefix hpre') (fun _ _ _ hq => hq)
          (fun _ _ h => by
            have hs := hpre'.sR; have hr := hpre'.Rhp
            have hdiv : (c0.data.regs rSB + 1) / w ≤ (c0.data.regs rSB + (1 + (layEnc enc L a).length)) / w :=
              Nat.div_le_div_right (by omega)
            simp only [List.length_append, List.length_singleton] at hs
            rw [h]; unfold B₀; omega) le_rfl
        set c1 := gF c0
        obtain ⟨_, ⟨⟨hN, hSB1, hM1, hRg⟩, _⟩, _⟩ := hF0.facts hpc rfl
        change c1.data.mem = c0.data.mem at hM1
        have r1o : ∀ i, ¬ NScratch i → c1.data.regs i = c0.data.regs i := fun i hi => by
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi; exact hRg i h1 h2 h3 h4 h5 h6
        have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
        have h1ONE : c1.data.regs rONE = 1 := (r1o rONE (by decide)).trans hpre.one
        have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
        have r1Hp : c1.data.regs regHp = c0.data.regs regHp := r1o regHp (by decide)
        obtain ⟨mP, rPR, rPHp, rPo⟩ := desOptArmP_facts (goto c1 (o + 16 + 1)) h1ONE
        simp only [goto_data, hM1, r1R, r1Hp] at mP rPR rPHp rPo
        have hRhp := hpre'.Rhp; have hfitH := hpre'.fitH; have hfitS := hpre'.fitS; have hsR := hpre'.sR
        simp only [List.length_append, List.length_singleton] at hsR hfitS hfitH
        have hdiv2 : (c0.data.regs rSB + 1 + (layEnc enc L a).length) / w =
            (c0.data.regs rSB + (1 + (layEnc enc L a).length)) / w := by rw [Nat.add_assoc]
        have hsafeP : SafeAll w desOptArmP (goto c1 (o + 16 + 1)) := by
          simp +decide [desOptArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1ONE, r1Hp]
          exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩
        have htchP : InstrsTouchedBelow B₀ desOptArmP (goto c1 (o + 16 + 1)) := by
          simp +decide [desOptArmP, goto, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, h1ONE, r1R, r1Hp]
          exact ⟨by unfold B₀; omega, by unfold B₀; omega⟩
        have hpreA : NDesPre w (layEnc enc L a) (A.alloc a) (execs desOptArmP (goto c1 (o + 16 + 1))) :=
          ndesPre_step hhw hpre.one hpre.zero hpre.wr
            (fun i hi hR' hh => by rw [rPo i hR' (nscr_ne hi).2.1 hh]; exact r1o i hi)
            (by
              rw [rPo rSB (by decide) (by decide) (by decide), hSB1, List.length_singleton]
              exact bitsAt_frame hhw (fun x hx => by
                rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
                (bitsAt_append.mp hpre'.bits).2)
            (by rw [rPo rSB (by decide) (by decide) (by decide), hSB1, rPR, List.length_singleton, hdiv2]; omega)
            (by rw [rPR, rPHp]; omega)
            (by rw [rPo rSB (by decide) (by decide) (by decide), hSB1, List.length_singleton]
                exact fits_mono hfitS (by omega))
            (by rw [rPHp]; exact fits_mono hfitH (by omega))
        have hA' : DetBT (spec := spec) w M p (o + 16 + 1 + 5) A.len
            (fun c => NDesPre w (layEnc enc L a) (A.alloc a) c ∧ True) gA
            (NDesPost w enc t a (layEnc enc L a) (A.alloc a)) (A.time a)
            (fun c => c.data.regs regHp + A.alloc a) :=
          hA.mono (fun _ h => h.1) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl
        obtain ⟨_, hArm⟩ := desArm_touched desOptArmP (goto c1 (o + 16 + 1))
          rfl hPb hRb hA' hsafeP htchP hpreA trivial
          (by rw [rPHp]; unfold B₀; omega)
          (by rw [rPR]; unfold B₀; omega)
          (by rw [rPR]; exact fits_mono hfitH (by omega))
        have hIte := detBT_ite_false (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hArm
          (fun _ _ h => by subst h; simp [condHolds, c1, hN, h1Z])
          (fun _ _ h => by rw [h]) (fun _ _ _ => le_rfl)
        have hAll := detBT_seq hF0 hIte (fun _ _ h _ => by rw [h]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        exact ⟨_, hAll.mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ h => h ▸ le_rfl) le_rfl⟩
  exact ⟨gAll, detB_with_blockExitsTouched hFun hBTch.choose_spec.toBlockExitsTouched⟩

private theorem ndesSum_touched {t u : Ty S} {L1 : Lay t} {L2 : Lay u}
    {A : NDesI w enc L1} {B : NDesI w enc L2} (hAT : NDesTouched A) (hBT : NDesTouched B) :
    NDesTouched (ndesSum (rdAll w) A B) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨gAll, hFun⟩ := (ndesSum (rdAll w) A B).ok (spec := spec) M p o v hl hv hc
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  have hEl : (desSumArmP rONE ++ (B.code (o + 16 + 1 + 7) ++ desRestoreR)).length = 7 + (B.len + 2) := by
    simp [desSumArmP, desRestoreR, B.code_length]; omega
  have hTl : (desSumArmP rZ ++ (A.code (o + 16 + (7 + (B.len + 2)) + 2 + 7) ++ desRestoreR)).length =
      7 + (A.len + 2) := by simp [desSumArmP, desRestoreR, A.code_length]; omega
  simp only [hEl, hTl] at hbr hj hT
  have hBTch : ∃ g, DetBT (spec := spec) w M p o (ndesSum (rdAll w) A B).len
      (NDesPre w (layEnc enc (.sum L1 L2) v) ((ndesSum (rdAll w) A B).alloc v)) g
      (fun _ _ => True) ((ndesSum (rdAll w) A B).time v)
      (fun c => c.data.regs regHp + (ndesSum (rdAll w) A B).alloc v) := by
    have mkArm : ∀ {tc : Ty S} {Lc : Lay tc} (C : NDesI w enc Lc) (armO : Nat) (tag : Bool)
        (val : tc.denote) (hCT : NDesTouched C) (hlc : LayOK enc Lc val) (hvc : ValFitsW w enc tc val)
        (hArmB : BlockAt p armO (desSumArmP (if tag then rONE else rZ) ++ (C.code (armO + 7) ++ desRestoreR)))
        (hEnc : layEnc enc (.sum L1 L2) v = [tag] ++ layEnc enc Lc val)
        (hAl : ndesSumAlloc A B v = 3 + C.alloc val)
        (hTm : ndesSumTime A B v = (16 * 1 + 8) + ((7 + (C.time val + 2)) + 2))
        (hIteWrap : ∀ (c0 c1 : RAMCfg numRegs) (gArm : RAMCfg numRegs → RAMCfg numRegs),
          c1.data.regs rN = (if tag then 1 else 0) → c1.data.regs rZ = 0 →
          DetBT (spec := spec) w M p armO (7 + (C.len + 2)) (fun c => c = goto c1 armO) gArm
            (fun _ _ => True) (7 + (C.time val + 2)) (fun _ => c0.data.regs regHp + (3 + C.alloc val)) →
          ∃ gI, DetBT (spec := spec) w M p (o + 16) ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2)))
            (fun c => c = c1) gI (fun _ _ => True) ((7 + (C.time val + 2)) + 2)
            (fun _ => c0.data.regs regHp + (3 + C.alloc val))),
        ∃ g, DetBT (spec := spec) w M p o (16 + ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2))))
          (NDesPre w (layEnc enc (.sum L1 L2) v) (ndesSumAlloc A B v)) g
          (fun _ _ => True) (ndesSumTime A B v)
          (fun c => c.data.regs regHp + ndesSumAlloc A B v) := by
      intro tc Lc C armO tag val hCT hlc hvc hArmB hEnc hAl hTm hIteWrap
      let reg := if tag then rONE else rZ
      have hreg : reg = rZ ∨ reg = rONE := by cases tag <;> simp [reg]
      obtain ⟨hPb, hr1⟩ := blockAt_app hArmB (by rfl : (desSumArmP reg).length = 7)
      obtain ⟨hCc, hRb⟩ := blockAt_app hr1 (C.code_length _)
      obtain ⟨gC, hC⟩ := hCT (spec := spec) M p (armO + 7) val hlc hvc hCc
      refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
      set B₀ := c0.data.regs regHp + (3 + C.alloc val)
      have hpre' : NDesPre w ([tag] ++ layEnc enc Lc val) (3 + C.alloc val) c0 := by
        rw [hEnc, hAl] at hpre; exact hpre
      have hhw := hpre'.wpos
      obtain ⟨gF, hF⟩ := rdFix_detBT (spec := spec) (w := w) (M := M) (p := p)
        1 (if tag then 1 else 0) o hhw (by cases tag <;> decide) hRd
      have hfb : fixBits 1 (if tag then 1 else 0) = [tag] := by cases tag <;> rfl
      rw [hfb] at hF
      have hRhp := hpre'.Rhp; have hfitH := hpre'.fitH; have hfitS := hpre'.fitS; have hsR := hpre'.sR
      simp only [List.length_append, List.length_singleton] at hsR hfitS hfitH
      have hdiv2 : (c0.data.regs rSB + 1 + (layEnc enc Lc val).length) / w =
          (c0.data.regs rSB + (1 + (layEnc enc Lc val).length)) / w := by rw [Nat.add_assoc]
      have hF0 := hF.mono (Pre' := fun c => c = c0) (B' := fun _ => B₀)
        (fun _ h => h ▸ rdPre_prefix hpre') (fun _ _ _ hq => hq)
        (fun _ _ h => by
          have hdiv : (c0.data.regs rSB + 1) / w ≤ (c0.data.regs rSB + (1 + (layEnc enc Lc val).length)) / w :=
            Nat.div_le_div_right (by omega)
          rw [h]; unfold B₀; omega) le_rfl
      set c1 := gF c0
      obtain ⟨_, ⟨⟨hN, hSB1, hM1, hRg⟩, _⟩, _⟩ := hF0.facts hpc rfl
      change c1.data.mem = c0.data.mem at hM1
      have r1o : ∀ i, ¬ NScratch i → c1.data.regs i = c0.data.regs i := fun i hi => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi; exact hRg i h1 h2 h3 h4 h5 h6
      have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre'.zero
      have h1ONE : c1.data.regs rONE = 1 := (r1o rONE (by decide)).trans hpre'.one
      have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
      have r1Hp : c1.data.regs regHp = c0.data.regs regHp := r1o regHp (by decide)
      obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts reg hreg (goto c1 armO) h1ONE
      simp only [goto_data, hM1, r1R, r1Hp] at mP rPR rPHp rPo
      have hsafeP : SafeAll w (desSumArmP reg) (goto c1 armO) := by
        cases tag <;>
        · simp +decide [reg, desSumArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1ONE, r1Hp]
          exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩
      have htchP : InstrsTouchedBelow B₀ (desSumArmP reg) (goto c1 armO) := by
        cases tag <;>
        · simp +decide [reg, desSumArmP, goto, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, h1ONE, r1R, r1Hp]
          exact ⟨by omega, by omega, by omega⟩
      have hpreC : NDesPre w (layEnc enc Lc val) (C.alloc val) (execs (desSumArmP reg) (goto c1 armO)) :=
        ndesPre_step hhw hpre'.one hpre'.zero hpre'.wr
          (fun i hi hR' hh => by rw [rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh]; exact r1o i hi)
          (by
            rw [rPo rSB (by decide) (by decide) (by decide) (by decide), hSB1, List.length_singleton]
            exact bitsAt_frame hhw (fun x hx => by
              rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)])
              (bitsAt_append.mp hpre'.bits).2)
          (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide), hSB1, rPR, List.length_singleton, hdiv2]; omega)
          (by rw [rPR, rPHp]; omega)
          (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide), hSB1, List.length_singleton]
              exact fits_mono hfitS (by omega))
          (by rw [rPHp]; exact fits_mono hfitH (by omega))
      have hC' : DetBT (spec := spec) w M p (armO + 7) C.len
          (fun c => NDesPre w (layEnc enc Lc val) (C.alloc val) c ∧ True) gC
          (NDesPost w enc tc val (layEnc enc Lc val) (C.alloc val)) (C.time val)
          (fun c => c.data.regs regHp + C.alloc val) :=
        hC.mono (fun _ h => h.1) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl
      obtain ⟨gArm, hArm⟩ := desArm_touched (desSumArmP reg) (goto c1 armO)
        rfl hPb hRb hC' hsafeP htchP hpreC trivial (by rw [rPHp]; omega) (by rw [rPR]; omega)
        (by rw [rPR]; exact fits_mono hfitH (by omega))
      obtain ⟨_, hIte⟩ := hIteWrap c0 c1 gArm hN h1Z hArm
      have hAll := detBT_seq hF0 hIte (fun _ _ h _ => by rw [h]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      exact ⟨_, hAll.mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ h => by subst h; rw [hAl])
        (by rw [hTm])⟩
    cases v with
    | inl a =>
        exact mkArm A _ false a hAT (by simpa [LayOK] using hl) hv hT (by simp [layEnc]) rfl rfl
          (fun c0 c1 gArm r1N h1Z hArm => ⟨_, (detBT_ite_true (.eq rN rZ) (Pre := fun c => c = c1)
            hbr hj hArm (fun _ _ h => by subst h; simp [condHolds, r1N, h1Z])
            (fun _ _ h => by rw [h]) (fun _ _ _ => le_rfl)).mono (fun _ h => h)
            (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl⟩)
    | inr b =>
        exact mkArm B _ true b hBT (by simpa [LayOK] using hl) hv hE (by simp [layEnc]) rfl rfl
          (fun c0 c1 gArm r1N h1Z hArm => ⟨_, (detBT_ite_false (.eq rN rZ) (Pre := fun c => c = c1)
            hbr hj hArm (fun _ _ h => by subst h; simp [condHolds, r1N, h1Z])
            (fun _ _ h => by rw [h]) (fun _ _ _ => le_rfl)).mono (fun _ h => h)
            (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl⟩)
  exact ⟨gAll, detB_with_blockExitsTouched hFun hBTch.choose_spec.toBlockExitsTouched⟩

private theorem ndesList_touched {t : Ty S} {L : Lay t} {A : NDesI w enc L} (hAT : NDesTouched A) :
    NDesTouched (ndesList (rdAll w) A) := by
  intro ι spec _ _ M p o l hl hv hc
  obtain ⟨gAll, hFun⟩ := (ndesList (rdAll w) A).ok (spec := spec) M p o l hl hv hc
  have hLenc : layEnc enc (.list L) l = layEncList enc L l := by simp [layEnc]
  have hLok : LayOKList enc L l := by simpa [LayOK] using hl
  obtain ⟨hP, hR1⟩ := blockAt_app hc (by rfl : nlPre.length = 9)
  obtain ⟨hRd0, hR2⟩ := blockAt_app hR1 (rdFix_length 1 _)
  obtain ⟨hbrB, hR3⟩ := blockAt_cons hR2
  obtain ⟨hB1, hR4⟩ := blockAt_app hR3 (by rfl : nlB1.length = 15)
  obtain ⟨hAc, hR5⟩ := blockAt_app hR4 (A.code_length _)
  obtain ⟨hB2, hR6⟩ := blockAt_app hR5 (by rfl : nlB2.length = 3)
  obtain ⟨hRd, hR7⟩ := blockAt_app hR6 (rdFix_length 1 _)
  obtain ⟨hJB, hE⟩ := blockAt_cons hR7
  have hbr : p[o + 9 + 16]? = some (.branch (.eq rN rZ)
      (o + 9 + 16 + (15 + (A.len + (3 + 16))) + 2)) := by
    have := hbrB 0 (by simp); simpa using this
  have hj : p[o + 9 + 16 + 1 + (15 + (A.len + (3 + 16)))]? = some (.jump (o + 9 + 16)) := by
    have := hJB 0 (by simp)
    rw [show o + 9 + 16 + 1 + 15 + A.len + 3 + 16 =
      o + 9 + 16 + 1 + (15 + (A.len + (3 + 16))) by omega] at this
    simpa using this
  have hE' : BlockAt p (o + 9 + 16 + (15 + (A.len + (3 + 16)) + 2)) nlB2 := by
    rw [show o + 9 + 16 + 1 + 15 + A.len + 3 + 16 + 1 =
      o + 9 + 16 + (15 + (A.len + (3 + 16)) + 2) by omega] at hE; exact hE
  have hBTch : ∃ g, DetBT (spec := spec) w M p o (ndesList (rdAll w) A).len
      (NDesPre w (layEnc enc (.list L) l) (nlAlloc A l)) g
      (fun _ _ => True) (ndesListTime A l) (fun c => c.data.regs regHp + nlAlloc A l) := by
    refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
    rw [hLenc] at hpre
    obtain ⟨hw, h1, hz, hwr, hbitsL, hsR, hDH, hfitS, hfitH⟩ := hpre
    set H := c0.data.regs regHp
    set D := c0.data.regs rR
    set S0 := c0.data.regs rSB
    set B₀ := H + nlAlloc A l
    have hbs1 : 1 ≤ (layEncList enc L l).length := by
      rw [layEncList_head (enc := enc) (L := L) l]; simp
    have hpreT : InstrsTouchedBelow B₀ nlPre c0 := by
      simp +decide [nlPre, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, h1]
      repeat' apply And.intro
      all_goals (unfold B₀ nlAlloc; omega)
    have hD0 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) nlPre o hP
      (fun c => c = c0) (fun _ => B₀)
      (fun _ h => h ▸ nlPre_safe c0 h1 (fits_mono hfitH (by unfold B₀ nlAlloc H; omega)))
      (fun _ _ h => h ▸ hpreT)
    set cP := execs nlPre c0
    obtain ⟨mP, rPR, rPHp, rPo⟩ := nlPre_facts c0 h1 hz
    have mPlow : ∀ x, x < D → cP.data.mem x = c0.data.mem x := fun x hx => by
      rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have rPx : ∀ i, ¬ NScratch i → i ≠ regHp → i ≠ rR → cP.data.regs i = c0.data.regs i :=
      fun i hi hh hR' => by obtain ⟨hX, hT, _, _, hN, _⟩ := nscr_ne hi; exact rPo i hR' hX hT hN hh
    have hb0 := hbitsL
    rw [layEncList_head (enc := enc) (L := L) l] at hb0
    obtain ⟨hbF0, _⟩ := (bitsAt_append (xs := [!l.isEmpty]) (ys := _)).mp hb0
    have hrd0 : RdPre w [!l.isEmpty] cP := by
      refine ⟨hw, by rw [rPx rONE (by decide) (by decide) (by decide)]; exact h1,
        by rw [rPx rZ (by decide) (by decide) (by decide)]; exact hz,
        by rw [rPx rWR (by decide) (by decide) (by decide)]; exact hwr, ?_, ?_⟩
      · rw [rPx rC (by decide) (by decide) (by decide),
          rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]
        refine bitsAt_frame hw (fun x hx => mPlow x ?_) hbF0
        simp only [List.length_singleton] at hx
        have : (c0.data.regs rSB + 1) / w ≤ (S0 + (layEncList enc L l).length) / w :=
          Nat.div_le_div_right (by dsimp only [S0]; omega)
        dsimp only [D] at hsR ⊢; omega
      · rw [rPx rC (by decide) (by decide) (by decide),
          rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact fits_mono hfitS (by simp only [List.length_singleton]; omega)
    set b0 := !l.isEmpty
    obtain ⟨gF0, hF0raw⟩ := rdFix_detBT (spec := spec) (w := w) (M := M) (p := p)
      1 (if b0 then 1 else 0) (o + 9) hw (by cases b0 <;> decide) hRd0
    have hfb0 : fixBits 1 (if b0 then 1 else 0) = [b0] := by cases b0 <;> rfl
    rw [hfb0] at hF0raw
    have hDF0 := hF0raw.mono (Pre' := fun c => c = cP) (B' := fun _ => B₀)
      (fun _ h => h ▸ hrd0) (fun _ _ _ hq => hq)
      (fun _ _ h => by
        rw [h, rPx rC (by decide) (by decide) (by decide),
          rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]
        have : (c0.data.regs rSB + 1) / w ≤ (S0 + (layEncList enc L l).length) / w :=
          Nat.div_le_div_right (by dsimp only [S0]; omega)
        unfold B₀ nlAlloc H; dsimp only [D] at hsR hDH; omega) le_rfl
    set c1 := gF0 cP
    obtain ⟨_, ⟨⟨rFN, rFSB, mF, rFraw⟩, _⟩, _⟩ := hDF0.facts (by rw [execs_pc, hpc]; rfl) rfl
    have rFo : ∀ i, ¬ NScratch i → c1.data.regs i = cP.data.regs i := fun i hi => by
      obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := nscr_ne hi; exact rFraw i h1' h2' h3' h4' h5' h6'
    have hInv0 : nlInv A l H D S0 c0.data.regs c0.data.mem l.length c1 := by
      refine ⟨le_rfl, ?_⟩; rw [Nat.sub_self]
      refine ⟨Nat.zero_le _, ?_, ?_, ?_, ?_, fun i hi hh hR' => ?_, ?_, ?_, ?_, ?_,
        fun h => absurd h (Nat.lt_irrefl 0), fun i hi => absurd hi (by omega),
        fun i _ hi => absurd hi (by omega), fun a ha hout => ?_⟩
      · rw [rFN]; cases l <;> rfl
      · rw [rFo rR (by decide), rPR]
      · rw [rFo regHp (by decide), rPHp, nhp_zero]
      · rw [rFSB, rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [encPre]; rfl
      · rw [rFo i hi, rPx i hi hh hR']
      · rw [mF, mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]
      · rw [mF, mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · rw [mF, mP, Function.update_of_ne (by omega), Function.update_self]
      · rw [mF, mP, Function.update_self]; rfl
      · rw [nhp_zero] at hout
        rw [mF, mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne ha]
    have hBody : ∀ k, ∃ gB, DetBT (spec := spec) w M p (o + 9 + 16 + 1) (15 + (A.len + (3 + 16)))
        (nlInv A l H D S0 c0.data.regs c0.data.mem (k + 1)) gB
        (fun _ c' => nlInv A l H D S0 c0.data.regs c0.data.mem k c') (tBL A.time l k) (fun _ => B₀) := by
      intro k
      by_cases hk : k + 1 ≤ l.length
      swap
      · exact ⟨id, (detBT_vac _ _ _ id (fun _ _ => False) (fun _ => B₀)).mono (fun _ h => hk h.1)
          (fun _ _ h _ => (hk h.1).elim) (fun _ _ _ => le_rfl) le_rfl⟩
      refine detBT_point _ _ _ (fun c hpcC hinv => ?_)
      set j := l.length - (k + 1)
      have hj' : j < l.length := by omega
      have hinvJ : nlInvJ A l H D S0 c0.data.regs c0.data.mem j c := hinv.2
      have hinvJ' := hinvJ
      obtain ⟨_, _, rRc, hpc_, sbc, regc, _, mH, _, mP', _, _, _, memc⟩ := hinvJ
      have cONE : c.data.regs rONE = 1 := (regc rONE (by decide) (by decide) (by decide)).trans h1
      have hsucc := nhp_succ A l H j hj'
      have hge := nhp_ge A l H j
      have hle := nhp_le A l H (j + 1)
      have hgei := nhp_ge_idx A l H j (by omega)
      have hpb := nprev_bounds A l H j (by omega)
      have hPne : c.data.mem (c.data.regs rR + 1 + 1 + 1) ≠ c.data.regs rR := by rw [rRc, mP']; omega
      have hB1T : InstrsTouchedBelow B₀ nlB1 c := by
        simp +decide [nlB1, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
          Function.update_of_ne, cONE, rRc, hpc_, mP', mH, show H ≠ H + 1 + 1 + 1 by omega,
          show H ≠ nprev A l H j by omega]
        repeat' apply And.intro
        all_goals (unfold B₀; omega)
      have hB1D := detBT_straight (spec := spec) (w := w) (M := M) (p := p) nlB1 _ hB1
        (fun x => x = c) (fun _ => B₀)
        (fun _ h => h ▸ nlB1_safe c cONE hPne (by rw [hpc_]; exact fits_mono hfitH (by omega))
          (by rw [rRc, hpc_]; omega) (by rw [rRc, mH, hpc_]; omega))
        (fun _ _ h => h ▸ hB1T)
      set cA0 := execs nlB1 c
      obtain ⟨m1, r1R, r1Hp, r1o⟩ := nlB1_facts c cONE hPne
      rw [rRc, mP', mH, hpc_] at m1; rw [hpc_] at r1R r1Hp
      have hSplit := layEncList_split (enc := enc) (L := L) l j
      have hDrop : layEncList enc L (l.drop j) =
          true :: (layEnc enc L l[j] ++ layEncList enc L (l.drop (j + 1))) := by
        rw [List.drop_eq_getElem_cons hj', layEncList_cons]
      have hFull : layEncList enc L l =
          (encPre enc L (l.take j) ++ [true]) ++ (layEnc enc L l[j] ++ layEncList enc L (l.drop (j + 1))) := by
        rw [hSplit, hDrop]; simp [List.append_assoc]
      have hlenFull := congrArg List.length hFull
      simp only [List.length_append, List.length_singleton] at hlenFull
      have hTailBits : BitsAt w c0.data.mem (c0.data.regs rC) (S0 + (encPre enc L (l.take j)).length + 1)
          (layEnc enc L l[j] ++ layEncList enc L (l.drop (j + 1))) := by
        have hba := hbitsL; rw [hFull] at hba
        have h2 := (bitsAt_append.mp hba).2
        simpa [List.length_append, Nat.add_assoc] using h2
      have hm1Low : ∀ x, x < D → cA0.data.mem x = c0.data.mem x := fun x hx => by
        rw [m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), memc x (by omega) (Or.inl (by omega))]
      have hpreA : NDesPre w (layEnc enc L l[j]) (A.alloc l[j]) cA0 := by
        refine ndesPre_step hw h1 hz hwr
          (fun i hi hR' hh => by obtain ⟨_, hT', _, _, hN', _⟩ := nscr_ne hi; rw [r1o i hR' hT' hN' hh, regc i hi hh hR'])
          ?_ ?_ (by rw [r1R, r1Hp]; omega) ?_ (by rw [r1Hp]; exact fits_mono hfitH (by omega))
        · rw [r1o rSB (by decide) (by decide) (by decide) (by decide), sbc]
          exact bitsAt_frame hw (fun x hx => hm1Low x (by
            have : (S0 + (encPre enc L (l.take j)).length + 1 + (layEnc enc L l[j]).length) / w ≤
              (S0 + (layEncList enc L l).length) / w := Nat.div_le_div_right (by omega)
            omega)) (bitsAt_append.mp hTailBits).1
        · rw [r1o rSB (by decide) (by decide) (by decide) (by decide), sbc, r1R]
          have : (S0 + (encPre enc L (l.take j)).length + 1 + (layEnc enc L l[j]).length) / w ≤
            (S0 + (layEncList enc L l).length) / w := Nat.div_le_div_right (by omega)
          omega
        · rw [r1o rSB (by decide) (by decide) (by decide) (by decide), sbc]
          exact fits_mono hfitS (by omega)
      obtain ⟨gA, hAD⟩ := hAT (spec := spec) M p (o + 9 + 16 + 1 + 15) l[j] (layOKList_get hLok j hj')
        (hv.2 l[j] (List.getElem_mem hj')) hAc
      have hAD' := hAD.mono (Pre' := fun x => x = cA0) (B' := fun _ => B₀)
        (fun _ h => h ▸ hpreA) (fun _ _ _ hq => hq)
        (fun _ _ h => by subst h; rw [r1Hp]; unfold B₀; omega) le_rfl
      set cA1 := gA cA0
      obtain ⟨_, ⟨hpostA, _⟩, _⟩ := hAD'.facts (by rw [execs_pc, hpcC]; rfl) rfl
      have hA1R : cA1.data.regs rR = nhp A l H j := (hpostA.2.2.2.2 rR (by decide) (by decide)).trans r1R
      have hA1ONE : cA1.data.regs rONE = 1 :=
        ((hpostA.2.2.2.2 rONE (by decide) (by decide)).trans
          (r1o rONE (by decide) (by decide) (by decide) (by decide))).trans cONE
      have hB2D := detBT_straight (spec := spec) (w := w) (M := M) (p := p) nlB2 _ hB2
        (fun x => x = cA1) (fun _ => B₀)
        (fun _ h => h ▸ nlB2_safe cA1 hA1ONE (by rw [hA1R]; exact fits_mono hfitH (by omega)))
        (fun _ _ h => h ▸ by
          simp +decide [nlB2, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
            hA1ONE, hA1R]
          unfold B₀; omega)
      set cB2 := execs nlB2 cA1
      obtain ⟨mB2, _, rB2o⟩ := nlB2_facts cA1 hA1ONE
      set bN := !(l.drop (j + 1)).isEmpty
      have hnextEq : (if j + 1 = l.length then 0 else 1) = if bN then 1 else 0 := by
        show (if j + 1 = l.length then 0 else 1) = if !(l.drop (j + 1)).isEmpty then 1 else 0
        cases hd : l.drop (j + 1) with
        | nil =>
            have : l.length ≤ j + 1 := List.drop_eq_nil_iff.1 hd
            simp [show j + 1 = l.length by omega]
        | cons _ _ =>
            have hne : j + 1 ≠ l.length := by
              intro heq; rw [heq, List.drop_length] at hd; cases hd
            simp [hne]
      have hTail2 := (bitsAt_append.mp hTailBits).2
      rw [layEncList_head (enc := enc) (L := L) (l.drop (j + 1))] at hTail2
      obtain ⟨hbNext, _⟩ := (bitsAt_append (xs := [bN]) (ys := _)).mp hTail2
      have hB2C : cB2.data.regs rC = c0.data.regs rC := by
        rw [rB2o rC (by decide) (by decide), hpostA.2.2.2.2 rC (by decide) (by decide),
          r1o rC (by decide) (by decide) (by decide) (by decide), regc rC (by decide) (by decide) (by decide)]
      have hB2SB : cB2.data.regs rSB = S0 + (encPre enc L (l.take j)).length + 1 + (layEnc enc L l[j]).length := by
        rw [rB2o rSB (by decide) (by decide), hpostA.2.1, r1o rSB (by decide) (by decide) (by decide) (by decide), sbc]
      have hB2Low : ∀ x, x < D → cB2.data.mem x = c0.data.mem x := fun x hx => by
        rw [mB2, hpostA.2.2.2.1 x (by rw [r1R]; omega) (Or.inl (by rw [r1Hp]; omega)), hm1Low x hx]
      have hrdNext : RdPre w [bN] cB2 := by
        refine ⟨hw,
          by rw [rB2o rONE (by decide) (by decide), hA1ONE],
          by rw [rB2o rZ (by decide) (by decide), hpostA.2.2.2.2 rZ (by decide) (by decide),
              r1o rZ (by decide) (by decide) (by decide) (by decide), (regc rZ (by decide) (by decide) (by decide)).trans hz],
          by rw [rB2o rWR (by decide) (by decide), hpostA.2.2.2.2 rWR (by decide) (by decide),
              r1o rWR (by decide) (by decide) (by decide) (by decide), (regc rWR (by decide) (by decide) (by decide)).trans hwr],
          ?_, ?_⟩
        · rw [hB2C, hB2SB]
          refine bitsAt_frame hw (fun x hx => hB2Low x ?_) hbNext
          simp only [List.length_singleton] at hx
          have h1d : 1 ≤ (layEncList enc L (l.drop (j + 1))).length := by
            rw [layEncList_head (enc := enc) (L := L) (l.drop (j + 1))]; simp
          have : (S0 + (encPre enc L (l.take j)).length + 1 + (layEnc enc L l[j]).length + 1) / w ≤
            (S0 + (layEncList enc L l).length) / w := Nat.div_le_div_right (by omega)
          omega
        · rw [hB2C, hB2SB]
          have h1d : 1 ≤ (layEncList enc L (l.drop (j + 1))).length := by
            rw [layEncList_head (enc := enc) (L := L) (l.drop (j + 1))]; simp
          exact fits_mono hfitS (by simp only [List.length_singleton]; omega)
      obtain ⟨gFN, hFNraw⟩ := rdFix_detBT (spec := spec) (w := w) (M := M) (p := p)
        1 (if bN then 1 else 0) (o + 9 + 16 + 1 + 15 + A.len + 3)
        hw (by cases bN <;> decide) hRd
      have hfbN : fixBits 1 (if bN then 1 else 0) = [bN] := by cases bN <;> rfl
      rw [hfbN] at hFNraw
      have hDFN := hFNraw.mono (Pre' := fun x => x = cB2) (B' := fun _ => B₀)
        (fun _ h => h ▸ hrdNext) (fun _ _ _ hq => hq)
        (fun _ _ h => by
          rw [h, hB2C, hB2SB]
          have h1d : 1 ≤ (layEncList enc L (l.drop (j + 1))).length := by
            rw [layEncList_head (enc := enc) (L := L) (l.drop (j + 1))]; simp
          have : (S0 + (encPre enc L (l.take j)).length + 1 + (layEnc enc L l[j]).length + 1) / w ≤
            (S0 + (layEncList enc L l).length) / w := Nat.div_le_div_right (by omega)
          unfold B₀ nlAlloc; omega) le_rfl
      have h34 := detBT_seq hB2D hDFN (fun _ _ h _ => by rw [h]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have h24 := detBT_seq hAD' h34 (fun _ _ h _ => by rw [h]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have h14 := detBT_seq hB1D h24 (fun _ _ h _ => by rw [h]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have hrev : (l.reverse[k]?.map A.time).getD 0 = A.time l[j] := by
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
        simp only [Option.map_some, Option.getD_some]; congr 2; omega
      have hL1 : nlB1.length = 15 := rfl
      have hL2 : nlB2.length = 3 := rfl
      refine ⟨_, h14.mono (fun _ h => h) (fun x _ hx ⟨_, _, _, hqFN⟩ => ?_) (fun _ _ _ => le_rfl)
        (by simp only [tBL, hL1, hL2, hrev]; omega)⟩
      subst hx
      refine ⟨by omega, ?_⟩
      rw [show l.length - k = j + 1 by omega]
      exact nlInv_step A l H D S0 c0.data.regs c0.data.mem j hj' x cA1 (gFN cB2) h1 hDH hinvJ'
        hpostA (by rw [hqFN.1, ← hnextEq]) (by simpa using hqFN.2.1) hqFN.2.2.1
        (fun i hi => by obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := nscr_ne hi; exact hqFN.2.2.2 i h1' h2' h3' h4' h5' h6')
    obtain ⟨_, hL⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p)
      (tBL A.time l) (.eq rN rZ) (nlInv A l H D S0 c0.data.regs c0.data.mem)
      (fun c => l.length - c.data.mem H) hbr hj (fun _ _ _ h => h)
      (fun c _ h => by
        obtain ⟨_, _, hN, _, _, _, hregs, _⟩ := h
        simp [condHolds, hN, (hregs rZ (by decide) (by decide) (by decide)).trans hz])
      (fun k c _ h => by
        obtain ⟨hk, _, hN, _, _, _, hregs, _⟩ := h
        have hne : l.length - (k + 1) ≠ l.length := by omega
        simp [condHolds, hN, hne, (hregs rZ (by decide) (by decide) (by decide)).trans hz])
      (fun k c h => by obtain ⟨hk, _, _, _, _, _, _, _, hH, _⟩ := h; simp only [hH]; omega)
      hBody l.length
    have hEp := detBT_straight (spec := spec) (w := w) (M := M) (p := p) nlB2 _ hE'
      (nlInv A l H D S0 c0.data.regs c0.data.mem 0) (fun _ => B₀)
      (fun c h => by
        obtain ⟨_, _, _, hRr, _, _, hregs, _⟩ := h
        exact nlB2_safe c ((hregs rONE (by decide) (by decide) (by decide)).trans h1)
          (by rw [hRr]; exact fits_mono hfitH (by omega)))
      (fun c _ h => by
        obtain ⟨_, _, _, hRr, _, _, hregs, _⟩ := h
        have hc1 := (hregs rONE (by decide) (by decide) (by decide)).trans h1
        simp +decide [nlB2, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
          hc1, hRr]
        unfold B₀ nlAlloc; omega)
    have hLE := detBT_seq hL hEp (fun _ _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hFLE := detBT_seq hDF0 hLE (fun _ _ h _ => by rw [h]; exact hInv0)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hAll := detBT_seq hD0 hFLE (fun _ _ h _ => by rw [h]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hLp : nlPre.length = 9 := rfl
    have hL2 : nlB2.length = 3 := rfl
    exact ⟨_, hAll.mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ h => h ▸ le_rfl)
      (by rw [hLp, hL2, loopT_tBL]; unfold ndesListTime; omega)⟩
  exact ⟨gAll, detB_with_blockExitsTouched hFun hBTch.choose_spec.toBlockExitsTouched⟩

private theorem ntagOne_touched {t : Ty S} {L : Lay t} {A : NDesI w enc L} (hAT : NDesTouched A) :
    NTagTouched (ntagOne A) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨g, hg⟩ := hAT (spec := spec) M p o v (tagOK_one hl) hv hc
  rw [tagPay_one]
  exact ⟨g, hg.mono (fun _ h => h.1) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl⟩

private theorem ntagCons_touched {t u : Ty S} {L : Lay t} {T : TagLay u}
    {A : NDesI w enc L} {B : NTagI w enc T} (hAT : NDesTouched A) (hBT : NTagTouched B) :
    NTagTouched (ntagCons A B) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨gAll, hFun⟩ := (ntagCons A B).ok (spec := spec) M p o v hl hv hc
  change BlockAt p o (ntagConsCode A B o) at hc
  unfold ntagConsCode at hc
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hc
  have hEl : (ntagP ++ (B.code (o + 1 + 8) ++ desRestoreR)).length = 8 + (B.len + 2) := by
    simp [ntagP, desSumArmP, desRestoreR, B.code_length]; omega
  have hTl : (desSumArmP rZ ++ (A.code (o + (8 + (B.len + 2)) + 2 + 7) ++ desRestoreR)).length =
      7 + (A.len + 2) := by simp [desSumArmP, desRestoreR, A.code_length]; omega
  simp only [hEl, hTl] at hbr hj hT
  have hBTch : ∃ g, DetBT (spec := spec) w M p o (ntagCons A B).len
      (fun c => NDesPre w (tagPay enc (.cons L T) v) (ntagConsAlloc A B v) c ∧
        c.data.regs rD = (TagLay.cons L T).idx v ∧ Fits w ((TagLay.cons L T).idx v)) g
      (fun _ _ => True) (ntagConsTime A B v) (fun c => c.data.regs regHp + ntagConsAlloc A B v) := by
    cases v with
    | inl a =>
        rw [tagPay_inl, idx_inl]
        obtain ⟨hPb, hr1⟩ := blockAt_app hT (by rfl : (desSumArmP rZ).length = 7)
        obtain ⟨hAc, hRb⟩ := blockAt_app hr1 (A.code_length _)
        obtain ⟨gA, hA⟩ := hAT (spec := spec) M p _ a (tagOK_inl hl) hv hAc
        refine detBT_point _ _ _ (fun c0 _ ⟨hpre, hD0, _⟩ => ?_)
        set B₀ := c0.data.regs regHp + (1 + 2 + A.alloc a)
        have hRhp := hpre.Rhp; have hfitH := hpre.fitH; have h1ONE := hpre.one; have h1Z := hpre.zero
        have hsR := hpre.sR
        dsimp only [ntagConsAlloc] at hfitH
        obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts rZ (Or.inl rfl) (goto c0 _) h1ONE
        simp only [goto_data, h1Z] at mP rPR rPHp rPo
        have hsafeP : SafeAll w (desSumArmP rZ) (goto c0 (o + (8 + (B.len + 2)) + 2)) := by
          simp +decide [desSumArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1ONE]
          exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩
        have htchP : InstrsTouchedBelow B₀ (desSumArmP rZ) (goto c0 (o + (8 + (B.len + 2)) + 2)) := by
          simp +decide [desSumArmP, goto, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, h1ONE]
          exact ⟨by omega, by omega, by omega⟩
        have hpreA : NDesPre w (layEnc enc L a) (A.alloc a) (execs (desSumArmP rZ) (goto c0 _)) :=
          ndesPre_step hpre.wpos h1ONE h1Z hpre.wr
            (fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh)
            (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide)]
                exact bitsAt_frame hpre.wpos (fun x hx => by
                  rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega)]) hpre.bits)
            (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide), rPR]; omega)
            (by rw [rPR, rPHp]; omega)
            (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide)]; exact hpre.fitS)
            (by rw [rPHp]; exact fits_mono hfitH (by omega))
        have hA' : DetBT (spec := spec) w M p (o + (8 + (B.len + 2)) + 2 + 7) A.len
            (fun c => NDesPre w (layEnc enc L a) (A.alloc a) c ∧ True) gA
            (NDesPost w enc t a (layEnc enc L a) (A.alloc a)) (A.time a)
            (fun c => c.data.regs regHp + A.alloc a) :=
          hA.mono (fun _ h => h.1) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl
        obtain ⟨_, hArm⟩ := desArm_touched (desSumArmP rZ) (goto c0 _)
          rfl hPb hRb hA' hsafeP htchP hpreA trivial (by rw [rPHp]; omega) (by rw [rPR]; omega)
          (by rw [rPR]; exact fits_mono hfitH (by omega))
        have hIte := detBT_ite_true (.eq rD rZ) (Pre := fun c => c = c0) hbr hj hArm
          (fun _ _ h => by subst h; simp [condHolds, hD0, h1Z])
          (fun _ _ h => by rw [h]) (fun _ _ _ => le_rfl)
        exact ⟨_, hIte.mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ h => h ▸ le_rfl) le_rfl⟩
    | inr b =>
        rw [tagPay_inr, idx_inr]
        obtain ⟨hPb, hr1⟩ := blockAt_app hE (by rfl : ntagP.length = 8)
        obtain ⟨hBc, hRb⟩ := blockAt_app hr1 (B.code_length _)
        obtain ⟨gB, hB⟩ := hBT (spec := spec) M p _ b (tagOK_inr hl) hv hBc
        refine detBT_point _ _ _ (fun c0 _ ⟨hpre, hD0, hfD⟩ => ?_)
        set B₀ := c0.data.regs regHp + (1 + 2 + B.alloc b)
        have hRhp := hpre.Rhp; have hfitH := hpre.fitH; have h1ONE := hpre.one; have h1Z := hpre.zero
        have hsR := hpre.sR
        dsimp only [ntagConsAlloc] at hfitH
        obtain ⟨mP, rPR, rPHp, rPD, rPo⟩ := ntagP_facts (goto c0 (o + 1)) h1ONE
        simp only [goto_data] at mP rPR rPHp rPD rPo
        have hsafeP : SafeAll w ntagP (goto c0 (o + 1)) := by
          simp +decide [ntagP, desSumArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval,
            h1ONE, hD0]
          exact ⟨fits_mono hfD (by omega), fits_mono hfitH (by omega),
            fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩
        have htchP : InstrsTouchedBelow B₀ ntagP (goto c0 (o + 1)) := by
          simp +decide [ntagP, desSumArmP, goto, InstrsTouchedBelow, InstrTouchedBelow, exec,
            set_regs, RAMBinOp.eval, h1ONE]
          exact ⟨by omega, by omega, by omega⟩
        have hpreB : NDesPre w (tagPay enc T b) (B.alloc b) (execs ntagP (goto c0 (o + 1))) :=
          ndesPre_step hpre.wpos h1ONE h1Z hpre.wr
            (fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh (nscr_ne hi).2.2.2.1)
            (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]
                exact bitsAt_frame hpre.wpos (fun x hx => by
                  rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega)]) hpre.bits)
            (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide), rPR]; omega)
            (by rw [rPR, rPHp]; omega)
            (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hpre.fitS)
            (by rw [rPHp]; exact fits_mono hfitH (by omega))
        obtain ⟨_, hArm⟩ := desArm_touched
          (Q := fun c => c.data.regs rD = T.idx b ∧ Fits w (T.idx b))
          ntagP (goto c0 (o + 1)) rfl hPb hRb hB
          hsafeP htchP hpreB ⟨by rw [rPD, hD0]; rfl, fits_mono hfD (by omega)⟩
          (by rw [rPHp]; omega) (by rw [rPR]; omega)
          (by rw [rPR]; exact fits_mono hfitH (by omega))
        have hIte := detBT_ite_false (.eq rD rZ) (Pre := fun c => c = c0) hbr hj hArm
          (fun _ _ h => by subst h; simp [condHolds, hD0, h1Z])
          (fun _ _ h => by rw [h]) (fun _ _ _ => le_rfl)
        exact ⟨_, hIte.mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ h => h ▸ le_rfl) le_rfl⟩
  exact ⟨gAll, detB_with_blockExitsTouched hFun hBTch.choose_spec.toBlockExitsTouched⟩

private theorem ndesTag_touched {t : Ty S} {T : TagLay t} {B : NTagI w enc T}
    (hBT : NTagTouched B) (hdep : TagLay.depth T < 2 ^ w) :
    NDesTouched (ndesTag (rdAll w) B hdep) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨gAll, hFun⟩ := (ndesTag (rdAll w) B hdep).ok (spec := spec) M p o v hl hv hc
  obtain ⟨hRd, hr1⟩ := blockAt_app hc (rdNat_length o)
  obtain ⟨hCp, hBc⟩ := blockAt_cons hr1
  obtain ⟨gB, hB⟩ := hBT (spec := spec) M p (o + 48 + 1) v (layOK_tag hl) hv hBc
  obtain ⟨gN, hN⟩ := rdNat_detBT (spec := spec) (w := w) (M := M) (p := p) (T.idx v) o hRd
  have hidx : T.idx v < 2 ^ w := lt_of_le_of_lt (idx_le_depth T v) hdep
  have hmin : min (T.idx v) (2 ^ w - 1) = T.idx v := Nat.min_eq_left (Nat.le_sub_one_of_lt hidx)
  rw [hmin] at hN
  have hN' := hN.mono
    (Pre' := NDesPre w (layEnc enc (.tag T) v) (B.alloc v))
    (Q' := fun c c' => NDesPre w (BitCodec.encode (T.idx v) ++ tagPay enc T v) (B.alloc v) c ∧
      RdPost (BitCodec.encode (T.idx v)) (T.idx v) c c')
    (B' := fun c => c.data.regs regHp + B.alloc v)
    (fun _ h => rdPre_prefix (by simpa [layEnc_tag] using h))
    (fun _ _ h hq => ⟨by simpa [layEnc_tag] using h, hq⟩)
    (fun c _ h => by
      have h1 := h.sR; have h2 := h.Rhp
      simp only [layEnc_tag, List.length_append] at h1
      have : (c.data.regs rSB + (BitCodec.encode (T.idx v)).length) / w ≤
        (c.data.regs rSB + ((BitCodec.encode (T.idx v)).length + (tagPay enc T v).length)) / w :=
        Nat.div_le_div_right (by omega)
      omega) le_rfl
  have hCpD := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.copy rD rN] (o + 48) hCp
    (fun _ => True) (fun _ => 0)
    (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ => ⟨trivial, trivial⟩)
  have hNC := detBT_seq hN' hCpD (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (fun _ _ _ _ => Nat.zero_le _)
  have hAll := detBT_seq hNC hB
    (fun c _ _ ⟨⟨hpre, hq⟩, _⟩ => by
      obtain ⟨hNv, hSB, hM, hRg⟩ := hq
      have r2o : ∀ i, ¬ NScratch i → (execs [.copy rD rN] (gN c)).data.regs i = c.data.regs i :=
        fun i hi => by
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi
          simp [exec, h4, hRg i h1 h2 h3 h4 h5 h6]
      obtain ⟨hw, h1, hz, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre
      simp only [List.length_append] at hsR hfitS hfitH
      refine ⟨⟨hw, by rw [r2o rONE (by decide)]; exact h1, by rw [r2o rZ (by decide)]; exact hz,
        by rw [r2o rWR (by decide)]; exact hwr, ?_, ?_, ?_, ?_, ?_⟩,
        by simp [exec, hNv], hidx⟩
      · rw [show (execs [.copy rD rN] (gN c)).data.mem = c.data.mem by simp [exec, hM],
          r2o rC (by decide), show (execs [.copy rD rN] (gN c)).data.regs rSB =
            c.data.regs rSB + (BitCodec.encode (T.idx v)).length by simp [exec, hSB]]
        exact (bitsAt_append.mp hbits).2
      · rw [r2o rC (by decide), r2o rR (by decide),
          show (execs [.copy rD rN] (gN c)).data.regs rSB =
            c.data.regs rSB + (BitCodec.encode (T.idx v)).length by simp [exec, hSB], Nat.add_assoc]
        exact hsR
      · rw [r2o rR (by decide), r2o regHp (by decide)]; exact hRhp
      · rw [r2o rC (by decide), show (execs [.copy rD rN] (gN c)).data.regs rSB =
          c.data.regs rSB + (BitCodec.encode (T.idx v)).length by simp [exec, hSB]]
        exact fits_mono hfitS (by omega)
      · rw [r2o regHp (by decide)]; exact fits_mono hfitH (by omega))
    (fun _ _ _ => le_rfl)
    (fun c _ _ ⟨⟨_, hq⟩, _⟩ => by
      have hne : regHp ≠ rD := by decide
      have hhp : (execs [.copy rD rN] (gN c)).data.regs regHp = c.data.regs regHp := by
        simp only [execs, exec, MainSecurity.RAMData.set, Function.update_of_ne hne]
        exact hq.2.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [hhp])
  exact ⟨gAll, detB_with_blockExitsTouched hFun hAll.toBlockExitsTouched⟩

/-! ### 2.2 ONE Mutual Induction for ALL Deserializer Layouts (`ndes_touched` / `compileDesNode_touched`) -/

mutual

/-- **Unified touched-address soundness for ALL `Lay` constructors (including `.list`)!** -/
theorem ndes_touched (hw : 0 < w) : ∀ {t : Ty S} (L : Lay t) (hL : LayW w L),
    NDesTouched (ndes w enc hw L hL)
  | _, .unit, _ => ndesUnit_touched
  | _, .bool, _ => ndesBool_touched hw
  | _, .nat, _ => ndesNat_touched
  | _, .natFix k, h => ndesFix_touched k h
  | _, .base b fr, _ => ndesBase_touched b fr
  | _, .opt L, h => ndesOpt_touched (ndes_touched hw L h)
  | _, .sum L M, h => ndesSum_touched (ndes_touched hw L h.1) (ndes_touched hw M h.2)
  | _, .prod L M, h => ndesProd_touched (ndes_touched hw L h.1) (ndes_touched hw M h.2)
  | _, .list L, h => ndesList_touched (ndes_touched hw L h)
  | _, .tag T, h => ndesTag_touched (ntag_touched hw T h.2) h.1

/-- Unified touched-address soundness for `TagLay`. -/
theorem ntag_touched (hw : 0 < w) : ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T),
    NTagTouched (ntag w enc hw T hT)
  | _, .one L, h => ntagOne_touched (ndes_touched hw L h)
  | _, .cons L T, h => ntagCons_touched (ndes_touched hw L h.1) (ntag_touched hw T h.2)

end

/-- Touched-address soundness for `compileDesNode` across ALL 11 `WireSchema` constructors. -/
theorem compileDesNode_touched (hw : 0 < w) {t : Ty S} (s : WireSchema S t) (hW : s.WF w) :
    NDesTouched (compileDesNode w enc hw s hW) :=
  ndes_touched hw s.toLay ((s.wf_iff_layW w).1 hW)

/-- Direct canonical `Touched.Basic.BlockTouched` theorem for `compileDesNode` across all 11
`WireSchema` constructors. -/
theorem compileDesNode_blockTouched (hw : 0 < w) {t : Ty S} (s : WireSchema S t) (hW : s.WF w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote) (hl : LayOK enc s.toLay v) (hv : ValFitsW w enc t v)
    (hc : BlockAt p o ((compileDesNode w enc hw s hW).code o)) :
    BlockTouched (spec := spec) w M p o (compileDesNode w enc hw s hW).len
      (NDesPre w (layEnc enc s.toLay v) ((compileDesNode w enc hw s hW).alloc v))
      (fun c => c.data.regs regHp + (compileDesNode w enc hw s hW).alloc v) :=
  (compileDesNode_touched hw s hW (spec := spec) M p o v hl hv hc).choose_spec.toBlockTouched

/-! ### 2.3 Tight Per-Bit Slope Bound for List-Free Schemas (Self-Contained, Zero Upward Imports) -/

mutual

/-- Tight deserializer cost bound (`alloc + time ≤ desSlope * |encode v| + desConst`) for every
list-free `WireSchema`. -/
theorem compileDesNode_slope_cost (hw : 0 < w) :
    ∀ {t : Ty S} (s : WireSchema S t) (hW : s.WF w) (_hNL : s.noList = true) (v : t.denote),
      (compileDesNode w enc hw s hW).alloc v + (compileDesNode w enc hw s hW).time v ≤
        s.desSlope * (s.encode enc v).length + s.desConst
  | _, .unit, _, _, _ => by simp [compileDesNode, WireSchema.toLay, ndes, ndesUnit, WireSchema.desConst]
  | _, .bool, _, _, _ => by simp [compileDesNode, WireSchema.toLay, ndes, ndesBool, WireSchema.desConst]
  | _, .nat, _, _, v => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesNat, WireSchema.desSlope,
        WireSchema.desConst, WireSchema.encode, rdNatT]
      omega
  | _, .fixed k, _, _, _ => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesFix, WireSchema.desSlope,
        WireSchema.desConst]
      omega
  | _, .bytes b, _, _, v => by
      have := wordsFor_le_self w (enc b v).length
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesBase, WireSchema.desSlope,
        WireSchema.desConst, WireSchema.encode]
      omega
  | _, .blob b fr, _, _, v => by
      have := wordsFor_le_self w (enc b v).length
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesBase, WireSchema.desSlope,
        WireSchema.desConst, WireSchema.encode]
      omega
  | _, .prod A B, hW, hNL, v => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hNL
      have ih1 := compileDesNode_slope_cost hw A hW.1 h1 v.1
      have ih2 := compileDesNode_slope_cost hw B hW.2 h2 v.2
      have hs1 : A.desSlope ≤ max A.desSlope B.desSlope := le_max_left _ _
      have hs2 : B.desSlope ≤ max A.desSlope B.desSlope := le_max_right _ _
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesProd, WireSchema.desSlope,
        WireSchema.desConst, WireSchema.encode, List.length_append] at ih1 ih2 ⊢
      nlinarith
  | _, .opt A, hW, hNL, none => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesOpt, ndesOptAlloc, ndesOptTime,
        WireSchema.desConst]
      omega
  | _, .opt A, hW, hNL, some a => by
      have ih := compileDesNode_slope_cost hw A hW hNL a
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesOpt, ndesOptAlloc, ndesOptTime,
        WireSchema.desSlope, WireSchema.desConst, WireSchema.encode, List.length_cons] at ih ⊢
      nlinarith
  | _, .sum A B, hW, hNL, .inl a => by
      obtain ⟨h1, _⟩ := Bool.and_eq_true_iff.1 hNL
      have ih := compileDesNode_slope_cost hw A hW.1 h1 a
      have hs1 : A.desSlope ≤ max A.desSlope B.desSlope := le_max_left _ _
      have hc1 : A.desConst ≤ max A.desConst B.desConst := le_max_left _ _
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesSum, ndesSumAlloc, ndesSumTime,
        WireSchema.desSlope, WireSchema.desConst, WireSchema.encode, List.length_cons] at ih ⊢
      nlinarith
  | _, .sum A B, hW, hNL, .inr b => by
      obtain ⟨_, h2⟩ := Bool.and_eq_true_iff.1 hNL
      have ih := compileDesNode_slope_cost hw B hW.2 h2 b
      have hs2 : B.desSlope ≤ max A.desSlope B.desSlope := le_max_right _ _
      have hc2 : B.desConst ≤ max A.desConst B.desConst := le_max_right _ _
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesSum, ndesSumAlloc, ndesSumTime,
        WireSchema.desSlope, WireSchema.desConst, WireSchema.encode, List.length_cons] at ih ⊢
      nlinarith
  | _, .list _, _, hNL, _ => Bool.noConfusion hNL
  | _, .tagged T, hW, hNL, v => by
      have ih := compileTagDesNode_slope_cost hw T hW.2 hNL v
      have hs0 : 33 ≤ max 33 T.desSlope := le_max_left _ _
      have hs1 : T.desSlope ≤ max 33 T.desSlope := le_max_right _ _
      have hidx : T.toLay.idx v = T.idx v := (T.idx_eq_toLay v).symm
      simp only [compileDesNode, compileTagDesNode, WireSchema.toLay, ndes, ndesTag,
        WireSchema.desSlope, WireSchema.desConst, WireSchema.encode, rdNatT,
        List.length_append, hidx] at ih ⊢
      nlinarith

/-- Tight deserializer cost bound for list-free `TagSchema`. -/
theorem compileTagDesNode_slope_cost (hw : 0 < w) :
    ∀ {t : Ty S} (T : TagSchema S t) (hW : T.WF w) (_hNL : T.noList = true) (v : t.denote),
      (compileTagDesNode w enc hw T hW).alloc v + (compileTagDesNode w enc hw T hW).time v ≤
        T.desSlope * (T.encodePay enc v).length + T.desConst
  | _, .one A, hW, hNL, v => compileDesNode_slope_cost hw A hW hNL v
  | _, .cons A T, hW, hNL, .inl a => by
      obtain ⟨h1, _⟩ := Bool.and_eq_true_iff.1 hNL
      have ih := compileDesNode_slope_cost hw A hW.1 h1 a
      have hs1 : A.desSlope ≤ max A.desSlope T.desSlope := le_max_left _ _
      have hc1 : A.desConst ≤ max A.desConst T.desConst := le_max_left _ _
      simp only [compileTagDesNode, compileDesNode, TagSchema.toLay, ntag, ntagCons, ntagConsAlloc,
        ntagConsTime, TagSchema.desSlope, TagSchema.desConst, TagSchema.encodePay] at ih ⊢
      nlinarith
  | _, .cons A T, hW, hNL, .inr b => by
      obtain ⟨_, h2⟩ := Bool.and_eq_true_iff.1 hNL
      have ih := compileTagDesNode_slope_cost hw T hW.2 h2 b
      have hs2 : T.desSlope ≤ max A.desSlope T.desSlope := le_max_right _ _
      have hc2 : T.desConst ≤ max A.desConst T.desConst := le_max_right _ _
      simp only [compileTagDesNode, TagSchema.toLay, ntag, ntagCons, ntagConsAlloc, ntagConsTime,
        TagSchema.desSlope, TagSchema.desConst, TagSchema.encodePay] at ih ⊢
      nlinarith

end

/-! ### 2.4 Block-Level Deserializer Contracts (`nw_desFOKNT`, `compileDes_sound`, `compileDesPhase_sound`) -/

private theorem allNoMem_nwP (w : Nat) (inp off : Fin numRegs) : allNoMem (nwP w inp off) = true := rfl

/-- Wrapped native deserializer block `nwCode D inp off dstR` satisfies `DesFOKNT` (`DesFOKN` +
`BlockExitsTouched` with bound `fun c => c.data.regs regHp + tD |bs|`). -/
theorem nw_desFOKNT {t : Ty S} {L : Lay t} (D : NDesI w enc L) (hDT : NDesTouched D) (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop) (tD : Nat → Nat)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v ∧
      D.alloc v + D.time v + bs.length + w + 16 ≤ tD bs.length)
    (hc : BlockAt p o (nwCode D inp off dstR o)) :
    DesFOKNT (spec := spec) w M enc p o (8 + D.len + 1) hb inp off inLen dstR Keep t tD In := by
  refine ⟨nw_desFOKN D hw M p o hb inp off inLen dstR Keep tD In hr hdH hKeep hIn hc, ?_⟩
  intro pre bs v hv
  obtain ⟨rfl, hl, hvf, hbd⟩ := hIn bs v hv
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwP_length w inp off)
  obtain ⟨hbD, hbL⟩ := blockAt_app hrest (D.code_length (o + 8))
  rw [show o + 8 + D.len = o + (8 + D.len) by omega] at hbL
  obtain ⟨gD, hD⟩ := hDT (spec := spec) M p (o + 8) v hl hvf hbD
  have hplen : ∀ xs : List Bool, (packBits w xs).length = wordsFor w xs.length :=
    fun xs => packBits_length hw xs
  let Pre := DesFPreN w hb inp off inLen (tD (layEnc enc L v).length) pre (layEnc enc L v)
  have hP := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nwP w inp off) o hbP
    Pre (fun c => c.data.regs regHp + tD (layEnc enc L v).length)
    (fun c h => by
      obtain ⟨hoff, _, _, hin, _, _, hfit⟩ := h
      rw [hplen, List.length_append] at hin
      have := div_le_wordsFor (w := w) (pre.length + (layEnc enc L v).length)
      have h2 := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length (layEnc enc L v).length)
      exact nwP_safe hw hr c (fits_mono hfit (by rw [hoff]; omega)) (fits_mono hfit (by omega)))
    (fun _ _ _ => instrsTouchedBelow_of_noMem _ _ (allNoMem_nwP w inp off) _)
  have hL := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.load dstR rR] _ hbL
    (fun _ => True) (fun c => c.data.regs rR + 1)
    (fun _ _ => by simp [SafeAll, Safe])
    (fun _ _ _ => ⟨by simp [InstrTouchedBelow], trivial⟩)
  have h1 := detBT_seq hP hD
    (fun c _ hpre _ => by
      obtain ⟨m1, rWR1, rONE1, rZ1, rC1, rSB1, rR1, rHp1, _⟩ := nwP_facts (w := w) hr c
      obtain ⟨hoff, _, hW, hin, _, _, hfit⟩ := hpre
      rw [hplen, List.length_append] at hin
      have hdiv := div_le_wordsFor (w := w) (pre.length + (layEnc enc L v).length)
      have hsp := div_split hw pre.length (layEnc enc L v).length
      have hmod := Nat.mod_lt pre.length hw
      have h2 := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length (layEnc enc L v).length)
      rw [hoff] at rC1 rSB1
      refine ⟨hw, rONE1, rZ1, rWR1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [m1, rC1, rSB1]; exact bitsAt_norm hw (bitsAt_of_packBits_append hw hW)
      · rw [rC1, rSB1, rR1]; omega
      · rw [rR1, rHp1]; omega
      · rw [rC1, rSB1]; exact fits_mono hfit (by omega)
      · rw [rHp1]; exact fits_mono hfit (by omega))
    (fun _ _ _ => le_rfl)
    (fun c _ _ _ => by rw [(nwP_facts (w := w) hr c).2.2.2.2.2.2.2.1]; omega)
  have h2 := detBT_seq h1 hL (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl)
    (fun c _ _ ⟨_, hpost⟩ => by
      obtain ⟨_, _, _, _, _, _, rR1, _, _⟩ := nwP_facts (w := w) hr c
      rw [hpost.2.2.2.2 rR (by decide) (by decide), rR1]; omega)
  exact h2.toBlockExitsTouched

/-- **Master Deserializer Soundness Theorem (`compileDes_sound`)**:
for EVERY well-formed `WireSchema S t` (ALL 11 constructors, INCLUDING `.list`!) and `BaseCodec S`,
certifies in ONE theorem:
1. exact code length (`s.desCodeLen`),
2. `QFree` (zero oracle queries),
3. `SmallP N` (every immediate and jump target `≤ N`),
4. `Monotone (s.desTD w)` (linear bit-length budget `(s.desK + 1) * (n + 1) + w + 16`),
5. `DesFOKNT` (`DesFOKN` + `BlockExitsTouched` with bound `hp + s.desTD w |bs|`),
6. exact round-trip invertibility (`s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest)`). -/
theorem compileDes_sound (hw : 0 < w) (bc : BaseCodec S) {t : Ty S} (s : WireSchema S t)
    (hW : s.WF w) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb N : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (In : List Bool → t.denote → Prop)
    (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hwN : w ≤ N) (hmax : s.desMaxK ≤ N) (hoN : o + s.desCodeLen ≤ N)
    (hIn : ∀ bs v, In bs v → bs = s.encode bc.enc v ∧ s.Valid bc.enc v ∧ ValFitsW w bc.enc t v)
    (hc : BlockAt p o (compileDesCode w bc.enc hw s hW inp off dstR o)) :
    (compileDesCode w bc.enc hw s hW inp off dstR o).length = s.desCodeLen ∧
    QFree (compileDesCode w bc.enc hw s hW inp off dstR o) ∧
    SmallP N (compileDesCode w bc.enc hw s hW inp off dstR o) ∧
    Monotone (s.desTD w) ∧
    DesFOKNT (spec := spec) w M bc.enc p o s.desCodeLen hb inp off inLen dstR Keep t (s.desTD w) In ∧
    (∀ v rest, s.Valid bc.enc v → s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest)) := by
  have hDF : DesFOKNT (spec := spec) w M bc.enc p o (8 + (compileDesNode w bc.enc hw s hW).len + 1)
      hb inp off inLen dstR Keep t (s.desTD w) In :=
    nw_desFOKNT (compileDesNode w bc.enc hw s hW) (compileDesNode_touched hw s hW) hw M p o hb
      inp off inLen dstR Keep (s.desTD w) In hr hdH hKeep
      (fun bs v hv => by
        obtain ⟨rfl, hV, hvf⟩ := hIn bs v hv
        have henc := s.encode_eq_layEnc bc.enc v
        have hcost := ndes_cost (enc := bc.enc) hw s.toLay ((s.wf_iff_layW w).1 hW) v
        refine ⟨henc, (s.valid_iff_layOK bc.enc v).1 hV, hvf, ?_⟩
        simp only [compileDesNode, WireSchema.desTD, WireSchema.desK]
        rw [← henc] at hcost
        nlinarith [hcost])
      hc
  rw [compileDesNode_len] at hDF
  exact ⟨compileDesCode_length w bc.enc hw s hW inp off dstR o,
    qfree_compileDesCode w bc.enc hw s hW inp off dstR o,
    sp_compileDesCode bc.enc hw hwN s hW hmax inp off dstR o hoN,
    s.desTD_mono w, hDF, fun v rest hV => s.decode_encode bc v rest hV⟩

/-- **Tight-Slope Deserializer Soundness Theorem (`compileDes_sound_noList`)**:
identical to `compileDes_sound`, with the tight per-bit linear budget `s.desSlopeTD w`
(`(s.desSlope + 2) * n + s.desConst + w + 16`) for list-free schemas (`s.noList = true`). -/
theorem compileDes_sound_noList (hw : 0 < w) (bc : BaseCodec S) {t : Ty S} (s : WireSchema S t)
    (hW : s.WF w) (hNL : s.noList = true) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb N : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (In : List Bool → t.denote → Prop)
    (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hwN : w ≤ N) (hmax : s.desMaxK ≤ N) (hoN : o + s.desCodeLen ≤ N)
    (hIn : ∀ bs v, In bs v → bs = s.encode bc.enc v ∧ s.Valid bc.enc v ∧ ValFitsW w bc.enc t v)
    (hc : BlockAt p o (compileDesCode w bc.enc hw s hW inp off dstR o)) :
    (compileDesCode w bc.enc hw s hW inp off dstR o).length = s.desCodeLen ∧
    QFree (compileDesCode w bc.enc hw s hW inp off dstR o) ∧
    SmallP N (compileDesCode w bc.enc hw s hW inp off dstR o) ∧
    Monotone (s.desSlopeTD w) ∧
    DesFOKNT (spec := spec) w M bc.enc p o s.desCodeLen hb inp off inLen dstR Keep t
      (s.desSlopeTD w) In ∧
    (∀ v rest, s.Valid bc.enc v → s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest)) := by
  have hDF : DesFOKNT (spec := spec) w M bc.enc p o (8 + (compileDesNode w bc.enc hw s hW).len + 1)
      hb inp off inLen dstR Keep t (s.desSlopeTD w) In :=
    nw_desFOKNT (compileDesNode w bc.enc hw s hW) (compileDesNode_touched hw s hW) hw M p o hb
      inp off inLen dstR Keep (s.desSlopeTD w) In hr hdH hKeep
      (fun bs v hv => by
        obtain ⟨rfl, hV, hvf⟩ := hIn bs v hv
        have hcost := compileDesNode_slope_cost (enc := bc.enc) hw s hW hNL v
        refine ⟨s.encode_eq_layEnc bc.enc v, (s.valid_iff_layOK bc.enc v).1 hV, hvf, ?_⟩
        simp only [WireSchema.desSlopeTD]
        nlinarith [hcost])
      hc
  rw [compileDesNode_len] at hDF
  exact ⟨compileDesCode_length w bc.enc hw s hW inp off dstR o,
    qfree_compileDesCode w bc.enc hw s hW inp off dstR o,
    sp_compileDesCode bc.enc hw hwN s hW hmax inp off dstR o hoN,
    s.desSlopeTD_mono w, hDF, fun v rest hV => s.decode_encode bc v rest hV⟩

private theorem phaseDesPrologue_facts (c : RAMCfg numRegs) :
    (execs phaseDesPrologue c).data.mem = c.data.mem ∧
    (execs phaseDesPrologue c).data.regs regC = 1 ∧
    (execs phaseDesPrologue c).data.regs regT = c.data.mem 0 ∧
    (execs phaseDesPrologue c).data.regs rZ = 0 ∧
    (execs phaseDesPrologue c).data.regs regHp = c.data.regs regHp ∧
    (execs phaseDesPrologue c).data.regs regSt = c.data.regs regSt := by
  simp [phaseDesPrologue, exec, MainSecurity.RAMData.set, Function.update, regC, regT, rZ, regHp, regSt]

private theorem phaseDesPrologue_safe (hw : 0 < w) (c : RAMCfg numRegs) :
    SafeAll w phaseDesPrologue c := by
  have h1 : Fits w 1 := fits_one hw
  have h0 : Fits w 0 := fits_mono h1 (by omega)
  simp [phaseDesPrologue, SafeAll, Safe, h1, h0]

/-- Generic phase-deserializer lifting: turns ANY `DesFOKNT` with arbitrary budget function
`tD : Nat → Nat` (such as general `s.desTD w` or tight-slope `s.desSlopeTD w`) and uniform bound
`tD bs.length ≤ T` on `In` into `DesOKT` (`Phase.DesOK` + `BlockExitsTouched`). -/
theorem compileDesPhase_of_desFOKNT (hw : 0 < w) {t : Ty S} (s : WireSchema S t)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : Nat) (tD : Nat → Nat) (In : List Bool → t.denote → Prop)
    (hPro : BlockAt p o phaseDesPrologue)
    (hDF : DesFOKNT (spec := spec) w M enc p (o + 4) s.desCodeLen HB regC rZ regT regX
      (fun i => i = regSt) t tD In)
    (hInT : ∀ bs v, In bs v → tD bs.length ≤ T) :
    DesOKT (spec := spec) w M enc p o s.desPhaseLen HB (4 + T) t In := by
  have hEach : ∀ bs v, In bs v →
      ∃ g, DetBT (spec := spec) w M p o s.desPhaseLen (DesPre w HB (4 + T) bs) g
        (DesPost w enc HB (4 + T) t v) (4 + T) (fun c => c.data.regs regHp + (4 + T)) := by
    intro bs v hv
    have hleT : tD bs.length ≤ T := hInT bs v hv
    obtain ⟨gD, hDspec⟩ := hDF.1 [] bs v hv
    have hDT : DetBT (spec := spec) w M p (o + 4) s.desCodeLen
        (DesFPreN w HB regC rZ regT (tD bs.length) [] bs) gD
        (DesFPost w enc HB regX (fun i => i = regSt) (tD bs.length) t v)
        (tD bs.length) (fun c => c.data.regs regHp + tD bs.length) :=
      ⟨hDspec.run, fun c ⟨hpc, hpre⟩ c' hmem => by
        have heq : c' = gD c := by
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hmem; exact hmem
        obtain ⟨⟨hpc', hq⟩, htm⟩ := hDspec.post c ⟨hpc, hpre⟩ c' hmem
        have hrun : some c' ∈ support (runIn (spec := spec) w M p (o + 4)
            ((o + 4) + s.desCodeLen) (c.time + tD bs.length) c) := by
          rw [hDspec.run c ⟨hpc, hpre⟩ (c.time + tD bs.length) le_rfl]; exact hmem
        exact ⟨⟨hpc', heq, hq,
          (hDF.2 [] bs v hv (c.time + tD bs.length) c c' hpc hpre hrun).2⟩, htm⟩⟩
    have hP := detBT_straight (spec := spec) (w := w) (M := M) (p := p) phaseDesPrologue o hPro
      (DesPre w HB (4 + T) bs) (fun c => c.data.regs regHp + (4 + T))
      (fun c _ => phaseDesPrologue_safe hw c)
      (fun c _ hpre => by
        obtain ⟨_, _, hHBpos, hHBhp, _⟩ := hpre
        simp +decide [phaseDesPrologue, InstrsTouchedBelow, InstrTouchedBelow, exec,
          MainSecurity.RAMData.set, Function.update, regC, regT, rZ])
    have hLp : phaseDesPrologue.length = 4 := rfl
    have hSeq := detBT_seq hP hDT
      (fun c _ hpre _ => by
        obtain ⟨hmem, hlen, hHBpos, hHBhp, hfit⟩ := hpre
        obtain ⟨m1, rC1, rT1, rZ1, rHp1, _⟩ := phaseDesPrologue_facts c
        refine ⟨rZ1, ?_, ?_, ?_, hHBpos, by rw [rHp1]; exact hHBhp,
          by rw [rHp1]; exact fits_mono hfit (by omega)⟩
        · rw [rT1, hmem 0 (by omega)]; rfl
        · intro k hk
          simp only [List.nil_append] at hk ⊢
          rw [m1, rC1, Nat.add_comm 1 k]
          have hm := hmem (k + 1) (by omega)
          rw [hm]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        · rw [rC1, rHp1, List.nil_append]; omega)
      (fun _ _ _ => le_rfl)
      (fun c _ _ _ => by rw [(phaseDesPrologue_facts c).2.2.2.2.1]; omega)
    have hlenEq : phaseDesPrologue.length + s.desCodeLen = s.desPhaseLen := by
      rw [hLp]; unfold WireSchema.desCodeLen WireSchema.desPhaseLen; omega
    refine ⟨_, (hSeq.len_eq hlenEq).mono (fun _ h => h) (fun c _ _ ⟨_, hpost⟩ => ?_)
      (fun _ _ _ => le_rfl) (by rw [hLp]; omega)⟩
    obtain ⟨m1, _, _, _, rHp1, rSt1⟩ := phaseDesPrologue_facts c
    obtain ⟨hRep, hHpLo, hHpHi, hMemLo, _, hKeep'⟩ := hpost
    exact ⟨hRep, by rw [← rHp1]; exact hHpLo, by rw [rHp1] at hHpHi; omega,
      fun a ha => by rw [hMemLo a (by rw [rHp1]; exact ha), m1],
      by rw [hKeep' regSt rfl, rSt1]⟩
  refine ⟨fun bs v hv => ?_, fun bs v hv => ?_⟩
  · obtain ⟨g, hg⟩ := hEach bs v hv
    exact ⟨g, ⟨hg.run, fun c hpre c' hmem =>
      let ⟨⟨hpc', _, hpost, _⟩, htm⟩ := hg.post c hpre c' hmem
      ⟨⟨hpc', hpost⟩, htm⟩⟩⟩
  · obtain ⟨_, hg⟩ := hEach bs v hv
    exact hg.toBlockExitsTouched

/-- **Phase Deserializer Soundness Theorem (`compileDesPhase_sound`)**:
compiles `compileDesPhaseCode` (`phaseDesPrologue ++ compileDesCode ... regC rZ regX`) and
discharges `Phase.DesOK`, `BlockExitsTouched` (`DesOKT`), `SmallP N`, `QFree`, and round-trip
invertibility for EVERY `WireSchema` (including `.list`)! -/
theorem compileDesPhase_sound (hw : 0 < w) (bc : BaseCodec S) {t : Ty S} (s : WireSchema S t)
    (hW : s.WF w) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T N : Nat) (In : List Bool → t.denote → Prop)
    (hwN : w ≤ N) (hmax : s.desMaxK ≤ N) (hoN : o + s.desPhaseLen ≤ N)
    (hIn : ∀ bs v, In bs v → bs = s.encode bc.enc v ∧ s.Valid bc.enc v ∧ ValFitsW w bc.enc t v ∧
      s.desTD w bs.length ≤ T)
    (hc : BlockAt p o (compileDesPhaseCode w bc.enc hw s hW o)) :
    (compileDesPhaseCode w bc.enc hw s hW o).length = s.desPhaseLen ∧
    QFree (compileDesPhaseCode w bc.enc hw s hW o) ∧
    SmallP N (compileDesPhaseCode w bc.enc hw s hW o) ∧
    DesOKT (spec := spec) w M bc.enc p o s.desPhaseLen HB (4 + T) t In ∧
    (∀ v rest, s.Valid bc.enc v → s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest)) := by
  obtain ⟨hPro, hDes⟩ := blockAt_app hc phaseDesPrologue_length
  have hNw : NwRegs regC rZ := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hKeepSt : ∀ i, i = regSt → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧
      i ≠ rC ∧ i ≠ rR ∧ i ≠ regX := fun _ h => by subst h; decide
  have hDF := (compileDes_sound (spec := spec) hw bc s hW M p (o + 4) HB N regC rZ regT regX
    (fun i => i = regSt) In hNw (by decide) hKeepSt hwN hmax
    (by unfold WireSchema.desPhaseLen at hoN; unfold WireSchema.desCodeLen; omega)
    (fun bs v hv => let ⟨h1, h2, h3, _⟩ := hIn bs v hv; ⟨h1, h2, h3⟩) hDes).2.2.2.2.1
  exact ⟨compileDesPhaseCode_length w bc.enc hw s hW o,
    qfree_compileDesPhaseCode w bc.enc hw s hW o,
    sp_compileDesPhaseCode bc.enc hw hwN s hW hmax o hoN,
    compileDesPhase_of_desFOKNT (spec := spec) hw s M p o HB T (s.desTD w) In hPro hDF
      (fun bs v hv => (hIn bs v hv).2.2.2),
    fun v rest hV => s.decode_encode bc v rest hV⟩

/-- **Tight-Slope Phase Deserializer Soundness Theorem (`compileDesPhase_sound_noList`)**:
uses `s.desSlopeTD w` instead of `s.desTD w` for list-free schemas (`s.noList = true`), avoiding
the additive `desK` blowup on multi-constructor phase deserializers. -/
theorem compileDesPhase_sound_noList (hw : 0 < w) (bc : BaseCodec S) {t : Ty S} (s : WireSchema S t)
    (hW : s.WF w) (hNL : s.noList = true) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T N : Nat) (In : List Bool → t.denote → Prop)
    (hwN : w ≤ N) (hmax : s.desMaxK ≤ N) (hoN : o + s.desPhaseLen ≤ N)
    (hIn : ∀ bs v, In bs v → bs = s.encode bc.enc v ∧ s.Valid bc.enc v ∧ ValFitsW w bc.enc t v ∧
      s.desSlopeTD w bs.length ≤ T)
    (hc : BlockAt p o (compileDesPhaseCode w bc.enc hw s hW o)) :
    (compileDesPhaseCode w bc.enc hw s hW o).length = s.desPhaseLen ∧
    QFree (compileDesPhaseCode w bc.enc hw s hW o) ∧
    SmallP N (compileDesPhaseCode w bc.enc hw s hW o) ∧
    DesOKT (spec := spec) w M bc.enc p o s.desPhaseLen HB (4 + T) t In ∧
    (∀ v rest, s.Valid bc.enc v → s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest)) := by
  obtain ⟨hPro, hDes⟩ := blockAt_app hc phaseDesPrologue_length
  have hNw : NwRegs regC rZ := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hKeepSt : ∀ i, i = regSt → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧
      i ≠ rC ∧ i ≠ rR ∧ i ≠ regX := fun _ h => by subst h; decide
  have hDF := (compileDes_sound_noList (spec := spec) hw bc s hW hNL M p (o + 4) HB N regC rZ regT
    regX (fun i => i = regSt) In hNw (by decide) hKeepSt hwN hmax
    (by unfold WireSchema.desPhaseLen at hoN; unfold WireSchema.desCodeLen; omega)
    (fun bs v hv => let ⟨h1, h2, h3, _⟩ := hIn bs v hv; ⟨h1, h2, h3⟩) hDes).2.2.2.2.1
  exact ⟨compileDesPhaseCode_length w bc.enc hw s hW o,
    qfree_compileDesPhaseCode w bc.enc hw s hW o,
    sp_compileDesPhaseCode bc.enc hw hwN s hW hmax o hoN,
    compileDesPhase_of_desFOKNT (spec := spec) hw s M p o HB T (s.desSlopeTD w) In hPro hDF
      (fun bs v hv => (hIn bs v hv).2.2.2),
    fun v rest hV => s.decode_encode bc v rest hV⟩

end DesCombTouched
end DesSound

/-! ## §3. Unified Bidirectional `CodecBundle` -/

section Bundle

variable {S : Sig}

/-- **Bidirectional certified wire-codec bundle** tying together a `BaseCodec S`, a well-formed
`WireSchema S t` at word size `w > 0`, functional `encode`/`decode` + `LawfulBitCodec` round-trip,
compiled Word-RAM deserializer (`DesFOKNT` / `DesOKT`), and compiled Word-RAM serializer
(`SerFSOKT` / `SerFOKT` / `NSerIT`). -/
structure CodecBundle (bc : BaseCodec S) (w : Nat) {t : Ty S} (s : WireSchema S t) : Prop where
  hw : 0 < w
  hW : s.WF w

namespace CodecBundle

variable {bc : BaseCodec S} {w : Nat} {t : Ty S} {s : WireSchema S t}

/-- Build a `CodecBundle` directly from the computable word-size lower bound `s.wordBits ≤ w`. -/
theorem ofWordBits (hw : 0 < w) (hwb : s.wordBits ≤ w) : CodecBundle bc w s :=
  ⟨hw, s.wf_of_wordBits_le hwb⟩

/-- Functional prefix round-trip certificate. -/
theorem decode_encode (_B : CodecBundle bc w s) (v : t.denote) (rest : List Bool)
    (hV : s.Valid bc.enc v) :
    s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest) :=
  s.decode_encode bc v rest hV

/-- Unconditional `LawfulBitCodec` on `t.denote` when all values are schema-valid. -/
theorem lawfulBitCodec (_B : CodecBundle bc w s) (hAll : ∀ v, s.Valid bc.enc v) :
    @LawfulBitCodec t.denote (s.toBitCodec bc) :=
  s.lawfulBitCodec bc hAll

/-- Unconditional `LawfulBitCodec` on any external Lean wire type `α` via `WireView S α t`. -/
theorem view_lawfulBitCodec (_B : CodecBundle bc w s) {α : Type} (V : WireView S α t)
    (hVal : ∀ x : α, s.Valid bc.enc (V.toDsl x)) :
    @LawfulBitCodec α (V.toBitCodec bc s) :=
  V.lawfulBitCodec bc s hVal

/-- Deserializer Word-RAM certificate (ALL 11 constructors including `.list`). -/
theorem des_sound (B : CodecBundle bc w s) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb N : Nat)
    (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (In : List Bool → t.denote → Prop)
    (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hwN : w ≤ N) (hmax : s.desMaxK ≤ N) (hoN : o + s.desCodeLen ≤ N)
    (hIn : ∀ bs v, In bs v → bs = s.encode bc.enc v ∧ s.Valid bc.enc v ∧ ValFitsW w bc.enc t v)
    (hc : BlockAt p o (compileDesCode w bc.enc B.hw s B.hW inp off dstR o)) :
    (compileDesCode w bc.enc B.hw s B.hW inp off dstR o).length = s.desCodeLen ∧
    QFree (compileDesCode w bc.enc B.hw s B.hW inp off dstR o) ∧
    SmallP N (compileDesCode w bc.enc B.hw s B.hW inp off dstR o) ∧
    Monotone (s.desTD w) ∧
    DesFOKNT (spec := spec) w M bc.enc p o s.desCodeLen hb inp off inLen dstR Keep t (s.desTD w) In ∧
    (∀ v rest, s.Valid bc.enc v → s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest)) :=
  compileDes_sound (spec := spec) B.hw bc s B.hW M p o hb N inp off inLen dstR Keep In
    hr hdH hKeep hwN hmax hoN hIn hc

/-- Tight-slope deserializer Word-RAM certificate for list-free schemas (`s.noList = true`). -/
theorem des_sound_noList (B : CodecBundle bc w s) (hNL : s.noList = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb N : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (In : List Bool → t.denote → Prop)
    (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hwN : w ≤ N) (hmax : s.desMaxK ≤ N) (hoN : o + s.desCodeLen ≤ N)
    (hIn : ∀ bs v, In bs v → bs = s.encode bc.enc v ∧ s.Valid bc.enc v ∧ ValFitsW w bc.enc t v)
    (hc : BlockAt p o (compileDesCode w bc.enc B.hw s B.hW inp off dstR o)) :
    (compileDesCode w bc.enc B.hw s B.hW inp off dstR o).length = s.desCodeLen ∧
    QFree (compileDesCode w bc.enc B.hw s B.hW inp off dstR o) ∧
    SmallP N (compileDesCode w bc.enc B.hw s B.hW inp off dstR o) ∧
    Monotone (s.desSlopeTD w) ∧
    DesFOKNT (spec := spec) w M bc.enc p o s.desCodeLen hb inp off inLen dstR Keep t
      (s.desSlopeTD w) In ∧
    (∀ v rest, s.Valid bc.enc v → s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest)) :=
  compileDes_sound_noList (spec := spec) B.hw bc s B.hW hNL M p o hb N inp off inLen dstR Keep In
    hr hdH hKeep hwN hmax hoN hIn hc

/-- Phase deserializer Word-RAM certificate (`Phase.DesOK` + `BlockExitsTouched`). -/
theorem desPhase_sound (B : CodecBundle bc w s) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB T N : Nat)
    (In : List Bool → t.denote → Prop)
    (hwN : w ≤ N) (hmax : s.desMaxK ≤ N) (hoN : o + s.desPhaseLen ≤ N)
    (hIn : ∀ bs v, In bs v → bs = s.encode bc.enc v ∧ s.Valid bc.enc v ∧ ValFitsW w bc.enc t v ∧
      s.desTD w bs.length ≤ T)
    (hc : BlockAt p o (compileDesPhaseCode w bc.enc B.hw s B.hW o)) :
    (compileDesPhaseCode w bc.enc B.hw s B.hW o).length = s.desPhaseLen ∧
    QFree (compileDesPhaseCode w bc.enc B.hw s B.hW o) ∧
    SmallP N (compileDesPhaseCode w bc.enc B.hw s B.hW o) ∧
    DesOKT (spec := spec) w M bc.enc p o s.desPhaseLen HB (4 + T) t In ∧
    (∀ v rest, s.Valid bc.enc v → s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest)) :=
  compileDesPhase_sound (spec := spec) B.hw bc s B.hW M p o HB T N In hwN hmax hoN hIn hc

/-- Tight-slope phase deserializer Word-RAM certificate for list-free schemas (`s.noList = true`). -/
theorem desPhase_sound_noList (B : CodecBundle bc w s) (hNL : s.noList = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T N : Nat) (In : List Bool → t.denote → Prop)
    (hwN : w ≤ N) (hmax : s.desMaxK ≤ N) (hoN : o + s.desPhaseLen ≤ N)
    (hIn : ∀ bs v, In bs v → bs = s.encode bc.enc v ∧ s.Valid bc.enc v ∧ ValFitsW w bc.enc t v ∧
      s.desSlopeTD w bs.length ≤ T)
    (hc : BlockAt p o (compileDesPhaseCode w bc.enc B.hw s B.hW o)) :
    (compileDesPhaseCode w bc.enc B.hw s B.hW o).length = s.desPhaseLen ∧
    QFree (compileDesPhaseCode w bc.enc B.hw s B.hW o) ∧
    SmallP N (compileDesPhaseCode w bc.enc B.hw s B.hW o) ∧
    DesOKT (spec := spec) w M bc.enc p o s.desPhaseLen HB (4 + T) t In ∧
    (∀ v rest, s.Valid bc.enc v → s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest)) :=
  compileDesPhase_sound_noList (spec := spec) B.hw bc s B.hW hNL M p o HB T N In hwN hmax hoN hIn hc

/-- Serializer Word-RAM certificate (ALL 11 constructors including `.list`, `.fixed`, `.tagged`),
parameterized by explicit heap ceiling `H`. -/
theorem ser_sound (B : CodecBundle bc w s) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H N : Nat) (src : Fin numRegs) {Keep : Fin numRegs → Prop}
    (hKeep : ∀ i, Keep i → SerKeepN lenR i)
    (hwN : w ≤ N) (hmax : s.serMaxK ≤ N) (hoN : o + s.serBlockLen ≤ N)
    (hc : BlockAt p o (compileSerBlock w src lenR s o)) :
    (compileSerBlock w src lenR s o).length = s.serBlockLen ∧
    QFree (compileSerBlock w src lenR s o) ∧
    SmallP N (compileSerBlock w src lenR s o) ∧
    Monotone s.serTD ∧
    SerFSOKT (spec := spec) w M bc.enc p o s.serBlockLen s.serStk hb H src regC lenR Keep t
      (s.Valid bc.enc) (fun v => s.serTD (s.encode bc.enc v).length)
      (fun n ws v => ws = packBits w (s.encode bc.enc v) ∧ n = (s.encode bc.enc v).length) ∧
    (∀ v rest, s.Valid bc.enc v → s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest)) :=
  compileSer_sound (spec := spec) B.hw h13 bc s B.hW M p o hb H N src hKeep hwN hmax hoN hc

/-- Zero-stack `SerFOKT` serializer certificate for list-free schemas (`s.noList = true`). -/
theorem ser_serFOKT (B : CodecBundle bc w s) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (hNL : s.noList = true) (hV : ∀ v, s.Valid bc.enc v)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (src : Fin numRegs) {Keep : Fin numRegs → Prop}
    (hKeep : ∀ i, Keep i → SerKeepN lenR i)
    (hc : BlockAt p o (compileSerBlock w src lenR s o)) :
    SerFOKT (spec := spec) w M bc.enc p o s.serBlockLen hb src regC lenR Keep t
      (fun v => s.serTD (s.encode bc.enc v).length)
      (fun n ws v => ws = packBits w (s.encode bc.enc v) ∧ n = (s.encode bc.enc v).length) :=
  compileSer_serFOKT (spec := spec) (enc := bc.enc) B.hw h13 s B.hW hNL hV M p o hb src hKeep hc

/-- Zero-stack `Phase.SerOK` + `BlockExitsTouched` (`SerOKT`) certificate for list-free schemas. -/
theorem ser_serOKT (B : CodecBundle bc w s) (hNL : s.noList = true) (hV : ∀ v, s.Valid bc.enc v)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax tS : Nat) (htS : ∀ v : t.denote, 2 * s.serTD (s.encode bc.enc v).length ≤ tS)
    (hc : BlockAt p o (compileSerBlock w regX regLen s o)) :
    SerOKT (spec := spec) w M bc.enc p o s.serBlockLen HB Hmax tS t
      (fun bs v => ∃ k, k < w ∧ bs = s.encode bc.enc v ++ List.replicate k false ∧
        s.decode bc.dec bs = some (v, List.replicate k false)) :=
  compileSer_serOKT (spec := spec) B.hw bc s B.hW hNL hV M p o HB Hmax tS htS hc

/-- Phase-level exact-bit serializer certificate (`SerPhaseOKT`: `Phase.SerHaltPost` +
`BlockExitsTouched`) working uniformly for BOTH `s.serStk = 0` AND stack-buffered `s.serStk > 0`. -/
theorem serPhase_sound (B : CodecBundle bc w s) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o extra HB Hmax tS N : Nat) (P : t.denote → Prop)
    (hP : ∀ v, P v → s.Valid bc.enc v)
    (htS : ∀ v, P v → extra + s.serStk + s.serTD (s.encode bc.enc v).length ≤ tS)
    (hwN : w ≤ N) (hoff : extra + s.serStk ≤ N) (hmax : s.serMaxK ≤ N)
    (hoN : o + s.serPhaseLen ≤ N)
    (hc : BlockAt p o (compileSerPhaseCode w s extra o)) :
    (compileSerPhaseCode w s extra o).length = s.serPhaseLen ∧
    QFree (compileSerPhaseCode w s extra o) ∧
    SmallP N (compileSerPhaseCode w s extra o) ∧
    SerPhaseOKT (spec := spec) w M bc.enc p o s.serPhaseLen extra HB Hmax tS t P
      (fun bs v => bs = s.encode bc.enc v) ∧
    (∀ v rest, s.Valid bc.enc v → s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest)) :=
  compileSerPhase_sound (spec := spec) B.hw bc s B.hW M p o extra HB Hmax tS N P hP htS
    hwN hoff hmax hoN hc

/-- Zero-stack `NSerIT` serializer node for list-free schemas (`s.noList = true`). -/
@[expose] def toNSerIT (B : CodecBundle bc w s) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (hNL : s.noList = true) (hV : ∀ v, s.Valid bc.enc v) (π : List Bool) :
    NSerIT w bc.enc lenR t π :=
  compileSer_nserIT h13 s B.hW hNL hV π

end CodecBundle
end Bundle

end Computational.Proofs.WordRAM.Compile.CodecSchema.Sound
