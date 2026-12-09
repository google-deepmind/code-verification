/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.MacroWord  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.SerI  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.DesCost  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CodecSchema.Sound

/-!
# Touched-address sidecar for Native bit-stream codecs (`Compile/Touched/Native`)

Untrusted sidecar bridging canonical `BlockTouched` / `DetBT` bounds for the `Sig`-generic
`WordRAM/Native/*` bit-stream serializer and deserializer stack from `Compile/CodecSchema/*`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Native

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits wordsFor
  packBits)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp BlobAt Repr ValFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regC)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_pc)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFPreN DesFOKN)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (det_straight)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono set_regs navFrom NavIn navFrom_append navIn_append navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (desRestoreR desRestoreR_safe)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay fixBits fixBits_length layEnc tagPay
  LayOK TagOK)
open Computational.Proofs.WordRAM.Native.Code (BitsAt loopC rdBit rdNat rdFix putD cpBit cpN
  wrConst wrBlob putBit_length wrConst_length wrBlob_length rdFix_length rdNat_length cpBit_length
  cpN_length)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre WrPre WrPost)
open Computational.Proofs.WordRAM.Native.BitsWr (lenR_ne WrInv wrConst_det)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_mono Env CpSt cp_regs cp_congr
  midL rd_mid pb_pre step_det cpN_det)
open Computational.Proofs.WordRAM.Native.SerI (wrConstSeq wrConstSeq_length wrPre_mono wrPre_goto
  NSerPre nserPre_after_post nserPre_after_nav NSerI nserPrefixed nserUnit nserBool nserNat
  nserBase nserProd nserOpt nserSum nwSerPre nwSerPost nwSerPre_length nwSerCode nwSerPre_safe
  nwSerPre_facts nwSerPost_safe SerKeepN nwSer_serFOK_of)
open Computational.Proofs.WordRAM.Native.DesI (NScratch NDesPre NDesPost NDesI bitsAt_frame
  rdPre_prefix LeafQ fixBits_one_bool)
open Computational.Proofs.WordRAM.Native.DesComb (tag_read)
open Computational.Proofs.WordRAM.Native.DesTag (NTagI)
open Computational.Proofs.WordRAM.Native.Des (rdAll LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesFOKN (NwRegs nwCode)
open Computational.Proofs.WordRAM.Native.DesCost (wordsFor_le_self ndesTD ndes_cost)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (InstrTouchedBelow InstrsTouchedBelow
  BlockTouched BlockExitsTouched simple_blockTouched blockExitsTouched_seq_of_left)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DetBT detBT_vac detBT_straight
  detBT_seq detBT_ite_true detBT_ite_false detBT_point detBT_loopK navCode_instrsTouchedBelow
  SerFOKT)

/-! ## 1. Bit-level primitives & Writer leaves (bridged from `CodecSchema.Leaves`) -/

section BitAndWriters

theorem rdBit_instrsTouchedBelow_rC {w B : Nat} {c : RAMCfg numRegs}
    (hw : c.data.regs rWR = w) (hlt : c.data.regs rC + c.data.regs rSB / w < B) :
    InstrsTouchedBelow B (rdBit rC rSB) c :=
  CodecSchema.Leaves.rdBit_touched_rC hw hlt

theorem rdBit_instrsTouchedBelow_rN {w B : Nat} {c : RAMCfg numRegs}
    (hw : c.data.regs rWR = w) (hlt : c.data.regs rN + c.data.regs rSB / w < B) :
    InstrsTouchedBelow B (rdBit rN rSB) c :=
  CodecSchema.Leaves.rdBit_touched_rN hw hlt

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

theorem wrBit_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (o : Nat)
    (hb : BlockAt p o (Native.Code.putBit rC lenR false o)) :
    ∃ g, DetBT (spec := spec) w M p o (Native.Code.putBit rC lenR false o).length
      (fun c => ∃ m0 r0 acc new k, ∃ b : Bool, WrInv w lenR m0 r0 acc new (k + 1) c ∧
        c.data.regs rT = if b then 1 else 0) g
      (fun c c' => ∀ m0 r0 acc new k b, WrInv w lenR m0 r0 acc new (k + 1) c →
        c.data.regs rT = (if b then 1 else 0) → WrInv w lenR m0 r0 acc (new ++ [b]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 11
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) :=
  CodecSchema.Leaves.wrBit_detBT lenR h13 o hb

theorem wrConst_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (b : Bool) (o : Nat)
    (hb : BlockAt p o (wrConst lenR b o)) :
    ∃ g, DetBT (spec := spec) w M p o (wrConst lenR b o).length
      (fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c) g
      (fun c c' => ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [b]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 12
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  obtain ⟨g0, hg0⟩ := wrConst_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hb
  obtain ⟨_, hT⟩ := CodecSchema.Leaves.wrConst_detBT (spec := spec) (w := w) (M := M) (p := p)
    lenR h13 b o hb
  exact ⟨g0, DetBT.of_detB_blockTouched hg0
    ((hT.len_eq (wrConst_length lenR b o).symm).toBlockTouched.mono
      (fun _ _ ⟨_, _, acc, new, _, h⟩ => ⟨acc ++ new, wrPre_mono h.pre (by omega)⟩)
      (fun _ _ _ => le_rfl))⟩

theorem wrConst_blockTouched (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (b : Bool)
    (acc : List Bool) (o : Nat) (hb : BlockAt p o (wrConst lenR b o)) :
    BlockTouched (spec := spec) w M p o (wrConst lenR b o).length (WrPre w lenR acc 1)
      (fun c => c.data.regs rC + wordsFor w (acc.length + 1)) := by
  obtain ⟨_, hg⟩ := CodecSchema.Leaves.wrConst_detBT (spec := spec) (w := w) (M := M) (p := p)
    lenR h13 b o hb
  exact (hg.len_eq (wrConst_length lenR b o).symm).toBlockTouched.mono
    (fun _ _ hc => ⟨acc, hc⟩) (fun _ _ hc => by rw [hc.len])

theorem wrConstSeq_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) :
    ∀ (bs acc : List Bool) (o : Nat), BlockAt p o (wrConstSeq lenR bs o) →
      ∃ g, DetBT (spec := spec) w M p o (12 * bs.length) (WrPre w lenR acc bs.length) g
        (WrPost w lenR acc bs) (16 * bs.length)
        (fun c => c.data.regs rC + wordsFor w (acc.length + bs.length)) :=
  CodecSchema.Leaves.wrConstSeq_detBT lenR h13

theorem wrBlob_blockTouched (lenR : Fin numRegs) (hb_base hp x : Nat) (bs acc : List Bool)
    (o : Nat) (h13 : 13 ≤ lenR.val) (hbk : BlockAt p o (wrBlob lenR o)) :
    BlockTouched (spec := spec) w M p o (wrBlob lenR o).length
      (fun c => WrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
        BlobAt w c.data.mem hb_base hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length))
      (fun c => c.data.regs rC + wordsFor w (acc.length + bs.length)) := by
  obtain ⟨_, hg⟩ := CodecSchema.Leaves.wrBlob_detBT (spec := spec) (w := w) (M := M) (p := p)
    lenR hb_base hp x bs acc o h13 hbk
  exact (hg.len_eq (wrBlob_length lenR o).symm).toBlockTouched

end BitAndWriters

/-! ## 2. Path-based native serializers (`NSerIT` and `nwSer_serFOKT`) -/

section SerI

/-- Touched-address sidecar predicate for a path-based native serializer `S0 : NSerI w enc lenR t π`. -/
@[expose] def NSerIT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (S0 : NSerI w enc lenR t π) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool), BlockAt p o (S0.code o) →
    BlockTouched (spec := spec) w M p o S0.len
      (NSerPre w enc lenR hb H R t v π acc (S0.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length))

theorem NSerIT.detBT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {S0 : NSerI w enc lenR t π} (hT : NSerIT S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool) (hc : BlockAt p o (S0.code o)) :
    ∃ g, DetBT (spec := spec) w M p o S0.len
      (NSerPre w enc lenR hb H R t v π acc (S0.bits v).length) g
      (WrPost w lenR acc (S0.bits v)) (S0.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length)) :=
  let ⟨g, hg⟩ := S0.ok (spec := spec) M p o hb H R v acc hc
  ⟨g, DetBT.of_detB_blockTouched hg (hT M p o hb H R v acc hc)⟩

section Combinators

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

private theorem wrPost_rC_bound {acc bs : List Bool} {n m : Nat} {c c' : RAMCfg numRegs}
    (h13 : 13 ≤ lenR.val) (hq : WrPost w lenR acc bs c c') (h : (acc ++ bs).length + n ≤ acc.length + m) :
    c'.data.regs rC + wordsFor w ((acc ++ bs).length + n) ≤ c.data.regs rC + wordsFor w (acc.length + m) := by
  rw [hq.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm]
  exact Nat.add_le_add_left (wordsFor_mono h) _

theorem blockTouched_after_navSer {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (h13 : 13 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool}
    {m o L : Nat} (hnav : BlockAt p o (navCode π))
    (hrest : BlockExitsTouched (spec := spec) w M p (o + (navCode π).length) L
      (fun c => NSerPre w enc lenR hb H R t v π acc m c ∧ c.data.regs rX = navFrom c.data.mem R π)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m))) :
    BlockTouched (spec := spec) w M p o ((navCode π).length + L)
      (NSerPre w enc lenR hb H R t v π acc m)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m)) := by
  have hSA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCode π) o hnav).mono'
    (Pre' := NSerPre w enc lenR hb H R t v π acc m) (Q' := fun _ _ => True)
    (fun _ hc => MacroWord.Nav.navCode_safe w H hc.fitsH π _ hc.wrPre.one (hc.root ▸ hc.navIn))
    (fun _ _ _ q => q) le_rfl
  have hTA := simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) (navCode π)
    (Pre := NSerPre w enc lenR hb H R t v π acc m)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + m)) hnav
    (MacroWord.navCode_isSimpleAll π)
    (fun _ _ hc => navCode_instrsTouchedBelow π hc.wrPre.one (hc.root ▸ hc.navIn)
      (le_trans hc.hpLeC (Nat.le_add_right _ _)))
  exact (blockExitsTouched_seq_of_left hSA hTA hrest (fun _ _ _ => le_rfl)
    (fun c _ _ hc _ ⟨e1, _⟩ => by
      subst e1; exact ⟨nserPre_after_nav h13 hc, by simp [MacroWord.Nav.navCode_data π c hc.wrPre.one]⟩)).toBlockTouched

theorem nserPrefixed_t {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    {A : NSerI w enc lenR t π} (hA : NSerIT A) : NSerIT (nserPrefixed h13 pre A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstSeq_length lenR pre o)
  obtain ⟨_, h1⟩ := wrConstSeq_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 pre acc o hb1
  obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p (o + 12 * pre.length) hb H R v (acc ++ pre) hb2
  exact (detBT_seq (h1.mono (Pre' := NSerPre w enc lenR hb H R t v π acc (pre ++ A.bits v).length)
      (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (pre ++ A.bits v).length))
      (fun _ hc' => wrPre_mono hc'.wrPre (by simp)) (fun _ _ _ hq => hq)
      (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl) h2
    (fun _ _ hc' hq1 => nserPre_after_post h13 (List.length_append ▸ hc'.wrPre) hc'.root hc'.hpLeC
      hc'.navIn hc'.repr hq1)
    (fun _ _ _ => le_rfl) (fun _ _ _ hq1 => wrPost_rC_bound h13 hq1 (by simp; omega))).toBlockTouched

theorem nserUnit_t (π : List Bool) : NSerIT (nserUnit (S := S) (w := w) (enc := enc) (lenR := lenR) π) :=
  fun _ _ _ _ _ _ _ _ hc => simple_blockTouched [] hc rfl (fun _ _ _ => trivial)

theorem nserBool_t (h13 : 13 ≤ lenR.val) (π : List Bool) :
    NSerIT (nserBool (S := S) (w := w) (enc := enc) h13 π) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨_, h⟩ := CodecSchema.SerSound.compileSerCode_detBT (spec := spec) (enc := enc) (w := w)
    (M := M) (p := p) h13 .bool π o hb H R v acc trivial trivial hc
  exact h.toBlockTouched.mono (fun _ _ c => CodecSchema.SerSound.NSerPreS.ofNSerPre c) (fun _ _ _ => le_rfl)

theorem nserNat_t (h13 : 13 ≤ lenR.val) (π : List Bool) :
    NSerIT (nserNat (S := S) (w := w) (enc := enc) h13 π) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨_, h⟩ := CodecSchema.SerSound.compileSerCode_detBT (spec := spec) (enc := enc) (w := w)
    (M := M) (p := p) h13 .nat π o hb H R v acc trivial trivial hc
  exact h.toBlockTouched.mono (fun _ _ c => CodecSchema.SerSound.NSerPreS.ofNSerPre c) (fun _ _ _ => le_rfl)

theorem nserBase_t (h13 : 13 ≤ lenR.val) (b : S.Base) (π : List Bool) :
    NSerIT (nserBase (S := S) (w := w) (enc := enc) h13 b π) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨_, h⟩ := CodecSchema.SerSound.compileSerCode_detBT (spec := spec) (enc := enc) (w := w)
    (M := M) (p := p) h13 (.blob b (.fixed (enc b v).length)) π o hb H R v acc trivial rfl hc
  exact h.toBlockTouched.mono (fun _ _ c => CodecSchema.SerSound.NSerPreS.ofNSerPre c) (fun _ _ _ => le_rfl)

theorem nserProd_t {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [false])} {B : NSerI w enc lenR u (π ++ [true])}
    (hA : NSerIT A) (hB : NSerIT B) : NSerIT (nserProd h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
  obtain ⟨_, h1⟩ := hA.detBT (spec := spec) M p o hb H R v.1 acc hb1
  obtain ⟨_, h2⟩ := hB.detBT (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
  exact (detBT_seq (h1.mono
      (Pre' := NSerPre w enc lenR hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
      (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v.1 ++ B.bits v.2).length))
      (fun _ hc' => let ⟨_, _, hxH, hr1, _⟩ := hc'.repr
        ⟨wrPre_mono hc'.wrPre (by simp), hc'.root, hc'.hpLeC,
          navIn_append _ _ _ _ false hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr1⟩)
      (fun _ _ _ hq => hq) (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl) h2
    (fun _ _ hc' hq1 => let ⟨_, _, hxH, _, hr2⟩ := hc'.repr
      nserPre_after_post h13 (List.length_append ▸ hc'.wrPre) hc'.root hc'.hpLeC
        (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
        (by rw [navFrom_append]; simpa using hr2) hq1)
    (fun _ _ _ => le_rfl) (fun _ _ _ hq1 => wrPost_rC_bound h13 hq1 (by simp; omega))).toBlockTouched

private theorem nserBitArm_detBT {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (b dir : Bool)
    {A : NSerI w enc lenR u (π ++ [dir])} (hA : NSerIT A)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {o : Nat} (hb H R : Nat) (v : t.denote) (a : u.denote) (acc : List Bool)
    (hbArm : BlockAt p o (wrConst lenR b o ++ A.code (o + 12)))
    (hstep : ∀ c, NSerPre w enc lenR hb H R t v π acc (1 + (A.bits a).length) c →
      NavIn c.data.mem H R (π ++ [dir]) ∧
        Repr w enc hb H c.data.mem u a (navFrom c.data.mem R (π ++ [dir]))) :
    ∃ g, DetBT (spec := spec) w M p o (12 + A.len)
      (NSerPre w enc lenR hb H R t v π acc (1 + (A.bits a).length)) g (fun _ _ => True)
      (16 + A.time a)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length))) := by
  obtain ⟨hE1, hE2⟩ := blockAt_app hbArm (wrConst_length lenR b o)
  obtain ⟨_, h1⟩ := CodecSchema.Leaves.wrConst_detBT (spec := spec) (w := w) (M := M) (p := p)
    lenR h13 b o hE1
  obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p (o + 12) hb H R a (acc ++ [b]) hE2
  exact ⟨_, (detBT_seq (h1.mono (Pre' := NSerPre w enc lenR hb H R t v π acc (1 + (A.bits a).length))
      (Q' := WrPost w lenR acc [b])
      (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
      (fun _ hc' => ⟨acc, wrPre_mono hc'.wrPre (by omega)⟩)
      (fun _ _ hc' hq => hq acc (wrPre_mono hc'.wrPre (by omega)))
      (fun _ _ hc' => by rw [hc'.wrPre.len]; exact Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl) h2
    (fun c _ hc' hq1 => let ⟨hni, hr⟩ := hstep c hc'
      nserPre_after_post h13 (show WrPre w lenR acc ([b].length + (A.bits a).length) c from hc'.wrPre)
        hc'.root hc'.hpLeC hni hr hq1)
    (fun _ _ _ => le_rfl) (fun _ _ _ hq1 => wrPost_rC_bound h13 hq1 (by simp; omega))).mono
    (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl⟩

theorem nserOpt_t {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [false])} (hA : NSerIT A) : NSerIT (nserOpt h13 A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hite⟩ := blockAt_app hc rfl
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  cases v with
  | none =>
      obtain ⟨_, h0⟩ := CodecSchema.Leaves.wrConst_detBT (spec := spec) (w := w) (M := M) (p := p)
        lenR h13 false _ hT
      have hI := detBT_ite_true (.eq rX rZ) hbr hj
        ((h0.len_eq (wrConst_length lenR false _).symm).mono (Pre' := WrPre w lenR acc 1)
          (Q' := fun _ _ => True) (B' := fun c => c.data.regs rC + wordsFor w (acc.length + 1))
          (fun _ h => ⟨acc, h⟩) (fun _ _ _ _ => trivial) (fun _ _ h => by rw [h.len]) le_rfl)
        (Pre := fun c => NSerPre w enc lenR hb H R (.opt t) none π acc 1 c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + 1))
        (fun _ _ ⟨hc', hX⟩ => by simp [condHolds, hX, show navFrom _ R π = 0 from hc'.repr, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => wrPre_goto _ hc'.wrPre) (fun _ _ _ => le_rfl)
      exact blockTouched_after_navSer h13 hnav
        (hI.len_eq (by simp [wrConst_length, A.code_length])).toBlockExitsTouched
  | some a =>
      obtain ⟨_, hArm⟩ := nserBitArm_detBT (spec := spec) (M := M) (t := .opt t) h13 true false hA
        hb H R (some a) a acc hE (fun _ hc' => let ⟨_, _, hxH, hr⟩ := hc'.repr
          ⟨navIn_append _ _ _ _ false hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)
      have hI := detBT_ite_false (.eq rX rZ) hbr hj (hArm.len_eq (by simp [wrConst_length, A.code_length]))
        (Pre := fun c => NSerPre w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length) c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        (fun _ _ ⟨hc', hX⟩ => by
          have := hc'.repr.1; simp only [condHolds, hX, hc'.wrPre.zero, decide_eq_false_iff_not]; omega)
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)
      exact blockTouched_after_navSer h13 hnav (by
        simpa [nserOpt, Nat.add_comm 1] using
          (hI.len_eq (len' := 12 + A.len + 2 + 12) (by simp [wrConst_length, A.code_length])).toBlockExitsTouched)

theorem nserSum_t {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [true])} {B : NSerI w enc lenR u (π ++ [true])}
    (hA : NSerIT A) (hB : NSerIT B) : NSerIT (nserSum h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hL, hite⟩ := blockAt_app (show BlockAt p (o + (navCode π).length)
    ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1)
      (fun o' => wrConst lenR true o' ++ B.code (o' + 12))
      (fun o' => wrConst lenR false o' ++ A.code (o' + 12))) from hrest) rfl
  rw [Nat.add_assoc] at hite; obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  set mBits : Nat := match v with | .inl a => 1 + (A.bits a).length | .inr b => 1 + (B.bits b).length
  have hLoad := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.load rT rX] _
    (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hL
    (fun _ _ => by simp [SafeAll, Safe])
    (fun c ⟨hc', hX⟩ => by
      have hxH : navFrom c.data.mem R π + 2 ≤ H := by cases v <;> exact hc'.repr.2.2.1
      have hHC := hc'.hpLeC; simp [InstrsTouchedBelow, InstrTouchedBelow, hX]; omega)) (rfl : _ = 1)
  have hneLT : lenR ≠ rT := lenR_ne h13 (by decide)
  have hMid : ∀ c, NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c →
      c.data.regs rX = navFrom c.data.mem R π →
      NSerPre w enc lenR hb H R (.sum t u) v π acc mBits (execs [RAMInstr.load rT rX] c) ∧
        (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R π) := fun c hc' hX =>
    ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one], by simp [exec, hc'.wrPre.zero],
      by simp [exec, hc'.wrPre.wr], by simpa [exec] using hc'.wrPre.words,
      by simp [exec, hneLT, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
      by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC, by simpa [exec] using hc'.navIn,
      by simpa [exec] using hc'.repr⟩, by simp [exec, hX]⟩
  have hFinish : ∀ {tI : Nat} {gI}, DetBT (spec := spec) w M p (o + (navCode π).length + 1)
      (12 + B.len + 2 + (12 + A.len)) (fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧
        c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) gI (fun _ _ => True) tI
      (fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) →
      BlockTouched (spec := spec) w M p o ((nserSum h13 A B).len)
        (NSerPre w enc lenR hb H R (.sum t u) v π acc ((nserSum h13 A B).bits v).length)
        (fun c => c.data.regs rC + wordsFor w (acc.length + ((nserSum h13 A B).bits v).length)) :=
    fun hI => blockTouched_after_navSer h13 hnav (by
      have hLI := detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hMid c hc' hX)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec, mBits])
      cases v <;> simpa [nserSum, mBits, Nat.add_comm 1, Nat.add_assoc] using hLI.toBlockExitsTouched)
  cases v with
  | inl a =>
      obtain ⟨_, hArm⟩ := nserBitArm_detBT (spec := spec) (M := M) (t := .sum t u) h13 false true hA
        hb H R (.inl a) a acc hT (fun _ hc' => let ⟨_, _, hxH, _, hr⟩ := hc'.repr
          ⟨navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)
      exact hFinish ((detBT_ite_true (.eq rT rZ) hbr hj (hArm.len_eq (by simp [wrConst_length, A.code_length]))
        (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc mBits c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits))
        (fun _ _ ⟨hc', hT0⟩ => by simp [condHolds, hT0, hc'.repr.2.2.2.1, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)).len_eq
        (by simp [wrConst_length, A.code_length, B.code_length]))
  | inr b =>
      obtain ⟨_, hArm⟩ := nserBitArm_detBT (spec := spec) (M := M) (t := .sum t u) h13 true true hB
        hb H R (.inr b) b acc hE (fun _ hc' => let ⟨_, _, hxH, _, hr⟩ := hc'.repr
          ⟨navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)
      exact hFinish ((detBT_ite_false (.eq rT rZ) hbr hj (hArm.len_eq (by simp [wrConst_length, B.code_length]))
        (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc mBits c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits))
        (fun _ _ ⟨hc', hT0⟩ => by simp [condHolds, hT0, hc'.repr.2.2.2.1, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)).len_eq
        (by simp [wrConst_length, A.code_length, B.code_length]))

end Combinators

/-- **`nwSerCode S0` meets `MacroWord.SerFOKT`** whenever `NSerIT S0` holds. -/
theorem nwSer_serFOKT_of {S : Sig} {w : Nat} (hw : 0 < w)
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {t : Ty S} (S0 : NSerI w enc lenR t []) (hS0 : NSerIT S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (src : Fin numRegs) {Keep : Fin numRegs → Prop}
    (hKeep : ∀ i, Keep i → SerKeepN lenR i) {tS : t.denote → Nat}
    (htS : ∀ v, 5 + S0.time v + 5 ≤ tS v) {Out : Nat → List Nat → t.denote → Prop}
    (hOut : ∀ v, Out (S0.bits v).length (packBits w (S0.bits v)) v)
    (hc : BlockAt p o (nwSerCode S0 src o)) :
    SerFOKT (spec := spec) w M enc p o (5 + S0.len + 5) hb src regC lenR Keep t tS Out := by
  refine ⟨nwSer_serFOK_of hw h13 S0 M p o hb src hKeep htS hOut hc, fun v => ?_⟩
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwSerPre_length w src lenR)
  obtain ⟨hbS, hbE⟩ := blockAt_app hrest (S0.code_length (o + 5))
  rw [show o + 5 + S0.len = o + (5 + S0.len) by omega] at hbE
  refine (detBT_point (spec := spec) (w := w) (M := M) (p := p) (len := 5 + S0.len + 5)
    (Codec.SerFPre w enc hb src regC (tS v) t v) (fun _ _ => True)
    (fun c => c.data.regs regC + tS v) (t := 5 + S0.time v + 5) (fun c0 _ hpre => ?_)).elim
      fun _ hg => hg.toBlockTouched
  set B₀ := c0.data.regs regC + tS v; set d0 := execs (nwSerPre w src lenR) c0
  obtain ⟨m1, rR1, rONE1, rZ1, rWR1, rL1, ro1⟩ := nwSerPre_facts w src lenR h13 c0
  have rHp1 : d0.data.regs regHp = c0.data.regs regHp :=
    ro1 regHp (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
  have rC1 : d0.data.regs rC = c0.data.regs regC :=
    ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
  have hbt := S0.bits_le_time v; have htSv := htS v; have hwf := wordsFor_le_self w (S0.bits v).length
  have hW0 : SpecG.WordsAt d0.data.mem (d0.data.regs rC) (packBits w []) := fun _ hk => by
    have hk' := packBits_length hw [] ▸ hk
    simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)] at hk'
  have hMidPre : NSerPre w enc lenR hb (d0.data.regs regHp) (d0.data.regs rR) t v [] [] (S0.bits v).length d0 :=
    ⟨⟨hw, rONE1, rZ1, rWR1, hW0, rL1, by rw [rC1]; exact fits_mono hpre.2.2 (by simp; omega)⟩,
      rfl, by rw [rHp1, rC1]; exact hpre.2.1, trivial, by rw [rHp1, m1, rR1]; exact hpre.1⟩
  have hD1 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPre w src lenR) o hbP
    (Pre := fun c => c = c0) (B := fun _ => B₀) (fun c ec => ec ▸ nwSerPre_safe hw src lenR c0)
    (fun _ _ => CodecSchema.Leaves.instrsTouchedBelow_of_noMem _ _ rfl _)
  obtain ⟨_, hM0⟩ := hS0.detBT (spec := spec) M p (o + 5) hb (d0.data.regs regHp) (d0.data.regs rR) v [] hbS
  have h12 := detBT_seq hD1 (hM0.mono (Pre' := fun c => c = d0) (B' := fun _ => B₀)
      (fun c ec => ec ▸ hMidPre) (fun _ _ _ hq => hq)
      (fun c _ ec => by subst c; rw [rC1, List.length_nil, Nat.zero_add]; omega) le_rfl)
    (fun _ _ ec _ => ec ▸ rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have hE := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPost lenR) _ hbE
    (Pre := fun d => d.data.regs rWR = w ∧ d.data.regs rC = c0.data.regs regC ∧ d.data.regs lenR = (S0.bits v).length)
    (B := fun _ => B₀)
    (fun d ⟨hw', hC', hL'⟩ => nwSerPost_safe hw lenR h13 d hw' (by rw [hC', hL']; exact fits_mono hpre.2.2 (by omega)))
    (fun _ _ => CodecSchema.Leaves.instrsTouchedBelow_of_noMem _ _ rfl _)
  have h123 := detBT_seq h12 hE (fun _ _ ec ⟨_, hq⟩ => by
      subst ec
      exact ⟨(hq.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (lenR_ne h13 (by decide)).symm).trans rWR1,
        (hq.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (lenR_ne h13 (by decide)).symm).trans rC1, by simpa using hq.1⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  exact ⟨_, (h123.len_eq (by simp [nwSerPre, nwSerPost])).mono (fun _ h => h)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (by simp [nwSerPre, nwSerPost])⟩

/-- **`nwSerCode S0` meets `MacroWord.SerFOKT` with exact `packBits` output.** -/
theorem nwSer_serFOKT {S : Sig} {w : Nat} (hw : 0 < w)
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {t : Ty S} (S0 : NSerI w enc lenR t []) (hS0 : NSerIT S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (src : Fin numRegs) (hc : BlockAt p o (nwSerCode S0 src o)) :
    SerFOKT (spec := spec) w M enc p o (5 + S0.len + 5) hb src regC lenR (SerKeepN lenR) t
      (fun v => 5 + S0.time v + 5) (fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length) :=
  nwSer_serFOKT_of hw h13 S0 hS0 M p o hb src (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hc

end SerI

/-! ## 3. Reader leaves (bridged from `CodecSchema.Leaves`) & `cpN_detBT` -/

section Readers

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

theorem rdFix_blockTouched (k n o : Nat) (hk : k ≤ w) (hn : n < 2 ^ k)
    (hb : BlockAt p o (rdFix k o)) :
    BlockTouched (spec := spec) w M p o (rdFix k o).length (RdPre w (fixBits k n))
      (fun c => c.data.regs rC + (c.data.regs rSB + (fixBits k n).length) / w + 1) := by
  obtain ⟨_, hg⟩ := CodecSchema.Leaves.rdFix_detBT (spec := spec) (w := w) (M := M) (p := p) k n o hk hn hb
  simpa [fixBits_length] using (hg.len_eq (rdFix_length k o).symm).toBlockTouched

theorem rdNat_blockTouched (n o : Nat) (hb : BlockAt p o (rdNat o)) :
    BlockTouched (spec := spec) w M p o (rdNat o).length (RdPre w (BitCodec.encode n))
      (fun c => c.data.regs rC + (c.data.regs rSB + (BitCodec.encode n).length) / w + 1) :=
  let ⟨_, hg⟩ := CodecSchema.Leaves.rdNat_detBT (spec := spec) (w := w) (M := M) (p := p) n o hb
  (hg.len_eq (rdNat_length o).symm).toBlockTouched

theorem cpN_detBT {T : List Bool} {d : MainSecurity.RAMData numRegs} (hE : Env w T d)
    (n k : Nat) (hk : n + k ≤ T.length) (o : Nat) (hb : BlockAt p o (cpN o)) :
    ∃ g, DetBT (spec := spec) w M p o (cpN o).length
      (fun c => CpSt w T d n c ∧ c.data.regs rN = k) g
      (fun _ c' => CpSt w T d (n + k) c') (k * 23 + 1)
      (fun _ => d.regs regHp + (1 + wordsFor w T.length)) := by
  obtain ⟨g0, hg0⟩ := cpN_det (spec := spec) (M := M) (p := p) hE n k hk o hb
  obtain ⟨hbr, hj, hbody⟩ := Computational.Proofs.WordRAM.Native.BitsRdAux.loopC_parts
    (show BlockAt p o (loopC (.eq rN rZ) o (fun o' => cpBit o' ++ [RAMInstr.bin RAMBinOp.sub rN rN rONE])) from hb)
  set B₀ := d.regs regHp + (1 + wordsFor w T.length)
  have hB : ∀ j, ∃ gB, DetBT (spec := spec) w M p (o + 1)
      (cpBit (o + 1) ++ [RAMInstr.bin .sub rN rN rONE]).length
      (fun c => j + 1 ≤ k ∧ CpSt w T d (n + k - (j + 1)) c ∧ c.data.regs rN = j + 1) gB
      (fun _ c' => j ≤ k ∧ CpSt w T d (n + k - j) c' ∧ c'.data.regs rN = j) 21 (fun _ => B₀) := by
    intro j
    by_cases hjk : j + 1 ≤ k
    swap
    · exact ⟨id, (detBT_vac (o + 1) _ 21 id (fun _ _ => False) _).mono
        (fun _ h => hjk h.1) (fun _ _ h _ => (hjk h.1).elim) (fun _ _ _ => le_rfl) le_rfl⟩
    · have hm : n + k - (j + 1) < T.length := by omega
      have hx : T[n + k - (j + 1)]? = some T[n + k - (j + 1)] := List.getElem?_eq_getElem hm
      have hst : BlockAt p (o + 1) (rdBit rC rSB ++ putD (o + 1 + 8)) := by simpa [cpBit] using hbody.left
      have hA := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (rdBit rC rSB) (o + 1)
        (Pre := CpSt w T d (n + k - (j + 1))) (B := fun _ => B₀) hst.left
        (fun _ hc => by simpa [midL] using (rd_mid hE false hx hc).1)
        (fun c hc => by
          obtain ⟨_, _, hw, hC, _⟩ := cp_regs hE hc; have := hE.below
          have := Nat.div_le_div_right (c := w) (show d.regs rSB + (n + k - (j + 1)) ≤ d.regs rSB + T.length by omega)
          exact rdBit_instrsTouchedBelow_rC hw (by rw [hC, hc.2.2.1]; simp only [B₀]; omega))
      obtain ⟨_, hP⟩ := CodecSchema.Leaves.putBit_detBT (spec := spec) (w := w) (M := M) (p := p)
        regHp rI true ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ (o + 1 + 8) hst.right
      have hAP := detBT_seq hA hP (fun _ _ hc _ => ⟨_, _, by simpa [midL] using pb_pre hE false hx hc⟩)
        (fun _ _ _ => le_rfl) (fun c _ hc _ => by
          have hp_pb := pb_pre hE false hx hc
          obtain ⟨-, -, -, -, -, hR⟩ := rd_mid hE false hx hc
          obtain ⟨_, _, _, _, hH⟩ := cp_regs hE hc
          have hR' : (execs (rdBit rC rSB) c).data.regs regHp = c.data.regs regHp := by
            simpa [midL] using hR regHp (by decide) (by decide) (by decide) (by decide)
          have hI' : (execs (rdBit rC rSB) c).data.regs rI = n + k - (j + 1) := by
            have := hp_pb.len; simp only [midL, Bool.false_eq_true, ↓reduceIte, List.append_nil] at this
            rw [this, List.length_take]; omega
          rw [hR', hH, hI']; have := wordsFor_mono (w := w) (show n + k - (j + 1) + 1 ≤ T.length by omega)
          simp only [↓reduceIte, B₀]; omega)
      obtain ⟨_, hS0⟩ := step_det (spec := spec) (M := M) (p := p) hE false (n + k - (j + 1)) _
        hx (o + 1) (o + 1 + 8) (by simp) (by simpa [midL] using hst)
      have hS := DetBT.of_detB_blockTouched
        (DetB.len_eq hS0 (by simp [cpBit_length, midL, putD, putBit_length] : _ = (cpBit (o + 1)).length))
        ((hAP.len_eq (by simp [cpBit_length, putBit_length] : _ = (cpBit (o + 1)).length)).toBlockTouched)
      have hSub := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.bin .sub rN rN rONE] (o + 1 + (cpBit (o + 1)).length) hbody.right
        (Pre := fun c => CpSt w T d (n + k - (j + 1) + 1) c ∧ c.data.regs rN = j + 1) (B := fun _ => B₀)
        (fun c ⟨hcp, hN⟩ => by
          simp only [SafeAll, Safe, RAMBinOp.eval, (cp_regs hE hcp).1, hN, Nat.add_sub_cancel, and_true]
          exact fits_mono hE.bfit (by omega)) (fun _ _ => ⟨trivial, trivial⟩)
      have h12 := (detBT_seq (hS.mono
          (Pre' := fun c => j + 1 ≤ k ∧ CpSt w T d (n + k - (j + 1)) c ∧ c.data.regs rN = j + 1)
          (Q' := fun _ c' => CpSt w T d (n + k - (j + 1) + 1) c' ∧ c'.data.regs rN = j + 1)
          (B' := fun _ => B₀) (fun _ h => h.2.1)
          (fun _ _ h hq => ⟨hq.1, by simpa using hq.2.trans h.2.2⟩) (fun _ _ _ => le_rfl) le_rfl)
        hSub (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).len_eq
          (len' := (cpBit (o + 1) ++ [RAMInstr.bin .sub rN rN rONE]).length) (by simp [cpBit_length])
      exact ⟨_, h12.mono (fun _ h => h) (fun _ _ _ ⟨hq1, _⟩ =>
        ⟨by omega, (show n + k - (j + 1) + 1 = n + k - j by omega) ▸
          cp_congr hq1.1 (by simp [exec]) (fun i hi => by simp [exec, hi]),
          by simp [exec, RAMBinOp.eval, (cp_regs hE hq1.1).1, hq1.2]⟩) (fun _ _ _ => le_rfl) le_rfl⟩
  obtain ⟨_, hL⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p) (fun _ => 21)
    (.eq rN rZ) (fun j c => j ≤ k ∧ CpSt w T d (n + k - j) c ∧ c.data.regs rN = j)
    (fun c => c.data.regs rN) B₀ hbr hj (fun _ _ _ h => h)
    (fun _ _ ⟨_, hcp, hN⟩ => by simp [condHolds, hN, (cp_regs hE hcp).2.1])
    (fun _ _ _ ⟨_, hcp, hN⟩ => by simp [condHolds, hN, (cp_regs hE hcp).2.1])
    (fun _ _ h => h.2.2) hB k
  exact ⟨g0, DetBT.of_detB_blockTouched hg0 ((hL.mono (fun _ h => ⟨le_rfl, by simpa using h.1, h.2⟩)
    (fun _ _ _ h => by simpa using h.2.1) (fun _ _ _ => le_rfl) le_rfl).len_eq
    (by simp [cpN_length, cpBit_length])).toBlockTouched⟩

end Readers

/-! ## 4. Native deserializers (bridged from `CodecSchema.Sound`) -/

section Des

variable {S : Sig}

/-- Touched-address sidecar predicate for a native layout deserializer `D : NDesI w enc L`. -/
@[expose] def NDesIT {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {L : Lay t} (D : NDesI w enc L) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote), LayOK enc L v → ValFitsW w enc t v → BlockAt p o (D.code o) →
    BlockTouched (spec := spec) w M p o D.len
      (NDesPre w (layEnc enc L v) (D.alloc v)) (fun c => c.data.regs regHp + D.alloc v)

/-- Touched-address sidecar predicate for a native tag-chain walker `B : NTagI w enc T`. -/
@[expose] def NTagIT {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {T : TagLay t} (B : NTagI w enc T) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote), TagOK enc T v → ValFitsW w enc t v → BlockAt p o (B.code o) →
    BlockTouched (spec := spec) w M p o B.len
      (fun c => NDesPre w (tagPay enc T v) (B.alloc v) c ∧ c.data.regs rD = T.idx v ∧ Fits w (T.idx v))
      (fun c => c.data.regs regHp + B.alloc v)

theorem NDesIT.detBT {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {L : Lay t} {D : NDesI w enc L} (hD : NDesIT D) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o : Nat) (v : t.denote) (hl : LayOK enc L v)
    (hv : ValFitsW w enc t v) (hc : BlockAt p o (D.code o)) :
    ∃ g, DetBT (spec := spec) w M p o D.len (NDesPre w (layEnc enc L v) (D.alloc v)) g
      (NDesPost w enc t v (layEnc enc L v) (D.alloc v)) (D.time v)
      (fun c => c.data.regs regHp + D.alloc v) :=
  let ⟨g, hg⟩ := D.ok (spec := spec) M p o v hl hv hc
  ⟨g, DetBT.of_detB_blockTouched hg (hD M p o v hl hv hc)⟩

theorem NTagIT.detBT {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {T : TagLay t} {B : NTagI w enc T} (hB : NTagIT B) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o : Nat) (v : t.denote) (hl : TagOK enc T v)
    (hv : ValFitsW w enc t v) (hc : BlockAt p o (B.code o)) :
    ∃ g, DetBT (spec := spec) w M p o B.len
      (fun c => NDesPre w (tagPay enc T v) (B.alloc v) c ∧ c.data.regs rD = T.idx v ∧ Fits w (T.idx v))
      g (NDesPost w enc t v (tagPay enc T v) (B.alloc v)) (B.time v)
      (fun c => c.data.regs regHp + B.alloc v) :=
  let ⟨g, hg⟩ := B.ok (spec := spec) M p o v hl hv hc
  ⟨g, DetBT.of_detB_blockTouched hg (hB M p o v hl hv hc)⟩

section LeavesAndNodes

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

theorem leaf_blockTouched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {t : Ty S} (v : t.denote) (bs : List Bool) (n tR lr : Nat) (k : Fin numRegs)
    (R : List (RAMInstr numRegs)) (hlr : R.length = lr) (o : Nat)
    {gR : RAMCfg numRegs → RAMCfg numRegs}
    (hR : DetBT (spec := spec) w M p o lr (NDesPre w bs n) gR (LeafQ w enc t v bs n k) tR
      (fun c => c.data.regs regHp + n))
    (hc : BlockAt p o (R ++ [.store rR k])) :
    BlockTouched (spec := spec) w M p o (lr + 1) (NDesPre w bs n) (fun c => c.data.regs regHp + n) := by
  obtain ⟨-, hS⟩ := blockAt_app hc hlr
  have hD := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.store rR k] _
    (Pre := fun d => d.data.regs rR < d.data.regs regHp) (B := fun d => d.data.regs regHp) hS
    (fun _ _ => by simp [SafeAll, Safe]) (fun _ hlt => by simp [InstrsTouchedBelow, InstrTouchedBelow, hlt])
  exact (detBT_seq hR hD
    (fun _ _ hpre ⟨_, _, _, _, hRegs⟩ => by rw [hRegs rR (by decide) (by decide)]; have := hpre.Rhp; omega)
    (fun _ _ _ => le_rfl) (fun _ _ _ ⟨hHp, _⟩ => by omega)).toBlockTouched

/-- Generic tagged-arm touched helper (shared by `ndesOpt`, `ndesSum`, and `ntagCons`). -/
theorem arm_coreQ_BT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {t : Ty S} (a : t.denote) (bs0 bsA : List Bool) (nA lA tA : Nat)
    (gA : RAMCfg numRegs → RAMCfg numRegs) (P : List (RAMInstr numRegs)) (lp j o : Nat)
    (c0 c1 : RAMCfg numRegs) {Q : RAMCfg numRegs → Prop} (hPl : P.length = lp) (hPb : BlockAt p o P)
    (hA : DetBT (spec := spec) w M p (o + lp) lA (fun c => NDesPre w bsA nA c ∧ Q c) gA
      (NDesPost w enc t a bsA nA) tA (fun c => c.data.regs regHp + nA))
    (hRb : BlockAt p (o + lp + lA) desRestoreR) (hpre0 : NDesPre w (bs0 ++ bsA) (j + 2 + nA) c0)
    (hsafeP : SafeAll w P c1) (htchP : InstrsTouchedBelow (c0.data.regs regHp + (j + 2 + nA)) P c1)
    (hP_rR : (execs P c1).data.regs rR = c0.data.regs regHp + j)
    (hP_hp : (execs P c1).data.regs regHp = c0.data.regs regHp + (j + 2))
    (hP_sb : (execs P c1).data.regs rSB = c0.data.regs rSB + bs0.length)
    (hP_regs : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → (execs P c1).data.regs i = c0.data.regs i)
    (hP_mem : ∀ x, x ≠ c0.data.regs rR → (x < c0.data.regs regHp ∨ c0.data.regs regHp + (j + 2) ≤ x) →
      (execs P c1).data.mem x = c0.data.mem x) (hQ : Q (execs P c1)) :
    ∃ g, DetBT (spec := spec) w M p o (lp + (lA + 2)) (fun c => c = c1) g
      (fun _ _ => True) (lp + (tA + 2)) (fun _ => c0.data.regs regHp + (j + 2 + nA)) := by
  set B₀ := c0.data.regs regHp + (j + 2 + nA) with hB₀
  obtain ⟨hw, h1, h0, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre0
  have hbA := ((Computational.Proofs.WordRAM.Native.Bits.bitsAt_append (xs := bs0) (ys := bsA)).mp hbits).2
  simp only [List.length_append] at hsR hfitS hfitH
  have hdiv : (c0.data.regs rSB + bs0.length + bsA.length) / w =
      (c0.data.regs rSB + (bs0.length + bsA.length)) / w := by rw [Nat.add_assoc]
  set c2 := execs P c1
  have hDP := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) P o
    (Pre := fun c => c = c1) (B := fun _ => B₀) hPb (fun c ec => ec ▸ hsafeP) (fun c ec => ec ▸ htchP)) hPl
  have r2C := hP_regs rC (by decide) (by decide) (by decide)
  have hpreA : NDesPre w bsA nA c2 :=
    ⟨hw, (hP_regs rONE (by decide) (by decide) (by decide)).trans h1,
      (hP_regs rZ (by decide) (by decide) (by decide)).trans h0,
      (hP_regs rWR (by decide) (by decide) (by decide)).trans hwr,
      by rw [r2C, hP_sb]; exact bitsAt_frame hw (fun x hx => hP_mem x (by omega) (Or.inl (by omega))) hbA,
      by rw [r2C, hP_sb, hP_rR]; omega, by rw [hP_rR, hP_hp]; omega,
      by rw [r2C, hP_sb]; exact fits_mono hfitS (by omega), by rw [hP_hp]; exact fits_mono hfitH (by omega)⟩
  refine detBT_point _ _ _ (fun c0' hpc e1 => ?_)
  have hpc2 : c2.pc = o + lp := by simp [c2, execs_pc, ← e1, hpc, hPl]
  obtain ⟨_, ⟨⟨_, _, _, _, regsA⟩, _⟩, -⟩ := hA.facts hpc2 ⟨hpreA, hQ⟩
  set c3 := gA c2
  have r3R : c3.data.regs rR = c0.data.regs regHp + j := by rw [regsA rR (by decide) (by decide), hP_rR]
  have c3ONE : c3.data.regs rONE = 1 := by
    rw [regsA rONE (by decide) (by decide), hP_regs rONE (by decide) (by decide) (by decide), h1]
  have hDR := detBT_straight (spec := spec) (w := w) (M := M) (p := p) desRestoreR (o + lp + lA)
    (Pre := fun c => c = c3) (B := fun _ => B₀) hRb
    (fun c ec => ec ▸ desRestoreR_safe c3 c3ONE (by rw [r3R]; exact fits_mono hfitH (by omega)))
    (fun c ec => by
      subst c; simp +decide [desRestoreR, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
        RAMBinOp.eval, r3R, c3ONE, hB₀]; omega)
  have h24 := detBT_seq (hA.mono (Pre' := fun c => c = c2) (B' := fun _ => B₀)
      (fun c ec => ec ▸ ⟨hpreA, hQ⟩) (fun _ _ _ hq => hq)
      (fun c _ ec => by subst c; rw [hP_hp]; simp only [hB₀]; omega) le_rfl)
    hDR (fun _ _ ec _ => by rw [ec]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have h14 := detBT_seq (hDP.mono (Pre' := fun c => c = c0') (Q' := fun _ _ => True)
      (fun c ec => ec.trans e1) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl)
    h24 (fun _ _ ec _ => by rw [ec, e1]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  exact ⟨_, DetBT.len_eq (h14.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ => le_rfl) (by simp [desRestoreR, hPl])) (by simp [desRestoreR])⟩

theorem tag_read_BT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (b : Bool) (bs : List Bool) (n o : Nat) (c0 : RAMCfg numRegs)
    (hpc : c0.pc = o) (hpre : NDesPre w (b :: bs) n c0) (hRd : BlockAt p o (rdFix 1 o)) :
    ∃ g, DetBT (spec := spec) w M p o 16 (fun c => c = c0) g (fun _ _ => True) (16 * 1 + 8)
        (fun _ => c0.data.regs regHp + n) ∧
      (g c0).pc = o + 16 ∧ (g c0).data.regs rN = (if b then 1 else 0) ∧
      (g c0).data.regs rSB = c0.data.regs rSB + 1 ∧ (g c0).data.mem = c0.data.mem ∧
      ∀ i, ¬ NScratch i → (g c0).data.regs i = c0.data.regs i := by
  obtain ⟨g, hD0, hpc1, r1N, r1SB, m1, r1o⟩ :=
    tag_read (spec := spec) (M := M) (p := p) (rdAll w) b bs n o c0 hpc hpre hRd
  have hTB := rdFix_blockTouched (spec := spec) (w := w) (M := M) (p := p) 1
    (if b then 1 else 0) o hpre.wpos (by cases b <;> decide) hRd
  rw [fixBits_one_bool, rdFix_length] at hTB
  exact ⟨g, DetBT.of_detB_blockTouched hD0 (hTB.mono (Pre' := fun c => c = c0)
    (B' := fun _ => c0.data.regs regHp + n) (fun _ _ ec => ec ▸ rdPre_prefix (xs := [b]) (ys := bs) hpre)
    (fun c _ ec => by
      subst c; have := hpre.sR; have := hpre.Rhp
      have := Nat.div_le_div_right (c := w) (show c0.data.regs rSB + 1 ≤ c0.data.regs rSB + (b :: bs).length by simp)
      simp only [List.length_singleton]; omega)), hpc1, r1N, r1SB, m1, r1o⟩

end LeavesAndNodes

/-- **Every `Native.Des.ndes` layout deserializer satisfies `NDesIT`** (bridged from `CodecSchema.Sound`). -/
theorem ndes_t (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    ∀ {t : Ty S} (L : Lay t) (hL : LayW w L), NDesIT (ndes w enc hw L hL) :=
  fun L hL _ _ _ _ M p o v hl hv hc =>
    (CodecSchema.Sound.ndes_touched (enc := enc) hw L hL M p o v hl hv hc).choose_spec.toBlockTouched

/-- **Every `Native.Des.ntag` tag-chain walker satisfies `NTagIT`** (bridged from `CodecSchema.Sound`). -/
theorem ntag_t (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T), NTagIT (ntag w enc hw T hT) :=
  fun T hT _ _ _ _ M p o v hl hv hc =>
    (CodecSchema.Sound.ntag_touched (enc := enc) hw T hT M p o v hl hv hc).choose_spec.toBlockTouched

/-- `QueryGN.DesFOKN` paired with `BlockTouched` (`< c.data.regs regHp + tD bs.length`). -/
@[expose] def DesFOKNT {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len hb : Nat) (inp off inLen dstR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (tD : Nat → Nat) (In : List Bool → t.denote → Prop) : Prop :=
  DesFOKN (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD In ∧
  ∀ pre bs v, In bs v → BlockTouched (spec := spec) w M p o len
    (DesFPreN w hb inp off inLen (tD bs.length) pre bs) (fun c => c.data.regs regHp + tD bs.length)

/-- **`nwCode D` meets `DesFOKNT`** whenever `NDesIT D` holds (bridged from `CodecSchema.Sound`). -/
theorem nw_desFOKNT {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {L : Lay t} (D : NDesI w enc L) (hD : NDesIT D) (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop) (tD : Nat → Nat)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v ∧
      D.alloc v + D.time v + bs.length + w + 16 ≤ tD bs.length)
    (hc : BlockAt p o (nwCode D inp off dstR o)) :
    DesFOKNT (spec := spec) w M enc p o (8 + D.len + 1) hb inp off inLen dstR Keep t tD In :=
  let h := CodecSchema.Sound.nw_desFOKNT (spec := spec) D
    (fun M' p' o' v hl hv hc' => hD.detBT M' p' o' v hl hv hc') hw M p o hb inp off inLen dstR
    Keep tD In hr hdH hKeep hIn hc
  ⟨h.1, fun pre bs v hv => h.blockTouched pre bs v hv⟩

/-- **The full native deserializer `Native.Des.ndes` meets `DesFOKNT`.** -/
theorem ndes_desFOKNT {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (L : Lay t) (hL : LayW w L) (hw : 0 < w) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat) (inp off inLen dstR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (tD : Nat → Nat) (In : List Bool → t.denote → Prop)
    (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v ∧
      (ndes w enc hw L hL).alloc v + (ndes w enc hw L hL).time v + bs.length + w + 16 ≤ tD bs.length)
    (hc : BlockAt p o (nwCode (ndes w enc hw L hL) inp off dstR o)) :
    DesFOKNT (spec := spec) w M enc p o (8 + (ndes w enc hw L hL).len + 1) hb inp off inLen dstR
      Keep t tD In :=
  nw_desFOKNT (ndes w enc hw L hL) (ndes_t w enc hw L hL) hw M p o hb inp off inLen dstR Keep tD In
    hr hdH hKeep hIn hc

/-- **The full native deserializer `Native.Des.ndes` meets `DesFOKNT` with budget `ndesTD L w`.** -/
theorem ndes_desFOKNT' {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (L : Lay t) (hL : LayW w L) (hw : 0 < w) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat) (inp off inLen dstR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (In : List Bool → t.denote → Prop) (hr : NwRegs inp off)
    (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v)
    (hc : BlockAt p o (nwCode (ndes w enc hw L hL) inp off dstR o)) :
    DesFOKNT (spec := spec) w M enc p o (8 + (ndes w enc hw L hL).len + 1) hb inp off inLen dstR
      Keep t (ndesTD L w) In :=
  ndes_desFOKNT L hL hw M p o hb inp off inLen dstR Keep _ In hr hdH hKeep (fun bs v hv =>
    let ⟨hEq, hl, hvf⟩ := hIn bs v hv
    ⟨hEq, hl, hvf, by have := ndes_cost (enc := enc) hw L hL v; subst hEq; unfold ndesTD; nlinarith⟩) hc

end Des

end Computational.Proofs.WordRAM.Compile.Touched.Native
