/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.Des  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseLaySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import

/-!
# Native exact-bit phase codes, `DesSerOK` obligations, and tight size/wideSum bounds

**Not trusted.**

Assembles native `DesSlope.ndesPhaseCode` deserializers and `SerI.nwSerCode` exact-bit serializers
into `CompileRed.PhaseCode`s (`RedCode` and `RedCode2`) for 1-stage and 2-stage PQXDH reductions:

1. **Exact-bit serialize-and-halt (`natSerSuf`, `natSerHalt_spec`) (§1)**:
   Unlike `Phase.serPostCode w` (which word-pads `regLen` to `(regC - regOut) * w`), `natSerSuf`
   runs `serPreCode ++ nwSerCode S0 regX (o + 2)` directly before `.halt regOut regLen`. Since
   `nwSerCode` sets `regLen := (S0.bits v).length` and writes `packBits w (S0.bits v)` at `regOut`,
   `unpackWords_writeWords_packBits` gives `haltOut w regOut regLen c'' = S0.bits v` **bit-for-bit,
   with zero word-padding**, and without needing `Fits w (tS * w)`.

2. **Native `PhaseCode`s (`dst := 3`), `natRC`, and `natRC2` (§2)**:
   `natInitPC`, `natHandlePC`, `natFinishPC`, `natCdPC`, `natResPC`, `natFin2PC`, and `natPrePC`
   (using `preSumSer` directly with **zero `shift1Code`**!).

3. **`DesSerOK` / `DesSerOKG` theorems for all 7 phases (§3)**:
   Ready-to-apply obligations matching `CompileSim.RedHolesRB` (`dsInit`, `dsStep`, `dsFin`) and
   `CompileSim2.RedHoles2NYB` (`dsInit`, `dsPre`, `dsCD`, `dsRes`, `dsPost`, `dsFin`), plus
   `KeyInd` and `Auth` game-step / pre-step / resume wrappers with linear `DesSlope` + `NSerI`
   budgets.

4. **Tight ADV-lane static size (`≤ 12000`), `SmallP N₀`, `HB`/`FB`-isolated `wideSum N₀`, and
   `PCCaps` (§4)**:
   * `pc.dst = 3` (`rfl`), `∀ k ∈ pc.offs, k ≤ 2`, and `pc.pre.length + pc.suf.length ≤ 12000`
     across every `KeyInd` and `Auth` phase.
   * `SmallP N₀` on all native deserializer (`ndesPhaseCode`) and serializer (`natSerSuf`) segments,
     isolating `wideSum N₀ pc.pre + wideSum N₀ pc.suf` to `wideBits N₀ (.const regHp HB) +
     wideBits N₀ (.const regFp FB)` on `init` and `wideBits N₀ (.const regFp FB)` on all other
     phases (and `0` whenever `HB, FB ≤ N₀`, yielding `PCCaps N₀ 12000 pc`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot RAMInstr Fits wordsFor wordBits
  unpackWords writeWords packBits ramLoad WireCodec GameWireCodec TransducerWireSpec
  TwoStageWireSpec nativeWire)
open ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction TwoStageCostedReduction
  pqAtomicSig pqAtomicOps PB keyIndQT keyIndRT pqKeyIndCodec)
open SignalPqxdh (Setup SetupFits32 Bytes KeyIndQuery AuthQuery)
open SignalPqxdh.Costed (authQT authRT authCodec)
open SignalPqxdh.Security.RAM (keyIndGame authGame sigWire gdhWire shcrWire ckWire mkWire intWire
  cpaWire)

namespace Computational.Proofs.WordRAM.Native.PqPhaseCodec

open Computational.Proofs.MainSecurity.BitCodecProofs (take_append_of_eq_length)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr FrameRepr
  FrameDiscipline EnvFitsW ValFitsW wireSpec AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll straight_spec AgreeOn
  Repr_transfer Repr_stable)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut haltSnap ramLoad_pc)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regSt regOut regLen DesOK DesPre
  DesPost SerHaltPost serPreCode serPreCode_exec serPreCode_safe stStoreCode stStoreCode_safe
  desStore_spec desStore_facts pairLoadCode pairLoadCode_exec pairLoadCode_safe finLoadCode
  finLoadCode_exec finLoadCode_safe wordsFor_mul unpackWords_writeWords Repr_valFitsW
  blockSpec_choose det_post InvN Hmax WidthOK LayoutOK InOK fits_mono loadCfg ramLoad_eq
  writeWords_input_lt writeWords_input_ge)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compReq compLen)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode phaseProg compilePhase
  DesSerOK)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Compile.CompileCodec (frameDiscipline_mono blockAt_cons_right
  blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (DesSerOKV desSerOK_of_V desSerOKG_of_V
  cdLoadCode cdLoadCode_exec cdLoadCode_safe resGlue resGlue_exec resGlue_safe finGlue finGlue_exec
  finGlue_safe preLoadCode preLoadCode_exec preLoadCode_safe upd2_apply upd3_apply splitCode
  store3Code Inv1N Inv2N InvPN)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideSum wideSum_append
  wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP SmallF smallP_append
  wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.CodeSizePhase (sp_pairLoad sp_serPre sp_finLoad)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_spec packBits_length)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc LayOK)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes)
open Computational.Proofs.WordRAM.Native.DesCost (layWB layW_of_le)
open Computational.Proofs.WordRAM.Native.SerI (SerKeepN NSerI nserSum nwSerCode nwSerCode_length
  nwSer_serFOK)
open Computational.Proofs.WordRAM.Native.PqQuerySer (flatSer sp_flatSer sp_nwSerCode)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay laySlope layConst layMaxK
  layDesLenN layPhaseDesLen ndesSlopeTD ndesPhaseCode ndesPhaseCode_length ndesPhaseCode_len_eq
  ndesPhase_desOK sp_ndesPhaseCode)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (regLen_ge13 unitLay boolLay pbPqLay
  pbPairLay optPbLay fin2PairLay unit_layEnc unit_layOK bool_layEnc bool_layOK pbPq_layEnc
  pbPq_layOK pbPair_layEnc pbPair_layOK optPb_layEnc optPb_layOK fin2Pair_layEnc fin2Pair_layOK
  keyIndQLay keyIndQ_layOK keyIndQ_layEnc keyIndQLay_noList keyIndQLay_layWB_le
  keyIndQLay_laySlope keyIndQLay_layConst_le keyIndQLay_layMaxK keyIndQLay_phaseDesLen_le
  keyIndQ_valFitsW_of_fits authQLay authQ_layOK authQ_layEnc authQLay_noList authQLay_layWB_le
  authQLay_laySlope authQLay_layConst_le authQLay_layMaxK authQLay_phaseDesLen_le
  authQ_valFitsW_of_fits sp_nserSum unitSer boolSer pbSer pbPairSer pbTripleSer pbSer_time_le
  pbPairSer_time_le pbTripleSer_time_le NoDhSecretsKeyInd noDhSecretsKeyInd_of_avoidsDh keyIndRSer
  keyIndRSer_bits keyIndRSer_time_le sp_keyIndRSer keyIndRSer_root_len_le keyIndRSer_pre_len_le
  keyIndGame_decR_encode NoDhSecretsAuth noDhSecretsAuth_of_avoidsDh authRSer authRSer_bits
  authRSer_time_le sp_authRSer authRSer_root_len_le authRSer_pre_len_le authGame_decR_encode
  preSumSer)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (AvoidsDhSecrets)

/-! ## 1. Exact-bit serialize-and-halt (`natSerSuf`, `natSerHalt_spec`, `natDesSerOK_haltV`) -/

section SerHalt

private theorem unpackWords_eq_take {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a n : Nat) :
    unpackWords w mem a n = (unpackWords w mem a (wordsFor w n * w)).take n := by
  unfold unpackWords
  rw [wordsFor_mul hw]
  have hlen : ((List.range (wordsFor w n)).flatMap fun i => wordBits w (mem (a + i))).length =
      wordsFor w n * w := by
    rw [List.length_flatMap]
    simp [wordBits, Nat.mul_comm]
  rw [List.take_of_length_le (le_of_eq hlen)]

/-- **Exact bit-level round-trip of `packBits` → `writeWords` → `unpackWords`**:
unpacking `bs.length` bits from `writeWords mem a (packBits w bs)` recovers `bs` bit-for-bit, with
zero word-padding! -/
theorem unpackWords_writeWords_packBits {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a : Nat)
    (bs : List Bool) :
    unpackWords w (writeWords mem a (packBits w bs)) a bs.length = bs := by
  rw [unpackWords_eq_take hw, ← packBits_length hw bs, unpackWords_writeWords hw]
  obtain ⟨k, -, hk⟩ := packBits_spec hw bs
  rw [hk]
  exact take_append_of_eq_length rfl

/-- Native exact-bit phase serializer suffix at offset `o`:
`serPreCode` (`regOut := regHp; regC := regHp`) followed by `nwSerCode S0 regX (o + 2)` (which
writes `packBits w (S0.bits v)` at `regC` and leaves `regLen = (S0.bits v).length`). -/
@[expose] def natSerSuf {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (S0 : NSerI w enc regLen t []) (o : Nat) : List (RAMInstr numRegs) :=
  serPreCode ++ nwSerCode S0 regX (o + 2)

@[simp] theorem natSerSuf_length {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (S0 : NSerI w enc regLen t []) (o : Nat) :
    (natSerSuf S0 o).length = 12 + S0.len := by
  simp only [natSerSuf, List.length_append, serPreCode, nwSerCode_length, List.length_cons,
    List.length_nil]
  omega

theorem sp_natSerSuf {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (S0 : NSerI w enc regLen t []) (o : Nat) (h1 : 1 ≤ N) (hwN : w ≤ N)
    (ho : o + (12 + S0.len) ≤ N) (hS : SmallP N (S0.code (o + 7))) :
    SmallP N (natSerSuf S0 o) := by
  unfold natSerSuf
  rw [smallP_append]
  exact ⟨sp_serPre, sp_nwSerCode S0 regX (o + 2) h1 hwN (by omega)
    (by simpa [Nat.add_assoc] using hS)⟩

/-- Width side condition for native exact-bit phases (no `Fits w (tS * w)` needed!). -/
@[expose] def NatWidthOK (w HB Δ qFuel tS : Nat) : Prop :=
  0 < w ∧ Fits w (Hmax HB Δ qFuel + tS)

theorem natWidthOK_of_widthOK {w HB Δ qFuel tS : Nat} (h : WidthOK w HB Δ qFuel tS) :
    NatWidthOK w HB Δ qFuel tS :=
  ⟨h.1, h.2.1⟩

/-- Entry precondition for `natSerSuf` (identical to `Phase.SerHaltPre` minus `Fits w (tS * w)`). -/
@[expose] def NatSerHaltPre {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (HB Hmax tS : Nat) (t : Ty S) (v : t.denote) (c : RAMCfg numRegs) : Prop :=
  Repr w enc HB (c.data.regs regHp) c.data.mem t v (c.data.regs regX) ∧
  HB ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hmax ∧ Fits w (Hmax + tS)

private theorem serKeepN_regFp : SerKeepN regLen regFp :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
private theorem serKeepN_regOut : SerKeepN regLen regOut :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
private theorem serKeepN_regSt : SerKeepN regLen regSt :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Exact-bit serialize-and-halt block spec (`natSerHalt_spec`)**:
`natSerSuf S0 o` runs deterministically in `≤ 2 + tS` steps (`hw' := tS`, so `tSH' + hw' ≤ 2 + 2 * tS`)
and leaves `haltOut w regOut regLen c'' = S0.bits v`, establishing `SerHaltPost w tS Out v`. -/
theorem natSerHalt_spec {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o HB Hm tS : Nat) {St : Ty S} (S0 : NSerI w enc regLen St [])
    (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ v, Pser v → 5 + S0.time v + 5 ≤ tS)
    (hOut : ∀ v, Pser v → Out (S0.bits v) v)
    (hblk : BlockAt p o (natSerSuf S0 o)) :
    ∃ (tSH' hw' : Nat) (gH : RAMCfg numRegs → RAMCfg numRegs),
      tSH' + hw' ≤ 2 + 2 * tS ∧
      BlockSpec (spec := spec) w M p o (natSerSuf S0 o).length
        (fun c => ∃ v, Pser v ∧ NatSerHaltPre w enc HB Hm tS St v c)
        (fun c c' => ∀ v, Pser v → NatSerHaltPre w enc HB Hm tS St v c →
          SerHaltPost w hw' Out v c c') tSH'
        (fun c => pure (some (gH c))) := by
  have hpre : BlockAt p o serPreCode := hblk.left
  have hserB : BlockAt p (o + 2) (nwSerCode S0 regX (o + 2)) :=
    blockAt_cons_right hblk (by simp [serPreCode])
  have hFOK := nwSer_serFOK (spec := spec) hw regLen_ge13 S0 M p (o + 2) HB regX hserB
  obtain ⟨g, hg⟩ : ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o (2 + (5 + S0.len + 5))
        (fun c => ∃ vp : { v : St.denote // Pser v }, NatSerHaltPre w enc HB Hm tS St vp.1 c)
        (fun c c' => ∀ vp : { v : St.denote // Pser v },
          NatSerHaltPre w enc HB Hm tS St vp.1 c → SerHaltPost w tS Out vp.1 c c') (2 + tS)
        (fun c => pure (some (g c))) := by
    refine blockSpec_choose (V := { v : St.denote // Pser v }) (fun ⟨v, hvP⟩ => ?_)
    obtain ⟨gS, hS⟩ := hFOK v
    have htv : 5 + S0.time v + 5 ≤ tS := htS v hvP
    have h1 := straight_spec (spec := spec) w M p serPreCode o hpre
    have h1' : BlockSpec (spec := spec) w M p o 2 (NatSerHaltPre w enc HB Hm tS St v)
        (fun c c' => c' = execs serPreCode c) 2 (fun c => pure (some (execs serPreCode c))) :=
      block_mono h1 (fun c _ _ => serPreCode_safe w c) (fun _ _ _ _ _ h => h) le_rfl
    have hS' := block_mono hS (fun _ _ h => h) (fun _ _ _ _ _ h => h) htv
    have h12 := det_seq h1' hS' (by
      rintro c - ⟨hr, -, hH, hF⟩ - -
      obtain ⟨-, e2, e3, -, -, e6, e7⟩ := serPreCode_exec c
      refine ⟨by rw [e3, e6, e7]; exact hr, by rw [e2, e3], ?_⟩
      dsimp only
      rw [e2]
      exact fits_mono (by omega) hF)
    refine ⟨_, block_mono h12 (fun _ _ h => h) ?_ le_rfl⟩
    rintro c c'' - ⟨-, -, hH, hF⟩ - ⟨-, rfl, hP⟩
    obtain ⟨e1, e2, e3, e4, e5, -, e7⟩ := serPreCode_exec c
    obtain ⟨ws, ⟨rfl, hlenR⟩, hwsL, hm, -, hHp, -, hKeep⟩ := hP
    dsimp only at hwsL
    have hFp := hKeep regFp serKeepN_regFp
    have hOutR := hKeep regOut serKeepN_regOut
    have hSt := hKeep regSt serKeepN_regSt
    have hwf : wordsFor w (S0.bits v).length = (packBits w (S0.bits v)).length :=
      (packBits_length hw (S0.bits v)).symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [haltOut]
      rw [hlenR, hOutR, e1, hm, e2, e7, unpackWords_writeWords_packBits hw]
      exact hOut v hvP
    · rw [hOutR, e1, hlenR, hwf]
      exact fits_mono (by omega) hF
    · rw [hHp, e3]
    · rw [hFp, e4]
    · rw [hSt, e5]
    · intro a ha
      rw [hm, e2, e7]
      simp only [writeWords]
      split_ifs with h
      · omega
      · rfl
    · rw [hlenR, hwf]; omega
  refine ⟨2 + tS, tS, g, by omega, ?_⟩
  rw [natSerSuf_length, show 12 + S0.len = 2 + (5 + S0.len + 5) by omega]
  exact block_mono hg (fun _ _ ⟨v, hvP, hSH⟩ => ⟨⟨v, hvP⟩, hSH⟩)
    (fun _ _ _ _ _ hp v hvP hSH => hp ⟨v, hvP⟩ hSH) le_rfl

/-- **Value-guarded generic native phase assembly (`natDesSerOK_haltV`)**:
combines a `Phase.DesOK` prefix with `natSerHalt_spec` into `CompileCodec2.DesSerOKV`. -/
theorem natDesSerOK_haltV {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (pc : PhaseCode) (body : RAMProgram numRegs) (lB tB : Nat)
    (lD HB Hm tD tS : Nat) {Qt St : Ty S} (des : RAMProgram numRegs)
    (S0 : NSerI w enc regLen St []) (glueS glueL : List (RAMInstr numRegs)) (hb : Nat)
    (hlD : des.length = lD) (hlB : body.length = lB)
    (hpre : pc.pre = des ++ glueS)
    (hsuf : pc.suf = glueL ++ natSerSuf S0 (lD + glueS.length + lB + glueL.length))
    (hptr : pc.ptr = regOut) (hlen : pc.len = regLen)
    (htP : tD + glueS.length ≤ pc.tPre) (htS_suf : glueL.length + (2 + 2 * tS) ≤ pc.tSuf)
    (InD : List Bool → Qt.denote → Prop)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg pc body) 0 lD HB tD Qt InD)
    (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ u, Pser u → 5 + S0.time u + 5 ≤ tS)
    (hOut : ∀ u, Pser u → Out (S0.bits u) u)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (c0 : RAMCfg numRegs)
    (hload : ramLoad w snap bs = some c0) (q : Qt.denote) (hq : InD bs q)
    (hDpre : DesPre w HB tD bs c0)
    {Γ : List (Ty S)} (ρ : Env Γ) {t : Ty S} {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (G : t.denote → Prop)
    (hmid : ∀ cD, DesPost w enc HB tD Qt q c0 cD →
      SafeAll w glueS cD ∧ FramePre w enc ρ pc.offs hb pc.dst pc.room tB (execs glueS cD) ∧
      ∀ v c', FrameDiscipline w enc t hb pc.dst pc.room tB (execs glueS cD) v c' → G v →
        SafeAll w glueL c' ∧ ∃ u, Pser u ∧ NatSerHaltPre w enc HB Hm tS St u (execs glueL c') ∧
          ∀ c'', Out (haltOut w regOut regLen c'') u →
            c''.data.regs regHp = (execs glueL c').data.regs regHp →
            c''.data.regs regFp = (execs glueL c').data.regs regFp →
            c''.data.regs regSt = (execs glueL c').data.regs regSt →
            (∀ a, a < (execs glueL c').data.regs regHp →
              c''.data.mem a = (execs glueL c').data.mem a) →
            Rel (haltOut w regOut regLen c'', haltSnap w regOut regLen c'') (m v)) :
    DesSerOKV I w M enc pc (phaseProg pc body) lB tB snap bs t ρ m Rel G := by
  set P := phaseProg pc body with hPdef
  set oS := lD + glueS.length + lB + glueL.length with hoS
  have h0 : BlockAt P 0 (des ++ (glueS ++ (body ++ (glueL ++
      (natSerSuf S0 oS ++ [.halt pc.ptr pc.len]))))) := by
    rw [hPdef]; simp only [phaseProg, hpre, hsuf, hoS, List.append_assoc]; exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := lD) (by simp [hlD])
  have h2 := blockAt_cons_right h1 (o' := lD + glueS.length) (by simp)
  have h3 := blockAt_cons_right h2 (o' := lD + glueS.length + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := oS) (by simp [hoS])
  have hgS : BlockAt P lD glueS := h1.left
  have hgL : BlockAt P (lD + glueS.length + lB) glueL := h3.left
  have hpl : pc.pre.length = lD + glueS.length := by simp [hpre, hlD]
  have hsl : pc.suf.length = glueL.length + (natSerSuf S0 oS).length := by simp [hsuf, hoS]
  obtain ⟨gD, hD⟩ := hDes bs q hq
  have hG := straight_spec (spec := wireSpec I) w M P glueS lD hgS
  have hD' : BlockSpec (spec := wireSpec I) w M P 0 lD (fun c => c = c0)
      (DesPost w enc HB tD Qt q) tD (fun c => pure (some (gD c))) :=
    block_mono hD (fun c _ h => by subst h; exact hDpre) (fun _ _ _ _ _ h => h) le_rfl
  have hPre := det_seq (o := 0) hD' (by simpa using hG) (by
    rintro c - rfl - hpost
    exact (hmid _ hpost).1)
  have hpc0 : c0.pc = 0 := ramLoad_pc hload
  obtain ⟨-, hPpost, -⟩ := det_post hPre hpc0 rfl
  obtain ⟨-, hFP, hFD⟩ := hmid _ hPpost
  set c1 := execs glueS (gD c0) with hc1
  have hL := straight_spec (spec := wireSpec I) w M P glueL _ hgL
  obtain ⟨tSH', hw', gH, hSH_le, hH⟩ :=
    natSerHalt_spec (spec := wireSpec I) hw M enc P oS HB Hm tS S0 Pser Out htS hOut h4.left
  let FD : t.denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc t hb pc.dst pc.room tB c1 v c' ∧ G v
  have hSfx := det_seq (block_mono hL (Pre' := fun c => ∃ v, FD v c)
      (fun c _ h => (hFD h.choose c h.choose_spec.1 h.choose_spec.2).1)
      (fun _ _ _ _ _ h => h) le_rfl) hH (by
    rintro c - ⟨v, hv, hg⟩ - -
    obtain ⟨u, hPu, hu, -⟩ := (hFD v c hv hg).2
    exact ⟨u, hPu, hu⟩)
  refine ⟨c0, tD + glueS.length, glueL.length + tSH', hw', fun c => execs glueS (gD c),
    fun c => gH (execs glueL c), hb, fun c => ∃ v, FD v c, hload, htP, by omega, ?_, hFP, ?_, ?_⟩
  · rw [hpl]
    exact block_mono hPre (fun c _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · rw [hpl, hsl]
    exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · intro tm htm v c' hpc hv hg
    rw [hpl] at hpc
    have hv' : FrameDiscipline w enc t hb pc.dst pc.room tB c1 v c' :=
      frameDiscipline_mono hv htm
    obtain ⟨-, u, hPu, hSH, hR⟩ := hFD v c' hv' hg
    obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv', hg⟩).2
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hHpost u hPu hSH
    refine ⟨⟨v, hv', hg⟩, ?_, ?_, ?_⟩
    · rw [hptr, hlen]; exact o2
    · rw [hlen]; exact o7
    · rw [hptr, hlen]; exact hR _ o1 o3 o4 o5 o6

end SerHalt

/-! ## 2. Native exact-bit `PhaseCode`s (`dst := 3`), `natRC`, and `natRC2` -/

section PhaseCodes

variable {S : Sig}

/-- Length of `ndesPhaseCode w enc hw L hL o` (`= layPhaseDesLen L` whenever `NoListLay L = true`). -/
@[expose] def natDesLen {w : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (L : Lay t) (hL : LayW w L) : Nat :=
  13 + (ndes w enc hw L hL).len

@[simp] theorem ndesPhaseCode_len_natDesLen {w : Nat} (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) {t : Ty S} (L : Lay t) (hL : LayW w L) (o : Nat) :
    (ndesPhaseCode w enc hw L hL o).length = natDesLen enc hw L hL := by
  rw [ndesPhaseCode_length]; rfl

theorem natDesLen_eq {w : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true) :
    natDesLen enc hw L hL = layPhaseDesLen L := by
  rw [← ndesPhaseCode_len_natDesLen enc hw L hL 0, ndesPhaseCode_len_eq enc hw L hL hn]

/-- Native **init** phase code (`dst := 3`, `offs := [1]`). -/
@[expose] def natInitPC {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB HB room xMax lB tD tS : Nat) {Xt At : Ty S} (LX : Lay Xt) (hLX : LayW w LX)
    (SA : NSerI w enc regLen At []) (dst : Nat := 3) : PhaseCode where
  pre := [.const regHp HB] ++ (ndesPhaseCode w enc hw LX hLX 1 ++ stStoreCode FB)
  suf := pairLoadCode dst ++ natSerSuf SA (1 + natDesLen enc hw LX hLX + 5 + lB + 7)
  ptr := regOut
  len := regLen
  offs := [1]
  dst := dst
  room := room
  tPre := 1 + (tD + 5)
  tSuf := 7 + (2 + 2 * tS)
  xMax := xMax

/-- Native **handle / handlePost** phase code (`dst := 3`, `offs := [0, 1]`). -/
@[expose] def natHandlePC {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Qt Rt : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ)
    (SR : NSerI w enc regLen Rt []) (dst : Nat := 3) : PhaseCode where
  pre := ndesPhaseCode w enc hw LQ hLQ 0 ++ stStoreCode FB
  suf := pairLoadCode dst ++ natSerSuf SR (natDesLen enc hw LQ hLQ + 5 + lB + 7)
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := tD + 5
  tSuf := 7 + (2 + 2 * tS)
  xMax := xMax

/-- Native 1-stage **finish** phase code (`dst := 3`, `offs := [0, 1]`). -/
@[expose] def natFinishPC {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Bt Ot : Ty S} (LB : Lay Bt) (hLB : LayW w LB)
    (SO : NSerI w enc regLen Ot []) (dst : Nat := 3) : PhaseCode where
  pre := ndesPhaseCode w enc hw LB hLB 0 ++ stStoreCode FB
  suf := finLoadCode dst ++ natSerSuf SO (natDesLen enc hw LB hLB + 5 + lB + 3)
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := tD + 5
  tSuf := 3 + (2 + 2 * tS)
  xMax := xMax

/-- Native 2-stage **chDone** phase code (`dst := 3`, `offs := [0, 1]`). -/
@[expose] def natCdPC {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Bt Ct : Ty S} (LB : Lay Bt) (hLB : LayW w LB)
    (SC : NSerI w enc regLen Ct []) (dst : Nat := 3) : PhaseCode where
  pre := ndesPhaseCode w enc hw LB hLB 0 ++ stStoreCode FB
  suf := cdLoadCode dst ++ natSerSuf SC (natDesLen enc hw LB hLB + 5 + lB + 4)
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := tD + 5
  tSuf := 4 + (2 + 2 * tS)
  xMax := xMax

/-- Native 2-stage **resume** phase code (`dst := 3`, `offs := [0, 1, 2]`). -/
@[expose] def natResPC {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Yt Rt : Ty S} (LY : Lay Yt) (hLY : LayW w LY)
    (SR : NSerI w enc regLen Rt []) (dst : Nat := 3) : PhaseCode where
  pre := ndesPhaseCode w enc hw LY hLY 0 ++ resGlue FB
  suf := pairLoadCode dst ++ natSerSuf SR (natDesLen enc hw LY hLY + 11 + lB + 7)
  ptr := regOut
  len := regLen
  offs := [0, 1, 2]
  dst := dst
  room := room
  tPre := tD + 11
  tSuf := 7 + (2 + 2 * tS)
  xMax := xMax

/-- Native 2-stage **finish** phase code (`dst := 3`, `offs := [0, 1, 2]`). -/
@[expose] def natFin2PC {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Bt Yt Ot : Ty S} (LBY : Lay (.prod Bt Yt))
    (hLBY : LayW w LBY) (SO : NSerI w enc regLen Ot []) (dst : Nat := 3) : PhaseCode where
  pre := ndesPhaseCode w enc hw LBY hLBY 0 ++ finGlue FB
  suf := finLoadCode dst ++ natSerSuf SO (natDesLen enc hw LBY hLBY + 11 + lB + 3)
  ptr := regOut
  len := regLen
  offs := [0, 1, 2]
  dst := dst
  room := room
  tPre := tD + 11
  tSuf := 3 + (2 + 2 * tS)
  xMax := xMax

/-- Native 2-stage **handlePre** phase code (`dst := 3`, `offs := [0, 1]`, **zero `shift1Code`**!):
serializes `.sum Rt Ct` directly via `preSumSer rSer chSer`, emitting `false :: rSer.bits r` on
`.inl r` and `true :: chSer.bits c` on `.inr c`. -/
@[expose] def natPrePC {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Qt Rt Ct : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ)
    (rSer : NSerI w enc regLen Rt [true]) (chSer : NSerI w enc regLen Ct [true])
    (dst : Nat := 3) : PhaseCode where
  pre := ndesPhaseCode w enc hw LQ hLQ 0 ++ stStoreCode FB
  suf := preLoadCode dst ++
    natSerSuf (preSumSer rSer chSer) (natDesLen enc hw LQ hLQ + 5 + lB + 15)
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := tD + 5
  tSuf := 15 + (2 + 2 * tS)
  xMax := xMax

/-- Complete 1-stage `RedCode` bundle for a `CostedReduction` (`dst := 3`). -/
@[expose] def natRC {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (FB HB xI xS xF tDI tSI tDS tSS tDF tSF : Nat)
    (LX : Lay rIn) (hLX : LayW w LX) (SA : NSerI w enc regLen aIn [])
    (LQ : Lay Cd.Q) (hLQ : LayW w LQ) (SR : NSerI w enc regLen Cd.R [])
    (LB : Lay aOut) (hLB : LayW w LB) (SO : NSerI w enc regLen out [])
    (dst : Nat := 3) : RedCode where
  init := natInitPC hw FB HB (compReq E EC R.init) xI
    (compLen E EC R.init) tDI tSI LX hLX SA dst
  step := natHandlePC hw FB (compReq E EC R.handle) xS
    (compLen E EC R.handle) tDS tSS LQ hLQ SR dst
  fin := natFinishPC hw FB (compReq E EC R.finish) xF
    (compLen E EC R.finish) tDF tSF LB hLB SO dst

/-- Complete 2-stage `RedCode2` bundle for a `TwoStageCostedReduction` (`dst := 3`). -/
@[expose] def natRC2 {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (FB HB xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF : Nat)
    (LX : Lay rIn) (hLX : LayW w LX) (SA : NSerI w enc regLen aIn [])
    (LQ : Lay Cd.Q) (hLQ : LayW w LQ)
    (rSerP : NSerI w enc regLen Cd.R [true]) (chSerP : NSerI w enc regLen ch [true])
    (LB : Lay aOut) (hLB : LayW w LB) (SC : NSerI w enc regLen ch [])
    (LY : Lay rIn2) (hLY : LayW w LY) (SR : NSerI w enc regLen Cd.R [])
    (LBY : Lay (.prod aOut rIn2)) (hLBY : LayW w LBY) (SO : NSerI w enc regLen out [])
    (dst : Nat := 3) : RedCode2 where
  init := natInitPC hw FB HB (compReq E EC R.init) xI
    (compLen E EC R.init) tDI tSI LX hLX SA dst
  pre := natPrePC hw FB (compReq E EC R.handlePre) xP
    (compLen E EC R.handlePre) tDP tSP LQ hLQ rSerP chSerP dst
  cd := natCdPC hw FB (compReq E EC R.chDone) xC
    (compLen E EC R.chDone) tDC tSC LB hLB SC dst
  res := natResPC hw FB (compReq E EC R.resume) xR
    (compLen E EC R.resume) tDR tSR LY hLY SR dst
  post := natHandlePC hw FB (compReq E EC R.handlePost) xO
    (compLen E EC R.handlePost) tDO tSO LQ hLQ SR dst
  fin := natFin2PC hw FB (compReq E EC R.finish) xF
    (compLen E EC R.finish) tDF tSF LBY hLBY SO dst

end PhaseCodes

/-! ## 3. `DesSerOK` / `DesSerOKG` obligations for all 7 phases -/

section PhaseProofs

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Monotonicity of `DesSerOKV` in the post-relation `Rel`. -/
private theorem desSerOKV_mono {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {pc : PhaseCode} {p : RAMProgram numRegs}
    {lB tB : Nat} {snap : RAMSnapshot numRegs} {bs : List Bool} {Γ : List (Ty S)} {t : Ty S}
    {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop} {G : t.denote → Prop}
    (h : DesSerOKV I w M enc pc p lB tB snap bs t ρ m Rel₁ G)
    (himp : ∀ r x, Rel₁ r x → Rel₂ r x) :
    DesSerOKV I w M enc pc p lB tB snap bs t ρ m Rel₂ G := by
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨c0, tP, tS, hw, gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6,
    fun tm htm v c' hpc hD hG =>
      let ⟨a, b, c, d⟩ := h7 tm htm v c' hpc hD hG
      ⟨a, b, c, himp _ _ d⟩⟩

private theorem ndesPhase_desOK_at {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (P : RAMProgram numRegs) (o HB tD : Nat)
    {Qt : Ty S} (L : Lay Qt) (hL : LayW w L) (hn : NoListLay L = true)
    (bs : List Bool) (q : Qt.denote) (htD : ndesSlopeTD L w bs.length ≤ tD)
    (hEnc : bs = layEnc enc L q) (hOK : LayOK enc L q) (hFit : ValFitsW w enc Qt q)
    (hblk : BlockAt P o (ndesPhaseCode w enc hw L hL o)) :
    DesOK (spec := wireSpec I) w M enc P o (natDesLen enc hw L hL) HB tD Qt
      (fun bs' q' => bs' = bs ∧ q' = q) :=
  ndesPhase_desOK (spec := wireSpec I) L hL hn hw M P o HB tD
    (fun bs' q' => bs' = bs ∧ q' = q)
    (fun _ _ ⟨hb, hq⟩ => ⟨hb ▸ hq ▸ hEnc, hq ▸ hOK, hq ▸ hFit, hb ▸ htD⟩) hblk

private theorem natPhase_desPre {w HB hp Hm tD tS : Nat} {snap : RAMSnapshot numRegs}
    {bs : List Bool} (hHB0 : 0 < HB) (hWH : Fits w (Hm + tS)) (hinv1 : HB ≤ snap.data.regs regHp)
    (hinv2 : snap.data.regs regHp ≤ hp) (hLe : hp + tD ≤ Hm) (hin : InOK w HB bs) :
    DesPre w HB tD bs (loadCfg w snap bs) :=
  ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, hinv1,
    fits_mono (show (loadCfg w snap bs).data.regs regHp + tD ≤ Hm + tS by
      change snap.data.regs regHp + tD ≤ Hm + tS; omega) hWH⟩

/-- Shared `stStoreCode FB` setup for all 4 standard phases (`handle`, `finish`, `cd`, `pre`). -/
private theorem natPhase_stStore_frame {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {FB HB dst room hp Hm tB tD : Nat} {σ Qt : Ty S} {snap : RAMSnapshot numRegs}
    {s : σ.denote} {bs : List Bool} {q : Qt.denote} {cD : RAMCfg numRegs}
    (hFm : Fits w Hm) (hL : LayoutOK FB HB dst room)
    (hinv1 : HB ≤ snap.data.regs regHp) (hinv2 : snap.data.regs regHp ≤ hp)
    (hinv3 : Repr w enc HB (snap.data.regs regHp) snap.data.mem σ s (snap.data.regs regSt))
    (hin : InOK w HB bs) (hLe : hp + (tD + tB) ≤ Hm)
    (hD : DesPost w enc HB tD Qt q (loadCfg w snap bs) cD) :
    let c1 := execs (stStoreCode FB) cD
    SafeAll w (stStoreCode FB) cD ∧
    c1.data.regs regFp = FB ∧ c1.data.regs regHp = cD.data.regs regHp ∧
    HB ≤ cD.data.regs regHp ∧ cD.data.regs regHp ≤ snap.data.regs regHp + tD ∧
    Repr w enc HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) ∧
    FramePre w enc (.cons s (.cons q .nil) : Env [σ, Qt]) [0, 1] HB dst room tB c1 := by
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  obtain ⟨f1, f2, f3, f4, -, f6, f7, f8⟩ :=
    desStore_facts w enc FB HB tD Qt q (loadCfg w snap bs) hD (by omega)
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  rw [hhp0] at f3 f4 f8; rw [hst0] at f6
  set c1 := execs (stStoreCode FB) cD
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := fun a ha1 ha2 => by
    rw [f8 a (by omega) (by omega) (by omega)]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w enc HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [f6]; exact Repr_transfer w enc hagree (by omega) σ s _ hinv3
  refine ⟨stStoreCode_safe w FB cD (fits_mono (by omega) hFm), f1, f2, by omega, by omega, hs, ?_⟩
  show FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
      (.cons s (.cons q .nil)) [0, 1] ∧ (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
    c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
    Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w enc (.cons s (.cons q .nil))
  rw [f1, f2]
  exact ⟨⟨hs, f7, trivial⟩, fun o ho => by simp at ho; omega, hHB0, by omega, by omega,
    fits_mono (by omega) hFm,
    ⟨Repr_valFitsW w enc _ _ _ σ s _ hs, Repr_valFitsW w enc _ _ _ Qt q _ f7, trivial⟩⟩

/-- Shared `pairLoadCode dst` suffix step for `handle` and `res`. -/
private theorem natPhase_pairLoad_post {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {FB HB dst room hp_next Hm tB tS : Nat} {σ Rt : Ty S}
    (SR : NSerI w enc regLen Rt []) (RelO : List Bool → Rt.denote → Prop)
    (Pser : Rt.denote → Prop) (G : (Ty.prod Rt σ).denote → Prop)
    (hPG : ∀ v, G v → Pser v.1) (hOut : ∀ v, G v → RelO (SR.bits v.1) v.1)
    (hWH : Fits w (Hm + tS)) (hFB : FB + dst + room ≤ HB) (hHm : hp_next ≤ Hm)
    {c1 c' : RAMCfg numRegs} {v : Rt.denote × σ.denote}
    (hFp1 : c1.data.regs regFp = FB) (hHB1 : HB ≤ c1.data.regs regHp)
    (hNext : c1.data.regs regHp + tB ≤ hp_next)
    (hv : FrameDiscipline w enc (.prod Rt σ) HB dst room tB c1 v c') (hG : G v) :
    SafeAll w (pairLoadCode dst) c' ∧ ∃ u, Pser u ∧
      NatSerHaltPre w enc HB Hm tS Rt u (execs (pairLoadCode dst) c') ∧
      ∀ c'', haltOut w regOut regLen c'' = SR.bits u →
        c''.data.regs regHp = (execs (pairLoadCode dst) c').data.regs regHp →
        c''.data.regs regFp = (execs (pairLoadCode dst) c').data.regs regFp →
        c''.data.regs regSt = (execs (pairLoadCode dst) c').data.regs regSt →
        (∀ a, a < (execs (pairLoadCode dst) c').data.regs regHp →
          c''.data.mem a = (execs (pairLoadCode dst) c').data.mem a) →
        RelO (haltOut w regOut regLen c'') v.1 ∧
        HB ≤ (haltSnap w regOut regLen c'').data.regs regHp ∧
        (haltSnap w regOut regLen c'').data.regs regHp ≤ hp_next ∧ hp_next ≤ Hm ∧
        Repr w enc HB ((haltSnap w regOut regLen c'').data.regs regHp)
          (haltSnap w regOut regLen c'').data.mem σ v.2
          ((haltSnap w regOut regLen c'').data.regs regSt) := by
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  obtain ⟨d1, d2, d3, d4, -⟩ := hv
  rw [hFp1] at d1 d4
  obtain ⟨-, -, x2, x3, x4⟩ := d4
  obtain ⟨g1, g2, g3, -, g5⟩ := pairLoadCode_exec dst c'
  refine ⟨pairLoadCode_safe w dst c' (fits_mono (by omega) hFm)
      (by rw [d1]; exact fits_mono (by omega) hFm) (by rw [d1]; exact fits_mono (by omega) hFm),
    v.1, hPG v hG, ⟨by rw [g1, g3, g5, d1]; exact x3, by rw [g3]; omega, by rw [g3]; omega, hWH⟩,
    fun c'' o1 o3 _ o5 o6 => ⟨by rw [o1]; exact hOut v hG, ?_⟩⟩
  simp only [haltSnap]; rw [o3, g3, o5, g2, d1]
  exact ⟨by omega, by omega, hHm,
    Repr_stable w enc (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha), g5]) σ v.2 _ x4⟩

/-- Shared `finLoadCode dst` suffix step for `finish` and `fin2`. -/
private theorem natPhase_finLoad_post {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {FB HB dst room Hm tB tS : Nat} {Ot : Ty S}
    (SO : NSerI w enc regLen Ot []) (RelO : List Bool → Ot.denote → Prop)
    (Pser : Ot.denote → Prop) (G : Ot.denote → Prop)
    (hPG : ∀ v, G v → Pser v) (hOut : ∀ o, G o → RelO (SO.bits o) o)
    (hWH : Fits w (Hm + tS)) (hFB : FB + dst + room ≤ HB)
    {c1 c' : RAMCfg numRegs} {v : Ot.denote}
    (hFp1 : c1.data.regs regFp = FB) (hHB1 : HB ≤ c1.data.regs regHp)
    (hNext : c1.data.regs regHp + tB ≤ Hm)
    (hv : FrameDiscipline w enc Ot HB dst room tB c1 v c') (hG : G v) :
    SafeAll w (finLoadCode dst) c' ∧ ∃ u, Pser u ∧
      NatSerHaltPre w enc HB Hm tS Ot u (execs (finLoadCode dst) c') ∧
      ∀ c'', haltOut w regOut regLen c'' = SO.bits u →
        c''.data.regs regHp = (execs (finLoadCode dst) c').data.regs regHp →
        c''.data.regs regFp = (execs (finLoadCode dst) c').data.regs regFp →
        c''.data.regs regSt = (execs (finLoadCode dst) c').data.regs regSt →
        (∀ a, a < (execs (finLoadCode dst) c').data.regs regHp →
          c''.data.mem a = (execs (finLoadCode dst) c').data.mem a) →
        RelO (haltOut w regOut regLen c'') v := by
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  obtain ⟨d1, d2, d3, d4, -⟩ := hv
  rw [hFp1] at d1 d4
  obtain ⟨g1, -, g3, -, g5⟩ := finLoadCode_exec dst c'
  exact ⟨finLoadCode_safe w dst c' (fits_mono (by omega) hFm)
      (by rw [d1]; exact fits_mono (by omega) hFm),
    v, hPG v hG, ⟨by rw [g1, g3, g5, d1]; exact d4, by rw [g3]; omega, by rw [g3]; omega, hWH⟩,
    fun _ o1 _ _ _ _ => by rw [o1]; exact hOut v hG⟩

/-- Core arbitrary-ceiling `init` phase `DesSerOKV` (used by both `natDesSerOK_initVR` and
`PqPhaseCodecAt.natDesSerOK_initVR_at`). -/
theorem natDesSerOK_initVR_core {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (FB HB dst room hp_init Hm xMax lB tB tD tS : Nat)
    {σ Xt At : Ty S} (LX : Lay Xt) (hLX : LayW w LX) (hnX : NoListLay LX = true)
    (SA : NSerI w enc regLen At []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → At.denote → Prop) (Pser : At.denote → Prop)
    (G : (Ty.prod At σ).denote → Prop) (hPG : ∀ v, G v → Pser v.1)
    (hWH : Fits w (Hm + tS)) (hL : LayoutOK FB HB dst room)
    (hΔ : HB + (tD + tB) ≤ hp_init) (hHm : hp_init ≤ Hm)
    {x : Xt.denote}
    (htD : ∀ bs : List Bool, bs = layEnc enc LX x → ndesSlopeTD LX w bs.length ≤ tD)
    (htS : ∀ a, Pser a → 5 + SA.time a + 5 ≤ tS)
    (hOut : ∀ v, G v → RelO (SA.bits v.1) v.1)
    (bs : List Bool) (hin : InOK w HB bs)
    (hxEnc : bs = layEnc enc LX x) (hxOK : LayOK enc LX x) (hxFit : ValFitsW w enc Xt x) :
    DesSerOKV I w M enc (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst)
      (phaseProg (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst) body) lB tB
      (RAMSnapshot.empty numRegs) bs (.prod At σ) (.cons x .nil : Env [Xt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : At.denote × σ.denote) =>
        RelO p.1 z.1 ∧ HB ≤ p.2.data.regs regHp ∧ p.2.data.regs regHp ≤ hp_init ∧ hp_init ≤ Hm ∧
        Repr w enc HB (p.2.data.regs regHp) p.2.data.mem σ z.2 (p.2.data.regs regSt)) G := by
  set pc := natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst with hpcDef
  set P := phaseProg pc body with hPdef
  set lD := natDesLen enc hw LX hLX with hlD
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  have hHBf : Fits w HB := fits_mono (by omega) hFm
  have hload := ramLoad_eq w HB (RAMSnapshot.empty numRegs) bs hin hHBf
  set c0 := loadCfg w (RAMSnapshot.empty numRegs) bs
  have h0 : BlockAt P 0 ([.const regHp HB] ++ (ndesPhaseCode w enc hw LX hLX 1 ++
      (stStoreCode FB ++ (body ++ (pairLoadCode dst ++
        (natSerSuf SA (1 + lD + 5 + lB + 7) ++ [.halt regOut regLen])))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, natInitPC, hlD, List.append_assoc]; exact blockAt_whole _
  have h0' := blockAt_cons_right h0 (o' := 1) (by simp)
  have h1 := blockAt_cons_right h0' (o' := 1 + lD) (by simp [hlD, natDesLen])
  have h2 := blockAt_cons_right h1 (o' := 1 + lD + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := 1 + lD + 5 + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := 1 + lD + 5 + lB + 7) (by simp [pairLoadCode])
  obtain ⟨gD, hD⟩ := ndesPhase_desOK_at (I := I) hw M enc P 1 HB tD LX hLX hnX bs x
    (htD bs hxEnc) hxEnc hxOK hxFit h0'.left bs x ⟨rfl, rfl⟩
  have hP1' : BlockSpec (spec := wireSpec I) w M P 0 1 (fun c => c = c0)
      (fun c c' => c' = execs [.const regHp HB] c) 1
      (fun c => pure (some (execs [.const regHp HB] c))) :=
    block_mono (straight_spec (spec := wireSpec I) w M P [.const regHp HB] 0 h0.left)
      (fun _ _ _ => ⟨hHBf, trivial⟩) (fun _ _ _ _ _ h => h) le_rfl
  set cA := execs [RAMInstr.const regHp HB] c0
  have hA1 : cA.data.regs regHp = HB := by simp [cA, exec, MainSecurity.RAMData.set, Function.update]
  have hA2 : cA.data.mem = c0.data.mem := by simp [cA, exec, MainSecurity.RAMData.set]
  have hDpre : DesPre w HB tD bs cA :=
    ⟨fun i hi => by rw [hA2]; exact writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega,
      by rw [hA1]; exact fits_mono (by omega) hWH⟩
  have hP0 := det_seq (o := 0) (la := 1) hP1'
    (desStore_spec w M enc P 1 lD FB HB tD Xt bs x hD h1.left (fits_mono (by omega) hFm))
    (by rintro c - rfl - -; exact hDpre)
  rw [show 1 + (lD + 5) = 1 + lD + 5 by omega] at hP0
  obtain ⟨-, -, -, hPpost, -⟩ := det_post hP0 (c := c0) rfl rfl
  set cD := gD cA
  set c1 := execs (stStoreCode FB) cD
  obtain ⟨f1, f2, f3, f4, -, -, f7, -⟩ := desStore_facts w enc FB HB tD Xt x cA hPpost (by omega)
  rw [hA1] at f3 f4
  have hframe : FramePre w enc (.cons x .nil : Env [Xt]) [1] HB dst room tB c1 := by
    show FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons x .nil) [1] ∧ (∀ o ∈ [1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w enc (.cons x .nil)
    rw [f1, f2]
    exact ⟨⟨f7, trivial⟩, fun o ho => by simp at ho; omega, hHB0, by omega, by omega,
      fits_mono (by omega) hFm, ⟨Repr_valFitsW w enc _ _ _ Xt x _ f7, trivial⟩⟩
  have hL1 := straight_spec (spec := wireSpec I) w M P (pairLoadCode dst) (1 + lD + 5 + lB) h3.left
  rw [show (pairLoadCode dst).length = 7 from rfl] at hL1
  obtain ⟨tSH', hw', gH, hSH_le, hH⟩ :=
    natSerHalt_spec (spec := wireSpec I) hw M enc P (1 + lD + 5 + lB + 7) HB Hm tS SA Pser
      (fun bs' a => bs' = SA.bits a) htS (fun _ _ => rfl) h4.left
  let FD : (At.prod σ).denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc (At.prod σ) HB dst room tB c1 v c' ∧ G v
  have hFD : ∀ v c', FD v c' → _ := fun v c' ⟨hv, hG⟩ =>
    natPhase_pairLoad_post SA RelO Pser G hPG hOut hWH hFB hHm f1 (by rw [f2]; omega)
      (by rw [f2]; omega) hv hG
  have hSfx := det_seq (block_mono hL1 (Pre' := fun c => ∃ v, FD v c)
      (fun c _ h => (hFD h.choose c h.choose_spec).1) (fun _ _ _ _ _ h => h) le_rfl) hH (by
    rintro c - ⟨v, hv⟩ - -
    obtain ⟨-, u, hPu, hSH, -⟩ := hFD v c hv; exact ⟨u, hPu, hSH⟩)
  have hpl : pc.pre.length = 1 + lD + 5 := by simp [hpcDef, natInitPC, hlD, stStoreCode]; omega
  have hsl : pc.suf.length = 7 + (natSerSuf SA (1 + lD + 5 + lB + 7)).length := by
    simp [hpcDef, natInitPC, hlD, pairLoadCode]; omega
  refine ⟨c0, 1 + (tD + 5), 7 + tSH', hw',
    fun c => execs (stStoreCode FB) (gD (execs [.const regHp HB] c)),
    fun c => gH (execs (pairLoadCode dst) c), HB, fun c => ∃ v, FD v c, hload, le_rfl,
    by simp [hpcDef, natInitPC]; omega,
    by rw [hpl]; exact block_mono hP0 (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) (by omega),
    hframe,
    by rw [hpl, hsl]; exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl,
    fun tm htm v c' hpc hv hg => by
      rw [hpl] at hpc
      have hv' : FD v c' := ⟨frameDiscipline_mono hv htm, hg⟩
      obtain ⟨-, u, hPu, hSH, hR⟩ := hFD v c' hv'
      obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv'⟩).2
      obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hHpost u hPu hSH
      exact ⟨⟨v, hv'⟩, o2, o7, hR _ o1 o3 o4 o5 o6⟩⟩

private theorem natDesSerOK_std {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (pc : PhaseCode) (body : RAMProgram numRegs)
    (lB tB HB hp Hm tD tS : Nat) {Qt St : Ty S} (L : Lay Qt) (hL : LayW w L)
    (hn : NoListLay L = true) (S0 : NSerI w enc regLen St [])
    (glueS glueL : List (RAMInstr numRegs)) (hlB : body.length = lB)
    (hpre : pc.pre = ndesPhaseCode w enc hw L hL 0 ++ glueS)
    (hsuf : pc.suf = glueL ++ natSerSuf S0 (natDesLen enc hw L hL + glueS.length + lB + glueL.length))
    (hptr : pc.ptr = regOut) (hlen : pc.len = regLen)
    (htP : tD + glueS.length ≤ pc.tPre) (htS_suf : glueL.length + (2 + 2 * tS) ≤ pc.tSuf)
    (Pser : St.denote → Prop) (htS : ∀ u, Pser u → 5 + S0.time u + 5 ≤ tS)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (q : Qt.denote)
    (hHB0 : 0 < HB) (hWH : Fits w (Hm + tS)) (hinv1 : HB ≤ snap.data.regs regHp)
    (hinv2 : snap.data.regs regHp ≤ hp) (hLe : hp + tD ≤ Hm) (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc L q) (hqOK : LayOK enc L q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD L w bs.length ≤ tD)
    {Γ : List (Ty S)} (ρ : Env Γ) {t : Ty S} {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (G : t.denote → Prop)
    (hmid : ∀ cD, DesPost w enc HB tD Qt q (loadCfg w snap bs) cD →
      SafeAll w glueS cD ∧ FramePre w enc ρ pc.offs HB pc.dst pc.room tB (execs glueS cD) ∧
      ∀ v c', FrameDiscipline w enc t HB pc.dst pc.room tB (execs glueS cD) v c' → G v →
        SafeAll w glueL c' ∧ ∃ u, Pser u ∧ NatSerHaltPre w enc HB Hm tS St u (execs glueL c') ∧
          ∀ c'', haltOut w regOut regLen c'' = S0.bits u →
            c''.data.regs regHp = (execs glueL c').data.regs regHp →
            c''.data.regs regFp = (execs glueL c').data.regs regFp →
            c''.data.regs regSt = (execs glueL c').data.regs regSt →
            (∀ a, a < (execs glueL c').data.regs regHp → c''.data.mem a = (execs glueL c').data.mem a) →
            Rel (haltOut w regOut regLen c'', haltSnap w regOut regLen c'') (m v)) :
    DesSerOKV I w M enc pc (phaseProg pc body) lB tB snap bs t ρ m Rel G := by
  have h0 : BlockAt (phaseProg pc body) 0 (ndesPhaseCode w enc hw L hL 0 ++
      (glueS ++ (body ++ (pc.suf ++ [.halt pc.ptr pc.len])))) := by
    simp only [phaseProg, hpre, List.append_assoc]; exact blockAt_whole _
  exact natDesSerOK_haltV hw M enc pc body lB tB (natDesLen enc hw L hL) HB Hm tD tS
    (ndesPhaseCode w enc hw L hL 0) S0 glueS glueL HB (ndesPhaseCode_len_natDesLen enc hw L hL 0)
    hlB hpre hsuf hptr hlen htP htS_suf _
    (ndesPhase_desOK_at (I := I) hw M enc _ 0 HB tD L hL hn bs q htD hqEnc hqOK hqFit h0.left)
    Pser (fun bs' u => bs' = S0.bits u) htS (fun _ _ => rfl) snap bs _
    (ramLoad_eq w HB snap bs hin (fits_mono (by omega) hWH)) q ⟨rfl, rfl⟩
    (natPhase_desPre hHB0 hWH hinv1 hinv2 hLe hin) ρ m Rel G hmid

private theorem framePre3 {w FB HB dst room Hm tB hpD : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t1 t2 t3 : Ty S} {v1 : t1.denote} {v2 : t2.denote} {v3 : t3.denote} {c1 : RAMCfg numRegs}
    (hFm : Fits w Hm) (hHB0 : 0 < HB) (hFB : FB + dst + room ≤ HB) (hdst : 2 < dst)
    (f1 : c1.data.regs regFp = FB) (f2 : c1.data.regs regHp = hpD)
    (hHB : HB ≤ hpD) (hLe : hpD + tB ≤ Hm)
    (h1 : Repr w enc HB hpD c1.data.mem t1 v1 (c1.data.mem FB))
    (h2 : Repr w enc HB hpD c1.data.mem t2 v2 (c1.data.mem (FB + 1)))
    (h3 : Repr w enc HB hpD c1.data.mem t3 v3 (c1.data.mem (FB + 2))) :
    FramePre w enc (.cons v1 (.cons v2 (.cons v3 .nil)) : Env [t1, t2, t3]) [0, 1, 2] HB dst room tB c1 := by
  show FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
      (.cons v1 (.cons v2 (.cons v3 .nil))) [0, 1, 2] ∧ (∀ o ∈ [0, 1, 2], o < dst) ∧ 0 < HB ∧
    c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
    Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w enc (.cons v1 (.cons v2 (.cons v3 .nil)))
  rw [f1, f2]
  exact ⟨⟨h1, h2, h3, trivial⟩, fun o ho => by simp at ho; omega, hHB0, by omega, hHB,
    fits_mono (by omega) hFm,
    ⟨Repr_valFitsW w enc _ _ _ t1 v1 _ h1, Repr_valFitsW w enc _ _ _ t2 v2 _ h2,
      Repr_valFitsW w enc _ _ _ t3 v3 _ h3, trivial⟩⟩

/-- Core arbitrary-ceiling `handle`/`handlePost` phase `DesSerOKV`. -/
theorem natDesSerOK_handleVR_core {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat)
    {σ Qt Rt : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : NSerI w enc regLen Rt []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → Rt.denote → Prop) (Pser : Rt.denote → Prop)
    (G : (Ty.prod Rt σ).denote → Prop) (hPG : ∀ v, G v → Pser v.1)
    (hWH : Fits w (Hm + tS)) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ v, G v → RelO (SR.bits v.1) v.1)
    (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : HB ≤ snap.data.regs regHp ∧ snap.data.regs regHp ≤ hp_cur ∧ hp_cur ≤ Hm ∧
      Repr w enc HB (snap.data.regs regHp) snap.data.mem σ s (snap.data.regs regSt))
    (bs : List Bool) {q : Qt.denote} (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD) :
    DesSerOKV I w M enc (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst)
      (phaseProg (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body) lB tB snap bs
      (.prod Rt σ) (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Rt.denote × σ.denote) =>
        RelO p.1 v.1 ∧ HB ≤ p.2.data.regs regHp ∧ p.2.data.regs regHp ≤ hp_next ∧ hp_next ≤ Hm ∧
        Repr w enc HB (p.2.data.regs regHp) p.2.data.mem σ v.2 (p.2.data.regs regSt)) G := by
  refine natDesSerOK_std hw M enc (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body lB tB
    HB hp_cur Hm tD tS LQ hLQ hnQ SR (stStoreCode FB) (pairLoadCode dst) hlB rfl rfl rfl rfl
    (by simp [natHandlePC, stStoreCode]) (by simp [natHandlePC, pairLoadCode]) Pser htS snap bs q
    hL.2.1 hWH hinv.1 hinv.2.1 (by omega) hin hqEnc hqOK hqFit htD _ id _ G fun cD hD => ?_
  obtain ⟨hsafe, f1, f2, hHB1, hD2, -, hframe⟩ :=
    natPhase_stStore_frame (Hm := Hm) (tB := tB) (fits_mono (by omega) hWH) hL hinv.1 hinv.2.1 hinv.2.2.2 hin (by omega) hD
  exact ⟨hsafe, hframe, fun v c' hv hG =>
    natPhase_pairLoad_post SR RelO Pser G hPG hOut hWH hL.2.2 hHm f1 (by rw [f2]; omega) (by rw [f2]; omega) hv hG⟩

/-- Core arbitrary-ceiling 1-stage `finish` phase `DesSerOKV`. -/
theorem natDesSerOK_finishVR_core {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (FB HB dst room hp_cur Hm xMax lB tB tD tS : Nat)
    {σ Bt Ot : Ty S} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SO : NSerI w enc regLen Ot []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → Ot.denote → Prop) (Pser : Ot.denote → Prop) (G : Ot.denote → Prop)
    (hPG : ∀ v, G v → Pser v)
    (hWH : Fits w (Hm + tS)) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ Hm)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (hOut : ∀ o, G o → RelO (SO.bits o) o)
    (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : HB ≤ snap.data.regs regHp ∧ snap.data.regs regHp ≤ hp_cur ∧ hp_cur ≤ Hm ∧
      Repr w enc HB (snap.data.regs regHp) snap.data.mem σ s (snap.data.regs regSt))
    (bs : List Bool) {b : Bt.denote} (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD) :
    DesSerOKV I w M enc (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst)
      (phaseProg (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst) body) lB tB snap bs Ot
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => RelO p.1 o) G := by
  refine natDesSerOK_std hw M enc (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst) body lB tB
    HB hp_cur Hm tD tS LB hLB hnB SO (stStoreCode FB) (finLoadCode dst) hlB rfl rfl rfl rfl
    (by simp [natFinishPC, stStoreCode]) (by simp [natFinishPC, finLoadCode]) Pser htS snap bs b
    hL.2.1 hWH hinv.1 hinv.2.1 (by omega) hin hbEnc hbOK hbFit htD _ id _ G fun cD hD => ?_
  obtain ⟨hsafe, f1, f2, hHB1, hD2, -, hframe⟩ :=
    natPhase_stStore_frame (Hm := Hm) (tB := tB) (fits_mono (by omega) hWH) hL hinv.1 hinv.2.1 hinv.2.2.2 hin (by omega) hD
  exact ⟨hsafe, hframe, fun v c' hv hG =>
    natPhase_finLoad_post SO RelO Pser G hPG hOut hWH hL.2.2 f1 (by rw [f2]; omega) (by rw [f2]; omega) hv hG⟩

/-- Core arbitrary-ceiling 2-stage `chDone` phase `DesSerOKV`. -/
theorem natDesSerOK_cdVR_core {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat)
    {σ Bt Ct : Ty S} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SC : NSerI w enc regLen Ct []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → Ct.denote → Prop) (Pser : Ct.denote → Prop) (G : Ct.denote → Prop)
    (hPG : ∀ v, G v → Pser v)
    (hWH : Fits w (Hm + tS)) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ c, Pser c → 5 + SC.time c + 5 ≤ tS)
    (hOut : ∀ c, G c → RelO (SC.bits c) c)
    (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : HB ≤ snap.data.regs regHp ∧ snap.data.regs regHp ≤ hp_cur ∧ hp_cur ≤ Hm ∧
      Repr w enc HB (snap.data.regs regHp) snap.data.mem σ s (snap.data.regs regSt))
    (bs : List Bool) {b : Bt.denote} (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD) :
    DesSerOKV I w M enc (natCdPC hw FB room xMax lB tD tS LB hLB SC dst)
      (phaseProg (natCdPC hw FB room xMax lB tD tS LB hLB SC dst) body) lB tB snap bs Ct
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c : Ct.denote) =>
        RelO p.1 c ∧ HB ≤ p.2.data.regs regHp ∧ p.2.data.regs regHp ≤ hp_next ∧ hp_next ≤ Hm ∧
        Repr w enc HB (p.2.data.regs regHp) p.2.data.mem σ s (p.2.data.regs regSt)) G := by
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  refine natDesSerOK_std hw M enc (natCdPC hw FB room xMax lB tD tS LB hLB SC dst) body lB tB
    HB hp_cur Hm tD tS LB hLB hnB SC (stStoreCode FB) (cdLoadCode dst) hlB rfl rfl rfl rfl
    (by simp [natCdPC, stStoreCode]) (by simp [natCdPC, cdLoadCode, finLoadCode]) Pser htS snap bs b
    hHB0 hWH hinv.1 hinv.2.1 (by omega) hin hbEnc hbOK hbFit htD _ id _ G fun cD hD => ?_
  obtain ⟨hsafe, f1, f2, hHB1, hD2, hs, hframe⟩ :=
    natPhase_stStore_frame (tB := tB) hFm ⟨hdst, hHB0, hFB⟩ hinv.1 hinv.2.1 hinv.2.2.2 hin (by omega) hD
  refine ⟨hsafe, hframe, fun v c' ⟨d1, d2, d3, d4, d5⟩ hG => ?_⟩
  simp only [f1, f2, natCdPC] at d1 d2 d3 d4 d5
  obtain ⟨g1, g2, g3, -, g5⟩ := cdLoadCode_exec dst c'
  refine ⟨cdLoadCode_safe w dst c' (fits_mono (by omega) hFm) (by rw [d1]; exact fits_mono (by omega) hFm),
    v, hPG v hG, ⟨by rw [g1, g3, g5, d1]; exact d4, by rw [g3]; omega, by rw [g3]; omega, hWH⟩,
    fun c'' o1 o3 _ o5 o6 => ⟨by rw [o1]; exact hOut v hG, ?_⟩⟩
  simp only [haltSnap]; rw [o3, g3, o5, g2, d1, d5 FB (by omega) (Or.inl (by omega))]
  exact ⟨by omega, by omega, hHm, Repr_stable w enc (fun a _ ha2 => by rw [o6 a (by rw [g3]; exact ha2), g5]) σ s _
    (Repr_transfer w enc (fun a _ ha2 => d5 a ha2 (Or.inr (by omega))) d2 σ s _ hs)⟩

/-- Core arbitrary-ceiling 2-stage `resume` phase `DesSerOKV`. -/
theorem natDesSerOK_resVR_core {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat)
    {σ π Yt Rt : Ty S} (LY : Lay Yt) (hLY : LayW w LY) (hnY : NoListLay LY = true)
    (SR : NSerI w enc regLen Rt []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → Rt.denote → Prop) (Pser : Rt.denote → Prop)
    (G : (Ty.prod Rt σ).denote → Prop) (hPG : ∀ v, G v → Pser v.1)
    (hWH : Fits w (Hm + tS)) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ v, G v → RelO (SR.bits v.1) v.1)
    (snap : RAMSnapshot numRegs) (pv : π.denote) (s : σ.denote)
    (hinv : HB ≤ snap.data.regs regHp ∧ snap.data.regs regHp ≤ hp_cur ∧ hp_cur ≤ Hm ∧
      Repr w enc HB (snap.data.regs regHp) snap.data.mem (.prod π σ) (pv, s) (snap.data.regs regSt))
    (bs : List Bool) {y : Yt.denote} (hin : InOK w HB bs)
    (hyEnc : bs = layEnc enc LY y) (hyOK : LayOK enc LY y) (hyFit : ValFitsW w enc Yt y)
    (htD : ndesSlopeTD LY w bs.length ≤ tD) :
    DesSerOKV I w M enc (natResPC hw FB room xMax lB tD tS LY hLY SR dst)
      (phaseProg (natResPC hw FB room xMax lB tD tS LY hLY SR dst) body) lB tB snap bs
      (.prod Rt σ) (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, Yt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Rt.denote × σ.denote) =>
        RelO p.1 v.1 ∧ HB ≤ p.2.data.regs regHp ∧ p.2.data.regs regHp ≤ hp_next ∧ hp_next ≤ Hm ∧
        Repr w enc HB (p.2.data.regs regHp) p.2.data.mem σ v.2 (p.2.data.regs regSt)) G := by
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  obtain ⟨-, hHB0, hFB⟩ := hL; obtain ⟨hinv1, hinv2, -, ⟨xp0, xp1, xp2, xpA, xpB⟩⟩ := hinv
  refine natDesSerOK_std hw M enc (natResPC hw FB room xMax lB tD tS LY hLY SR dst) body lB tB
    HB hp_cur Hm tD tS LY hLY hnY SR (resGlue FB) (pairLoadCode dst) hlB rfl rfl rfl rfl
    (by simp [natResPC, resGlue, splitCode, store3Code]) (by simp [natResPC, pairLoadCode])
    Pser htS snap bs y hHB0 hWH hinv1 hinv2 (by omega) hin hyEnc hyOK hyFit htD _ id _ G ?_
  rintro cD ⟨hr, hD1, hD2, hDm, hDst⟩
  change snap.data.regs regHp ≤ _ at hD1; change _ ≤ snap.data.regs regHp + tD at hD2
  change ∀ a < snap.data.regs regHp, _ at hDm; change _ = snap.data.regs regSt at hDst
  have hmD : ∀ a, HB ≤ a → a < snap.data.regs regHp → cD.data.mem a = snap.data.mem a :=
    fun a _ ha => (hDm a ha).trans (writeWords_input_ge _ bs w a (by have := hin.2; omega))
  obtain ⟨f1, f2, e3⟩ := resGlue_exec FB cD
  rw [hDst, hmD _ (by omega) (by omega), hmD _ (by omega) (by omega)] at e3
  obtain ⟨u0, u1, u2, u3⟩ := upd3_apply cD.data.mem (snap.data.mem (snap.data.regs regSt + 1))
    (snap.data.mem (snap.data.regs regSt)) (cD.data.regs regX) FB
  exact ⟨resGlue_safe w FB cD (fits_mono (by omega) hFm) (by rw [hDst]; exact fits_mono (by omega) hFm),
    framePre3 hFm hHB0 hFB hdst f1 f2 (by omega) (by omega)
      (by rw [e3, u0]; exact Repr_transfer w enc (fun a h1 h2 => by rw [u3 a (Or.inr (by omega))]; exact hmD a h1 h2) hD1 σ s _ xpB)
      (by rw [e3, u1]; exact Repr_transfer w enc (fun a h1 h2 => by rw [u3 a (Or.inr (by omega))]; exact hmD a h1 h2) hD1 π pv _ xpA)
      (by rw [e3, u2]; exact Repr_stable w enc (fun a _ _ => u3 a (Or.inr (by omega))) Yt y _ hr),
    fun v c' hv hG => natPhase_pairLoad_post SR RelO Pser G hPG hOut hWH hFB hHm f1 (by rw [f2]; omega) (by rw [f2]; omega) hv hG⟩

/-- Core arbitrary-ceiling 2-stage `fin2` phase `DesSerOKV`. -/
theorem natDesSerOK_fin2VR_core {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (FB HB dst room hp_cur Hm xMax lB tB tD tS : Nat)
    {σ Bt Yt Ot : Ty S} (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY)
    (hnBY : NoListLay LBY = true) (SO : NSerI w enc regLen Ot [])
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → Ot.denote → Prop) (Pser : Ot.denote → Prop) (G : Ot.denote → Prop)
    (hPG : ∀ v, G v → Pser v)
    (hWH : Fits w (Hm + tS)) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : hp_cur + (tD + tB) ≤ Hm)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (hOut : ∀ o, G o → RelO (SO.bits o) o)
    (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : HB ≤ snap.data.regs regHp ∧ snap.data.regs regHp ≤ hp_cur ∧ hp_cur ≤ Hm ∧
      Repr w enc HB (snap.data.regs regHp) snap.data.mem σ s (snap.data.regs regSt))
    (bs : List Bool) {b : Bt.denote} {y : Yt.denote} (hin : InOK w HB bs)
    (hbyEnc : bs = layEnc enc LBY (b, y)) (hbyOK : LayOK enc LBY (b, y))
    (hbyFit : ValFitsW w enc (.prod Bt Yt) (b, y))
    (htD : ndesSlopeTD LBY w bs.length ≤ tD) :
    DesSerOKV I w M enc (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst)
      (phaseProg (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst) body) lB tB snap bs Ot
      (.cons s (.cons b (.cons y .nil)) : Env [σ, Bt, Yt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => RelO p.1 o) G := by
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  obtain ⟨-, hHB0, hFB⟩ := hL; obtain ⟨hinv1, hinv2, -, hinv3⟩ := hinv
  refine natDesSerOK_std hw M enc (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst) body lB tB
    HB hp_cur Hm tD tS LBY hLBY hnBY SO (finGlue FB) (finLoadCode dst) hlB rfl rfl rfl rfl
    (by simp [natFin2PC, finGlue, splitCode, store3Code]) (by simp [natFin2PC, finLoadCode])
    Pser htS snap bs (b, y) hHB0 hWH hinv1 hinv2 (by omega) hin hbyEnc hbyOK hbyFit htD _ id _ G ?_
  rintro cD ⟨⟨xr0, xr1, xr2, xrA, xrB⟩, hD1, hD2, hDm, hDst⟩
  change snap.data.regs regHp ≤ _ at hD1; change _ ≤ snap.data.regs regHp + tD at hD2
  change ∀ a < snap.data.regs regHp, _ at hDm; change _ = snap.data.regs regSt at hDst
  have hmD : ∀ a, HB ≤ a → a < snap.data.regs regHp → cD.data.mem a = snap.data.mem a :=
    fun a _ ha => (hDm a ha).trans (writeWords_input_ge _ bs w a (by have := hin.2; omega))
  obtain ⟨f1, f2, -, e4⟩ := finGlue_exec FB cD; rw [hDst] at e4
  obtain ⟨u0, u1, u2, u3⟩ := upd3_apply cD.data.mem (snap.data.regs regSt)
    (cD.data.mem (cD.data.regs regX)) (cD.data.mem (cD.data.regs regX + 1)) FB
  exact ⟨finGlue_safe w FB cD (fits_mono (by omega) hFm) (fits_mono (by omega) hFm),
    framePre3 hFm hHB0 hFB hdst f1 f2 (by omega) (by omega)
      (by rw [e4, u0]; exact Repr_transfer w enc (fun a h1 h2 => by rw [u3 a (Or.inr (by omega))]; exact hmD a h1 h2) hD1 σ s _ hinv3)
      (by rw [e4, u1]; exact Repr_stable w enc (fun a _ _ => u3 a (Or.inr (by omega))) Bt b _ xrA)
      (by rw [e4, u2]; exact Repr_stable w enc (fun a _ _ => u3 a (Or.inr (by omega))) Yt y _ xrB),
    fun v c' hv hG => natPhase_finLoad_post SO RelO Pser G hPG hOut hWH hFB f1 (by rw [f2]; omega) (by rw [f2]; omega) hv hG⟩

/-- Core arbitrary-ceiling 2-stage `handlePre` phase `DesSerOKV`. -/
theorem natDesSerOK_preV_core {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool)
    (FB HB dst room hp_cur hp_next₁ hp_next₂ Hm xMax lB tB tD tS : Nat)
    {σ π Qt Rt Ct : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (rSer : NSerI w enc regLen Rt [true]) (chSer : NSerI w enc regLen Ct [true])
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    {β : Type} (rd : Rt.denote → β) (decR : List Bool → β) (decCh : List Bool → Ct.denote)
    (Pser : (Ty.sum Rt Ct).denote → Prop)
    (G : (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote → Prop)
    (hPGL : ∀ r s', G (.inl (r, s')) → Pser (.inl r))
    (hPGR : ∀ c pv s', G (.inr (c, pv, s')) → Pser (.inr c))
    (hWH : Fits w (Hm + tS)) (hL : LayoutOK FB HB dst room)
    (hΔ₁ : hp_cur + (tD + tB + 2) ≤ hp_next₁) (hHm₁ : hp_next₁ ≤ Hm)
    (hΔ₂ : hp_cur + (tD + tB + 2) ≤ hp_next₂) (hHm₂ : hp_next₂ ≤ Hm)
    (htSL : ∀ r, Pser (.inl r) → 30 + rSer.time r ≤ tS)
    (htSR : ∀ c, Pser (.inr c) → 30 + chSer.time c ≤ tS)
    (hOutL : ∀ r, Pser (.inl r) → decR (rSer.bits r) = rd r)
    (hOutR : ∀ c, Pser (.inr c) → decCh (chSer.bits c) = c)
    (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : HB ≤ snap.data.regs regHp ∧ snap.data.regs regHp ≤ hp_cur ∧ hp_cur ≤ Hm ∧
      Repr w enc HB (snap.data.regs regHp) snap.data.mem σ s (snap.data.regs regSt))
    (bs : List Bool) {q : Qt.denote} (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD) :
    DesSerOKV I w M enc (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst)
      (phaseProg (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst) body) lB tB snap bs
      (.sum (.prod Rt σ) (.prod Ct (.prod π σ))) (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
           (o : (Rt.denote × σ.denote) ⊕ (Ct.denote × π.denote × σ.denote)) =>
        match o with
        | .inl (v, s') =>
            ∃ resp, p.1 = false :: resp ∧ decR resp = rd v ∧
              HB ≤ p.2.data.regs regHp ∧ p.2.data.regs regHp ≤ hp_next₁ ∧ hp_next₁ ≤ Hm ∧
              Repr w enc HB (p.2.data.regs regHp) p.2.data.mem σ s' (p.2.data.regs regSt)
        | .inr (c, pv, s') =>
            ∃ chBits, p.1 = true :: chBits ∧ decCh chBits = c ∧
              HB ≤ p.2.data.regs regHp ∧ p.2.data.regs regHp ≤ hp_next₂ ∧ hp_next₂ ≤ Hm ∧
              Repr w enc HB (p.2.data.regs regHp) p.2.data.mem (.prod π σ) (pv, s')
                (p.2.data.regs regSt)) G := by
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  have htS_sum : ∀ u, Pser u → 5 + (preSumSer rSer chSer).time u + 5 ≤ tS := by
    have hn0 : (navCode ([] : List Bool)).length = 1 := rfl
    rintro (r | c) hu <;> [have := htSL r hu; have := htSR c hu] <;>
      · dsimp only [preSumSer, nserSum]; rw [hn0]; omega
  refine natDesSerOK_std hw M enc (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst) body lB tB
    HB hp_cur Hm tD tS LQ hLQ hnQ (preSumSer rSer chSer) (stStoreCode FB) (preLoadCode dst) hlB
    rfl rfl rfl rfl (by simp [natPrePC, stStoreCode]) (by simp [natPrePC, preLoadCode]) Pser htS_sum
    snap bs q hL.2.1 hWH hinv.1 hinv.2.1 (by omega) hin hqEnc hqOK hqFit htD _ id _ G fun cD hD => ?_
  obtain ⟨hsafe, f1, f2, hHB1, hD2, -, hframe⟩ :=
    natPhase_stStore_frame (tB := tB) hFm hL hinv.1 hinv.2.1 hinv.2.2.2 hin (by omega) hD
  refine ⟨hsafe, hframe, fun v c' ⟨d1, d2, d3, d4, _⟩ hG => ?_⟩
  simp only [f1, f2, natPrePC] at d1 d2 d3 d4
  obtain ⟨g1, g2, g3, -, g5⟩ := preLoadCode_exec dst c'; rw [d1] at g2 g5
  set cL := execs (preLoadCode dst) c'
  obtain ⟨u0, u1, u2⟩ := upd2_apply c'.data.mem (c'.data.mem (c'.data.mem (FB + dst)))
    (c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1))) (c'.data.regs regHp)
  have hagL : AgreeOn HB (c'.data.regs regHp) c'.data.mem cL.data.mem := fun a _ ha => by rw [g5]; exact u2 a ha
  have hSPre : SafeAll w (preLoadCode dst) c' := by
    obtain ⟨p0, p1, p2, _, q0, q1, q2, _, _⟩ : 0 < c'.data.mem (FB + dst) ∧ HB ≤ c'.data.mem (FB + dst) ∧
        c'.data.mem (FB + dst) + 2 ≤ c'.data.regs regHp ∧ True ∧
        0 < c'.data.mem (c'.data.mem (FB + dst) + 1) ∧ HB ≤ c'.data.mem (c'.data.mem (FB + dst) + 1) ∧
        c'.data.mem (c'.data.mem (FB + dst) + 1) + 2 ≤ c'.data.regs regHp ∧ True ∧ True := by
      rcases v with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact ⟨d4.1, d4.2.1, d4.2.2.1, trivial, d4.2.2.2.2.1, d4.2.2.2.2.2.1, d4.2.2.2.2.2.2.1, trivial, trivial⟩
    have := hL.2.2; exact preLoadCode_safe w dst c' (fits_mono (by omega) hFm)
      (by rw [d1]; exact fits_mono (by omega) hFm) (by rw [d1]; omega) (by rw [d1]; omega) (fits_mono (by omega) hFm)
  have hSnap : ∀ (τ : Ty S) (stV : τ.denote) (hpN : Nat), hp_cur + (tD + tB + 2) ≤ hpN → hpN ≤ Hm →
      Repr w enc HB (c'.data.regs regHp) c'.data.mem τ stV (c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1) + 1)) →
      ∀ c'', c''.data.regs regHp = cL.data.regs regHp → c''.data.regs regSt = cL.data.regs regSt →
        (∀ a, a < cL.data.regs regHp → c''.data.mem a = cL.data.mem a) →
        HB ≤ (haltSnap w regOut regLen c'').data.regs regHp ∧ (haltSnap w regOut regLen c'').data.regs regHp ≤ hpN ∧ hpN ≤ Hm ∧
        Repr w enc HB ((haltSnap w regOut regLen c'').data.regs regHp) (haltSnap w regOut regLen c'').data.mem τ stV
          ((haltSnap w regOut regLen c'').data.regs regSt) := by
    intro τ stV hpN hΔN hHmN hStR c'' o3 o5 o6
    simp only [haltSnap]; rw [o3, g3, o5, g2]
    exact ⟨by omega, by omega, hHmN, Repr_stable w enc (fun a _ ha => o6 a (by rw [g3]; exact ha)) τ stV _
      (Repr_transfer w enc hagL (hp' := c'.data.regs regHp + 2) (by omega) τ stV _ hStR)⟩
  rcases v with ⟨r, s'⟩ | ⟨c, pv, s'⟩
  · obtain ⟨_, _, _, ptag, _, _, _, hrR, hsR⟩ := d4; have hPr := hPGL r s' hG
    exact ⟨hSPre, .inl r, hPr,
      ⟨by rw [g1, g3]; exact ⟨by omega, by omega, le_rfl, by rw [g5, u0, ptag],
          by rw [show cL.data.mem (c'.data.regs regHp + 1) = _ from by rw [g5, u1]]
             exact Repr_transfer w enc hagL (hp' := c'.data.regs regHp + 2) (by omega) Rt r _ hrR⟩,
        by rw [g3]; omega, by rw [g3]; omega, hWH⟩,
      fun c'' o1 o3 _ o5 o6 => ⟨rSer.bits r, o1, hOutL r hPr, hSnap σ s' hp_next₁ hΔ₁ hHm₁ hsR c'' o3 o5 o6⟩⟩
  · obtain ⟨_, _, _, ptag, _, _, _, hcR, hpsR⟩ := d4; have hPc := hPGR c pv s' hG
    exact ⟨hSPre, .inr c, hPc,
      ⟨by rw [g1, g3]; exact ⟨by omega, by omega, le_rfl, by rw [g5, u0, ptag],
          by rw [show cL.data.mem (c'.data.regs regHp + 1) = _ from by rw [g5, u1]]
             exact Repr_transfer w enc hagL (hp' := c'.data.regs regHp + 2) (by omega) Ct c _ hcR⟩,
        by rw [g3]; omega, by rw [g3]; omega, hWH⟩,
      fun c'' o1 o3 _ o5 o6 => ⟨chSer.bits c, o1, hOutR c hPc, hSnap (.prod π σ) (pv, s') hp_next₂ hΔ₂ hHm₂ hpsR c'' o3 o5 o6⟩⟩

private theorem invN_to_core {w HB Δ Q k : Nat} {σ : Ty S}
    {enc : (b : S.Base) → S.den b → List Bool} {snap : RAMSnapshot numRegs} {s : σ.denote}
    (hk : k ≤ Q) (h : InvN w enc HB Δ Q σ k snap s) :
    HB ≤ snap.data.regs regHp ∧ snap.data.regs regHp ≤ HB + (Q - k + 1) * Δ ∧
      HB + (Q - k + 1) * Δ ≤ Hmax HB Δ Q ∧
      Repr w enc HB (snap.data.regs regHp) snap.data.mem σ s (snap.data.regs regSt) :=
  ⟨h.1, h.2.1, by unfold Hmax; have := Nat.mul_le_mul_right Δ (show Q - k + 1 ≤ Q + 2 by omega); omega, h.2.2⟩

private theorem invN_step_le {HB Δ Q k k' : Nat} (hk : k' < k) (hkQ : k ≤ Q) :
    HB + (Q - k + 1) * Δ + Δ ≤ HB + (Q - k' + 1) * Δ ∧ HB + (Q - k' + 1) * Δ ≤ Hmax HB Δ Q := by
  have h1 : (Q - k + 1) * Δ + Δ ≤ (Q - k' + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : (Q - k' + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  unfold Hmax; omega

/-- **1. Init phase `DesSerOKV` (`natDesSerOK_initVR`)** at `m := id`. -/
theorem natDesSerOK_initVR {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    {σ Xt At : Ty S} (LX : Lay Xt) (hLX : LayW w LX) (hnX : NoListLay LX = true)
    (SA : NSerI w enc regLen At []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → At.denote → Prop) (Pser : At.denote → Prop)
    (G : (Ty.prod At σ).denote → Prop) (hPG : ∀ v, G v → Pser v.1)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    {x : Xt.denote}
    (htD : ∀ bs : List Bool, bs = layEnc enc LX x → ndesSlopeTD LX w bs.length ≤ tD)
    (htS : ∀ a, Pser a → 5 + SA.time a + 5 ≤ tS)
    (hOut : ∀ v, G v → RelO (SA.bits v.1) v.1)
    (bs : List Bool) (hin : InOK w HB bs)
    (hxEnc : bs = layEnc enc LX x) (hxOK : LayOK enc LX x) (hxFit : ValFitsW w enc Xt x) :
    DesSerOKV I w M enc (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst)
      (phaseProg (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst) body) lB tB
      (RAMSnapshot.empty numRegs) bs (.prod At σ) (.cons x .nil : Env [Xt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : At.denote × σ.denote) =>
        RelO p.1 z.1 ∧ InvN w enc HB Δ Q σ Q p.2 z.2) G := by
  refine desSerOKV_mono (natDesSerOK_initVR_core hw M enc FB HB dst room (HB + Δ) (Hmax HB Δ Q)
    xMax lB tB tD tS LX hLX hnX SA body hlB RelO Pser G hPG hW.2 hL (by omega)
    (by unfold Hmax; have := Nat.le_mul_of_pos_left Δ (show 0 < Q + 2 by omega); omega)
    htD htS hOut bs hin hxEnc hxOK hxFit) fun p z ⟨h1, h2, h3, _, h4⟩ =>
      ⟨h1, by simp only [InvN, Nat.sub_self, zero_add, one_mul]; exact ⟨h2, h3, h4⟩⟩

/-- **Init phase `DesSerOK`** matching `RedHolesRB.dsInit` and `RedHoles2NYB.dsInit` directly! -/
theorem natDesSerOK_init {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    {σ Xt At : Ty S} (LX : Lay Xt) (hLX : LayW w LX) (hnX : NoListLay LX = true)
    (SA : NSerI w enc regLen At []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (dec : List Bool → At.denote)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (bs : List Bool) {x : Xt.denote} (hin : InOK w HB bs)
    (hxEnc : bs = layEnc enc LX x) (hxOK : LayOK enc LX x) (hxFit : ValFitsW w enc Xt x)
    (htD : ndesSlopeTD LX w bs.length ≤ tD)
    (htS : ∀ a, 5 + SA.time a + 5 ≤ tS)
    (hOut : ∀ a, dec (SA.bits a) = a) :
    DesSerOK I w M enc (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst)
      (phaseProg (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst) body) lB tB
      (RAMSnapshot.empty numRegs) bs (.prod At σ) (.cons x .nil : Env [Xt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : At.denote × σ.denote) =>
        dec p.1 = z.1 ∧ InvN w enc HB Δ Q σ Q p.2 z.2) :=
  desSerOK_of_V (natDesSerOK_initVR hw M enc FB HB dst room Δ Q xMax lB tB tD tS LX hLX hnX SA
    body hlB (fun bs' a => dec bs' = a) (fun _ => True) (fun _ => True) (fun _ _ => trivial)
    hW hL hΔ (x := x) (fun bs' hb => by rw [hb, ← hxEnc]; exact htD) (fun a _ => htS a)
    (fun v _ => hOut v.1) bs hin hxEnc hxOK hxFit)

/-- **2. Handle / handlePost phase `DesSerOKV` (`natDesSerOK_handleVR`)** at `m := id`. -/
theorem natDesSerOK_handleVR {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    {σ Qt Rt : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : NSerI w enc regLen Rt []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → Rt.denote → Prop) (Pser : Rt.denote → Prop)
    (G : (Ty.prod Rt σ).denote → Prop) (hPG : ∀ v, G v → Pser v.1)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ v, G v → RelO (SR.bits v.1) v.1)
    (k k' : Nat) (hk : k' < k) (hkQ : k ≤ Q) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w enc HB Δ Q σ k snap s)
    (bs : List Bool) {q : Qt.denote} (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD) :
    DesSerOKV I w M enc (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst)
      (phaseProg (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body) lB tB snap bs
      (.prod Rt σ) (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Rt.denote × σ.denote) =>
        RelO p.1 v.1 ∧ InvN w enc HB Δ Q σ k' p.2 v.2) G := by
  have ⟨h1, h2⟩ := invN_step_le (HB := HB) (Δ := Δ) hk hkQ
  refine desSerOKV_mono (natDesSerOK_handleVR_core hw M enc FB HB dst room
    (HB + (Q - k + 1) * Δ) (HB + (Q - k' + 1) * Δ) (Hmax HB Δ Q) xMax lB tB tD tS LQ hLQ hnQ SR
    body hlB RelO Pser G hPG hW.2 hL (by omega) h2 htS hOut snap s (invN_to_core hkQ hinv)
    bs hin hqEnc hqOK hqFit htD) fun _ _ ⟨a, b, c, _, d⟩ => ⟨a, b, c, d⟩

/-- **1-stage `dsStep` (`DesSerOKG`)** matching `RedHolesRB.dsStep` directly! -/
theorem natDesSerOKG_step {O : Ops S} {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (FB HB dst room Δ qFuel xMax lB tB tD tS : Nat) {σ Qt Rt : Ty S}
    (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : NSerI w enc regLen Rt []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Qt] (.prod Rt σ))
    {β : Type} (rd : Rt.denote → β) (dec : List Bool → β) (Pser : Rt.denote → Prop)
    {s : σ.denote} {q : Qt.denote}
    (hPG : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil))), Pser v.1)
    (hW : NatWidthOK w HB Δ qFuel tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ r, Pser r → dec (SR.bits r) = rd r)
    {n : Nat} (hn : n < qFuel) {snap : RAMSnapshot numRegs}
    (hinv : InvN w enc HB Δ qFuel σ (n + 1) snap s)
    {bs : List Bool} (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD) :
    DesSerOKG I w M enc A (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst)
      (phaseProg (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body) lB tB snap bs cm
      (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Rt.denote × σ.denote) =>
        dec p.1 = rd v.1 ∧ InvN w enc HB Δ qFuel σ n p.2 v.2) :=
  desSerOKG_of_V (natDesSerOK_handleVR hw M enc FB HB dst room Δ qFuel xMax lB tB tD tS LQ hLQ
    hnQ SR body hlB (fun bs' r => dec bs' = rd r) Pser _ hPG hW hL hΔ htS
    (fun v hv => hOut v.1 (hPG v hv)) (n + 1) n (Nat.lt_succ_self n) hn snap s hinv bs hin hqEnc
    hqOK hqFit htD)

/-- **3. 1-stage finish phase `DesSerOKV` (`natDesSerOK_finishVR`)**. -/
theorem natDesSerOK_finishVR {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    {σ Bt Ot : Ty S} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SO : NSerI w enc regLen Ot []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → Ot.denote → Prop) (Pser : Ot.denote → Prop) (G : Ot.denote → Prop)
    (hPG : ∀ v, G v → Pser v)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (hOut : ∀ o, G o → RelO (SO.bits o) o)
    (k : Nat) (hkQ : k ≤ Q) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w enc HB Δ Q σ k snap s)
    (bs : List Bool) {b : Bt.denote} (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD) :
    DesSerOKV I w M enc (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst)
      (phaseProg (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst) body) lB tB snap bs Ot
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => RelO p.1 o) G := by
  have hle : (Q - k + 1) * Δ + Δ ≤ (Q + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  exact natDesSerOK_finishVR_core hw M enc FB HB dst room (HB + (Q - k + 1) * Δ) (Hmax HB Δ Q)
    xMax lB tB tD tS LB hLB hnB SO body hlB RelO Pser G hPG hW.2 hL (by unfold Hmax; omega)
    htS hOut snap s (invN_to_core hkQ hinv) bs hin hbEnc hbOK hbFit htD

/-- **1-stage `dsFin` (`DesSerOKG`)** matching `RedHolesRB.dsFin` directly! -/
theorem natDesSerOKG_fin {O : Ops S} {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (FB HB dst room Δ qFuel xMax lB tB tD tS : Nat) {σ Bt Ot : Ty S}
    (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SO : NSerI w enc regLen Ot []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ot) (dec : List Bool → Ot.denote) (Pser : Ot.denote → Prop)
    {s : σ.denote} {b : Bt.denote}
    (hPG : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hW : NatWidthOK w HB Δ qFuel tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (hOut : ∀ o, Pser o → dec (SO.bits o) = o)
    {n : Nat} (hn : n ≤ qFuel) {snap : RAMSnapshot numRegs}
    (hinv : InvN w enc HB Δ qFuel σ n snap s)
    {bs : List Bool} (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD) :
    DesSerOKG I w M enc A (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst)
      (phaseProg (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst) body) lB tB snap bs cm
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => dec p.1 = o) :=
  desSerOKG_of_V (natDesSerOK_finishVR hw M enc FB HB dst room Δ qFuel xMax lB tB tD tS LB hLB
    hnB SO body hlB (fun bs' o => dec bs' = o) Pser _ hPG hW hL hΔ htS
    (fun o ho => hOut o (hPG o ho)) n hn snap s hinv bs hin hbEnc hbOK hbFit htD)

/-- **4. 2-stage `chDone` phase `DesSerOKV` (`natDesSerOK_cdVR`)**. -/
theorem natDesSerOK_cdVR {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    {σ Bt Ct : Ty S} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SC : NSerI w enc regLen Ct []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → Ct.denote → Prop) (Pser : Ct.denote → Prop) (G : Ct.denote → Prop)
    (hPG : ∀ v, G v → Pser v)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htS : ∀ c, Pser c → 5 + SC.time c + 5 ≤ tS)
    (hOut : ∀ c, G c → RelO (SC.bits c) c)
    (k k' : Nat) (hk : k' < k) (hkQ : k ≤ Q) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w enc HB Δ Q σ k snap s)
    (bs : List Bool) {b : Bt.denote} (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD) :
    DesSerOKV I w M enc (natCdPC hw FB room xMax lB tD tS LB hLB SC dst)
      (phaseProg (natCdPC hw FB room xMax lB tD tS LB hLB SC dst) body) lB tB snap bs Ct
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c : Ct.denote) =>
        RelO p.1 c ∧ InvN w enc HB Δ Q σ k' p.2 s) G := by
  have ⟨h1, h2⟩ := invN_step_le (HB := HB) (Δ := Δ) hk hkQ
  refine desSerOKV_mono (natDesSerOK_cdVR_core hw M enc FB HB dst room
    (HB + (Q - k + 1) * Δ) (HB + (Q - k' + 1) * Δ) (Hmax HB Δ Q) xMax lB tB tD tS LB hLB hnB SC
    body hlB RelO Pser G hPG hW.2 hL (by omega) h2 htS hOut snap s (invN_to_core hkQ hinv)
    bs hin hbEnc hbOK hbFit htD) fun _ _ ⟨a, b, c, _, d⟩ => ⟨a, b, c, d⟩

/-- **2-stage `dsCD` (`DesSerOKG`)** matching `RedHoles2NYB.dsCD` (`Inv1N` → `Inv2N`) directly! -/
theorem natDesSerOKG_cd {O : Ops S} {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : Nat) {σ Bt Ct : Ty S}
    (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SC : NSerI w enc regLen Ct []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ct) (dec : List Bool → Ct.denote) (Pser : Ct.denote → Prop)
    {s : σ.denote} {b : Bt.denote}
    (hPG : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htS : ∀ c, Pser c → 5 + SC.time c + 5 ≤ tS)
    (hOut : ∀ c, Pser c → dec (SC.bits c) = c)
    {n : Nat} (hn : n ≤ q₁) {snap : RAMSnapshot numRegs}
    (hinv : Inv1N w enc HB Δ q₁ q₂ σ n snap s)
    {bs : List Bool} (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD) :
    DesSerOKG I w M enc A (natCdPC hw FB room xMax lB tD tS LB hLB SC dst)
      (phaseProg (natCdPC hw FB room xMax lB tD tS LB hLB SC dst) body) lB tB snap bs cm
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c : Ct.denote) =>
        dec p.1 = c ∧ Inv2N w enc HB Δ q₁ q₂ σ q₂ p.2 s) :=
  desSerOKG_of_V (natDesSerOK_cdVR hw M enc FB HB dst room Δ (q₁ + q₂ + 1) xMax lB tB tD tS
    LB hLB hnB SC body hlB (fun bs' c => dec bs' = c) Pser _ hPG hW hL hΔ htS
    (fun c hc => hOut c (hPG c hc)) (n + q₂ + 1) q₂ (by omega) (by omega) snap s hinv bs hin
    hbEnc hbOK hbFit htD)

/-- **5. 2-stage `resume` phase `DesSerOKV` (`natDesSerOK_resVR`)**. -/
theorem natDesSerOK_resVR {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    {σ π Yt Rt : Ty S} (LY : Lay Yt) (hLY : LayW w LY) (hnY : NoListLay LY = true)
    (SR : NSerI w enc regLen Rt []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → Rt.denote → Prop) (Pser : Rt.denote → Prop)
    (G : (Ty.prod Rt σ).denote → Prop) (hPG : ∀ v, G v → Pser v.1)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : tD + tB ≤ Δ)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ v, G v → RelO (SR.bits v.1) v.1)
    (k k' : Nat) (hk : k' < k) (hkQ : k ≤ Q) (snap : RAMSnapshot numRegs)
    (pv : π.denote) (s : σ.denote) (hinv : InvN w enc HB Δ Q (.prod π σ) k snap (pv, s))
    (bs : List Bool) {y : Yt.denote} (hin : InOK w HB bs)
    (hyEnc : bs = layEnc enc LY y) (hyOK : LayOK enc LY y) (hyFit : ValFitsW w enc Yt y)
    (htD : ndesSlopeTD LY w bs.length ≤ tD) :
    DesSerOKV I w M enc (natResPC hw FB room xMax lB tD tS LY hLY SR dst)
      (phaseProg (natResPC hw FB room xMax lB tD tS LY hLY SR dst) body) lB tB snap bs
      (.prod Rt σ) (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, Yt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Rt.denote × σ.denote) =>
        RelO p.1 v.1 ∧ InvN w enc HB Δ Q σ k' p.2 v.2) G := by
  have ⟨h1, h2⟩ := invN_step_le (HB := HB) (Δ := Δ) hk hkQ
  refine desSerOKV_mono (natDesSerOK_resVR_core hw M enc FB HB dst room
    (HB + (Q - k + 1) * Δ) (HB + (Q - k' + 1) * Δ) (Hmax HB Δ Q) xMax lB tB tD tS LY hLY hnY SR
    body hlB RelO Pser G hPG hW.2 hL hdst (by omega) h2 htS hOut snap pv s (invN_to_core hkQ hinv)
    bs hin hyEnc hyOK hyFit htD) fun _ _ ⟨a, b, c, _, d⟩ => ⟨a, b, c, d⟩

/-- **6. 2-stage finish phase `DesSerOKV` (`natDesSerOK_fin2VR`)**. -/
theorem natDesSerOK_fin2VR {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    {σ Bt Yt Ot : Ty S} (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY)
    (hnBY : NoListLay LBY = true) (SO : NSerI w enc regLen Ot [])
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → Ot.denote → Prop) (Pser : Ot.denote → Prop) (G : Ot.denote → Prop)
    (hPG : ∀ v, G v → Pser v)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : tD + tB ≤ Δ)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (hOut : ∀ o, G o → RelO (SO.bits o) o)
    (k : Nat) (hkQ : k ≤ Q) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w enc HB Δ Q σ k snap s)
    (bs : List Bool) {b : Bt.denote} {y : Yt.denote} (hin : InOK w HB bs)
    (hbyEnc : bs = layEnc enc LBY (b, y)) (hbyOK : LayOK enc LBY (b, y))
    (hbyFit : ValFitsW w enc (.prod Bt Yt) (b, y))
    (htD : ndesSlopeTD LBY w bs.length ≤ tD) :
    DesSerOKV I w M enc (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst)
      (phaseProg (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst) body) lB tB snap bs Ot
      (.cons s (.cons b (.cons y .nil)) : Env [σ, Bt, Yt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => RelO p.1 o) G := by
  have hle : (Q - k + 1) * Δ + Δ ≤ (Q + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  exact natDesSerOK_fin2VR_core hw M enc FB HB dst room (HB + (Q - k + 1) * Δ) (Hmax HB Δ Q)
    xMax lB tB tD tS LBY hLBY hnBY SO body hlB RelO Pser G hPG hW.2 hL hdst (by unfold Hmax; omega)
    htS hOut snap s (invN_to_core hkQ hinv) bs hin hbyEnc hbyOK hbyFit htD

/-- **2-stage `dsFin` (`DesSerOKG`)** matching `RedHoles2NYB.dsFin` directly! -/
theorem natDesSerOKG_fin2 {O : Ops S} {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : Nat) {σ Bt Yt Ot : Ty S}
    (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY) (hnBY : NoListLay LBY = true)
    (SO : NSerI w enc regLen Ot []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt, Yt] Ot) (dec : List Bool → Ot.denote) (Pser : Ot.denote → Prop)
    {s : σ.denote} {b : Bt.denote} {y : Yt.denote}
    (hPG : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons b (.cons y .nil)))), Pser v)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : tD + tB ≤ Δ)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (hOut : ∀ o, Pser o → dec (SO.bits o) = o)
    {n : Nat} (hn : n ≤ q₂) {snap : RAMSnapshot numRegs}
    (hinv : Inv2N w enc HB Δ q₁ q₂ σ n snap s)
    {bs : List Bool} (hin : InOK w HB bs)
    (hbyEnc : bs = layEnc enc LBY (b, y)) (hbyOK : LayOK enc LBY (b, y))
    (hbyFit : ValFitsW w enc (.prod Bt Yt) (b, y))
    (htD : ndesSlopeTD LBY w bs.length ≤ tD) :
    DesSerOKG I w M enc A (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst)
      (phaseProg (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst) body) lB tB snap bs cm
      (.cons s (.cons b (.cons y .nil)) : Env [σ, Bt, Yt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => dec p.1 = o) :=
  desSerOKG_of_V (natDesSerOK_fin2VR hw M enc FB HB dst room Δ (q₁ + q₂ + 1) xMax lB tB tD tS
    LBY hLBY hnBY SO body hlB (fun bs' o => dec bs' = o) Pser _ hPG hW hL hdst hΔ htS
    (fun o ho => hOut o (hPG o ho)) n (by omega) snap s hinv bs hin hbyEnc hbyOK hbyFit htD)

/-- **7. 2-stage `handlePre` phase `DesSerOKV` (`natDesSerOK_preV`, zero `shift1Code`!)**. -/
theorem natDesSerOK_preV {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    {σ π Qt Rt Ct : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (rSer : NSerI w enc regLen Rt [true]) (chSer : NSerI w enc regLen Ct [true])
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    {β : Type} (rd : Rt.denote → β) (decR : List Bool → β) (decCh : List Bool → Ct.denote)
    (Pser : (Ty.sum Rt Ct).denote → Prop)
    (G : (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote → Prop)
    (hPGL : ∀ r s', G (.inl (r, s')) → Pser (.inl r))
    (hPGR : ∀ c pv s', G (.inr (c, pv, s')) → Pser (.inr c))
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB + 2 ≤ Δ)
    (htSL : ∀ r, Pser (.inl r) → 30 + rSer.time r ≤ tS)
    (htSR : ∀ c, Pser (.inr c) → 30 + chSer.time c ≤ tS)
    (hOutL : ∀ r, Pser (.inl r) → decR (rSer.bits r) = rd r)
    (hOutR : ∀ c, Pser (.inr c) → decCh (chSer.bits c) = c)
    (k k₁ k₂ : Nat) (hk₁ : k₁ < k) (hk₂ : k₂ < k) (hkQ : k ≤ Q)
    (snap : RAMSnapshot numRegs) (s : σ.denote) (hinv : InvN w enc HB Δ Q σ k snap s)
    (bs : List Bool) {q : Qt.denote} (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD) :
    DesSerOKV I w M enc (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst)
      (phaseProg (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst) body) lB tB snap bs
      (.sum (.prod Rt σ) (.prod Ct (.prod π σ))) (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
           (o : (Rt.denote × σ.denote) ⊕ (Ct.denote × π.denote × σ.denote)) =>
        match o with
        | .inl (v, s') =>
            ∃ resp, p.1 = false :: resp ∧ decR resp = rd v ∧ InvN w enc HB Δ Q σ k₁ p.2 s'
        | .inr (c, pv, s') =>
            ∃ chBits, p.1 = true :: chBits ∧ decCh chBits = c ∧
              InvN w enc HB Δ Q (.prod π σ) k₂ p.2 (pv, s')) G := by
  have ⟨h1a, h1b⟩ := invN_step_le (HB := HB) (Δ := Δ) hk₁ hkQ
  have ⟨h2a, h2b⟩ := invN_step_le (HB := HB) (Δ := Δ) hk₂ hkQ
  refine desSerOKV_mono (natDesSerOK_preV_core hw M enc FB HB dst room
    (HB + (Q - k + 1) * Δ) (HB + (Q - k₁ + 1) * Δ) (HB + (Q - k₂ + 1) * Δ) (Hmax HB Δ Q)
    xMax lB tB tD tS LQ hLQ hnQ rSer chSer body hlB rd decR decCh Pser G hPGL hPGR hW.2 hL
    (by omega) h1b (by omega) h2b htSL htSR hOutL hOutR snap s (invN_to_core hkQ hinv)
    bs hin hqEnc hqOK hqFit htD) fun p o => by
      rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
      · rintro ⟨resp, h1, h2, h3, h4, -, h5⟩; exact ⟨resp, h1, h2, h3, h4, h5⟩
      · rintro ⟨ch, h1, h2, h3, h4, -, h5⟩; exact ⟨ch, h1, h2, h3, h4, h5⟩

end PhaseProofs

/-! ## 4. PQXDH `LayW` witnesses, linear step/serializer budgets, and `KeyInd`/`Auth` wrappers -/

section PqSpecializations

theorem layW_unit (w : Nat) : LayW w unitLay := trivial
theorem layW_bool (w : Nat) : LayW w boolLay := trivial
theorem layW_pb {w : Nat} (_hw : 8 ≤ w) (k : ℕ+) : LayW w (pbPqLay k) := trivial
theorem layW_pbPair {w : Nat} (_hw : 8 ≤ w) (a b : ℕ+) : LayW w (pbPairLay a b) := ⟨trivial, trivial⟩
theorem layW_optPb {w : Nat} (_hw : 8 ≤ w) (k : ℕ+) : LayW w (optPbLay k) := trivial
theorem layW_fin2Pair {w : Nat} {t : Ty pqAtomicSig} {L : Lay t} (hL : LayW w L) :
    LayW w (fin2PairLay L) := ⟨trivial, hL⟩

theorem layW_keyIndQ (S : Setup) {w : Nat} (hw : 64 ≤ w) : LayW w (keyIndQLay S) :=
  layW_of_le (keyIndQLay S) (le_trans (keyIndQLay_layWB_le S) (by omega))

theorem layW_authQ {w : Nat} (hw : 64 ≤ w) : LayW w authQLay :=
  layW_of_le authQLay (le_trans authQLay_layWB_le (by omega))

/-- Tight linear `tD` budget for `keyIndQLay S` on queries of bit-length `≤ n`:
`ndesSlopeTD (keyIndQLay S) w |encode q| ≤ 67 * n + w + 25020`. -/
theorem keyIndQ_ndesSlopeTD_le (S : Setup) {w n : Nat} (q : KeyIndQuery S)
    (hq : (BitCodec.encode q).length ≤ n) :
    ndesSlopeTD (keyIndQLay S) w (BitCodec.encode q).length ≤ 67 * n + w + 25020 := by
  have hs := keyIndQLay_laySlope S
  have hc := keyIndQLay_layConst_le S
  unfold ndesSlopeTD
  nlinarith

/-- Tight linear `tD` budget for `authQLay` on queries of bit-length `≤ n`:
`ndesSlopeTD authQLay w |encode q| ≤ 67 * n + w + 25020`. -/
theorem authQ_ndesSlopeTD_le {S : Setup} {w n : Nat} (q : AuthQuery S)
    (hq : (BitCodec.encode q).length ≤ n) :
    ndesSlopeTD authQLay w (BitCodec.encode q).length ≤ 67 * n + w + 25020 := by
  have hs := authQLay_laySlope
  have hc := authQLay_layConst_le
  unfold ndesSlopeTD
  nlinarith

/-- Linear `5 + time + 5` bound for `authRSer w []` on responses of bit-length `≤ n`:
`5 + (authRSer w []).time v + 5 ≤ 24 * n + 5010`. -/
theorem authRSer_tS_le (w : Nat) {S : Setup} (q : AuthQuery S) {n : Nat}
    {v : authRT.denote} (hv : NoDhSecretsAuth v)
    (hr : (BitCodec.encode ((authCodec S).rdec q v)).length ≤ n) :
    5 + (authRSer w []).time v + 5 ≤ 24 * n + 5010 := by
  have ht := authRSer_time_le w (π := []) (by simp) q hv
  omega

/-- Linear `30 + time` bound for `authRSer w [true]` (2-stage `handlePre`):
`30 + (authRSer w [true]).time v ≤ 24 * n + 5030`. -/
theorem authRSer_pre_tS_le (w : Nat) {S : Setup} (q : AuthQuery S) {n : Nat}
    {v : authRT.denote} (hv : NoDhSecretsAuth v)
    (hr : (BitCodec.encode ((authCodec S).rdec q v)).length ≤ n) :
    30 + (authRSer w [true]).time v ≤ 24 * n + 5030 := by
  have ht := authRSer_time_le w (π := [true]) (by simp) q hv
  omega

/-- Exact `5 + time + 5` bound for `unitSer w []` (`init` output `aIn = .unit`). -/
theorem unitSer_tS_le (w : Nat) (u : Unit) :
    5 + (unitSer w []).time u + 5 ≤ 10000 := by
  simp [unitSer, flatSer, SerI.nserUnit]

/-- Exact `5 + time + 5` bound for `boolSer w []` (`finish` output `Bool`). -/
theorem boolSer_tS_le (w nIO : Nat) (b : Bool) :
    5 + (boolSer w []).time b + 5 ≤ 30 * (nIO + 1) + 40000000 := by
  change 5 + (1 + 12) + 5 ≤ 30 * (nIO + 1) + 40000000; omega

/-- Exact `24 * |encode| + 54` `tS` bound for `pbSer w k []`, plus the `30 * (nIO + 1) + 40000000`
(`1.25×` over exact `24` slope) 2-stage `*TSC`/`*TSF` bound up to `nIO + 2 ^ 17` bits. -/
theorem pbSer_tS_30_40M_le (w nIO : Nat) (k : ℕ+) (x : Bytes)
    (hx : (BitCodec.encode x).length ≤ nIO + 2 ^ 17) :
    5 + (pbSer w k []).time x + 5 ≤ 24 * (BitCodec.encode x).length + 54 ∧
      24 * (BitCodec.encode x).length + 54 ≤ 30 * (nIO + 1) + 40000000 := by
  have ht := pbSer_time_le w k x
  exact ⟨by omega, by omega⟩

/-- Exact `24 * |encode| + 154` `tS` bound for `pbPairSer w a b []`, plus the
`100 * (nIO + 1) + 40000000` (`> 4.16×` over exact `24` slope) 1-stage `*TSF` bound up to
`nIO + 2 * 2 ^ 17` bits. -/
theorem pbPairSer_tS_100_40M_le (w nIO : Nat) (a b : ℕ+) (x : Bytes × Bytes)
    (hx : (BitCodec.encode x).length ≤ nIO + 2 * 2 ^ 17) :
    5 + (pbPairSer w a b []).time x + 5 ≤ 24 * (BitCodec.encode x).length + 154 ∧
      24 * (BitCodec.encode x).length + 154 ≤ 100 * (nIO + 1) + 40000000 := by
  have ht := pbPairSer_time_le w a b x
  exact ⟨by omega, by omega⟩

end PqSpecializations

/-! ## 5. Tight ADV-lane static size (`≤ 12000`), `SmallP N₀`, `wideSum N₀`, and `PCCaps` -/

section SizeAndWideSum

section GenericCaps

variable {S : Sig}

@[simp] theorem natInitPC_dst {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB HB room xMax lB tD tS : Nat) {Xt At : Ty S} (LX : Lay Xt) (hLX : LayW w LX) (SA : NSerI w enc regLen At []) :
    (natInitPC hw FB HB room xMax lB tD tS LX hLX SA).dst = 3 := rfl
@[simp] theorem natHandlePC_dst {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Qt Rt : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ) (SR : NSerI w enc regLen Rt []) :
    (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR).dst = 3 := rfl
@[simp] theorem natFinishPC_dst {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Bt Ot : Ty S} (LB : Lay Bt) (hLB : LayW w LB) (SO : NSerI w enc regLen Ot []) :
    (natFinishPC hw FB room xMax lB tD tS LB hLB SO).dst = 3 := rfl
@[simp] theorem natCdPC_dst {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Bt Ct : Ty S} (LB : Lay Bt) (hLB : LayW w LB) (SC : NSerI w enc regLen Ct []) :
    (natCdPC hw FB room xMax lB tD tS LB hLB SC).dst = 3 := rfl
@[simp] theorem natResPC_dst {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Yt Rt : Ty S} (LY : Lay Yt) (hLY : LayW w LY) (SR : NSerI w enc regLen Rt []) :
    (natResPC hw FB room xMax lB tD tS LY hLY SR).dst = 3 := rfl
@[simp] theorem natFin2PC_dst {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Bt Yt Ot : Ty S} (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY) (SO : NSerI w enc regLen Ot []) :
    (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO).dst = 3 := rfl
@[simp] theorem natPrePC_dst {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Qt Rt Ct : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ)
    (rSer : NSerI w enc regLen Rt [true]) (chSer : NSerI w enc regLen Ct [true]) :
    (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer).dst = 3 := rfl

private theorem wideSum_stStore {N₀ FB : Nat} (hN : 15 ≤ N₀) :
    wideSum N₀ (stStoreCode FB) = wideBits N₀ (.const regFp FB) := by
  have ht : SmallP N₀ ([.store regFp regSt, .const regT 1, .bin .add regT regFp regT, .store regT regX] : List (RAMInstr numRegs)) := by
    simp only [SmallP, SmallF, true_and, and_true]; omega
  change wideSum N₀ (.const regFp FB :: _) = _
  rw [wideSum_cons, wideSum_of_smallP hN ht, Nat.add_zero]

private theorem wideSum_split_store3 {N₀ FB : Nat} (hN : 15 ≤ N₀) (r a b c : Fin numRegs) :
    wideSum N₀ (splitCode r ++ store3Code FB a b c) = wideBits N₀ (.const regFp FB) := by
  have hsp : SmallP N₀ (splitCode r) := by simp only [splitCode, SmallP, SmallF, and_true]; omega
  have htl : SmallP N₀ ([.store regFp a, .const regLen 1, .bin .add regOut regFp regLen,
      .store regOut b, .bin .add regOut regOut regLen, .store regOut c] : List (RAMInstr numRegs)) := by
    simp only [SmallP, SmallF, true_and, and_true]; omega
  unfold store3Code
  rw [wideSum_append, wideSum_of_smallP hN hsp, zero_add, wideSum_cons, wideSum_of_smallP hN htl, Nat.add_zero]

private theorem sp_cdLoad' {N₀ dst : Nat} (hdst : dst ≤ N₀) : SmallP N₀ (cdLoadCode dst) := by
  simp only [cdLoadCode, finLoadCode, SmallP, SmallF, List.cons_append, List.nil_append, true_and, and_true]; exact hdst

private theorem sp_preLoad' {N₀ dst : Nat} (hdst : dst ≤ N₀) (h1 : 1 ≤ N₀) : SmallP N₀ (preLoadCode dst) := by
  simp only [preLoadCode, SmallP, SmallF, true_and, and_true]; omega

private theorem natPC_size_wide_core {w N₀ : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    (hw : 0 < w) (hN : 15 ≤ N₀) (hwN : w ≤ N₀) {Qt St : Ty S}
    (L : Lay Qt) (hL : LayW w L) (hn : NoListLay L = true) (hk : layMaxK L ≤ N₀)
    (Ser : NSerI w enc regLen St []) (oD oS : Nat) (gL : List (RAMInstr numRegs))
    (hgL : SmallP N₀ gL) (hSer : ∀ o, o + Ser.len ≤ N₀ → SmallP N₀ (Ser.code o))
    (hoD : oD + layPhaseDesLen L ≤ N₀) (hoS : oS + (12 + Ser.len) ≤ N₀) :
    SmallP N₀ (ndesPhaseCode w enc hw L hL oD) ∧ SmallP N₀ (gL ++ natSerSuf Ser oS) :=
  ⟨sp_ndesPhaseCode enc hw hwN L hL hn hk oD hoD,
    (smallP_append ..).2 ⟨hgL, sp_natSerSuf Ser oS (by omega) hwN (by omega) (hSer _ (by omega))⟩⟩

private theorem natPC_size_wide_std {w N₀ FB k : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    (hw : 0 < w) (hN : 15 ≤ N₀) (hwN : w ≤ N₀) {Qt St : Ty S}
    (pc : PhaseCode) (L : Lay Qt) (hL : LayW w L) (hn : NoListLay L = true) (hk : layMaxK L ≤ N₀)
    (Ser : NSerI w enc regLen St []) (gS gL : List (RAMInstr numRegs)) (oS : Nat)
    (hpre : pc.pre = ndesPhaseCode w enc hw L hL 0 ++ gS)
    (hsuf : pc.suf = gL ++ natSerSuf Ser oS)
    (hgL : SmallP N₀ gL) (hSer : ∀ o, o + Ser.len ≤ N₀ → SmallP N₀ (Ser.code o))
    (hoD : layPhaseDesLen L ≤ N₀) (hoS : oS + (12 + Ser.len) ≤ N₀)
    (hgSw : wideSum N₀ gS = wideBits N₀ (.const regFp FB))
    (hlen : gS.length + gL.length + 12 = k) (hoffs : ∀ j ∈ pc.offs, j ≤ 2) :
    pc.pre.length + pc.suf.length = layPhaseDesLen L + Ser.len + k ∧
    wideSum N₀ pc.pre + wideSum N₀ pc.suf = wideBits N₀ (.const regFp FB) ∧
    ∀ j ∈ pc.offs, j ≤ 2 := by
  have ⟨hdes, hsufP⟩ := natPC_size_wide_core hw hN hwN L hL hn hk Ser 0 oS gL hgL hSer (by omega) hoS
  refine ⟨by rw [hpre, hsuf]; simp only [List.length_append, ndesPhaseCode_len_eq enc hw L hL hn, natSerSuf_length]; omega,
    by rw [hpre, hsuf, wideSum_of_smallP hN hsufP, Nat.add_zero, wideSum_append, wideSum_of_smallP hN hdes, zero_add, hgSw],
    hoffs⟩

theorem natInitPC_size_wide {w N₀ : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (hN : 15 ≤ N₀) (hwN : w ≤ N₀) (FB HB room xMax lB tD tS : Nat) {Xt At : Ty S}
    (LX : Lay Xt) (hLX : LayW w LX) (hnX : NoListLay LX = true) (hkX : layMaxK LX ≤ N₀)
    (SA : NSerI w enc regLen At []) {dst : Nat} (hdst : dst ≤ N₀)
    (hSA : ∀ o, o + SA.len ≤ N₀ → SmallP N₀ (SA.code o))
    (hend : 1 + layPhaseDesLen LX + 5 + lB + 7 + (12 + SA.len) ≤ N₀) :
    let pc := natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst
    pc.pre.length + pc.suf.length = layPhaseDesLen LX + SA.len + 25 ∧
    wideSum N₀ pc.pre + wideSum N₀ pc.suf =
      wideBits N₀ (.const regHp HB) + wideBits N₀ (.const regFp FB) ∧
    ∀ k ∈ pc.offs, k ≤ 2 := by
  have ⟨hdes, hsuf⟩ := natPC_size_wide_core hw hN hwN LX hLX hnX hkX SA 1 (1 + natDesLen enc hw LX hLX + 5 + lB + 7)
    (pairLoadCode dst) (sp_pairLoad hdst (by omega)) hSA (by omega) (by rw [natDesLen_eq enc hw LX hLX hnX]; omega)
  exact ⟨by simp only [natInitPC, List.length_append, ndesPhaseCode_len_eq enc hw LX hLX hnX, stStoreCode, pairLoadCode, natSerSuf_length, List.length_cons, List.length_nil]; omega,
    by unfold natInitPC; dsimp only; rw [wideSum_of_smallP hN hsuf, Nat.add_zero, List.singleton_append, wideSum_cons, wideSum_append, wideSum_of_smallP hN hdes, zero_add, wideSum_stStore hN],
    by simp [natInitPC]⟩

theorem natHandlePC_size_wide {w N₀ : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (hN : 15 ≤ N₀) (hwN : w ≤ N₀) (FB room xMax lB tD tS : Nat) {Qt Rt : Ty S}
    (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true) (hkQ : layMaxK LQ ≤ N₀)
    (SR : NSerI w enc regLen Rt []) {dst : Nat} (hdst : dst ≤ N₀)
    (hSR : ∀ o, o + SR.len ≤ N₀ → SmallP N₀ (SR.code o))
    (hend : layPhaseDesLen LQ + 5 + lB + 7 + (12 + SR.len) ≤ N₀) :
    let pc := natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst
    pc.pre.length + pc.suf.length = layPhaseDesLen LQ + SR.len + 24 ∧
    wideSum N₀ pc.pre + wideSum N₀ pc.suf = wideBits N₀ (.const regFp FB) ∧
    ∀ k ∈ pc.offs, k ≤ 2 :=
  natPC_size_wide_std hw hN hwN _ LQ hLQ hnQ hkQ SR (stStoreCode FB) (pairLoadCode dst) _ rfl rfl
    (sp_pairLoad hdst (by omega)) hSR (by omega) (by rw [natDesLen_eq enc hw LQ hLQ hnQ]; omega)
    (wideSum_stStore hN) (by simp [stStoreCode, pairLoadCode]) (by simp [natHandlePC])

theorem natFinishPC_size_wide {w N₀ : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (hN : 15 ≤ N₀) (hwN : w ≤ N₀) (FB room xMax lB tD tS : Nat) {Bt Ot : Ty S}
    (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true) (hkB : layMaxK LB ≤ N₀)
    (SO : NSerI w enc regLen Ot []) {dst : Nat} (hdst : dst ≤ N₀)
    (hSO : ∀ o, o + SO.len ≤ N₀ → SmallP N₀ (SO.code o))
    (hend : layPhaseDesLen LB + 5 + lB + 3 + (12 + SO.len) ≤ N₀) :
    let pc := natFinishPC hw FB room xMax lB tD tS LB hLB SO dst
    pc.pre.length + pc.suf.length = layPhaseDesLen LB + SO.len + 20 ∧
    wideSum N₀ pc.pre + wideSum N₀ pc.suf = wideBits N₀ (.const regFp FB) ∧
    ∀ k ∈ pc.offs, k ≤ 2 :=
  natPC_size_wide_std hw hN hwN _ LB hLB hnB hkB SO (stStoreCode FB) (finLoadCode dst) _ rfl rfl
    (sp_finLoad hdst) hSO (by omega) (by rw [natDesLen_eq enc hw LB hLB hnB]; omega)
    (wideSum_stStore hN) (by simp [stStoreCode, finLoadCode]) (by simp [natFinishPC])

theorem natCdPC_size_wide {w N₀ : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (hN : 15 ≤ N₀) (hwN : w ≤ N₀) (FB room xMax lB tD tS : Nat) {Bt Ct : Ty S}
    (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true) (hkB : layMaxK LB ≤ N₀)
    (SC : NSerI w enc regLen Ct []) {dst : Nat} (hdst : dst ≤ N₀)
    (hSC : ∀ o, o + SC.len ≤ N₀ → SmallP N₀ (SC.code o))
    (hend : layPhaseDesLen LB + 5 + lB + 4 + (12 + SC.len) ≤ N₀) :
    let pc := natCdPC hw FB room xMax lB tD tS LB hLB SC dst
    pc.pre.length + pc.suf.length = layPhaseDesLen LB + SC.len + 21 ∧
    wideSum N₀ pc.pre + wideSum N₀ pc.suf = wideBits N₀ (.const regFp FB) ∧
    ∀ k ∈ pc.offs, k ≤ 2 :=
  natPC_size_wide_std hw hN hwN _ LB hLB hnB hkB SC (stStoreCode FB) (cdLoadCode dst) _ rfl rfl
    (sp_cdLoad' hdst) hSC (by omega) (by rw [natDesLen_eq enc hw LB hLB hnB]; omega)
    (wideSum_stStore hN) (by simp [stStoreCode, cdLoadCode, finLoadCode]) (by simp [natCdPC])

theorem natResPC_size_wide {w N₀ : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (hN : 15 ≤ N₀) (hwN : w ≤ N₀) (FB room xMax lB tD tS : Nat) {Yt Rt : Ty S}
    (LY : Lay Yt) (hLY : LayW w LY) (hnY : NoListLay LY = true) (hkY : layMaxK LY ≤ N₀)
    (SR : NSerI w enc regLen Rt []) {dst : Nat} (hdst : dst ≤ N₀)
    (hSR : ∀ o, o + SR.len ≤ N₀ → SmallP N₀ (SR.code o))
    (hend : layPhaseDesLen LY + 11 + lB + 7 + (12 + SR.len) ≤ N₀) :
    let pc := natResPC hw FB room xMax lB tD tS LY hLY SR dst
    pc.pre.length + pc.suf.length = layPhaseDesLen LY + SR.len + 30 ∧
    wideSum N₀ pc.pre + wideSum N₀ pc.suf = wideBits N₀ (.const regFp FB) ∧
    ∀ k ∈ pc.offs, k ≤ 2 :=
  natPC_size_wide_std hw hN hwN _ LY hLY hnY hkY SR (resGlue FB) (pairLoadCode dst) _ rfl rfl
    (sp_pairLoad hdst (by omega)) hSR (by omega) (by rw [natDesLen_eq enc hw LY hLY hnY]; omega)
    (wideSum_split_store3 hN regSt regC regT regX) (by simp [resGlue, splitCode, store3Code, pairLoadCode]) (by simp [natResPC])

theorem natFin2PC_size_wide {w N₀ : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (hN : 15 ≤ N₀) (hwN : w ≤ N₀) (FB room xMax lB tD tS : Nat) {Bt Yt Ot : Ty S}
    (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY) (hnBY : NoListLay LBY = true)
    (hkBY : layMaxK LBY ≤ N₀) (SO : NSerI w enc regLen Ot []) {dst : Nat} (hdst : dst ≤ N₀)
    (hSO : ∀ o, o + SO.len ≤ N₀ → SmallP N₀ (SO.code o))
    (hend : layPhaseDesLen LBY + 11 + lB + 3 + (12 + SO.len) ≤ N₀) :
    let pc := natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst
    pc.pre.length + pc.suf.length = layPhaseDesLen LBY + SO.len + 26 ∧
    wideSum N₀ pc.pre + wideSum N₀ pc.suf = wideBits N₀ (.const regFp FB) ∧
    ∀ k ∈ pc.offs, k ≤ 2 :=
  natPC_size_wide_std hw hN hwN _ LBY hLBY hnBY hkBY SO (finGlue FB) (finLoadCode dst) _ rfl rfl
    (sp_finLoad hdst) hSO (by omega) (by rw [natDesLen_eq enc hw LBY hLBY hnBY]; omega)
    (wideSum_split_store3 hN regX regSt regT regC) (by simp [finGlue, splitCode, store3Code, finLoadCode]) (by simp [natFin2PC])

theorem natPrePC_size_wide {w N₀ : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (hN : 15 ≤ N₀) (hwN : w ≤ N₀) (FB room xMax lB tD tS : Nat) {Qt Rt Ct : Ty S}
    (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true) (hkQ : layMaxK LQ ≤ N₀)
    (rSer : NSerI w enc regLen Rt [true]) (chSer : NSerI w enc regLen Ct [true])
    {dst : Nat} (hdst : dst ≤ N₀)
    (hR : ∀ o, o + rSer.len ≤ N₀ → SmallP N₀ (rSer.code o))
    (hC : ∀ o, o + chSer.len ≤ N₀ → SmallP N₀ (chSer.code o))
    (hend : layPhaseDesLen LQ + 5 + lB + 15 + (12 + (preSumSer rSer chSer).len) ≤ N₀) :
    let pc := natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst
    pc.pre.length + pc.suf.length =
      layPhaseDesLen LQ + (preSumSer rSer chSer).len + 32 ∧
    wideSum N₀ pc.pre + wideSum N₀ pc.suf = wideBits N₀ (.const regFp FB) ∧
    ∀ k ∈ pc.offs, k ≤ 2 :=
  natPC_size_wide_std hw hN hwN _ LQ hLQ hnQ hkQ (preSumSer rSer chSer) (stStoreCode FB) (preLoadCode dst) _ rfl rfl
    (sp_preLoad' hdst (by omega)) (fun o ho => sp_nserSum (π := []) regLen_ge13 rSer chSer hR hC o ho)
    (by omega) (by rw [natDesLen_eq enc hw LQ hLQ hnQ]; omega)
    (wideSum_stStore hN) (by simp [stStoreCode, preLoadCode]) (by simp [natPrePC])

private theorem wideBits_const_eq_zero {N₀ : Nat} (r : Fin numRegs) (hr : r.val ≤ N₀)
    {v : Nat} (hv : v ≤ N₀) : wideBits N₀ (.const r v) = 0 := by
  have hm : fmax (.const r v) ≤ N₀ := by simp [fmax]; omega
  simp [wideBits, hm]

theorem pcCaps_of_init_wide {N₀ cP HB FB : Nat} {pc : PhaseCode} (hHB : HB ≤ N₀) (hFB : FB ≤ N₀)
    (hlen : pc.pre.length + pc.suf.length ≤ cP)
    (hw : wideSum N₀ pc.pre + wideSum N₀ pc.suf = wideBits N₀ (.const regHp HB) + wideBits N₀ (.const regFp FB))
    (hoffs : ∀ k ∈ pc.offs, k ≤ 2) (h2 : 2 ≤ N₀) : PCCaps N₀ cP pc :=
  ⟨hlen, by rw [hw, wideBits_const_eq_zero regHp (le_trans (by decide : regHp.val ≤ 2) h2) hHB,
    wideBits_const_eq_zero regFp (le_trans (by decide : regFp.val ≤ 2) h2) hFB], fun k hk => le_trans (hoffs k hk) h2⟩

theorem pcCaps_of_step_wide {N₀ cP FB : Nat} {pc : PhaseCode} (hFB : FB ≤ N₀)
    (hlen : pc.pre.length + pc.suf.length ≤ cP)
    (hw : wideSum N₀ pc.pre + wideSum N₀ pc.suf = wideBits N₀ (.const regFp FB))
    (hoffs : ∀ k ∈ pc.offs, k ≤ 2) (h2 : 2 ≤ N₀) : PCCaps N₀ cP pc :=
  ⟨hlen, by rw [hw, wideBits_const_eq_zero regFp (le_trans (by decide : regFp.val ≤ 2) h2) hFB], fun k hk => le_trans (hoffs k hk) h2⟩

theorem natInitPC_len_le_12000 {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB HB room xMax lB tD tS dst : Nat) {Xt At : Ty S} (LX : Lay Xt) (hLX : LayW w LX)
    (hnX : NoListLay LX = true) (SA : NSerI w enc regLen At [])
    (hd : layPhaseDesLen LX ≤ 5000) (hs : SA.len ≤ 5000) :
    (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst).pre.length +
      (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst).suf.length ≤ 12000 := by
  simp only [natInitPC, List.length_append, ndesPhaseCode_len_eq enc hw LX hLX hnX, stStoreCode, pairLoadCode, natSerSuf_length, List.length_cons, List.length_nil]; omega

theorem natFinishPC_len_le_12000 {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS dst : Nat) {Bt Ot : Ty S} (LB : Lay Bt) (hLB : LayW w LB)
    (hnB : NoListLay LB = true) (SO : NSerI w enc regLen Ot [])
    (hd : layPhaseDesLen LB ≤ 5000) (hs : SO.len ≤ 5000) :
    (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst).pre.length +
      (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst).suf.length ≤ 12000 := by
  simp only [natFinishPC, List.length_append, ndesPhaseCode_len_eq enc hw LB hLB hnB, stStoreCode, finLoadCode, natSerSuf_length, List.length_cons, List.length_nil]; omega

theorem natCdPC_len_le_12000 {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS dst : Nat) {Bt Ct : Ty S} (LB : Lay Bt) (hLB : LayW w LB)
    (hnB : NoListLay LB = true) (SC : NSerI w enc regLen Ct [])
    (hd : layPhaseDesLen LB ≤ 5000) (hs : SC.len ≤ 5000) :
    (natCdPC hw FB room xMax lB tD tS LB hLB SC dst).pre.length +
      (natCdPC hw FB room xMax lB tD tS LB hLB SC dst).suf.length ≤ 12000 := by
  simp only [natCdPC, List.length_append, ndesPhaseCode_len_eq enc hw LB hLB hnB, stStoreCode, cdLoadCode, finLoadCode, natSerSuf_length, List.length_cons, List.length_nil]; omega

theorem natResPC_len_le_12000 {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS dst : Nat) {Yt Rt : Ty S} (LY : Lay Yt) (hLY : LayW w LY)
    (hnY : NoListLay LY = true) (SR : NSerI w enc regLen Rt [])
    (hd : layPhaseDesLen LY ≤ 5000) (hs : SR.len ≤ 5000) :
    (natResPC hw FB room xMax lB tD tS LY hLY SR dst).pre.length +
      (natResPC hw FB room xMax lB tD tS LY hLY SR dst).suf.length ≤ 12000 := by
  simp only [natResPC, List.length_append, ndesPhaseCode_len_eq enc hw LY hLY hnY, resGlue, splitCode, store3Code, pairLoadCode, natSerSuf_length, List.length_cons, List.length_nil]; omega

theorem natFin2PC_len_le_12000 {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS dst : Nat) {Bt Yt Ot : Ty S} (LBY : Lay (.prod Bt Yt))
    (hLBY : LayW w LBY) (hnBY : NoListLay LBY = true) (SO : NSerI w enc regLen Ot [])
    (hd : layPhaseDesLen LBY ≤ 5000) (hs : SO.len ≤ 5000) :
    (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst).pre.length +
      (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst).suf.length ≤ 12000 := by
  simp only [natFin2PC, List.length_append, ndesPhaseCode_len_eq enc hw LBY hLBY hnBY, finGlue, splitCode, store3Code, finLoadCode, natSerSuf_length, List.length_cons, List.length_nil]; omega

end GenericCaps

/-! ### Ready-to-use `≤ 12000` static size & `SmallP` facts on all PQXDH boundary codecs -/

theorem unitLay_phaseDesLen : layPhaseDesLen unitLay = 14 := rfl
theorem boolLay_phaseDesLen : layPhaseDesLen boolLay = 30 := rfl
theorem pbPqLay_phaseDesLen (k : ℕ+) : layPhaseDesLen (pbPqLay k) = 90 := rfl
theorem pbPairLay_phaseDesLen (a b : ℕ+) : layPhaseDesLen (pbPairLay a b) = 176 := rfl
theorem optPbLay_phaseDesLen (k : ℕ+) : layPhaseDesLen (optPbLay k) = 116 := rfl
theorem fin2Pair_pbPair_phaseDesLen (a b : ℕ+) : layPhaseDesLen (fin2PairLay (pbPairLay a b)) = 202 := by
  have h := pbPairLay_phaseDesLen a b; dsimp only [fin2PairLay, layPhaseDesLen, layDesLenN, boolLay] at h ⊢; omega
theorem fin2Pair_optPb_phaseDesLen (k : ℕ+) : layPhaseDesLen (fin2PairLay (optPbLay k)) = 142 := by
  have h := optPbLay_phaseDesLen k; dsimp only [fin2PairLay, layPhaseDesLen, layDesLenN, boolLay] at h ⊢; omega

theorem unitSer_len (w : Nat) : (unitSer w []).len = 0 := rfl
theorem boolSer_len (w : Nat) : (boolSer w []).len = 13 := rfl
theorem pbSer_len (w : Nat) (k : ℕ+) (π : List Bool) : (pbSer w k π).len = (navCode π).length + 28 := rfl
theorem pbPairSer_root_len (w : Nat) (a b : ℕ+) : (pbPairSer w a b []).len = 61 := rfl
theorem pbTripleSer_root_len (w : Nat) (a b c : ℕ+) : (pbTripleSer w a b c []).len = 95 := rfl
theorem pbTripleSer_pre_len (w : Nat) (a b c : ℕ+) : (pbTripleSer w a b c [true]).len = 101 := rfl

theorem sp_unitSer {w N₀ : Nat} (π : List Bool) (o : Nat) (ho : o + (unitSer w π).len ≤ N₀) :
    SmallP N₀ ((unitSer w π).code o) := sp_flatSer regLen_ge13 .unit trivial π o ho
theorem sp_boolSer {w N₀ : Nat} (π : List Bool) (o : Nat) (ho : o + (boolSer w π).len ≤ N₀) :
    SmallP N₀ ((boolSer w π).code o) := sp_flatSer regLen_ge13 .bool trivial π o ho
theorem sp_pbSer {w N₀ : Nat} (k : ℕ+) (π : List Bool) (o : Nat) (ho : o + (pbSer w k π).len ≤ N₀) :
    SmallP N₀ ((pbSer w k π).code o) := sp_flatSer regLen_ge13 (PB k) trivial π o ho
theorem sp_pbPairSer {w N₀ : Nat} (a b : ℕ+) (π : List Bool) (o : Nat) (ho : o + (pbPairSer w a b π).len ≤ N₀) :
    SmallP N₀ ((pbPairSer w a b π).code o) := sp_flatSer regLen_ge13 (.prod (PB a) (PB b)) ⟨trivial, trivial⟩ π o ho
theorem sp_pbTripleSer {w N₀ : Nat} (a b c : ℕ+) (π : List Bool) (o : Nat) (ho : o + (pbTripleSer w a b c π).len ≤ N₀) :
    SmallP N₀ ((pbTripleSer w a b c π).code o) := sp_flatSer regLen_ge13 (.prod (PB a) (.prod (PB b) (PB c))) ⟨trivial, trivial, trivial⟩ π o ho

theorem auth_handlePC_len_le_12000 {w : Nat} (hw64 : 64 ≤ w) (FB room xMax lB tD tS dst : Nat) :
    let pc := natHandlePC (by omega) FB room xMax lB tD tS authQLay (layW_authQ hw64) (authRSer w []) dst
    pc.pre.length + pc.suf.length ≤ 12000 := by
  have hd := authQLay_phaseDesLen_le; have hs := authRSer_root_len_le w
  simp only [natHandlePC, List.length_append, ndesPhaseCode_len_eq sEnc (by omega) authQLay (layW_authQ hw64) authQLay_noList,
    stStoreCode, pairLoadCode, natSerSuf_length, List.length_cons, List.length_nil]; omega

private theorem auth_prePC_len_le_12000 {w : Nat} (hw64 : 64 ≤ w) {ct : Ty pqAtomicSig}
    (chSer : NSerI w sEnc regLen ct [true]) (hch : chSer.len ≤ 200) (FB room xMax lB tD tS dst : Nat) :
    let pc := natPrePC (by omega) FB room xMax lB tD tS authQLay (layW_authQ hw64) (authRSer w [true]) chSer dst
    pc.pre.length + pc.suf.length ≤ 12000 := by
  have hd := authQLay_phaseDesLen_le; have hs := authRSer_pre_len_le w
  have hn0 : (navCode ([] : List Bool)).length = 1 := rfl
  simp only [natPrePC, preSumSer, nserSum, hn0, List.length_append,
    ndesPhaseCode_len_eq sEnc (by omega) authQLay (layW_authQ hw64) authQLay_noList,
    stStoreCode, preLoadCode, natSerSuf_length, List.length_cons, List.length_nil]; omega

theorem auth_shcr_prePC_len_le_12000 {w : Nat} (hw64 : 64 ≤ w) (kc : ℕ+) (FB room xMax lB tD tS dst : Nat) :
    let pc := natPrePC (by omega) FB room xMax lB tD tS authQLay (layW_authQ hw64) (authRSer w [true]) (pbSer w kc [true]) dst
    pc.pre.length + pc.suf.length ≤ 12000 :=
  auth_prePC_len_le_12000 hw64 (pbSer w kc [true]) (by rw [pbSer_len]; decide) FB room xMax lB tD tS dst

theorem auth_cpa_prePC_len_le_12000 {w : Nat} (hw64 : 64 ≤ w) (a b c : ℕ+) (FB room xMax lB tD tS dst : Nat) :
    let pc := natPrePC (by omega) FB room xMax lB tD tS authQLay (layW_authQ hw64) (authRSer w [true]) (pbTripleSer w a b c [true]) dst
    pc.pre.length + pc.suf.length ≤ 12000 :=
  auth_prePC_len_le_12000 hw64 (pbTripleSer w a b c [true]) (by rw [pbTripleSer_pre_len]; decide) FB room xMax lB tD tS dst

end SizeAndWideSum

end Computational.Proofs.WordRAM.Native.PqPhaseCodec
