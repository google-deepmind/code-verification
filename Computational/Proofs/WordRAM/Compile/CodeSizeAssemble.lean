/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizePhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec  -- proof-setup: allow-public-import

/-!
# Whole-transducer code size (`CodeSizeAssemble`)

Untrusted. This file bounds the description length of the compiled transducer `compileCodec`.

* §2 `initPC_caps` / `handlePC_caps` / `finishPC_caps`: each phase code of `codecRC` has
  `|pre| + |suf| ≤ desLen + serLen + 18` and no wide bits (heap base `HB ≤ N`), for any
  `CodecCode` whose blocks are small at their offsets (`CodecSmall`, a hypothesis on the codec
  blocks).
* (Port note: the original §1, proving `CodecSmall` for the concrete flat serializer/deserializer
  of `Templates.OpCall`, is not ported; `CodecSmall` is assumed parametrically.)
* §3 `compileCodec_descBits_le`: the description length of `compileCodec`, as `O(L · log(L + N))`
  with `L = cP + C · K`, where `cP` is the codec and glue size and `K` the largest phase `compSize`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSizeAssemble

open _root_.MainSecurity (RAMInstr RAMCond RAMProgram ramProgramBits)
open _root_.ReductionDsl (Sig Ty bits)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum wideSum_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP SmallF smallP_append
  wideSum_of_smallP)

/-! ## 2. Codec phase codes: size and wide cost -/

section Caps

variable {S : Sig}

open Computational.Proofs.WordRAM.Compile.Interface (regHp)
open Computational.Proofs.WordRAM.Compile.Phase (stStoreCode pairLoadCode serPreCode serPostCode
  finLoadCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode initPC handlePC finishPC)
open Computational.Proofs.WordRAM.Compile.CodeSizePhase (sp_stStore sp_pairLoad sp_serPre
  sp_serPost sp_finLoad sp_heapBase)

/-- Every codec block is `SmallP N` at offset `o` once its end is `≤ N`. -/
@[expose] def CodecSmall (cc : CodecCode S) (N : Nat) : Prop :=
  (∀ t o, o + cc.desLen t ≤ N → SmallP N (cc.des t o)) ∧
    (∀ t o, o + cc.serLen t ≤ N → SmallP N (cc.ser t o))

/-- Caps of one codec phase code at cap `N`: `|pre| + |suf| ≤ cP`, no wide bits, offsets `≤ N`. -/
@[expose] def PCCaps (N cP : Nat) (pc : PhaseCode) : Prop :=
  pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ 0 ∧
    ∀ k ∈ pc.offs, k ≤ N

theorem initPC_caps {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {w FB HB dst room xMax lB : Nat} {Xt At : Ty S} (hw : w ≤ N) (hFB : FB ≤ N) (hHB : HB ≤ N)
    (hdst : dst ≤ N) (hend : 1 + cc.desLen Xt + 5 + lB + 7 + 2 + cc.serLen At ≤ N) :
    PCCaps N (cc.desLen Xt + cc.serLen At + 18) (initPC cc w FB HB dst room xMax lB Xt At) := by
  have hpre : SmallP N (initPC cc w FB HB dst room xMax lB Xt At).pre :=
    smallP_append.mpr ⟨sp_heapBase hHB, smallP_append.mpr
      ⟨hc.1 Xt 1 (by omega), sp_stStore hFB (by omega)⟩⟩
  have hsuf : SmallP N (initPC cc w FB HB dst room xMax lB Xt At).suf :=
    smallP_append.mpr ⟨sp_pairLoad hdst (by omega), smallP_append.mpr ⟨sp_serPre,
      smallP_append.mpr ⟨hc.2 At _ (by omega), sp_serPost hw⟩⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [initPC, List.length_append, cc.des_length, cc.ser_length, stStoreCode,
      pairLoadCode, serPreCode, serPostCode, List.length_cons, List.length_nil]
    omega
  · simp only [initPC, List.mem_cons, List.not_mem_nil, or_false]; omega

theorem handlePC_caps {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {w FB dst room xMax lB : Nat} {Qt Rt : Ty S} (hw : w ≤ N) (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Qt + 5 + lB + 7 + 2 + cc.serLen Rt ≤ N) :
    PCCaps N (cc.desLen Qt + cc.serLen Rt + 18) (handlePC cc w FB dst room xMax lB Qt Rt) := by
  have hpre : SmallP N (handlePC cc w FB dst room xMax lB Qt Rt).pre :=
    smallP_append.mpr ⟨hc.1 Qt 0 (by omega), sp_stStore hFB (by omega)⟩
  have hsuf : SmallP N (handlePC cc w FB dst room xMax lB Qt Rt).suf :=
    smallP_append.mpr ⟨sp_pairLoad hdst (by omega), smallP_append.mpr ⟨sp_serPre,
      smallP_append.mpr ⟨hc.2 Rt _ (by omega), sp_serPost hw⟩⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [handlePC, List.length_append, cc.des_length, cc.ser_length, stStoreCode,
      pairLoadCode, serPreCode, serPostCode, List.length_cons, List.length_nil]
    omega
  · simp only [handlePC, List.mem_cons, List.not_mem_nil, or_false]; omega

theorem finishPC_caps {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {w FB dst room xMax lB : Nat} {Bt Ot : Ty S} (hw : w ≤ N) (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Bt + 5 + lB + 3 + 2 + cc.serLen Ot ≤ N) :
    PCCaps N (cc.desLen Bt + cc.serLen Ot + 18) (finishPC cc w FB dst room xMax lB Bt Ot) := by
  have hpre : SmallP N (finishPC cc w FB dst room xMax lB Bt Ot).pre :=
    smallP_append.mpr ⟨hc.1 Bt 0 (by omega), sp_stStore hFB (by omega)⟩
  have hsuf : SmallP N (finishPC cc w FB dst room xMax lB Bt Ot).suf :=
    smallP_append.mpr ⟨sp_finLoad hdst, smallP_append.mpr ⟨sp_serPre,
      smallP_append.mpr ⟨hc.2 Ot _ (by omega), sp_serPost hw⟩⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [finishPC, List.length_append, cc.des_length, cc.ser_length, stStoreCode,
      finLoadCode, serPreCode, serPostCode, List.length_cons, List.length_nil]
    omega
  · simp only [finishPC, List.mem_cons, List.not_mem_nil, or_false]; omega

theorem PCCaps.mono {N cP cP' : Nat} {pc : PhaseCode} (h : PCCaps N cP pc) (hc : cP ≤ cP') :
    PCCaps N cP' pc :=
  ⟨Nat.le_trans h.1 hc, h.2⟩

end Caps

/-! ## 3. Description length of `compileCodec`

`compilePhase_caps` / `compileRed_descBits_le_frames` (moved here from `KindRedPilot` §1) bound
`descBits` of `compileRed` at any `RedCode`; `compileCodec_descBits_le` instantiates them at
`codecRC` via §2. -/

section Size

open _root_.MainSecurity (OracleRAMTransducer)
open _root_.ReductionDsl (Ops Comp Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (compSize)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum_cons wideBits fmax compNodes_le
  compLitW_le compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtW ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC ExtLC compileComp_genW
  compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compileRed compilePhase
  compilePhase_length phaseProg ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC compileCodec initPC
  handlePC finishPC)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- **Caps of one compiled phase** at small-field cap `N`, from H2's closed-form bounds
(`compileComp_genW`, `compLen_le_nodes` with `C ≥ 52`): if the body's frame fits below `N`, then
`|phase| ≤ |pre| + |suf| + C * compSize + 1` and `wideSum ≤ wide(pre) + wide(suf) + 2 * compSize`
(the final `halt` has register fields only). -/
theorem compilePhase_caps {N w C : Nat} (E : ExtCode O) (EC : ExtCodeC O I) (hN : 15 ≤ N)
    (hw : w ≤ N) (hC52 : 52 ≤ C) (hEW : ExtW N E) (hECW : ExtWC N EC) (hEL : ExtL C E)
    (hECL : ExtLC C EC) (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    (ho : ∀ k ∈ pc.offs, k ≤ N) (hd : pc.dst + compReq E EC cm ≤ N)
    (hl : pc.pre.length + compLen E EC cm ≤ N) :
    (compilePhase w E EC pc cm).length ≤ pc.pre.length + pc.suf.length + C * compSize cm + 1 ∧
      wideSum N (compilePhase w E EC pc cm) ≤
        wideSum N pc.pre + wideSum N pc.suf + 2 * compSize cm := by
  obtain ⟨h1, h2⟩ := compileComp_genW E EC hN hw hEW hECW cm pc.offs pc.dst pc.pre.length ho hd hl
  have h4 := compLen_le_nodes E EC hC52 hEL hECL cm
  have h5 : C * compNodes cm ≤ C * compSize cm := Nat.mul_le_mul_left C (compNodes_le cm)
  have h6 := compLitW_le cm
  have hh : wideBits N (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have hp : pc.ptr.val < 16 := pc.ptr.isLt
    have hq : pc.len.val < 16 := pc.len.isLt
    unfold wideBits
    exact ite_eq_left (by simp only [fmax]; omega)
  have h0 : wideSum N ([] : List (RAMInstr numRegs)) = 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [compilePhase_length]
    omega
  · simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh, h0]
    omega

/-- **Description length of the compiled transducer from frame bounds.** With codec code
`|pre| + |suf| ≤ cP` and wide cost `≤ Wp` per phase, `compSize ≤ K` per phase, `C ≥ 52`, and
every body frame below the small-field cap `N`:
`descBits ≤ 3 (28 (L + 2) bits (L + numRegs + N) + 5 (Wp + 2 K))` with `L = cP + C K + 1`. -/
theorem compileRed_descBits_le_frames {N w C : Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode) {cP Wp K : Nat}
    (hN : 15 ≤ N) (hw : w ≤ N) (hC52 : 52 ≤ C) (hEW : ExtW N E) (hECW : ExtWC N EC)
    (hEL : ExtL C E) (hECL : ExtLC C EC)
    (hpre : ∀ pc ∈ [rc.init, rc.step, rc.fin],
      pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ Wp ∧
        ∀ k ∈ pc.offs, k ≤ N)
    (hK : compSize R.init ≤ K ∧ compSize R.handle ≤ K ∧ compSize R.finish ≤ K)
    (hfr : rc.init.dst + compReq E EC R.init ≤ N ∧
      rc.init.pre.length + compLen E EC R.init ≤ N ∧
      rc.step.dst + compReq E EC R.handle ≤ N ∧
      rc.step.pre.length + compLen E EC R.handle ≤ N ∧
      rc.fin.dst + compReq E EC R.finish ≤ N ∧
      rc.fin.pre.length + compLen E EC R.finish ≤ N) :
    (compileRed w E EC R rc).descBits ≤
      3 * (28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) +
        5 * (Wp + 2 * K)) := by
  obtain ⟨d1, l1, d2, l2, d3, l3⟩ := hfr
  have hP : ∀ (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      pc ∈ [rc.init, rc.step, rc.fin] → compSize cm ≤ K → pc.dst + compReq E EC cm ≤ N →
      pc.pre.length + compLen E EC cm ≤ N →
      ramProgramBits (compilePhase w E EC pc cm) ≤
        28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) + 5 * (Wp + 2 * K) := by
    intro pc Γ t cm hm hk hd hl
    obtain ⟨hp1, hp2, hp3⟩ := hpre pc hm
    obtain ⟨c1, c2⟩ := compilePhase_caps E EC hN hw hC52 hEW hECW hEL hECL pc cm hp3 hd hl
    have hCK : C * compSize cm ≤ C * K := Nat.mul_le_mul_left _ hk
    exact ramProgramBits_le_caps (by omega) (by omega)
  have h1 := hP rc.init R.init (by simp) hK.1 d1 l1
  have h2 := hP rc.step R.handle (by simp) hK.2.1 d2 l2
  have h3 := hP rc.fin R.finish (by simp) hK.2.2 d3 l3
  simp only [OracleRAMTransducer.descBits, compileRed, mkTransducer]
  omega

/-- **Layout side conditions of `compileCodec` at cap `N`** with codec-and-glue size `cP`:
`FB, HB, dst ≤ N`; each phase's `desLen + serLen + 18 ≤ cP`; each phase's code end (`end*`) and
body frame (`req*`) below `N`. -/
structure CodecLayoutOK (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (N FB HB dst cP : Nat) :
    Prop where
  fb : FB ≤ N
  hb : HB ≤ N
  dstN : dst ≤ N
  cpI : cc.desLen rIn + cc.serLen aIn + 18 ≤ cP
  cpS : cc.desLen Cd.Q + cc.serLen Cd.R + 18 ≤ cP
  cpF : cc.desLen aOut + cc.serLen out + 18 ≤ cP
  endI : 1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2 + cc.serLen aIn ≤ N
  endS : cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2 + cc.serLen Cd.R ≤ N
  endF : cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2 + cc.serLen out ≤ N
  reqI : dst + compReq E EC R.init ≤ N
  reqS : dst + compReq E EC R.handle ≤ N
  reqF : dst + compReq E EC R.finish ≤ N

/-- **Description length of `compileCodec`** (`C ≥ 52`). For a `CodecSmall` codec at cap `N`,
layout `CodecLayoutOK` (cap `N`, codec-and-glue size `cP`) and phase `compSize ≤ K`:
`descBits ≤ 3 (28 (L + 2) bits (L + numRegs + N) + 10 K)` with `L = cP + C K + 1`. The heap-base
literal costs no wide bits since `HB ≤ N`. -/
theorem compileCodec_descBits_le {N w C : Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    {cP K : Nat} (hN : 15 ≤ N) (hw : w ≤ N) (hC52 : 52 ≤ C) (hEW : ExtW N E)
    (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC) (hc : CodecSmall cc N)
    (hL : CodecLayoutOK E EC R cc N FB HB dst cP)
    (hK : compSize R.init ≤ K ∧ compSize R.handle ≤ K ∧ compSize R.finish ≤ K) :
    (compileCodec w E EC R cc FB HB dst xI xS xF).descBits ≤
      3 * (28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) + 5 * (2 * K)) := by
  have cI := (initPC_caps hN hc hw hL.fb hL.hb hL.dstN hL.endI (room := compReq E EC R.init)
    (xMax := xI)).mono hL.cpI
  have cS := (handlePC_caps hN hc hw hL.fb hL.dstN hL.endS (room := compReq E EC R.handle)
    (xMax := xS)).mono hL.cpS
  have cF := (finishPC_caps hN hc hw hL.fb hL.dstN hL.endF (room := compReq E EC R.finish)
    (xMax := xF)).mono hL.cpF
  have hreq := hL.reqI; have hreqS := hL.reqS; have hreqF := hL.reqF
  have hendI := hL.endI; have hendS := hL.endS; have hendF := hL.endF
  have h := compileRed_descBits_le_frames (cP := cP) (Wp := 0) (K := K) E EC R
    (codecRC w E EC R cc FB HB dst xI xS xF) hN hw hC52 hEW hECW hEL hECL ?_ hK ?_
  · simpa only [compileCodec, Nat.zero_add] using h
  · intro pc hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact cI
    · exact cS
    · exact cF
  · simp only [codecRC, initPC, handlePC, finishPC, List.length_append, cc.des_length,
      Computational.Proofs.WordRAM.Compile.Phase.stStoreCode,
      List.length_cons, List.length_nil]
    omega

end Size

end Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
