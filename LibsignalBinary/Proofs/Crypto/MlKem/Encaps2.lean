/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
import ProofLib.Arm64.V5
import GeneratedLean.VDec.MlKemV5Encaps2Decomp
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2V5Deser
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2V5DotInv12
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2V5InvNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2V5Compress

/-!
# `libcrux_ml_kem::mlkem768::incremental::encapsulate2` End-to-End Contract (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2`)

Proves the `0-sorry` AAPCS64 binary contract (`mlkem_encaps2_sym_ok` and `mlkem_encaps2_vec_sym_ok`)
for `rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom` (`2,759`
instructions, `11,036` B) against `CryptoGames.MLKEM.mlkem768Encaps2List` and
`(mlkem768Incremental.encaps2 esVec ekVec).toList` (`LibsignalBinary`) via ProofLib V5.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep.Pure (leBytes128_length)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails MachineRegs Reaches
  emp ptsTo ptsTo_uninit_of_full ptsToUninit pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_mono_left sepConj_mono_right bupd_mono bupd_intro)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded RelocSite)
open VerifiedLibraries.MuslRust (memcpyAtom)
open CryptoGames.MLKEM (Poly16 bytesToPoly16 byteDecodeRaw decodeAndDecompress
  neonPolyNttMul16 neonInvNttStage16 neonInvNttMontgomery16 neonCompressSerialize4
  mlkem768Encaps2List mlkem768Incremental)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom
  cst16_off3b70Atom cst16_off3b80Atom cst16_off3b90Atom cst16_off3ba0Atom cst16_off3bb0Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
)
open GeneratedLean.VDec.MlKemV5Encaps2Decomp (
  mlkemV5Encaps2_cc mlkemV5Encaps2_ccEntries mlkemV5Encaps2_ccTable
  mlkemV5Encaps2_hints mlkemV5Encaps2_l1 mlkemV5Encaps2_lowerSoundWith_liveVeneers
)
open ProofLib.V4 (SymId AllocaId Val V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64CallCfg arm64V4Arch AtomLiveVeneersLoaded
  atomLiveVeneersLoaded_of_relocs isLiveAtomOffset readCallConvArgs readCallConvRets
  Arm64AbiLowerSoundTermNoTpidr)
open ProofLib.Core.V5 (Mem2RegPlan checkMem2Reg promoteFn PromotedFn BufMem BufCell BufReaches
  BufReachesAux BufFuncMReaches StepOutcome interpBufMem planKeptRes wpFuncM_of_bufFuncMReaches)
open ProofLib.Arm64.V5 (arm64BufRawSem arm64WpPromotedBlock arm64WpFuncM
  arm64WpPromotedBlock_of_bufReaches abiCallOk_of_funcIR_promoted_noTpidr AllocaBounds)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  mlkem768Incremental_encaps2_toList
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  cst3b70Vec cst3b80Vec cst3b90Vec cst3ba0Vec cst3bb0Vec
  roData_cst3b70 roData_cst3b80 roData_cst3b90 roData_cst3ba0 roData_cst3bb0
  roData_zetas zetas_atom_length poly16ToBytes pairSlotsBytes word128_eq_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec fnSpecAt_memcpy_v4)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2V5Deser (
  Encaps2Memcpy512Ok b10PostMemcpyEnv encaps2_v5_b0_to_b10_postMemcpy
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2V5DotInv12 (encaps2_v5_b10_postMemcpy_to_b27)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2V5InvNtt (encaps2_v5_b27_to_b51_after_memcpy)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2V5Compress (
  vPolyOf encaps2_v5_b51_postMemcpy_to_ret neonCompressSerialize4_vPolyOf_eq_mlkem768Encaps2List
)

/-! ## 1. Public Symbol, Placement Bundle, Persistent Context, & ABI Specifications -/

/-- Mangled symbol name of `libcrux_ml_kem::mlkem768::incremental::encapsulate2`. -/
@[expose] def mlkemEncaps2Sym : String :=
  "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2"

/-- Static symbol-binding, veneer-absence, and `.rodata` alignment/bounds invariants for
    `mlkem768::incremental::encapsulate2`. Every field defaults to `by decide`. -/
structure Encaps2Placement (pl : LinkPlacement) : Prop where
  sym_encaps2 :
    pl.symAddr mlkemEncaps2Sym =
      pl.atomAddr rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom.id := by
    decide
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  ndef_memcpy : pl.undefWeak "memcpy" = false := by decide
  veneer_51c :
    pl.veneerAt rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom.id 0x051c =
      none := by decide
  veneer_610 :
    pl.veneerAt rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom.id 0x0610 =
      none := by decide
  veneer_70c :
    pl.veneerAt rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom.id 0x070c =
      none := by decide
  veneer_28c0 :
    pl.veneerAt rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom.id 0x28c0 =
      none := by decide
  align_3b70 : (pl.atomAddr cst16_off3b70Atom.id).toNat % 16 = 0 := by decide
  bound_3b70 : (pl.atomAddr cst16_off3b70Atom.id).toNat + 16 ≤ 2 ^ 48 := by decide
  align_3b80 : (pl.atomAddr cst16_off3b80Atom.id).toNat % 16 = 0 := by decide
  bound_3b80 : (pl.atomAddr cst16_off3b80Atom.id).toNat + 16 ≤ 2 ^ 48 := by decide
  align_3b90 : (pl.atomAddr cst16_off3b90Atom.id).toNat % 16 = 0 := by decide
  bound_3b90 : (pl.atomAddr cst16_off3b90Atom.id).toNat + 16 ≤ 2 ^ 48 := by decide
  align_3ba0 : (pl.atomAddr cst16_off3ba0Atom.id).toNat % 16 = 0 := by decide
  bound_3ba0 : (pl.atomAddr cst16_off3ba0Atom.id).toNat + 16 ≤ 2 ^ 48 := by decide
  align_3bb0 : (pl.atomAddr cst16_off3bb0Atom.id).toNat % 16 = 0 := by decide
  bound_3bb0 : (pl.atomAddr cst16_off3bb0Atom.id).toNat + 16 ≤ 2 ^ 48 := by decide
  align_zetas :
    (pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id).toNat % 2 = 0 := by decide
  bound_zetas :
    (pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id).toNat + 256 ≤ 2 ^ 48 := by decide

/-- Persistent code and `.rodata` context required by `mlkem768::incremental::encapsulate2`. -/
@[expose] def Encaps2LoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded
    rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  RODataAtomLoaded cst16_off3b70Atom pl ∗
  RODataAtomLoaded cst16_off3b80Atom pl ∗
  RODataAtomLoaded cst16_off3b90Atom pl ∗
  RODataAtomLoaded cst16_off3ba0Atom pl ∗
  RODataAtomLoaded cst16_off3bb0Atom pl ∗
  RODataAtomLoaded lanon_20fd3809e27370e8d94213001821c248_0Atom pl

instance instSepPersistentEncaps2LoadedCtx (pl : LinkPlacement) :
    SepPersistent (Encaps2LoadedCtx pl) := by
  unfold Encaps2LoadedCtx; infer_instance

/-- AAPCS64 specification for `mlkem768::incremental::encapsulate2` (`sret` in `x8`, `es` (`2080` B)
    in `x0`, `ek` (`1152` B) in `x1`, `6128`-byte stack frame). -/
@[expose] def mlkemEncaps2Spec (sretPtr esPtr ekPtr : BitVec 64) (dqEs dqEk : Dfrac)
    (es ek : List (BitVec 8)) : AbiSpec where
  stackNeed := 6128
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = esPtr ∧ rb.x1 = ekPtr ∧ es.length = 2080 ∧ ek.length = 1152⌝ ∗
      ptsToUninit sretPtr 128 ∗ ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek
  post := fun _ _ =>
    ptsTo sretPtr .full (mlkem768Encaps2List es ek) ∗ ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek

/-- Length-indexed `List.Vector` specification producing `(mlkem768Incremental.encaps2 esVec ekVec).toList`. -/
@[expose] noncomputable def mlkemEncaps2VecSpec (sretPtr esPtr ekPtr : BitVec 64) (dqEs dqEk : Dfrac)
    (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152) : AbiSpec where
  stackNeed := 6128
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = esPtr ∧ rb.x1 = ekPtr⌝ ∗
      ptsToUninit sretPtr 128 ∗ ptsTo esPtr dqEs esVec.toList ∗ ptsTo ekPtr dqEk ekVec.toList
  post := fun _ _ =>
    ptsTo sretPtr .full (mlkem768Incremental.encaps2 esVec ekVec).toList ∗
      ptsTo esPtr dqEs esVec.toList ∗ ptsTo ekPtr dqEk ekVec.toList

/-! ## 2. ProofLib V5 Environment, Veneer / Lowering Soundness, & Phase Stitch -/

private def encaps2Plan : Mem2RegPlan :=
  { kept := [{ slot := 0, off := 0, len := 6000 }] }

private theorem checkMem2Reg_encaps2Plan :
    checkMem2Reg mlkemV5Encaps2_l1 encaps2Plan = true := by
  decide

private theorem planKeptRes_encaps2Plan (ab : AllocaId → BitVec 64) :
    planKeptRes arm64V4Arch.logic mlkemV5Encaps2_l1.allocas encaps2Plan ab =
      ptsToUninit (ab 0) 6000 := by
  have hPart : ProofLib.Core.V5.allSlotPartitions mlkemV5Encaps2_l1.allocas encaps2Plan =
      [(0, [.kept 0 0 6000])] := rfl
  rw [planKeptRes, hPart]
  simp [ProofLib.Core.V5.slotKeptRes, AtomSep.sepConj_emp]

private theorem arm64WpFuncM_of_bufFuncMReaches {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {m : BufMem} {prog : ProofLib.Core.V5.FuncM α}
    {Q : α → BufMem → Prop} {F : SepProp} {post : α → SepProp} {tailPost : List Val → SepProp}
    (hReach : BufFuncMReaches m prog Q arm64BufRawSem)
    (hPost : ∀ a m', Q a m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post a) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit post tailPost prog :=
  wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach hPost

private theorem bufReaches_of_blocks_eq {pfn₁ pfn₂ : PromotedFn}
    (hBlocks : pfn₁.blocks = pfn₂.blocks)
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {b : ProofLib.V4.BlockId} {vs : List Val}
    {rs : ProofLib.Core.V5.RegEnv} {m : BufMem}
    (h : BufReaches pfn₁ symAddr ab tls Stop b vs rs m arm64BufRawSem) :
    BufReaches pfn₂ symAddr ab tls Stop b vs rs m arm64BufRawSem := by
  induction h with
  | done b vs rs m h => exact .done b vs rs m h
  | stepMid b vs rs m Mid hStep hRet _ ih =>
      refine .stepMid b vs rs m Mid ?_ hRet ih
      simpa [ProofLib.Core.V5.evalPromotedBlockStep, hBlocks] using hStep

private def encaps2SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr cst16_off3b70Atom.id
  | 1 => pl.symAddr "memcpy"
  | 2 => pl.atomAddr cst16_off3b80Atom.id
  | 3 => pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id + 134#64
  | 4 => pl.atomAddr cst16_off3b90Atom.id
  | 5 => pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id + 248#64
  | 6 => pl.atomAddr cst16_off3ba0Atom.id
  | 7 => pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id + 124#64
  | 8 => pl.atomAddr cst16_off3bb0Atom.id
  | _ => 0#64

private def encaps2EnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := encaps2SymAddr pl
  callConvs := mlkemV5Encaps2_ccTable
  calls := fun sym ccId spec =>
    sym = 1 ∧ ccId = 1 ∧ ∃ dstBs srcBs, spec = memcpyFullV4Spec 1 .full dstBs srcBs
  callsInd := fun _ _ _ => False

private theorem encaps2_memcpy512_ok (pl : LinkPlacement) :
    Encaps2Memcpy512Ok (encaps2EnvCtx pl) := by
  intro dstBs srcBs hdst hsrc
  refine ⟨memcpyFullV4Spec 1 .full dstBs srcBs, ⟨rfl, rfl, dstBs, srcBs, rfl⟩, ?_, ?_⟩
  · intro dst src hdstB hsrcB
    dsimp only [memcpyFullV4Spec]
    exact pure_sepConj_intro_left ⟨hdst, hsrc, hdstB, hsrcB⟩ Entails.rfl
  · intro dst src rets
    dsimp only [memcpyFullV4Spec]
    exact Entails.rfl

private def encaps2RoData (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr cst16_off3b70Atom.id) .discarded (leBytes128 cst3b70Vec) ∗
  ptsTo (pl.atomAddr cst16_off3b80Atom.id) .discarded (leBytes128 cst3b80Vec) ∗
  ptsTo (pl.atomAddr cst16_off3b90Atom.id) .discarded (leBytes128 cst3b90Vec) ∗
  ptsTo (pl.atomAddr cst16_off3ba0Atom.id) .discarded (leBytes128 cst3ba0Vec) ∗
  ptsTo (pl.atomAddr cst16_off3bb0Atom.id) .discarded (leBytes128 cst3bb0Vec) ∗
  ptsTo (pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id) .discarded
    lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes

private theorem encaps2LoadedCtx_roData (pl : LinkPlacement) :
    Encaps2LoadedCtx pl ⊢ encaps2RoData pl := by
  unfold Encaps2LoadedCtx encaps2RoData
  refine Entails.trans (by sep_cancel : _ ⊢
    RODataAtomLoaded cst16_off3b70Atom pl ∗ RODataAtomLoaded cst16_off3b80Atom pl ∗
    RODataAtomLoaded cst16_off3b90Atom pl ∗ RODataAtomLoaded cst16_off3ba0Atom pl ∗
    RODataAtomLoaded cst16_off3bb0Atom pl ∗
    RODataAtomLoaded lanon_20fd3809e27370e8d94213001821c248_0Atom pl) ?_
  exact AtomSep.sepConj_mono (roData_cst3b70 pl)
    (AtomSep.sepConj_mono (roData_cst3b80 pl)
      (AtomSep.sepConj_mono (roData_cst3b90 pl)
        (AtomSep.sepConj_mono (roData_cst3ba0 pl)
          (AtomSep.sepConj_mono (roData_cst3bb0 pl) (roData_zetas pl)))))

private theorem liveVeneers_encaps2 {pl : LinkPlacement} (hpl : Encaps2Placement pl) :
    (emp : SepProp) ⊢
      AtomLiveVeneersLoaded
        rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom
        mlkemV5Encaps2_hints pl := by
  have hAllowed :
      rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom.relocs.all
        (fun r =>
          if r.kind == .call26 || r.kind == .jump26 then
            if mlkemV5Encaps2_hints.blocks.any
                (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
              ([0x051c, 0x0610, 0x070c, 0x28c0] : List Nat).contains r.offset
            else true
          else true) = true := by decide
  refine atomLiveVeneersLoaded_of_relocs fun r hMem hKind hLive => ?_
  have hr := (List.all_eq_true.mp hAllowed) r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : mlkemV5Encaps2_hints.blocks.any
      (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h <;> rw [h]
  · exact hpl.veneer_51c
  · exact hpl.veneer_610
  · exact hpl.veneer_70c
  · exact hpl.veneer_28c0

private theorem encaps2_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps2Placement pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom.id)
      (Encaps2LoadedCtx pl) (encaps2EnvCtx pl) mlkemV5Encaps2_cc 6128 .sysv mlkemV5Encaps2_l1 := by
  have hRaw := mlkemV5Encaps2_lowerSoundWith_liveVeneers onExit pl (Encaps2LoadedCtx pl)
    (encaps2EnvCtx pl) 0 (fun _ => 0)
    (by unfold Encaps2LoadedCtx; sep_cancel)
    (Entails.trans (by sep_cancel) (liveVeneers_encaps2 hpl))
    (fun _ _ => Nat.le_refl 0)
    (by
      intro desc calleeCc sig spec hDesc hCc hSig hCall
      simp only [mlkemV5Encaps2_hints, List.mem_singleton] at hDesc
      subst hDesc
      have hCcEq : calleeCc = (mlkemV5Encaps2_ccEntries[1]!).2 := by
        simpa [mlkemV5Encaps2_ccTable, mlkemV5Encaps2_ccEntries] using hCc.symm
      subst hCcEq
      rcases hCall with ⟨_, _, dstBs, srcBs, rfl⟩
      refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
      have hRes : pl.resolveTarget (.sym "memcpy" false) 0 = pl.symAddr "memcpy" := by
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
      rw [hRes]
      have hFlav : sig.flavor = .sysv := by
        have hSig' : ProofLib.Arm64.V4.callConvToCallSig? (mlkemV5Encaps2_ccEntries[1]!).2 0 .sysv =
            some (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) := rfl
        rw [hSig'] at hSig
        cases hSig; rfl
      refine Entails.trans
        (by unfold Encaps2LoadedCtx; sep_cancel : Encaps2LoadedCtx pl ⊢ CodeAtomLoaded memcpyAtom pl)
        (fnSpecAt_memcpy_v4 hpl.sym_memcpy rfl rfl hSig hFlav))
    (by
      intro desc hDesc
      simp only [mlkemV5Encaps2_hints, List.mem_cons, List.not_mem_nil, or_false] at hDesc
      rcases hDesc with rfl | rfl | rfl <;>
        (simp only [encaps2EnvCtx, encaps2SymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]; rfl))
    (by
      intro desc hDesc
      simp only [mlkemV5Encaps2_hints, List.mem_cons, List.not_mem_nil, or_false] at hDesc
      rcases hDesc with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [encaps2EnvCtx, encaps2SymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]; rfl))
  exact hRaw.forget

private def encaps2V4Spec (pl : LinkPlacement) (sretPtr esPtr ekPtr : BitVec 64)
    (dqEs dqEk : Dfrac) (sretBytes es ek : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 sretPtr, .int .w64 esPtr, .int .w64 ekPtr] ∧
      sretBytes.length = 128 ∧ es.length = 2080 ∧ ek.length = 1152⌝ ∗
    ptsTo sretPtr .full sretBytes ∗ ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ encaps2RoData pl
  post := fun _ _ =>
    ptsTo sretPtr .full (mlkem768Encaps2List es ek) ∗ ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek

private theorem tHat_array_eq (ek : List (BitVec 8)) :
    Array.ofFn (n := 3) (fun ⟨i, _⟩ =>
      (byteDecodeRaw 12 ((ek.drop (384 * i)).take 384)).map fun c => BitVec.ofNat 16 c) =
    #[ (byteDecodeRaw 12 ((ek.drop 0).take 384)).map (BitVec.ofNat 16 ·),
       (byteDecodeRaw 12 ((ek.drop 384).take 384)).map (BitVec.ofNat 16 ·),
       (byteDecodeRaw 12 ((ek.drop 768).take 384)).map (BitVec.ofNat 16 ·) ] := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.size_ofFn] at hi1
    interval_cases i <;> rfl

private theorem rHat_array_eq (es : List (BitVec 8)) :
    Array.ofFn (n := 3) (fun ⟨i, _⟩ => bytesToPoly16 ((es.drop (512 * i)).take 512)) =
    #[ bytesToPoly16 ((es.drop 0).take 512),
       bytesToPoly16 ((es.drop 512).take 512),
       bytesToPoly16 ((es.drop 1024).take 512) ] := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.size_ofFn] at hi1
    interval_cases i <;> rfl

private theorem drop_take_sub_slice (bs : List (BitVec 8)) (a b n m : Nat) (h : b + m ≤ n) :
    (((bs.drop a).take n).drop b).take m = (bs.drop (a + b)).take m := by
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

private theorem poly16ToBytes_bytesToPoly16 {bs : List (BitVec 8)} (hbs : bs.length = 512) :
    poly16ToBytes (bytesToPoly16 bs) = bs := by
  have hAux : ∀ (n k : Nat), k + 2 * n ≤ 32 →
      pairSlotsBytes n (fun c =>
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
          (bytesToPoly16 bs) ⟨(k + 2 * c) % 32, by omega⟩,
         LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
          (bytesToPoly16 bs) ⟨(k + 2 * c + 1) % 32, by omega⟩)) =
      (bs.drop (16 * k)).take (32 * n) := by
    intro n; induction n with
    | zero => intro k _; simp [pairSlotsBytes]
    | succ n ih =>
        intro k hkn
        dsimp only [pairSlotsBytes]
        have hk0 : (k + 2 * 0) % 32 = k := Nat.mod_eq_of_lt (by omega)
        have hk1 : (k + 2 * 0 + 1) % 32 = k + 1 := Nat.mod_eq_of_lt (by omega)
        rw [← word128_eq_polyVec128, ← word128_eq_polyVec128]
        dsimp only; rw [hk0, hk1,
          AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
          AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
        have hrec := ih (k + 2) (by omega)
        have hfn : (fun i =>
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
              (bytesToPoly16 bs) ⟨(k + 2 * (i + 1)) % 32, by omega⟩,
             LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
              (bytesToPoly16 bs) ⟨(k + 2 * (i + 1) + 1) % 32, by omega⟩)) =
          (fun c =>
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
              (bytesToPoly16 bs) ⟨(k + 2 + 2 * c) % 32, by omega⟩,
             LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
              (bytesToPoly16 bs) ⟨(k + 2 + 2 * c + 1) % 32, by omega⟩)) := by
          funext i
          apply Prod.ext
          · exact congrArg (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 (bytesToPoly16 bs))
              (Fin.ext (congrArg (· % 32) (by omega)))
          · exact congrArg (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 (bytesToPoly16 bs))
              (Fin.ext (congrArg (· % 32) (by omega)))
        rw [hfn, hrec]
        have h1 : (bs.drop (16 * k)).take 16 ++ (bs.drop (16 * (k + 1))).take 16 =
            (bs.drop (16 * k)).take 32 := by
          rw [show (32 : Nat) = 16 + 16 from rfl, List.take_add, List.drop_drop,
              show 16 * k + 16 = 16 * (k + 1) by omega]
        rw [h1, show 32 * (n + 1) = 32 + 32 * n by omega, List.take_add,
            List.drop_drop, show 16 * k + 32 = 16 * (k + 2) by omega]
  have h0 := hAux 16 0 (by omega)
  simp only [Nat.zero_add, Nat.mul_zero, List.drop_zero] at h0
  rw [show poly16ToBytes (bytesToPoly16 bs) = (bs.take (32 * 16)) from h0,
      List.take_of_length_le (by omega)]

private theorem encaps2_v5_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {sretPtr esPtr ekPtr : BitVec 64} {dqEs dqEk : Dfrac}
    {sretBytes es ek : List (BitVec 8)}
    (hab : (ab 0).toNat + 6000 ≤ 2 ^ 64)
    (hsretLen : sretBytes.length = 128) (hesLen : es.length = 2080)
    (hekLen : ek.length = 1152) :
    (ptsTo sretPtr .full sretBytes ∗ ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗
      ptsToUninit (ab 0) 6000 ∗ encaps2RoData pl) ⊢
    arm64WpPromotedBlock (encaps2EnvCtx pl) { tlsBase := 0#64 } ab onExit
      mlkemV5Encaps2_l1 encaps2Plan
      (fun _ => ptsTo sretPtr .full (mlkem768Encaps2List es ek) ∗ ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek)
      (fun _ => ptsTo sretPtr .full (mlkem768Encaps2List es ek) ∗ ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek)
      0 [.int .w64 sretPtr, .int .w64 esPtr, .int .w64 ekPtr] [] := by
  -- Phase 1: b0 (uninit stack) -> b10 post-memcpy
  refine Entails.trans (by unfold encaps2RoData; dsimp only [encaps2EnvCtx, encaps2SymAddr]; sep_perm)
    (encaps2_v5_b0_to_b10_postMemcpy
      (dqEs := dqEs) (dqEk := dqEk)
      (F := ptsTo sretPtr .full sretBytes ∗
        ptsTo (pl.atomAddr cst16_off3b80Atom.id) .discarded (leBytes128 cst3b80Vec) ∗
        ptsTo (pl.atomAddr cst16_off3b90Atom.id) .discarded (leBytes128 cst3b90Vec) ∗
        ptsTo (pl.atomAddr cst16_off3ba0Atom.id) .discarded (leBytes128 cst3ba0Vec) ∗
        ptsTo (pl.atomAddr cst16_off3bb0Atom.id) .discarded (leBytes128 cst3bb0Vec) ∗
        ptsTo (pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id) .discarded
          lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes)
      (encaps2_memcpy512_ok pl) hab hesLen hekLen fun stack1 hLen1 hEs1 hZ1 hT0 hT1 hT2 => ?_)
  -- Phase 2: b10 post-memcpy -> b27 (pure BufFuncMReaches / BufReaches!)
  let tHat0 : Poly16 := (byteDecodeRaw 12 ((ek.drop 0).take 384)).map (BitVec.ofNat 16 ·)
  let tHat1 : Poly16 := (byteDecodeRaw 12 ((ek.drop 384).take 384)).map (BitVec.ofNat 16 ·)
  let tHat2 : Poly16 := (byteDecodeRaw 12 ((ek.drop 768).take 384)).map (BitVec.ofNat 16 ·)
  let msgPoly : Poly16 := (decodeAndDecompress 1 ((es.drop 2048).take 32)).map (BitVec.ofNat 16 ·)
  let tHatArr : Array Poly16 := #[tHat0, tHat1, tHat2]
  let rHatArr : Array Poly16 :=
    #[bytesToPoly16 ((es.drop 0).take 512), bytesToPoly16 ((es.drop 512).take 512),
      bytesToPoly16 ((es.drop 1024).take 512)]
  let dot : Poly16 := (List.range 3).foldl
    (fun acc j =>
      let prod := neonPolyNttMul16 (tHatArr.getD j #[]) (rHatArr.getD j #[])
      Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16)
    (Array.replicate 256 0#16)
  let s2 : Poly16 := (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1
  let Stop2 : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ stack2 : List (BitVec 8),
      stack2.length = 6000 ∧ (stack2.drop 0xd0).take 2080 = es ∧
      (stack2.drop 0x8f0).take 128 = List.replicate 128 0#8 ∧
      (stack2.drop 0x970).take 512 = poly16ToBytes msgPoly ∧
      (stack2.drop 0xb70).take 512 = poly16ToBytes s2 ∧
      out = .jump 27 [.int .w64 sretPtr] [] ∧
      m' = [ .init sretPtr .full sretBytes, .init esPtr dqEs es, .init ekPtr dqEk ek,
             .init (ab 0) .full stack2,
             .init (pl.atomAddr cst16_off3b70Atom.id) .discarded (leBytes128 cst3b70Vec),
             .init (pl.atomAddr cst16_off3b80Atom.id) .discarded (leBytes128 cst3b80Vec),
             .init (pl.atomAddr cst16_off3b90Atom.id) .discarded (leBytes128 cst3b90Vec),
             .init (pl.atomAddr cst16_off3ba0Atom.id) .discarded (leBytes128 cst3ba0Vec),
             .init (pl.atomAddr cst16_off3bb0Atom.id) .discarded (leBytes128 cst3bb0Vec),
             .init (pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id) .discarded
               lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ]
  have hP2 := encaps2_v5_b10_postMemcpy_to_b27
    (encaps2EnvCtx pl).symAddr ab 0#64 Stop2
    sretPtr esPtr ekPtr
    (pl.atomAddr cst16_off3b70Atom.id) (pl.atomAddr cst16_off3b80Atom.id)
    (pl.atomAddr cst16_off3b90Atom.id) (pl.atomAddr cst16_off3ba0Atom.id)
    (pl.atomAddr cst16_off3bb0Atom.id) (pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id)
    dqEs dqEk sretBytes es ek stack1 es tHat0 tHat1 tHat2 (b10PostMemcpyEnv (ab 0) sretPtr)
    rfl rfl rfl rfl rfl rfl
    hsretLen hesLen hekLen hLen1 hesLen hEs1 hZ1 hT0 hT1 hT2 rfl rfl rfl rfl
    (fun stack2 hLen2 hEs2 hZ2 hMsg2 hS2 => ⟨stack2, hLen2, hEs2, hZ2, hMsg2, hS2, rfl, rfl⟩)
  have hBlocksEq : (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty).blocks =
      (promoteFn mlkemV5Encaps2_l1 encaps2Plan).blocks := by
    simp only [promoteFn, ProofLib.Core.V5.promoteBlock, ProofLib.Core.V5.entryAbsAt,
      encaps2Plan, Mem2RegPlan.empty]
  refine Entails.trans (by
    dsimp only [interpBufMem, ProofLib.Core.V5.interpBufCell, encaps2EnvCtx, encaps2SymAddr,
      arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
    simp only [AtomSep.sepConj_emp]
    sep_perm)
    (arm64WpFuncM_of_bufFuncMReaches (F := emp) hP2 fun out m₁ hOut => ?_)
  cases out with
  | ret _ _ => exact False.elim hOut
  | jump nb nvs nrs =>
      dsimp only at hOut ⊢
      have hOut' := bufReaches_of_blocks_eq hBlocksEq hOut
      refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_encaps2Plan hOut'
        (fun nb' nvs' nrs' m' hStop => ?_)
        (fun _ _ _ hStop => by rcases hStop with ⟨_, _, _, _, _, _, hOutEq, _⟩; cases hOutEq)
      rcases hStop with ⟨stack2, hLen2, hEs2, hZ2, hMsg2, hS2, hOutEq, rfl⟩
      cases hOutEq
      have hdotSize : dot.size = 256 := by simp [dot, List.range, List.range.loop]
      -- Phase 3: b27 -> b51 post-memcpy
      refine Entails.trans (by
        dsimp only [interpBufMem, ProofLib.Core.V5.interpBufCell, encaps2RoData,
          arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
        sep_cancel)
        (encaps2_v5_b27_to_b51_after_memcpy
          (F := ptsTo sretPtr .full sretBytes ∗ ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ encaps2RoData pl)
          hab (fun dstBs srcBs => by dsimp only [encaps2EnvCtx]; exact ⟨rfl, rfl, dstBs, srcBs, rfl⟩)
          hLen2 hdotSize hEs2 hZ2 hMsg2 hS2
          fun stack3 envAfter h37 h36 hLen3 hC20159 hC3329 hEs3 _hZ3 hMsg3 hInv3 => ?_)
      -- Phase 4: b51 post-memcpy -> ret [] (pure BufFuncMReaches / BufReaches!)
      let err2 : Poly16 := bytesToPoly16 ((es.drop 1536).take 512)
      have hErr2 : (stack3.drop 0x6d0).take 512 = poly16ToBytes err2 := by
        have hSub : (stack3.drop 0x6d0).take 512 = (es.drop 1536).take 512 := by
          rw [← hEs3]; exact (drop_take_sub_slice stack3 0xd0 1536 2080 512 (by omega)).symm
        rw [hSub, poly16ToBytes_bytesToPoly16 (by rw [List.length_take, List.length_drop, hesLen]; omega)]
      let inv : Poly16 := neonInvNttMontgomery16 dot
      let Stop4 : StepOutcome → BufMem → Prop := fun out m' =>
        ∃ stack4 : List (BitVec 8),
          stack4.length = 6000 ∧ out = .ret [] [] ∧
          m' = [ .init sretPtr .full (neonCompressSerialize4 (vPolyOf inv err2 msgPoly)),
                 .init esPtr dqEs es, .init ekPtr dqEk ek, .init (ab 0) .full stack4,
                 .init (pl.atomAddr cst16_off3b70Atom.id) .discarded (leBytes128 cst3b70Vec),
                 .init (pl.atomAddr cst16_off3b80Atom.id) .discarded (leBytes128 cst3b80Vec),
                 .init (pl.atomAddr cst16_off3b90Atom.id) .discarded (leBytes128 cst3b90Vec),
                 .init (pl.atomAddr cst16_off3ba0Atom.id) .discarded (leBytes128 cst3ba0Vec),
                 .init (pl.atomAddr cst16_off3bb0Atom.id) .discarded (leBytes128 cst3bb0Vec),
                 .init (pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id) .discarded
                   lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ]
      have hP4 := encaps2_v5_b51_postMemcpy_to_ret
        (symAddr := (encaps2EnvCtx pl).symAddr) (ab := ab) (tls := 0#64) (Stop := Stop4)
        (sretPtr := sretPtr) (esPtr := esPtr) (ekPtr := ekPtr)
        (ro3b70 := pl.atomAddr cst16_off3b70Atom.id) (ro3b80 := pl.atomAddr cst16_off3b80Atom.id)
        (ro3b90 := pl.atomAddr cst16_off3b90Atom.id) (ro3ba0 := pl.atomAddr cst16_off3ba0Atom.id)
        (ro3bb0 := pl.atomAddr cst16_off3bb0Atom.id)
        (roZetas := pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id)
        (dqEs := dqEs) (dqEk := dqEk)
        (sretBytes := sretBytes) (esBytes := es) (ekBytes := ek) (stack := stack3)
        (ro3b70Bytes := leBytes128 cst3b70Vec) (ro3b80Bytes := leBytes128 cst3b80Vec)
        (ro3b90Bytes := leBytes128 cst3b90Vec) (ro3ba0Bytes := leBytes128 cst3ba0Vec)
        (roZetasBytes := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes)
        (inv := inv) (err2 := err2) (msgPoly := msgPoly) (env51 := envAfter)
        rfl hsretLen hesLen hekLen hLen3
        (leBytes128_length _) (leBytes128_length _) (leBytes128_length _) (leBytes128_length _)
        zetas_atom_length h36 h37 hC20159 hC3329 hErr2 hMsg3 hInv3
        (fun stack4 hLen4 => ⟨stack4, hLen4, rfl, rfl⟩)
      refine Entails.trans (by
        dsimp only [interpBufMem, ProofLib.Core.V5.interpBufCell, encaps2RoData,
          arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
        simp only [AtomSep.sepConj_emp]
        sep_perm)
        (arm64WpFuncM_of_bufFuncMReaches (F := emp) hP4 fun out m₁ hOut => ?_)
      have hFinish : ∀ m', Stop4 (.ret [] []) m' →
          (interpBufMem arm64V4Arch.logic m' ∗ emp) ⊢
          |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps2_l1.allocas encaps2Plan ab ∗
            (ptsTo sretPtr .full (mlkem768Encaps2List es ek) ∗ ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek)) := by
        intro m' hStop4
        rcases hStop4 with ⟨stack4, hLen4, _, rfl⟩
        have hOutEq : neonCompressSerialize4 (vPolyOf inv err2 msgPoly) = mlkem768Encaps2List es ek := by
          have hId := neonCompressSerialize4_vPolyOf_eq_mlkem768Encaps2List es ek
          dsimp only at hId
          rw [tHat_array_eq ek, rHat_array_eq es] at hId
          exact hId
        rw [hOutEq, planKeptRes_encaps2Plan ab]
        dsimp only [interpBufMem, ProofLib.Core.V5.interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
        have hReclaim : ptsTo (ab 0) .full stack4 ⊢ |==> ptsToUninit (ab 0) 6000 := by
          simpa [hLen4] using ptsTo_uninit_of_full (ab 0) stack4
        refine Entails.trans ?_ (AtomSep.bupd_frame_r _ _)
        refine Entails.trans (by sep_cancel) (sepConj_mono_left _ hReclaim)
      cases out with
      | ret vals nrs =>
          dsimp only at hOut ⊢
          rcases hOut with ⟨stack4, hLen4, hOutEq, rfl⟩
          cases hOutEq
          exact hFinish _ ⟨stack4, hLen4, rfl, rfl⟩
      | jump nb nvs nrs =>
          dsimp only at hOut ⊢
          have hOut' := bufReaches_of_blocks_eq hBlocksEq hOut
          refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_encaps2Plan hOut'
            (fun _ _ _ _ hStop => by rcases hStop with ⟨_, _, hOutEq, _⟩; cases hOutEq)
            (fun vals nrs m' hStop => by
              rcases hStop with ⟨stack4, hLen4, hOutEq, rfl⟩
              cases hOutEq
              exact hFinish _ ⟨stack4, hLen4, rfl, rfl⟩)

/-- `0-sorry` AAPCS64 contract verification for `libcrux_ml_kem::mlkem768::incremental::encapsulate2`. -/
theorem mlkem_encaps2_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : Encaps2Placement pl)
    (hctx : ctx ⊢ Encaps2LoadedCtx pl)
    (sretPtr esPtr ekPtr : BitVec 64) (dqEs dqEk : Dfrac)
    (es ek : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr mlkemEncaps2Sym) ctx
      (mlkemEncaps2Spec sretPtr esPtr ekPtr dqEs dqEk es ek) := by
  rw [hpl.sym_encaps2]
  refine AbiCallOk.mono_ctx hctx ?_
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [mlkemEncaps2Spec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ptsToUninit sretPtr 128 ∗
      (Encaps2LoadedCtx pl ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
       ⌜rb.x8 = sretPtr ∧ rb.x0 = esPtr ∧ rb.x1 = ekPtr ∧ es.length = 2080 ∧ ek.length = 1152⌝ ∗
       ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek))
    (by sep_perm) ?_
  refine AtomSep.Reaches.materialize_uninit sretPtr 128 fun sretBytes hsretLen => ?_
  let v4Spec := encaps2V4Spec pl sretPtr esPtr ekPtr dqEs dqEk sretBytes es ek
  have hOk : AbiCallOk onExit
      (pl.atomAddr rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom.id)
      (Encaps2LoadedCtx pl)
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec mlkemV5Encaps2_cc 6128 v4Spec) .sysv := by
    refine abiCallOk_of_funcIR_promoted_noTpidr checkMem2Reg_encaps2Plan
      (encaps2_lowerSound hpl) v4Spec fun args ab hAbB => ?_
    dsimp only [v4Spec, encaps2V4Spec]
    rw [planKeptRes_encaps2Plan ab]
    have hab : (ab 0).toNat + 6000 ≤ 2 ^ 64 := hAbB 0 { size := 6000, align := 16 } rfl
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hArgs, hsretLen', hesLen, hekLen⟩ => ?_
    subst hArgs
    refine Entails.trans (by sep_perm)
      (encaps2_v5_body hab hsretLen' hesLen hekLen)
  rw [AbiCallOk.def_iff] at hOk
  refine Reaches.conseq ?_
    (fun pc' => sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, encaps2V4Spec]
        exact Entails.rfl)))))
    (hOk rb cap hsp hcap)
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, encaps2V4Spec,
    readCallConvArgs, mlkemV5Encaps2_cc]
  refine Entails.trans
    (by sep_perm : _ ⊢
      ⌜rb.x8 = sretPtr ∧ rb.x0 = esPtr ∧ rb.x1 = ekPtr ∧ es.length = 2080 ∧ ek.length = 1152⌝ ∗
      (Encaps2LoadedCtx pl ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
       ptsTo sretPtr .full sretBytes ∗ ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek)) ?_
  refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hes, hek⟩ => ?_
  have hctxRo : Encaps2LoadedCtx pl ⊢ Encaps2LoadedCtx pl ∗ encaps2RoData pl :=
    Entails.trans (by sep_cancel : Encaps2LoadedCtx pl ⊢ Encaps2LoadedCtx pl ∗ Encaps2LoadedCtx pl)
      (sepConj_mono_right _ (encaps2LoadedCtx_roData pl))
  refine Entails.trans (sepConj_mono_left _ hctxRo) ?_
  have hPure :
      List.map (ProofLib.Arm64.V4.Arm64Loc.readMachineRegs rb)
          [ProofLib.Arm64.V4.Arm64Loc.x8, ProofLib.Arm64.V4.Arm64Loc.x0, ProofLib.Arm64.V4.Arm64Loc.x1] =
        [Val.int .w64 sretPtr, Val.int .w64 esPtr, Val.int .w64 ekPtr] ∧
      sretBytes.length = 128 ∧ es.length = 2080 ∧ ek.length = 1152 :=
    ⟨by change [Val.int .w64 rb.x8, Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _; rw [hx8, hx0, hx1],
     hsretLen, hes, hek⟩
  refine Entails.trans (pure_sepConj_intro_left hPure Entails.rfl) ?_
  sep_perm

/-- `0-sorry` `List.Vector` corollary producing `(mlkem768Incremental.encaps2 esVec ekVec).toList`. -/
theorem mlkem_encaps2_vec_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : Encaps2Placement pl)
    (hctx : ctx ⊢ Encaps2LoadedCtx pl)
    (sretPtr esPtr ekPtr : BitVec 64) (dqEs dqEk : Dfrac)
    (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152) :
    AbiCallOk onExit (pl.symAddr mlkemEncaps2Sym) ctx
      (mlkemEncaps2VecSpec sretPtr esPtr ekPtr dqEs dqEk esVec ekVec) := by
  refine AbiCallOk.conseq (Nat.le_refl 6128)
    (fun rb => ?_)
    (fun _ _ => ?_)
    (mlkem_encaps2_sym_ok hpl hctx sretPtr esPtr ekPtr dqEs dqEk esVec.toList ekVec.toList)
  · dsimp only [mlkemEncaps2VecSpec, mlkemEncaps2Spec]
    apply AtomSep.pure_sepConj_elim_left; intro ⟨hx8, hx0, hx1⟩
    exact pure_sepConj_intro_left ⟨hx8, hx0, hx1, esVec.toList_length, ekVec.toList_length⟩ Entails.rfl
  · dsimp only [mlkemEncaps2VecSpec, mlkemEncaps2Spec]
    rw [mlkem768Incremental_encaps2_toList]
    exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2
