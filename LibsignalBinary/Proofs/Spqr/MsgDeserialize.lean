/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgCodecDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5MsgDeserDecomp

/-!
# SPQR v1.6.0 `Message::deserialize` Verification (`LibsignalBinary.Proofs.Spqr.MsgDeserialize`)

ProofLib V5 Tier-0 `MidProg` (`SpqrV5MsgDeserDecomp`) verification of `Message::deserialize`
(`spqrMessageDeserializeAtom`), covering both the tightened `.ct1Ack` `[outPtr + 9] = 1#8`
contract (`messageDeserializeCt1AckByteSpec`) and `messageDeserializeSpec`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.MsgDeserialize

open Arm64 (leBytes16 leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk MachineRegs SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU8 ptsToU16 ptsToU64 ptsToUninit sepExists_intro sepExists_elim
  bupd_intro bupd_mono sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_emp
  sepConj_elim_right pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append ptsToUninit_add
  CodeAtomLoaded)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open CryptoVerification.LibsignalSpqrV1 (Epoch Chunk Message MessagePayload MessageType spqrPolyApi
  decodeVarintLoop decode_varint decode_chunk bytesToVector?)
open LibsignalBinary.Proofs.Spqr.Defs (extRustDeallocSym extFormatInnerSym extDisplayU8Sym
  SpqrByteVecOwn ChunkOwn MessageOwn)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (spqrMessageDeserializeAtom SpqrMsgFmtPlacement
  bupd_sepConj forget_ptsTo take_drop_split
  MessageOwnCt1AckByte MessageDeserializeOutOwnCt1AckByte
  messageDeserializeOutOwnCt1AckByte_to_outOwn
  allocFmtFormatInnerU8Spec messageDeserializeSpec messageDeserializeCt1AckByteSpec
  pack_msgDecode_err byte_and80_zero_iff)
open LibsignalBinary.Generated.Spqr (str1_1_offad3Atom)
open ProofLib.V4 (AllocaId BlockId SymId Val V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch aapcs64CallConv aapcs64Sret)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidBlockCtx MidProg wpBlockTerm_loop_gen)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  abiCallOk_of_wpProgCall_gpr abiCallOk_seam_fnSpecAt
  arm64ProgLinked_empty arm64ProgLinked_add mkV4SretSpec
  wpProgOps_call_ext_gpr0_bupd wpProgOps_call_ext_sret)
open GeneratedLean.VDec.SpqrV5MsgDeserDecomp (spqrMsgDeser_cc spqrMsgDeser_ccTable
  spqrMsgDeser_hints spqrMsgDeser_l2 spqrMsgDeser_lowerSoundWith)

private local instance instElimBupdProgStore (P : MidProg) (ext : arm64V4Arch.EnvCtx)
    (cfg : arm64V4Arch.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : ProofLib.V4.MemW) (addrVar valVar : ProofLib.V4.VarId) (rest : List ProofLib.V4.Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd (ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg ab onExit (.store w addrVar valVar :: rest) env k) :=
  ProofLib.Core.V5.instElimBupdWpOpsStore
    (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
    ext cfg ab onExit w addrVar valVar rest env k

private local instance instElimBupdProgPure (P : MidProg) (ext : arm64V4Arch.EnvCtx)
    (cfg : arm64V4Arch.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (pop : ProofLib.V4.CorePureOp) (argVars : List ProofLib.V4.VarId) (rest : List ProofLib.V4.Op)
    (env : List Val) (k : List Val → SepProp)
    [hRest : AtomSep.IPM.ElimBupd (ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg ab onExit rest
      (ProofLib.V4.evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg)
        pop (ProofLib.V4.envGetList env argVars) :: env) k)] :
    AtomSep.IPM.ElimBupd (ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg ab onExit (.pure pop argVars :: rest) env k) :=
  ProofLib.Core.V5.instElimBupdWpOpsPure
    (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
    ext cfg ab onExit pop argVars rest env k (hRest := hRest)

private theorem prog_store_bupd {P : MidProg} {ext : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : ProofLib.V4.MemW} {addrVar valVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {Pre Q : SepProp}
    (hUpd : Pre ⊢ |==> Q)
    (hCont : Q ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg ab onExit (.store w addrVar valVar :: rest) env k) :
    Pre ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  Entails.trans hUpd (Entails.trans (bupd_mono hCont)
    (ProofLib.Core.V5.instElimBupdWpOpsStore
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
      ext cfg ab onExit w addrVar valVar rest env k).elim_bupd)

private theorem prog_load_slice {P : MidProg} {ext : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (hPerm : Pre ⊢ (ptsTo base dq bs ∗ F))
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBound : off + w.bytes ≤ bs.length)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
        .erased ext cfg ab onExit rest (Val.decodeLE w ((bs.drop off).take w.bytes) :: env) k) :
    Pre ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg ab onExit (.load w addrVar :: rest) env k :=
  Entails.trans hPerm (ProofLib.Core.V5.wpOps_load_slice_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit) hAddr hBound hCont)

private theorem prog_load_slice_u8 {P : MidProg} {ext : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {addrVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (hPerm : Pre ⊢ (ptsTo base dq bs ∗ F))
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hLt : off < bs.length)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
        .erased ext cfg ab onExit rest (.int .w8 bs[off] :: env) k) :
    Pre ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg ab onExit (.load .w8 addrVar :: rest) env k :=
  Entails.trans hPerm (ProofLib.Core.V5.wpOps_load_slice_u8_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit) hAddr hLt hCont)

private theorem prog_undef64 {P : MidProg} {ext : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} {Pre : SepProp}
    (hCont : ∀ v : BitVec 64, Pre ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg ab onExit rest (.int .w64 v :: env) k) :
    Pre ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg ab onExit (.undef (.int .w64) :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_undef_erased (A := ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit) fun v hv => by
    cases v with
    | int w x => cases hv; exact hCont x
    | v128 _ => cases hv
    | bool _ => cases hv

private theorem sepExists_intro2 {α β : Type} (P : α → β → SepProp) (a : α) (b : β) :
    P a b ⊢ ∃ₛ x, ∃ₛ y, P x y :=
  Entails.trans (sepExists_intro (P a) b) (sepExists_intro (fun x => ∃ₛ y, P x y) a)

private theorem entails_ite_t {P t e : SepProp} {b : Bool} (h : b = true := by decide) (ht : P ⊢ t) :
    P ⊢ (if b = true then t else e) := by simp [h, ht]

private theorem entails_ite_f {P t e : SepProp} {b : Bool} (h : b = false := by decide) (he : P ⊢ e) :
    P ⊢ (if b = true then t else e) := by simp [h, he]

private def mdSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr extDisplayU8Sym
  | 1 => pl.atomAddr str1_1_offad3Atom.id
  | 2 => pl.symAddr extFormatInnerSym
  | 3 => pl.symAddr extRustDeallocSym
  | 4 => pl.atomAddr spqrMessageDeserializeAtom.id
  | _ => 0#64

private def mdStackOf (fmtStN deallocStN : Nat) : SymId → Nat
  | 2 => fmtStN
  | 3 => deallocStN
  | 4 => 144 + Nat.max fmtStN deallocStN
  | _ => 0

private def regs0 : MachineRegs :=
  MachineRegs.mk 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
    0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
    default 0#32 default

private def fmtV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (fmtPN fmtSN fmtStN : Nat)
    (argsPtr valPtr sretFmtPtr : BitVec 64) (val : BitVec 8) (pa sa : Nat) :
    V4CallSpec SepProp :=
  let abi := allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id)
    argsPtr valPtr sretFmtPtr .full val pa sa fmtPN fmtSN fmtStN
  mkV4SretSpec 1 2
    (fun sret xs => match xs with
      | [x0, x1] => abi.pre ({ regs0 with x0 := x0, x1 := x1, x8 := sret })
      | _ => ⌜False⌝)
    (fun _ _ => abi.post regs0 regs0)

private def deallocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (deallocStN : Nat)
    (fmtPtr : BitVec 64) (cap pa sa : Nat) : V4CallSpec SepProp :=
  let abi := freeBlockBudgetSpec m.Heap m.Block fmtPtr cap pa sa deallocStN
  mkV4GprSpec 2 3 0
    (fun xs => match xs with
      | [x0, x1, x2] => abi.pre ({ regs0 with x0 := x0, x1 := x1, x2 := x2 })
      | _ => ⌜False⌝)
    (fun _ _ => abi.post regs0 regs0)

private def mdExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (fmtPN fmtSN fmtStN deallocStN : Nat) : Arm64EnvCtx :=
  { symAddr := mdSymAddr pl
    calls := fun sym cc spec =>
      (sym = 2 ∧ cc = 1 ∧ ∃ argsPtr valPtr sretFmtPtr val pa sa,
        spec = fmtV4Spec m fmtPN fmtSN fmtStN argsPtr valPtr sretFmtPtr val pa sa) ∨
      (sym = 3 ∧ cc = 2 ∧ ∃ fmtPtr cap pa sa,
        spec = deallocV4Spec m deallocStN fmtPtr cap pa sa)
    callsInd := fun _ _ _ => False
    callConvs := spqrMsgDeser_ccTable }

private def mdProg : MidProg :=
  MidProg.add MidProg.empty 4 {
    fn := spqrMsgDeser_l2
    cc := 0
    abPred := FrameChunksAbLayout spqrMsgDeser_hints.frameSize spqrMsgDeser_hints.chunks
  }

private theorem mdExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (fmtPN fmtSN fmtStN deallocStN : Nat)
    (hfmt : ∀ argsPtr valPtr sretFmtPtr val pa sa, AbiCallOk onExit (pl.symAddr extFormatInnerSym) ctx
      (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id)
        argsPtr valPtr sretFmtPtr .full val pa sa fmtPN fmtSN fmtStN))
    (hdealloc : ∀ fmtPtr cap pa sa, AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block fmtPtr cap pa sa deallocStN)) :
    Arm64ExtSound onExit ctx (mdExt m fmtPN fmtSN fmtStN deallocStN)
      (mdStackOf fmtStN deallocStN) .sysv := by
  intro sym ccId cc sig spec hCall hCc hSig
  rcases hCall with ⟨rfl, rfl, argsPtr, valPtr, sretFmtPtr, val, pa, sa, rfl⟩ |
                    ⟨rfl, rfl, fmtPtr, cap, pa, sa, rfl⟩
  · have hccEq : cc = aapcs64Sret 2 := by
      simp [mdExt, spqrMsgDeser_ccTable, GeneratedLean.VDec.SpqrV5MsgDeserDecomp.spqrMsgDeser_ccEntries] at hCc
      exact hCc.symm
    subst hccEq
    refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
      (hfmt argsPtr valPtr sretFmtPtr val pa sa)
    · exact Entails.rfl
    · exact Entails.rfl
  · have hccEq : cc = aapcs64CallConv 3 0 0 0 false := by
      simp [mdExt, spqrMsgDeser_ccTable, GeneratedLean.VDec.SpqrV5MsgDeserDecomp.spqrMsgDeser_ccEntries] at hCc
      exact hCc.symm
    subst hccEq
    refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
      (hdealloc fmtPtr cap pa sa)
    · exact Entails.rfl
    · exact Entails.rfl

private theorem mdVeneers {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : SpqrMsgFmtPlacement pl) :
    ctx ⊢ AtomVeneersLoaded spqrMessageDeserializeAtom pl := by
  have hrel : ∀ r ∈ spqrMessageDeserializeAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x2ec ∨ r.offset = 0x328 := by decide
  refine Entails.trans ?_ (atomVeneersLoaded_of_relocs fun r hr hk => ?_)
  · rw [← sepConj_emp ctx]; exact sepConj_elim_right ctx emp
  · rcases hrel r hr hk with h | h <;> rw [h]
    · exact hpl.ven_mdes_2ec
    · exact hpl.ven_mdes_328

private theorem mdLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : SpqrMsgFmtPlacement pl) (fmtPN fmtSN fmtStN deallocStN : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageDeserializeAtom pl)
    (hfmt : ∀ argsPtr valPtr sretFmtPtr val pa sa, AbiCallOk onExit (pl.symAddr extFormatInnerSym) ctx
      (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id)
        argsPtr valPtr sretFmtPtr .full val pa sa fmtPN fmtSN fmtStN))
    (hdealloc : ∀ fmtPtr cap pa sa, AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block fmtPtr cap pa sa deallocStN)) :
    Arm64ProgLinked onExit ctx mdProg (mdExt m fmtPN fmtSN fmtStN deallocStN)
      (mdStackOf fmtStN deallocStN) .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty (mdExtSound m fmtPN fmtSN fmtStN deallocStN hfmt hdealloc))
    (cc := spqrMsgDeser_cc) (by rfl) fun envCtx hSym _ hConvs hCalls => ?_
  refine spqrMsgDeser_lowerSoundWith onExit pl ctx envCtx (Nat.max fmtStN deallocStN)
    (fun d => mdStackOf fmtStN deallocStN d.sym) hcode (mdVeneers hpl) ?_ ?_ ?_
  · intro d hd
    simp only [spqrMsgDeser_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact Nat.le_max_left fmtStN deallocStN
    · exact Nat.le_max_right fmtStN deallocStN
  · intro d calleeCc sig spec hd hCc hSig hEnvCall
    simp only [spqrMsgDeser_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨rfl, by
        have h := hCalls 2 1 calleeCc sig spec hCc hSig hEnvCall
        simpa [mdExt, mdSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          extFormatInnerSym] using h⟩
    · exact ⟨rfl, by
        have h := hCalls 3 2 calleeCc sig spec hCc hSig hEnvCall
        simpa [mdExt, mdSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          extRustDeallocSym] using h⟩
  · intro d hd
    rw [hSym]
    simp only [spqrMsgDeser_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
      simp [mdExt, mdSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        extDisplayU8Sym, str1_1_offad3Atom]

private theorem spqrMsgDeser_l2_allocas :
    spqrMsgDeser_l2.allocas = [{ size := 96, align := 16 }] := rfl

private theorem midAllocaRes_96 (ab : AllocaId → BitVec 64) :
    ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic [{ size := 96, align := 16 }] ab =
      (⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96) := by
  change (⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 96 ∗ emp)) = _
  rw [sepConj_emp]

private theorem ab0_align8 {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout spqrMsgDeser_hints.frameSize spqrMsgDeser_hints.chunks ab) :
    (ab 0).toNat % 8 = 0 := by
  rcases h with ⟨entrySp, hAl16, rfl⟩
  change (entrySp + BitVec.ofInt 64 (-144)).toNat % 8 = 0
  bv_solve

private theorem ptsTo25_split9 (p : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8))
    (h : xs.length = 25) :
    ptsTo p dq xs = (ptsTo p dq (xs.take 9) ∗ ptsTo (p + 9#64) dq (xs.drop 9)) := by
  conv_lhs => rw [← List.take_append_drop 9 xs]
  rw [ptsTo_append (by simp [h]), List.length_take_of_le (by omega)]

private theorem ptsTo16_uninit9_to_ptsTo9_uninit16 (p : BitVec 64) (a : List (BitVec 8))
    (ha : a.length = 16) :
    (ptsTo p .full a ∗ ptsToUninit (p + 16#64) 9) ⊢
      |==> (ptsTo p .full (a.take 9) ∗ ptsToUninit (p + 9#64) 16) := by
  conv_lhs =>
    rw [← List.take_append_drop 9 a, ptsTo_append (by simp [ha]), List.length_take_of_le (by omega)]
  rw [sepConj_assoc]
  refine Entails.trans
    (bupd_sepConj (bupd_intro _)
      (Entails.trans (bupd_sepConj (forget_ptsTo (n := 7) _ _ (by simp [ha])) (bupd_intro _))
        (bupd_mono ?_))) Entails.rfl
  rw [show (16 : Nat) = 7 + 9 from rfl, ptsToUninit_add (m := 7) (n := 9) (by decide),
      show (9#64 : BitVec 64) = BitVec.ofNat 64 9 from rfl,
      show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl,
      ProofLib.Core.V5.bv64_add_ofNat]
  exact Entails.rfl

private theorem alloca96_merge_err (a : BitVec 64) (ab0_32 ab74_22 : SepProp)
    (hab0 : ab0_32 ⊢ |==> ptsToUninit a 32)
    (hab74 : ab74_22 ⊢ |==> ptsToUninit (a + 74#64) 22) :
    (ab0_32 ∗ ptsToUninit (a + 32#64) 42 ∗ ab74_22) ⊢ |==> ptsToUninit a 96 := by
  refine Entails.trans (bupd_sepConj hab0 (bupd_sepConj (bupd_intro _) hab74)) (bupd_mono ?_)
  rw [show (96 : Nat) = 32 + (42 + 22) from rfl,
      ptsToUninit_add (addr := a) (m := 32) (n := 64) (by decide),
      ptsToUninit_add (addr := a + 32#64) (m := 42) (n := 22) (by decide),
      ProofLib.Core.V5.bv64_add_ofNat]
  exact Entails.rfl

private theorem alloca96_merge_work (a : BitVec 64) (ab0_32 ab74_22 : SepProp)
    (hab0 : ab0_32 ⊢ |==> ptsToUninit a 32)
    (hab74 : ab74_22 ⊢ |==> ptsToUninit (a + 74#64) 22)
    (s25 s4 s2 : List (BitVec 8))
    (h25 : s25.length = 25) (h4 : s4.length = 4) (h2 : s2.length = 2) :
    (ab0_32 ∗ ptsTo (a + 32#64) .full s25 ∗ ptsToUninit (a + 57#64) 11 ∗
     ptsTo (a + 68#64) .full s4 ∗ ptsTo (a + 72#64) .full s2 ∗ ab74_22) ⊢
      |==> ptsToUninit a 96 := by
  refine Entails.trans (bupd_sepConj hab0 (bupd_sepConj (forget_ptsTo _ s25 h25)
    (bupd_sepConj (bupd_intro _) (bupd_sepConj (forget_ptsTo _ s4 h4)
      (bupd_sepConj (forget_ptsTo _ s2 h2) hab74))))) (bupd_mono ?_)
  rw [show (96 : Nat) = 32 + (25 + (11 + (4 + (2 + 22)))) from rfl,
      ptsToUninit_add (addr := a) (m := 32) (n := 64) (by decide),
      ptsToUninit_add (addr := a + 32#64) (m := 25) (n := 39) (by decide), ProofLib.Core.V5.bv64_add_ofNat,
      ptsToUninit_add (addr := a + 57#64) (m := 11) (n := 28) (by decide), ProofLib.Core.V5.bv64_add_ofNat,
      ptsToUninit_add (addr := a + 68#64) (m := 4) (n := 24) (by decide), ProofLib.Core.V5.bv64_add_ofNat,
      ptsToUninit_add (addr := a + 72#64) (m := 2) (n := 22) (by decide), ProofLib.Core.V5.bv64_add_ofNat]
  exact Entails.rfl

private theorem ab74_b0_reclaim (a : BitVec 64) (b0 : BitVec 8) :
    (ptsToUninit (a + 74#64) 2 ∗ ptsTo (a + 76#64) .full [b0] ∗ ptsToUninit (a + 77#64) 19) ⊢
      |==> ptsToUninit (a + 74#64) 22 := by
  refine Entails.trans (bupd_sepConj (bupd_intro _)
    (bupd_sepConj (forget_ptsTo _ [b0] rfl) (bupd_intro _))) (bupd_mono ?_)
  rw [show (22 : Nat) = 2 + (1 + 19) from rfl,
      ptsToUninit_add (addr := a + 74#64) (m := 2) (n := 20) (by decide), ProofLib.Core.V5.bv64_add_ofNat,
      ptsToUninit_add (addr := a + 76#64) (m := 1) (n := 19) (by decide), ProofLib.Core.V5.bv64_add_ofNat]
  exact Entails.rfl

private theorem ab0_b0_reclaim (a : BitVec 64) (b0 : BitVec 8) :
    (ptsToUninit a 16 ∗ ptsTo (a + 16#64) .full [b0] ∗ ptsToUninit (a + 17#64) 15) ⊢
      |==> ptsToUninit a 32 := by
  refine Entails.trans (bupd_sepConj (bupd_intro _)
    (bupd_sepConj (forget_ptsTo _ [b0] rfl) (bupd_intro _))) (bupd_mono ?_)
  rw [show (32 : Nat) = 16 + (1 + 15) from rfl,
      ptsToUninit_add (addr := a) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := a + 16#64) (m := 1) (n := 15) (by decide), ProofLib.Core.V5.bv64_add_ofNat]
  exact Entails.rfl

private theorem ab0_fmt_reclaim (a : BitVec 64) (v0 v1 v2 : BitVec 64) :
    (ptsToUninit a 8 ∗ ptsToU64 (a + 8#64) .full v0 ∗ ptsToU64 (a + 16#64) .full v1 ∗
     ptsToU64 (a + 24#64) .full v2) ⊢ |==> ptsToUninit a 32 := by
  dsimp only [ptsToU64]
  refine Entails.trans (bupd_sepConj (bupd_intro _)
    (bupd_sepConj (forget_ptsTo _ _ rfl)
      (bupd_sepConj (forget_ptsTo _ _ rfl)
        (forget_ptsTo _ _ rfl)))) (bupd_mono ?_)
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl,
      ptsToUninit_add (addr := a) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := a + 8#64) (m := 8) (n := 16) (by decide), ProofLib.Core.V5.bv64_add_ofNat,
      ptsToUninit_add (addr := a + 16#64) (m := 8) (n := 8) (by decide), ProofLib.Core.V5.bv64_add_ofNat]
  exact Entails.rfl

private theorem ab74_fmt_reclaim (a : BitVec 64) (b0 : BitVec 8) (v0 v1 : BitVec 64) :
    (ptsToUninit (a + 74#64) 2 ∗ ptsTo (a + 76#64) .full [b0] ∗ ptsToUninit (a + 77#64) 3 ∗
     ptsToU64 (a + 80#64) .full v0 ∗ ptsToU64 (a + 88#64) .full v1) ⊢
      |==> ptsToUninit (a + 74#64) 22 := by
  dsimp only [ptsToU64]
  refine Entails.trans (bupd_sepConj (bupd_intro _)
    (bupd_sepConj (forget_ptsTo _ [b0] rfl)
      (bupd_sepConj (bupd_intro _)
        (bupd_sepConj (forget_ptsTo _ _ rfl)
          (forget_ptsTo _ _ rfl))))) (bupd_mono ?_)
  rw [show (22 : Nat) = 2 + (1 + (3 + (8 + 8))) from rfl,
      ptsToUninit_add (addr := a + 74#64) (m := 2) (n := 20) (by decide), ProofLib.Core.V5.bv64_add_ofNat,
      ptsToUninit_add (addr := a + 76#64) (m := 1) (n := 19) (by decide), ProofLib.Core.V5.bv64_add_ofNat,
      ptsToUninit_add (addr := a + 77#64) (m := 3) (n := 16) (by decide), ProofLib.Core.V5.bv64_add_ofNat,
      ptsToUninit_add (addr := a + 80#64) (m := 8) (n := 8) (by decide), ProofLib.Core.V5.bv64_add_ofNat]
  exact Entails.rfl

private theorem add1_add_ofNat (p : BitVec 64) (idx : Nat) :
    (p + 1#64) + BitVec.ofNat 64 idx = p + BitVec.ofNat 64 (idx + 1) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 idx) 1#64]

private theorem val_encodeLE_decodeLE_128 (bs : List (BitVec 8)) (h : bs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 bs) = bs := by
  dsimp only [Val.encodeLE, Val.decodeLE]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]

private theorem val_encodeLE_decodeLE_32 (bs : List (BitVec 8)) (h : bs.length = 4) :
    Val.encodeLE .w32 (Val.decodeLE .w32 bs) = bs := by
  simp only [Val.encodeLE, Val.decodeLE, Val.asInt, ↓reduceDIte]
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]

private theorem val_encodeLE_decodeLE_16 (bs : List (BitVec 8)) (h : bs.length = 2) :
    Val.encodeLE .w16 (Val.decodeLE .w16 bs) = bs := by
  simp only [Val.encodeLE, Val.decodeLE, Val.asInt, ↓reduceDIte]
  rw [AtomSep.Pure.leBytes16_word16OfBytesLE (xs := bs) (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]

private theorem decode_chunk_of_varint {rest tail : List (BitVec 8)} {acc : BitVec 64}
    (h : decodeVarintLoop 0 0#64 rest = some (acc, tail)) :
    decode_chunk spqrPolyApi rest =
      if tail.length < 32 ∨ 65535 < acc.toNat then .error .msgDecode
      else match bytesToVector? 32 (tail.take 32) with
        | some v => .ok (spqrPolyApi.mkChunk (acc.truncate 16) v, tail.drop 32)
        | none => .error .msgDecode := by
  unfold decode_chunk decode_varint; rw [h]
  simp [Bind.bind, Except.bind, Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]; split <;> rfl

private theorem c32_eq_parts (c32 : List (BitVec 8)) (hc : c32.length = 32) :
    c32 = c32.take 4 ++ ((c32.drop 4).take 2 ++ ([c32[6]'(by omega)] ++ c32.drop 7)) := by
  have h6 : c32.drop 6 = [c32[6]'(by omega)] ++ c32.drop 7 := List.drop_eq_getElem_cons (by omega)
  conv_lhs => rw [← List.take_append_drop 4 c32, take_drop_split c32 4 2, show 4 + 2 = 6 from rfl, h6]

private theorem bSxt_and_bit31 (bi : BitVec 8) :
    let bSxt : BitVec 64 :=
      BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 bi <<< 24).sshiftRight 24)
    ((bSxt &&& 2147483648#64) != 0#64) = bi[7] := by
  revert bi; decide

private theorem varint_acc_step (acc : BitVec 64) (bi : BitVec 8) (idx : Nat) (hidx : idx < 10) :
    ((BitVec.zeroExtend 64 bi &&& 127#64) <<< ((BitVec.ofNat 64 (7 * idx)).toNat % 64)) ||| acc =
      acc ||| (BitVec.zeroExtend 64 (bi &&& 127#8) <<< (7 * idx)) := by
  have hmod : (BitVec.ofNat 64 (7 * idx)).toNat % 64 = 7 * idx := by
    rw [BitVec.toNat_ofNat]; omega
  have h1 : BitVec.zeroExtend 64 bi &&& 127#64 = BitVec.zeroExtend 64 (bi &&& 127#8) := by
    revert bi; decide
  rw [BitVec.or_comm, hmod, h1]

private theorem decodeVarintLoop_step_cont {idx : Nat} {acc : BitVec 64} {bi : BitVec 8}
    {tl : List (BitVec 8)} (hidx : idx < 9) (h7 : bi[7] = true) :
    decodeVarintLoop idx acc (bi :: tl) =
      decodeVarintLoop (idx + 1) (acc ||| (BitVec.zeroExtend 64 (bi &&& 127#8) <<< (7 * idx))) tl := by
  have h80 : ¬(bi &&& 128#8 = 0#8) := fun h => by
    have := (byte_and80_zero_iff bi).mp h; simp [h7] at this
  have hne : ¬(idx + 1 = CryptoVerification.LibsignalSpqrV1.MAX_VARINT_BYTES_LEN) := by
    change ¬(idx + 1 = 10); omega
  conv_lhs => unfold decodeVarintLoop
  dsimp only
  simp only [h80, hne, ↓reduceIte]

private theorem decodeVarintLoop_step_stop {idx : Nat} {acc : BitVec 64} {bi : BitVec 8}
    {tl : List (BitVec 8)} (h7 : bi[7] = false) :
    decodeVarintLoop idx acc (bi :: tl) =
      some (acc ||| (BitVec.zeroExtend 64 (bi &&& 127#8) <<< (7 * idx)), tl) := by
  unfold decodeVarintLoop
  have h80 : bi &&& 128#8 = 0#8 := (byte_and80_zero_iff bi).mpr h7
  simp only [h80, ↓reduceIte]

private theorem drop_take_sub {α : Type} (xs : List α) (k off len : Nat) (h : off + len ≤ 32) :
    (xs.drop (k + off)).take len = (((xs.drop k).take 32).drop off).take len := by
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

private theorem out48_split_err (outPtr : BitVec 64) (oInit : List (BitVec 8)) (ho48 : oInit.length = 48) :
    ptsTo outPtr .full oInit =
      (ptsTo outPtr .full (oInit.take 8) ∗
       ptsTo (outPtr + 8#64) .full [oInit[8]'(by omega)] ∗
       ptsTo (outPtr + 9#64) .full ((oInit.drop 9).take 7) ∗
       ptsTo (outPtr + 16#64) .full [oInit[16]'(by omega)] ∗
       ptsTo (outPtr + 17#64) .full ((oInit.drop 17).take 23) ∗
       ptsTo (outPtr + 40#64) .full (oInit.drop 40)) := by
  have h8 : (oInit.drop 8).take 1 = [oInit[8]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega)]; rfl
  have h16 : (oInit.drop 16).take 1 = [oInit[16]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega)]; rfl
  conv_lhs =>
    rw [← List.take_append_drop 8 oInit, take_drop_split oInit 8 1, take_drop_split oInit 9 7,
        take_drop_split oInit 16 1, take_drop_split oInit 17 23]
  rw [h8, h16, ptsTo_append (by simp [ho48]), show (oInit.take 8).length = 8 by simp [ho48],
      ptsTo_append (by simp [ho48]), List.length_singleton, ProofLib.Core.V5.bv64_add_ofNat,
      ptsTo_append (by simp [ho48]), show ((oInit.drop 9).take 7).length = 7 by simp [ho48], ProofLib.Core.V5.bv64_add_ofNat,
      ptsTo_append (by simp [ho48]), List.length_singleton, ProofLib.Core.V5.bv64_add_ofNat,
      ptsTo_append (by simp [ho48]), show ((oInit.drop 17).take 23).length = 23 by simp [ho48], ProofLib.Core.V5.bv64_add_ofNat]

private theorem out48_split_ok44 (outPtr : BitVec 64) (oInit : List (BitVec 8)) (ho48 : oInit.length = 48) :
    ptsTo outPtr .full oInit ⊢ |==> (ptsToUninit outPtr 44 ∗ ptsTo (outPtr + 44#64) .full (oInit.drop 44)) := by
  conv_lhs => rw [← List.take_append_drop 44 oInit]
  rw [ptsTo_append (by simp [ho48]), show (oInit.take 44).length = 44 by simp [ho48]]
  exact bupd_sepConj (forget_ptsTo (n := 44) _ _ (by simp [ho48])) (bupd_intro _)

private def mdMbc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr remPtr : BitVec 64) (dqRem : Dfrac)
    (epoch : Epoch) (rem : List (BitVec 8)) (pa0 sa0 fmtPN fmtSN fmtStN deallocStN : Nat)
    (ab : AllocaId → BitVec 64) : MidBlockCtx arm64V4Arch .erased :=
  { prog := mdProg
    ext := (mdExt m fmtPN fmtSN fmtStN deallocStN : arm64V4Arch.EnvCtx)
    cfg := { tlsBase := 0#64 }
    onExit := fun o _ => onExit o
    fn := spqrMsgDeser_l2
    ab := ab
    post := fun rets =>
      |==> ((⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96) ∗
        ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
          (messageDeserializeCt1AckByteSpec m.Heap outPtr remPtr dqRem epoch rem
            pa0 sa0 fmtPN fmtSN (144 + Nat.max fmtStN deallocStN)).post regs0 regs0) }

private def mdVarintInv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr remPtr : BitVec 64) (dqRem : Dfrac)
    (epoch : Epoch) (b0 : BitVec 8) (rest : List (BitVec 8)) (oInit : List (BitVec 8))
    (ab0_32 ab74_22 : SepProp) (pa0 sa0 : Nat) (ab : AllocaId → BitVec 64)
    (remSteps : Nat) (args : List Val) : SepProp :=
  ∃ₛ idx : Nat, ∃ₛ acc : BitVec 64,
    ⌜idx + remSteps + 1 = Nat.min rest.length 10 ∧
     decodeVarintLoop 0 0#64 rest = decodeVarintLoop idx acc (rest.drop idx) ∧
     args = [.int .w64 outPtr, .int .w64 epoch, .int .w64 remPtr,
             .int .w64 (BitVec.ofNat 64 (b0 :: rest).length),
             .int .w64 (b0.zeroExtend 64), .int .w64 acc, .int .w64 (ab 0 + 96#64),
             .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 (Nat.min rest.length 10)),
             .int .w64 (BitVec.ofNat 64 (7 * idx)), .int .w64 (remPtr + 1#64)]⌝ ∗
    ptsTo outPtr .full oInit ∗ ab0_32 ∗ ptsToUninit (ab 0 + 32#64) 42 ∗ ab74_22 ∗
    ptsTo remPtr dqRem (b0 :: rest) ∗ m.Heap pa0 sa0

private theorem md_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr remPtr : BitVec 64) (dqRem : Dfrac)
    (epoch : Epoch) (rem : List (BitVec 8)) (oInit : List (BitVec 8))
    (pa0 sa0 fmtPN fmtSN fmtStN deallocStN : Nat) (ab : AllocaId → BitVec 64)
    (hout48 : outPtr.toNat + 48 ≤ 2 ^ 64) (ho48 : oInit.length = 48)
    (hab96 : (ab 0).toNat + 96 ≤ 2 ^ 64)
    (ab0_32 ab74_22 : SepProp)
    (hab0 : ab0_32 ⊢ |==> ptsToUninit (ab 0) 32)
    (hab74 : ab74_22 ⊢ |==> ptsToUninit (ab 0 + 74#64) 22)
    (bid : BlockId) (hbid : bid = 10 ∨ bid = 40 ∨ bid = 46)
    (pa' sa' : Nat) (hpa' : pa0 - fmtPN ≤ pa') (hsa' : sa0 - fmtSN ≤ sa')
    (herr : Message.deserialize spqrPolyApi epoch rem = .error .msgDecode) :
    (ptsTo outPtr .full oInit ∗ ab0_32 ∗ ptsToUninit (ab 0 + 32#64) 42 ∗ ab74_22 ∗
     ptsTo remPtr dqRem rem ∗ m.Heap pa' sa') ⊢
      (mdMbc m outPtr remPtr dqRem epoch rem pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab).wpBlk
        bid [.int .w64 outPtr] := by
  rw [out48_split_err outPtr oInit ho48]
  rcases hbid with rfl | rfl | rfl <;> (
    prog_enter
    prog_steps_block
    dsimp only [mdMbc, ProofLib.Arm64.V4.Bridges.matchGprList, messageDeserializeCt1AckByteSpec,
      Val.encodeLE]
    rw [herr]
    have hpack := pack_msgDecode_err outPtr hout48 (oInit.take 8) ((oInit.drop 9).take 7)
      ((oInit.drop 17).take 23) (oInit.drop 40) (by simp [ho48]) (by simp [ho48]) (by simp [ho48]) (by simp [ho48])
    refine Entails.trans (Q := (ab0_32 ∗ ptsToUninit (ab 0 + 32#64) 42 ∗ ab74_22) ∗ _) (by sep_perm)
      (Entails.trans (bupd_sepConj (alloca96_merge_err (ab 0) ab0_32 ab74_22 hab0 hab74) (bupd_intro _))
        (bupd_mono ?_))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro2 _ pa' sa'))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab96 Entails.rfl))
    sep_rw [hpack]
    sep_perm)

private theorem md_b39 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr remPtr : BitVec 64) (dqRem : Dfrac)
    (epoch : Epoch) (rem : List (BitVec 8)) (oInit : List (BitVec 8))
    (pa0 sa0 fmtPN fmtSN fmtStN deallocStN : Nat) (ab : AllocaId → BitVec 64)
    (ho48 : oInit.length = 48) (hab96 : (ab 0).toNat + 96 ≤ 2 ^ 64)
    (ab0_32 ab74_22 : SepProp)
    (hab0 : ab0_32 ⊢ |==> ptsToUninit (ab 0) 32)
    (hab74 : ab74_22 ⊢ |==> ptsToUninit (ab 0 + 74#64) 22)
    (tag8 : BitVec 8) (vMid vIdx : BitVec 64) (s25 s4 s2 : List (BitVec 8))
    (msgOut : Message spqrPolyApi)
    (h25 : s25.length = 25) (h4 : s4.length = 4) (h2 : s2.length = 2)
    (hdes : Message.deserialize spqrPolyApi epoch rem = .ok msgOut)
    (hpack_msg : ∀ p1 : List (BitVec 8), p1.length = 4 →
      (ptsToU64 outPtr .full epoch ∗ ptsToU8 (outPtr + 8#64) .full tag8 ∗
       ptsTo (outPtr + 9#64) .full [1#8] ∗
       ptsTo (outPtr + 10#64) .full (s4 ++ (s2 ++ ([vMid.truncate 8] ++ s25))) ∗
       ptsToU16 (outPtr + 42#64) .full (vIdx.truncate 16) ∗
       ptsTo (outPtr + 44#64) .full p1) ⊢ MessageOwnCt1AckByte outPtr .full msgOut) :
    (ptsTo outPtr .full oInit ∗ ab0_32 ∗ ptsTo (ab 0 + 32#64) .full s25 ∗
     ptsToUninit (ab 0 + 57#64) 11 ∗ ptsTo (ab 0 + 68#64) .full s4 ∗
     ptsTo (ab 0 + 72#64) .full s2 ∗ ab74_22 ∗
     ptsTo remPtr dqRem rem ∗ m.Heap pa0 sa0) ⊢
      (mdMbc m outPtr remPtr dqRem epoch rem pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab).wpBlk
        39 [.int .w64 outPtr, .int .w64 epoch, .int .w64 (tag8.zeroExtend 64),
          .int .w64 vIdx, .int .w64 (ab 0 + 96#64), .int .w64 vMid] := by
  prog_enter
  ipm enter as [ho, ha0, hs25, ha57, hs4, hs2, ha74, hrem, hheap]
  ipm update [ho44u, ho44] consuming [ho] by out48_split_ok44 outPtr oInit ho48
  ipm exit
  prog_alloca_split outPtr into [8, 1, 1, 4, 2, 1, 16, 9, 2]
  prog_steps_block
  dsimp only [mdMbc]
  refine prog_load_slice (base := ab 0 + 32#64) (dq := .full) (bs := s25) (off := 0)
    (by sep_perm) (by dsimp only [ProofLib.V4.envGet, Val.as64]; bv_solve)
    (by dsimp only [ProofLib.V4.MemW.bytes]; omega) ?_
  prog_steps_block
  refine prog_load_slice (base := ab 0 + 32#64) (dq := .full) (bs := s25) (off := 9)
    (by sep_perm) (by dsimp only [ProofLib.V4.envGet, Val.as64]; bv_solve)
    (by dsimp only [ProofLib.V4.MemW.bytes]; omega) ?_
  prog_steps_block
  rw [List.drop_zero, val_encodeLE_decodeLE_128 (s25.take 16) (by simp [h25])]
  have h33 : (outPtr + 17#64) + 16#64 = outPtr + 33#64 := by bv_solve
  have h26 : (outPtr + 17#64) + 9#64 = outPtr + 26#64 := by bv_solve
  refine prog_store_bupd (Q :=
    (ptsTo (outPtr + 17#64) .full ((s25.take 16).take 9) ∗ ptsToUninit (outPtr + 26#64) 16) ∗
    (ptsTo (outPtr + 16#64) .full (Val.encodeLE .w8 (.int .w8 (BitVec.truncate 8 vMid))) ∗
     ptsTo (outPtr + 14#64) .full (Val.encodeLE .w16 (Val.decodeLE .w16 ((s2.drop 0).take ProofLib.V4.MemW.w16.bytes))) ∗
     ptsTo (outPtr + 10#64) .full (Val.encodeLE .w32 (Val.decodeLE .w32 ((s4.drop 0).take ProofLib.V4.MemW.w32.bytes))) ∗
     ptsTo outPtr .full (Val.encodeLE .w64 (.int .w64 epoch)) ∗
     ptsTo (outPtr + 9#64) .full (Val.encodeLE .w8 (.int .w8 1#8)) ∗
     ptsTo (outPtr + 8#64) .full (Val.encodeLE .w8 (.int .w8 tag8)) ∗
     ptsToUninit (outPtr + 42#64) 2 ∗ ptsTo (outPtr + 44#64) .full (oInit.drop 44) ∗
     ab0_32 ∗ ptsTo (ab 0 + 32#64) .full s25 ∗ ptsToUninit (ab 0 + 57#64) 11 ∗
     ptsTo (ab 0 + 68#64) .full s4 ∗ ptsTo (ab 0 + 72#64) .full s2 ∗ ab74_22 ∗
     ptsTo remPtr dqRem rem ∗ m.Heap pa0 sa0)) ?_ ?_
  · refine Entails.trans (Q := (ptsTo (outPtr + 17#64) .full (s25.take 16) ∗ ptsToUninit (outPtr + 33#64) 9) ∗ _)
      (by sep_perm)
      (bupd_sepConj (by simpa only [h33, h26] using
        ptsTo16_uninit9_to_ptsTo9_uninit16 (outPtr + 17#64) (s25.take 16) (by simp [h25]))
        (bupd_intro _))
  prog_steps_block
  dsimp only [mdMbc, ProofLib.Arm64.V4.Bridges.matchGprList, messageDeserializeCt1AckByteSpec]
  rw [hdes, val_encodeLE_decodeLE_128 ((s25.drop 9).take 16) (by simp [h25]),
      List.take_of_length_le (by simp [h25] : (s25.drop 9).length ≤ 16),
      List.drop_zero, List.drop_zero,
      List.take_of_length_le (by dsimp only [ProofLib.V4.MemW.bytes]; omega : s4.length ≤ ProofLib.V4.MemW.w32.bytes),
      List.take_of_length_le (by dsimp only [ProofLib.V4.MemW.bytes]; omega : s2.length ≤ ProofLib.V4.MemW.w16.bytes),
      val_encodeLE_decodeLE_32 s4 h4, val_encodeLE_decodeLE_16 s2 h2]
  have ho25_merge : (ptsTo (outPtr + 17#64) .full ((s25.take 16).take 9) ∗
      ptsTo (outPtr + 26#64) .full (s25.drop 9)) = ptsTo (outPtr + 17#64) .full s25 := by
    rw [List.take_take, show min 9 16 = 9 from rfl, ptsTo25_split9 _ .full s25 h25, h26]
  have hmerge32 : (ptsTo (outPtr + 10#64) .full s4 ∗ ptsTo (outPtr + 14#64) .full s2 ∗
      ptsTo (outPtr + 16#64) .full [vMid.truncate 8] ∗ ptsTo (outPtr + 17#64) .full s25) =
      ptsTo (outPtr + 10#64) .full (s4 ++ (s2 ++ ([vMid.truncate 8] ++ s25))) := by
    symm
    rw [ptsTo_append (by simp [h4, h2, h25]), h4, ProofLib.Core.V5.bv64_add_ofNat,
        ptsTo_append (by simp [h2, h25]), h2, ProofLib.Core.V5.bv64_add_ofNat,
        ptsTo_append (by simp [h25]), List.length_singleton, ProofLib.Core.V5.bv64_add_ofNat]
  refine Entails.trans (Q := (ab0_32 ∗ ptsTo (ab 0 + 32#64) .full s25 ∗
    ptsToUninit (ab 0 + 57#64) 11 ∗ ptsTo (ab 0 + 68#64) .full s4 ∗
    ptsTo (ab 0 + 72#64) .full s2 ∗ ab74_22) ∗ _) (by sep_perm)
    (Entails.trans (bupd_sepConj (alloca96_merge_work (ab 0) ab0_32 ab74_22 hab0 hab74 s25 s4 s2 h25 h4 h2) (bupd_intro _))
      (bupd_mono ?_))
  dsimp only [Val.encodeLE]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro2 _ pa0 sa0))
  refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl))
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab96 Entails.rfl))
  sep_rw [Entails.of_eq ho25_merge]
  sep_rw [Entails.of_eq hmerge32]
  sep_rw [hpack_msg (oInit.drop 44) (by simp [ho48])]
  dsimp only [MessageDeserializeOutOwnCt1AckByte]
  sep_perm

private theorem md_b35 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr remPtr : BitVec 64) (dqRem : Dfrac)
    (epoch : Epoch) (b0 : BitVec 8) (rest : List (BitVec 8)) (oInit : List (BitVec 8))
    (pa0 sa0 fmtPN fmtSN fmtStN deallocStN : Nat) (ab : AllocaId → BitVec 64)
    (hout48 : outPtr.toNat + 48 ≤ 2 ^ 64) (ho48 : oInit.length = 48)
    (hab96 : (ab 0).toNat + 96 ≤ 2 ^ 64) (hrest63 : rest.length + 1 < 2 ^ 63)
    (ab0_32 ab74_22 : SepProp)
    (hab0 : ab0_32 ⊢ |==> ptsToUninit (ab 0) 32)
    (hab74 : ab74_22 ⊢ |==> ptsToUninit (ab 0 + 74#64) 22)
    (k : Nat) (acc : BitVec 64) (bi : BitVec 8)
    (mkPayload : spqrPolyApi.Chunk → MessagePayload spqrPolyApi)
    (hk1 : 1 ≤ k) (hkLen : k ≤ rest.length) (hk10 : k ≤ 10)
    (hvar : decodeVarintLoop 0 0#64 rest = (if bi[7] then none else some (acc, rest.drop k)))
    (hdes_chunk : Message.deserialize spqrPolyApi epoch (b0 :: rest) =
      (match decode_chunk spqrPolyApi rest with
       | .ok (ch, _) => .ok ⟨epoch, mkPayload ch⟩
       | .error e => .error e))
    (hpack_ch : ∀ (ch : Chunk) (p1 : List (BitVec 8)), p1.length = 4 →
      (ptsToU64 outPtr .full epoch ∗ ptsToU8 (outPtr + 8#64) .full b0 ∗
       ptsTo (outPtr + 9#64) .full [1#8] ∗ ptsTo (outPtr + 10#64) .full ch.data.toList ∗
       ptsToU16 (outPtr + 42#64) .full ch.index ∗ ptsTo (outPtr + 44#64) .full p1) ⊢
      MessageOwnCt1AckByte outPtr .full ⟨epoch, mkPayload ch⟩) :
    (ptsTo outPtr .full oInit ∗ ab0_32 ∗ ptsToUninit (ab 0 + 32#64) 42 ∗ ab74_22 ∗
     ptsTo remPtr dqRem (b0 :: rest) ∗ m.Heap pa0 sa0) ⊢
      (mdMbc m outPtr remPtr dqRem epoch (b0 :: rest) pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab).wpBlk
        35 [.int .w64 outPtr, .int .w64 epoch, .int .w64 remPtr,
          .int .w64 (BitVec.ofNat 64 (b0 :: rest).length), .int .w64 (b0.zeroExtend 64),
          .int .w64 acc, .int .w64 (ab 0 + 96#64), .int .w64 (BitVec.ofNat 64 k),
          .int .w64 (BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 bi <<< 24).sshiftRight 24))] := by
  prog_enter
  prog_steps_block
  rw [bSxt_and_bit31 bi]
  cases hbi7 : bi[7]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hvarOk : decodeVarintLoop 0 0#64 rest = some (acc, rest.drop k) := by simpa [hbi7] using hvar
    have hdecChunk := decode_chunk_of_varint hvarOk
    prog_enter
    prog_steps_block
    have hlen1 : (BitVec.ofNat 64 k + 33#64).toNat = k + 33 := by
      rw [show (33#64 : BitVec 64) = BitVec.ofNat 64 33 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat]; omega
    have hlen2 : (BitVec.ofNat 64 (b0 :: rest).length).toNat = rest.length + 1 := by
      simp only [List.length_cons, BitVec.toNat_ofNat]; omega
    by_cases hlt : rest.length < k + 32
    · have hbr36 : (BitVec.ofNat 64 (b0 :: rest).length).ult (BitVec.ofNat 64 k + 33#64) = true := by
        rw [BitVec.ult, decide_eq_true_eq, hlen1, hlen2]; omega
      rw [hbr36]; simp only [↓reduceIte]
      have herr : Message.deserialize spqrPolyApi epoch (b0 :: rest) = .error .msgDecode := by
        have hcond : (rest.drop k).length < 32 ∨ 65535 < acc.toNat := Or.inl (by simp; omega)
        rw [hdes_chunk, hdecChunk]; simp only [hcond, ↓reduceIte]
      exact md_err m outPtr remPtr dqRem epoch (b0 :: rest) oInit pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab
        hout48 ho48 hab96 ab0_32 ab74_22 hab0 hab74 40 (Or.inr (Or.inl rfl)) pa0 sa0 (by omega) (by omega) herr
    · have hbr36 : (BitVec.ofNat 64 (b0 :: rest).length).ult (BitVec.ofNat 64 k + 33#64) = false := by
        rw [BitVec.ult, decide_eq_false_iff_not, hlen1, hlen2]; omega
      rw [hbr36]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter
      prog_steps_block
      by_cases hacc : 65535 < acc.toNat
      · have hbr37 : ((acc >>> 16) != 0#64) = true := by bv_solve
        rw [hbr37]; simp only [↓reduceIte]
        have herr : Message.deserialize spqrPolyApi epoch (b0 :: rest) = .error .msgDecode := by
          have hcond : (rest.drop k).length < 32 ∨ 65535 < acc.toNat := Or.inr hacc
          rw [hdes_chunk, hdecChunk]; simp only [hcond, ↓reduceIte]
        exact md_err m outPtr remPtr dqRem epoch (b0 :: rest) oInit pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab
          hout48 ho48 hab96 ab0_32 ab74_22 hab0 hab74 40 (Or.inr (Or.inl rfl)) pa0 sa0 (by omega) (by omega) herr
      · have hbr37 : ((acc >>> 16) != 0#64) = false := by bv_solve
        rw [hbr37]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_alloca_split (ab 0 + 32#64) into [16, 9, 11, 4, 2]
        prog_enter
        prog_steps_block
        dsimp only [mdMbc]
        refine prog_load_slice (base := remPtr) (dq := dqRem) (bs := b0 :: rest) (off := k + 1)
          (by sep_perm)
          (by dsimp only [ProofLib.V4.envGet, Val.as64]; rw [BitVec.ofNat_add]; bv_solve)
          (by dsimp only [ProofLib.V4.MemW.bytes]; simp; omega) ?_
        prog_steps_block
        refine prog_load_slice (base := remPtr) (dq := dqRem) (bs := b0 :: rest) (off := k + 5)
          (by sep_perm)
          (by dsimp only [ProofLib.V4.envGet, Val.as64]; rw [BitVec.ofNat_add]; bv_solve)
          (by dsimp only [ProofLib.V4.MemW.bytes]; simp; omega) ?_
        prog_steps_block
        refine prog_load_slice (base := remPtr) (dq := dqRem) (bs := b0 :: rest) (off := k + 8)
          (by sep_perm)
          (by dsimp only [ProofLib.V4.envGet, Val.as64]; rw [BitVec.ofNat_add]; bv_solve)
          (by dsimp only [ProofLib.V4.MemW.bytes]; simp; omega) ?_
        prog_steps_block
        refine prog_load_slice (base := remPtr) (dq := dqRem) (bs := b0 :: rest) (off := k + 17)
          (by sep_perm)
          (by dsimp only [ProofLib.V4.envGet, Val.as64]; rw [BitVec.ofNat_add]; bv_solve)
          (by dsimp only [ProofLib.V4.MemW.bytes]; simp; omega) ?_
        prog_steps_block
        refine prog_load_slice_u8 (base := remPtr) (dq := dqRem) (bs := b0 :: rest) (off := k + 7)
          (by sep_perm)
          (by dsimp only [ProofLib.V4.envGet, Val.as64]; rw [BitVec.ofNat_add]; bv_solve)
          (by simp; omega) ?_
        prog_steps_block
        let c32 : List (BitVec 8) := (rest.drop k).take 32
        have hc32 : c32.length = 32 := by simp [c32]; omega
        have hs4 : ((b0 :: rest).drop (k + 1)).take ProofLib.V4.MemW.w32.bytes = c32.take 4 := by
          dsimp only [ProofLib.V4.MemW.bytes, c32]; rw [List.drop_succ_cons, List.take_take]; simp
        have hs2 : ((b0 :: rest).drop (k + 5)).take ProofLib.V4.MemW.w16.bytes = (c32.drop 4).take 2 := by
          dsimp only [ProofLib.V4.MemW.bytes, c32]
          rw [show k + 5 = (k + 4) + 1 from by omega, List.drop_succ_cons]
          exact drop_take_sub rest k 4 2 (by omega)
        have hs16a : ((b0 :: rest).drop (k + 8)).take ProofLib.V4.MemW.w128.bytes = (c32.drop 7).take 16 := by
          dsimp only [ProofLib.V4.MemW.bytes, c32]
          rw [show k + 8 = (k + 7) + 1 from by omega, List.drop_succ_cons]
          exact drop_take_sub rest k 7 16 (by omega)
        have hs16b : ((b0 :: rest).drop (k + 17)).take ProofLib.V4.MemW.w128.bytes = (c32.drop 7).drop 9 := by
          dsimp only [ProofLib.V4.MemW.bytes, c32]
          rw [show k + 17 = (k + 16) + 1 from by omega, List.drop_succ_cons]
          have h1 := drop_take_sub rest k 16 16 (by omega)
          rw [h1, List.drop_drop, List.take_of_length_le (by simp)]
        have hmid : (b0 :: rest)[k + 7]'(by simp; omega) = c32[6]'(by omega) := by
          simp only [c32, List.getElem_take, List.getElem_drop, List.getElem_cons_succ]
        rw [hs4, hs2, hs16a, hs16b, hmid,
            val_encodeLE_decodeLE_32 (c32.take 4) (by simp [hc32]),
            val_encodeLE_decodeLE_16 ((c32.drop 4).take 2) (by simp [hc32]),
            val_encodeLE_decodeLE_128 ((c32.drop 7).take 16) (by simp [hc32])]
        have ha48 : (ab 0 + 32#64) + 16#64 = ab 0 + 48#64 := by bv_solve
        have ha41 : (ab 0 + 32#64) + 9#64 = ab 0 + 41#64 := by bv_solve
        refine prog_store_bupd (Q :=
          (ptsTo (ab 0 + 32#64) .full (((c32.drop 7).take 16).take 9) ∗ ptsToUninit (ab 0 + 41#64) 16) ∗
          (ptsTo (ab 0 + 72#64) .full ((c32.drop 4).take 2) ∗ ptsTo (ab 0 + 68#64) .full (c32.take 4) ∗
           ptsTo remPtr dqRem (b0 :: rest) ∗ ptsTo outPtr .full oInit ∗
           ab0_32 ∗ ptsToUninit (ab 0 + 57#64) 11 ∗ ab74_22 ∗ m.Heap pa0 sa0)) ?_ ?_
        · refine Entails.trans (Q := (ptsTo (ab 0 + 32#64) .full ((c32.drop 7).take 16) ∗ ptsToUninit (ab 0 + 48#64) 9) ∗ _)
            (by sep_perm)
            (bupd_sepConj (by simpa only [ha48, ha41] using
              ptsTo16_uninit9_to_ptsTo9_uninit16 (ab 0 + 32#64) ((c32.drop 7).take 16) (by simp [hc32]))
              (bupd_intro _))
        prog_steps_block 1
        wp_erased_term
        rw [val_encodeLE_decodeLE_128 ((c32.drop 7).drop 9) (by simp [hc32])]
        have ha25_merge : (ptsTo (ab 0 + 32#64) .full (((c32.drop 7).take 16).take 9) ∗
            ptsTo (ab 0 + 41#64) .full ((c32.drop 7).drop 9)) = ptsTo (ab 0 + 32#64) .full (c32.drop 7) := by
          rw [List.take_take, show min 9 16 = 9 from rfl, ptsTo25_split9 _ .full (c32.drop 7) (by simp [hc32]), ha41]
        cases hbv : bytesToVector? 32 c32 with
        | none => unfold bytesToVector? at hbv; simp [hc32] at hbv
        | some v32 =>
          let ch : Chunk := spqrPolyApi.mkChunk (acc.truncate 16) v32
          have hv32_list : v32.toList = c32 := by
            unfold bytesToVector? at hbv; simp [hc32] at hbv; cases hbv; rfl
          have hch_ok : Message.deserialize spqrPolyApi epoch (b0 :: rest) = .ok ⟨epoch, mkPayload ch⟩ := by
            rw [hdes_chunk, hdecChunk]
            have hnot : ¬((rest.drop k).length < 32 ∨ 65535 < acc.toNat) := by simp; omega
            simp only [hnot, ↓reduceIte]
            dsimp only [c32] at hbv
            rw [hbv]
          refine Entails.trans ?_ (md_b39 m outPtr remPtr dqRem epoch (b0 :: rest) oInit pa0 sa0
            fmtPN fmtSN fmtStN deallocStN ab ho48 hab96 ab0_32 ab74_22 hab0 hab74
            b0 ((c32[6]'(by omega)).zeroExtend 64) acc (c32.drop 7) (c32.take 4) ((c32.drop 4).take 2)
            ⟨epoch, mkPayload ch⟩ (by simp [hc32]) (by simp [hc32]) (by simp [hc32]) hch_ok fun p1 hp1 => ?_)
          · sep_rw [Entails.of_eq ha25_merge]; sep_perm
          · have htr : BitVec.truncate 8 ((c32[6]'(by omega)).zeroExtend 64) = c32[6]'(by omega) := by
              ext i hi; simp
            have hdata : ch.data.toList = c32 := by simpa [ch, spqrPolyApi] using hv32_list
            rw [htr, ← c32_eq_parts c32 hc32, ← hdata]
            exact hpack_ch ch p1 hp1
  · simp only [↓reduceIte]
    have herr : Message.deserialize spqrPolyApi epoch (b0 :: rest) = .error .msgDecode := by
      rw [hdes_chunk]; unfold decode_chunk decode_varint; rw [hvar, hbi7]; rfl
    exact md_err m outPtr remPtr dqRem epoch (b0 :: rest) oInit pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab
      hout48 ho48 hab96 ab0_32 ab74_22 hab0 hab74 40 (Or.inr (Or.inl rfl)) pa0 sa0 (by omega) (by omega) herr

private theorem md_chunk_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr remPtr : BitVec 64) (dqRem : Dfrac)
    (epoch : Epoch) (b0 : BitVec 8) (rest : List (BitVec 8)) (oInit : List (BitVec 8))
    (pa0 sa0 fmtPN fmtSN fmtStN deallocStN : Nat) (ab : AllocaId → BitVec 64)
    (hout48 : outPtr.toNat + 48 ≤ 2 ^ 64) (ho48 : oInit.length = 48)
    (hab96 : (ab 0).toNat + 96 ≤ 2 ^ 64) (hrest63 : rest.length + 1 < 2 ^ 63)
    (ab0_32 ab74_22 : SepProp)
    (hab0 : ab0_32 ⊢ |==> ptsToUninit (ab 0) 32)
    (hab74 : ab74_22 ⊢ |==> ptsToUninit (ab 0 + 74#64) 22)
    (loopBid : BlockId) (hloopBid : loopBid = 7 ∨ loopBid = 17 ∨ loopBid = 23 ∨ loopBid = 28 ∨ loopBid = 33)
    (mkPayload : spqrPolyApi.Chunk → MessagePayload spqrPolyApi)
    (hdes_chunk : Message.deserialize spqrPolyApi epoch (b0 :: rest) =
      (match decode_chunk spqrPolyApi rest with
       | .ok (ch, _) => .ok ⟨epoch, mkPayload ch⟩
       | .error e => .error e))
    (hpack_ch : ∀ (ch : Chunk) (p1 : List (BitVec 8)), p1.length = 4 →
      (ptsToU64 outPtr .full epoch ∗ ptsToU8 (outPtr + 8#64) .full b0 ∗
       ptsTo (outPtr + 9#64) .full [1#8] ∗ ptsTo (outPtr + 10#64) .full ch.data.toList ∗
       ptsToU16 (outPtr + 42#64) .full ch.index ∗ ptsTo (outPtr + 44#64) .full p1) ⊢
      MessageOwnCt1AckByte outPtr .full ⟨epoch, mkPayload ch⟩)
    (remSteps0 : Nat) (args0 : List Val) :
    mdVarintInv m outPtr remPtr dqRem epoch b0 rest oInit ab0_32 ab74_22 pa0 sa0 ab remSteps0 args0 ⊢
      (mdMbc m outPtr remPtr dqRem epoch (b0 :: rest) pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab).wpBlk
        loopBid args0 := by
  let mbc := mdMbc m outPtr remPtr dqRem epoch (b0 :: rest) pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab
  refine wpBlockTerm_loop_gen
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased mbc.prog mbc.ext mbc.cfg mbc.onExit)
    loopBid (mdVarintInv m outPtr remPtr dqRem epoch b0 rest oInit ab0_32 ab74_22 pa0 sa0 ab)
    (fun remSteps args ih => ?_) remSteps0 args0
  dsimp only [mdVarintInv]
  refine sepExists_elim fun idx => sepExists_elim fun acc =>
    pure_sepConj_elim_left fun ⟨hsum, hloop, hargs⟩ => ?_
  subst hargs
  have hminL : rest.length.min 10 ≤ rest.length := Nat.min_le_left rest.length 10
  have hminR : rest.length.min 10 ≤ 10 := Nat.min_le_right rest.length 10
  have hidxLt : idx < rest.length := by omega
  have hidx10 : idx < 10 := by omega
  have hdrop : rest.drop idx = rest[idx] :: rest.drop (idx + 1) := List.drop_eq_getElem_cons hidxLt
  have hidx1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have hsh1 : BitVec.ofNat 64 (7 * idx) + 7#64 = BitVec.ofNat 64 (7 * (idx + 1)) := by
    rw [show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  rcases hloopBid with rfl | rfl | rfl | rfl | rfl <;> (
    prog_enter
    prog_steps_block
    dsimp only [mbc, mdMbc]
    refine prog_load_slice_u8 (base := remPtr) (dq := dqRem) (bs := b0 :: rest) (off := idx + 1)
      (by sep_perm)
      (by dsimp only [ProofLib.V4.envGet, Val.as64]; exact add1_add_ofNat remPtr idx)
      (by simp; omega) ?_
    prog_steps_block
    rw [List.getElem_cons_succ, varint_acc_step acc (rest[idx]) idx hidx10]
    cases remSteps with
    | zero =>
      have hge : (BitVec.ofNat 64 (Nat.min rest.length 10)).ule (BitVec.ofNat 64 idx + 1#64) = true := by
        rw [BitVec.ule, decide_eq_true_eq, hidx1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      simp only [hge, ↓reduceIte]
      have hvarLim : decodeVarintLoop 0 0#64 rest =
          if (rest[idx])[7] then none
          else some (acc ||| (BitVec.zeroExtend 64 (rest[idx] &&& 127#8) <<< (7 * idx)), rest.drop (idx + 1)) := by
        rw [hloop, hdrop]
        have hlim : idx = 9 ∨ rest.drop (idx + 1) = [] := by
          by_cases h10 : 10 ≤ rest.length
          · left; have : rest.length.min 10 = 10 := Nat.min_eq_right h10; omega
          · right; rw [List.drop_eq_nil_iff]
            have : rest.length.min 10 = rest.length := Nat.min_eq_left (Nat.le_of_not_le h10); omega
        conv_lhs => unfold decodeVarintLoop
        cases hb7 : (rest[idx])[7]
        · have h80 := (byte_and80_zero_iff rest[idx]).mpr hb7
          simp only [h80, Bool.false_eq_true, ↓reduceIte]
        · have h80 : ¬(rest[idx] &&& 128#8 = 0#8) := fun h => by
            have := (byte_and80_zero_iff _).mp h; simp [hb7] at this
          simp only [h80, ↓reduceIte]
          rcases hlim with rfl | hnil
          · simp [CryptoVerification.LibsignalSpqrV1.MAX_VARINT_BYTES_LEN]
          · rw [hnil]; split <;> rfl
      rw [hidx1]
      exact Entails.trans (by sep_perm)
        (md_b35 m outPtr remPtr dqRem epoch b0 rest oInit pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab
          hout48 ho48 hab96 hrest63 ab0_32 ab74_22 hab0 hab74 (idx + 1) _ rest[idx] mkPayload
          (by omega) (by omega) (by omega) hvarLim hdes_chunk hpack_ch)
    | succ r =>
      have hge : (BitVec.ofNat 64 (Nat.min rest.length 10)).ule (BitVec.ofNat 64 idx + 1#64) = false := by
        rw [BitVec.ule, decide_eq_false_iff_not, hidx1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      simp only [hge, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      prog_steps_block
      rw [bSxt_and_bit31 rest[idx]]
      cases hb7 : (rest[idx])[7]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        try (prog_enter; wp_erased_term)
        have hvarStop : decodeVarintLoop 0 0#64 rest =
            if (rest[idx])[7] then none
            else some (acc ||| (BitVec.zeroExtend 64 (rest[idx] &&& 127#8) <<< (7 * idx)), rest.drop (idx + 1)) := by
          rw [hb7, hloop, hdrop]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact decodeVarintLoop_step_stop hb7
        rw [hidx1]
        exact Entails.trans (by sep_perm)
          (md_b35 m outPtr remPtr dqRem epoch b0 rest oInit pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab
            hout48 ho48 hab96 hrest63 ab0_32 ab74_22 hab0 hab74 (idx + 1) _ rest[idx] mkPayload
            (by omega) (by omega) (by omega) hvarStop hdes_chunk hpack_ch)
      · simp only [↓reduceIte]
        have hloop' : decodeVarintLoop 0 0#64 rest =
            decodeVarintLoop (idx + 1) (acc ||| (BitVec.zeroExtend 64 (rest[idx] &&& 127#8) <<< (7 * idx)))
              (rest.drop (idx + 1)) := by
          rw [hloop, hdrop]; exact decodeVarintLoop_step_cont (by omega) hb7
        dsimp only [mbc, mdMbc] at ih
        refine Entails.trans ?_ (ih r _ (Nat.lt_succ_self r))
        dsimp only [mdVarintInv]
        refine Entails.trans ?_ (sepExists_intro2 _ (idx + 1) (acc ||| (BitVec.zeroExtend 64 (rest[idx] &&& 127#8) <<< (7 * idx))))
        refine pure_sepConj_intro_left ⟨by omega, hloop', by simp [hidx1, hsh1]⟩ (by sep_perm))

private theorem md_chunk_arm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr remPtr : BitVec 64) (dqRem : Dfrac)
    (epoch : Epoch) (b0 : BitVec 8) (rest : List (BitVec 8)) (oInit : List (BitVec 8))
    (pa0 sa0 fmtPN fmtSN fmtStN deallocStN : Nat) (ab : AllocaId → BitVec 64)
    (hout48 : outPtr.toNat + 48 ≤ 2 ^ 64) (ho48 : oInit.length = 48)
    (hab96 : (ab 0).toNat + 96 ≤ 2 ^ 64) (hrest63 : rest.length + 1 < 2 ^ 63)
    (ab0_32 ab74_22 : SepProp)
    (hab0 : ab0_32 ⊢ |==> ptsToUninit (ab 0) 32)
    (hab74 : ab74_22 ⊢ |==> ptsToUninit (ab 0 + 74#64) 22)
    (entryBid loopBid : BlockId)
    (harm : (entryBid = 5 ∧ loopBid = 7) ∨ (entryBid = 15 ∧ loopBid = 17) ∨
            (entryBid = 21 ∧ loopBid = 23) ∨ (entryBid = 26 ∧ loopBid = 28) ∨
            (entryBid = 31 ∧ loopBid = 33))
    (mkPayload : spqrPolyApi.Chunk → MessagePayload spqrPolyApi)
    (hdes_chunk : Message.deserialize spqrPolyApi epoch (b0 :: rest) =
      (match decode_chunk spqrPolyApi rest with
       | .ok (ch, _) => .ok ⟨epoch, mkPayload ch⟩
       | .error e => .error e))
    (hpack_ch : ∀ (ch : Chunk) (p1 : List (BitVec 8)), p1.length = 4 →
      (ptsToU64 outPtr .full epoch ∗ ptsToU8 (outPtr + 8#64) .full b0 ∗
       ptsTo (outPtr + 9#64) .full [1#8] ∗ ptsTo (outPtr + 10#64) .full ch.data.toList ∗
       ptsToU16 (outPtr + 42#64) .full ch.index ∗ ptsTo (outPtr + 44#64) .full p1) ⊢
      MessageOwnCt1AckByte outPtr .full ⟨epoch, mkPayload ch⟩) :
    (ptsTo outPtr .full oInit ∗ ab0_32 ∗ ptsToUninit (ab 0 + 32#64) 42 ∗ ab74_22 ∗
     ptsTo remPtr dqRem (b0 :: rest) ∗ m.Heap pa0 sa0) ⊢
      (mdMbc m outPtr remPtr dqRem epoch (b0 :: rest) pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab).wpBlk
        entryBid [.int .w64 outPtr, .int .w64 epoch, .int .w64 remPtr,
          .int .w64 (BitVec.ofNat 64 (b0 :: rest).length), .int .w64 (b0.zeroExtend 64),
          .int .w64 (ab 0 + 96#64)] := by
  have hloopBid : loopBid = 7 ∨ loopBid = 17 ∨ loopBid = 23 ∨ loopBid = 28 ∨ loopBid = 33 := by
    rcases harm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hLoop := md_chunk_loop m outPtr remPtr dqRem epoch b0 rest oInit pa0 sa0 fmtPN fmtSN fmtStN
    deallocStN ab hout48 ho48 hab96 hrest63 ab0_32 ab74_22 hab0 hab74 loopBid hloopBid
    mkPayload hdes_chunk hpack_ch
  cases rest with
  | nil =>
    have herr : Message.deserialize spqrPolyApi epoch [b0] = .error .msgDecode := by
      rw [hdes_chunk]; rfl
    rw [out48_split_err outPtr oInit ho48]
    rcases harm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
      prog_enter
      prog_steps_block
      prog_enter
      prog_steps_block
      dsimp only [mdMbc, ProofLib.Arm64.V4.Bridges.matchGprList, messageDeserializeCt1AckByteSpec,
        Val.encodeLE]
      rw [herr]
      have hpack := pack_msgDecode_err outPtr hout48 (oInit.take 8) ((oInit.drop 9).take 7)
        ((oInit.drop 17).take 23) (oInit.drop 40) (by simp [ho48]) (by simp [ho48]) (by simp [ho48]) (by simp [ho48])
      refine Entails.trans (Q := (ab0_32 ∗ ptsToUninit (ab 0 + 32#64) 42 ∗ ab74_22) ∗ _) (by sep_perm)
        (Entails.trans (bupd_sepConj (alloca96_merge_err (ab 0) ab0_32 ab74_22 hab0 hab74) (bupd_intro _))
          (bupd_mono ?_))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro2 _ pa0 sa0))
      refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl))
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab96 Entails.rfl))
      sep_rw [hpack]
      sep_perm)
  | cons r0 rs =>
    have hlenNe1 : (BitVec.ofNat 64 (b0 :: r0 :: rs).length == 1#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq
      simp only [List.length_cons, BitVec.toNat_ofNat] at this
      have hmod : (rs.length + 1 + 1) % 2 ^ 64 = rs.length + 2 := Nat.mod_eq_of_lt (by simp at hrest63; omega)
      omega
    have hsub : BitVec.ofNat 64 (b0 :: r0 :: rs).length - 1#64 = BitVec.ofNat 64 (r0 :: rs).length := by
      simp only [List.length_cons]
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add]; bv_solve
    have hmin : (if (BitVec.ofNat 64 (r0 :: rs).length).ult 10#64 = true
        then Val.int .w64 (BitVec.ofNat 64 (r0 :: rs).length)
        else Val.int .w64 (BitVec.zeroExtend ProofLib.V4.W.w64.bits 10#32)) =
        Val.int .w64 (BitVec.ofNat 64 (Nat.min (r0 :: rs).length 10)) := by
      have hto : (BitVec.ofNat 64 (r0 :: rs).length).toNat = (r0 :: rs).length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      by_cases h10 : 10 ≤ (r0 :: rs).length
      · have hult : (BitVec.ofNat 64 (r0 :: rs).length).ult 10#64 = false := by
          rw [BitVec.ult, decide_eq_false_iff_not, hto]; change ¬((r0 :: rs).length < 10); omega
        simp only [hult, Bool.false_eq_true, ↓reduceIte,
          show (r0 :: rs).length.min 10 = 10 from Nat.min_eq_right h10]; rfl
      · have hult : (BitVec.ofNat 64 (r0 :: rs).length).ult 10#64 = true := by
          rw [BitVec.ult, decide_eq_true_eq, hto]; change (r0 :: rs).length < 10; omega
        simp only [hult, ↓reduceIte,
          show (r0 :: rs).length.min 10 = (r0 :: rs).length from Nat.min_eq_left (Nat.le_of_not_le h10)]
    rcases harm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
      prog_enter
      prog_steps_block
      simp only [hlenNe1, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      repeat wp_erased_pure
      wp_erased_term
      simp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.L2.cmpPredInvert, ProofLib.V4.argAt,
        ProofLib.V4.evalCmpPred, Val.asInt, Val.asBool, Val.ty, List.getD_cons_zero,
        List.getD_cons_succ, ↓reduceDIte, hsub, ↓reduceIte, hmin]
      refine Entails.trans ?_ (hLoop (Nat.min (r0 :: rs).length 10 - 1) _)
      dsimp only [mdVarintInv]
      refine Entails.trans ?_ (sepExists_intro2 _ 0 0#64)
      refine pure_sepConj_intro_left ⟨by simp, rfl, by simp⟩ (by sep_perm))

private theorem deserialize_chunk_tag (epoch : Epoch) (b0 : BitVec 8) (rest : List (BitVec 8))
    (mkPayload : spqrPolyApi.Chunk → MessagePayload spqrPolyApi)
    (htag : (b0 = 1#8 ∧ mkPayload = MessagePayload.hdr) ∨
            (b0 = 2#8 ∧ mkPayload = MessagePayload.ek) ∨
            (b0 = 3#8 ∧ mkPayload = MessagePayload.ekCt1Ack) ∨
            (b0 = 5#8 ∧ mkPayload = MessagePayload.ct1) ∨
            (b0 = 6#8 ∧ mkPayload = MessagePayload.ct2)) :
    Message.deserialize spqrPolyApi epoch (b0 :: rest) =
      (match decode_chunk spqrPolyApi rest with
       | .ok (ch, _) => .ok ⟨epoch, mkPayload ch⟩
       | .error e => .error e) := by
  rcases htag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
    cases h : decode_chunk spqrPolyApi rest with
    | ok p => rcases p with ⟨ch, snd⟩; simp [Message.deserialize, MessageType.tryFromU8, h, Bind.bind, Except.bind]
    | error e => simp [Message.deserialize, MessageType.tryFromU8, h, Bind.bind, Except.bind])

private theorem pack_chunk_msg_ct1AckByte (outPtr : BitVec 64) (hout48 : outPtr.toNat + 48 ≤ 2 ^ 64)
    (epoch : Epoch) (b0 : BitVec 8) (mkPayload : spqrPolyApi.Chunk → MessagePayload spqrPolyApi)
    (htag : (b0 = 1#8 ∧ mkPayload = MessagePayload.hdr) ∨
            (b0 = 2#8 ∧ mkPayload = MessagePayload.ek) ∨
            (b0 = 3#8 ∧ mkPayload = MessagePayload.ekCt1Ack) ∨
            (b0 = 5#8 ∧ mkPayload = MessagePayload.ct1) ∨
            (b0 = 6#8 ∧ mkPayload = MessagePayload.ct2))
    (ch : Chunk) (p1 : List (BitVec 8)) (hp1 : p1.length = 4) :
    (ptsToU64 outPtr .full epoch ∗ ptsToU8 (outPtr + 8#64) .full b0 ∗
     ptsTo (outPtr + 9#64) .full [1#8] ∗ ptsTo (outPtr + 10#64) .full ch.data.toList ∗
     ptsToU16 (outPtr + 42#64) .full ch.index ∗ ptsTo (outPtr + 44#64) .full p1) ⊢
      MessageOwnCt1AckByte outPtr .full ⟨epoch, mkPayload ch⟩ := by
  have hout10 : (outPtr + 10#64).toNat + 34 ≤ 2 ^ 64 := by bv_solve
  have h42 : (outPtr + 10#64) + 32#64 = outPtr + 42#64 := by bv_solve
  rcases htag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
    dsimp only [MessageOwnCt1AckByte, MessageOwn, ChunkOwn]
    refine pure_sepConj_intro_left hout48 ?_
    refine Entails.trans (Q := ptsToU64 outPtr .full epoch ∗ _) (by sep_perm) (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro2 _ [1#8] p1)
    refine pure_sepConj_intro_left ⟨rfl, hp1⟩ ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans
      (Q := (ptsTo (outPtr + 10#64) .full ch.data.toList ∗ ptsToU16 (outPtr + 42#64) .full ch.index) ∗
            ptsTo (outPtr + 44#64) .full p1) (by sep_perm) (sepConj_mono_left _ ?_)
    rw [h42]
    exact pure_sepConj_intro_left hout10 Entails.rfl)

private theorem md_invalid_tag {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr remPtr : BitVec 64) (dqRem : Dfrac)
    (epoch : Epoch) (b0 : BitVec 8) (rest : List (BitVec 8)) (oInit : List (BitVec 8))
    (pa0 sa0 fmtPN fmtSN fmtStN deallocStN : Nat) (ab : AllocaId → BitVec 64)
    (hout48 : outPtr.toNat + 48 ≤ 2 ^ 64) (ho48 : oInit.length = 48)
    (habAl8 : (ab 0).toNat % 8 = 0) (hab96 : (ab 0).toNat + 96 ≤ 2 ^ 64)
    (hpa0 : fmtPN ≤ pa0) (hsa0 : fmtSN ≤ sa0) (hge7 : 7 ≤ b0.toNat) :
    (ptsTo (ab 0 + 76#64) .full [b0] ∗ ptsTo remPtr dqRem (b0 :: rest) ∗
     ptsTo outPtr .full oInit ∗ ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 42 ∗
     ptsToUninit (ab 0 + 74#64) 2 ∗ ptsToUninit (ab 0 + 77#64) 19 ∗ m.Heap pa0 sa0) ⊢
      (mdMbc m outPtr remPtr dqRem epoch (b0 :: rest) pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab).wpBlk
        41 [.int .w64 outPtr, .int .w64 epoch, .int .w64 remPtr,
          .int .w64 (BitVec.ofNat 64 (b0 :: rest).length), .int .w64 (ab 0 + 96#64)] := by
  have herr : Message.deserialize spqrPolyApi epoch (b0 :: rest) = .error .msgDecode := by
    have hnone : MessageType.tryFromU8 b0 = none := by revert b0 hge7; decide
    simp only [Message.deserialize, hnone]
  prog_alloca_split (ab 0) into [8, 24]
  prog_alloca_split (ab 0 + 77#64) into [3, 8, 8]
  rw [ProofLib.Core.V5.bv64_add_ofNat, ProofLib.Core.V5.bv64_add_ofNat]
  dsimp only [Nat.reduceAdd]
  prog_enter
  prog_steps_block
  dsimp only [mdMbc]
  -- Op.call 2 1 (format_inner sret)
  refine wpProgOps_call_ext_sret (P := mdProg) (ext := mdExt m fmtPN fmtSN fmtStN deallocStN)
    (nArgs := 2)
    (preFn := fun sret xs => match xs with
      | [x0, x1] => (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id)
          (ab 0 + 80#64) (ab 0 + 76#64) (ab 0 + 8#64) .full b0 pa0 sa0 fmtPN fmtSN fmtStN).pre
          ({ regs0 with x0 := x0, x1 := x1, x8 := sret })
      | _ => ⌜False⌝)
    (postFn := fun _ _ => (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id)
      (ab 0 + 80#64) (ab 0 + 76#64) (ab 0 + 8#64) .full b0 pa0 sa0 fmtPN fmtSN fmtStN).post regs0 regs0)
    (F := ptsTo remPtr dqRem (b0 :: rest) ∗ ptsTo outPtr .full oInit ∗ ptsToUninit (ab 0) 8 ∗
          ptsToUninit (ab 0 + 32#64) 42 ∗ ptsToUninit (ab 0 + 74#64) 2 ∗ ptsToUninit (ab 0 + 77#64) 3)
    rfl (Or.inl ⟨rfl, rfl, ab 0 + 80#64, ab 0 + 76#64, ab 0 + 8#64, b0, pa0, sa0, rfl⟩)
    (sretPtr := ab 0 + 8#64) (xs := [pl.atomAddr str1_1_offad3Atom.id, ab 0 + 80#64])
    rfl rfl ?_ ?_
  · dsimp only [allocFmtFormatInnerU8Spec, Val.encodeLE, Val.as64, ProofLib.Core.V5.progArch,
      ProofLib.Core.V5.midArch, arm64V4Arch, mdExt, mdSymAddr]
    have hab80 : (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 := by bv_solve
    have hpair : (ptsTo (ab 0 + 80#64) .full (leBytes64 (ab 0 + 76#64)) ∗
        ptsTo (ab 0 + 88#64) .full (leBytes64 (pl.symAddr extDisplayU8Sym))) =
        ptsTo (ab 0 + 80#64) .full (leBytes64 (ab 0 + 76#64) ++ leBytes64 (pl.symAddr extDisplayU8Sym)) := by
      rw [ptsTo_append (by show (leBytes64 _).length + (leBytes64 _).length ≤ 2 ^ 64; simp [leBytes64]),
          show (leBytes64 (ab 0 + 76#64)).length = 8 from rfl, hab80]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ?_ Entails.rfl))
    · sep_rw [Entails.of_eq hpair]; dsimp only [ptsToU8]; sep_perm
    · refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, hpa0, hsa0⟩ <;> bv_solve
  · dsimp only [allocFmtFormatInnerU8Spec]
    have hab80 : (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 := by bv_solve
    have hpair : (ptsTo (ab 0 + 80#64) .full (leBytes64 (ab 0 + 76#64)) ∗
        ptsTo (ab 0 + 88#64) .full (leBytes64 (pl.symAddr extDisplayU8Sym))) =
        ptsTo (ab 0 + 80#64) .full (leBytes64 (ab 0 + 76#64) ++ leBytes64 (pl.symAddr extDisplayU8Sym)) := by
      rw [ptsTo_append (by show (leBytes64 _).length + (leBytes64 _).length ≤ 2 ^ 64; simp [leBytes64]),
          show (leBytes64 (ab 0 + 76#64)).length = 8 from rfl, hab80]
    simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun fmtBs => sepExists_elim fun pa1 => sepExists_elim fun sa1 => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
      (pure_sepConj_elim_left fun ⟨hpa1, hsa1⟩ => ?_)
    dsimp only [SpqrByteVecOwn]
    simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun fCap => sepExists_elim fun fPtr => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
      (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
        (pure_sepConj_elim_left fun ⟨_, hfLen, hfCapMax, hfPtrNe, hfPtrBound⟩ => ?_))
    rw [ProofLib.Core.V5.bv64_add_ofNat, ProofLib.Core.V5.bv64_add_ofNat]
    dsimp only [Nat.reduceAdd]
    -- Split fCap = 0 vs fCap > 0 after loading fCap from ab 0 + 8#64
    prog_steps_block
    by_cases hcap0 : fCap = 0
    · subst hcap0
      refine entails_ite_t (by decide) ?_
      have hfmtNil : fmtBs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hfmtNil
      refine Entails.trans ?_
        (md_err m outPtr remPtr dqRem epoch (b0 :: rest) oInit pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab
          hout48 ho48 hab96
          (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
           ptsToU64 (ab 0 + 16#64) .full fPtr ∗ ptsToU64 (ab 0 + 24#64) .full 0#64)
          (ptsToUninit (ab 0 + 74#64) 2 ∗ ptsTo (ab 0 + 76#64) .full [b0] ∗
           ptsToUninit (ab 0 + 77#64) 3 ∗ ptsToU64 (ab 0 + 80#64) .full (ab 0 + 76#64) ∗
           ptsToU64 (ab 0 + 88#64) .full (pl.symAddr extDisplayU8Sym))
          (ab0_fmt_reclaim (ab 0) 0#64 fPtr 0#64)
          (ab74_fmt_reclaim (ab 0) b0 (ab 0 + 76#64) (pl.symAddr extDisplayU8Sym))
          46 (Or.inr (Or.inr rfl)) pa1 sa1 hpa1 hsa1 herr)
      rw [← hpair]
      simp only [List.length_nil, ↓reduceIte, ptsToU64, ptsToU8, sepConj_emp]
      sep_perm
    · have hcapNe0 : (BitVec.ofNat 64 fCap == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
      refine entails_ite_f hcapNe0 ?_
      -- B42: check fCap + 1 != 0 → B45
      prog_enter
      prog_steps_block
      have hneNiche : (BitVec.ofNat 64 fCap + 1#64 != 0#64) = true := by
        rw [bne_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
      refine entails_ite_t hneNiche ?_
      -- B45: load fPtr from ab 0 + 16#64, call __rust_dealloc(fPtr, fCap, 1), jump to B46
      prog_enter
      prog_steps_block
      refine wpProgOps_call_ext_gpr0_bupd (P := mdProg) (ext := mdExt m fmtPN fmtSN fmtStN deallocStN)
        (nArgs := 3)
        (preFn := fun xs => match xs with
          | [x0, x1, x2] => (freeBlockBudgetSpec m.Heap m.Block fPtr fCap pa1 sa1 deallocStN).pre
              ({ regs0 with x0 := x0, x1 := x1, x2 := x2 })
          | _ => ⌜False⌝)
        (postFn := fun _ _ => (freeBlockBudgetSpec m.Heap m.Block fPtr fCap pa1 sa1 deallocStN).post regs0 regs0)
        (F := ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 fCap) ∗
              ptsToU64 (ab 0 + 16#64) .full fPtr ∗
              ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 fmtBs.length) ∗
              ptsTo (ab 0 + 80#64) .full (leBytes64 (ab 0 + 76#64) ++ leBytes64 (pl.symAddr extDisplayU8Sym)) ∗
              ptsToU8 (ab 0 + 76#64) .full b0 ∗
              ptsTo remPtr dqRem (b0 :: rest) ∗ ptsTo outPtr .full oInit ∗
              ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 42 ∗
              ptsToUninit (ab 0 + 74#64) 2 ∗ ptsToUninit (ab 0 + 77#64) 3)
        rfl (Or.inr ⟨rfl, rfl, fPtr, fCap, pa1, sa1, rfl⟩)
        (xs := [fPtr, BitVec.ofNat 64 fCap, 1#64])
        rfl rfl ?_ ?_
      · dsimp only [freeBlockBudgetSpec]
        simp only [show fCap ≠ 0 from hcap0, ↓reduceIte]
        have hbuf : (ptsTo fPtr .full fmtBs ∗ ptsToUninit (fPtr + BitVec.ofNat 64 fmtBs.length) (fCap - fmtBs.length)) ⊢
            |==> ptsToUninit fPtr fCap := by
          refine Entails.trans (bupd_sepConj (forget_ptsTo fPtr fmtBs rfl) (bupd_intro _)) (bupd_mono ?_)
          conv_rhs =>
            rw [show fCap = fmtBs.length + (fCap - fmtBs.length) from by omega,
                ptsToUninit_add (addr := fPtr) (m := fmtBs.length) (n := fCap - fmtBs.length) (by omega)]
          exact Entails.rfl
        refine Entails.trans (Q := (ptsTo fPtr .full fmtBs ∗ ptsToUninit (fPtr + BitVec.ofNat 64 fmtBs.length) (fCap - fmtBs.length)) ∗ _)
          (by sep_perm) (Entails.trans (bupd_sepConj hbuf (bupd_intro _)) (bupd_mono ?_))
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨trivial, hfPtrNe⟩ Entails.rfl))
        sep_perm
      · dsimp only [freeBlockBudgetSpec]
        wp_erased_term
        refine Entails.trans ?_
          (md_err m outPtr remPtr dqRem epoch (b0 :: rest) oInit pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab
            hout48 ho48 hab96
            (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 fCap) ∗
             ptsToU64 (ab 0 + 16#64) .full fPtr ∗ ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 fmtBs.length))
            (ptsToUninit (ab 0 + 74#64) 2 ∗ ptsTo (ab 0 + 76#64) .full [b0] ∗
             ptsToUninit (ab 0 + 77#64) 3 ∗ ptsToU64 (ab 0 + 80#64) .full (ab 0 + 76#64) ∗
             ptsToU64 (ab 0 + 88#64) .full (pl.symAddr extDisplayU8Sym))
            (ab0_fmt_reclaim (ab 0) (BitVec.ofNat 64 fCap) fPtr (BitVec.ofNat 64 fmtBs.length))
            (ab74_fmt_reclaim (ab 0) b0 (ab 0 + 76#64) (pl.symAddr extDisplayU8Sym))
            46 (Or.inr (Or.inr rfl)) (pa1 + VerifiedLibraries.Mallocng.Pure.freePhysRefund fCap) sa1
            (by omega) hsa1 herr)
        rw [← hpair]; dsimp only [ptsToU64, ptsToU8]; sep_perm

/-- Block 39 for tags `0` (`.none`) and `4` (`.ct1Ack`), where `[ab 0 + 32, ab 0 + 74)` is
uninitialized and B39 performs consecutive overlapping `.w128` loads at `ab 0 + 32` and `ab 0 + 41`
(discharged via ProofLib V5 `uninitBupd` / mixed-uninit load automation). -/
private theorem md_b39_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr remPtr : BitVec 64) (dqRem : Dfrac)
    (epoch : Epoch) (b0 : BitVec 8) (rest : List (BitVec 8)) (oInit : List (BitVec 8))
    (pa0 sa0 fmtPN fmtSN fmtStN deallocStN : Nat) (ab : AllocaId → BitVec 64)
    (hout48 : outPtr.toNat + 48 ≤ 2 ^ 64)
    (ho48 : oInit.length = 48) (hab96 : (ab 0).toNat + 96 ≤ 2 ^ 64)
    (ab0_32 ab74_22 : SepProp)
    (hab0 : ab0_32 ⊢ |==> ptsToUninit (ab 0) 32)
    (hab74 : ab74_22 ⊢ |==> ptsToUninit (ab 0 + 74#64) 22)
    (vMid vIdx : BitVec 64) (hb0 : b0 = 0#8 ∨ b0 = 4#8) :
    (ptsTo outPtr .full oInit ∗ ab0_32 ∗ ptsToUninit (ab 0 + 32#64) 42 ∗ ab74_22 ∗
     ptsTo remPtr dqRem (b0 :: rest) ∗ m.Heap pa0 sa0) ⊢
      (mdMbc m outPtr remPtr dqRem epoch (b0 :: rest) pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab).wpBlk
        39 [.int .w64 outPtr, .int .w64 epoch, .int .w64 (b0.zeroExtend 64),
          .int .w64 vIdx, .int .w64 (ab 0 + 96#64), .int .w64 vMid] := by
  prog_enter
  ipm enter as [ho, ha0, ha32, ha74, hrem, hheap]
  ipm update [ho44u, ho44] consuming [ho] by out48_split_ok44 outPtr oInit ho48
  ipm exit
  prog_alloca_split outPtr into [8, 1, 1, 4, 2, 1, 16, 9, 2]
  prog_alloca_split (ab 0 + 32#64) into [25, 11, 4, 2]
  rw [ProofLib.Core.V5.bv64_add_ofNat, ProofLib.Core.V5.bv64_add_ofNat,
      ProofLib.Core.V5.bv64_add_ofNat]
  dsimp only [mdMbc]
  prog_steps_block
  rename_i bs4 h4 bs2 h2 bs16 h16 bs9 h9
  rw [val_encodeLE_decodeLE_128 bs16 h16, val_encodeLE_decodeLE_32 bs4 h4,
      val_encodeLE_decodeLE_16 bs2 h2]
  have h33 : (outPtr + 17#64) + 16#64 = outPtr + 33#64 := by bv_solve
  have h26 : (outPtr + 17#64) + 9#64 = outPtr + 26#64 := by bv_solve
  refine prog_store_bupd (Q :=
    (ptsTo (outPtr + 17#64) .full (bs16.take 9) ∗ ptsToUninit (outPtr + 26#64) 16) ∗
    (ptsTo (outPtr + 16#64) .full (Val.encodeLE .w8 (.int .w8 (BitVec.truncate 8 vMid))) ∗
     ptsTo (outPtr + 14#64) .full bs2 ∗
     ptsTo (outPtr + 10#64) .full bs4 ∗
     ptsTo outPtr .full (Val.encodeLE .w64 (.int .w64 epoch)) ∗
     ptsTo (outPtr + 9#64) .full (Val.encodeLE .w8 (.int .w8 (BitVec.truncate ProofLib.V4.W.w8.bits 1#32))) ∗
     ptsTo (outPtr + 8#64) .full (Val.encodeLE .w8 (.int .w8 b0)) ∗
     ptsToUninit (outPtr + 42#64) 2 ∗ ptsTo (outPtr + 44#64) .full (oInit.drop 44) ∗
     ab0_32 ∗ ptsTo (ab 0 + 32#64) .full (bs16 ++ bs9) ∗ ptsToUninit (ab 0 + 57#64) 11 ∗
     ptsTo (ab 0 + 68#64) .full bs4 ∗ ptsTo (ab 0 + 72#64) .full bs2 ∗ ab74_22 ∗
     ptsTo remPtr dqRem (b0 :: rest) ∗ m.Heap pa0 sa0)) ?_ ?_
  · refine Entails.trans (Q := (ptsTo (outPtr + 17#64) .full bs16 ∗ ptsToUninit (outPtr + 33#64) 9) ∗ _)
      (by sep_perm)
      (bupd_sepConj (by simpa only [h33, h26] using
        ptsTo16_uninit9_to_ptsTo9_uninit16 (outPtr + 17#64) bs16 h16)
        (bupd_intro _))
  prog_steps_block
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, messageDeserializeCt1AckByteSpec]
  rw [val_encodeLE_decodeLE_128 (bs16.drop 9 ++ bs9) (by simp [h16, h9])]
  have ho25_merge : (ptsTo (outPtr + 17#64) .full (bs16.take 9) ∗
      ptsTo (outPtr + 26#64) .full (bs16.drop 9 ++ bs9)) =
      ptsTo (outPtr + 17#64) .full (bs16 ++ bs9) := by
    symm
    have hcat : bs16 ++ bs9 = bs16.take 9 ++ (bs16.drop 9 ++ bs9) := by
      rw [← List.append_assoc, List.take_append_drop]
    rw [hcat, ptsTo_append (by simp [h16, h9]), List.length_take_of_le (by omega), h26]
  let s25 : List (BitVec 8) := bs16 ++ bs9
  have h25 : s25.length = 25 := by simp [s25, h16, h9]
  let tail38 : List (BitVec 8) :=
    bs4 ++ (bs2 ++ ([vMid.truncate 8] ++ (s25 ++ (leBytes16 (vIdx.truncate 16) ++ oInit.drop 44))))
  have htail38_len : tail38.length = 38 := by
    simp [tail38, h4, h2, h25, ho48, leBytes16]
  have hmerge38 :
      (ptsTo (outPtr + 10#64) .full bs4 ∗ ptsTo (outPtr + 14#64) .full bs2 ∗
       ptsTo (outPtr + 16#64) .full [vMid.truncate 8] ∗ ptsTo (outPtr + 17#64) .full (bs16 ++ bs9) ∗
       ptsTo (outPtr + 42#64) .full (leBytes16 (vIdx.truncate 16)) ∗
       ptsTo (outPtr + 44#64) .full (oInit.drop 44)) =
      ptsTo (outPtr + 10#64) .full tail38 := by
    symm
    have hlen16 : (leBytes16 (vIdx.truncate 16)).length = 2 := by simp [leBytes16]
    have ho4 : (oInit.drop 44).length = 4 := by simp [ho48]
    change ptsTo (outPtr + 10#64) .full
        (bs4 ++ (bs2 ++ ([vMid.truncate 8] ++ (s25 ++ (leBytes16 (vIdx.truncate 16) ++ oInit.drop 44))))) =
      (ptsTo (outPtr + 10#64) .full bs4 ∗ ptsTo (outPtr + 14#64) .full bs2 ∗
       ptsTo (outPtr + 16#64) .full [vMid.truncate 8] ∗ ptsTo (outPtr + 17#64) .full s25 ∗
       ptsTo (outPtr + 42#64) .full (leBytes16 (vIdx.truncate 16)) ∗
       ptsTo (outPtr + 44#64) .full (oInit.drop 44))
    rw [ptsTo_append (bs1 := bs4) (by simp only [List.length_append, List.length_singleton, h4, h2, h25, hlen16, ho4]; omega),
        h4, ProofLib.Core.V5.bv64_add_ofNat,
        ptsTo_append (bs1 := bs2) (by simp only [List.length_append, List.length_singleton, h2, h25, hlen16, ho4]; omega),
        h2, ProofLib.Core.V5.bv64_add_ofNat,
        ptsTo_append (bs1 := [vMid.truncate 8]) (by simp only [List.length_append, List.length_singleton, h25, hlen16, ho4]; omega),
        List.length_singleton, ProofLib.Core.V5.bv64_add_ofNat,
        ptsTo_append (bs1 := s25) (by simp only [List.length_append, h25, hlen16, ho4]; omega),
        h25, ProofLib.Core.V5.bv64_add_ofNat,
        ptsTo_append (bs1 := leBytes16 (vIdx.truncate 16)) (by simp only [hlen16, ho4]; omega),
        hlen16, ProofLib.Core.V5.bv64_add_ofNat]
  refine Entails.trans (Q := (ab0_32 ∗ ptsTo (ab 0 + 32#64) .full (bs16 ++ bs9) ∗
    ptsToUninit (ab 0 + 57#64) 11 ∗ ptsTo (ab 0 + 68#64) .full bs4 ∗
    ptsTo (ab 0 + 72#64) .full bs2 ∗ ab74_22) ∗ _) (by sep_perm)
    (Entails.trans (bupd_sepConj (alloca96_merge_work (ab 0) ab0_32 ab74_22 hab0 hab74
        (bs16 ++ bs9) bs4 bs2 (by simp [h16, h9]) h4 h2) (bupd_intro _))
      (bupd_mono ?_))
  dsimp only [Val.encodeLE]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro2 _ pa0 sa0))
  refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl))
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab96 Entails.rfl))
  sep_rw [Entails.of_eq ho25_merge]
  sep_rw [Entails.of_eq hmerge38]
  rcases hb0 with rfl | rfl
  · have hdes0 : Message.deserialize spqrPolyApi epoch (0#8 :: rest) = .ok ⟨epoch, .none⟩ := by
      simp [Message.deserialize, MessageType.tryFromU8, Bind.bind, Except.bind]
    rw [hdes0]
    dsimp only [MessageDeserializeOutOwnCt1AckByte, MessageOwnCt1AckByte, MessageOwn]
    have hmerge39 : (ptsTo (outPtr + 9#64) .full [1#8] ∗ ptsTo (outPtr + 10#64) .full tail38) =
        ptsTo (outPtr + 9#64) .full (1#8 :: tail38) := by
      symm
      rw [show (1#8 :: tail38) = [1#8] ++ tail38 from rfl,
          ptsTo_append (by simp [htail38_len]), List.length_singleton, ProofLib.Core.V5.bv64_add_ofNat]
    sep_rw [Entails.of_eq hmerge39]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hout48 Entails.rfl)))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepExists_intro _ (1#8 :: tail38)))))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (pure_sepConj_intro_left (by simp [htail38_len]) Entails.rfl))))
    dsimp only [ptsToU64, ptsToU8]
    sep_perm
  · have hdes4 : Message.deserialize spqrPolyApi epoch (4#8 :: rest) = .ok ⟨epoch, .ct1Ack true⟩ := by
      simp [Message.deserialize, MessageType.tryFromU8, Bind.bind, Except.bind]
    rw [hdes4]
    dsimp only [MessageDeserializeOutOwnCt1AckByte, MessageOwnCt1AckByte, ↓reduceIte]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hout48 Entails.rfl)))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepExists_intro _ tail38))))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (pure_sepConj_intro_left htail38_len Entails.rfl))))
    dsimp only [ptsToU64, ptsToU8]
    sep_perm

/-- Verification of `Message::deserialize` (`spqrMessageDeserializeAtom`) with the tightened
`.ct1Ack` `[outPtr + 9] = 1#8` postcondition (`messageDeserializeCt1AckByteSpec`). -/
theorem spqr_message_deserialize_atom_ct1AckByte_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (hpl : SpqrMsgFmtPlacement pl)
    (outPtr remPtr : BitVec 64) (dqRem : Dfrac) (epoch : Epoch) (rem : List (BitVec 8))
    (pa0 sa0 fmtPN fmtSN fmtStN deallocStN : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageDeserializeAtom pl)
    (hfmt : ∀ argsPtr valPtr sretFmtPtr val pa sa, AbiCallOk onExit (pl.symAddr extFormatInnerSym) ctx
      (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id) argsPtr valPtr sretFmtPtr .full val pa sa fmtPN fmtSN fmtStN))
    (hdealloc : ∀ fmtPtr cap pa sa, AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block fmtPtr cap pa sa deallocStN)) :
    AbiCallOk onExit (pl.atomAddr spqrMessageDeserializeAtom.id) ctx
      (messageDeserializeCt1AckByteSpec m.Heap outPtr remPtr dqRem epoch rem pa0 sa0 fmtPN fmtSN (144 + Nat.max fmtStN deallocStN)) := by
  let ext : arm64V4Arch.EnvCtx := mdExt m fmtPN fmtSN fmtStN deallocStN
  let stackOf := mdStackOf fmtStN deallocStN
  have hLink := mdLinked m hpl fmtPN fmtSN fmtStN deallocStN hcode hfmt hdealloc
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 4) (ccId := 0) (nArgs := 4) (nRets := 0)
    hLink rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [x0, x1, x2, x3] => (messageDeserializeCt1AckByteSpec m.Heap outPtr remPtr dqRem epoch rem
          pa0 sa0 fmtPN fmtSN (144 + Nat.max fmtStN deallocStN)).pre
          ({ regs0 with x0 := x0, x1 := x1, x2 := x2, x3 := x3 })
      | _ => ⌜False⌝)
    (fun _ _ => (messageDeserializeCt1AckByteSpec m.Heap outPtr remPtr dqRem epoch rem
      pa0 sa0 fmtPN fmtSN (144 + Nat.max fmtStN deallocStN)).post regs0 regs0)
    (fun rb => by dsimp only [aapcs64GprVals, messageDeserializeCt1AckByteSpec]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [aapcs64GprVals, messageDeserializeCt1AckByteSpec]; exact Entails.rfl)
    fun xs hxs => ?_
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hxs
  dsimp only [messageDeserializeCt1AckByteSpec]
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, houtNe, houtAl8, hout48, hrem63, hremNe, hpa0, hsa0⟩ => ?_
  subst x0 x1 x2 x3
  dsimp only [List.map]
  refine ProofLib.Core.V5.wpProgCall_materialize_uninit arm64V4Arch .erased mdProg ext
    { tlsBase := 0#64 } (fun o _ => onExit o) 4 0 _ _ outPtr 48 _ fun oInit ho48 => ?_
  prog_inline
  intro ab hab
  have habAl8 : (ab 0).toNat % 8 = 0 := ab0_align8 hab
  rw [spqrMsgDeser_l2_allocas, midAllocaRes_96]
  refine Entails.trans
    (Q := ⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗
      (ptsTo outPtr .full oInit ∗ ptsToUninit (ab 0) 96 ∗ ptsTo remPtr dqRem rem ∗ m.Heap pa0 sa0))
    (by
      change ((ptsTo outPtr .full oInit ∗ (ptsTo remPtr dqRem rem ∗ m.Heap pa0 sa0)) ∗
        (⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96)) ⊢ _
      sep_perm)
    (pure_sepConj_elim_left fun hab96 => ?_)
  change _ ⊢ (mdMbc m outPtr remPtr dqRem epoch rem pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab).wpBlk 0 _
  prog_alloca_split (ab 0) into [32, 42, 22]
  prog_enter
  prog_steps_block
  cases rem with
  | nil =>
    have hlen0 : (BitVec.ofNat 64 ([] : List (BitVec 8)).length == 0#64) = true := rfl
    simp only [hlen0, ↓reduceIte]
    refine Entails.trans (by sep_perm)
      (md_err m outPtr remPtr dqRem epoch [] oInit pa0 sa0 fmtPN fmtSN fmtStN deallocStN ab
        hout48 ho48 hab96 (ptsToUninit (ab 0) 32) (ptsToUninit (ab 0 + 74#64) 22)
        (bupd_intro _) (bupd_intro _) 10 (Or.inl rfl) pa0 sa0 (by omega) (by omega) rfl)
  | cons b0 rest =>
    have hrest63 : rest.length + 1 < 2 ^ 63 := by simpa using hrem63
    have hlenNe0 : (BitVec.ofNat 64 (b0 :: rest).length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq
      simp only [List.length_cons, BitVec.toNat_ofNat] at this
      have hmod : (rest.length + 1) % 2 ^ 64 = rest.length + 1 := Nat.mod_eq_of_lt (by omega)
      omega
    simp only [hlenNe0, Bool.false_eq_true, ↓reduceIte]
    -- B1: load b0 = rem[0], store b0 at ab 0 + 76, branch on b0 >= 5
    prog_alloca_split (ab 0 + 74#64) into [2, 1, 19]
    prog_enter
    prog_steps_block
    dsimp only [mdMbc]
    refine prog_load_slice_u8 (base := remPtr) (dq := dqRem) (bs := b0 :: rest) (off := 0)
      (by sep_perm) (by dsimp only [ProofLib.V4.envGet, Val.as64]; bv_solve) (by simp) ?_
    prog_steps_block
    rw [ProofLib.Core.V5.bv64_add_ofNat, ProofLib.Core.V5.bv64_add_ofNat]
    dsimp only [List.getElem_cons_zero, Nat.reduceAdd]
    by_cases hge5 : 5 ≤ b0.toNat
    · refine entails_ite_t (by bv_solve) ?_
      by_cases hge7 : 7 ≤ b0.toNat
      · prog_enter
        prog_steps_block
        refine entails_ite_t (by bv_solve) ?_
        exact md_invalid_tag m outPtr remPtr dqRem epoch b0 rest oInit pa0 sa0 fmtPN fmtSN fmtStN
          deallocStN ab hout48 ho48 habAl8 hab96 hpa0 hsa0 hge7
      · have h56 : b0 = 5#8 ∨ b0 = 6#8 := by
          have : b0.toNat = 5 ∨ b0.toNat = 6 := by omega
          rcases this with h | h <;> [left; right] <;> (apply BitVec.eq_of_toNat_eq; simpa using h)
        rcases h56 with rfl | rfl
        · prog_alloca_split (ab 0) into [16, 1, 15]
          prog_enter; prog_steps_block
          refine entails_ite_f (by decide) ?_
          prog_enter; refine prog_undef64 fun _ => ?_; prog_steps_block
          refine entails_ite_t (by decide) ?_
          prog_enter; prog_steps_block
          refine entails_ite_t (by decide) ?_
          prog_enter; prog_steps_block
          refine entails_ite_f (by decide) ?_
          refine Entails.trans (by sep_perm)
            (md_chunk_arm m outPtr remPtr dqRem epoch 5#8 rest oInit pa0 sa0 fmtPN fmtSN fmtStN
              deallocStN ab hout48 ho48 hab96 hrest63
              (ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full [5#8] ∗ ptsToUninit (ab 0 + 17#64) 15)
              (ptsToUninit (ab 0 + 74#64) 2 ∗ ptsTo (ab 0 + 76#64) .full [5#8] ∗ ptsToUninit (ab 0 + 77#64) 19)
              (ab0_b0_reclaim (ab 0) 5#8) (ab74_b0_reclaim (ab 0) 5#8)
              21 23 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) .ct1
              (deserialize_chunk_tag epoch 5#8 rest .ct1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
              (pack_chunk_msg_ct1AckByte outPtr hout48 epoch 5#8 .ct1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
        · prog_alloca_split (ab 0) into [16, 1, 15]
          prog_enter; prog_steps_block
          refine entails_ite_f (by decide) ?_
          prog_enter; refine prog_undef64 fun _ => ?_; prog_steps_block
          refine entails_ite_t (by decide) ?_
          prog_enter; prog_steps_block
          refine entails_ite_t (by decide) ?_
          prog_enter; prog_steps_block
          refine entails_ite_t (by decide) ?_
          refine Entails.trans (by sep_perm)
            (md_chunk_arm m outPtr remPtr dqRem epoch 6#8 rest oInit pa0 sa0 fmtPN fmtSN fmtStN
              deallocStN ab hout48 ho48 hab96 hrest63
              (ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full [6#8] ∗ ptsToUninit (ab 0 + 17#64) 15)
              (ptsToUninit (ab 0 + 74#64) 2 ∗ ptsTo (ab 0 + 76#64) .full [6#8] ∗ ptsToUninit (ab 0 + 77#64) 19)
              (ab0_b0_reclaim (ab 0) 6#8) (ab74_b0_reclaim (ab 0) 6#8)
              31 33 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) .ct2
              (deserialize_chunk_tag epoch 6#8 rest .ct2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
              (pack_chunk_msg_ct1AckByte outPtr hout48 epoch 6#8 .ct2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
    · refine entails_ite_f (by bv_solve) ?_
      have h04 : b0 = 0#8 ∨ b0 = 1#8 ∨ b0 = 2#8 ∨ b0 = 3#8 ∨ b0 = 4#8 := by
        have : b0.toNat = 0 ∨ b0.toNat = 1 ∨ b0.toNat = 2 ∨ b0.toNat = 3 ∨ b0.toNat = 4 := by omega
        rcases this with h | h | h | h | h
        · left; apply BitVec.eq_of_toNat_eq; simpa using h
        · right; left; apply BitVec.eq_of_toNat_eq; simpa using h
        · right; right; left; apply BitVec.eq_of_toNat_eq; simpa using h
        · right; right; right; left; apply BitVec.eq_of_toNat_eq; simpa using h
        · right; right; right; right; apply BitVec.eq_of_toNat_eq; simpa using h
      rcases h04 with rfl | rfl | rfl | rfl | rfl
      · prog_enter; refine prog_undef64 fun v0 => ?_; prog_steps_block
        refine entails_ite_t (by decide) ?_
        prog_enter; prog_steps_block
        refine entails_ite_t (by decide) ?_
        refine Entails.trans (by sep_perm)
          (md_b39_uninit m outPtr remPtr dqRem epoch 0#8 rest oInit pa0 sa0 fmtPN fmtSN fmtStN
            deallocStN ab hout48 ho48 hab96 (ptsToUninit (ab 0) 32)
            (ptsToUninit (ab 0 + 74#64) 2 ∗ ptsTo (ab 0 + 76#64) .full [0#8] ∗ ptsToUninit (ab 0 + 77#64) 19)
            (bupd_intro _) (ab74_b0_reclaim (ab 0) 0#8) v0 _ (Or.inl rfl))
      · prog_enter; refine prog_undef64 fun _ => ?_; prog_steps_block
        refine entails_ite_t (by decide) ?_
        prog_enter; prog_steps_block
        refine entails_ite_f (by decide) ?_
        prog_enter; prog_steps_block
        refine entails_ite_f (by decide) ?_
        refine Entails.trans (by sep_perm)
          (md_chunk_arm m outPtr remPtr dqRem epoch 1#8 rest oInit pa0 sa0 fmtPN fmtSN fmtStN
            deallocStN ab hout48 ho48 hab96 hrest63 (ptsToUninit (ab 0) 32)
            (ptsToUninit (ab 0 + 74#64) 2 ∗ ptsTo (ab 0 + 76#64) .full [1#8] ∗ ptsToUninit (ab 0 + 77#64) 19)
            (bupd_intro _) (ab74_b0_reclaim (ab 0) 1#8)
            15 17 (Or.inr (Or.inl ⟨rfl, rfl⟩)) .hdr
            (deserialize_chunk_tag epoch 1#8 rest .hdr (Or.inl ⟨rfl, rfl⟩))
            (pack_chunk_msg_ct1AckByte outPtr hout48 epoch 1#8 .hdr (Or.inl ⟨rfl, rfl⟩)))
      · prog_enter; refine prog_undef64 fun _ => ?_; prog_steps_block
        refine entails_ite_t (by decide) ?_
        prog_enter; prog_steps_block
        refine entails_ite_f (by decide) ?_
        prog_enter; prog_steps_block
        refine entails_ite_t (by decide) ?_
        refine Entails.trans (by sep_perm)
          (md_chunk_arm m outPtr remPtr dqRem epoch 2#8 rest oInit pa0 sa0 fmtPN fmtSN fmtStN
            deallocStN ab hout48 ho48 hab96 hrest63 (ptsToUninit (ab 0) 32)
            (ptsToUninit (ab 0 + 74#64) 2 ∗ ptsTo (ab 0 + 76#64) .full [2#8] ∗ ptsToUninit (ab 0 + 77#64) 19)
            (bupd_intro _) (ab74_b0_reclaim (ab 0) 2#8)
            26 28 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) .ek
            (deserialize_chunk_tag epoch 2#8 rest .ek (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            (pack_chunk_msg_ct1AckByte outPtr hout48 epoch 2#8 .ek (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · prog_enter; refine prog_undef64 fun _ => ?_; prog_steps_block
        refine entails_ite_f (by decide) ?_
        prog_enter; prog_steps_block
        refine entails_ite_f (by decide) ?_
        prog_enter; refine prog_undef64 fun _ => ?_; prog_steps_block
        refine entails_ite_f (by decide) ?_
        refine Entails.trans (by sep_perm)
          (md_chunk_arm m outPtr remPtr dqRem epoch 3#8 rest oInit pa0 sa0 fmtPN fmtSN fmtStN
            deallocStN ab hout48 ho48 hab96 hrest63 (ptsToUninit (ab 0) 32)
            (ptsToUninit (ab 0 + 74#64) 2 ∗ ptsTo (ab 0 + 76#64) .full [3#8] ∗ ptsToUninit (ab 0 + 77#64) 19)
            (bupd_intro _) (ab74_b0_reclaim (ab 0) 3#8)
            5 7 (Or.inl ⟨rfl, rfl⟩) .ekCt1Ack
            (deserialize_chunk_tag epoch 3#8 rest .ekCt1Ack (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
            (pack_chunk_msg_ct1AckByte outPtr hout48 epoch 3#8 .ekCt1Ack (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      · prog_enter; refine prog_undef64 fun _ => ?_; prog_steps_block
        refine entails_ite_f (by decide) ?_
        prog_enter; prog_steps_block
        refine entails_ite_f (by decide) ?_
        prog_enter; refine prog_undef64 fun v4 => ?_; prog_steps_block
        refine entails_ite_t (by decide) ?_
        refine Entails.trans (by sep_perm)
          (md_b39_uninit m outPtr remPtr dqRem epoch 4#8 rest oInit pa0 sa0 fmtPN fmtSN fmtStN
            deallocStN ab hout48 ho48 hab96 (ptsToUninit (ab 0) 32)
            (ptsToUninit (ab 0 + 74#64) 2 ∗ ptsTo (ab 0 + 76#64) .full [4#8] ∗ ptsToUninit (ab 0 + 77#64) 19)
            (bupd_intro _) (ab74_b0_reclaim (ab 0) 4#8) v4 _ (Or.inr rfl))

/-- Verification of `Message::deserialize` (`spqrMessageDeserializeAtom`). -/
theorem spqr_message_deserialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (hpl : SpqrMsgFmtPlacement pl)
    (outPtr remPtr : BitVec 64) (dqRem : Dfrac) (epoch : Epoch) (rem : List (BitVec 8))
    (pa0 sa0 fmtPN fmtSN fmtStN deallocStN : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageDeserializeAtom pl)
    (hfmt : ∀ argsPtr valPtr sretFmtPtr val pa sa, AbiCallOk onExit (pl.symAddr extFormatInnerSym) ctx
      (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id) argsPtr valPtr sretFmtPtr .full val pa sa fmtPN fmtSN fmtStN))
    (hdealloc : ∀ fmtPtr cap pa sa, AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block fmtPtr cap pa sa deallocStN)) :
    AbiCallOk onExit (pl.atomAddr spqrMessageDeserializeAtom.id) ctx
      (messageDeserializeSpec m.Heap outPtr remPtr dqRem epoch rem pa0 sa0 fmtPN fmtSN (144 + Nat.max fmtStN deallocStN)) := by
  refine AbiCallOk.conseq
    (spec := messageDeserializeCt1AckByteSpec m.Heap outPtr remPtr dqRem epoch rem pa0 sa0 fmtPN fmtSN (144 + Nat.max fmtStN deallocStN))
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (spqr_message_deserialize_atom_ct1AckByte_ok m hpl outPtr remPtr dqRem epoch rem pa0 sa0 fmtPN fmtSN fmtStN deallocStN hcode hfmt hdealloc)
  dsimp only [messageDeserializeCt1AckByteSpec, messageDeserializeSpec]
  refine sepExists_elim fun pa' => sepExists_elim fun sa' => Entails.trans ?_ (sepExists_intro2 _ pa' sa')
  sep_rw [messageDeserializeOutOwnCt1AckByte_to_outOwn outPtr .full (Message.deserialize spqrPolyApi epoch rem)]
  sep_cancel

end LibsignalBinary.Proofs.Spqr.MsgDeserialize
